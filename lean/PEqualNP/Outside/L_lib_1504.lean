import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1504

open scoped Classical

section ExtendPerm

variable {q : ℕ}

private def interBy (g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (T : Finset (Finset (Fin q) × Finset (Fin q))) : Finset (Fin q) :=
  Finset.univ.filter (fun a => ∀ p ∈ T, a ∈ g p)

private def atomBy (g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (F S : Finset (Finset (Fin q) × Finset (Fin q))) : Finset (Fin q) :=
  Finset.univ.filter (fun a => ∀ p ∈ F, a ∈ g p ↔ p ∈ S)

private def sigBy (g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (F : Finset (Finset (Fin q) × Finset (Fin q))) (a : Fin q) :
    Finset (Finset (Fin q) × Finset (Fin q)) :=
  F.filter (fun p => a ∈ g p)

private lemma sigBy_subset (g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (F : Finset (Finset (Fin q) × Finset (Fin q))) (a : Fin q) :
    sigBy g F a ⊆ F :=
  Finset.filter_subset _ _

private lemma mem_atomBy_sigBy (g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (F : Finset (Finset (Fin q) × Finset (Fin q))) (a : Fin q) :
    a ∈ atomBy g F (sigBy g F a) := by
  simp only [atomBy, sigBy, Finset.mem_filter, Finset.mem_univ, true_and]
  intro p hp
  simp [hp]

private lemma sigBy_eq_of_mem_atomBy {g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q)}
    {F S : Finset (Finset (Fin q) × Finset (Fin q))} (hSF : S ⊆ F) {a : Fin q}
    (ha : a ∈ atomBy g F S) : sigBy g F a = S := by
  ext p
  simp only [sigBy, Finset.mem_filter]
  simp only [atomBy, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  constructor
  · rintro ⟨hpF, hgp⟩
    exact (ha p hpF).mp hgp
  · intro hpS
    exact ⟨hSF hpS, (ha p (hSF hpS)).mpr hpS⟩

private lemma interBy_eq_biUnion_atomBy
    (g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (F S : Finset (Finset (Fin q) × Finset (Fin q))) (hSF : S ⊆ F) :
    interBy g S = (F.powerset.filter (fun T => S ⊆ T)).biUnion (atomBy g F) := by
  ext a
  simp only [interBy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_powerset]
  constructor
  · intro ha
    refine ⟨sigBy g F a, ⟨sigBy_subset g F a, ?_⟩, mem_atomBy_sigBy g F a⟩
    intro p hpS
    simp only [sigBy, Finset.mem_filter]
    exact ⟨hSF hpS, ha p hpS⟩
  · rintro ⟨T, ⟨hTF, hST⟩, haT⟩ p hpS
    simp only [atomBy, Finset.mem_filter, Finset.mem_univ, true_and] at haT
    exact (haT p (hSF hpS)).mpr (hST hpS)

private lemma pairwiseDisjoint_atomBy
    (g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (F : Finset (Finset (Fin q) × Finset (Fin q)))
    (ℋ : Finset (Finset (Finset (Fin q) × Finset (Fin q))))
    (hℋ : ∀ T ∈ ℋ, T ⊆ F) :
    (ℋ : Set (Finset (Finset (Fin q) × Finset (Fin q)))).PairwiseDisjoint (atomBy g F) := by
  intro T₁ hT₁ T₂ hT₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  apply hne
  have h1 := sigBy_eq_of_mem_atomBy (hℋ T₁ hT₁) ha₁
  have h2 := sigBy_eq_of_mem_atomBy (hℋ T₂ hT₂) ha₂
  exact h1.symm.trans h2

private lemma card_interBy_eq_atomBy_add_sum
    (g : Finset (Fin q) × Finset (Fin q) → Finset (Fin q))
    (F S : Finset (Finset (Fin q) × Finset (Fin q))) (hSF : S ⊆ F) :
    (interBy g S).card =
      (atomBy g F S).card +
        ∑ T ∈ F.powerset.filter (fun T => S ⊂ T), (atomBy g F T).card := by
  rw [interBy_eq_biUnion_atomBy g F S hSF]
  have hpd :
      ((F.powerset.filter (fun T => S ⊆ T) :
          Finset (Finset (Finset (Fin q) × Finset (Fin q)))) :
        Set (Finset (Finset (Fin q) × Finset (Fin q)))).PairwiseDisjoint (atomBy g F) := by
    apply pairwiseDisjoint_atomBy
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    exact hT.1
  rw [Finset.card_biUnion hpd]
  have hins :
      F.powerset.filter (fun T => S ⊆ T) =
        insert S (F.powerset.filter (fun T => S ⊂ T)) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert]
    constructor
    · rintro ⟨hTF, hST⟩
      by_cases hEq : T = S
      · exact Or.inl hEq
      · exact Or.inr ⟨hTF, ssubset_iff_subset_ne.mpr ⟨hST, Ne.symm hEq⟩⟩
    · rintro (rfl | ⟨hTF, hST⟩)
      · exact ⟨hSF, Finset.Subset.refl _⟩
      · exact ⟨hTF, hST.subset⟩
  have hnotmem : S ∉ F.powerset.filter (fun T => S ⊂ T) := by
    simp
  rw [hins, Finset.sum_insert hnotmem]

private lemma inter_mem_of_nonempty_subset
    {F : Finset (Finset (Fin q) × Finset (Fin q))}
    (hstab : ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ F)
    {T : Finset (Finset (Fin q) × Finset (Fin q))}
    (hTne : T.Nonempty) (hTF : T ⊆ F) :
    (interBy Prod.fst T, interBy Prod.snd T) ∈ F := by
  induction hTne using Finset.Nonempty.cons_induction with
  | singleton p =>
    have hpF : p ∈ F := hTF (Finset.mem_singleton_self p)
    have h1 : interBy Prod.fst {p} = p.1 := by ext a; simp [interBy]
    have h2 : interBy Prod.snd {p} = p.2 := by ext a; simp [interBy]
    rw [h1, h2]
    exact hpF
  | cons p T' hpT' hT'ne ih =>
    have hpF : p ∈ F := hTF (Finset.mem_cons_self p T')
    have hT'F : T' ⊆ F := fun x hx => hTF (Finset.mem_cons.mpr (Or.inr hx))
    have hmem := hstab p hpF _ (ih hT'F)
    have h1 : p.1 ∩ interBy Prod.fst T' = interBy Prod.fst (Finset.cons p T' hpT') := by
      ext a; simp [interBy]
    have h2 : p.2 ∩ interBy Prod.snd T' = interBy Prod.snd (Finset.cons p T' hpT') := by
      ext a; simp [interBy]
    rw [← h1, ← h2]
    exact hmem

private lemma card_inter_eq
    {F : Finset (Finset (Fin q) × Finset (Fin q))}
    (hstab : ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ F)
    (hrank : ∀ x ∈ F, x.1.card = x.2.card)
    {T : Finset (Finset (Fin q) × Finset (Fin q))} (hTF : T ⊆ F) :
    (interBy Prod.fst T).card = (interBy Prod.snd T).card := by
  by_cases hT : T.Nonempty
  · exact hrank _ (inter_mem_of_nonempty_subset hstab hT hTF)
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    simp [interBy]

private lemma card_atom_eq
    {F : Finset (Finset (Fin q) × Finset (Fin q))}
    (hstab : ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ F)
    (hrank : ∀ x ∈ F, x.1.card = x.2.card) :
    ∀ n : ℕ, ∀ S ⊆ F, F.card - S.card = n →
      (atomBy Prod.fst F S).card = (atomBy Prod.snd F S).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSF hn
    have hL := card_interBy_eq_atomBy_add_sum Prod.fst F S hSF
    have hR := card_interBy_eq_atomBy_add_sum Prod.snd F S hSF
    have hEq := card_inter_eq hstab hrank hSF
    have hSum :
        ∑ T ∈ F.powerset.filter (fun T => S ⊂ T), (atomBy Prod.fst F T).card =
          ∑ T ∈ F.powerset.filter (fun T => S ⊂ T), (atomBy Prod.snd F T).card := by
      apply Finset.sum_congr rfl
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hlt : S.card < T.card := Finset.card_lt_card hT.2
      have hle : T.card ≤ F.card := Finset.card_le_card hT.1
      have hsublt : F.card - T.card < n := by omega
      exact ih (F.card - T.card) hsublt T hT.1 rfl
    omega

private lemma extend_to_perm
    (F : Finset (Finset (Fin q) × Finset (Fin q)))
    (hstab : ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1, x.2 ∩ y.2) ∈ F)
    (hrank : ∀ x ∈ F, x.1.card = x.2.card) :
    ∃ π : Equiv.Perm (Fin q), ∀ x ∈ F, x.1.image π = x.2 := by
  let e : ∀ (S : Finset (Finset (Fin q) × Finset (Fin q))),
      S ⊆ F → ↥(atomBy Prod.fst F S) ≃ ↥(atomBy Prod.snd F S) :=
    fun S hSF => Finset.equivOfCardEq (card_atom_eq hstab hrank (F.card - S.card) S hSF rfl)
  let toF : Fin q → Fin q :=
    fun a => (e (sigBy Prod.fst F a) (sigBy_subset Prod.fst F a)
      ⟨a, mem_atomBy_sigBy Prod.fst F a⟩).val
  let invF : Fin q → Fin q :=
    fun b => ((e (sigBy Prod.snd F b) (sigBy_subset Prod.snd F b)).symm
      ⟨b, mem_atomBy_sigBy Prod.snd F b⟩).val
  have hcastSymm :
      ∀ {S₁ S₂ : Finset (Finset (Fin q) × Finset (Fin q))} (h : S₁ = S₂)
        (h1 : S₁ ⊆ F) (h2 : S₂ ⊆ F) (b : Fin q)
        (hb1 : b ∈ atomBy Prod.snd F S₁) (hb2 : b ∈ atomBy Prod.snd F S₂),
        ((e S₁ h1).symm ⟨b, hb1⟩).val = ((e S₂ h2).symm ⟨b, hb2⟩).val := by
    rintro S _ rfl _ _ _ _ _; rfl
  have hcastFwd :
      ∀ {S₁ S₂ : Finset (Finset (Fin q) × Finset (Fin q))} (h : S₁ = S₂)
        (h1 : S₁ ⊆ F) (h2 : S₂ ⊆ F) (a : Fin q)
        (ha1 : a ∈ atomBy Prod.fst F S₁) (ha2 : a ∈ atomBy Prod.fst F S₂),
        (e S₁ h1 ⟨a, ha1⟩).val = (e S₂ h2 ⟨a, ha2⟩).val := by
    rintro S _ rfl _ _ _ _ _; rfl
  have hleft : Function.LeftInverse invF toF := by
    intro a
    let y := e (sigBy Prod.fst F a) (sigBy_subset Prod.fst F a)
      ⟨a, mem_atomBy_sigBy Prod.fst F a⟩
    have hsig : sigBy Prod.snd F y.val = sigBy Prod.fst F a :=
      sigBy_eq_of_mem_atomBy (sigBy_subset Prod.fst F a) y.property
    change ((e (sigBy Prod.snd F y.val) (sigBy_subset Prod.snd F y.val)).symm
      ⟨y.val, mem_atomBy_sigBy Prod.snd F y.val⟩).val = a
    rw [hcastSymm hsig (sigBy_subset Prod.snd F y.val) (sigBy_subset Prod.fst F a) y.val
      (mem_atomBy_sigBy Prod.snd F y.val) y.property]
    simp [y]
  have hright : Function.RightInverse invF toF := by
    intro b
    let x := (e (sigBy Prod.snd F b) (sigBy_subset Prod.snd F b)).symm
      ⟨b, mem_atomBy_sigBy Prod.snd F b⟩
    have hsig : sigBy Prod.fst F x.val = sigBy Prod.snd F b :=
      sigBy_eq_of_mem_atomBy (sigBy_subset Prod.snd F b) x.property
    change (e (sigBy Prod.fst F x.val) (sigBy_subset Prod.fst F x.val)
      ⟨x.val, mem_atomBy_sigBy Prod.fst F x.val⟩).val = b
    rw [hcastFwd hsig (sigBy_subset Prod.fst F x.val) (sigBy_subset Prod.snd F b) x.val
      (mem_atomBy_sigBy Prod.fst F x.val) x.property]
    simp [x]
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_⟩
  intro p hpF
  have hmem_iff : ∀ a : Fin q, toF a ∈ p.2 ↔ a ∈ p.1 := by
    intro a
    have haR : toF a ∈ atomBy Prod.snd F (sigBy Prod.fst F a) :=
      (e (sigBy Prod.fst F a) (sigBy_subset Prod.fst F a)
        ⟨a, mem_atomBy_sigBy Prod.fst F a⟩).property
    simp only [atomBy, Finset.mem_filter, Finset.mem_univ, true_and] at haR
    rw [haR p hpF]
    simp [sigBy, hpF]
  ext b
  simp only [Finset.mem_image, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (hmem_iff a).mpr ha
  · intro hb
    refine ⟨invF b, ?_, hright b⟩
    rw [← hmem_iff (invF b), hright b]
    exact hb

end ExtendPerm

section Part1

private lemma exists_subset_sum_le {q t M : ℕ} (ht0 : 0 < t) (htq : t ≤ q)
    (c : Fin q → ℕ) (hsum : ∑ y : Fin q, c y = M) :
    ∃ T : Finset (Fin q), T.card = t ∧ ∑ y ∈ T, c y ≤ t * (M / q) + (M % q + t - q) := by
  have hPne : ((Finset.univ : Finset (Fin q)).powersetCard t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmp
    have hc : ((Finset.univ : Finset (Fin q)).powersetCard t).card = 0 := by rw [hEmp]; rfl
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hc
    have hpos : 0 < q.choose t := Nat.choose_pos htq
    omega
  obtain ⟨T, hTmem, hTmin⟩ :=
    Finset.exists_min_image ((Finset.univ : Finset (Fin q)).powersetCard t)
      (fun S => ∑ y ∈ S, c y) hPne
  have hTcard : T.card = t := (Finset.mem_powersetCard.mp hTmem).2
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y₀, hy₀, hymax⟩ := Finset.exists_max_image T c hTne
  have hle_out : ∀ z : Fin q, z ∉ T → c y₀ ≤ c z := by
    intro z hz
    let T' : Finset (Fin q) := insert z (T.erase y₀)
    have hz_not : z ∉ T.erase y₀ := fun h => hz (Finset.mem_of_mem_erase h)
    have hT'card : T'.card = t := by
      have h1 : (T.erase y₀).card = t - 1 := by
        rw [Finset.card_erase_of_mem hy₀, hTcard]
      have h2 : T'.card = (T.erase y₀).card + 1 := Finset.card_insert_of_notMem hz_not
      omega
    have hT'mem : T' ∈ (Finset.univ : Finset (Fin q)).powersetCard t :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'card⟩
    have hmin := hTmin T' hT'mem
    have hsumT : ∑ y ∈ T, c y = c y₀ + ∑ y ∈ T.erase y₀, c y :=
      (Finset.add_sum_erase T c hy₀).symm
    have hsumT' : ∑ y ∈ T', c y = c z + ∑ y ∈ T.erase y₀, c y :=
      Finset.sum_insert hz_not
    omega
  refine ⟨T, hTcard, ?_⟩
  set k := M / q
  set r := M % q
  by_cases hmk : c y₀ ≤ k
  · have hbound : ∑ y ∈ T, c y ≤ ∑ _y ∈ T, k :=
      Finset.sum_le_sum (fun y hy => le_trans (hymax y hy) hmk)
    rw [Finset.sum_const, smul_eq_mul, hTcard] at hbound
    omega
  · have hmk' : k + 1 ≤ c y₀ := by omega
    have hcompl_ge : ∑ _z ∈ Tᶜ, (k + 1) ≤ ∑ z ∈ Tᶜ, c z := by
      apply Finset.sum_le_sum
      intro z hz
      exact le_trans hmk' (hle_out z (Finset.mem_compl.mp hz))
    rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin, hTcard] at hcompl_ge
    have htot : ∑ y ∈ T, c y + ∑ z ∈ Tᶜ, c z = M := by
      rw [Finset.sum_add_sum_compl, hsum]
    have hdiv : q * k + r = M := Nat.div_add_mod M q
    have hmul1 : q * k = t * k + (q - t) * k := by
      rw [← Nat.add_mul, Nat.add_sub_of_le htq]
    have hmul2 : (q - t) * (k + 1) = (q - t) * k + (q - t) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

private lemma part1_bound {q M t : ℕ} (ht0 : 0 < t) (htq : t ≤ q)
    (π : Fin M → Equiv.Perm (Fin q))
    (hcov : ∀ A B : Finset (Fin q), A.card = B.card → ∃ i : Fin M, A.image (π i) = B) :
    (q - 1).choose (t - 1) ≤ t * (M / q) + (M % q + t - q) := by
  let x₀ : Fin q := ⟨0, by omega⟩
  let c : Fin q → ℕ := fun y => (Finset.univ.filter (fun i : Fin M => π i x₀ = y)).card
  have hsum : ∑ y : Fin q, c y = M := by
    have hbiU :
        (Finset.univ : Finset (Fin M)) =
          Finset.univ.biUnion (fun y : Fin q => Finset.univ.filter (fun i : Fin M => π i x₀ = y)) := by
      ext i; simp
    have hpd :
        ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
          (fun y : Fin q => Finset.univ.filter (fun i : Fin M => π i x₀ = y)) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    have hcard := congrArg Finset.card hbiU
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hpd] at hcard
    exact hcard.symm
  obtain ⟨T, hTcard, hTsum⟩ := exists_subset_sum_le ht0 htq c hsum
  refine le_trans ?_ hTsum
  let 𝒜 : Finset (Finset (Fin q)) :=
    ((Finset.univ : Finset (Fin q)).powersetCard t).filter (fun A => x₀ ∈ A)
  have h𝒜card : 𝒜.card = (q - 1).choose (t - 1) := by
    have hEq :
        𝒜 = ((Finset.univ.erase x₀).powersetCard (t - 1)).image (insert x₀) := by
      ext A
      simp only [𝒜, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hAcard, hx₀A⟩
        refine ⟨A.erase x₀, ⟨?_, ?_⟩, Finset.insert_erase hx₀A⟩
        · intro y hy
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem hx₀A, hAcard]
      · rintro ⟨S, ⟨hSsub, hScard⟩, rfl⟩
        have hx₀not : x₀ ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
        refine ⟨?_, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hx₀not, hScard]
        omega
    rw [hEq, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ, Fintype.card_fin]
    · intro S₁ hS₁ S₂ hS₂ hEq'
      have h1 : x₀ ∉ S₁ := fun h =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).1 rfl
      have h2 : x₀ ∉ S₂ := fun h =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).1 rfl
      have := congrArg (fun S => S.erase x₀) hEq'
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  let ℐ : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => π i x₀ ∈ T)
  have hℐcard : ℐ.card = ∑ y ∈ T, c y := by
    have hbiU :
        ℐ = T.biUnion (fun y : Fin q => Finset.univ.filter (fun i : Fin M => π i x₀ = y)) := by
      ext i; simp [ℐ]
    have hpd :
        (T : Set (Fin q)).PairwiseDisjoint
          (fun y : Fin q => Finset.univ.filter (fun i : Fin M => π i x₀ = y)) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [hbiU, Finset.card_biUnion hpd]
  rw [← h𝒜card, ← hℐcard]
  let pick : Finset (Fin q) → Fin M := fun A =>
    if h : A.card = t then Classical.choose (hcov A T (by omega)) else
      Classical.choose (hcov T T rfl)
  apply Finset.card_le_card_of_injOn pick
  · intro A hA
    have hAcard : A.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    have hx₀A : x₀ ∈ A := (Finset.mem_filter.mp hA).2
    have hspec : A.image (π (pick A)) = T := by
      dsimp only [pick]
      split_ifs
      exact Classical.choose_spec (hcov A T (by omega))
    simp only [ℐ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hspec]
    exact Finset.mem_image_of_mem _ hx₀A
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hA₁card : A₁.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₁).1).2
    have hA₂card : A₂.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA₂).1).2
    have hspec₁ : A₁.image (π (pick A₁)) = T := by
      dsimp only [pick]
      split_ifs
      exact Classical.choose_spec (hcov A₁ T (by omega))
    have hspec₂ : A₂.image (π (pick A₂)) = T := by
      dsimp only [pick]
      split_ifs
      exact Classical.choose_spec (hcov A₂ T (by omega))
    rw [← hEq] at hspec₂
    exact Finset.image_injective (π (pick A₁)).injective (hspec₁.trans hspec₂.symm)

end Part1

section Part2

private lemma sum_powersetCard_insert {α : Type*} [DecidableEq α]
    (R : Finset α) {x : α} (hx : x ∉ R) (s : ℕ) (f : Finset α → ℤ) :
    ∑ Y ∈ (insert x R).powersetCard (s + 1), f Y =
      ∑ Y ∈ R.powersetCard (s + 1), f Y + ∑ S ∈ R.powersetCard s, f (insert x S) := by
  have hsplit :
      (insert x R).powersetCard (s + 1) =
        R.powersetCard (s + 1) ∪ (R.powersetCard s).image (insert x) := by
    ext Y
    simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hYsub, hYcard⟩
      by_cases hxY : x ∈ Y
      · refine Or.inr ⟨Y.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxY⟩
        · intro y hy
          have hmem := hYsub (Finset.mem_of_mem_erase hy)
          rcases Finset.mem_insert.mp hmem with rfl | hyR
          · exact absurd rfl (Finset.mem_erase.mp hy).1
          · exact hyR
        · rw [Finset.card_erase_of_mem hxY, hYcard]; rfl
      · refine Or.inl ⟨?_, hYcard⟩
        intro y hy
        rcases Finset.mem_insert.mp (hYsub hy) with rfl | hyR
        · exact absurd hy hxY
        · exact hyR
    · rintro (⟨hYR, hYcard⟩ | ⟨S, ⟨hSR, hScard⟩, rfl⟩)
      · exact ⟨Finset.Subset.trans hYR (Finset.subset_insert _ _), hYcard⟩
      · have hxS : x ∉ S := fun h => hx (hSR h)
        exact ⟨Finset.insert_subset_insert x hSR, by rw [Finset.card_insert_of_notMem hxS, hScard]⟩
  have hdisj : Disjoint (R.powersetCard (s + 1)) ((R.powersetCard s).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro Y hY1 hY2
    simp only [Finset.mem_powersetCard] at hY1
    simp only [Finset.mem_image] at hY2
    rcases hY2 with ⟨S, _, rfl⟩
    exact hx (hY1.1 (Finset.mem_insert_self x S))
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
  intro S₁ hS₁ S₂ hS₂ hEq
  have h1 : x ∉ S₁ := fun h => hx ((Finset.mem_powersetCard.mp hS₁).1 h)
  have h2 : x ∉ S₂ := fun h => hx ((Finset.mem_powersetCard.mp hS₂).1 h)
  have := congrArg (fun S => S.erase x) hEq
  simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

private lemma card_sdiff_eq_of_card_eq {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : A.card = B.card) : (A \ B).card = (B \ A).card := by
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

private lemma swap_connected {α : Type*} [DecidableEq α]
    {s : ℕ} (f : Finset α → ℤ)
    (hswap : ∀ (S : Finset α), S.card = s → ∀ a b : α, a ∉ S → b ∉ S →
      f (insert a S) = f (insert b S)) :
    ∀ (n : ℕ) (Y₁ Y₂ : Finset α),
      Y₁.card = s + 1 → Y₂.card = s + 1 → (Y₁ \ Y₂).card = n → f Y₁ = f Y₂ := by
  intro n
  induction n with
  | zero =>
    intro Y₁ Y₂ h1 h2 hdiff
    have hsub : Y₁ ⊆ Y₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
    rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
  | succ m ih =>
    intro Y₁ Y₂ h1 h2 hdiff
    have hne1 : (Y₁ \ Y₂).Nonempty := Finset.card_pos.mp (by omega)
    have hdiff2 : (Y₂ \ Y₁).card = m + 1 := by
      rw [← hdiff]; exact card_sdiff_eq_of_card_eq (h2.trans h1.symm)
    have hne2 : (Y₂ \ Y₁).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne1
    obtain ⟨b, hb⟩ := hne2
    have ha1 : a ∈ Y₁ := (Finset.mem_sdiff.mp ha).1
    have ha2 : a ∉ Y₂ := (Finset.mem_sdiff.mp ha).2
    have hb2 : b ∈ Y₂ := (Finset.mem_sdiff.mp hb).1
    have hb1 : b ∉ Y₁ := (Finset.mem_sdiff.mp hb).2
    let S : Finset α := Y₁.erase a
    have hScard : S.card = s := by rw [Finset.card_erase_of_mem ha1, h1]; rfl
    have haS : a ∉ S := Finset.notMem_erase a Y₁
    have hbS : b ∉ S := fun h => hb1 (Finset.mem_of_mem_erase h)
    have hstep : f Y₁ = f (insert b S) := by
      rw [← Finset.insert_erase ha1]
      exact hswap S hScard a b haS hbS
    have h1' : (insert b S).card = s + 1 := by
      rw [Finset.card_insert_of_notMem hbS, hScard]
    have hdiff' : (insert b S \ Y₂).card = m := by
      have hEq : insert b S \ Y₂ = (Y₁ \ Y₂).erase a := by
        ext x
        simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxa, hx1⟩, hx2⟩
          · exact absurd hb2 hx2
          · exact ⟨hxa, hx1, hx2⟩
        · rintro ⟨hxa, hx1, hx2⟩
          exact ⟨Or.inr ⟨hxa, hx1⟩, hx2⟩
      rw [hEq, Finset.card_erase_of_mem ha, hdiff]
      rfl
    exact hstep.trans (ih (insert b S) Y₂ h1' h2 hdiff')

private lemma constant_of_const_sub_sum :
    ∀ (s : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
      {k : ℕ}, s ≤ k → s + k ≤ Fintype.card α →
      ∀ (f : Finset α → ℤ) (C : ℤ),
      (∀ B ∈ (Finset.univ : Finset α).powersetCard k,
            ∑ Y ∈ B.powersetCard s, f Y = C) →
      ∀ Y₁ ∈ (Finset.univ : Finset α).powersetCard s,
      ∀ Y₂ ∈ (Finset.univ : Finset α).powersetCard s,
        f Y₁ = f Y₂ := by
  intro s
  induction s with
  | zero =>
    intro α _ _ k _ _ f C _ Y₁ hY₁ Y₂ hY₂
    have h1 : Y₁ = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hY₁).2
    have h2 : Y₂ = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hY₂).2
    rw [h1, h2]
  | succ s ih =>
    intro α _ _ k hs hsk f C hC Y₁ hY₁ Y₂ hY₂
    have hswap :
        ∀ (S : Finset α), S.card = s → ∀ a b : α, a ∉ S → b ∉ S →
          f (insert a S) = f (insert b S) := by
      intro S hScard a b haS hbS
      by_cases hab : a = b
      · rw [hab]
      · let α' := {x : α // x ≠ a ∧ x ≠ b}
        let emb : α' ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
        have hcardα' : Fintype.card α' = Fintype.card α - 2 := by
          rw [Fintype.card_subtype]
          have hfilt :
              Finset.univ.filter (fun x : α => x ≠ a ∧ x ≠ b) =
                (Finset.univ.erase a).erase b := by
            ext x
            simp [and_comm]
          rw [hfilt]
          have hb_in : b ∈ (Finset.univ : Finset α).erase a :=
            Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
          rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ]
          omega
        let g : Finset α' → ℤ := fun T => f (insert a (T.map emb)) - f (insert b (T.map emb))
        have hgsum :
            ∀ R ∈ (Finset.univ : Finset α').powersetCard (k - 1),
              ∑ T ∈ R.powersetCard s, g T = 0 := by
          intro R hR
          have hRcard : R.card = k - 1 := (Finset.mem_powersetCard.mp hR).2
          let R₀ : Finset α := R.map emb
          have haR₀ : a ∉ R₀ := by
            simp only [R₀, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
            rintro ⟨⟨x, hxa, _⟩, _, hEq⟩
            exact hxa hEq
          have hbR₀ : b ∉ R₀ := by
            simp only [R₀, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
            rintro ⟨⟨x, _, hxb⟩, _, hEq⟩
            exact hxb hEq
          have hR₀card : R₀.card = k - 1 := by
            rw [Finset.card_map, hRcard]
          have hBa : insert a R₀ ∈ (Finset.univ : Finset α).powersetCard k := by
            refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_insert_of_notMem haR₀, hR₀card]
            omega
          have hBb : insert b R₀ ∈ (Finset.univ : Finset α).powersetCard k := by
            refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_insert_of_notMem hbR₀, hR₀card]
            omega
          have hCa := hC (insert a R₀) hBa
          have hCb := hC (insert b R₀) hBb
          rw [sum_powersetCard_insert R₀ haR₀ s f] at hCa
          rw [sum_powersetCard_insert R₀ hbR₀ s f] at hCb
          have hdiff0 :
              ∑ U ∈ R₀.powersetCard s, (f (insert a U) - f (insert b U)) = 0 := by
            rw [Finset.sum_sub_distrib]
            omega
          have hmapPC :
              R₀.powersetCard s = (R.powersetCard s).image (fun T => T.map emb) := by
            ext U
            simp only [Finset.mem_powersetCard, Finset.mem_image]
            constructor
            · rintro ⟨hUR₀, hUcard⟩
              refine ⟨R.filter (fun x => x.val ∈ U), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
              · have hmap_eq : (R.filter (fun x => x.val ∈ U)).map emb = U := by
                  ext y
                  simp only [Finset.mem_map, Finset.mem_filter, emb, Function.Embedding.coeFn_mk]
                  constructor
                  · rintro ⟨x, ⟨_, hxU⟩, rfl⟩; exact hxU
                  · intro hyU
                    have hyR₀ := hUR₀ hyU
                    simp only [R₀, Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hyR₀
                    rcases hyR₀ with ⟨x, hxR, rfl⟩
                    exact ⟨x, ⟨hxR, hyU⟩, rfl⟩
                rw [← Finset.card_map emb, hmap_eq, hUcard]
              · ext y
                simp only [Finset.mem_map, Finset.mem_filter, emb, Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨x, ⟨_, hxU⟩, rfl⟩; exact hxU
                · intro hyU
                  have hyR₀ := hUR₀ hyU
                  simp only [R₀, Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hyR₀
                  rcases hyR₀ with ⟨x, hxR, rfl⟩
                  exact ⟨x, ⟨hxR, hyU⟩, rfl⟩
            · rintro ⟨T, ⟨hTR, hTcard⟩, rfl⟩
              exact ⟨Finset.map_subset_map.mpr hTR, by rw [Finset.card_map, hTcard]⟩
          rw [hmapPC, Finset.sum_image] at hdiff0
          · exact hdiff0
          · intro T₁ _ T₂ _ hEq
            exact Finset.map_injective emb hEq
        have hgconst := ih (α := α') (k := k - 1) (by omega) (by omega) g 0 hgsum
        let S' : Finset α' := Finset.univ.filter (fun x : α' => x.val ∈ S)
        have hS'map : S'.map emb = S := by
          ext y
          simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, hxS, rfl⟩; exact hxS
          · intro hyS
            have hya : y ≠ a := fun h => haS (h ▸ hyS)
            have hyb : y ≠ b := fun h => hbS (h ▸ hyS)
            exact ⟨⟨y, hya, hyb⟩, hyS, rfl⟩
        have hS'mem : S' ∈ (Finset.univ : Finset α').powersetCard s := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [← Finset.card_map emb, hS'map, hScard]
        have hRne : ((Finset.univ : Finset α').powersetCard (k - 1)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hEmp
          have hc : ((Finset.univ : Finset α').powersetCard (k - 1)).card = 0 := by
            rw [hEmp]; rfl
          rw [Finset.card_powersetCard, Finset.card_univ] at hc
          have hpos : 0 < (Fintype.card α').choose (k - 1) := Nat.choose_pos (by omega)
          omega
        obtain ⟨R, hRmem⟩ := hRne
        have hRcard : R.card = k - 1 := (Finset.mem_powersetCard.mp hRmem).2
        have hsumR := hgsum R hRmem
        have hsumConst : ∑ T ∈ R.powersetCard s, g T = ∑ _T ∈ R.powersetCard s, g S' := by
          apply Finset.sum_congr rfl
          intro T hT
          have hTmem : T ∈ (Finset.univ : Finset α').powersetCard s :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hT).2⟩
          exact hgconst T hTmem S' hS'mem
        rw [hsumConst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hRcard] at hsumR
        have hpos : ((k - 1).choose s : ℤ) ≠ 0 := by
          have : 0 < (k - 1).choose s := Nat.choose_pos (by omega)
          omega
        have hgS' : g S' = 0 := (mul_eq_zero.mp hsumR).resolve_left hpos
        simp only [g, hS'map] at hgS'
        omega
    exact swap_connected f hswap (Y₁ \ Y₂).card Y₁ Y₂
      (Finset.mem_powersetCard.mp hY₁).2 (Finset.mem_powersetCard.mp hY₂).2 rfl

private lemma part2_div_le_half {q M s : ℕ} (hM : M = q.choose (q / 2)) (hs : s ≤ q / 2)
    (π : Fin M → Equiv.Perm (Fin q))
    (hcov : ∀ A B : Finset (Fin q), A.card = B.card → ∃ i : Fin M, A.image (π i) = B) :
    q.choose s ∣ M := by
  set k := q / 2
  have hXne : ((Finset.univ : Finset (Fin q)).powersetCard s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmp
    have hc : ((Finset.univ : Finset (Fin q)).powersetCard s).card = 0 := by rw [hEmp]; rfl
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hc
    have hpos : 0 < q.choose s := Nat.choose_pos (by omega)
    omega
  obtain ⟨X, hXmem⟩ := hXne
  have hXcard : X.card = s := (Finset.mem_powersetCard.mp hXmem).2
  let fNat : Finset (Fin q) → ℕ :=
    fun Y => (Finset.univ.filter (fun i : Fin M => X.image (π i) = Y)).card
  let f : Finset (Fin q) → ℤ := fun Y => (fNat Y : ℤ)
  let C : ℤ := ((((Finset.univ : Finset (Fin q)).powersetCard k).filter (fun A => X ⊆ A)).card : ℤ)
  have hC :
      ∀ B ∈ (Finset.univ : Finset (Fin q)).powersetCard k,
        ∑ Y ∈ B.powersetCard s, f Y = C := by
    intro B hB
    have hBcard : B.card = k := (Finset.mem_powersetCard.mp hB).2
    let φ : Fin M → Finset (Fin q) := fun i => B.image (π i).symm
    have hφ_image :
        (Finset.univ : Finset (Fin M)).image φ =
          (Finset.univ : Finset (Fin q)).powersetCard k := by
      ext A
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨i, rfl⟩
        rw [Finset.card_image_of_injective _ (π i).symm.injective, hBcard]
      · intro hAcard
        obtain ⟨i, hi⟩ := hcov A B (hAcard.trans hBcard.symm)
        refine ⟨i, ?_⟩
        dsimp [φ]
        rw [← hi, Finset.image_image]
        have hcomp : (fun x => (π i).symm (π i x)) = id := by funext x; simp
        change A.image (fun x => (π i).symm (π i x)) = A
        rw [hcomp, Finset.image_id]
    have hφ_inj : Function.Injective φ := by
      have hcardEq : ((Finset.univ : Finset (Fin M)).image φ).card = (Finset.univ : Finset (Fin M)).card := by
        rw [hφ_image, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          Finset.card_univ, Fintype.card_fin, hM]
      have hinjOn := Finset.card_image_iff.mp hcardEq
      intro i₁ i₂ hEq
      exact hinjOn (Finset.mem_univ i₁) (Finset.mem_univ i₂) hEq
    have hsub_iff : ∀ i : Fin M, X.image (π i) ⊆ B ↔ X ⊆ φ i := by
      intro i
      constructor
      · intro hsub x hx
        simp only [φ, Finset.mem_image]
        exact ⟨π i x, hsub (Finset.mem_image_of_mem _ hx), (π i).symm_apply_apply x⟩
      · intro hsub y hy
        simp only [Finset.mem_image] at hy
        rcases hy with ⟨x, hx, rfl⟩
        have hx' := hsub hx
        simp only [φ, Finset.mem_image] at hx'
        rcases hx' with ⟨b, hbB, hbx⟩
        rw [← hbx, (π i).apply_symm_apply]
        exact hbB
    have hfilt_img :
        (Finset.univ.filter (fun i : Fin M => X.image (π i) ⊆ B)).image φ =
          ((Finset.univ : Finset (Fin q)).powersetCard k).filter (fun A => X ⊆ A) := by
      ext A
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hAmem : φ i ∈ (Finset.univ : Finset (Fin q)).powersetCard k := by
          rw [← hφ_image]
          exact Finset.mem_image_of_mem φ (Finset.mem_univ i)
        exact ⟨hAmem, (hsub_iff i).mp hi⟩
      · rintro ⟨hAmem, hXA⟩
        rw [← hφ_image, Finset.mem_image] at hAmem
        rcases hAmem with ⟨i, _, rfl⟩
        exact ⟨i, (hsub_iff i).mpr hXA, rfl⟩
    have hnat1 :
        ∑ Y ∈ B.powersetCard s, fNat Y =
          (Finset.univ.filter (fun i : Fin M => X.image (π i) ⊆ B)).card := by
      have hbiU :
          Finset.univ.filter (fun i : Fin M => X.image (π i) ⊆ B) =
            (B.powersetCard s).biUnion
              (fun Y => Finset.univ.filter (fun i : Fin M => X.image (π i) = Y)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        constructor
        · intro hi
          refine ⟨X.image (π i), ⟨hi, ?_⟩, rfl⟩
          rw [Finset.card_image_of_injective _ (π i).injective, hXcard]
        · rintro ⟨Y, ⟨hYB, _⟩, hEq⟩
          rw [hEq]; exact hYB
      have hpd :
          Set.PairwiseDisjoint (↑(B.powersetCard s) : Set (Finset (Fin q)))
            (fun Y => Finset.univ.filter (fun i : Fin M => X.image (π i) = Y)) := by
        intro Y₁ _ Y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
      rw [hbiU, Finset.card_biUnion hpd]
    have hnat2 :
        (Finset.univ.filter (fun i : Fin M => X.image (π i) ⊆ B)).card =
          (((Finset.univ : Finset (Fin q)).powersetCard k).filter (fun A => X ⊆ A)).card := by
      rw [← hfilt_img, Finset.card_image_of_injective _ hφ_inj]
    simp only [f, C]
    rw [← Nat.cast_sum, hnat1, hnat2]
  have hconst :=
    constant_of_const_sub_sum s (α := Fin q) (k := k) hs
      (by rw [Fintype.card_fin]; omega) f C hC
  have hsumM : ∑ Y ∈ (Finset.univ : Finset (Fin q)).powersetCard s, fNat Y = M := by
    have hbiU :
        (Finset.univ : Finset (Fin M)) =
          ((Finset.univ : Finset (Fin q)).powersetCard s).biUnion
            (fun Y => Finset.univ.filter (fun i : Fin M => X.image (π i) = Y)) := by
      ext i
      simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨X.image (π i), ?_, rfl⟩
      rw [Finset.card_image_of_injective _ (π i).injective, hXcard]
    have hpd :
        Set.PairwiseDisjoint (↑((Finset.univ : Finset (Fin q)).powersetCard s) : Set (Finset (Fin q)))
          (fun Y => Finset.univ.filter (fun i : Fin M => X.image (π i) = Y)) := by
      intro Y₁ _ Y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    have hcard := congrArg Finset.card hbiU
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hpd] at hcard
    exact hcard.symm
  have hsumEq :
      ∑ Y ∈ (Finset.univ : Finset (Fin q)).powersetCard s, fNat Y =
        ∑ _Y ∈ (Finset.univ : Finset (Fin q)).powersetCard s, fNat X := by
    apply Finset.sum_congr rfl
    intro Y hY
    have := hconst Y hY X hXmem
    simp only [f] at this
    exact Int.ofNat.inj this
  rw [hsumEq, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hsumM
  exact ⟨fNat X, hsumM.symm⟩

end Part2

end PEqualNP.Outside.L_lib_1504

theorem PEqualNP.Outside.L_lib_1504 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ q : Nat,
let V := Finset (Fin q)
let stable := fun (F : Finset (V × V)) =>
  ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1,x.2 ∩ y.2) ∈ F
let ranked := fun (F : Finset (V × V)) => ∀ x ∈ F, x.1.card=x.2.card
∀ (M : Nat) (U : Fin M → Finset (V × V)),
  (∀ i, stable (U i) ∧ ranked (U i)) →
  (∀ A B : V, A.card=B.card → ∃ i, (A,B) ∈ U i) →
  (∀ t : Nat, 0<t → t≤q →
    (q-1).choose (t-1) ≤ t*(M/q)+(M % q+t-q)) ∧
  (M=q.choose (q/2) → ∀ t : Nat, t≤q → q.choose t ∣ M) := by
  intro q V stable ranked M U hU hcov
  dsimp only [V, stable, ranked] at hU hcov ⊢
  have hπ : ∀ i : Fin M, ∃ π : Equiv.Perm (Fin q), ∀ x ∈ U i, x.1.image π = x.2 := by
    intro i
    exact PEqualNP.Outside.L_lib_1504.extend_to_perm (U i)
      (by
        intro x hx y hy
        convert (hU i).1 x hx y hy)
      (hU i).2
  choose π hπspec using hπ
  have hcovπ : ∀ A B : Finset (Fin q), A.card = B.card → ∃ i : Fin M, A.image (π i) = B := by
    intro A B hcard
    obtain ⟨i, hi⟩ := hcov A B hcard
    exact ⟨i, hπspec i (A, B) hi⟩
  refine ⟨?_, ?_⟩
  · intro t ht0 htq
    exact PEqualNP.Outside.L_lib_1504.part1_bound ht0 htq π hcovπ
  · intro hM t htq
    by_cases ht : t ≤ q / 2
    · exact PEqualNP.Outside.L_lib_1504.part2_div_le_half hM ht π hcovπ
    · rw [← Nat.choose_symm htq]
      exact PEqualNP.Outside.L_lib_1504.part2_div_le_half hM (by omega) π hcovπ
