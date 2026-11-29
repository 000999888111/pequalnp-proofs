import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1613

private lemma image_congr_dec {α β : Type*} (d1 d2 : DecidableEq β)
    (f : α → β) (s : Finset α) :
    @Finset.image α β d1 f s = @Finset.image α β d2 f s := by
  ext x
  simp [Finset.mem_image]

private lemma ite_congr_dec {α : Type*} (p : Prop) (d1 d2 : Decidable p)
    (a b : α) :
    @ite α p d1 a b = @ite α p d2 a b := by
  by_cases h : p
  · simp [h]
  · simp [h]

private lemma sum_univ_congr_fintype {α : Type*} (F1 F2 : Fintype α)
    (f g : α → Nat) (hfg : ∀ x, f x = g x) :
    @Finset.sum α Nat _ (@Finset.univ α F1) f = @Finset.sum α Nat _ (@Finset.univ α F2) g := by
  have hF : F1 = F2 := Subsingleton.elim F1 F2
  subst hF
  exact Finset.sum_congr rfl fun x _ => hfg x

private lemma map_equiv_symm {α β : Type*} (e : α ≃ β) (s : Finset α) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext u
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [e.symm_apply_apply]
  · intro hu
    exact ⟨e u, ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩

private def wordFn {n : Nat} (x : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun j => (j, x j))

private def massFn {n : Nat} (W : Fin n → Fin n → Nat) (π : Equiv.Perm (Fin n)) : Nat :=
  ∏ j, W j (π j)

private def stateFn {n : Nat} (rows : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  rows.image (fun j => π j)

private def leftPart {n : Nat} (rows : Finset (Fin n)) (X : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  X.filter (fun z => z.1 ∈ rows)

private def rightPart {n : Nat} (rows : Finset (Fin n)) (X : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  X.filter (fun z => z.1 ∉ rows)

private abbrev LEquiv {n : Nat} (rows s : Finset (Fin n)) :=
  {j : Fin n // j ∈ rows} ≃ {c : Fin n // c ∈ s}

private abbrev REquiv {n : Nat} (rows s : Finset (Fin n)) :=
  {j : Fin n // j ∉ rows} ≃ {c : Fin n // c ∉ s}

private def lWord {n : Nat} {rows s : Finset (Fin n)} (a : LEquiv rows s) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image (fun j => (j.1, (a j).1))

private def rWord {n : Nat} {rows s : Finset (Fin n)} (b : REquiv rows s) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image (fun j => (j.1, (b j).1))

private def multL {n : Nat} (W : Fin n → Fin n → Nat) {rows s : Finset (Fin n)}
    (a : LEquiv rows s) : Nat :=
  ∏ j : {j : Fin n // j ∈ rows}, W j.1 (a j).1

private def multR {n : Nat} (W : Fin n → Fin n → Nat) {rows s : Finset (Fin n)}
    (b : REquiv rows s) : Nat :=
  ∏ j : {j : Fin n // j ∉ rows}, W j.1 (b j).1

private lemma wordFn_injective {n : Nat} : Function.Injective (wordFn (n := n)) := by
  intro x y hxy
  funext j
  have hmem : (j, x j) ∈ wordFn y := by
    rw [← hxy]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
  rcases Prod.mk.inj hj' with ⟨rfl, hy⟩
  exact hy.symm

private lemma mem_lWord {n : Nat} {rows s : Finset (Fin n)} (a : LEquiv rows s)
    (z : Fin n × Fin n) :
    z ∈ lWord a ↔ ∃ hj : z.1 ∈ rows, (a ⟨z.1, hj⟩).1 = z.2 := by
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨j, _, hj⟩
    rcases z with ⟨j0, c0⟩
    rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
    exact ⟨j.2, rfl⟩
  · rintro ⟨hj, hc⟩
    rcases z with ⟨j0, c0⟩
    exact Finset.mem_image.mpr ⟨⟨j0, hj⟩, Finset.mem_univ _, Prod.ext rfl hc⟩

private lemma mem_rWord {n : Nat} {rows s : Finset (Fin n)} (b : REquiv rows s)
    (z : Fin n × Fin n) :
    z ∈ rWord b ↔ ∃ hj : z.1 ∉ rows, (b ⟨z.1, hj⟩).1 = z.2 := by
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨j, _, hj⟩
    rcases z with ⟨j0, c0⟩
    rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
    exact ⟨j.2, rfl⟩
  · rintro ⟨hj, hc⟩
    rcases z with ⟨j0, c0⟩
    exact Finset.mem_image.mpr ⟨⟨j0, hj⟩, Finset.mem_univ _, Prod.ext rfl hc⟩

private lemma lWord_card {n : Nat} {rows s : Finset (Fin n)} (a : LEquiv rows s) :
    (lWord a).card = rows.card := by
  unfold lWord
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact Subtype.ext (Prod.mk.inj h).1

private lemma rWord_card {n : Nat} {rows s : Finset (Fin n)} (b : REquiv rows s) :
    (rWord b).card = n - rows.card := by
  unfold rWord
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_subtype_compl]
  · intro j₁ j₂ h
    exact Subtype.ext (Prod.mk.inj h).1

private lemma leftPart_lWord_union_rWord {n : Nat} {rows s t : Finset (Fin n)}
    (a : LEquiv rows s) (b : REquiv rows t) :
    leftPart rows (lWord a ∪ rWord b) = lWord a := by
  ext z
  simp only [leftPart, Finset.mem_filter, Finset.mem_union, mem_lWord, mem_rWord]
  constructor
  · rintro ⟨⟨hj, hc⟩ | ⟨hj, _⟩, hzr⟩
    · exact ⟨hj, hc⟩
    · exact absurd hzr hj
  · rintro ⟨hj, hc⟩
    exact ⟨Or.inl ⟨hj, hc⟩, hj⟩

private lemma rightPart_lWord_union_rWord {n : Nat} {rows s t : Finset (Fin n)}
    (a : LEquiv rows s) (b : REquiv rows t) :
    rightPart rows (lWord a ∪ rWord b) = rWord b := by
  ext z
  simp only [rightPart, Finset.mem_filter, Finset.mem_union, mem_lWord, mem_rWord]
  constructor
  · rintro ⟨⟨hj, _⟩ | ⟨hj, hc⟩, hzr⟩
    · exact absurd hj hzr
    · exact ⟨hj, hc⟩
  · rintro ⟨hj, hc⟩
    exact ⟨Or.inr ⟨hj, hc⟩, hj⟩

private lemma lWord_image_snd {n : Nat} {rows s : Finset (Fin n)} (a : LEquiv rows s) :
    (lWord a).image Prod.snd = s := by
  ext c
  simp only [Finset.mem_image, mem_lWord, Prod.exists]
  constructor
  · rintro ⟨j, c', ⟨hj, hcc'⟩, rfl⟩
    rw [← hcc']
    exact (a ⟨j, hj⟩).2
  · intro hc
    exact ⟨(a.symm ⟨c, hc⟩).1, c, ⟨(a.symm ⟨c, hc⟩).2, by simp⟩, rfl⟩

private lemma rWord_image_snd {n : Nat} {rows s : Finset (Fin n)} (b : REquiv rows s) :
    (rWord b).image Prod.snd = Finset.univ \ s := by
  ext c
  simp only [Finset.mem_image, mem_rWord, Prod.exists, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, c', ⟨hj, hcc'⟩, rfl⟩
    rw [← hcc']
    exact (b ⟨j, hj⟩).2
  · intro hc
    exact ⟨(b.symm ⟨c, hc⟩).1, c, ⟨(b.symm ⟨c, hc⟩).2, by simp⟩, rfl⟩

private lemma lWord_injective_sigma {n : Nat} {rows : Finset (Fin n)} :
    Function.Injective (fun p : Σ s : Finset (Fin n), LEquiv rows s => lWord p.2) := by
  rintro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ h
  dsimp only at h
  have hs : s₁ = s₂ := by
    rw [← lWord_image_snd a₁, ← lWord_image_snd a₂, h]
  subst hs
  congr 1
  refine Equiv.ext fun ⟨j, hj⟩ => Subtype.ext ?_
  have hmem : (j, (a₁ ⟨j, hj⟩).1) ∈ lWord a₂ := by
    rw [← h]
    exact (mem_lWord a₁ _).mpr ⟨hj, rfl⟩
  rcases (mem_lWord a₂ _).mp hmem with ⟨_, hc⟩
  exact hc.symm

private lemma rWord_injective_sigma {n : Nat} {rows : Finset (Fin n)} :
    Function.Injective (fun p : Σ s : Finset (Fin n), REquiv rows s => rWord p.2) := by
  rintro ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h
  dsimp only at h
  have hs : s₁ = s₂ := by
    have hdiff : Finset.univ \ s₁ = Finset.univ \ s₂ := by
      rw [← rWord_image_snd b₁, ← rWord_image_snd b₂, h]
    ext c
    have hc := Finset.ext_iff.mp hdiff c
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hc
    tauto
  subst hs
  congr 1
  refine Equiv.ext fun ⟨j, hj⟩ => Subtype.ext ?_
  have hmem : (j, (b₁ ⟨j, hj⟩).1) ∈ rWord b₂ := by
    rw [← h]
    exact (mem_rWord b₁ _).mpr ⟨hj, rfl⟩
  rcases (mem_rWord b₂ _).mp hmem with ⟨_, hc⟩
  exact hc.symm

private def glue {n : Nat} {rows s : Finset (Fin n)}
    (a : LEquiv rows s) (b : REquiv rows s) : Equiv.Perm (Fin n) where
  toFun j := if hj : j ∈ rows then (a ⟨j, hj⟩).1 else (b ⟨j, hj⟩).1
  invFun c := if hc : c ∈ s then (a.symm ⟨c, hc⟩).1 else (b.symm ⟨c, hc⟩).1
  left_inv j := by
    by_cases hj : j ∈ rows
    · simp only [hj, ↓reduceDIte, (a ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [hj, ↓reduceDIte, (b ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv c := by
    by_cases hc : c ∈ s
    · simp only [hc, ↓reduceDIte, (a.symm ⟨c, hc⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [hc, ↓reduceDIte, (b.symm ⟨c, hc⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]

private lemma stateFn_glue {n : Nat} {rows s : Finset (Fin n)}
    (a : LEquiv rows s) (b : REquiv rows s) :
    stateFn rows (glue a b) = s := by
  ext c
  simp only [stateFn, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [glue, Equiv.coe_fn_mk, hj, ↓reduceDIte]
    exact (a ⟨j, hj⟩).2
  · intro hc
    refine ⟨(a.symm ⟨c, hc⟩).1, (a.symm ⟨c, hc⟩).2, ?_⟩
    simp only [glue, Equiv.coe_fn_mk, (a.symm ⟨c, hc⟩).2, ↓reduceDIte, Subtype.coe_eta,
      Equiv.apply_symm_apply]

private lemma wordFn_glue {n : Nat} {rows s : Finset (Fin n)}
    (a : LEquiv rows s) (b : REquiv rows s) :
    wordFn (fun j => glue a b j) = lWord a ∪ rWord b := by
  ext ⟨j, c⟩
  simp only [wordFn, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    mem_lWord, mem_rWord]
  constructor
  · rintro ⟨j', hj'⟩
    rcases Prod.mk.inj hj' with ⟨rfl, rfl⟩
    by_cases hj : j' ∈ rows
    · left
      exact ⟨hj, by simp [glue, hj]⟩
    · right
      exact ⟨hj, by simp [glue, hj]⟩
  · rintro (⟨hj, hc⟩ | ⟨hj, hc⟩)
    · exact ⟨j, Prod.ext rfl (by simp [glue, hj, hc])⟩
    · exact ⟨j, Prod.ext rfl (by simp [glue, hj, hc])⟩

private lemma massFn_glue {n : Nat} (W : Fin n → Fin n → Nat) {rows s : Finset (Fin n)}
    (a : LEquiv rows s) (b : REquiv rows s) :
    massFn W (glue a b) = multL W a * multR W b := by
  unfold massFn multL multR
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ rows)]
  congr 1
  · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
    · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro j hj; simp [glue, (Finset.mem_filter.mp hj).2]
  · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
    · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro j hj; simp [glue, (Finset.mem_filter.mp hj).2]

private def leftOfPerm {n : Nat} (rows : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    LEquiv rows (stateFn rows π) where
  toFun j := ⟨π j.1, Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩
  invFun c := ⟨π.symm c.1, by
    rcases Finset.mem_image.mp c.2 with ⟨j, hj, hjc⟩
    have : π.symm c.1 = j := by rw [← hjc]; simp
    rw [this]; exact hj⟩
  left_inv j := Subtype.ext (by simp)
  right_inv c := Subtype.ext (by simp)

private def rightOfPerm {n : Nat} (rows : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    REquiv rows (stateFn rows π) where
  toFun j := ⟨π j.1, by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j', hj', hjj'⟩
    exact j.2 (by rw [← π.injective hjj']; exact hj')⟩
  invFun c := ⟨π.symm c.1, by
    intro hmem
    exact c.2 (Finset.mem_image.mpr ⟨π.symm c.1, hmem, by simp⟩)⟩
  left_inv j := Subtype.ext (by simp)
  right_inv c := Subtype.ext (by simp)

private lemma glue_leftOfPerm_rightOfPerm {n : Nat} (rows : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) :
    glue (leftOfPerm rows π) (rightOfPerm rows π) = π := by
  ext j
  by_cases hj : j ∈ rows
  · simp [glue, leftOfPerm, hj]
  · simp [glue, rightOfPerm, hj]

private lemma sigma_lr_ext {n : Nat} {rows s t : Finset (Fin n)}
    (a₁ : LEquiv rows s) (b₁ : REquiv rows s) (a₂ : LEquiv rows t) (b₂ : REquiv rows t)
    (hs : s = t) (ha : ∀ j, (a₁ j).1 = (a₂ j).1) (hb : ∀ j, (b₁ j).1 = (b₂ j).1) :
    (⟨s, ⟨a₁, b₁⟩⟩ : Σ u, Σ _ : LEquiv rows u, REquiv rows u) = ⟨t, ⟨a₂, b₂⟩⟩ := by
  subst hs
  have ha' : a₁ = a₂ := Equiv.ext fun j => Subtype.ext (ha j)
  have hb' : b₁ = b₂ := Equiv.ext fun j => Subtype.ext (hb j)
  subst ha'
  subst hb'
  rfl

private lemma wordFn_ne_offdiag {n : Nat} {rows s t : Finset (Fin n)} (hst : s ≠ t)
    (a : LEquiv rows s) (b : REquiv rows t) (π : Equiv.Perm (Fin n)) :
    wordFn (fun j => π j) ≠ lWord a ∪ rWord b := by
  intro h
  have hl : leftPart rows (wordFn (fun j => π j)) = lWord a := by
    rw [h, leftPart_lWord_union_rWord]
  have hr : rightPart rows (wordFn (fun j => π j)) = rWord b := by
    rw [h, rightPart_lWord_union_rWord]
  have hs : stateFn rows π = s := by
    rw [← lWord_image_snd a, ← hl]
    ext c
    simp only [stateFn, leftPart, wordFn, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, π j, ⟨⟨j, rfl⟩, hj⟩, rfl⟩
    · rintro ⟨j, c', ⟨⟨j', hj'⟩, hjr⟩, rfl⟩
      rcases Prod.mk.inj hj' with ⟨rfl, rfl⟩
      exact ⟨j', hjr, rfl⟩
  have ht : Finset.univ \ stateFn rows π = Finset.univ \ t := by
    rw [← rWord_image_snd b, ← hr]
    ext c
    simp only [stateFn, rightPart, wordFn, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · intro hc
      refine ⟨π.symm c, c, ⟨⟨π.symm c, by simp⟩, ?_⟩, rfl⟩
      intro hmem
      exact hc ⟨π.symm c, hmem, by simp⟩
    · rintro ⟨j, c', ⟨⟨j', hj'⟩, hjr⟩, rfl⟩
      rcases Prod.mk.inj hj' with ⟨rfl, rfl⟩
      rintro ⟨j2, hj2, hπ⟩
      exact hjr (by rw [← π.injective hπ]; exact hj2)
  apply hst
  rw [← hs]
  ext c
  have hc := Finset.ext_iff.mp ht c
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hc
  tauto

private lemma pair_union_injective {n : Nat} {rows : Finset (Fin n)} :
    Function.Injective
      (fun q : (Σ s : Finset (Fin n), LEquiv rows s) × (Σ t : Finset (Fin n), REquiv rows t) =>
        lWord q.1.2 ∪ rWord q.2.2) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  have hl : lWord p₁.2 = lWord p₂.2 := by
    have := congrArg (leftPart rows) h
    simpa only [leftPart_lWord_union_rWord] using this
  have hr : rWord q₁.2 = rWord q₂.2 := by
    have := congrArg (rightPart rows) h
    simpa only [rightPart_lWord_union_rWord] using this
  exact Prod.ext (lWord_injective_sigma hl) (rWord_injective_sigma hr)

private def hostRel {n h : Nat} (rows : Finset (Fin n)) (clean : Bool)
    (F : Finset (Fin n × Fin n) → Nat) : Prop :=
  open Classical in
  ∃ (v K : Nat) (G : SimpleGraph (Fin v)) (w : Fin v → Nat)
    (p : Fin n × Fin n → Fin v) (I O D A : Finset (Fin v)),
    Function.Injective p ∧ D.card ≤ h ∧ (∀ z, p z ∉ D) ∧
    (∀ j c, p (j, c) ∈ A ↔ j ∈ rows) ∧
    (∀ a b, G.Adj a b → a ∉ D → b ∉ D → (a ∈ A ↔ b ∈ A)) ∧
    (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ z, 0 < w z) ∧ (∀ z, w (p z) = 1)) ∧
    let cover := fun C : Finset (Fin v) => ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C
    (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
    ∀ X, F X = (Finset.univ.filter (fun C : Finset (Fin v) =>
      cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
      ∀ z, z ∈ X ↔ p z ∈ C)).card

private lemma host_factor {n h : Nat} (rows : Finset (Fin n))
    (F : Finset (Fin n × Fin n) → Nat) (hhost : hostRel (h := h) rows false F) :
    ∃ (ι : Type) (_ : Fintype ι) (Lf Rf : ι → Finset (Fin n × Fin n) → Nat),
      Fintype.card ι ≤ 2 ^ h ∧
      ∀ X, F X = ∑ i : ι, Lf i (leftPart rows X) * Rf i (rightPart rows X) := by
  open Classical in
  rcases hhost with ⟨v, K, G, w, p, I, O, D, A, hp_inj, hDcard, hpD, hpA, hsep, _, hKex, hKmin, hF⟩
  let AL : Finset (Fin v) := A \ D
  let AR : Finset (Fin v) := (Finset.univ \ A) \ D
  have hdisj_DL : Disjoint D AL := Finset.disjoint_sdiff
  have hdisj_DR : Disjoint D AR := Finset.disjoint_sdiff
  have hdisj_LR : Disjoint AL AR := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    have h1 : x ∈ A := (Finset.mem_sdiff.mp hxL).1
    have h2 : x ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxR).1).2
    exact h2 h1
  have hpart : ∀ x : Fin v, x ∈ D ∨ x ∈ AL ∨ x ∈ AR := by
    intro x
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · by_cases hxA : x ∈ A
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxD⟩))
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩, hxD⟩))
  let isCovD : Finset (Fin v) → Prop := fun cD =>
    cD ⊆ D ∧ I ∩ D ⊆ cD ∧ Disjoint cD O ∧
    ∀ a ∈ D, ∀ b ∈ D, G.Adj a b → a ∈ cD ∨ b ∈ cD
  let isCovL : Finset (Fin v) → Finset (Fin v) → Prop := fun cD cL =>
    cL ⊆ AL ∧ I ∩ AL ⊆ cL ∧ Disjoint cL O ∧
    (∀ a ∈ AL, ∀ b ∈ AL, G.Adj a b → a ∈ cL ∨ b ∈ cL) ∧
    (∀ a ∈ AL, ∀ d ∈ D, G.Adj a d → d ∉ cD → a ∈ cL)
  let isCovR : Finset (Fin v) → Finset (Fin v) → Prop := fun cD cR =>
    cR ⊆ AR ∧ I ∩ AR ⊆ cR ∧ Disjoint cR O ∧
    (∀ a ∈ AR, ∀ b ∈ AR, G.Adj a b → a ∈ cR ∨ b ∈ cR) ∧
    (∀ a ∈ AR, ∀ d ∈ D, G.Adj a d → d ∉ cD → a ∈ cR)
  have hcombine : ∀ cD cL cR, isCovD cD → isCovL cD cL → isCovR cD cR →
      (∀ a b, G.Adj a b → a ∈ cD ∪ cL ∪ cR ∨ b ∈ cD ∪ cL ∪ cR) := by
    intro cD cL cR hD hL hR a b hab
    rcases hpart a with haD | haL | haR <;> rcases hpart b with hbD | hbL | hbR
    · rcases hD.2.2.2 a haD b hbD hab with ha | hb
      · left; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · right; exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
    · by_cases ha : a ∈ cD
      · left; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · right; exact Finset.mem_union_left _ (Finset.mem_union_right _ (hL.2.2.2.2 b hbL a haD hab.symm ha))
    · by_cases ha : a ∈ cD
      · left; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · right; exact Finset.mem_union_right _ (hR.2.2.2.2 b hbR a haD hab.symm ha)
    · by_cases hb : b ∈ cD
      · right; exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
      · left; exact Finset.mem_union_left _ (Finset.mem_union_right _ (hL.2.2.2.2 a haL b hbD hab hb))
    · rcases hL.2.2.2.1 a haL b hbL hab with ha | hb
      · left; exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
      · right; exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
    · exfalso
      have haA : a ∈ A := (Finset.mem_sdiff.mp haL).1
      have haD' : a ∉ D := (Finset.mem_sdiff.mp haL).2
      have hbA : b ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hbR).1).2
      have hbD' : b ∉ D := (Finset.mem_sdiff.mp hbR).2
      exact hbA ((hsep a b hab haD' hbD').mp haA)
    · by_cases hb : b ∈ cD
      · right; exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
      · left; exact Finset.mem_union_right _ (hR.2.2.2.2 a haR b hbD hab hb)
    · exfalso
      have haA : a ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haR).1).2
      have haD' : a ∉ D := (Finset.mem_sdiff.mp haR).2
      have hbA : b ∈ A := (Finset.mem_sdiff.mp hbL).1
      have hbD' : b ∉ D := (Finset.mem_sdiff.mp hbL).2
      exact haA ((hsep a b hab haD' hbD').mpr hbA)
    · rcases hR.2.2.2.1 a haR b hbR hab with ha | hb
      · left; exact Finset.mem_union_right _ ha
      · right; exact Finset.mem_union_right _ hb
  have hsum_union : ∀ cD cL cR, cD ⊆ D → cL ⊆ AL → cR ⊆ AR →
      (cD ∪ cL ∪ cR).sum w = cD.sum w + cL.sum w + cR.sum w := by
    intro cD cL cR h1 h2 h3
    have hd1 : Disjoint cD cL := hdisj_DL.mono h1 h2
    have hd2 : Disjoint (cD ∪ cL) cR := by
      rw [Finset.disjoint_union_left]
      exact ⟨hdisj_DR.mono h1 h3, hdisj_LR.mono h2 h3⟩
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  let Good : Finset (Fin v) → Prop := fun cD =>
    isCovD cD ∧ ∃ cL cR, isCovL cD cL ∧ isCovR cD cR ∧ cD.sum w + cL.sum w + cR.sum w = K
  let kL : ∀ cD, Good cD → Nat := fun cD hg => (Classical.choose hg.2).sum w
  let kR : ∀ cD, Good cD → Nat := fun cD hg => (Classical.choose (Classical.choose_spec hg.2)).sum w
  have hk_sum : ∀ cD (hg : Good cD), cD.sum w + kL cD hg + kR cD hg = K := fun cD hg =>
    (Classical.choose_spec (Classical.choose_spec hg.2)).2.2
  have hk_eq : ∀ cD (hg : Good cD) cL cR, isCovL cD cL → isCovR cD cR →
      (cD.sum w + cL.sum w + cR.sum w = K ↔ cL.sum w = kL cD hg ∧ cR.sum w = kR cD hg) := by
    intro cD hg cL cR hL hR
    have hL0 := (Classical.choose_spec (Classical.choose_spec hg.2)).1
    have hR0 := (Classical.choose_spec (Classical.choose_spec hg.2)).2.1
    have hsum0 := hk_sum cD hg
    constructor
    · intro hsum
      have hgeL : K ≤ cD.sum w + cL.sum w + kR cD hg := by
        rw [← hsum_union cD cL _ hg.1.1 hL.1 hR0.1]
        exact hKmin _ (hcombine cD cL _ hg.1 hL hR0)
      have hgeR : K ≤ cD.sum w + kL cD hg + cR.sum w := by
        rw [← hsum_union cD _ cR hg.1.1 hL0.1 hR.1]
        exact hKmin _ (hcombine cD _ cR hg.1 hL0 hR)
      omega
    · rintro ⟨h1, h2⟩
      omega
  let Lf : {cD : Finset (Fin v) // cD ∈ D.powerset} → Finset (Fin n × Fin n) → Nat :=
    fun cD XL =>
      if hg : Good cD.1 then
        (Finset.univ.filter (fun cL : Finset (Fin v) =>
          isCovL cD.1 cL ∧ cL.sum w = kL cD.1 hg ∧
          ∀ z : Fin n × Fin n, z.1 ∈ rows → (z ∈ XL ↔ p z ∈ cL))).card
      else 0
  let Rf : {cD : Finset (Fin v) // cD ∈ D.powerset} → Finset (Fin n × Fin n) → Nat :=
    fun cD XR =>
      if hg : Good cD.1 then
        (Finset.univ.filter (fun cR : Finset (Fin v) =>
          isCovR cD.1 cR ∧ cR.sum w = kR cD.1 hg ∧
          ∀ z : Fin n × Fin n, z.1 ∉ rows → (z ∈ XR ↔ p z ∈ cR))).card
      else 0
  refine ⟨{cD : Finset (Fin v) // cD ∈ D.powerset}, inferInstance, Lf, Rf, ?_, ?_⟩
  · simp only [Fintype.card_coe, Finset.card_powerset]
    exact Nat.pow_le_pow_right (by omega) hDcard
  · intro X
    rw [hF X]
    let S_all := Finset.univ.filter (fun C : Finset (Fin v) =>
      (∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
      ∀ z, z ∈ X ↔ p z ∈ C)
    let SL : ∀ cD : {cD : Finset (Fin v) // cD ∈ D.powerset}, Finset (Finset (Fin v)) :=
      fun cD =>
        if hg : Good cD.1 then
          Finset.univ.filter (fun cL : Finset (Fin v) =>
            isCovL cD.1 cL ∧ cL.sum w = kL cD.1 hg ∧
            ∀ z : Fin n × Fin n, z.1 ∈ rows → (z ∈ leftPart rows X ↔ p z ∈ cL))
        else ∅
    let SR : ∀ cD : {cD : Finset (Fin v) // cD ∈ D.powerset}, Finset (Finset (Fin v)) :=
      fun cD =>
        if hg : Good cD.1 then
          Finset.univ.filter (fun cR : Finset (Fin v) =>
            isCovR cD.1 cR ∧ cR.sum w = kR cD.1 hg ∧
            ∀ z : Fin n × Fin n, z.1 ∉ rows → (z ∈ rightPart rows X ↔ p z ∈ cR))
        else ∅
    have hcard_eq : ∑ i : {cD : Finset (Fin v) // cD ∈ D.powerset},
        Lf i (leftPart rows X) * Rf i (rightPart rows X) =
        (Finset.univ.sigma (fun i => (SL i) ×ˢ (SR i))).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_product]
      dsimp only [Lf, Rf, SL, SR]
      split_ifs <;> simp
    rw [hcard_eq]
    refine Finset.card_bij
      (fun C _ =>
        ⟨⟨C ∩ D, Finset.mem_powerset.mpr Finset.inter_subset_right⟩, (C ∩ AL, C ∩ AR)⟩)
      ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rcases hC with ⟨hcov, hsum, hIC, hCO, hCX⟩
      have hCD_sub : C ∩ D ⊆ D := Finset.inter_subset_right
      have hCL_sub : C ∩ AL ⊆ AL := Finset.inter_subset_right
      have hCR_sub : C ∩ AR ⊆ AR := Finset.inter_subset_right
      have hC_eq : (C ∩ D) ∪ (C ∩ AL) ∪ (C ∩ AR) = C := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases hpart x with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
          · exact Or.inr ⟨hx, h3⟩
      have hcovD : isCovD (C ∩ D) := by
        refine ⟨hCD_sub, ?_, Finset.disjoint_of_subset_left Finset.inter_subset_left hCO, ?_⟩
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxI, hxD⟩
          exact Finset.mem_inter.mpr ⟨hIC hxI, hxD⟩
        · intro a ha b hb hab
          rcases hcov a b hab with h1 | h2
          · exact Or.inl (Finset.mem_inter.mpr ⟨h1, ha⟩)
          · exact Or.inr (Finset.mem_inter.mpr ⟨h2, hb⟩)
      have hcovL : isCovL (C ∩ D) (C ∩ AL) := by
        refine ⟨hCL_sub, ?_, Finset.disjoint_of_subset_left Finset.inter_subset_left hCO, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxI, hxL⟩
          exact Finset.mem_inter.mpr ⟨hIC hxI, hxL⟩
        · intro a ha b hb hab
          rcases hcov a b hab with h1 | h2
          · exact Or.inl (Finset.mem_inter.mpr ⟨h1, ha⟩)
          · exact Or.inr (Finset.mem_inter.mpr ⟨h2, hb⟩)
        · intro a ha d hd hab hdnot
          rcases hcov a d hab with h1 | h2
          · exact Finset.mem_inter.mpr ⟨h1, ha⟩
          · exact absurd (Finset.mem_inter.mpr ⟨h2, hd⟩) hdnot
      have hcovR : isCovR (C ∩ D) (C ∩ AR) := by
        refine ⟨hCR_sub, ?_, Finset.disjoint_of_subset_left Finset.inter_subset_left hCO, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxI, hxR⟩
          exact Finset.mem_inter.mpr ⟨hIC hxI, hxR⟩
        · intro a ha b hb hab
          rcases hcov a b hab with h1 | h2
          · exact Or.inl (Finset.mem_inter.mpr ⟨h1, ha⟩)
          · exact Or.inr (Finset.mem_inter.mpr ⟨h2, hb⟩)
        · intro a ha d hd hab hdnot
          rcases hcov a d hab with h1 | h2
          · exact Finset.mem_inter.mpr ⟨h1, ha⟩
          · exact absurd (Finset.mem_inter.mpr ⟨h2, hd⟩) hdnot
      have hsum_parts : (C ∩ D).sum w + (C ∩ AL).sum w + (C ∩ AR).sum w = K := by
        rw [← hsum_union _ _ _ hCD_sub hCL_sub hCR_sub, hC_eq, hsum]
      have hg : Good (C ∩ D) := ⟨hcovD, C ∩ AL, C ∩ AR, hcovL, hcovR, hsum_parts⟩
      have ⟨hwL, hwR⟩ := (hk_eq _ hg _ _ hcovL hcovR).mp hsum_parts
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, SL, SR,
        hg, ↓reduceDIte, Finset.mem_filter]
      refine ⟨⟨hcovL, hwL, ?_⟩, ⟨hcovR, hwR, ?_⟩⟩
      · intro z hz
        have hpL : p z ∈ AL := Finset.mem_sdiff.mpr ⟨(hpA z.1 z.2).mpr hz, hpD z⟩
        simpa [leftPart, hz, hpL] using hCX z
      · intro z hz
        have hpR : p z ∈ AR :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA => hz ((hpA z.1 z.2).mp hA)⟩, hpD z⟩
        simpa [rightPart, hz, hpR] using hCX z
    · intro C₁ _ C₂ _ h
      have h1 : C₁ ∩ D = C₂ ∩ D := congrArg (fun q => q.1.1) h
      have h23 : (C₁ ∩ AL, C₁ ∩ AR) = (C₂ ∩ AL, C₂ ∩ AR) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have h2 : C₁ ∩ AL = C₂ ∩ AL := congrArg Prod.fst h23
      have h3 : C₁ ∩ AR = C₂ ∩ AR := congrArg Prod.snd h23
      ext x
      rcases hpart x with hx | hx | hx
      · have := Finset.ext_iff.mp h1 x; simpa [hx] using this
      · have := Finset.ext_iff.mp h2 x; simpa [hx] using this
      · have := Finset.ext_iff.mp h3 x; simpa [hx] using this
    · rintro ⟨⟨cD, hcD⟩, ⟨cL, cR⟩⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, SL, SR] at hmem
      by_cases hg : Good cD
      · simp only [hg, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨⟨hcovL, hwL, hXL⟩, ⟨hcovR, hwR, hXR⟩⟩
        refine ⟨cD ∪ cL ∪ cR, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hcombine cD cL cR hg.1 hcovL hcovR, ?_, ?_, ?_, ?_⟩
          · rw [hsum_union cD cL cR hg.1.1 hcovL.1 hcovR.1]
            exact (hk_eq cD hg cL cR hcovL hcovR).mpr ⟨hwL, hwR⟩
          · intro x hxI
            rcases hpart x with hx | hx | hx
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hg.1.2.1 (Finset.mem_inter.mpr ⟨hxI, hx⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hcovL.2.1 (Finset.mem_inter.mpr ⟨hxI, hx⟩)))
            · exact Finset.mem_union_right _ (hcovR.2.1 (Finset.mem_inter.mpr ⟨hxI, hx⟩))
          · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
            exact ⟨⟨hg.1.2.2.1, hcovL.2.2.1⟩, hcovR.2.2.1⟩
          · intro z
            by_cases hz : z.1 ∈ rows
            · have hpL : p z ∈ AL := Finset.mem_sdiff.mpr ⟨(hpA z.1 z.2).mpr hz, hpD z⟩
              have hpNotD : p z ∉ cD := fun h => hpD z (hg.1.1 h)
              have hpNotR : p z ∉ cR := fun h => Finset.disjoint_left.mp hdisj_LR hpL (hcovR.1 h)
              have hleft : z ∈ X ↔ z ∈ leftPart rows X := by simp [leftPart, hz]
              rw [hleft, hXL z hz]
              simp [hpNotD, hpNotR]
            · have hpR : p z ∈ AR :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA => hz ((hpA z.1 z.2).mp hA)⟩, hpD z⟩
              have hpNotD : p z ∉ cD := fun h => hpD z (hg.1.1 h)
              have hpNotL : p z ∉ cL := fun h => Finset.disjoint_right.mp hdisj_LR hpR (hcovL.1 h)
              have hright : z ∈ X ↔ z ∈ rightPart rows X := by simp [rightPart, hz]
              rw [hright, hXR z hz]
              simp [hpNotD, hpNotL]
        · have heqD : (cD ∪ cL ∪ cR) ∩ D = cD := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(h1 | h2) | h3, hxD⟩
              · exact h1
              · exact absurd (hcovL.1 h2) (Finset.disjoint_left.mp hdisj_DL hxD)
              · exact absurd (hcovR.1 h3) (Finset.disjoint_left.mp hdisj_DR hxD)
            · intro h1; exact ⟨Or.inl (Or.inl h1), hg.1.1 h1⟩
          have heqL : (cD ∪ cL ∪ cR) ∩ AL = cL := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(h1 | h2) | h3, hxL⟩
              · exact absurd hxL (Finset.disjoint_left.mp hdisj_DL (hg.1.1 h1))
              · exact h2
              · exact absurd (hcovR.1 h3) (Finset.disjoint_left.mp hdisj_LR hxL)
            · intro h2; exact ⟨Or.inl (Or.inr h2), hcovL.1 h2⟩
          have heqR : (cD ∪ cL ∪ cR) ∩ AR = cR := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(h1 | h2) | h3, hxR⟩
              · exact absurd hxR (Finset.disjoint_left.mp hdisj_DR (hg.1.1 h1))
              · exact absurd hxR (Finset.disjoint_left.mp hdisj_LR (hcovL.1 h2))
              · exact h3
            · intro h3; exact ⟨Or.inr h3, hcovR.1 h3⟩
          refine Sigma.ext (Subtype.ext heqD) ?_
          exact heq_of_eq (Prod.ext heqL heqR)
      · simp only [hg, ↓reduceDIte, Finset.notMem_empty, false_and] at hmem

private lemma lower_bound_of_factor {n h : Nat} (W : Fin n → Fin n → Nat) (rows : Finset (Fin n))
    (F : Finset (Fin n × Fin n) → Nat)
    (ι : Type) [Fintype ι] (Lf Rf : ι → Finset (Fin n × Fin n) → Nat)
    (hι : Fintype.card ι ≤ 2 ^ h)
    (hF : ∀ X, F X = ∑ i : ι, Lf i (leftPart rows X) * Rf i (rightPart rows X)) :
    let target := fun X : Finset (Fin n × Fin n) =>
      ∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0
    let tail := fun S : Finset (Finset (Fin n)) =>
      ∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else massFn W π
    let err := fun F : Finset (Fin n × Fin n) → Nat =>
      ∑ X : Finset (Fin n × Fin n), ((target X - F X) + (F X - target X))
    ∃ S : Finset (Finset (Fin n)), S.card ≤ 2 ^ h ∧ tail S ≤ err F := by
  open Classical in
  let target : Finset (Fin n × Fin n) → Nat := fun X =>
    ∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0
  let tail : Finset (Finset (Fin n)) → Nat := fun S =>
    ∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else massFn W π
  let errTerm : Finset (Fin n × Fin n) → Nat := fun X => (target X - F X) + (F X - target X)
  let States : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => s.card = rows.card)
  let α : ι → Finset (Fin n) → Nat := fun i s => ∑ a : LEquiv rows s, Lf i (lWord a)
  let β : ι → Finset (Fin n) → Nat := fun i s => ∑ b : REquiv rows s, Rf i (rWord b)
  let heavy : ι → Finset (Fin n) → Prop := fun i s => ∑ t ∈ States.erase s, α i t < α i s
  have hheavy_uniq : ∀ i s₁ s₂, s₁ ∈ States → s₂ ∈ States → heavy i s₁ → heavy i s₂ → s₁ = s₂ := by
    intro i s₁ s₂ hs₁ hs₂ h1 h2
    by_contra hne
    have hle1 : α i s₂ ≤ ∑ t ∈ States.erase s₁, α i t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨Ne.symm hne, hs₂⟩)
    have hle2 : α i s₁ ≤ ∑ t ∈ States.erase s₂, α i t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hs₁⟩)
    omega
  let S : Finset (Finset (Fin n)) := States.filter (fun s => ∃ i : ι, heavy i s)
  have hS_card : S.card ≤ 2 ^ h := by
    have hle_ι : S.card ≤ Fintype.card ι := by
      let f : {s // s ∈ S} → ι := fun s => Classical.choose (Finset.mem_filter.mp s.2).2
      have hf : Function.Injective f := by
        intro s₁ s₂ heq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp s₁.2).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp s₂.2).2
        have h2' : heavy (f s₁) s₂.1 := by rw [heq]; exact h2
        exact Subtype.ext (hheavy_uniq (f s₁) s₁.1 s₂.1
          (Finset.mem_filter.mp s₁.2).1 (Finset.mem_filter.mp s₂.2).1 h1 h2')
      have hcard := Fintype.card_le_of_injective f hf
      simpa using hcard
    exact le_trans hle_ι hι
  refine ⟨S, hS_card, ?_⟩
  let Rest : Finset (Finset (Fin n)) := States \ S
  have hnot_heavy : ∀ i : ι, ∀ t ∈ Rest, α i t ≤ ∑ s ∈ States.erase t, α i s := by
    intro i t ht
    have htSt : t ∈ States := (Finset.mem_sdiff.mp ht).1
    have htNotS : t ∉ S := (Finset.mem_sdiff.mp ht).2
    have hnh : ¬ heavy i t := fun hh => htNotS (Finset.mem_filter.mpr ⟨htSt, ⟨i, hh⟩⟩)
    exact Nat.le_of_not_lt hnh
  have hF_pair : ∀ (s t : Finset (Fin n)) (a : LEquiv rows s) (b : REquiv rows t),
      F (lWord a ∪ rWord b) = ∑ i : ι, Lf i (lWord a) * Rf i (rWord b) := by
    intro s t a b
    rw [hF, leftPart_lWord_union_rWord, rightPart_lWord_union_rWord]
  have hsum_F_pair : ∀ s t : Finset (Fin n),
      ∑ a : LEquiv rows s, ∑ b : REquiv rows t, F (lWord a ∪ rWord b) =
      ∑ i : ι, α i s * β i t := by
    intro s t
    simp_rw [hF_pair, Finset.sum_comm (s := (Finset.univ : Finset (REquiv rows t)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [α, β]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hspill :
      ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t, F (lWord a ∪ rWord b) ≤
      ∑ t ∈ Rest, ∑ s ∈ States.erase t, ∑ a : LEquiv rows s, ∑ b : REquiv rows t,
        F (lWord a ∪ rWord b) := by
    refine Finset.sum_le_sum fun t ht => ?_
    rw [hsum_F_pair t t]
    simp_rw [hsum_F_pair]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right (β i t) (hnot_heavy i t ht)
  have htarget_perm : ∀ π : Equiv.Perm (Fin n), target (wordFn (fun j => π j)) = massFn W π := by
    intro π
    dsimp only [target]
    rw [Finset.sum_eq_single π]
    · simp
    · intro π' _ hne
      have hneW : wordFn (fun j => π' j) ≠ wordFn (fun j => π j) := fun heq =>
        hne (Equiv.ext (congrFun (wordFn_injective heq)))
      simp [hneW]
    · intro hmem; exact absurd (Finset.mem_univ π) hmem
  have htail_eq :
      tail S = ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t,
        target (lWord a ∪ rWord b) := by
    have hsum_glue :
        ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t, target (lWord a ∪ rWord b) =
        ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t, massFn W (glue a b) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [← wordFn_glue a b, htarget_perm]
    rw [hsum_glue]
    dsimp only [tail]
    have hfilt :
        (∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else massFn W π) =
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => stateFn rows π ∉ S),
          massFn W π := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hmem : stateFn rows π ∈ S <;> simp [hmem]
    rw [hfilt]
    let Dom := Rest.sigma (fun t => (Finset.univ : Finset (LEquiv rows t)).sigma
      (fun _ => (Finset.univ : Finset (REquiv rows t))))
    have hdom_sum :
        ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t, massFn W (glue a b) =
        ∑ q ∈ Dom, massFn W (glue q.2.1 q.2.2) := by
      dsimp only [Dom]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_sigma]
    rw [hdom_sum]
    refine Finset.sum_bij
      (fun π _ => ⟨stateFn rows π, ⟨leftOfPerm rows π, rightOfPerm rows π⟩⟩)
      ?_ ?_ ?_ ?_
    · intro π hπ
      have hnotS : stateFn rows π ∉ S := (Finset.mem_filter.mp hπ).2
      have hcard : (stateFn rows π).card = rows.card := by
        unfold stateFn
        exact Finset.card_image_of_injective rows π.injective
      have hmemR : stateFn rows π ∈ Rest :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, hnotS⟩
      simp [Dom, hmemR]
    · intro π₁ _ π₂ _ h
      have hglue := congrArg (fun q : Σ u, Σ _ : LEquiv rows u, REquiv rows u => glue q.2.1 q.2.2) h
      simpa only [glue_leftOfPerm_rightOfPerm] using hglue
    · rintro ⟨t, ⟨a, b⟩⟩ hq
      simp only [Dom, Finset.mem_sigma, Finset.mem_univ, and_true] at hq
      refine ⟨glue a b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, stateFn_glue]
        exact (Finset.mem_sdiff.mp hq).2
      · refine sigma_lr_ext _ _ _ _ (stateFn_glue a b) ?_ ?_
        · rintro ⟨j, hj⟩
          show glue a b j = (a ⟨j, hj⟩).1
          simp [glue, hj]
        · rintro ⟨j, hj⟩
          show glue a b j = (b ⟨j, hj⟩).1
          simp [glue, hj]
    · intro π _
      rw [glue_leftOfPerm_rightOfPerm]
  have hdiag_le :
      tail S ≤
      (∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t,
        (target (lWord a ∪ rWord b) - F (lWord a ∪ rWord b))) +
      (∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t,
        F (lWord a ∪ rWord b)) := by
    rw [htail_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    omega
  have hstep1 :
      tail S ≤
      (∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t,
        errTerm (lWord a ∪ rWord b)) +
      (∑ t ∈ Rest, ∑ s ∈ States.erase t, ∑ a : LEquiv rows s, ∑ b : REquiv rows t,
        errTerm (lWord a ∪ rWord b)) := by
    refine le_trans hdiag_le (Nat.add_le_add ?_ (le_trans hspill ?_))
    · refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => Nat.le_add_right _ _
    · refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s hs =>
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hst : s ≠ t := (Finset.mem_erase.mp hs).1
      have htz : target (lWord a ∪ rWord b) = 0 := by
        dsimp only [target]
        refine Finset.sum_eq_zero fun π _ => ?_
        simp [wordFn_ne_offdiag hst a b π]
      dsimp only [errTerm]
      rw [htz]
      omega
  let Didx := Rest.sigma (fun t => (Finset.univ : Finset (LEquiv rows t)).sigma
    (fun _ => (Finset.univ : Finset (REquiv rows t))))
  let Oidx := Rest.sigma (fun t => (States.erase t).sigma (fun s =>
    (Finset.univ : Finset (LEquiv rows s)).sigma
      (fun _ => (Finset.univ : Finset (REquiv rows t)))))
  let fD : (Σ t, Σ _ : LEquiv rows t, REquiv rows t) → Finset (Fin n × Fin n) :=
    fun q => lWord q.2.1 ∪ rWord q.2.2
  let fO : (Σ t, Σ s, Σ _ : LEquiv rows s, REquiv rows t) → Finset (Fin n × Fin n) :=
    fun q => lWord q.2.2.1 ∪ rWord q.2.2.2
  have hfD_inj : Function.Injective fD := by
    rintro ⟨t₁, a₁, b₁⟩ ⟨t₂, a₂, b₂⟩ h
    dsimp only [fD] at h
    have hl : lWord a₁ = lWord a₂ := by
      have := congrArg (leftPart rows) h
      simpa only [leftPart_lWord_union_rWord] using this
    have hr : rWord b₁ = rWord b₂ := by
      have := congrArg (rightPart rows) h
      simpa only [rightPart_lWord_union_rWord] using this
    have h1 : (⟨t₁, a₁⟩ : Σ s, LEquiv rows s) = ⟨t₂, a₂⟩ := lWord_injective_sigma hl
    have h2 : (⟨t₁, b₁⟩ : Σ s, REquiv rows s) = ⟨t₂, b₂⟩ := rWord_injective_sigma hr
    cases h1
    cases h2
    rfl
  have hfO_inj : Function.Injective fO := by
    rintro ⟨t₁, s₁, a₁, b₁⟩ ⟨t₂, s₂, a₂, b₂⟩ h
    dsimp only [fO] at h
    have hl : lWord a₁ = lWord a₂ := by
      have := congrArg (leftPart rows) h
      simpa only [leftPart_lWord_union_rWord] using this
    have hr : rWord b₁ = rWord b₂ := by
      have := congrArg (rightPart rows) h
      simpa only [rightPart_lWord_union_rWord] using this
    have h1 : (⟨s₁, a₁⟩ : Σ s, LEquiv rows s) = ⟨s₂, a₂⟩ := lWord_injective_sigma hl
    have h2 : (⟨t₁, b₁⟩ : Σ s, REquiv rows s) = ⟨t₂, b₂⟩ := rWord_injective_sigma hr
    cases h1
    cases h2
    rfl
  have hsumD :
      ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t, errTerm (lWord a ∪ rWord b) =
      ∑ X ∈ Didx.image fD, errTerm X := by
    rw [Finset.sum_image (fun x _ y _ h => hfD_inj h)]
    dsimp only [Didx, fD]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_sigma]
  have hsumO :
      ∑ t ∈ Rest, ∑ s ∈ States.erase t, ∑ a : LEquiv rows s, ∑ b : REquiv rows t,
        errTerm (lWord a ∪ rWord b) =
      ∑ X ∈ Oidx.image fO, errTerm X := by
    rw [Finset.sum_image (fun x _ y _ h => hfO_inj h)]
    dsimp only [Oidx, fO]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_sigma]
  have hdisjDO : Disjoint (Didx.image fD) (Oidx.image fO) := by
    rw [Finset.disjoint_left]
    intro X hXD hXO
    rcases Finset.mem_image.mp hXD with ⟨⟨t₁, a₁, b₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hXO with ⟨⟨t₂, s₂, a₂, b₂⟩, hqO, heq⟩
    have hst : s₂ ≠ t₂ := by
      simp only [Oidx, Finset.mem_sigma, Finset.mem_erase] at hqO
      exact hqO.2.1.1
    dsimp only [fD, fO] at heq
    have hl : lWord a₂ = lWord a₁ := by
      have := congrArg (leftPart rows) heq
      simpa only [leftPart_lWord_union_rWord] using this
    have hr : rWord b₂ = rWord b₁ := by
      have := congrArg (rightPart rows) heq
      simpa only [rightPart_lWord_union_rWord] using this
    have h1' : (⟨s₂, a₂⟩ : Σ s, LEquiv rows s) = ⟨t₁, a₁⟩ := lWord_injective_sigma hl
    have h2' : (⟨t₂, b₂⟩ : Σ s, REquiv rows s) = ⟨t₁, b₁⟩ := rWord_injective_sigma hr
    have h1 : s₂ = t₁ := congrArg Sigma.fst h1'
    have h2 : t₂ = t₁ := congrArg Sigma.fst h2'
    exact hst (h1.trans h2.symm)
  refine le_trans hstep1 ?_
  rw [hsumD, hsumO, ← Finset.sum_union hdisjDO]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

private inductive VRaw (h n : Nat) (TL TR : Type) where
  | cut (i : Fin h)
  | compL (i : Fin h)
  | compR (i : Fin h)
  | port (z : Fin n × Fin n)
  | qL (t : TL)
  | qR (t : TR)
deriving DecidableEq

private def vRawEquiv (h n : Nat) (TL TR : Type) :
    VRaw h n TL TR ≃ Fin h ⊕ Fin h ⊕ Fin h ⊕ (Fin n × Fin n) ⊕ TL ⊕ TR where
  toFun
    | .cut i => Sum.inl i
    | .compL i => Sum.inr (Sum.inl i)
    | .compR i => Sum.inr (Sum.inr (Sum.inl i))
    | .port z => Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))
    | .qL t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))
    | .qR t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t))))
  invFun
    | Sum.inl i => .cut i
    | Sum.inr (Sum.inl i) => .compL i
    | Sum.inr (Sum.inr (Sum.inl i)) => .compR i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) => .port z
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) => .qL t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))) => .qR t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | (i | (i | (z | (t | t)))) <;> rfl

private lemma transport_host {n h : Nat} (rows : Finset (Fin n)) (F : Finset (Fin n × Fin n) → Nat)
    (V : Type) [Fintype V] (K : Nat) (G0 : SimpleGraph V) (w0 : V → Nat)
    (p0 : Fin n × Fin n → V) (D0 A0 : Finset V)
    (hp_inj : Function.Injective p0)
    (hDcard : D0.card ≤ h)
    (hpD : ∀ z, p0 z ∉ D0)
    (hpA : ∀ j c, p0 (j, c) ∈ A0 ↔ j ∈ rows)
    (hsep : ∀ a b, G0.Adj a b → a ∉ D0 → b ∉ D0 → (a ∈ A0 ↔ b ∈ A0))
    (hw_pos : ∀ u, 0 < w0 u)
    (hw_port : ∀ z, w0 (p0 z) = 1)
    (hKex : ∃ C : Finset V, (∀ a b, G0.Adj a b → a ∈ C ∨ b ∈ C) ∧ C.sum w0 = K)
    (hKmin : ∀ C : Finset V, (∀ a b, G0.Adj a b → a ∈ C ∨ b ∈ C) → K ≤ C.sum w0)
    (hF : open Classical in ∀ X, F X = (Finset.univ.filter (fun C : Finset V =>
      (∀ a b, G0.Adj a b → a ∈ C ∨ b ∈ C) ∧ C.sum w0 = K ∧ ∀ z, z ∈ X ↔ p0 z ∈ C)).card) :
    hostRel (h := h) rows true F := by
  open Classical in
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G : SimpleGraph (Fin (Fintype.card V)) := G0.comap e.symm
  let w : Fin (Fintype.card V) → Nat := fun u => w0 (e.symm u)
  let p : Fin n × Fin n → Fin (Fintype.card V) := fun z => e (p0 z)
  let D : Finset (Fin (Fintype.card V)) := D0.map e.toEmbedding
  let A : Finset (Fin (Fintype.card V)) := A0.map e.toEmbedding
  have hcov_iff : ∀ C : Finset (Fin (Fintype.card V)),
      (∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C) ↔
      (∀ a b, G0.Adj a b → a ∈ C.map e.symm.toEmbedding ∨ b ∈ C.map e.symm.toEmbedding) := by
    intro C
    constructor
    · intro hcov a b hab
      have h' := hcov (e a) (e b) (by simpa [G] using hab)
      simpa [Finset.mem_map] using h'
    · intro hcov a b hab
      have h' := hcov (e.symm a) (e.symm b) hab
      simpa [Finset.mem_map] using h'
  have hsum_map : ∀ C : Finset (Fin (Fintype.card V)),
      C.sum w = (C.map e.symm.toEmbedding).sum w0 := by
    intro C
    rw [Finset.sum_map]
    rfl
  refine ⟨Fintype.card V, K, G, w, p, ∅, ∅, D, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z₁ z₂ hz
    exact hp_inj (e.injective hz)
  · rw [Finset.card_map]
    exact hDcard
  · intro z hz
    rcases Finset.mem_map.mp hz with ⟨u, hu, he⟩
    have := e.injective he
    exact hpD z (this ▸ hu)
  · intro j c
    simp only [A, p, Finset.mem_map, Equiv.toEmbedding_apply, e.injective.eq_iff, exists_eq_right]
    exact hpA j c
  · intro a b hab haD hbD
    have haD0 : e.symm a ∉ D0 := fun h0 => haD (Finset.mem_map.mpr ⟨e.symm a, h0, e.apply_symm_apply a⟩)
    have hbD0 : e.symm b ∉ D0 := fun h0 => hbD (Finset.mem_map.mpr ⟨e.symm b, h0, e.apply_symm_apply b⟩)
    have hA_iff : ∀ x, x ∈ A ↔ e.symm x ∈ A0 := by
      intro x
      simp only [A, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; simpa using hu
      · intro hu; exact ⟨e.symm x, hu, e.apply_symm_apply x⟩
    rw [hA_iff, hA_iff]
    exact hsep (e.symm a) (e.symm b) hab haD0 hbD0
  · intro _
    refine ⟨rfl, rfl, fun z => hw_pos (e.symm z), fun z => ?_⟩
    dsimp only [w, p]
    rw [e.symm_apply_apply]
    exact hw_port z
  · rcases hKex with ⟨C, hcov, hsum⟩
    refine ⟨C.map e.toEmbedding, ?_, ?_⟩
    · dsimp only
      rw [hcov_iff, map_equiv_symm]
      exact hcov
    · rw [hsum_map, map_equiv_symm]
      exact hsum
  · intro C hcov
    rw [hsum_map]
    exact hKmin _ ((hcov_iff C).mp hcov)
  · intro X
    rw [hF X]
    refine Finset.card_bij (fun C _ => C.map e.toEmbedding) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      refine ⟨(hcov_iff _).mpr (by rw [map_equiv_symm]; exact hC.1),
        by rw [hsum_map, map_equiv_symm]; exact hC.2.1,
        Finset.empty_subset _, Finset.disjoint_empty_right _, ?_⟩
      intro z
      simp only [p, Finset.mem_map, Equiv.toEmbedding_apply, e.injective.eq_iff, exists_eq_right]
      exact hC.2.2 z
    · intro C₁ _ C₂ _ hEq
      have := congrArg (fun s => s.map e.symm.toEmbedding) hEq
      rwa [map_equiv_symm, map_equiv_symm] at this
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      refine ⟨C.map e.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(hcov_iff C).mp hC.1, by rw [← hsum_map]; exact hC.2.1, ?_⟩
        intro z
        have hz := hC.2.2.2.2 z
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · intro hzX
          exact ⟨p z, hz.mp hzX, e.symm_apply_apply (p0 z)⟩
        · rintro ⟨u, huC, hu⟩
          have : u = p z := by
            have := congrArg e hu
            rwa [e.apply_symm_apply] at this
          exact hz.mpr (this ▸ huC)
      · exact map_equiv_symm e.symm C

private lemma buildHostTrue {n h : Nat} (W : Fin n → Fin n → Nat) (rows : Finset (Fin n))
    (S : Finset (Finset (Fin n))) (hScard : S.card ≤ 2 ^ h)
    (hposS : ∃ π : Equiv.Perm (Fin n), 0 < massFn W π ∧ stateFn rows π ∈ S) :
    hostRel (h := h) rows true (fun X =>
      ∑ π : Equiv.Perm (Fin n),
        if wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S then massFn W π else 0) := by
  open Classical in
  let S' : Finset (Finset (Fin n)) :=
    S.filter (fun s => ∃ π : Equiv.Perm (Fin n), 0 < massFn W π ∧ stateFn rows π = s)
  have hS'card : Fintype.card {s // s ∈ S'} ≤ Fintype.card (Fin h → Bool) := by
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact le_trans (Finset.card_filter_le _ _) hScard
  have hemb : Nonempty ({s // s ∈ S'} ↪ (Fin h → Bool)) :=
    Function.Embedding.nonempty_of_card_le hS'card
  let code : {s // s ∈ S'} ↪ (Fin h → Bool) := Classical.choice hemb
  let TL := Σ (s : {s // s ∈ S'}) (a : LEquiv rows s.1), Fin (multL W a)
  let TR := Σ (s : {s // s ∈ S'}) (b : REquiv rows s.1), Fin (multR W b)
  have hTL_ne : Nonempty TL := by
    rcases hposS with ⟨π, hpos, hmemS⟩
    have hmemS' : stateFn rows π ∈ S' := Finset.mem_filter.mpr ⟨hmemS, π, hpos, rfl⟩
    have hm : massFn W π = multL W (leftOfPerm rows π) * multR W (rightOfPerm rows π) := by
      rw [← massFn_glue, glue_leftOfPerm_rightOfPerm]
    have hposL : 0 < multL W (leftOfPerm rows π) := by
      by_contra h0
      have : multL W (leftOfPerm rows π) = 0 := by omega
      rw [this, zero_mul] at hm
      omega
    exact ⟨⟨⟨stateFn rows π, hmemS'⟩, leftOfPerm rows π, ⟨0, hposL⟩⟩⟩
  have hTR_ne : Nonempty TR := by
    rcases hposS with ⟨π, hpos, hmemS⟩
    have hmemS' : stateFn rows π ∈ S' := Finset.mem_filter.mpr ⟨hmemS, π, hpos, rfl⟩
    have hm : massFn W π = multL W (leftOfPerm rows π) * multR W (rightOfPerm rows π) := by
      rw [← massFn_glue, glue_leftOfPerm_rightOfPerm]
    have hposR : 0 < multR W (rightOfPerm rows π) := by
      by_contra h0
      have : multR W (rightOfPerm rows π) = 0 := by omega
      rw [this, mul_zero] at hm
      omega
    exact ⟨⟨⟨stateFn rows π, hmemS'⟩, rightOfPerm rows π, ⟨0, hposR⟩⟩⟩
  have hML_pos : 1 ≤ Fintype.card TL := Fintype.card_pos_iff.mpr hTL_ne
  have hMR_pos : 1 ≤ Fintype.card TR := Fintype.card_pos_iff.mpr hTR_ne
  let V := VRaw h n TL TR
  let _ : Fintype V := Fintype.ofEquiv _ (vRawEquiv h n TL TR).symm
  let adj0 : V → V → Prop := fun u₁ u₂ =>
    match u₁, u₂ with
    | .cut i, .compL j => i = j
    | .compL i, .cut j => i = j
    | .cut i, .compR j => i = j
    | .compR i, .cut j => i = j
    | .qL t₁, .qL t₂ => t₁ ≠ t₂
    | .qR t₁, .qR t₂ => t₁ ≠ t₂
    | .qL t, .port z => z ∈ lWord t.2.1
    | .port z, .qL t => z ∈ lWord t.2.1
    | .qR t, .port z => z ∈ rWord t.2.1
    | .port z, .qR t => z ∈ rWord t.2.1
    | .qL t, .cut i => code t.1 i = true
    | .cut i, .qL t => code t.1 i = true
    | .qL t, .compL i => code t.1 i = false
    | .compL i, .qL t => code t.1 i = false
    | .qR t, .cut i => code t.1 i = true
    | .cut i, .qR t => code t.1 i = true
    | .qR t, .compR i => code t.1 i = false
    | .compR i, .qR t => code t.1 i = false
    | _, _ => False
  let G0 : SimpleGraph V := {
    Adj := adj0
    symm := ⟨fun u₁ u₂ h => by
      cases u₁ <;> cases u₂ <;> simp only [adj0] at h ⊢ <;>
        first | exact h | exact h.symm | exact Ne.symm h⟩
    loopless := ⟨fun u => by cases u <;> simp [adj0]⟩
  }
  let w0 : V → Nat := fun u =>
    match u with
    | .cut _ => 2
    | .compL _ => 1
    | .compR _ => 1
    | .port _ => 1
    | .qL _ => n + 1
    | .qR _ => n + 1
  let B : Nat := n + 1
  let K : Nat := (Fintype.card TL - 1) * B + (Fintype.card TR - 1) * B + 2 * h + n
  let cover0 : Finset V → Prop := fun C => ∀ a b, G0.Adj a b → a ∈ C ∨ b ∈ C
  let D0 : Finset V := Finset.univ.image VRaw.cut
  let A0 : Finset V :=
    Finset.univ.filter (fun u : V =>
      match u with
      | .compL _ => True
      | .qL _ => True
      | .port z => z.1 ∈ rows
      | _ => False)
  have hsum_decomp : ∀ C : Finset V,
      C.sum w0 =
      (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card * B +
      (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card * B +
      (∑ i : Fin h,
        ((if VRaw.cut i ∈ C then 2 else 0) +
         (if VRaw.compL i ∈ C then 1 else 0) +
         (if VRaw.compR i ∈ C then 1 else 0))) +
      (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ C)).card +
      (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ C)).card := by
    intro C
    have h1 : C.sum w0 = ∑ u : V, if u ∈ C then w0 u else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext u; simp
    rw [h1]
    have hsplit : ∑ u : V, (if u ∈ C then w0 u else 0) =
        (∑ i : Fin h, if VRaw.cut i ∈ C then w0 (.cut i) else 0) +
        (∑ i : Fin h, if VRaw.compL i ∈ C then w0 (.compL i) else 0) +
        (∑ i : Fin h, if VRaw.compR i ∈ C then w0 (.compR i) else 0) +
        (∑ z : Fin n × Fin n, if VRaw.port z ∈ C then w0 (.port z) else 0) +
        (∑ t : TL, if VRaw.qL t ∈ C then w0 (.qL t) else 0) +
        (∑ t : TR, if VRaw.qR t ∈ C then w0 (.qR t) else 0) := by
      rw [← (vRawEquiv h n TL TR).symm.sum_comp]
      simp only [Fintype.sum_sum_type, vRawEquiv, Equiv.coe_fn_symm_mk]
      ac_rfl
    rw [hsplit]
    have hcut :
        (∑ i : Fin h, if VRaw.cut i ∈ C then w0 (.cut i) else 0) +
        (∑ i : Fin h, if VRaw.compL i ∈ C then w0 (.compL i) else 0) +
        (∑ i : Fin h, if VRaw.compR i ∈ C then w0 (.compR i) else 0) =
        ∑ i : Fin h, ((if VRaw.cut i ∈ C then 2 else 0) +
          (if VRaw.compL i ∈ C then 1 else 0) + (if VRaw.compR i ∈ C then 1 else 0)) := by
      simp only [w0, ← Finset.sum_add_distrib]
    have hqL : (∑ t : TL, if VRaw.qL t ∈ C then w0 (.qL t) else 0) =
        (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card * B := by
      rw [← Finset.sum_filter]
      simp [w0, B]
    have hqR : (∑ t : TR, if VRaw.qR t ∈ C then w0 (.qR t) else 0) =
        (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card * B := by
      rw [← Finset.sum_filter]
      simp [w0, B]
    have hport : (∑ z : Fin n × Fin n, if VRaw.port z ∈ C then w0 (.port z) else 0) =
        (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ C)).card +
        (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ C)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin n × Fin n => z.1 ∈ rows)]
      simp only [w0, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
    rw [hcut, hqL, hqR, hport]
    omega
  have hcut_ge2 : ∀ C : Finset V, cover0 C → ∀ i : Fin h,
      2 ≤ (if VRaw.cut i ∈ C then 2 else 0) +
          (if VRaw.compL i ∈ C then 1 else 0) +
          (if VRaw.compR i ∈ C then 1 else 0) := by
    intro C hcov i
    by_cases hci : VRaw.cut i ∈ C
    · simp only [hci, ↓reduceIte]; split_ifs <;> omega
    · have hL : VRaw.compL i ∈ C := by
        rcases hcov (.cut i) (.compL i) rfl with h1 | h2
        · exact absurd h1 hci
        · exact h2
      have hR : VRaw.compR i ∈ C := by
        rcases hcov (.cut i) (.compR i) rfl with h1 | h2
        · exact absurd h1 hci
        · exact h2
      simp [hci, hL, hR]
  have hcut_sum_ge : ∀ C : Finset V, cover0 C →
      2 * h ≤ ∑ i : Fin h,
        ((if VRaw.cut i ∈ C then 2 else 0) +
         (if VRaw.compL i ∈ C then 1 else 0) +
         (if VRaw.compR i ∈ C then 1 else 0)) := by
    intro C hcov
    calc 2 * h = ∑ _i : Fin h, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hcut_ge2 C hcov i
  have hqL_ge : ∀ C : Finset V, cover0 C →
      Fintype.card TL - 1 ≤ (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card := by
    intro C hcov
    have hmiss : (Finset.univ.filter (fun t : TL => VRaw.qL t ∉ C)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      by_contra hne
      rcases hcov (.qL t₁) (.qL t₂) hne with h1 | h2
      · exact (Finset.mem_filter.mp ht₁).2 h1
      · exact (Finset.mem_filter.mp ht₂).2 h2
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset TL))
      (fun t : TL => VRaw.qL t ∈ C)
    simp only [Finset.card_univ] at htot
    omega
  have hqR_ge : ∀ C : Finset V, cover0 C →
      Fintype.card TR - 1 ≤ (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card := by
    intro C hcov
    have hmiss : (Finset.univ.filter (fun t : TR => VRaw.qR t ∉ C)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      by_contra hne
      rcases hcov (.qR t₁) (.qR t₂) hne with h1 | h2
      · exact (Finset.mem_filter.mp ht₁).2 h1
      · exact (Finset.mem_filter.mp ht₂).2 h2
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset TR))
      (fun t : TR => VRaw.qR t ∈ C)
    simp only [Finset.card_univ] at htot
    omega
  have hK0_min : ∀ C : Finset V, cover0 C → K ≤ C.sum w0 := by
    intro C hcov
    rw [hsum_decomp C]
    have hL := hqL_ge C hcov
    have hR := hqR_ge C hcov
    have hcut := hcut_sum_ge C hcov
    by_cases hLfull : (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card = Fintype.card TL
    · have hLmul : (Fintype.card TL - 1) * B + B = Fintype.card TL * B := by
        calc (Fintype.card TL - 1) * B + B = (Fintype.card TL - 1 + 1) * B := by ring
          _ = Fintype.card TL * B := by rw [Nat.sub_add_cancel hML_pos]
      have hRmul : (Fintype.card TR - 1) * B ≤
          (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card * B := Nat.mul_le_mul_right B hR
      rw [hLfull]
      dsimp only [K, B] at hLmul hRmul ⊢
      omega
    · by_cases hRfull : (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card = Fintype.card TR
      · have hRmul : (Fintype.card TR - 1) * B + B = Fintype.card TR * B := by
          calc (Fintype.card TR - 1) * B + B = (Fintype.card TR - 1 + 1) * B := by ring
            _ = Fintype.card TR * B := by rw [Nat.sub_add_cancel hMR_pos]
        have hLmul : (Fintype.card TL - 1) * B ≤
            (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card * B := Nat.mul_le_mul_right B hL
        rw [hRfull]
        dsimp only [K, B] at hRmul hLmul ⊢
        omega
      · have hmissL : (Finset.univ.filter (fun t : TL => VRaw.qL t ∉ C)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset TL))
            (fun t : TL => VRaw.qL t ∈ C)
          rw [hemp, Finset.card_empty, Nat.add_zero, Finset.card_univ] at htot
          exact hLfull htot
        have hmissR : (Finset.univ.filter (fun t : TR => VRaw.qR t ∉ C)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset TR))
            (fun t : TR => VRaw.qR t ∈ C)
          rw [hemp, Finset.card_empty, Nat.add_zero, Finset.card_univ] at htot
          exact hRfull htot
        rcases hmissL with ⟨tL, htL⟩
        rcases hmissR with ⟨tR, htR⟩
        have htL_not : VRaw.qL tL ∉ C := (Finset.mem_filter.mp htL).2
        have htR_not : VRaw.qR tR ∉ C := (Finset.mem_filter.mp htR).2
        have hsubL : lWord tL.2.1 ⊆ Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ C) := by
          intro z hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_lWord tL.2.1 z).mp hz |>.1, ?_⟩
          rcases hcov (.qL tL) (.port z) hz with h1 | h2
          · exact absurd h1 htL_not
          · exact h2
        have hsubR : rWord tR.2.1 ⊆ Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ C) := by
          intro z hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_rWord tR.2.1 z).mp hz |>.1, ?_⟩
          rcases hcov (.qR tR) (.port z) hz with h1 | h2
          · exact absurd h1 htR_not
          · exact h2
        have hpL : rows.card ≤ (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ C)).card := by
          rw [← lWord_card tL.2.1]; exact Finset.card_le_card hsubL
        have hpR : n - rows.card ≤ (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ C)).card := by
          rw [← rWord_card tR.2.1]; exact Finset.card_le_card hsubR
        have hrows_le : rows.card ≤ n := by simpa using Finset.card_le_univ rows
        have hLmul : (Fintype.card TL - 1) * B ≤
            (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card * B := Nat.mul_le_mul_right B hL
        have hRmul : (Fintype.card TR - 1) * B ≤
            (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card * B := Nat.mul_le_mul_right B hR
        dsimp only [K]
        omega
  let mkCover : TL → TR → Finset V := fun tL tR =>
    Finset.univ.filter (fun u : V =>
      match u with
      | .cut i => code tL.1 i = true
      | .compL i => code tL.1 i = false
      | .compR i => code tL.1 i = false
      | .port z => z ∈ lWord tL.2.1 ∪ rWord tR.2.1
      | .qL t => t ≠ tL
      | .qR t => t ≠ tR)
  have hmk_valid : ∀ (tL : TL) (tR : TR), tL.1 = tR.1 →
      cover0 (mkCover tL tR) ∧ (mkCover tL tR).sum w0 = K := by
    intro tL tR hst
    have hcov : cover0 (mkCover tL tR) := by
      intro a b hab
      rcases a with i | i | i | z | t | t <;> rcases b with j | j | j | w | u | u <;>
        dsimp only [G0, adj0] at hab <;> try exact False.elim hab
      · subst hab; by_cases hc : code tL.1 i = true
        · left; simp [mkCover, hc]
        · right; simp [mkCover, Bool.eq_false_iff.mpr hc]
      · subst hab; by_cases hc : code tL.1 i = true
        · left; simp [mkCover, hc]
        · right; simp [mkCover, Bool.eq_false_iff.mpr hc]
      · by_cases ht : u = tL
        · subst ht; left; simp [mkCover, hab]
        · right; simp [mkCover, ht]
      · by_cases ht : u = tR
        · subst ht; left; simp [mkCover, hst, hab]
        · right; simp [mkCover, ht]
      · subst hab; by_cases hc : code tL.1 i = true
        · right; simp [mkCover, hc]
        · left; simp [mkCover, Bool.eq_false_iff.mpr hc]
      · by_cases ht : u = tL
        · subst ht; left; simp [mkCover, hab]
        · right; simp [mkCover, ht]
      · subst hab; by_cases hc : code tL.1 i = true
        · right; simp [mkCover, hc]
        · left; simp [mkCover, Bool.eq_false_iff.mpr hc]
      · by_cases ht : u = tR
        · subst ht; left; simp [mkCover, hst, hab]
        · right; simp [mkCover, ht]
      · by_cases ht : u = tL
        · subst ht; left; simp [mkCover, hab]
        · right; simp [mkCover, ht]
      · by_cases ht : u = tR
        · subst ht; left; simp [mkCover, hab]
        · right; simp [mkCover, ht]
      · by_cases ht : t = tL
        · subst ht; right; simp [mkCover, hab]
        · left; simp [mkCover, ht]
      · by_cases ht : t = tL
        · subst ht; right; simp [mkCover, hab]
        · left; simp [mkCover, ht]
      · by_cases ht : t = tL
        · subst ht; right; simp [mkCover, hab]
        · left; simp [mkCover, ht]
      · by_cases ht : t = tL
        · subst ht; right; simp [mkCover, Ne.symm hab]
        · left; simp [mkCover, ht]
      · by_cases ht : t = tR
        · subst ht; right; simp [mkCover, hst, hab]
        · left; simp [mkCover, ht]
      · by_cases ht : t = tR
        · subst ht; right; simp [mkCover, hst, hab]
        · left; simp [mkCover, ht]
      · by_cases ht : t = tR
        · subst ht; right; simp [mkCover, hab]
        · left; simp [mkCover, ht]
      · by_cases ht : t = tR
        · subst ht; right; simp [mkCover, Ne.symm hab]
        · left; simp [mkCover, ht]
    refine ⟨hcov, ?_⟩
    rw [hsum_decomp (mkCover tL tR)]
    have hqL : (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ mkCover tL tR)).card = Fintype.card TL - 1 := by
      have : Finset.univ.filter (fun t : TL => VRaw.qL t ∈ mkCover tL tR) = Finset.univ.erase tL := by
        ext t; simp [mkCover]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ tL), Finset.card_univ]
    have hqR : (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ mkCover tL tR)).card = Fintype.card TR - 1 := by
      have : Finset.univ.filter (fun t : TR => VRaw.qR t ∈ mkCover tL tR) = Finset.univ.erase tR := by
        ext t; simp [mkCover]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ tR), Finset.card_univ]
    have hcut : (∑ i : Fin h,
        ((if VRaw.cut i ∈ mkCover tL tR then 2 else 0) +
         (if VRaw.compL i ∈ mkCover tL tR then 1 else 0) +
         (if VRaw.compR i ∈ mkCover tL tR then 1 else 0))) = 2 * h := by
      have heach : ∀ i : Fin h,
          (if VRaw.cut i ∈ mkCover tL tR then 2 else 0) +
          (if VRaw.compL i ∈ mkCover tL tR then 1 else 0) +
          (if VRaw.compR i ∈ mkCover tL tR then 1 else 0) = 2 := by
        intro i
        cases hc : code tL.1 i <;> simp [mkCover, hc]
      simp [heach, Nat.mul_comm]
    have hpL : (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ mkCover tL tR)).card =
        rows.card := by
      have : Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ mkCover tL tR) =
          lWord tL.2.1 := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkCover, Finset.mem_union]
        constructor
        · rintro ⟨hzr, h1 | h2⟩
          · exact h1
          · exact absurd hzr ((mem_rWord tR.2.1 z).mp h2).1
        · intro h1
          exact ⟨((mem_lWord tL.2.1 z).mp h1).1, Or.inl h1⟩
      rw [this, lWord_card]
    have hpR : (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ mkCover tL tR)).card =
        n - rows.card := by
      have : Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ mkCover tL tR) =
          rWord tR.2.1 := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkCover, Finset.mem_union]
        constructor
        · rintro ⟨hzr, h1 | h2⟩
          · exact absurd ((mem_lWord tL.2.1 z).mp h1).1 hzr
          · exact h2
        · intro h2
          exact ⟨((mem_rWord tR.2.1 z).mp h2).1, Or.inr h2⟩
      rw [this, rWord_card]
    have hrows_le : rows.card ≤ n := by simpa using Finset.card_le_univ rows
    rw [hqL, hqR, hcut, hpL, hpR]
    dsimp only [K]
    omega
  have hchar : ∀ C : Finset V, cover0 C ∧ C.sum w0 = K ↔
      ∃ tL : TL, ∃ tR : TR, tL.1 = tR.1 ∧ C = mkCover tL tR := by
    intro C
    constructor
    · rintro ⟨hcov, hsum⟩
      rw [hsum_decomp C] at hsum
      have hLge := hqL_ge C hcov
      have hRge := hqR_ge C hcov
      have hcutge := hcut_sum_ge C hcov
      have hLnotfull : (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card ≠ Fintype.card TL := by
        intro hfull
        have hLmul : (Fintype.card TL - 1) * B + B = Fintype.card TL * B := by
          calc (Fintype.card TL - 1) * B + B = (Fintype.card TL - 1 + 1) * B := by ring
            _ = Fintype.card TL * B := by rw [Nat.sub_add_cancel hML_pos]
        have hRmul : (Fintype.card TR - 1) * B ≤
            (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card * B := Nat.mul_le_mul_right B hRge
        rw [hfull] at hsum
        dsimp only [K, B] at hsum hLmul hRmul
        omega
      have hRnotfull : (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card ≠ Fintype.card TR := by
        intro hfull
        have hRmul : (Fintype.card TR - 1) * B + B = Fintype.card TR * B := by
          calc (Fintype.card TR - 1) * B + B = (Fintype.card TR - 1 + 1) * B := by ring
            _ = Fintype.card TR * B := by rw [Nat.sub_add_cancel hMR_pos]
        have hLmul : (Fintype.card TL - 1) * B ≤
            (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card * B := Nat.mul_le_mul_right B hLge
        rw [hfull] at hsum
        dsimp only [K, B] at hsum hRmul hLmul
        omega
      have hLcard_eq : (Finset.univ.filter (fun t : TL => VRaw.qL t ∈ C)).card = Fintype.card TL - 1 := by
        have hle := Finset.card_filter_le Finset.univ (fun t : TL => VRaw.qL t ∈ C)
        simp only [Finset.card_univ] at hle
        omega
      have hRcard_eq : (Finset.univ.filter (fun t : TR => VRaw.qR t ∈ C)).card = Fintype.card TR - 1 := by
        have hle := Finset.card_filter_le Finset.univ (fun t : TR => VRaw.qR t ∈ C)
        simp only [Finset.card_univ] at hle
        omega
      have hmissL_card : (Finset.univ.filter (fun t : TL => VRaw.qL t ∉ C)).card = 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset TL))
          (fun t : TL => VRaw.qL t ∈ C)
        simp only [Finset.card_univ, hLcard_eq] at htot
        omega
      have hmissR_card : (Finset.univ.filter (fun t : TR => VRaw.qR t ∉ C)).card = 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset TR))
          (fun t : TR => VRaw.qR t ∈ C)
        simp only [Finset.card_univ, hRcard_eq] at htot
        omega
      rcases Finset.card_eq_one.mp hmissL_card with ⟨tL, htL_eq⟩
      rcases Finset.card_eq_one.mp hmissR_card with ⟨tR, htR_eq⟩
      have hqL_iff : ∀ t : TL, VRaw.qL t ∈ C ↔ t ≠ tL := by
        intro t
        have : t ∈ Finset.univ.filter (fun t : TL => VRaw.qL t ∉ C) ↔ t = tL := by
          rw [htL_eq, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        tauto
      have hqR_iff : ∀ t : TR, VRaw.qR t ∈ C ↔ t ≠ tR := by
        intro t
        have : t ∈ Finset.univ.filter (fun t : TR => VRaw.qR t ∉ C) ↔ t = tR := by
          rw [htR_eq, Finset.mem_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        tauto
      have htL_not : VRaw.qL tL ∉ C := by rw [hqL_iff]; exact not_not.mpr rfl
      have htR_not : VRaw.qR tR ∉ C := by rw [hqR_iff]; exact not_not.mpr rfl
      have hsubL : lWord tL.2.1 ⊆ Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ C) := by
        intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_lWord tL.2.1 z).mp hz |>.1, ?_⟩
        rcases hcov (.qL tL) (.port z) hz with h1 | h2
        · exact absurd h1 htL_not
        · exact h2
      have hsubR : rWord tR.2.1 ⊆ Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ C) := by
        intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_rWord tR.2.1 z).mp hz |>.1, ?_⟩
        rcases hcov (.qR tR) (.port z) hz with h1 | h2
        · exact absurd h1 htR_not
        · exact h2
      have hpL_ge : rows.card ≤ (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ C)).card := by
        rw [← lWord_card tL.2.1]; exact Finset.card_le_card hsubL
      have hpR_ge : n - rows.card ≤ (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ C)).card := by
        rw [← rWord_card tR.2.1]; exact Finset.card_le_card hsubR
      have hrows_le : rows.card ≤ n := by simpa using Finset.card_le_univ rows
      rw [hLcard_eq, hRcard_eq] at hsum
      have hcut_eq : (∑ i : Fin h,
          ((if VRaw.cut i ∈ C then 2 else 0) +
           (if VRaw.compL i ∈ C then 1 else 0) +
           (if VRaw.compR i ∈ C then 1 else 0))) = 2 * h := by
        dsimp only [K] at hsum; omega
      have hpL_eq : (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ C)).card = rows.card := by
        dsimp only [K] at hsum; omega
      have hpR_eq : (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ C)).card = n - rows.card := by
        dsimp only [K] at hsum; omega
      have hsetL : Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows ∧ VRaw.port z ∈ C) = lWord tL.2.1 :=
        (Finset.eq_of_subset_of_card_le hsubL (by rw [lWord_card, hpL_eq])).symm
      have hsetR : Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∉ rows ∧ VRaw.port z ∈ C) = rWord tR.2.1 :=
        (Finset.eq_of_subset_of_card_le hsubR (by rw [rWord_card, hpR_eq])).symm
      have hcut_each : ∀ i : Fin h,
          (if VRaw.cut i ∈ C then 2 else 0) +
          (if VRaw.compL i ∈ C then 1 else 0) +
          (if VRaw.compR i ∈ C then 1 else 0) = 2 := by
        intro i
        by_contra hne
        have hgt : 2 < (if VRaw.cut i ∈ C then 2 else 0) +
            (if VRaw.compL i ∈ C then 1 else 0) + (if VRaw.compR i ∈ C then 1 else 0) :=
          lt_of_le_of_ne (hcut_ge2 C hcov i) (Ne.symm hne)
        have hlt : 2 * h < ∑ j : Fin h,
            ((if VRaw.cut j ∈ C then 2 else 0) +
             (if VRaw.compL j ∈ C then 1 else 0) + (if VRaw.compR j ∈ C then 1 else 0)) := by
          calc 2 * h = ∑ _j : Fin h, 2 := by simp [Nat.mul_comm]
            _ < _ := Finset.sum_lt_sum (fun j _ => hcut_ge2 C hcov j) ⟨i, Finset.mem_univ i, hgt⟩
        omega
      have hbits_eq : ∀ i : Fin h,
          code tL.1 i = code tR.1 i ∧
          (VRaw.cut i ∈ C ↔ code tL.1 i = true) ∧
          (VRaw.compL i ∈ C ↔ code tL.1 i = false) ∧
          (VRaw.compR i ∈ C ↔ code tL.1 i = false) := by
        intro i
        have hi := hcut_each i
        cases hcL : code tL.1 i <;> cases hcR : code tR.1 i
        · have hcLin : VRaw.compL i ∈ C := by
            rcases hcov (.qL tL) (.compL i) hcL with h1 | h2
            · exact absurd h1 htL_not
            · exact h2
          have hcRin : VRaw.compR i ∈ C := by
            rcases hcov (.qR tR) (.compR i) hcR with h1 | h2
            · exact absurd h1 htR_not
            · exact h2
          have hcutOut : VRaw.cut i ∉ C := by
            intro hin; simp [hin, hcLin, hcRin] at hi
          simp [hcutOut, hcLin, hcRin]
        · exfalso
          have hcLin : VRaw.compL i ∈ C := by
            rcases hcov (.qL tL) (.compL i) hcL with h1 | h2
            · exact absurd h1 htL_not
            · exact h2
          have hcutIn : VRaw.cut i ∈ C := by
            rcases hcov (.qR tR) (.cut i) hcR with h1 | h2
            · exact absurd h1 htR_not
            · exact h2
          simp [hcutIn, hcLin] at hi
          split_ifs at hi <;> omega
        · exfalso
          have hcutIn : VRaw.cut i ∈ C := by
            rcases hcov (.qL tL) (.cut i) hcL with h1 | h2
            · exact absurd h1 htL_not
            · exact h2
          have hcRin : VRaw.compR i ∈ C := by
            rcases hcov (.qR tR) (.compR i) hcR with h1 | h2
            · exact absurd h1 htR_not
            · exact h2
          simp [hcutIn, hcRin] at hi
          split_ifs at hi <;> omega
        · have hcutIn : VRaw.cut i ∈ C := by
            rcases hcov (.qL tL) (.cut i) hcL with h1 | h2
            · exact absurd h1 htL_not
            · exact h2
          have hcLout : VRaw.compL i ∉ C := by
            intro hin; simp [hcutIn, hin] at hi; split_ifs at hi <;> omega
          have hcRout : VRaw.compR i ∉ C := by
            intro hin; simp [hcutIn, hin] at hi; split_ifs at hi <;> omega
          simp [hcutIn, hcLout, hcRout]
      have hst : tL.1 = tR.1 := code.injective (funext fun i => (hbits_eq i).1)
      refine ⟨tL, tR, hst, ?_⟩
      ext u
      cases u with
      | cut i => simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hbits_eq i).2.1
      | compL i => simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hbits_eq i).2.2.1
      | compR i => simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hbits_eq i).2.2.2
      | port z =>
        simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hzr : z.1 ∈ rows
        · have h1 : VRaw.port z ∈ C ↔ z ∈ lWord tL.2.1 := by
            have := Finset.ext_iff.mp hsetL z
            simpa [hzr] using this
          have h2 : z ∉ rWord tR.2.1 := fun hm => ((mem_rWord tR.2.1 z).mp hm).1 hzr
          simp [h1, h2]
        · have h1 : VRaw.port z ∈ C ↔ z ∈ rWord tR.2.1 := by
            have := Finset.ext_iff.mp hsetR z
            simpa [hzr] using this
          have h2 : z ∉ lWord tL.2.1 := fun hm => hzr ((mem_lWord tL.2.1 z).mp hm).1
          simp [h1, h2]
      | qL t => simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and]; exact hqL_iff t
      | qR t => simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and]; exact hqR_iff t
    · rintro ⟨tL, tR, hst, rfl⟩
      exact hmk_valid tL tR hst
  have hmk_inj : ∀ tL₁ tR₁ tL₂ tR₂, mkCover tL₁ tR₁ = mkCover tL₂ tR₂ → tL₁ = tL₂ ∧ tR₁ = tR₂ := by
    intro tL₁ tR₁ tL₂ tR₂ h
    have hL : tL₁ = tL₂ := by
      have := Finset.ext_iff.mp h (.qL tL₁)
      simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false,
        false_iff, not_not] at this
      exact this
    have hR : tR₁ = tR₂ := by
      have := Finset.ext_iff.mp h (.qR tR₁)
      simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false,
        false_iff, not_not] at this
      exact this
    exact ⟨hL, hR⟩
  have hcount0 : ∀ X : Finset (Fin n × Fin n),
      (∑ π : Equiv.Perm (Fin n),
        if wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S then massFn W π else 0) =
      (Finset.univ.filter (fun C : Finset V =>
        cover0 C ∧ C.sum w0 = K ∧ ∀ z, z ∈ X ↔ VRaw.port z ∈ C)).card := by
    intro X
    let P_set := Finset.univ.filter (fun q : TL × TR =>
      q.1.1 = q.2.1 ∧ lWord q.1.2.1 ∪ rWord q.2.2.1 = X)
    have hbijC :
        (Finset.univ.filter (fun C : Finset V =>
          cover0 C ∧ C.sum w0 = K ∧ ∀ z, z ∈ X ↔ VRaw.port z ∈ C)).card = P_set.card := by
      symm
      refine Finset.card_bij (fun q _ => mkCover q.1 q.2) ?_ ?_ ?_
      · intro q hq
        simp only [P_set, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(hmk_valid q.1 q.2 hq.1).1, (hmk_valid q.1 q.2 hq.1).2, ?_⟩
        intro z
        rw [← hq.2]
        simp [mkCover]
      · intro q₁ _ q₂ _ h
        have ⟨h1, h2⟩ := hmk_inj q₁.1 q₁.2 q₂.1 q₂.2 h
        exact Prod.ext h1 h2
      · intro C hC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
        rcases (hchar C).mp ⟨hC.1, hC.2.1⟩ with ⟨tL, tR, hst, rfl⟩
        refine ⟨(tL, tR), ?_, rfl⟩
        simp only [P_set, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hst, ?_⟩
        ext z
        have hz := hC.2.2 z
        simp only [mkCover, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact hz.symm
    rw [hbijC]
    by_cases hX : ∃ π : Equiv.Perm (Fin n), wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S'
    · rcases hX with ⟨π, hπX, hπS'⟩
      have hπS : stateFn rows π ∈ S := (Finset.mem_filter.mp hπS').1
      have hLHS :
          (∑ π' : Equiv.Perm (Fin n),
            if wordFn (fun j => π' j) = X ∧ stateFn rows π' ∈ S then massFn W π' else 0) =
          massFn W π := by
        rw [Finset.sum_eq_single π]
        · simp [hπX, hπS]
        · intro π' _ hne
          have hneW : wordFn (fun j => π' j) ≠ X := fun h1 =>
            hne (Equiv.ext (congrFun (wordFn_injective (h1.trans hπX.symm))))
          simp [hneW]
        · intro hm; exact absurd (Finset.mem_univ π) hm
      rw [hLHS]
      have hmass : massFn W π = multL W (leftOfPerm rows π) * multR W (rightOfPerm rows π) := by
        rw [← massFn_glue, glue_leftOfPerm_rightOfPerm]
      rw [hmass]
      have hcard_prod : multL W (leftOfPerm rows π) * multR W (rightOfPerm rows π) =
          (Finset.univ : Finset (Fin (multL W (leftOfPerm rows π)) × Fin (multR W (rightOfPerm rows π)))).card := by
        simp
      rw [hcard_prod]
      refine Finset.card_bij
        (fun r _ =>
          (⟨⟨stateFn rows π, hπS'⟩, leftOfPerm rows π, r.1⟩,
           ⟨⟨stateFn rows π, hπS'⟩, rightOfPerm rows π, r.2⟩))
        ?_ ?_ ?_
      · intro r _
        simp only [P_set, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← wordFn_glue, glue_leftOfPerm_rightOfPerm, hπX]
      · intro r₁ _ r₂ _ h
        have h1 : r₁.1 = r₂.1 :=
          eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2)).2
        have h2 : r₁.2 = r₂.2 :=
          eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd h)).2)).2
        exact Prod.ext h1 h2
      · rintro ⟨tL, tR⟩ hq
        simp only [P_set, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases tL with ⟨⟨sL, hsL⟩, aL, rL⟩
        rcases tR with ⟨⟨sR, hsR⟩, bR, rR⟩
        dsimp only at hq
        rcases hq with ⟨hst, hword⟩
        have hword_pi : wordFn (fun j => π j) =
            lWord (leftOfPerm rows π) ∪ rWord (rightOfPerm rows π) := by
          rw [← wordFn_glue]
          congr 1
          funext j
          exact (congrFun (congrArg Equiv.toFun (glue_leftOfPerm_rightOfPerm rows π)) j).symm
        have hl : lWord aL = lWord (leftOfPerm rows π) := by
          have := congrArg (leftPart rows) (hword.trans (hπX.symm.trans hword_pi))
          simpa only [leftPart_lWord_union_rWord] using this
        have hr : rWord bR = rWord (rightOfPerm rows π) := by
          have := congrArg (rightPart rows) (hword.trans (hπX.symm.trans hword_pi))
          simpa only [rightPart_lWord_union_rWord] using this
        have h1 : (⟨sL, aL⟩ : Σ s, LEquiv rows s) = ⟨stateFn rows π, leftOfPerm rows π⟩ :=
          lWord_injective_sigma (rows := rows) hl
        have h2 : (⟨sR, bR⟩ : Σ s, REquiv rows s) = ⟨stateFn rows π, rightOfPerm rows π⟩ :=
          rWord_injective_sigma (rows := rows) hr
        cases h1
        cases h2
        exact ⟨(rL, rR), Finset.mem_univ _, rfl⟩
    · have hLHS :
          (∑ π' : Equiv.Perm (Fin n),
            if wordFn (fun j => π' j) = X ∧ stateFn rows π' ∈ S then massFn W π' else 0) = 0 := by
        refine Finset.sum_eq_zero fun π' _ => ?_
        split_ifs with hcond
        · by_contra hnz
          exact hX ⟨π', hcond.1, Finset.mem_filter.mpr ⟨hcond.2, π', Nat.pos_of_ne_zero hnz, rfl⟩⟩
        · rfl
      have hRHS : P_set.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨tL, tR⟩ hq
        simp only [P_set, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases tL with ⟨⟨sL, hsL⟩, aL, rL⟩
        rcases tR with ⟨⟨sR, hsR⟩, bR, rR⟩
        dsimp only at hq
        rcases hq with ⟨hst, hword⟩
        have hs_eq : sL = sR := congrArg Subtype.val hst
        subst hs_eq
        exact hX ⟨glue aL bR, by rw [wordFn_glue, hword], by rw [stateFn_glue]; exact hsL⟩
      rw [hLHS, hRHS]
  refine transport_host rows _ V K G0 w0 VRaw.port D0 A0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcount0
  · intro z₁ z₂ hz; cases hz; rfl
  · exact le_trans Finset.card_image_le (by simp)
  · intro z hz
    simp only [D0, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨i, hi⟩
    cases hi
  · intro j c
    simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro a b hab haD hbD
    have haNotCut : ∀ i, a ≠ .cut i := fun i hi => haD (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
    have hbNotCut : ∀ i, b ≠ .cut i := fun i hi => hbD (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
    have hab0 : adj0 a b := hab
    have hmemA0 : ∀ u : V, u ∈ A0 ↔
        match u with
        | .compL _ => True
        | .qL _ => True
        | .port z => z.1 ∈ rows
        | _ => False := fun u => by
      simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hmemA0, hmemA0]
    cases a with
    | cut i => exact absurd rfl (haNotCut i)
    | compL i =>
      cases b with
      | cut j => exact absurd rfl (hbNotCut j)
      | qL u => simp
      | _ => exact False.elim hab0
    | compR i =>
      cases b with
      | cut j => exact absurd rfl (hbNotCut j)
      | qR u => simp
      | _ => exact False.elim hab0
    | port z =>
      cases b with
      | qL u =>
        have hz := ((mem_lWord u.2.1 z).mp hab0).1
        simp [hz]
      | qR u =>
        have hz := ((mem_rWord u.2.1 z).mp hab0).1
        simp [hz]
      | _ => exact False.elim hab0
    | qL t =>
      cases b with
      | cut j => exact absurd rfl (hbNotCut j)
      | compL j => simp
      | port w =>
        have hz := ((mem_lWord t.2.1 w).mp hab0).1
        simp [hz]
      | qL u => simp
      | _ => exact False.elim hab0
    | qR t =>
      cases b with
      | cut j => exact absurd rfl (hbNotCut j)
      | compR j => simp
      | port w =>
        have hz := ((mem_rWord t.2.1 w).mp hab0).1
        simp [hz]
      | qR u => simp
      | _ => exact False.elim hab0
  · intro u
    cases u <;> simp [w0]
  · intro z; rfl
  · rcases hposS with ⟨π, hpos, hmemS⟩
    have hmemS' : stateFn rows π ∈ S' := Finset.mem_filter.mpr ⟨hmemS, π, hpos, rfl⟩
    have hm : massFn W π = multL W (leftOfPerm rows π) * multR W (rightOfPerm rows π) := by
      rw [← massFn_glue, glue_leftOfPerm_rightOfPerm]
    have hposL : 0 < multL W (leftOfPerm rows π) := by
      by_contra h0; have : multL W (leftOfPerm rows π) = 0 := by omega
      rw [this, zero_mul] at hm; omega
    have hposR : 0 < multR W (rightOfPerm rows π) := by
      by_contra h0; have : multR W (rightOfPerm rows π) = 0 := by omega
      rw [this, mul_zero] at hm; omega
    let tL : TL := ⟨⟨stateFn rows π, hmemS'⟩, leftOfPerm rows π, ⟨0, hposL⟩⟩
    let tR : TR := ⟨⟨stateFn rows π, hmemS'⟩, rightOfPerm rows π, ⟨0, hposR⟩⟩
    exact ⟨mkCover tL tR, hmk_valid tL tR rfl⟩
  · exact hK0_min

private lemma host_zero_false {n h : Nat} (rows : Finset (Fin n)) :
    hostRel (h := h) rows false (fun _ => 0) := by
  open Classical in
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let p : Fin n × Fin n → Fin (n * n + 1) := fun z => (e z).castSucc
  let u0 : Fin (n * n + 1) := Fin.last (n * n)
  let A : Finset (Fin (n * n + 1)) :=
    (Finset.univ.filter (fun z : Fin n × Fin n => z.1 ∈ rows)).image p
  refine ⟨n * n + 1, 0, ⊥, fun _ => 0, p, {u0}, {u0}, ∅, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z₁ z₂ h
    exact e.injective (Fin.castSucc_injective _ h)
  · simp
  · intro z; simp
  · intro j c
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, hpz⟩
      have := e.injective (Fin.castSucc_injective _ hpz)
      subst this
      exact hz
    · intro hj
      exact ⟨(j, c), hj, rfl⟩
  · intro a b hab; exact False.elim hab
  · intro hfalse; exact False.elim (Bool.false_ne_true hfalse)
  · exact ⟨∅, fun _ _ hab => False.elim hab, rfl⟩
  · intro _ _; exact Nat.zero_le _
  · intro X
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    have hu : u0 ∈ C := hC.2.2.1 (Finset.mem_singleton_self u0)
    exact Finset.disjoint_left.mp hC.2.2.2.1 hu (Finset.mem_singleton_self u0)

private lemma err_prune {n : Nat} (W : Fin n → Fin n → Nat) (rows : Finset (Fin n))
    (S : Finset (Finset (Fin n))) :
    let target := fun X : Finset (Fin n × Fin n) =>
      ∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0
    let prune := fun X : Finset (Fin n × Fin n) =>
      ∑ π : Equiv.Perm (Fin n),
        if wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S then massFn W π else 0
    let tail := ∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else massFn W π
    (∑ X : Finset (Fin n × Fin n), ((target X - prune X) + (prune X - target X))) = tail := by
  have hdiff : ∀ X : Finset (Fin n × Fin n),
      ((∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0) -
       (∑ π : Equiv.Perm (Fin n),
         if wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S then massFn W π else 0)) +
      ((∑ π : Equiv.Perm (Fin n),
         if wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S then massFn W π else 0) -
       (∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0)) =
      ∑ π : Equiv.Perm (Fin n),
        if wordFn (fun j => π j) = X then (if stateFn rows π ∈ S then 0 else massFn W π) else 0 := by
    intro X
    have hsplit :
        (∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0) =
        (∑ π : Equiv.Perm (Fin n),
          if wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S then massFn W π else 0) +
        (∑ π : Equiv.Perm (Fin n),
          if wordFn (fun j => π j) = X then (if stateFn rows π ∈ S then 0 else massFn W π) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases h1 : wordFn (fun j => π j) = X <;> by_cases h2 : stateFn rows π ∈ S <;> simp [h1, h2]
    omega
  simp_rw [hdiff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_eq_single (wordFn (fun j => π j))]
  · simp
  · intro X _ hne
    simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma err_zero {n : Nat} (W : Fin n → Fin n → Nat) :
    (∑ X : Finset (Fin n × Fin n),
      (((∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0) - 0) +
       (0 - (∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0)))) =
    ∑ π : Equiv.Perm (Fin n), massFn W π := by
  simp only [Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_eq_single (wordFn (fun j => π j))]
  · simp
  · intro X _ hne
    simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma main_clean (n h : Nat) (W : Fin n → Fin n → Nat) (rows : Finset (Fin n)) :
    let target := fun X : Finset (Fin n × Fin n) =>
      ∑ π : Equiv.Perm (Fin n), if wordFn (fun j => π j) = X then massFn W π else 0
    let prune := fun (S : Finset (Finset (Fin n))) (X : Finset (Fin n × Fin n)) =>
      ∑ π : Equiv.Perm (Fin n),
        if wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S then massFn W π else 0
    let tail := fun S : Finset (Finset (Fin n)) =>
      ∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else massFn W π
    let err := fun F : Finset (Fin n × Fin n) → Nat =>
      ∑ X : Finset (Fin n × Fin n), ((target X - F X) + (F X - target X))
    (∀ budget : Nat, (∃ F, hostRel (h := h) rows false F ∧ err F ≤ budget) ↔
      ∃ S : Finset (Finset (Fin n)), S.card ≤ 2 ^ h ∧ tail S ≤ budget) ∧
    (∀ S : Finset (Finset (Fin n)), S.card ≤ 2 ^ h →
      (∃ π, 0 < massFn W π ∧ stateFn rows π ∈ S) → hostRel (h := h) rows true (prune S)) := by
  refine ⟨?_, ?_⟩
  · intro budget
    constructor
    · rintro ⟨F, hhost, herr⟩
      rcases host_factor rows F hhost with ⟨ι, hfin, Lf, Rf, hι, hF⟩
      rcases lower_bound_of_factor W rows F ι Lf Rf hι hF with ⟨S, hScard, htail⟩
      exact ⟨S, hScard, le_trans htail herr⟩
    · rintro ⟨S, hScard, htail⟩
      by_cases hposS : ∃ π : Equiv.Perm (Fin n), 0 < massFn W π ∧ stateFn rows π ∈ S
      · refine ⟨fun X => ∑ π : Equiv.Perm (Fin n),
          if wordFn (fun j => π j) = X ∧ stateFn rows π ∈ S then massFn W π else 0, ?_, ?_⟩
        · rcases buildHostTrue W rows S hScard hposS with
            ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, _, h7, h8, h9⟩
          exact ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5,
            fun hf => False.elim (Bool.false_ne_true hf), h7, h8, h9⟩
        · dsimp only
          rw [err_prune W rows S]
          exact htail
      · refine ⟨fun _ => 0, host_zero_false rows, ?_⟩
        dsimp only
        rw [err_zero W]
        have heq : (∑ π : Equiv.Perm (Fin n), massFn W π) =
            ∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else massFn W π := by
          refine Finset.sum_congr rfl fun π _ => ?_
          by_cases hmem : stateFn rows π ∈ S
          · simp only [hmem, ↓reduceIte]
            by_contra hnz
            exact hposS ⟨π, Nat.pos_of_ne_zero hnz, hmem⟩
          · simp only [hmem, ↓reduceIte]
        rw [heq]
        exact htail
  · intro S hScard hposS
    exact buildHostTrue W rows S hScard hposS

private lemma host_iff_hostRel {n h : Nat} (rows : Finset (Fin n)) (clean : Bool)
    (F : Finset (Fin n × Fin n) → Nat) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     ∃ (v K : Nat) (G : SimpleGraph (Fin v)) (w : Fin v → Nat)
       (p : Fin n × Fin n → Fin v) (I O D A : Finset (Fin v)),
       Function.Injective p ∧ D.card ≤ h ∧ (∀ z, p z ∉ D) ∧
       (∀ j c, p (j, c) ∈ A ↔ j ∈ rows) ∧
       (∀ a b, G.Adj a b → a ∉ D → b ∉ D → (a ∈ A ↔ b ∈ A)) ∧
       (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ z, 0 < w z) ∧ (∀ z, w (p z) = 1)) ∧
       let cover := fun C : Finset (Fin v) => ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C
       (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
       ∀ X, F X = (Finset.univ.filter (fun C : Finset (Fin v) =>
         cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
         ∀ z, z ∈ X ↔ p z ∈ C)).card) ↔ hostRel (h := h) rows clean F := by
  open Classical in
  constructor
  · rintro ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8, fun X => ?_⟩
    rw [h9 X]
    congr 1
    ext C
    simp [Finset.mem_filter]
  · rintro ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8, fun X => ?_⟩
    rw [h9 X]
    congr 1
    ext C
    simp [Finset.mem_filter]

end PEqualNP.Outside.L_lib_1613

theorem PEqualNP.Outside.L_lib_1613 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (W : Fin n → Fin n → Nat) (rows : Finset (Fin n)),
  let word := fun (x : Fin n → Fin n) => Finset.univ.image (fun j => (j, x j))
  let mass := fun π : Equiv.Perm (Fin n) => ∏ j, W j (π j)
  (∃ π, 0 < mass π) →
  let state := fun π : Equiv.Perm (Fin n) => rows.image (fun j => π j)
  let target := fun X : Finset (Fin n × Fin n) => ∑ π : Equiv.Perm (Fin n),
    if word (fun j => π j) = X then mass π else 0
  let prune := fun (S : Finset (Finset (Fin n))) (X : Finset (Fin n × Fin n)) =>
    ∑ π : Equiv.Perm (Fin n), if word (fun j => π j) = X ∧ state π ∈ S then mass π else 0
  let tail := fun S : Finset (Finset (Fin n)) => ∑ π : Equiv.Perm (Fin n),
    if state π ∈ S then 0 else mass π
  let host := fun (clean : Bool) (F : Finset (Fin n × Fin n) → Nat) =>
    ∃ (v K : Nat) (G : SimpleGraph (Fin v)) (w : Fin v → Nat)
      (p : Fin n × Fin n → Fin v) (I O D A : Finset (Fin v)),
      Function.Injective p ∧ D.card ≤ h ∧ (∀ z, p z ∉ D) ∧
      (∀ j c, p (j,c) ∈ A ↔ j ∈ rows) ∧
      (∀ a b, G.Adj a b → a ∉ D → b ∉ D → (a ∈ A ↔ b ∈ A)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ z, 0 < w z) ∧ (∀ z, w (p z) = 1)) ∧
      let cover := fun C : Finset (Fin v) => ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X, F X = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card
  let err := fun F : Finset (Fin n × Fin n) → Nat =>
    ∑ X : Finset (Fin n × Fin n), ((target X - F X) + (F X - target X))
  (∀ budget : Nat, (∃ F, host false F ∧ err F ≤ budget) ↔
    ∃ S : Finset (Finset (Fin n)), S.card ≤ 2 ^ h ∧ tail S ≤ budget) ∧
  (∀ S : Finset (Finset (Fin n)), S.card ≤ 2 ^ h →
    (∃ π, 0 < mass π ∧ state π ∈ S) → host true (prune S))) := by
  intro n h W rows
  dsimp only
  intro _
  have hmain := PEqualNP.Outside.L_lib_1613.main_clean n h W rows
  have hword : ∀ x : Fin n → Fin n,
      @Finset.image (Fin n) (Fin n × Fin n) (fun a b => Classical.propDecidable (a = b))
        (fun j => (j, x j)) Finset.univ = PEqualNP.Outside.L_lib_1613.wordFn x := fun x =>
    @PEqualNP.Outside.L_lib_1613.image_congr_dec (Fin n) (Fin n × Fin n)
      (fun a b => Classical.propDecidable (a = b)) _ (fun j => (j, x j)) Finset.univ
  have hstate : ∀ π : Equiv.Perm (Fin n),
      @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b))
        (fun j => π j) rows = PEqualNP.Outside.L_lib_1613.stateFn rows π := fun π =>
    @PEqualNP.Outside.L_lib_1613.image_congr_dec (Fin n) (Fin n)
      (fun a b => Classical.propDecidable (a = b)) _ (fun j => π j) rows
  have htarget : ∀ X : Finset (Fin n × Fin n),
      (@Finset.sum (Equiv.Perm (Fin n)) Nat _
        (@Finset.univ (Equiv.Perm (Fin n))
          (@Equiv.instFintype (Fin n) (Fin n)
            (fun a b => Classical.propDecidable (a = b))
            (fun a b => Classical.propDecidable (a = b)) _ _))
        (fun π => @ite Nat (@Finset.image (Fin n) (Fin n × Fin n)
            (fun a b => Classical.propDecidable (a = b))
            (fun j => (j, π j)) Finset.univ = X) (Classical.propDecidable _)
          (∏ j, W j (π j)) 0)) =
      ∑ π : Equiv.Perm (Fin n),
        if PEqualNP.Outside.L_lib_1613.wordFn (fun j => π j) = X
        then PEqualNP.Outside.L_lib_1613.massFn W π else 0 := by
    intro X
    refine @PEqualNP.Outside.L_lib_1613.sum_univ_congr_fintype (Equiv.Perm (Fin n))
      (@Equiv.instFintype (Fin n) (Fin n)
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) _ _) _ _ _ fun π => ?_
    simp only [hword]
    exact PEqualNP.Outside.L_lib_1613.ite_congr_dec _ _ _ _ _
  have hprune : ∀ S : Finset (Finset (Fin n)), ∀ X : Finset (Fin n × Fin n),
      (@Finset.sum (Equiv.Perm (Fin n)) Nat _
        (@Finset.univ (Equiv.Perm (Fin n))
          (@Equiv.instFintype (Fin n) (Fin n)
            (fun a b => Classical.propDecidable (a = b))
            (fun a b => Classical.propDecidable (a = b)) _ _))
        (fun π => @ite Nat (@Finset.image (Fin n) (Fin n × Fin n)
            (fun a b => Classical.propDecidable (a = b))
            (fun j => (j, π j)) Finset.univ = X ∧
            @Finset.image (Fin n) (Fin n) (fun a b => Classical.propDecidable (a = b))
            (fun j => π j) rows ∈ S) (Classical.propDecidable _)
          (∏ j, W j (π j)) 0)) =
      ∑ π : Equiv.Perm (Fin n),
        if PEqualNP.Outside.L_lib_1613.wordFn (fun j => π j) = X ∧
           PEqualNP.Outside.L_lib_1613.stateFn rows π ∈ S
        then PEqualNP.Outside.L_lib_1613.massFn W π else 0 := by
    intro S X
    refine @PEqualNP.Outside.L_lib_1613.sum_univ_congr_fintype (Equiv.Perm (Fin n))
      (@Equiv.instFintype (Fin n) (Fin n)
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) _ _) _ _ _ fun π => ?_
    simp only [hword, hstate]
    exact PEqualNP.Outside.L_lib_1613.ite_congr_dec _ _ _ _ _
  have htail : ∀ S : Finset (Finset (Fin n)),
      (@Finset.sum (Equiv.Perm (Fin n)) Nat _
        (@Finset.univ (Equiv.Perm (Fin n))
          (@Equiv.instFintype (Fin n) (Fin n)
            (fun a b => Classical.propDecidable (a = b))
            (fun a b => Classical.propDecidable (a = b)) _ _))
        (fun π => @ite Nat (@Finset.image (Fin n) (Fin n)
            (fun a b => Classical.propDecidable (a = b))
            (fun j => π j) rows ∈ S) (Classical.propDecidable _)
          0 (∏ j, W j (π j)))) =
      ∑ π : Equiv.Perm (Fin n),
        if PEqualNP.Outside.L_lib_1613.stateFn rows π ∈ S
        then 0 else PEqualNP.Outside.L_lib_1613.massFn W π := by
    intro S
    refine @PEqualNP.Outside.L_lib_1613.sum_univ_congr_fintype (Equiv.Perm (Fin n))
      (@Equiv.instFintype (Fin n) (Fin n)
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) _ _) _ _ _ fun π => ?_
    simp only [hstate]
    exact PEqualNP.Outside.L_lib_1613.ite_congr_dec _ _ _ _ _
  have herr_eq : ∀ F : Finset (Fin n × Fin n) → Nat,
      (∑ X : Finset (Fin n × Fin n),
        (((@Finset.sum (Equiv.Perm (Fin n)) Nat _
            (@Finset.univ (Equiv.Perm (Fin n))
              (@Equiv.instFintype (Fin n) (Fin n)
                (fun a b => Classical.propDecidable (a = b))
                (fun a b => Classical.propDecidable (a = b)) _ _))
            (fun π => @ite Nat (@Finset.image (Fin n) (Fin n × Fin n)
                (fun a b => Classical.propDecidable (a = b))
                (fun j => (j, π j)) Finset.univ = X) (Classical.propDecidable _)
              (∏ j, W j (π j)) 0)) - F X) +
         (F X - (@Finset.sum (Equiv.Perm (Fin n)) Nat _
            (@Finset.univ (Equiv.Perm (Fin n))
              (@Equiv.instFintype (Fin n) (Fin n)
                (fun a b => Classical.propDecidable (a = b))
                (fun a b => Classical.propDecidable (a = b)) _ _))
            (fun π => @ite Nat (@Finset.image (Fin n) (Fin n × Fin n)
                (fun a b => Classical.propDecidable (a = b))
                (fun j => (j, π j)) Finset.univ = X) (Classical.propDecidable _)
              (∏ j, W j (π j)) 0))))) =
      ∑ X : Finset (Fin n × Fin n),
        (((∑ π : Equiv.Perm (Fin n),
            if PEqualNP.Outside.L_lib_1613.wordFn (fun j => π j) = X
            then PEqualNP.Outside.L_lib_1613.massFn W π else 0) - F X) +
         (F X - (∑ π : Equiv.Perm (Fin n),
            if PEqualNP.Outside.L_lib_1613.wordFn (fun j => π j) = X
            then PEqualNP.Outside.L_lib_1613.massFn W π else 0))) := by
    intro F
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [htarget X]
  refine ⟨?_, ?_⟩
  · intro budget
    constructor
    · rintro ⟨F, hhost, herr⟩
      have hhost' : PEqualNP.Outside.L_lib_1613.hostRel (h := h) rows false F :=
        (PEqualNP.Outside.L_lib_1613.host_iff_hostRel rows false F).mp hhost
      have herr' :
          (∑ X : Finset (Fin n × Fin n),
            (((∑ π : Equiv.Perm (Fin n),
                if PEqualNP.Outside.L_lib_1613.wordFn (fun j => π j) = X
                then PEqualNP.Outside.L_lib_1613.massFn W π else 0) - F X) +
             (F X - (∑ π : Equiv.Perm (Fin n),
                if PEqualNP.Outside.L_lib_1613.wordFn (fun j => π j) = X
                then PEqualNP.Outside.L_lib_1613.massFn W π else 0)))) ≤ budget := by
        rw [← herr_eq F]
        exact herr
      rcases (hmain.1 budget).mp ⟨F, hhost', herr'⟩ with ⟨S, hScard, htailS⟩
      refine ⟨S, hScard, ?_⟩
      rw [htail S]
      exact htailS
    · rintro ⟨S, hScard, htailS⟩
      have htailS' :
          (∑ π : Equiv.Perm (Fin n),
            if PEqualNP.Outside.L_lib_1613.stateFn rows π ∈ S
            then 0 else PEqualNP.Outside.L_lib_1613.massFn W π) ≤ budget := by
        rw [← htail S]
        exact htailS
      rcases (hmain.1 budget).mpr ⟨S, hScard, htailS'⟩ with ⟨F, hhost', herr'⟩
      refine ⟨F, (PEqualNP.Outside.L_lib_1613.host_iff_hostRel rows false F).mpr hhost', ?_⟩
      rw [herr_eq F]
      exact herr'
  · intro S hScard hposS
    have hposS' : ∃ π : Equiv.Perm (Fin n),
        0 < PEqualNP.Outside.L_lib_1613.massFn W π ∧
        PEqualNP.Outside.L_lib_1613.stateFn rows π ∈ S := by
      rcases hposS with ⟨π, h1, h2⟩
      exact ⟨π, h1, by rw [← hstate π]; exact h2⟩
    have hres := (PEqualNP.Outside.L_lib_1613.host_iff_hostRel rows true _).mpr (hmain.2 S hScard hposS')
    rcases hres with ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6, h7, h8, fun X => ?_⟩
    rw [hprune S X]
    exact h9 X
