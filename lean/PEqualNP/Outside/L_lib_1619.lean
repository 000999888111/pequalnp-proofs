import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1619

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


private def crossFn {n : Nat} {rows s t : Finset (Fin n)}
    (a : LEquiv rows s) (b : REquiv rows t) : Fin n → Fin n :=
  fun j => if hj : j ∈ rows then (a ⟨j, hj⟩).1 else (b ⟨j, hj⟩).1

private lemma wordFn_crossFn {n : Nat} {rows s t : Finset (Fin n)}
    (a : LEquiv rows s) (b : REquiv rows t) :
    wordFn (crossFn a b) = lWord a ∪ rWord b := by
  ext ⟨j, c⟩
  simp only [wordFn, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    mem_lWord, mem_rWord]
  constructor
  · rintro ⟨j', hj'⟩
    rcases Prod.mk.inj hj' with ⟨rfl, rfl⟩
    by_cases hj : j' ∈ rows
    · left
      exact ⟨hj, by simp [crossFn, hj]⟩
    · right
      exact ⟨hj, by simp [crossFn, hj]⟩
  · rintro (⟨hj, hc⟩ | ⟨hj, hc⟩)
    · exact ⟨j, Prod.ext rfl (by simp [crossFn, hj, hc])⟩
    · exact ⟨j, Prod.ext rfl (by simp [crossFn, hj, hc])⟩

private lemma crossFn_props {n : Nat} {rows s t : Finset (Fin n)}
    (hs : s.card = rows.card) (ht : t.card = rows.card) (hst : s ≠ t)
    (a : LEquiv rows s) (b : REquiv rows t) :
    ¬ Function.Injective (crossFn a b) ∧ Set.InjOn (crossFn a b) (↑rows : Set (Fin n)) ∧
      Set.InjOn (crossFn a b) (↑rows : Set (Fin n))ᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · intro hinj
    have hex : ∃ c, c ∈ s ∧ c ∉ t := by
      by_contra hne
      push_neg at hne
      exact hst (Finset.eq_of_subset_of_card_le (fun c hc => hne c hc) (by omega))
    obtain ⟨c, hcs, hct⟩ := hex
    let j1 := (a.symm ⟨c, hcs⟩).1
    let j2 := (b.symm ⟨c, hct⟩).1
    have hj1 : j1 ∈ rows := (a.symm ⟨c, hcs⟩).2
    have hj2 : j2 ∉ rows := (b.symm ⟨c, hct⟩).2
    have e1 : crossFn a b j1 = c := by
      simp [crossFn, j1, hj1]
    have e2 : crossFn a b j2 = c := by
      simp [crossFn, j2, hj2]
    have := hinj (e1.trans e2.symm)
    exact hj2 (this ▸ hj1)
  · intro j1 hj1 j2 hj2 he
    have hj1' : j1 ∈ rows := hj1
    have hj2' : j2 ∈ rows := hj2
    simp only [crossFn, hj1', hj2', ↓reduceDIte] at he
    have := a.injective (Subtype.ext he)
    exact congrArg Subtype.val this
  · intro j1 hj1 j2 hj2 he
    have hj1' : j1 ∉ rows := hj1
    have hj2' : j2 ∉ rows := hj2
    simp only [crossFn, hj1', hj2', ↓reduceDIte] at he
    have := b.injective (Subtype.ext he)
    exact congrArg Subtype.val this

open Classical in
private lemma cut_bound {n h : Nat} (rows : Finset (Fin n))
    (F : Finset (Fin n × Fin n) → Nat)
    (ι : Type) [Fintype ι] (Lf Rf : ι → Finset (Fin n × Fin n) → Nat)
    (hι : Fintype.card ι ≤ 2 ^ h)
    (hF : ∀ X, F X = ∑ i : ι, Lf i (leftPart rows X) * Rf i (rightPart rows X)) :
    ∃ S : Finset (Finset (Fin n)), S.card ≤ 2 ^ h ∧
      (∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else F (wordFn (fun j => π j))) ≤
      ∑ x : Fin n → Fin n, if (¬ Function.Injective x ∧ Set.InjOn x (↑rows : Set (Fin n)) ∧
        Set.InjOn x (↑rows : Set (Fin n))ᶜ) then F (wordFn x) else 0 := by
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
  have htail_eq :
      (∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else F (wordFn (fun j => π j))) =
      ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t, F (lWord a ∪ rWord b) := by
    have hsum_glue :
        ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t, F (lWord a ∪ rWord b) =
        ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t,
          F (wordFn (fun j => glue a b j)) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [← wordFn_glue a b]
    rw [hsum_glue]
    have hfilt :
        (∑ π : Equiv.Perm (Fin n), if stateFn rows π ∈ S then 0 else F (wordFn (fun j => π j))) =
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => stateFn rows π ∉ S),
          F (wordFn (fun j => π j)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hmem : stateFn rows π ∈ S <;> simp [hmem]
    rw [hfilt]
    let Dom := Rest.sigma (fun t => (Finset.univ : Finset (LEquiv rows t)).sigma
      (fun _ => (Finset.univ : Finset (REquiv rows t))))
    have hdom_sum :
        ∑ t ∈ Rest, ∑ a : LEquiv rows t, ∑ b : REquiv rows t, F (wordFn (fun j => glue a b j)) =
        ∑ q ∈ Dom, F (wordFn (fun j => glue q.2.1 q.2.2 j)) := by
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
      simp only [glue_leftOfPerm_rightOfPerm]
  let Oidx := Rest.sigma (fun t => (States.erase t).sigma (fun s =>
    (Finset.univ : Finset (LEquiv rows s)).sigma
      (fun _ => (Finset.univ : Finset (REquiv rows t)))))
  let fO : (Σ t, Σ s, Σ _ : LEquiv rows s, REquiv rows t) → (Fin n → Fin n) :=
    fun q => crossFn q.2.2.1 q.2.2.2
  have hfO_inj : Function.Injective fO := by
    rintro ⟨t₁, s₁, a₁, b₁⟩ ⟨t₂, s₂, a₂, b₂⟩ h0
    have h : lWord a₁ ∪ rWord b₁ = lWord a₂ ∪ rWord b₂ := by
      have := congrArg wordFn h0
      dsimp only [fO] at this
      rwa [wordFn_crossFn, wordFn_crossFn] at this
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
  have hsumO :
      ∑ t ∈ Rest, ∑ s ∈ States.erase t, ∑ a : LEquiv rows s, ∑ b : REquiv rows t,
        F (lWord a ∪ rWord b) =
      ∑ x ∈ Oidx.image fO, F (wordFn x) := by
    rw [Finset.sum_image (fun x _ y _ h => hfO_inj h)]
    dsimp only [Oidx, fO]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wordFn_crossFn]
  have hsub : Oidx.image fO ⊆ Finset.univ.filter (fun x : Fin n → Fin n =>
      ¬ Function.Injective x ∧ Set.InjOn x (↑rows : Set (Fin n)) ∧
        Set.InjOn x (↑rows : Set (Fin n))ᶜ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨t, s, a, b⟩, hq, rfl⟩
    simp only [Oidx, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true] at hq
    have hts : t ∈ States := (Finset.mem_sdiff.mp hq.1).1
    have hss : s ∈ States := hq.2.2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, crossFn_props ?_ ?_ hq.2.1 a b⟩
    · exact (Finset.mem_filter.mp hss).2
    · exact (Finset.mem_filter.mp hts).2
  rw [htail_eq]
  refine le_trans hspill ?_
  rw [hsumO, ← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

open Classical in
lemma ineq_core {P V J : Type} (s : Finset P) (u : Finset V) (js : Finset J)
    (mass Fw : P → Nat) (Fx : V → Nat) (bad : J → P → Prop) (cross : J → V → Prop)
    (kept : P → Prop)
    (hk : ∀ π, ¬ kept π → ∃ e ∈ js, bad e π)
    (hcut : ∀ e ∈ js, (∑ π ∈ s, if bad e π then Fw π else 0) ≤ ∑ x ∈ u, if cross e x then Fx x else 0) :
    (∑ π ∈ s, if kept π then 0 else mass π) ≤
      (∑ π ∈ s, (mass π - Fw π)) + ∑ x ∈ u, (js.filter (fun e => cross e x)).card * Fx x := by
  have h1 : (∑ π ∈ s, if kept π then 0 else mass π) ≤
      ∑ π ∈ s, ((mass π - Fw π) + if kept π then 0 else Fw π) := by
    refine Finset.sum_le_sum fun π _ => ?_
    split_ifs <;> omega
  have h2 : (∑ π ∈ s, if kept π then 0 else Fw π) ≤ ∑ π ∈ s, ∑ e ∈ js, if bad e π then Fw π else 0 := by
    refine Finset.sum_le_sum fun π _ => ?_
    split_ifs with hkp
    · exact Nat.zero_le _
    · obtain ⟨e, hej, he⟩ := hk π hkp
      have := Finset.single_le_sum (f := fun e => if bad e π then Fw π else 0)
        (fun _ _ => Nat.zero_le _) hej
      simpa [he] using this
  have h3 : (∑ π ∈ s, ∑ e ∈ js, if bad e π then Fw π else 0) ≤
      ∑ x ∈ u, ∑ e ∈ js, if cross e x then Fx x else 0 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x e => if cross e x then Fx x else 0)]
    exact Finset.sum_le_sum fun e he => hcut e he
  have h4 : ∀ x, (∑ e ∈ js, if cross e x then Fx x else 0) =
      (js.filter (fun e => cross e x)).card * Fx x := by
    intro x
    rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_add_distrib] at h1
  simp_rw [h4] at h3
  omega

section P1598
open Classical

noncomputable section

variable {n t : ℕ}

def Sub (par : Fin (t+1) → Fin (t+1)) (i k : Fin (t+1)) : Prop := ∃ m : ℕ, (par^[m]) k = i

def pmsum (entry : Fin n → Fin n → ℕ) (X : Finset (Fin n × Fin n)) : ℕ :=
  ∑ π : Equiv.Perm (Fin n), if (∀ j c, (j,c) ∈ X ↔ π j = c) then ∏ j, entry j (π j) else 0

lemma sub_step (par : Fin (t+1) → Fin (t+1)) {i k : Fin (t+1)} (h : k ≠ i) :
    Sub par i k ↔ Sub par i (par k) := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => exact absurd hm h
    | succ m => exact ⟨m, by rwa [Function.iterate_succ_apply] at hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m+1, by rwa [Function.iterate_succ_apply]⟩

lemma sub_decomp (par : Fin (t+1) → Fin (t+1)) (h0 : par 0 = 0) (k m : Fin (t+1)) :
    Sub par k m ↔ m = k ∨ ∃ c, (c ≠ 0 ∧ par c = k) ∧ Sub par c m := by
  constructor
  · intro hs
    by_cases hmk : m = k
    · exact Or.inl hmk
    right
    have hspec := Nat.find_spec hs
    cases hf : Nat.find hs with
    | zero =>
      rw [hf] at hspec
      exact absurd hspec hmk
    | succ r =>
      rw [hf, Function.iterate_succ_apply'] at hspec
      have hmin : (par^[r]) m ≠ k := Nat.find_min hs (by omega)
      refine ⟨(par^[r]) m, ⟨?_, hspec⟩, r, rfl⟩
      intro hc
      rw [hc, h0] at hspec
      exact hmin (hc.trans hspec)
  · rintro (rfl | ⟨c, ⟨_, hc⟩, r, hr⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨r+1, by rw [Function.iterate_succ_apply', hr, hc]⟩

lemma sub_root (par : Fin (t+1) → Fin (t+1)) (hpar : ∀ i, i ≠ 0 → par i < i)
    (k : Fin (t+1)) : Sub par 0 k := by
  induction hk : k.val using Nat.strong_induction_on generalizing k with
  | _ v ih =>
    by_cases h : k = 0
    · exact ⟨0, h⟩
    have hlt : (par k).val < v := hk ▸ hpar k h
    exact (sub_step par h).2 (ih _ hlt (par k) rfl)

section Build

variable (par : Fin (t+1) → Fin (t+1)) (home : Fin n → Fin (t+1)) (h : Fin (t+1) → ℕ)
  (entry : Fin n → Fin n → ℕ) (live : Fin (t+1) → Finset (Finset (Fin n)))
  (code : (c : Fin (t+1)) → Finset (Fin n) → Fin (h c) → Bool)

abbrev Dom (k : Fin (t+1)) := {c : Fin (t+1) // c = k ∨ (c ≠ 0 ∧ par c = k)}

abbrev Rw (k : Fin (t+1)) := {j : Fin n // home j = k}

abbrev St (k : Fin (t+1)) := (Rw home k → Fin n) × (Dom par k → Finset (Fin n))

def self (k : Fin (t+1)) : Dom par k := ⟨k, Or.inl rfl⟩

def Valid (k : Fin (t+1)) (s : St par home k) : Prop :=
  (∀ x, x ∈ s.2 (self par k) ↔ (∃ j, s.1 j = x) ∨ ∃ d : Dom par k, d.1 ≠ k ∧ x ∈ s.2 d) ∧
  (∀ d : Dom par k, d.1 ≠ 0 → s.2 d ∈ live d.1) ∧
  (k = 0 → ∀ x, x ∈ s.2 (self par k))

def wt (k : Fin (t+1)) (s : St par home k) : ℕ := ∏ j : Rw home k, entry j.1 (s.1 j)

abbrev Node (k : Fin (t+1)) :=
  Σ s : {s : St par home k // Valid par home live k s}, Fin (wt par home entry k s.1)

abbrev Vert := (Σ k, Node par home entry live k) ⊕ (Fin n × Fin n) ⊕
  (Σ c : Fin (t+1), Fin (h c) × Fin 3)

def nd (k : Fin (t+1)) (v : Node par home entry live k) : Vert par home h entry live :=
  Sum.inl ⟨k, v⟩

def pn (z : Fin n × Fin n) : Vert par home h entry live := Sum.inr (Sum.inl z)

def bt (c : Fin (t+1)) (b : Fin (h c)) (r : Fin 3) : Vert par home h entry live :=
  Sum.inr (Sum.inr ⟨c, (b, r)⟩)

def Rel : Vert par home h entry live → Vert par home h entry live → Prop
  | Sum.inl a, Sum.inl a' => a.1 = a'.1
  | Sum.inl a, Sum.inr (Sum.inl z) => ∃ hj : home z.1 = a.1, a.2.1.1.1 ⟨z.1, hj⟩ = z.2
  | Sum.inl a, Sum.inr (Sum.inr y) => ∃ d : Dom par a.1, d.1 = y.1 ∧
      ((y.2.2 = 1 ∧ code y.1 (a.2.1.1.2 d) y.2.1 = false) ∨
        (code y.1 (a.2.1.1.2 d) y.2.1 = true ∧
          ((y.2.2 = 0 ∧ y.1 = a.1) ∨ (y.2.2 = 2 ∧ par y.1 = a.1))))
  | Sum.inr (Sum.inr y), Sum.inr (Sum.inr y') => y.1 = y'.1 ∧ y.2.1.val = y'.2.1.val ∧
      ((y.2.2 = 0 ∧ y'.2.2 = 1) ∨ (y.2.2 = 1 ∧ y'.2.2 = 2))
  | _, _ => False

def Gr : SimpleGraph (Vert par home h entry live) :=
  SimpleGraph.fromRel (Rel par home h entry live code)

def Indep (S : Finset (Vert par home h entry live)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ (Gr par home h entry live code).Adj x y

lemma indep_rel {S : Finset (Vert par home h entry live)}
    (hS : Indep par home h entry live code S) {x y : Vert par home h entry live}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hr : Rel par home h entry live code x y) : False :=
  hS x hx y hy ⟨hne, Or.inl hr⟩

def Wg (n : ℕ) : ℕ := n * n + 1

def wv : Vert par home h entry live → ℕ
  | Sum.inl _ => Wg n
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr y) => if y.2.2 = 1 then 2 * Wg n else Wg n

abbrev Bt := Σ c : Fin (t+1), Fin (h c)

def Ac (S : Finset (Vert par home h entry live)) (k : Fin (t+1)) : ℕ :=
  (Finset.univ.filter (fun v => nd par home h entry live k v ∈ S)).card

def Bc (S : Finset (Vert par home h entry live)) (y : Bt h) : ℕ :=
  (if bt par home h entry live y.1 y.2 0 ∈ S then 1 else 0) +
  (if bt par home h entry live y.1 y.2 1 ∈ S then 2 else 0) +
  (if bt par home h entry live y.1 y.2 2 ∈ S then 1 else 0)

def Qs (S : Finset (Vert par home h entry live)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun z => pn par home h entry live z ∈ S)

def Tg (n : ℕ) (h : Fin (t+1) → ℕ) : ℕ :=
  (t + 1 + 2 * Fintype.card (Bt h)) * Wg n + (n * n - n)

lemma weight_eq (S : Finset (Vert par home h entry live)) :
    ∑ x ∈ S, wv par home h entry live x =
      (∑ k, Ac par home h entry live S k + ∑ y, Bc par home h entry live S y) * Wg n +
        (Qs par home h entry live S).card := by
  have h1 : ∑ x ∈ S, wv par home h entry live x =
      ∑ x, if x ∈ S then wv par home h entry live x else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hn : ∑ a : Σ k, Node par home entry live k,
      (if (Sum.inl a : Vert par home h entry live) ∈ S then
        wv par home h entry live (Sum.inl a) else 0) =
      (∑ k, Ac par home h entry live S k) * Wg n := by
    rw [Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold Ac
    rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : (Sum.inl ⟨k, v⟩ : Vert par home h entry live) ∈ S <;> simp [nd, wv, hv]
  have hp : ∑ z : Fin n × Fin n,
      (if (Sum.inr (Sum.inl z) : Vert par home h entry live) ∈ S then
        wv par home h entry live (Sum.inr (Sum.inl z)) else 0) =
      (Qs par home h entry live S).card := by
    unfold Qs
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : (Sum.inr (Sum.inl z) : Vert par home h entry live) ∈ S <;> simp [pn, wv, hz]
  have hb : ∑ y : Σ c : Fin (t+1), Fin (h c) × Fin 3,
      (if (Sum.inr (Sum.inr y) : Vert par home h entry live) ∈ S then
        wv par home h entry live (Sum.inr (Sum.inr y)) else 0) =
      (∑ y, Bc par home h entry live S y) * Wg n := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fin.sum_univ_three]
    have e10 : ¬ (0 : Fin 3) = 1 := by decide
    have e21 : ¬ (2 : Fin 3) = 1 := by decide
    unfold Bc bt
    by_cases x0 : (Sum.inr (Sum.inr ⟨c, (b, 0)⟩) : Vert par home h entry live) ∈ S <;>
    by_cases x1 : (Sum.inr (Sum.inr ⟨c, (b, 1)⟩) : Vert par home h entry live) ∈ S <;>
    by_cases x2 : (Sum.inr (Sum.inr ⟨c, (b, 2)⟩) : Vert par home h entry live) ∈ S <;>
    simp [wv, x0, x1, x2, e10, e21] <;> ring
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, hn, hp, hb]
  ring

lemma Ac_le (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) (k : Fin (t+1)) :
    Ac par home h entry live S k ≤ 1 := by
  refine Finset.card_le_one.2 (fun a ha b hb => ?_)
  rw [Finset.mem_filter] at ha hb
  by_contra hne
  refine indep_rel par home h entry live code hS ha.2 hb.2 ?_ rfl
  intro he
  exact hne (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective he)).2)

lemma bit_excl (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) (c : Fin (t+1)) (b : Fin (h c))
    (h1 : bt par home h entry live c b 1 ∈ S) :
    bt par home h entry live c b 0 ∉ S ∧ bt par home h entry live c b 2 ∉ S := by
  constructor
  · intro h0
    refine indep_rel par home h entry live code hS h0 h1 ?_ ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    simp [bt]
  · intro h2
    refine indep_rel par home h entry live code hS h1 h2 ?_ ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    simp [bt]

lemma Bc_le (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) (y : Bt h) :
    Bc par home h entry live S y ≤ 2 := by
  unfold Bc
  by_cases h1 : bt par home h entry live y.1 y.2 1 ∈ S
  · obtain ⟨a, b⟩ := bit_excl par home h entry live code S hS y.1 y.2 h1
    simp [h1, a, b]
  · rw [if_neg h1]
    split_ifs <;> omega

def perm (σ : ∀ k, Node par home entry live k) (j : Fin n) : Fin n :=
  (σ (home j)).1.1.1 ⟨j, rfl⟩

lemma perm_eq (σ : ∀ k, Node par home entry live k) {k : Fin (t+1)} (j : Rw home k) :
    (σ k).1.1.1 j = perm par home entry live σ j.1 := by
  obtain ⟨j, rfl⟩ := j
  rfl

lemma Exc_card (f : Fin n → Fin n) :
    (Finset.univ.image (fun j => (j, f j))).card = n := by
  rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Finset.card_fin]

lemma Qs_sub (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) (σ : ∀ k, Node par home entry live k)
    (hσ : ∀ k, nd par home h entry live k (σ k) ∈ S) :
    Qs par home h entry live S ⊆
      Finset.univ \ Finset.univ.image (fun j => (j, perm par home entry live σ j)) := by
  intro z hz
  rw [Qs, Finset.mem_filter] at hz
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, fun hm => ?_⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hm
  refine indep_rel par home h entry live code hS (hσ (home j)) hz.2 ?_ ⟨rfl, rfl⟩
  simp [nd, pn]

lemma compl_exc_card (f : Fin n → Fin n) :
    (Finset.univ \ Finset.univ.image (fun j => (j, f j))).card = n * n - n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Exc_card, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

lemma upper (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S) :
    ∑ x ∈ S, wv par home h entry live x ≤ Tg n h ∧
    (∑ x ∈ S, wv par home h entry live x = Tg n h →
      (∀ k, Ac par home h entry live S k = 1) ∧ (∀ y, Bc par home h entry live S y = 2) ∧
      (Qs par home h entry live S).card = n * n - n) := by
  rw [weight_eq]
  have hA : ∑ k, Ac par home h entry live S k ≤ ∑ _k : Fin (t+1), 1 :=
    Finset.sum_le_sum (fun k _ => Ac_le par home h entry live code S hS k)
  have hB : ∑ y, Bc par home h entry live S y ≤ ∑ _y : Bt h, 2 :=
    Finset.sum_le_sum (fun y _ => Bc_le par home h entry live code S hS y)
  have hA' : ∑ _k : Fin (t+1), 1 = t + 1 := by simp
  have hB' : ∑ _y : Bt h, 2 = 2 * Fintype.card (Bt h) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hq : (Qs par home h entry live S).card ≤ n * n := by
    refine le_trans (Finset.card_le_univ _) ?_
    simp
  unfold Tg
  by_cases hfull : ∑ k, Ac par home h entry live S k + ∑ y, Bc par home h entry live S y
      < t + 1 + 2 * Fintype.card (Bt h)
  · have key : (∑ k, Ac par home h entry live S k + ∑ y, Bc par home h entry live S y) * Wg n
        + (Qs par home h entry live S).card
        < (t + 1 + 2 * Fintype.card (Bt h)) * Wg n := by
      have := Nat.mul_le_mul_right (Wg n) (Nat.succ_le_of_lt hfull)
      rw [Nat.succ_mul] at this
      unfold Wg at this ⊢
      omega
    constructor
    · omega
    · intro he
      omega
  · have e1 : ∑ k, Ac par home h entry live S k = ∑ _k : Fin (t+1), 1 := by omega
    have e2 : ∑ y, Bc par home h entry live S y = ∑ _y : Bt h, 2 := by omega
    have a1 : ∀ k, Ac par home h entry live S k = 1 := fun k =>
      (Finset.sum_eq_sum_iff_of_le
        (fun k _ => Ac_le par home h entry live code S hS k)).1 e1 k (Finset.mem_univ _)
    have b2 : ∀ y, Bc par home h entry live S y = 2 := fun y =>
      (Finset.sum_eq_sum_iff_of_le
        (fun y _ => Bc_le par home h entry live code S hS y)).1 e2 y (Finset.mem_univ _)
    have hex : ∀ k, ∃ v, nd par home h entry live k v ∈ S := by
      intro k
      have : 0 < Ac par home h entry live S k := by rw [a1 k]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.1 this
      exact ⟨v, (Finset.mem_filter.1 hv).2⟩
    choose σ hσ using hex
    have hq' := Finset.card_le_card (Qs_sub par home h entry live code S hS σ hσ)
    rw [compl_exc_card] at hq'
    have e : ∑ k, Ac par home h entry live S k + ∑ y, Bc par home h entry live S y
        = t + 1 + 2 * Fintype.card (Bt h) := by omega
    rw [e]
    exact ⟨by omega, fun he => ⟨a1, b2, by omega⟩⟩

def U (σ : ∀ k, Node par home entry live k) (k : Fin (t+1)) : Finset (Fin n) :=
  (σ k).1.1.2 (self par k)

def Cons (σ : ∀ k, Node par home entry live k) : Prop :=
  ∀ k (d : Dom par k), (σ k).1.1.2 d = U par home entry live σ d.1

def InS (σ : ∀ k, Node par home entry live k) : Vert par home h entry live → Prop
  | Sum.inl a => a.2 = σ a.1
  | Sum.inr (Sum.inl z) => ¬ perm par home entry live σ z.1 = z.2
  | Sum.inr (Sum.inr y) => (y.2.2 = 1 ↔ code y.1 (U par home entry live σ y.1) y.2.1 = true)

def Sset (σ : ∀ k, Node par home entry live k) : Finset (Vert par home h entry live) :=
  Finset.univ.filter (InS par home h entry live code σ)

lemma mem_Sset (σ : ∀ k, Node par home entry live k) (x : Vert par home h entry live) :
    x ∈ Sset par home h entry live code σ ↔ InS par home h entry live code σ x := by
  simp [Sset]

lemma indep_Sset (σ : ∀ k, Node par home entry live k) (hc : Cons par home entry live σ) :
    Indep par home h entry live code (Sset par home h entry live code σ) := by
  have key : ∀ x y, InS par home h entry live code σ x → InS par home h entry live code σ y →
      x ≠ y → ¬ Rel par home h entry live code x y := by
    intro x y hx hy hne hr
    rcases x with ⟨k, v⟩ | z | ⟨c, b, r⟩
    · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩
      · simp only [Rel] at hr
        subst hr
        simp only [InS] at hx hy
        exact hne (by rw [hx, hy])
      · simp only [Rel] at hr
        obtain ⟨hj, hf⟩ := hr
        simp only [InS] at hx hy
        subst hj
        subst hx
        exact hy hf
      · simp only [Rel] at hr
        obtain ⟨d, hd, hr⟩ := hr
        simp only [InS] at hx hy
        subst hx
        subst hd
        rw [hc k d] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hy.1 h1] at h2
          exact Bool.noConfusion h2
        · have := hy.2 h1
          rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩
          · rw [h3] at this
            exact absurd this (by decide)
          · rw [h3] at this
            exact absurd this (by decide)
    · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩ <;> simp only [Rel] at hr
    · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩
      · simp only [Rel] at hr
      · simp only [Rel] at hr
      · simp only [Rel] at hr
        obtain ⟨h1, h2, h3⟩ := hr
        subst h1
        have h2' : b = b' := Fin.ext h2
        subst h2'
        simp only [InS] at hx hy
        rcases h3 with ⟨a, a'⟩ | ⟨a, a'⟩
        · subst a
          subst a'
          have := hx.2 (hy.1 rfl)
          exact absurd this (by decide)
        · subst a
          subst a'
          have := hy.2 (hx.1 rfl)
          exact absurd this (by decide)
  intro x hx y hy hadj
  rw [mem_Sset] at hx hy
  obtain ⟨hne, hr | hr⟩ := hadj
  · exact key x y hx hy hne hr
  · exact key y x hy hx hne.symm hr

lemma weight_Sset (σ : ∀ k, Node par home entry live k) :
    ∑ x ∈ Sset par home h entry live code σ, wv par home h entry live x = Tg n h := by
  have hA : ∀ k, Ac par home h entry live (Sset par home h entry live code σ) k = 1 := by
    intro k
    unfold Ac
    rw [Finset.card_eq_one]
    refine ⟨σ k, ?_⟩
    ext v
    rw [Finset.mem_filter, Finset.mem_singleton, mem_Sset]
    simp [InS, nd]
  have hB : ∀ y, Bc par home h entry live (Sset par home h entry live code σ) y = 2 := by
    intro y
    unfold Bc
    simp only [mem_Sset, bt, InS]
    have e10 : ¬ (0 : Fin 3) = 1 := by decide
    have e21 : ¬ (2 : Fin 3) = 1 := by decide
    cases code y.1 (U par home entry live σ y.1) y.2 <;> simp [e10, e21]
  have hQ : Qs par home h entry live (Sset par home h entry live code σ) =
      Finset.univ \ Finset.univ.image (fun j => (j, perm par home entry live σ j)) := by
    ext z
    unfold Qs
    rw [Finset.mem_filter, Finset.mem_sdiff, mem_Sset]
    simp only [Finset.mem_univ, true_and, pn, InS, Finset.mem_image]
    constructor
    · rintro hz ⟨j, rfl⟩
      exact hz rfl
    · intro hz he
      exact hz ⟨z.1, Prod.ext rfl he⟩
  rw [weight_eq, hQ, compl_exc_card]
  simp only [hA, hB]
  unfold Tg
  simp [mul_comm]

lemma extract
    (hcode : ∀ c, c ≠ 0 → ∀ A ∈ live c, ∀ B ∈ live c, code c A = code c B → A = B)
    (S : Finset (Vert par home h entry live))
    (hS : Indep par home h entry live code S)
    (hw : ∑ x ∈ S, wv par home h entry live x = Tg n h) :
    ∃ σ, Cons par home entry live σ ∧ S = Sset par home h entry live code σ := by
  obtain ⟨a1, b2, q⟩ := (upper par home h entry live code S hS).2 hw
  have hex : ∀ k, ∃ v, nd par home h entry live k v ∈ S := by
    intro k
    have : 0 < Ac par home h entry live S k := by rw [a1 k]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.1 this
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  choose σ hσ using hex
  have huniq : ∀ k v, nd par home h entry live k v ∈ S ↔ v = σ k := by
    intro k v
    constructor
    · intro hv
      have hle : (Finset.univ.filter (fun v => nd par home h entry live k v ∈ S)).card ≤ 1 :=
        Ac_le par home h entry live code S hS k
      exact Finset.card_le_one.1 hle v (by simpa using hv) (σ k) (by simpa using hσ k)
    · rintro rfl
      exact hσ k
  have hQ : Qs par home h entry live S =
      Finset.univ \ Finset.univ.image (fun j => (j, perm par home entry live σ j)) := by
    refine Finset.eq_of_subset_of_card_le (Qs_sub par home h entry live code S hS σ hσ) ?_
    rw [compl_exc_card, q]
  have hbit : ∀ (c : Fin (t+1)) (b : Fin (h c)),
      (code c (U par home entry live σ c) b = true →
        bt par home h entry live c b 1 ∈ S ∧ bt par home h entry live c b 0 ∉ S ∧
          bt par home h entry live c b 2 ∉ S) ∧
      (code c (U par home entry live σ c) b = false →
        bt par home h entry live c b 1 ∉ S ∧ bt par home h entry live c b 0 ∈ S ∧
          bt par home h entry live c b 2 ∈ S) := by
    intro c b
    have hb := b2 ⟨c, b⟩
    unfold Bc at hb
    simp only at hb
    have opt : bt par home h entry live c b 1 ∉ S →
        bt par home h entry live c b 0 ∈ S ∧ bt par home h entry live c b 2 ∈ S := by
      intro h1
      rw [if_neg h1] at hb
      by_cases x : bt par home h entry live c b 0 ∈ S
      · by_cases y : bt par home h entry live c b 2 ∈ S
        · exact ⟨x, y⟩
        · rw [if_pos x, if_neg y] at hb
          omega
      · rw [if_neg x] at hb
        split_ifs at hb <;> omega
    constructor
    · intro hx
      have h0 : bt par home h entry live c b 0 ∉ S := by
        intro h0
        refine indep_rel par home h entry live code hS (hσ c) h0 (by simp [nd, bt]) ?_
        exact ⟨self par c, rfl, Or.inr ⟨hx, Or.inl ⟨rfl, rfl⟩⟩⟩
      have h1 : bt par home h entry live c b 1 ∈ S := by
        by_contra h1
        exact h0 (opt h1).1
      exact ⟨h1, bit_excl par home h entry live code S hS c b h1⟩
    · intro hx
      have h1 : bt par home h entry live c b 1 ∉ S := by
        intro h1
        refine indep_rel par home h entry live code hS (hσ c) h1 (by simp [nd, bt]) ?_
        exact ⟨self par c, rfl, Or.inl ⟨rfl, hx⟩⟩
      exact ⟨h1, opt h1⟩
  have hc : Cons par home entry live σ := by
    intro k d
    rcases d with ⟨c, hd⟩
    rcases hd with rfl | ⟨hc0, hpc⟩
    · rfl
    have m1 : (σ k).1.1.2 ⟨c, Or.inr ⟨hc0, hpc⟩⟩ ∈ live c :=
      (σ k).1.2.2.1 ⟨c, Or.inr ⟨hc0, hpc⟩⟩ hc0
    have m2 : U par home entry live σ c ∈ live c := (σ c).1.2.2.1 (self par c) hc0
    refine hcode c hc0 _ m1 _ m2 (funext fun b => ?_)
    cases hy : code c ((σ k).1.1.2 ⟨c, Or.inr ⟨hc0, hpc⟩⟩) b
    · have h1 : bt par home h entry live c b 1 ∉ S := by
        intro h1
        refine indep_rel par home h entry live code hS (hσ k) h1 (by simp [nd, bt]) ?_
        exact ⟨⟨c, Or.inr ⟨hc0, hpc⟩⟩, rfl, Or.inl ⟨rfl, hy⟩⟩
      cases hx : code c (U par home entry live σ c) b
      · rfl
      · exact absurd ((hbit c b).1 hx).1 h1
    · have h2 : bt par home h entry live c b 2 ∉ S := by
        intro h2
        refine indep_rel par home h entry live code hS (hσ k) h2 (by simp [nd, bt]) ?_
        exact ⟨⟨c, Or.inr ⟨hc0, hpc⟩⟩, rfl, Or.inr ⟨hy, Or.inr ⟨rfl, hpc⟩⟩⟩
      cases hx : code c (U par home entry live σ c) b
      · exact absurd ((hbit c b).2 hx).2.2 h2
      · rfl
  refine ⟨σ, hc, ?_⟩
  ext x
  rw [mem_Sset]
  rcases x with ⟨k, v⟩ | z | ⟨c, b, r⟩
  · exact huniq k v
  · have : z ∈ Qs par home h entry live S ↔ pn par home h entry live z ∈ S := by simp [Qs]
    change pn par home h entry live z ∈ S ↔ ¬ perm par home entry live σ z.1 = z.2
    rw [← this, hQ, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz he
      exact hz ⟨z.1, Prod.ext rfl he⟩
    · rintro hz ⟨j, rfl⟩
      exact hz rfl
  · change bt par home h entry live c b r ∈ S ↔
      (r = 1 ↔ code c (U par home entry live σ c) b = true)
    have e10 : ¬ (0 : Fin 3) = 1 := by decide
    have e21 : ¬ (2 : Fin 3) = 1 := by decide
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    cases hx : code c (U par home entry live σ c) b
    · obtain ⟨x1, x0, x2⟩ := (hbit c b).2 hx
      rcases hr with rfl | rfl | rfl <;> simp [x0, x1, x2, e10, e21]
    · obtain ⟨x1, x0, x2⟩ := (hbit c b).1 hx
      rcases hr with rfl | rfl | rfl <;> simp [x0, x1, x2, e10, e21]

def img (π : Equiv.Perm (Fin n)) (c : Fin (t+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∃ j, Sub par c (home j) ∧ π j = x)

lemma mem_img (π : Equiv.Perm (Fin n)) (c : Fin (t+1)) (x : Fin n) :
    x ∈ img par home π c ↔ ∃ j, Sub par c (home j) ∧ π j = x := by
  simp [img]

lemma img_rec (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (π : Equiv.Perm (Fin n)) (k : Fin (t+1)) (x : Fin n) :
    x ∈ img par home π k ↔ (∃ j : Rw home k, π j.1 = x) ∨
      ∃ d : Dom par k, d.1 ≠ k ∧ x ∈ img par home π d.1 := by
  simp only [mem_img]
  constructor
  · rintro ⟨j, hj, hx⟩
    rcases (sub_decomp par h0 k (home j)).1 hj with e | ⟨c, hc, hs⟩
    · exact Or.inl ⟨⟨j, e⟩, hx⟩
    · have hck : c ≠ k := by
        intro e
        have := hpar c hc.1
        rw [hc.2, e] at this
        exact lt_irrefl _ this
      exact Or.inr ⟨⟨c, Or.inr hc⟩, hck, j, hs, hx⟩
  · rintro (⟨⟨j, hj⟩, hx⟩ | ⟨⟨c, hd⟩, hck, j, hs, hx⟩)
    · exact ⟨j, (sub_decomp par h0 k (home j)).2 (Or.inl hj), hx⟩
    · rcases hd with e | hc
      · exact absurd e hck
      · exact ⟨j, (sub_decomp par h0 k (home j)).2 (Or.inr ⟨c, hc, hs⟩), hx⟩

lemma U_eq (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (σ : ∀ k, Node par home entry live k) (hc : Cons par home entry live σ)
    (k : Fin (t+1)) (x : Fin n) :
    x ∈ U par home entry live σ k ↔
      ∃ j, Sub par k (home j) ∧ perm par home entry live σ j = x := by
  induction hk : t + 1 - k.val using Nat.strong_induction_on generalizing k x with
  | _ m ih =>
    have child : ∀ d : Dom par k, d.1 ≠ k →
        (x ∈ U par home entry live σ d.1 ↔
          ∃ j, Sub par d.1 (home j) ∧ perm par home entry live σ j = x) := by
      rintro ⟨c, hd⟩ hck
      rcases hd with e | ⟨hc0, hpc⟩
      · exact absurd e hck
      have hlt := hpar c hc0
      rw [hpc] at hlt
      have hlt' : k.val < c.val := hlt
      have := c.isLt
      exact ih (t + 1 - c.val) (by omega) c x rfl
    have hv := (σ k).1.2.1 x
    change x ∈ U par home entry live σ k ↔ _ at hv
    rw [hv]
    constructor
    · rintro (⟨j, hj⟩ | ⟨d, hdk, hx⟩)
      · rw [perm_eq] at hj
        exact ⟨j.1, (sub_decomp par h0 k _).2 (Or.inl j.2), hj⟩
      · rw [hc k d, child d hdk] at hx
        obtain ⟨j, hs, hj⟩ := hx
        rcases d with ⟨c, e | hcc⟩
        · exact absurd e hdk
        · exact ⟨j, (sub_decomp par h0 k _).2 (Or.inr ⟨c, hcc, hs⟩), hj⟩
    · rintro ⟨j, hs, hj⟩
      rcases (sub_decomp par h0 k _).1 hs with e | ⟨c, hcc, hs'⟩
      · exact Or.inl ⟨⟨j, e⟩, by rw [perm_eq]; exact hj⟩
      · have hck : c ≠ k := by
          intro e
          have := hpar c hcc.1
          rw [hcc.2, e] at this
          exact lt_irrefl _ this
        refine Or.inr ⟨⟨c, Or.inr hcc⟩, hck, ?_⟩
        rw [hc k ⟨c, Or.inr hcc⟩, child ⟨c, Or.inr hcc⟩ hck]
        exact ⟨j, hs', hj⟩

lemma perm_bij (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (σ : ∀ k, Node par home entry live k) (hc : Cons par home entry live σ) :
    Function.Bijective (perm par home entry live σ) := by
  refine Finite.surjective_iff_bijective.1 (fun x => ?_)
  have hx : x ∈ U par home entry live σ 0 := (σ 0).1.2.2.2 rfl x
  obtain ⟨j, _, hj⟩ := (U_eq par home entry live h0 hpar σ hc 0 x).1 hx
  exact ⟨j, hj⟩

lemma mk_valid (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (π : Equiv.Perm (Fin n)) (hlive : ∀ i, i ≠ 0 → img par home π i ∈ live i) (k : Fin (t+1)) :
    Valid par home live k (fun j => π j.1, fun d => img par home π d.1) := by
  refine ⟨fun x => ?_, fun d hd => hlive _ hd, fun hk x => ?_⟩
  · exact img_rec (par := par) (home := home) h0 hpar π k x
  · change x ∈ img par home π k
    rw [mem_img, hk]
    exact ⟨π.symm x, sub_root par hpar _, π.apply_symm_apply x⟩

def Kp (π : Equiv.Perm (Fin n)) : Prop := ∀ i, i ≠ 0 → img par home π i ∈ live i

section Count

variable (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)

def mk (π : Equiv.Perm (Fin n)) (hk : Kp par home live π)
    (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1))) :
    ∀ k, Node par home entry live k := fun k =>
  ⟨⟨(fun j => π j.1, fun d => img par home π d.1),
    mk_valid par home live h0 hpar π hk k⟩, idx k⟩

lemma mk_cons (π : Equiv.Perm (Fin n)) (hk : Kp par home live π)
    (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1))) :
    Cons par home entry live (mk par home entry live h0 hpar π hk idx) :=
  fun _ _ => rfl

lemma mk_inj (π π' : Equiv.Perm (Fin n)) (hk : Kp par home live π) (hk' : Kp par home live π')
    (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1)))
    (idx' : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π' j.1)))
    (he : mk par home entry live h0 hpar π hk idx =
      mk par home entry live h0 hpar π' hk' idx') :
    (⟨π, idx⟩ : Σ π : Equiv.Perm (Fin n), ∀ k : Fin (t+1),
      Fin (∏ j : Rw home k, entry j.1 (π j.1))) = ⟨π', idx'⟩ := by
  have hπ : π = π' := by
    refine Equiv.ext (fun j => ?_)
    exact congrArg (fun σ => perm par home entry live σ j) he
  subst hπ
  have : idx = idx' := by
    funext k
    have := congrFun he k
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  rw [this]

lemma mk_surj (σ : ∀ k, Node par home entry live k) (hc : Cons par home entry live σ) :
    ∃ (π : Equiv.Perm (Fin n)) (hk : Kp par home live π)
      (idx : ∀ k : Fin (t+1), Fin (∏ j : Rw home k, entry j.1 (π j.1))),
      mk par home entry live h0 hpar π hk idx = σ := by
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective _ (perm_bij par home entry live h0 hpar σ hc)
  have hf : ∀ k, (σ k).1.1.1 = fun j => π j.1 := by
    intro k
    funext j
    exact perm_eq par home entry live σ j
  have hw : ∀ k, wt par home entry k (σ k).1.1 =∏ j : Rw home k, entry j.1 (π j.1) := by
    intro k
    unfold wt
    rw [hf]
  have himg : ∀ k (d : Dom par k), img par home π d.1 = (σ k).1.1.2 d := by
    intro k d
    rw [hc k d]
    ext x
    rw [mem_img, U_eq par home entry live h0 hpar σ hc]
    rfl
  have hk : Kp par home live π := by
    intro i hi
    have := himg i (self par i)
    change img par home π i = _ at this
    rw [this]
    exact (σ i).1.2.2.1 (self par i) hi
  refine ⟨π, hk, fun k => Fin.cast (hw k) (σ k).2, ?_⟩
  funext k
  refine Sigma.ext ?_ ?_
  · apply Subtype.ext
    exact Prod.ext (hf k).symm (funext fun d => himg k d)
  · exact (Fin.heq_ext_iff (hw k).symm).2 rfl

def Sols (X : Finset (Fin n × Fin n)) : Finset (∀ k, Node par home entry live k) :=
  Finset.univ.filter (fun σ => Cons par home entry live σ ∧
    ∀ j c, (j,c) ∈ X ↔ perm par home entry live σ j = c)

include h0 hpar in
lemma count (X : Finset (Fin n × Fin n)) :
    (Sols par home entry live X).card =
      ∑ π : Equiv.Perm (Fin n),
        if (∀ j c, (j,c) ∈ X ↔ π j = c) ∧ Kp par home live π
        then ∏ j, entry j (π j) else 0 := by
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π => (∀ j c, (j,c) ∈ X ↔ π j = c) ∧ Kp par home live π)
  let Dm : Finset (Σ π : Equiv.Perm (Fin n), ∀ k : Fin (t+1),
      Fin (∏ j : Rw home k, entry j.1 (π j.1))) := P.sigma (fun _ => Finset.univ)
  have hcard : Dm.card = (Sols par home entry live X).card := by
    refine Finset.card_bij
      (fun a ha => mk par home entry live h0 hpar a.1
        (Finset.mem_filter.1 (Finset.mem_sigma.1 ha).1).2.2 a.2) ?_ ?_ ?_
    · intro a ha
      have hP := (Finset.mem_sigma.1 ha).1
      rw [Sols, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, mk_cons par home entry live h0 hpar _ _ _,
        (Finset.mem_filter.1 hP).2.1⟩
    · intro a _ b _ he
      exact mk_inj par home entry live h0 hpar _ _ _ _ _ _ he
    · intro σ hσ
      rw [Sols, Finset.mem_filter] at hσ
      obtain ⟨_, hc, hX⟩ := hσ
      obtain ⟨π, hk, idx, he⟩ := mk_surj par home entry live h0 hpar σ hc
      have hXπ : ∀ j c, (j,c) ∈ X ↔ π j = c := by
        intro j c
        rw [hX, ← he]
        rfl
      refine ⟨⟨π, idx⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hXπ, hk⟩,
        Finset.mem_univ _⟩, he⟩
  rw [← hcard, Finset.card_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  refine if_congr Iff.rfl ?_ rfl
  rw [Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Fintype.prod_fiberwise home (fun j => entry j (π j))

end Count

def Cover (C : Finset (Vert par home h entry live)) : Prop :=
  ∀ x y, (Gr par home h entry live code).Adj x y → x ∈ C ∨ y ∈ C

lemma cover_iff (C : Finset (Vert par home h entry live)) :
    Cover par home h entry live code C ↔ Indep par home h entry live code Cᶜ := by
  constructor
  · intro hC x hx y hy ha
    rcases hC x y ha with a | a
    · exact Finset.mem_compl.1 hx a
    · exact Finset.mem_compl.1 hy a
  · intro hI x y ha
    by_contra hn
    rw [not_or] at hn
    exact hI x (Finset.mem_compl.2 hn.1) y (Finset.mem_compl.2 hn.2) ha

def side : Vert par home h entry live → Fin (t+1)
  | Sum.inl a => a.1
  | Sum.inr (Sum.inl z) => home z.1
  | Sum.inr (Sum.inr y) => if y.2.2 = 2 then par y.1 else y.1

def Dset (i : Fin (t+1)) : Finset (Vert par home h entry live) :=
  Finset.univ.image (fun b : Fin (h i) => bt par home h entry live i b 1)

def Aset (i : Fin (t+1)) : Finset (Vert par home h entry live) :=
  Finset.univ.filter (fun x => Sub par i (side par home h entry live x))

lemma rel_side (x y : Vert par home h entry live)
    (hr : Rel par home h entry live code x y) (i : Fin (t+1))
    (hx : x ∉ Dset par home h entry live i) (hy : y ∉ Dset par home h entry live i) :
    Sub par i (side par home h entry live x) ↔ Sub par i (side par home h entry live y) := by
  have mid : ∀ (c : Fin (t+1)) (b : Fin (h c)),
      bt par home h entry live c b 1 ∉ Dset par home h entry live i →
      (Sub par i c ↔ Sub par i (par c)) := by
    intro c b hn
    refine sub_step par (fun e => hn ?_)
    subst e
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩
  have e12 : ¬ (1 : Fin 3) = 2 := by decide
  have e02 : ¬ (0 : Fin 3) = 2 := by decide
  rcases x with ⟨k, v⟩ | z | ⟨c, b, r⟩
  · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩
    · simp only [Rel] at hr
      simp only [side, hr]
    · simp only [Rel] at hr
      obtain ⟨hj, _⟩ := hr
      simp only [side, hj]
    · simp only [Rel] at hr
      obtain ⟨d, hd, hr⟩ := hr
      rcases hr with ⟨h1, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · subst h1
        simp only [side, if_neg e12]
        rcases d with ⟨dv, e | e⟩
        · have : c' = k := hd.symm.trans e
          rw [this]
        · have : par c' = k := by
            have hdv : dv = c' := hd
            rw [← hdv]
            exact e.2
          rw [← this]
          exact (mid c' b' hy).symm
      · subst h1
        simp only [side, if_neg e02, h2]
      · subst h1
        simp only [side, if_true, h2]
  · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩ <;> simp only [Rel] at hr
  · rcases y with ⟨k', v'⟩ | z' | ⟨c', b', r'⟩
    · simp only [Rel] at hr
    · simp only [Rel] at hr
    · simp only [Rel] at hr
      obtain ⟨h1, h2, h3⟩ := hr
      subst h1
      have h2' : b = b' := Fin.ext h2
      subst h2'
      rcases h3 with ⟨a, a'⟩ | ⟨a, a'⟩
      · subst a
        subst a'
        simp only [side, if_neg e12, if_neg e02]
      · subst a
        subst a'
        simp only [side, if_neg e12, if_true]
        exact mid c b hx

end Build

lemma transport {V : Type} [Fintype V] (home : Fin n → Fin (t+1)) (h : Fin (t+1) → ℕ)
    (rows : Fin (t+1) → Finset (Fin n)) (value : Finset (Fin n × Fin n) → ℕ)
    (K : ℕ) (G : SimpleGraph V) (w : V → ℕ) (p : Fin n × Fin n → V)
    (D A : Fin (t+1) → Finset V)
    (hp : Function.Injective p) (hpD : ∀ i j c, p (j,c) ∉ D i)
    (hD : ∀ i, (D i).card ≤ h i)
    (hA : ∀ i, i ≠ 0 → (∀ j c, p (j,c) ∈ A i ↔ j ∈ rows i) ∧
      ∀ x y, G.Adj x y → x ∉ D i → y ∉ D i → (x ∈ A i ↔ y ∈ A i))
    (hw : ∀ x, 0 < w x) (hwp : ∀ z, w (p z) = 1)
    (hdis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hex : ∃ C : Finset V, (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) ∧ C.sum w = K)
    (hmin : ∀ C : Finset V, (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) → K ≤ C.sum w)
    (hval : ∀ X, value X = (Finset.univ.filter (fun C : Finset V =>
      (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) ∧ C.sum w = K ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card) :
    ∀ (clean : Bool),
    ∃ (v K : ℕ) (G : SimpleGraph (Fin v)) (w : Fin v → ℕ)
      (p : Fin n × Fin n → Fin v) (I O : Finset (Fin v))
      (D A : Fin (t+1) → Finset (Fin v)),
      Function.Injective p ∧ (∀ i j c, p (j,c) ∉ D i) ∧
      (∀ i, (D i).card ≤ h i) ∧
      (∀ i, i ≠ 0 →
        (∀ j c, p (j,c) ∈ A i ↔ j ∈ rows i) ∧
        ∀ x y, G.Adj x y → x ∉ D i → y ∉ D i → (x ∈ A i ↔ y ∈ A i)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ x, 0 < w x) ∧ (∀ z, w (p z) = 1) ∧
        ∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      let cover := fun C : Finset (Fin v) => ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X, value X = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card := by
  intro clean
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E : Finset V ≃ Finset (Fin (Fintype.card V)) := e.finsetCongr
  have hmem : ∀ (S : Finset V) (x : Fin (Fintype.card V)), x ∈ E S ↔ e.symm x ∈ S := by
    intro S x
    simp [E, Finset.mem_map_equiv]
  have hmem' : ∀ (S : Finset V) (a : V), e a ∈ E S ↔ a ∈ S := by
    intro S a
    rw [hmem, e.symm_apply_apply]
  have hsum : ∀ S : Finset V, (E S).sum (fun x => w (e.symm x)) = S.sum w := by
    intro S
    simp [E, Finset.sum_map]
  have hcov : ∀ S : Finset V,
      (∀ x y, (G.comap e.symm).Adj x y → x ∈ E S ∨ y ∈ E S) ↔
        (∀ x y, G.Adj x y → x ∈ S ∨ y ∈ S) := by
    intro S
    constructor
    · intro hc x y ha
      have := hc (e x) (e y) (by simpa using ha)
      rwa [hmem', hmem'] at this
    · intro hc x y ha
      rw [hmem, hmem]
      exact hc _ _ ha
  refine ⟨Fintype.card V, K, G.comap e.symm, fun x => w (e.symm x), fun z => e (p z), ∅, ∅,
    fun i => E (D i), fun i => E (A i), e.injective.comp hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j c
    rw [hmem']
    exact hpD i j c
  · intro i
    simpa [E] using hD i
  · intro i hi
    refine ⟨fun j c => ?_, fun x y ha hx hy => ?_⟩
    · rw [hmem']
      exact (hA i hi).1 j c
    · rw [hmem] at hx hy ⊢
      rw [hmem]
      exact (hA i hi).2 _ _ ha hx hy
  · intro _
    refine ⟨rfl, rfl, fun x => hw _, fun z => by simpa using hwp z, fun i j hij => ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hmem] at hx hx'
    exact Finset.disjoint_left.1 (hdis i j hij) hx hx'
  · intro cover
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨C, hc, hs⟩ := hex
      exact ⟨E C, (hcov C).2 hc, (hsum C).trans hs⟩
    · intro C hc
      obtain ⟨S, rfl⟩ := E.surjective C
      rw [hsum]
      exact hmin S ((hcov S).1 hc)
    · intro X
      rw [hval]
      refine Finset.card_equiv E (fun C => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cover, hcov, hsum, hmem',
        Finset.empty_subset, Finset.disjoint_empty_right]

lemma build (par : Fin (t+1) → Fin (t+1)) (home : Fin n → Fin (t+1)) (h : Fin (t+1) → ℕ)
    (entry : Fin n → Fin n → ℕ) (h0 : par 0 = 0) (hpar : ∀ i, i ≠ 0 → par i < i)
    (hh0 : h 0 = 0)
    (rows : Fin (t+1) → Finset (Fin n)) (hrows : ∀ i j, j ∈ rows i ↔ Sub par i (home j))
    (live : Fin (t+1) → Finset (Finset (Fin n)))
    (hgood : ∃ π : Equiv.Perm (Fin n), (∀ j, 0 < entry j (π j)) ∧ Kp par home live π)
    (hbound : ∀ i, i ≠ 0 → (live i).card ≤ 2 ^ h i)
    (value : Finset (Fin n × Fin n) → ℕ)
    (hvalue : ∀ X, value X = ∑ π : Equiv.Perm (Fin n),
        if (∀ j c, (j,c) ∈ X ↔ π j = c) ∧ Kp par home live π
        then ∏ j, entry j (π j) else 0) :
    ∀ (clean : Bool),
    ∃ (v K : ℕ) (G : SimpleGraph (Fin v)) (w : Fin v → ℕ)
      (p : Fin n × Fin n → Fin v) (I O : Finset (Fin v))
      (D A : Fin (t+1) → Finset (Fin v)),
      Function.Injective p ∧ (∀ i j c, p (j,c) ∉ D i) ∧
      (∀ i, (D i).card ≤ h i) ∧
      (∀ i, i ≠ 0 →
        (∀ j c, p (j,c) ∈ A i ↔ j ∈ rows i) ∧
        ∀ x y, G.Adj x y → x ∉ D i → y ∉ D i → (x ∈ A i ↔ y ∈ A i)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ x, 0 < w x) ∧ (∀ z, w (p z) = 1) ∧
        ∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      let cover := fun C : Finset (Fin v) => ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X, value X = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card := by
  have hcodes : ∀ c : Fin (t+1), ∃ code : Finset (Fin n) → Fin (h c) → Bool,
      c ≠ 0 → ∀ A ∈ live c, ∀ B ∈ live c, code A = code B → A = B := by
    intro c
    by_cases hc : c = 0
    · exact ⟨fun _ _ => false, fun h => absurd hc h⟩
    have hle : Fintype.card (live c) ≤ Fintype.card (Fin (h c) → Bool) := by
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact hbound c hc
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun A => if hA : A ∈ live c then emb ⟨A, hA⟩ else fun _ => false,
      fun _ A hA B hB he => ?_⟩
    simp only [dif_pos hA, dif_pos hB] at he
    exact congrArg Subtype.val (emb.injective he)
  choose code hcode' using hcodes
  let T := Tg n h
  let total := ∑ x : Vert par home h entry live, wv par home h entry live x
  have hsplit : ∀ C : Finset (Vert par home h entry live),
      ∑ x ∈ C, wv par home h entry live x + ∑ x ∈ Cᶜ, wv par home h entry live x = total :=
    fun C => Finset.sum_add_sum_compl C _
  obtain ⟨π0, hπ0, hk0⟩ := hgood
  have hpos : ∀ k : Fin (t+1), 0 < ∏ j : Rw home k, entry j.1 (π0 j.1) :=
    fun k => Finset.prod_pos (fun j _ => hπ0 j.1)
  let σ0 := mk par home entry live h0 hpar π0 hk0 (fun k => ⟨0, hpos k⟩)
  have hσ0 : Cons par home entry live σ0 := mk_cons par home entry live h0 hpar _ _ _
  have hex : ∀ σ, Cons par home entry live σ →
      Cover par home h entry live code (Sset par home h entry live code σ)ᶜ ∧
      ∑ x ∈ (Sset par home h entry live code σ)ᶜ, wv par home h entry live x = total - T := by
    intro σ hc
    constructor
    · rw [cover_iff, compl_compl]
      exact indep_Sset par home h entry live code σ hc
    · have h1 := hsplit (Sset par home h entry live code σ)
      rw [weight_Sset] at h1
      change T + _ = total at h1
      omega
  have hTle : T ≤ total := by
    have h1 := hsplit (Sset par home h entry live code σ0)
    rw [weight_Sset] at h1
    change T + _ = total at h1
    omega
  refine transport (V := Vert par home h entry live) home h rows value (total - T)
    (Gr par home h entry live code) (fun x => wv par home h entry live x)
    (pn par home h entry live)
    (Dset par home h entry live) (Aset par home h entry live)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b hab
    exact Sum.inl_injective (Sum.inr_injective hab)
  · intro i j c hm
    obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hm
    simp [bt, pn] at hb
  · intro i
    refine le_trans Finset.card_image_le ?_
    simp
  · intro i _
    constructor
    · intro j c
      rw [hrows, Aset, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    · intro x y ha hx hy
      simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨_, hr | hr⟩ := ha
      · exact rel_side par home h entry live code x y hr i hx hy
      · exact (rel_side par home h entry live code y x hr i hy hx).symm
  · rintro (a | z | y)
    · simp [wv, Wg]
    · simp [wv]
    · simp only [wv, Wg]
      split_ifs <;> omega
  · intro z
    rfl
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', _, hb⟩ := Finset.mem_image.1 hx'
    simp only [bt, Sum.inr.injEq, Sigma.mk.inj_iff] at hb
    exact hij hb.1.symm
  · exact ⟨_, hex σ0 hσ0⟩
  · intro C hC
    have hI := (cover_iff par home h entry live code C).1 hC
    have h1 := (upper par home h entry live code Cᶜ hI).1
    have h2 := hsplit C
    change ∑ x ∈ Cᶜ, wv par home h entry live x ≤ T at h1
    change total - T ≤ ∑ x ∈ C, wv par home h entry live x
    omega
  · intro X
    have hcnt : value X = (Sols par home entry live X).card := by
      rw [hvalue, count par home entry live h0 hpar X]
    rw [hcnt]
    have hcode : ∀ c, c ≠ 0 → ∀ A ∈ live c, ∀ B ∈ live c, code c A = code c B → A = B := hcode'
    refine Finset.card_bij (fun σ _ => (Sset par home h entry live code σ)ᶜ) ?_ ?_ ?_
    · intro σ hσ
      rw [Sols, Finset.mem_filter] at hσ
      obtain ⟨_, hc, hX⟩ := hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hex σ hc).1, (hex σ hc).2, fun z => ?_⟩
      rw [Finset.mem_compl, mem_Sset]
      simp only [pn, InS, not_not]
      exact hX z.1 z.2
    · intro σ _ σ' _ he
      have he' := compl_injective he
      funext k
      have hm : nd par home h entry live k (σ k) ∈ Sset par home h entry live code σ' := by
        rw [← he', mem_Sset]
        exact rfl
      rw [mem_Sset] at hm
      exact hm
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨hc, hw, hX⟩ := hC
      have hI := (cover_iff par home h entry live code C).1 hc
      have hW : ∑ x ∈ Cᶜ, wv par home h entry live x = T := by
        have h2 := hsplit C
        omega
      obtain ⟨σ, hσ, hS⟩ := extract par home h entry live code hcode Cᶜ hI hW
      have hCS : (Sset par home h entry live code σ)ᶜ = C := by rw [← hS, compl_compl]
      refine ⟨σ, ?_, hCS⟩
      rw [Sols, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hσ, fun j c => ?_⟩
      rw [hX, ← hCS, Finset.mem_compl, mem_Sset]
      simp only [pn, InS, not_not]


end
end P1598

end PEqualNP.Outside.L_lib_1619


theorem PEqualNP.Outside.L_lib_1619 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n t : Nat) (W : Fin n → Fin n → Nat),
  let J := Fin (t+1)
  ∀ (par : J → J) (home : Fin n → J) (h : J → Nat),
  par 0 = 0 → (∀ e, e ≠ 0 → par e < e) → h 0 = 0 →
  let rows := fun e : J => Finset.univ.filter (fun j : Fin n =>
    ∃ m : Nat, (par^[m]) (home j) = e)
  let word := fun (x : Fin n → Fin n) => Finset.univ.image (fun j => (j, x j))
  let mass := fun π : Equiv.Perm (Fin n) => ∏ j, W j (π j)
  (∃ π, 0 < mass π) →
  let state := fun (e : J) (π : Equiv.Perm (Fin n)) => (rows e).image (fun j => π j)
  let kept := fun (S : J → Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n)) =>
    ∀ e : J, e ≠ 0 → state e π ∈ S e
  let prune := fun (S : J → Finset (Finset (Fin n))) (X : Finset (Fin n × Fin n)) =>
    ∑ π : Equiv.Perm (Fin n), if word (fun j => π j) = X ∧ kept S π then mass π else 0
  let cuts := fun x : Fin n → Fin n => (Finset.univ.filter (fun e : J =>
    e ≠ 0 ∧ ¬ Function.Injective x ∧ Set.InjOn x (↑(rows e) : Set (Fin n)) ∧
      Set.InjOn x (↑(rows e) : Set (Fin n))ᶜ)).card
  let host := fun (clean : Bool) (F : Finset (Fin n × Fin n) → Nat) =>
    ∃ (v K : Nat) (G : SimpleGraph (Fin v)) (w : Fin v → Nat)
      (p : Fin n × Fin n → Fin v) (I O : Finset (Fin v)) (D A : J → Finset (Fin v)),
      Function.Injective p ∧ (∀ e z, p z ∉ D e) ∧ (∀ e, (D e).card ≤ h e) ∧
      (∀ e : J, e ≠ 0 → (∀ j c, p (j,c) ∈ A e ↔ j ∈ rows e) ∧
        ∀ a b, G.Adj a b → a ∉ D e → b ∉ D e → (a ∈ A e ↔ b ∈ A e)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ z, 0 < w z) ∧ (∀ z, w (p z) = 1) ∧
        ∀ e f, e ≠ f → Disjoint (D e) (D f)) ∧
      let cover := fun C : Finset (Fin v) => ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X, F X = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        ∀ z, z ∈ X ↔ p z ∈ C)).card
  ∀ F, host false F →
    ∃ S : J → Finset (Finset (Fin n)), (∀ e, (S e).card ≤ 2 ^ h e) ∧
      host true (prune S) ∧
      (∑ π : Equiv.Perm (Fin n), if kept S π then 0 else mass π) ≤
        (∑ π : Equiv.Perm (Fin n), (mass π - F (word (fun j => π j)))) +
        ∑ x : Fin n → Fin n, cuts x * F (word x) := by
  intro n t W J par home h h0 hpar hh0 rows word mass hmass state kept prune cuts host F hF
  have hword : ∀ x : Fin n → Fin n, word x = PEqualNP.Outside.L_lib_1619.wordFn x :=
    fun x => PEqualNP.Outside.L_lib_1619.image_congr_dec _ _ _ _
  have hstate : ∀ e π, state e π = PEqualNP.Outside.L_lib_1619.stateFn (rows e) π :=
    fun e π => PEqualNP.Outside.L_lib_1619.image_congr_dec _ _ _ _
  have hrows : ∀ i j, j ∈ rows i ↔ PEqualNP.Outside.L_lib_1619.Sub par i (home j) := by
    intro i j
    simp [rows, PEqualNP.Outside.L_lib_1619.Sub]
  have himg : ∀ (π : Equiv.Perm (Fin n)) i,
      PEqualNP.Outside.L_lib_1619.img par home π i = state i π := by
    intro π i
    ext x
    rw [PEqualNP.Outside.L_lib_1619.mem_img]
    rw [hstate, PEqualNP.Outside.L_lib_1619.stateFn, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hx⟩
      exact ⟨j, (hrows i j).2 hj, hx⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨j, (hrows i j).1 hj, hx⟩
  have hbuild : ∀ S : J → Finset (Finset (Fin n)), (∀ e, (S e).card ≤ 2 ^ h e) →
      (∃ π, 0 < mass π ∧ kept S π) → host true (prune S) := by
    intro S hS hπ
    have hK : ∀ π, kept S π ↔ PEqualNP.Outside.L_lib_1619.Kp par home S π := by
      intro π
      constructor
      · intro hk i hi
        rw [himg]
        exact hk i hi
      · intro hk i hi
        rw [← himg]
        exact hk i hi
    have hW : ∀ (π : Equiv.Perm (Fin n)) X, word (fun j => π j) = X ↔ ∀ j c, (j,c) ∈ X ↔ π j = c := by
      intro π X
      constructor
      · rintro rfl j c
        rw [hword, PEqualNP.Outside.L_lib_1619.wordFn, Finset.mem_image]
        constructor
        · rintro ⟨j', _, hj'⟩
          rcases Prod.mk.inj hj' with ⟨rfl, rfl⟩
          rfl
        · rintro rfl
          exact ⟨j, Finset.mem_univ _, rfl⟩
      · intro hX
        ext ⟨j, c⟩
        rw [hX]
        rw [hword, PEqualNP.Outside.L_lib_1619.wordFn, Finset.mem_image]
        constructor
        · rintro ⟨j', _, hj'⟩
          rcases Prod.mk.inj hj' with ⟨rfl, rfl⟩
          rfl
        · rintro rfl
          exact ⟨j, Finset.mem_univ _, rfl⟩
    obtain ⟨π0, hm0, hk0⟩ := hπ
    have hgood : ∃ π : Equiv.Perm (Fin n), (∀ j, 0 < W j (π j)) ∧
        PEqualNP.Outside.L_lib_1619.Kp par home S π := by
      refine ⟨π0, fun j => ?_, (hK π0).1 hk0⟩
      have := Finset.prod_ne_zero_iff.1 (Nat.pos_iff_ne_zero.1 hm0) j (Finset.mem_univ _)
      exact Nat.pos_iff_ne_zero.2 this
    open Classical in
    have hvalue : ∀ X, prune S X = ∑ π : Equiv.Perm (Fin n),
        if (∀ j c, (j,c) ∈ X ↔ π j = c) ∧ PEqualNP.Outside.L_lib_1619.Kp par home S π
        then ∏ j, W j (π j) else 0 := by
      intro X
      refine PEqualNP.Outside.L_lib_1619.sum_univ_congr_fintype _ _ _ _ fun π => ?_
      have e1 := hW π X
      have e2 := hK π
      by_cases hc : word (fun j => π j) = X ∧ kept S π
      · rw [if_pos hc, if_pos ⟨e1.1 hc.1, e2.1 hc.2⟩]
      · rw [if_neg hc, if_neg (fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩)]
    obtain ⟨v, K, G, w, p, I, O, D, A, h1, h2, h3, h4, h5, h6⟩ :=
      PEqualNP.Outside.L_lib_1619.build par home h W h0 hpar hh0 rows hrows S hgood
        (fun i _ => hS i) (prune S) hvalue true
    obtain ⟨h7, h8, h9⟩ := h6
    exact ⟨v, K, G, w, p, I, O, D, A, h1, fun e z => h2 e z.1 z.2, h3, h4, h5, h7, h8,
      fun X => by rw [h9 X]; congr!⟩
  obtain ⟨v, K, G, w, p, I, O, D, A, hp, hpD, hDc, hA, -, hex, hmin, hcnt⟩ := hF
  open Classical in
  have hcutS : ∀ e : J, ∃ S : Finset (Finset (Fin n)), S.card ≤ 2 ^ h e ∧
      (e ≠ 0 → (∑ π : Equiv.Perm (Fin n), if PEqualNP.Outside.L_lib_1619.stateFn (rows e) π ∈ S
          then 0 else F (PEqualNP.Outside.L_lib_1619.wordFn (fun j => π j))) ≤
        ∑ x : Fin n → Fin n, if (¬ Function.Injective x ∧ Set.InjOn x (↑(rows e) : Set (Fin n)) ∧
          Set.InjOn x (↑(rows e) : Set (Fin n))ᶜ)
          then F (PEqualNP.Outside.L_lib_1619.wordFn x) else 0) := by
    intro e
    by_cases he : e = 0
    · exact ⟨∅, by simp, fun h' => absurd he h'⟩
    have hR : PEqualNP.Outside.L_lib_1619.hostRel (h := h e) (rows e) false F := by
      refine ⟨v, K, G, w, p, I, O, D e, A e, hp, hDc e, fun z => hpD e z, (hA e he).1,
        (hA e he).2, ?_⟩
      refine ⟨fun hc => absurd hc (by decide), hex, hmin, fun X => ?_⟩
      rw [hcnt X]
      congr!
    obtain ⟨ι, hι, Lf, Rf, hcard, hfac⟩ := PEqualNP.Outside.L_lib_1619.host_factor (rows e) F hR
    obtain ⟨S, hS, hb⟩ := PEqualNP.Outside.L_lib_1619.cut_bound (h := h e) (rows e) F ι Lf Rf
      hcard hfac
    exact ⟨S, hS, fun _ => hb⟩
  choose S0 hS0card hS0 using hcutS
  open Classical in
  have hfin : ∃ S : J → Finset (Finset (Fin n)), (∀ e, (S e).card ≤ 2 ^ h e) ∧
      host true (prune S) ∧
      ∀ π : Equiv.Perm (Fin n), @ite _ (kept S π) (Classical.propDecidable _) 0 (mass π) ≤
        @ite _ (kept S0 π) (Classical.propDecidable _) 0 (mass π) := by
    by_cases hlive : ∃ π, 0 < mass π ∧ kept S0 π
    · exact ⟨S0, hS0card, hbuild S0 hS0card hlive, fun π => le_refl _⟩
    · obtain ⟨π0, hπ0⟩ := hmass
      let S1 : J → Finset (Finset (Fin n)) := fun e => {state e π0}
      have hS1 : ∀ e, (S1 e).card ≤ 2 ^ h e := by
        intro e
        simp only [S1, Finset.card_singleton]
        exact Nat.one_le_two_pow
      refine ⟨S1, hS1, hbuild S1 hS1 ⟨π0, hπ0, fun e _ => Finset.mem_singleton_self _⟩,
        fun π => ?_⟩
      by_cases hk : kept S0 π
      · have hm : mass π = 0 := by
          by_contra hm
          exact hlive ⟨π, Nat.pos_of_ne_zero hm, hk⟩
        rw [if_pos hk, hm]
        split_ifs <;> exact le_refl _
      · rw [if_neg hk]
        split_ifs
        · exact Nat.zero_le _
        · exact le_refl _
  obtain ⟨S, hS1, hS2, hS3⟩ := hfin
  refine ⟨S, hS1, hS2, le_trans (Finset.sum_le_sum fun π _ => hS3 π) ?_⟩
  refine PEqualNP.Outside.L_lib_1619.ineq_core _ _ _ mass (fun π => F (word fun j => π j))
    (fun x => F (word x)) (fun e π => e ≠ 0 ∧ state e π ∉ S0 e)
    (fun e x => e ≠ 0 ∧ ¬ Function.Injective x ∧ Set.InjOn x (↑(rows e) : Set (Fin n)) ∧
      Set.InjOn x (↑(rows e) : Set (Fin n))ᶜ) (kept S0) ?_ ?_
  · intro π hk
    by_contra hne
    apply hk
    intro e he
    by_contra hs
    exact hne ⟨e, Finset.mem_univ _, he, hs⟩
  · intro e _
    by_cases he : e = 0
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun π _ => ?_)) (Nat.zero_le _)
      rw [if_neg (fun hc => hc.1 he)]
    have hb := hS0 e he
    refine le_trans (le_of_eq ?_) (le_trans hb (le_of_eq ?_))
    · refine PEqualNP.Outside.L_lib_1619.sum_univ_congr_fintype _ _ _ _ fun π => ?_
      rw [hstate, hword]
      by_cases hm : PEqualNP.Outside.L_lib_1619.stateFn (rows e) π ∈ S0 e
      · rw [if_pos hm, if_neg (fun hc => hc.2 hm)]
      · rw [if_neg hm, if_pos ⟨he, hm⟩]
    · refine PEqualNP.Outside.L_lib_1619.sum_univ_congr_fintype _ _ _ _ fun x => ?_
      rw [hword]
      by_cases hc : ¬ Function.Injective x ∧ Set.InjOn x (↑(rows e) : Set (Fin n)) ∧
          Set.InjOn x (↑(rows e) : Set (Fin n))ᶜ
      · rw [if_pos hc, if_pos ⟨he, hc⟩]
      · rw [if_neg hc, if_neg (fun h' => hc h'.2)]
