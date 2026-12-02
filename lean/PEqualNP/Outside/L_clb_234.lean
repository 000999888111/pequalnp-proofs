import Mathlib

namespace PEqualNP.Outside.L_clb_234_aux

open scoped Affine BigOperators

private theorem blocksCardOfPairs {α : Type*} [Fintype α]
    (F : Finset (Finset α)) {q : ℕ}
    (hsize : ∀ A ∈ F, A.card = q)
    (hpair : ∀ x y : α, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hq : 0 < q * (q - 1)) :
    F.card = Fintype.card α * (Fintype.card α - 1) / (q * (q - 1)) := by
  classical
  have hd : (F : Set (Finset α)).PairwiseDisjoint Finset.offDiag := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    obtain ⟨hxA, hyA, hxy⟩ := Finset.mem_offDiag.mp hpA
    obtain ⟨hxB, hyB, _⟩ := Finset.mem_offDiag.mp hpB
    obtain ⟨C, _, hC⟩ := hpair p.1 p.2 hxy
    exact hne ((hC A ⟨hA, hxA, hyA⟩).trans (hC B ⟨hB, hxB, hyB⟩).symm)
  have hu : F.biUnion Finset.offDiag = (Finset.univ : Finset α).offDiag := by
    ext p
    constructor
    · intro hp
      obtain ⟨A, _, hpA⟩ := Finset.mem_biUnion.mp hp
      exact Finset.offDiag_mono (Finset.subset_univ A) hpA
    · intro hp
      have hxy := (Finset.mem_offDiag.mp hp).2.2
      obtain ⟨A, ⟨hA, hxA, hyA⟩, _⟩ := hpair p.1 p.2 hxy
      exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_offDiag.mpr ⟨hxA, hyA, hxy⟩⟩
  have hc : F.card * (q * (q - 1)) = Fintype.card α * (Fintype.card α - 1) := calc
    F.card * (q * (q - 1)) = ∑ A ∈ F, A.offDiag.card := by
      symm
      apply Finset.sum_const_nat
      intro A hA
      rw [Finset.offDiag_card, hsize A hA, Nat.mul_sub, Nat.mul_one]
    _ = (F.biUnion Finset.offDiag).card := (Finset.card_biUnion hd).symm
    _ = Fintype.card α * (Fintype.card α - 1) := by
      rw [hu, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub, Nat.mul_one]
  rw [← hc, Nat.mul_comm F.card, Nat.mul_div_cancel_left _ hq]

theorem affineBlocks (q d : ℕ) (hp : Nat.Prime q) :
    ∃ F : Finset (Finset (Fin (q ^ d))),
      (∀ A ∈ F, A.card = q) ∧
      (∀ x y : Fin (q ^ d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) ∧
      F.card = q ^ d * (q ^ d - 1) / (q * (q - 1)) := by
  classical
  letI : Fact (Nat.Prime q) := ⟨hp⟩
  letI : NeZero q := ⟨hp.ne_zero⟩
  let e : (Fin d → ZMod q) ≃ Fin (q ^ d) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card])
  let B (x y : Fin (q ^ d)) : Finset (Fin (q ^ d)) :=
    Finset.univ.image fun a : ZMod q => e (AffineMap.lineMap (e.symm x) (e.symm y) a)
  have hBmem {x y z : Fin (q ^ d)} :
      z ∈ B x y ↔ e.symm z ∈ line[ZMod q, e.symm x, e.symm y] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · intro hz
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz
      refine ⟨a, e.injective ?_⟩
      simpa only [Equiv.apply_symm_apply] using ha
    · rintro ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [ha, Equiv.apply_symm_apply]⟩
  let F : Finset (Finset (Fin (q ^ d))) :=
    (Finset.univ : Finset (Fin (q ^ d))).offDiag.image fun p => B p.1 p.2
  have hsize : ∀ A ∈ F, A.card = q := by
    intro A hA
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hA
    have hn : x ≠ y := (Finset.mem_offDiag.mp hxy).2.2
    have hi : Function.Injective (fun a : ZMod q =>
        e (AffineMap.lineMap (e.symm x) (e.symm y) a)) :=
      e.injective.comp (AffineMap.lineMap_injective (ZMod q)
        (show e.symm x ≠ e.symm y from fun he => hn (e.symm.injective he)))
    simpa only [B, Finset.card_univ, ZMod.card] using
      (Finset.card_image_of_injective (Finset.univ : Finset (ZMod q)) hi)
  have hpair : ∀ x y : Fin (q ^ d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A := by
    intro x y hxy
    refine ⟨B x y, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩, rfl⟩
    · exact hBmem.mpr (left_mem_affineSpan_pair _ _ _)
    · exact hBmem.mpr (right_mem_affineSpan_pair _ _ _)
    · rintro A ⟨hA, hxA, hyA⟩
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hA
      have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne (hBmem.mp hxA) (hBmem.mp hyA)
        (show e.symm x ≠ e.symm y from fun he => hxy (e.symm.injective he))
      ext z
      simp only [hBmem, hline]
  refine ⟨F, hsize, hpair, ?_⟩
  simpa only [Fintype.card_fin] using
    blocksCardOfPairs F hsize hpair (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt))

private def selectionRow {α : Type*} {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (c : Fin L → Fin m) : Fin L ↪ α :=
  ⟨fun i => e (i, c i), fun _ _ h => congrArg Prod.fst (e.injective h)⟩

private def selectionSet {α : Type*} {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (c : Fin L → Fin m) : Finset α :=
  Finset.univ.map (selectionRow e c)

private noncomputable def selectionBad {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (A : Finset α) : Finset (Fin L → Fin m) := by
  classical
  exact Finset.univ.filter (fun c => A ⊆ selectionSet e c)

private theorem mem_selectionBad {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (A : Finset α) (c : Fin L → Fin m) :
    c ∈ selectionBad e A ↔ A ⊆ selectionSet e c := by
  simp only [selectionBad, Finset.mem_filter, Finset.mem_univ, true_and]

-- A bad coloring prescribes the colors of the rows occupied by A. Overwriting
-- those colors with arbitrary ones encodes both the bad coloring and the new colors.
private theorem selectionBad_card_mul {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (hm : 1 ≤ m) (A : Finset α) (k : ℕ) (hk : k ≤ A.card) :
    (selectionBad e A).card * m ^ k ≤ m ^ L := by
  classical
  let E := selectionBad e A
  change E.card * m ^ k ≤ m ^ L
  by_cases hE : E.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hE
    let D : Finset (Fin L) := Finset.univ.filter (fun i => e (i, c₀ i) ∈ A)
    have hmap : D.map (selectionRow e c₀) = A := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
        exact (Finset.mem_filter.mp hi).2
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ((mem_selectionBad e A c₀).mp hc₀ ha)
        exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩, rfl⟩
    have hD : D.card = A.card :=
      (Finset.card_map (selectionRow e c₀)).symm.trans (congrArg Finset.card hmap)
    have hfixed (c : ↥E) (i : Fin L) (hi : i ∈ D) : c.val i = c₀ i := by
      have ha : e (i, c₀ i) ∈ A := (Finset.mem_filter.mp hi).2
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((mem_selectionBad e A c.val).mp c.property ha)
      have heq : (j, c.val j) = (i, c₀ i) := e.injective hj
      have hij : j = i := congrArg Prod.fst heq
      subst j
      exact congrArg Prod.snd heq
    let encode : ↥E × (↥D → Fin m) → (Fin L → Fin m) :=
      fun p i => if hi : i ∈ D then p.2 ⟨i, hi⟩ else p.1.val i
    have hinj : Function.Injective encode := by
      intro p q hpq
      apply Prod.ext
      · apply Subtype.ext
        funext i
        by_cases hi : i ∈ D
        · exact (hfixed p.1 i hi).trans (hfixed q.1 i hi).symm
        · simpa only [encode, dite_eq_right hi] using congrFun hpq i
      · funext i
        simpa only [encode, dite_eq_left i.property] using congrFun hpq i.val
    have hcard := Fintype.card_le_of_injective encode hinj
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin] at hcard
    have hkD : k ≤ D.card := by simpa only [hD] using hk
    exact (Nat.mul_le_mul_left _ (pow_le_pow_right' hm hkD)).trans hcard
  · have hzero : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    simp [hzero]

private theorem selectionFamilyBound {α : Type*} [DecidableEq α] {L m : ℕ}
    (e : Fin L × Fin m ↪ α) (hm : 1 ≤ m) (C : Finset (Finset α)) (k : ℕ)
    (hc : 4 * C.card < m ^ k) (hk : ∀ A ∈ C, k ≤ A.card) :
    4 * (C.biUnion (selectionBad e)).card < m ^ L := by
  let B := C.biUnion (selectionBad e)
  change 4 * B.card < m ^ L
  have hcard : B.card * m ^ k ≤ C.card * m ^ L := calc
    B.card * m ^ k ≤ (∑ A ∈ C, (selectionBad e A).card) * m ^ k :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ A ∈ C, (selectionBad e A).card * m ^ k := Finset.sum_mul _ _ _
    _ ≤ ∑ _A ∈ C, m ^ L := Finset.sum_le_sum fun A hA =>
      selectionBad_card_mul e hm A k (hk A hA)
    _ = C.card * m ^ L := by simp
  by_contra! h
  have hle : m ^ L * m ^ k ≤ (4 * C.card) * m ^ L := calc
    m ^ L * m ^ k ≤ (4 * B.card) * m ^ k := Nat.mul_le_mul_right _ h
    _ = 4 * (B.card * m ^ k) := Nat.mul_assoc _ _ _
    _ ≤ 4 * (C.card * m ^ L) := Nat.mul_le_mul_left _ hcard
    _ = (4 * C.card) * m ^ L := (Nat.mul_assoc _ _ _).symm
  have hmpos : 0 < m := by omega
  have hlt : (4 * C.card) * m ^ L < m ^ k * m ^ L :=
    mul_lt_mul_of_pos_right hc (pow_pos hmpos L)
  rw [Nat.mul_comm (m ^ L) (m ^ k)] at hle
  exact (not_lt_of_ge hle) hlt

-- Partition a portion of F into L disjoint rows of m choices each. Each coloring
-- selects one point per row, so a separate lower-tail estimate is unnecessary.
theorem randomSelection {α : Type*} [DecidableEq α] (F : Finset α) (L m : ℕ)
    (hm : 2 ≤ m) (hL : 2 * m * L ≤ F.card) (_hN : 16 * m < F.card)
    (C₁ C₂ C₃ : Finset (Finset α)) (k₁ k₂ k₃ : ℕ)
    (hc₁ : 4 * C₁.card < m ^ k₁) (hc₂ : 4 * C₂.card < m ^ k₂)
    (hc₃ : 4 * C₃.card < m ^ k₃)
    (hk₁ : ∀ A ∈ C₁, A ⊆ F ∧ k₁ ≤ A.card)
    (hk₂ : ∀ A ∈ C₂, A ⊆ F ∧ k₂ ≤ A.card)
    (hk₃ : ∀ A ∈ C₃, A ⊆ F ∧ k₃ ≤ A.card) :
    ∃ R : Finset α, R ⊆ F ∧ L ≤ R.card ∧ (∀ A ∈ C₁, ¬ A ⊆ R) ∧
      (∀ A ∈ C₂, ¬ A ⊆ R) ∧ (∀ A ∈ C₃, ¬ A ⊆ R) := by
  have hP : L * m ≤ F.card := calc
    L * m = m * L := Nat.mul_comm _ _
    _ ≤ 2 * (m * L) := by omega
    _ = 2 * m * L := (Nat.mul_assoc _ _ _).symm
    _ ≤ F.card := hL
  let toF : Fin L × Fin m ↪ ↥F :=
    (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hP)).trans F.equivFin.symm.toEmbedding
  let e : Fin L × Fin m ↪ α :=
    ⟨fun p => (toF p).val, fun _ _ h => toF.injective (Subtype.ext h)⟩
  let B₁ := C₁.biUnion (selectionBad e)
  let B₂ := C₂.biUnion (selectionBad e)
  let B₃ := C₃.biUnion (selectionBad e)
  let B := (B₁ ∪ B₂) ∪ B₃
  have hm' : 1 ≤ m := by omega
  have h₁ : 4 * B₁.card < m ^ L := selectionFamilyBound e hm' C₁ k₁ hc₁ fun A hA => (hk₁ A hA).2
  have h₂ : 4 * B₂.card < m ^ L := selectionFamilyBound e hm' C₂ k₂ hc₂ fun A hA => (hk₂ A hA).2
  have h₃ : 4 * B₃.card < m ^ L := selectionFamilyBound e hm' C₃ k₃ hc₃ fun A hA => (hk₃ A hA).2
  have hB : B.card ≤ B₁.card + B₂.card + B₃.card :=
    (Finset.card_union_le (B₁ ∪ B₂) B₃).trans
      (Nat.add_le_add_right (Finset.card_union_le B₁ B₂) _)
  have hlt : B.card < (Finset.univ : Finset (Fin L → Fin m)).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have avoid (C : Finset (Finset α)) (hC : c ∉ C.biUnion (selectionBad e)) :
      ∀ A ∈ C, ¬ A ⊆ selectionSet e c := by
    intro A hA h
    exact hC (Finset.mem_biUnion.mpr ⟨A, hA, (mem_selectionBad e A c).mpr h⟩)
  refine ⟨selectionSet e c, ?_, ?_, avoid C₁ ?_, avoid C₂ ?_, avoid C₃ ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    exact (toF (i, c i)).property
  · simp only [selectionSet, Finset.card_map, Finset.card_univ, Fintype.card_fin, le_refl]
  · intro h
    exact hc (Finset.mem_union_left B₃ (Finset.mem_union_left B₂ h))
  · intro h
    exact hc (Finset.mem_union_left B₃ (Finset.mem_union_right B₁ h))
  · intro h
    exact hc (Finset.mem_union_right (B₁ ∪ B₂) h)

open Finset

noncomputable def pairBlock {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (x y : V) : Finset V :=
  if h : x ≠ y then (hF x y h).exists.choose else ∅

lemma pairBlock_spec {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} (h : x ≠ y) : pairBlock hF x y ∈ F ∧ x ∈ pairBlock hF x y ∧
      y ∈ pairBlock hF x y := by
  simpa only [pairBlock, dite_eq_left h] using (hF x y h).exists.choose_spec

lemma pairBlock_eq {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} (h : x ≠ y) {A : Finset V} (hA : A ∈ F) (hx : x ∈ A) (hy : y ∈ A) :
    pairBlock hF x y = A := by
  obtain ⟨B, _, hB⟩ := hF x y h
  exact (hB _ (pairBlock_spec hF h)).trans (hB _ ⟨hA, hx, hy⟩).symm

lemma blocks_through_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q : ℕ} (hq : 2 ≤ q)
    (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (x : V) :
    (F.filter (x ∈ ·)).card = (Fintype.card V - 1) / (q - 1) := by
  classical
  let G := F.filter (x ∈ ·)
  have hdisj : (G : Set (Finset V)).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro y hyA hyB
    obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hyA
    obtain ⟨_, hyB⟩ := Finset.mem_erase.mp hyB
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
    exact hne ((pairBlock_eq hF hyx.symm hAF hxA hyA).symm.trans
      (pairBlock_eq hF hyx.symm hBF hxB hyB))
  have heq : G.biUnion (fun A => A.erase x) = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨A, _, hyx, _⟩
      exact hyx
    · intro hyx
      have hs := pairBlock_spec hF hyx.symm
      exact ⟨pairBlock hF x y, Finset.mem_filter.mpr ⟨hs.1, hs.2.1⟩, hyx, hs.2.2⟩
  have hsum := Finset.card_biUnion hdisj
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hsum
  have hone (A) (hA : A ∈ G) : (A.erase x).card = q - 1 := by
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    rw [Finset.card_erase_of_mem hxA, hc A hAF]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul] at hsum
  change G.card = _
  rw [hsum, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]
  simp

lemma card_biUnion_bound {α β : Type} [DecidableEq β] (I : Finset α) (K : α → Finset β)
    (k : ℕ) (h : ∀ i ∈ I, (K i).card ≤ k) : (I.biUnion K).card ≤ I.card * k := by
  calc
    _ ≤ ∑ i ∈ I, (K i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, k := Finset.sum_le_sum h
    _ = _ := by simp

lemma pairBlock_image_card {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x : V} {A T : Finset V} (hA : A ∈ F) (hxA : x ∉ A) (hT : T ⊆ A) :
    (T.image (pairBlock hF x)).card = T.card := by
  apply Finset.card_image_of_injOn
  intro z hzt w hwt he
  by_contra hne
  have hzA := hT hzt
  have hwA := hT hwt
  have hxz : x ≠ z := fun h => hxA (h.symm ▸ hzA)
  have hxw : x ≠ w := fun h => hxA (h.symm ▸ hwA)
  have hz := pairBlock_spec hF hxz
  have hw := pairBlock_spec hF hxw
  have he' := (pairBlock_eq hF hne hz.1 hz.2.2 (he.symm ▸ hw.2.2)).symm.trans
    (pairBlock_eq hF hne hA hzA hwA)
  exact hxA (he' ▸ hz.2.1)

lemma pairBlock_images_disjoint {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    {x y : V} {T : Finset V} (hxy : x ≠ y)
    (hT : ∀ z ∈ T, z ∉ pairBlock hF x y) :
    Disjoint (T.image (pairBlock hF x)) (T.image (pairBlock hF y)) := by
  have hxy' := pairBlock_spec hF hxy
  refine Finset.disjoint_left.mpr ?_
  intro A hxA hyA
  obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hxA
  obtain ⟨w, hwT, he⟩ := Finset.mem_image.mp hyA
  have hxz : x ≠ z := fun h => hT z hzT (h ▸ hxy'.2.1)
  have hyw : y ≠ w := fun h => hT w hwT (h ▸ hxy'.2.2)
  have hz := pairBlock_spec hF hxz
  have hw := pairBlock_spec hF hyw
  have he' := pairBlock_eq hF hxy hz.1 hz.2.1 (he ▸ hw.2.1)
  exact hT z hzT (he'.symm ▸ hz.2.2)

noncomputable def throughCerts {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (r : ℕ) :
    Finset (Finset (Finset V)) :=
  Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      (F.filter (x ∈ ·)).biUnion fun A =>
        ((A.powersetCard r).filter (fun _ => x ≠ y ∧ y ∉ A)).image fun T =>
          T.image (pairBlock hF y)

noncomputable def awayCerts {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (t : ℕ) :
    Finset (Finset (Finset V)) := by
  classical
  exact Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      F.biUnion fun A =>
        ((A.powersetCard t).filter fun T =>
          x ≠ y ∧ x ∉ A ∧ y ∉ A ∧ ∀ z ∈ T, z ∉ pairBlock hF x y).image fun T =>
            T.image (pairBlock hF x) ∪ T.image (pairBlock hF y)

def coveredBlocks {V : Type} [DecidableEq V] (F : Finset (Finset V))
    (x y : V) (S : Finset V) : Finset (Finset V) :=
  F.filter fun A => x ∉ A ∧ y ∉ A ∧ 2 ≤ (S ∩ A).card

def manyCerts {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (s M : ℕ) :
    Finset (Finset (Finset V)) :=
  Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      (((Finset.univ : Finset V).powersetCard s).filter
        fun S => M ≤ (coveredBlocks F x y S).card).image (coveredBlocks F x y)

lemma throughCerts_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q r : ℕ}
    (hq : 2 ≤ q) (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) :
    (throughCerts hF r).card ≤ (Fintype.card V)^2 *
      ((Fintype.card V - 1) / (q - 1)) * q.choose r := by
  classical
  unfold throughCerts
  rw [pow_two, mul_assoc, mul_assoc]
  rw [← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  change _ ≤ ((Fintype.card V - 1) / (q - 1)) * q.choose r
  rw [← blocks_through_card hq hc hF x]
  apply card_biUnion_bound
  intro A hA
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_powersetCard, hc A (Finset.mem_filter.mp hA).1]

lemma awayCerts_card {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {q t : ℕ}
    (hc : ∀ A ∈ F, (A : Finset V).card = q)
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) :
    (awayCerts hF t).card ≤ (Fintype.card V)^2 * F.card * q.choose t := by
  classical
  unfold awayCerts
  rw [pow_two, mul_assoc, mul_assoc]
  rw [← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  apply card_biUnion_bound
  intro A hA
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_powersetCard, hc A hA]

lemma manyCerts_card {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (s M : ℕ) :
    (manyCerts F s M).card ≤ (Fintype.card V)^2 * (Fintype.card V).choose s := by
  unfold manyCerts
  rw [pow_two, mul_assoc, ← Finset.card_univ (α := V)]
  apply card_biUnion_bound
  intro x _
  apply card_biUnion_bound
  intro y _
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq
    (Finset.card_powersetCard _ _))

lemma throughCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (r : ℕ) :
    ∀ K ∈ throughCerts hF r, K ⊆ F ∧ r ≤ K.card := by
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨A, hA, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hTF, _, hyA⟩ := Finset.mem_filter.mp hT
  obtain ⟨hTA, hTr⟩ := Finset.mem_powersetCard.mp hTF
  refine ⟨?_, ((pairBlock_image_card hF (Finset.mem_filter.mp hA).1 hyA hTA).trans hTr).ge⟩
  intro B hB
  obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
  exact (pairBlock_spec hF (show y ≠ z from fun e => hyA (e.symm ▸ hTA hzT))).1

lemma awayCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A) (t : ℕ) :
    ∀ K ∈ awayCerts hF t, K ⊆ F ∧ 2*t ≤ K.card := by
  classical
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨A, hA, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hTF, hxy, hxA, hyA, hout⟩ := Finset.mem_filter.mp hT
  obtain ⟨hTA, hTt⟩ := Finset.mem_powersetCard.mp hTF
  constructor
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact (pairBlock_spec hF (show x ≠ z from fun e => hxA (e.symm ▸ hTA hzT))).1
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact (pairBlock_spec hF (show y ≠ z from fun e => hyA (e.symm ▸ hTA hzT))).1
  · rw [Finset.card_union_of_disjoint (pairBlock_images_disjoint hF hxy hout),
      pairBlock_image_card hF hA hxA hTA, pairBlock_image_card hF hA hyA hTA, hTt]
    omega

lemma manyCerts_spec {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (s M : ℕ) :
    ∀ K ∈ manyCerts F s M, K ⊆ F ∧ M ≤ K.card := by
  intro K hK
  obtain ⟨x, _, h⟩ := Finset.mem_biUnion.mp hK
  obtain ⟨y, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
  exact ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hS).2⟩


lemma noThrough {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {r : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hR : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S A : Finset V}
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hA : A ∈ F) (hxA : x ∈ A) (hr : 1 ≤ r) :
    (S ∩ A).card ≤ r-1 := by
  by_contra hbad
  have hrA : r ≤ (S ∩ A).card := by omega
  obtain ⟨T, hT, hTr⟩ := Finset.exists_subset_card_eq hrA
  have hTA : T ⊆ A := fun z hz => (Finset.mem_inter.mp (hT hz)).2
  have hTS : T ⊆ S := fun z hz => (Finset.mem_inter.mp (hT hz)).1
  have hyA : y ∉ A := by
    intro hyA
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact hout z (hTS hz) ((pairBlock_eq hF hxy hA hxA hyA).symm ▸ hTA hz)
  apply hR (T.image (pairBlock hF y))
  · unfold throughCerts
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
      Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
        Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩,
          Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hTA, hTr⟩, hxy, hyA⟩, rfl⟩⟩⟩⟩
  · intro B hB
    obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
    exact hy z (hTS hzT)

lemma noAway {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {t : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hR : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S A : Finset V}
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hx : ∀ z ∈ S, pairBlock hF x z ∈ R)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hA : A ∈ F) (hxA : x ∉ A) (hyA : y ∉ A) (ht : 1 ≤ t) :
    (S ∩ A).card ≤ t-1 := by
  classical
  by_contra hbad
  have htA : t ≤ (S ∩ A).card := by omega
  obtain ⟨T, hT, hTt⟩ := Finset.exists_subset_card_eq htA
  have hTA : T ⊆ A := fun z hz => (Finset.mem_inter.mp (hT hz)).2
  have hTS : T ⊆ S := fun z hz => (Finset.mem_inter.mp (hT hz)).1
  apply hR (T.image (pairBlock hF x) ∪ T.image (pairBlock hF y))
  · unfold awayCerts
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
      Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
        Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_image.mpr
          ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTA, hTt⟩,
            hxy, hxA, hyA, fun z hz => hout z (hTS hz)⟩, rfl⟩⟩⟩⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact hx z (hTS hzT)
    · obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hB
      exact hy z (hTS hzT)

lemma triangular_double (n : ℕ) : 2 * (n * (n-1) / 2) = n * (n-1) := by
  have hd : 2 ∣ n * (n-1) := by
    by_cases h : n % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero
        (show (n-1) % 2 = 0 by omega)) _
  rw [Nat.mul_comm, Nat.div_mul_cancel hd]

set_option maxHeartbeats 800000 in
lemma noObstruction {V : Type} [Fintype V] [DecidableEq V]
    {F R : Finset (Finset V)} {r t s M : ℕ}
    (hF : ∀ x y : V, x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hr : 2 ≤ r) (ht : 3 ≤ t) (hM : 1 ≤ M)
    (hgap : M * ((t-1)*(t-2)/2) ≤ s*(s-1)/2 - s*(r-1))
    (hR₁ : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    (hR₂ : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    (hR₃ : ∀ K ∈ manyCerts F s M, ¬ K ⊆ R)
    {x y : V} (hxy : x ≠ y) {S : Finset V} (hS : S.card = s)
    (hout : ∀ z ∈ S, z ∉ pairBlock hF x y)
    (hx : ∀ z ∈ S, pairBlock hF x z ∈ R)
    (hy : ∀ z ∈ S, pairBlock hF y z ∈ R)
    (hp : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → pairBlock hF z w ∈ R) : False := by
  classical
  let H := coveredBlocks F x y S
  let through (z : V) := ({z} : Finset V) ×ˢ
    ((S ∩ pairBlock hF x z) ∪ (S ∩ pairBlock hF y z))
  let away (A : Finset V) := (S ∩ A).offDiag
  have hxy' := pairBlock_spec hF hxy
  have hyx' : pairBlock hF y x = pairBlock hF x y :=
    pairBlock_eq hF hxy.symm hxy'.1 hxy'.2.2 hxy'.2.1
  have hthrough : (S.biUnion through).card ≤ s * (2*(r-1)) := by
    rw [← hS]
    apply card_biUnion_bound
    intro z hz
    have hxz := pairBlock_spec hF
      (show x ≠ z from fun e => hout z hz (e ▸ hxy'.2.1))
    have hyz := pairBlock_spec hF
      (show y ≠ z from fun e => hout z hz (e ▸ hxy'.2.2))
    have h1 := noThrough hF hR₁ hxy hout hy hxz.1 hxz.2.1 (by omega)
    have h2 := noThrough hF hR₁ hxy.symm (by simpa only [hyx'] using hout)
      hx hyz.1 hyz.2.1 (by omega)
    simp only [through, Finset.card_product, Finset.card_singleton, one_mul]
    exact (Finset.card_union_le _ _).trans (by omega)
  have haway : (H.biUnion away).card ≤ H.card * ((t-1)*(t-2)) := by
    apply card_biUnion_bound
    intro A hA
    obtain ⟨hAF, hxA, hyA, _⟩ := Finset.mem_filter.mp hA
    have ha := noAway hF hR₂ hxy hout hx hy hAF hxA hyA (by omega)
    rw [show (t-2) = (t-1)-1 by omega]
    simpa only [away, Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one] using
      Nat.mul_le_mul ha (Nat.sub_le_sub_right ha 1)
  have hcover : S.offDiag ⊆ S.biUnion through ∪ H.biUnion away := by
    rintro ⟨z, w⟩ hzw
    obtain ⟨hz, hw, hne⟩ := Finset.mem_offDiag.mp hzw
    have hA := pairBlock_spec hF hne
    by_cases hAx : x ∈ pairBlock hF z w
    · have hxz : x ≠ z := fun e => hout z hz (e ▸ hxy'.2.1)
      have he := pairBlock_eq hF hxz hA.1 hAx hA.2.1
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self z,
          Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hw, he.symm ▸ hA.2.2⟩))⟩⟩))
    by_cases hAy : y ∈ pairBlock hF z w
    · have hyz : y ≠ z := fun e => hout z hz (e ▸ hxy'.2.2)
      have he := pairBlock_eq hF hyz hA.1 hAy hA.2.1
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨z, hz,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self z,
          Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, he.symm ▸ hA.2.2⟩))⟩⟩))
    have hz' := Finset.mem_inter.mpr ⟨hz, hA.2.1⟩
    have hw' := Finset.mem_inter.mpr ⟨hw, hA.2.2⟩
    have h2 := Finset.one_lt_card.mpr ⟨z, hz', w, hw', hne⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨pairBlock hF z w,
      Finset.mem_filter.mpr ⟨hA.1, hAx, hAy, h2⟩, Finset.mem_offDiag.mpr ⟨hz', hw', hne⟩⟩))
  have hcount : s*(s-1) ≤ s*(2*(r-1)) + H.card*((t-1)*(t-2)) := by
    have hc := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hthrough haway))
    simpa only [Finset.offDiag_card, hS, Nat.mul_sub_left_distrib, Nat.mul_one] using hc
  let D := (t-1)*(t-2)/2
  have hD : 0 < D := by
    have h := Nat.mul_le_mul (show 2 ≤ t-1 by omega) (show 1 ≤ t-2 by omega)
    change 0 < (t-1)*(t-2)/2
    omega
  have hpos : 0 < M*D := Nat.mul_pos (by omega) hD
  change M*D ≤ _ at hgap
  have hs2 := (triangular_double s).symm
  have ht2 : (t-1)*(t-2) = 2*D := by
    simpa only [show t-1-1 = t-2 by omega, D] using (triangular_double (t-1)).symm
  rw [hs2, ht2, ← mul_left_comm 2 s, ← mul_left_comm 2 H.card] at hcount
  have hMH : M ≤ H.card := by
    have hmul : M*D ≤ H.card*D := by omega
    exact Nat.le_of_mul_le_mul_right hmul hD
  have hHR : H ⊆ R := by
    intro A hA
    obtain ⟨hAF, _, _, h2⟩ := Finset.mem_filter.mp hA
    obtain ⟨z, hz, w, hw, hne⟩ := Finset.one_lt_card.mp h2
    obtain ⟨hzS, hzA⟩ := Finset.mem_inter.mp hz
    obtain ⟨hwS, hwA⟩ := Finset.mem_inter.mp hw
    exact pairBlock_eq hF hne hAF hzA hwA ▸ hp z hzS w hwS hne
  apply hR₃ H ?_ hHR
  unfold manyCerts
  exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
    Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, Finset.mem_image.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ S, hS⟩, hMH⟩, rfl⟩⟩⟩

set_option maxHeartbeats 800000 in
lemma extractBlocks {q d L r t s M : ℕ}
    {F R : Finset (Finset (Fin (q^d)))}
    (hc : ∀ A ∈ F, (A : Finset (Fin (q^d))).card = q)
    (hF : ∀ x y : Fin (q^d), x ≠ y → ∃! A, A ∈ F ∧ x ∈ A ∧ y ∈ A)
    (hRF : R ⊆ F) (hRL : L ≤ R.card) (hr : 2 ≤ r) (ht : 3 ≤ t) (hM : 1 ≤ M)
    (hgap : M * ((t-1)*(t-2)/2) ≤ s*(s-1)/2 - s*(r-1))
    (hR₁ : ∀ K ∈ throughCerts hF r, ¬ K ⊆ R)
    (hR₂ : ∀ K ∈ awayCerts hF t, ¬ K ⊆ R)
    (hR₃ : ∀ K ∈ manyCerts F s M, ¬ K ⊆ R) :
    ∃ B : Fin L → Fin q → Fin (q ^ d),
      (∀ u : Fin L, ∀ a b : Fin q, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) ∧
      (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin q, a₁ ≠ b₁ →
        B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) ∧
      (∀ u : Fin L, ∀ a b : Fin q, a ≠ b → ∀ S : Finset (Fin (q ^ d)), S.card = s →
        (∀ z ∈ S, ∀ c : Fin q, B u c ≠ z) →
        (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₁ c₁ = B u a ∧ B u₁ c₂ = z)) →
        (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₂ c₁ = B u b ∧ B u₂ c₂ = z)) →
        (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (u : ℕ) ∧
          (∃ c₁ c₂ : Fin q, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) := by
  classical
  let W := Fin (q^d)
  let E : Fin R.card ≃ (R : Type) := R.equivFin.symm
  let A (u : Fin L) : Finset W := E (Fin.castLE hRL u)
  have hAR (u : Fin L) : A u ∈ R := (E (Fin.castLE hRL u)).2
  have hAF (u : Fin L) : A u ∈ F := hRF (hAR u)
  have hAinj : Function.Injective A := by
    intro u v huv
    have he := E.injective (Subtype.ext (show ((E (Fin.castLE hRL u)) : Finset W) =
      ((E (Fin.castLE hRL v)) : Finset W) from huv))
    exact Fin.ext (congrArg (fun i : Fin R.card => i.val) he)
  let O (u : Fin L) : Fin q ≃o (A u : Type) := (A u).orderIsoOfFin (hc (A u) (hAF u))
  let B (u : Fin L) (a : Fin q) : W := O u a
  have hB (u : Fin L) (a : Fin q) : B u a ∈ A u := (O u a).2
  have hBi (u : Fin L) : Function.Injective (B u) := fun _ _ he =>
    (O u).injective (Subtype.ext he)
  have hPair {x y : W} (hne : x ≠ y) (u : Fin L) (hx : x ∈ A u) (hy : y ∈ A u) :
      pairBlock hF x y ∈ R := by
    rw [pairBlock_eq hF hne (hAF u) hx hy]
    exact hAR u
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u a b hab
    exact (O u).strictMono hab
  · intro u v huv a b c e hab hac hbe
    have hne := fun he => hab (hBi u he)
    have h1 := pairBlock_eq hF hne (hAF u) (hB u a) (hB u b)
    have h2 := pairBlock_eq hF hne (hAF v) (hac.symm ▸ hB v c) (hbe.symm ▸ hB v e)
    exact huv (hAinj (h1.symm.trans h2))
  · intro u a b hab S hS hOutside hx hy hp
    let x := B u a
    let y := B u b
    have hxy : x ≠ y := fun he => hab (hBi u he)
    have hout (z : W) (hzS : z ∈ S) : z ∉ pairBlock hF x y := by
      rw [pairBlock_eq hF hxy (hAF u) (hB u a) (hB u b)]
      intro hz
      let c := (O u).symm ⟨z, hz⟩
      exact hOutside z hzS c (congrArg Subtype.val ((O u).apply_symm_apply ⟨z, hz⟩))
    have hxR (z : W) (hz : z ∈ S) : pairBlock hF x z ∈ R := by
      obtain ⟨v, _, a', c', ha', hc'⟩ := hx z hz
      exact hPair (hOutside z hz a) v (show B u a ∈ A v from ha' ▸ hB v a') (hc' ▸ hB v c')
    have hyR (z : W) (hz : z ∈ S) : pairBlock hF y z ∈ R := by
      obtain ⟨v, _, b', c', hb', hc'⟩ := hy z hz
      exact hPair (hOutside z hz b) v (show B u b ∈ A v from hb' ▸ hB v b') (hc' ▸ hB v c')
    have hpR (z : W) (hz : z ∈ S) (w : W) (hw : w ∈ S) (hne : z ≠ w) :
        pairBlock hF z w ∈ R := by
      obtain ⟨v, _, c', d', hc', hd'⟩ := hp z hz w hw hne
      exact hPair hne v (hc' ▸ hB v c') (hd' ▸ hB v d')
    exact noObstruction hF hr ht hM hgap hR₁ hR₂ hR₃ hxy hS hout hxR hyR hpR

end PEqualNP.Outside.L_clb_234_aux

open PEqualNP.Outside.L_clb_234_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_clb_234 :
    ∀ (q d L m r t s M : ℕ), Nat.Prime q → 2 ≤ d → 2 ≤ m → 2 ≤ r → 3 ≤ t → 2 ≤ s → 1 ≤ M → 2 * m * L ≤ q ^ d * (q ^ d - 1) / (q * (q - 1)) → 16 * m < q ^ d * (q ^ d - 1) / (q * (q - 1)) → 4 * (q ^ d) ^ 2 * ((q ^ d - 1) / (q - 1)) * q.choose r < m ^ r → 4 * (q ^ d) ^ 2 * (q ^ d * (q ^ d - 1) / (q * (q - 1))) * q.choose t < m ^ (2 * t) → M * ((t - 1) * (t - 2) / 2) ≤ s * (s - 1) / 2 - s * (r - 1) → 4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M → ∃ B : Fin L → Fin q → Fin (q ^ d), (∀ u : Fin L, ∀ a b : Fin q, (a : ℕ) < (b : ℕ) → (B u a : ℕ) < (B u b : ℕ)) ∧ (∀ u₁ u₂ : Fin L, u₁ ≠ u₂ → ∀ a₁ b₁ a₂ b₂ : Fin q, a₁ ≠ b₁ → B u₁ a₁ = B u₂ a₂ → B u₁ b₁ = B u₂ b₂ → False) ∧ (∀ u : Fin L, ∀ a b : Fin q, a ≠ b → ∀ S : Finset (Fin (q ^ d)), S.card = s → (∀ z ∈ S, ∀ c : Fin q, B u c ≠ z) → (∀ z ∈ S, ∃ u₁ : Fin L, (u₁ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₁ c₁ = B u a ∧ B u₁ c₂ = z)) → (∀ z ∈ S, ∃ u₂ : Fin L, (u₂ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₂ c₁ = B u b ∧ B u₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ u₃ : Fin L, (u₃ : ℕ) < (u : ℕ) ∧ (∃ c₁ c₂ : Fin q, B u₃ c₁ = z₁ ∧ B u₃ c₂ = z₂)) → False) := by
  classical
  intro q d L m r t s M hp _ hm hr ht _ hM hL hN h₁ h₂ hgap h₃
  obtain ⟨F, hc, hF, hFc⟩ := affineBlocks q d hp
  have b₁ : 4 * (throughCerts hF r).card < m^r := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (throughCerts_card hp.two_le hc hF))
    simpa only [Fintype.card_fin, mul_assoc] using h₁
  have b₂ : 4 * (awayCerts hF t).card < m^(2*t) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (awayCerts_card hc hF))
    simpa only [Fintype.card_fin, hFc, mul_assoc] using h₂
  have b₃ : 4 * (manyCerts F s M).card < m^M := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 4 (manyCerts_card F s M))
    simpa only [Fintype.card_fin, mul_assoc] using h₃
  obtain ⟨R, hRF, hRL, hR₁, hR₂, hR₃⟩ :=
    randomSelection F L m hm (hFc.symm ▸ hL) (hFc.symm ▸ hN)
      (throughCerts hF r) (awayCerts hF t) (manyCerts F s M) r (2*t) M
      b₁ b₂ b₃ (throughCerts_spec hF r) (awayCerts_spec hF t) (manyCerts_spec F s M)
  exact extractBlocks hc hF hRF hRL hr ht hM hgap hR₁ hR₂ hR₃
