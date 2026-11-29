import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57949

open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev W (n : ℕ) := Finset (Fin n)

private def bitF {n : ℕ} (i : Fin n) (x : W n) : Bool := decide (i ∈ x)

private def negF {n : ℕ} (i : Fin n) (x : W n) : Bool := !(bitF i x)

private noncomputable def rawF (n : ℕ) : Finset (W n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (bitF (n := n))

private noncomputable def bankL {n : ℕ} (S : W n) : List (W n → Bool) :=
  (rawF n ∪ S.image (negF (n := n))).toList

private def keepsRow {n : ℕ} (m : ℕ) (row : Fin m → W n) : Prop :=
  ∀ (lost : Finset (Fin m)), lost.card < 3 → ∀ (S : W n) (p : ℕ),
    let L := bankL S
    (∃ C : Circuit,
      Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length + C.size,
        ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = negF i (row k)) ↔
      S = Finset.univ

private def optimumA {n : ℕ} (A : Finset (W n)) : Prop :=
  ∃ (m : ℕ) (row : Fin m → W n),
    Finset.univ.image row = A ∧ keepsRow m row ∧
    ∀ (b : ℕ) (other : Fin b → W n), keepsRow b other → m ≤ b

private noncomputable def edgeLows {n : ℕ} (A : Finset (W n)) (i : Fin n) : Finset (W n) :=
  A.filter (fun u => i ∉ u ∧ insert i u ∈ A)

private lemma negF_eq_inv {n : ℕ} (i : Fin n) :
    negF i = PEqualNP.GraphSeedSamples.inv i := by
  funext x
  simp [negF, bitF, PEqualNP.GraphSeedSamples.inv]

private lemma bankL_eq_gss {n : ℕ} (S : W n) :
    bankL S = (PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin n × Fin n)) S).toList := by
  unfold bankL rawF PEqualNP.GraphSeedSamples.bank
  congr 1
  ext f
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.notMem_empty, false_and, exists_false, or_false]
  constructor
  · rintro (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, hi, (negF_eq_inv i).symm⟩
  · rintro (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, hi, negF_eq_inv i⟩

private lemma zero_circuit_works {n : ℕ} (A : Finset (W n)) (p : ℕ) :
    let L := bankL (Finset.univ : W n)
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧
      ∀ i : Fin n, ∃ j < L.length + C.size,
        ∀ u ∈ A, (C.wires (L.map (fun g => g u))).getD j false = negF i u := by
  intro L
  have hmem_false : (fun _ : W n => false) ∈ L := by
    simp [L, bankL, rawF]
  have hLpos : 0 < L.length := List.length_pos_of_mem hmem_false
  refine ⟨⟨[], 0⟩, fun g hg => by simp at hg, ?_, by simpa [Circuit.size] using hLpos, by simp [Circuit.size], ?_⟩
  · intro g hg; simp at hg
  · intro i
    have hmem : negF i ∈ L := by
      simp [L, bankL]
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨j, by simpa [Circuit.size] using hj, fun u _ => ?_⟩
    have hw : (Circuit.mk [] 0).wires (L.map (fun g => g u)) = L.map (fun g => g u) := by
      simp [Circuit.wires]
    rw [hw, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp [hget]

private lemma keeps_surv_iff {n : ℕ} (A : Finset (W n)) :
    (∀ (S : W n) (p : ℕ),
      let L := bankL S
      (∃ C : Circuit,
        Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length + C.size,
          ∀ u ∈ A, (C.wires (L.map (fun g => g u))).getD j false = negF i u) ↔
        S = Finset.univ) ↔
    (∀ i : Fin n, (edgeLows A i).Nonempty) := by
  have hcrit := (PEqualNP.GraphSeedSamples.criterion n n (∅ : Finset (Fin n × Fin n)) id
    Function.surjective_id
    (fun V => by simp)
    (Finset.univ.image (fun i x => decide (i ∉ x)))
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))).1 A
  have hcrit' : (∀ S : W n, (∃ D : Circuit, Monotone2 D ∧ NestedCover.ReadsBack (bankL S).length D ∧
      D.output < (bankL S).length + D.size ∧
      ∀ f ∈ Finset.univ.image (fun (i : Fin n) (x : W n) => decide (i ∉ x)),
        ∃ j < (bankL S).length + D.size, ∀ x ∈ A,
          (D.wires ((bankL S).map (fun g => g x))).getD j false = f x) ↔
      ∀ j : Fin n, ∃ i ∈ S, i = j) ↔
      ∀ j : Fin n, ∃ x ∈ A, Disjoint x (Finset.univ.filter (fun i : Fin n => i = j)) ∧
        x ∪ Finset.univ.filter (fun i : Fin n => i = j) ∈ A := by
    simp only [bankL_eq_gss]
    exact hcrit
  have hB : ∀ j : Fin n, (Finset.univ.filter (fun i : Fin n => i = j)) = {j} := fun j => by
    ext k; simp
  have hrhs : (∀ j : Fin n, ∃ x ∈ A, Disjoint x (Finset.univ.filter (fun i : Fin n => i = j)) ∧
      x ∪ Finset.univ.filter (fun i : Fin n => i = j) ∈ A) ↔
      (∀ i : Fin n, (edgeLows A i).Nonempty) := by
    constructor
    · intro h i
      obtain ⟨x, hxA, hdisj, hun⟩ := h i
      rw [hB i] at hdisj hun
      refine ⟨x, Finset.mem_filter.mpr ⟨hxA, ?_, ?_⟩⟩
      · exact Finset.disjoint_singleton_right.mp hdisj
      · simpa [Finset.union_comm] using hun
    · intro h j
      obtain ⟨x, hx⟩ := h j
      rcases Finset.mem_filter.mp hx with ⟨hxA, hnj, hins⟩
      rw [hB j]
      exact ⟨x, hxA, Finset.disjoint_singleton_right.mpr hnj, by simpa [Finset.union_comm] using hins⟩
  refine Iff.trans ?_ (hcrit'.trans hrhs)
  dsimp only
  have hcov : ∀ S : W n, (∀ j : Fin n, ∃ i ∈ S, i = j) ↔ S = Finset.univ := fun S => by
    constructor
    · intro hc; ext j; simpa using hc j
    · intro hs j; exact ⟨j, by rw [hs]; exact Finset.mem_univ j, rfl⟩
  constructor
  · intro h S
    rw [hcov]
    constructor
    · rintro ⟨D, hmono, hrb, hout, hwires⟩
      apply (h S D.size).mp
      refine ⟨D, hmono, hrb, hout, le_refl _, fun i => ?_⟩
      obtain ⟨j, hj, hval⟩ := hwires (negF i) (by rw [negF_eq_inv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ⟨j, hj, hval⟩
    · intro hS
      subst hS
      obtain ⟨C, hmono, hrb, hout, _, hwires⟩ := zero_circuit_works A 0
      refine ⟨C, hmono, hrb, hout, fun f hf => ?_⟩
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      obtain ⟨j, hj, hval⟩ := hwires i
      refine ⟨j, hj, fun x hx => ?_⟩
      have := hval x hx
      rw [negF_eq_inv] at this
      exact this
  · intro h S p
    constructor
    · rintro ⟨C, hmono, hrb, hout, _, hwires⟩
      rw [← hcov]
      apply (h S).mp
      refine ⟨C, hmono, hrb, hout, fun f hf => ?_⟩
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      obtain ⟨j, hj, hval⟩ := hwires i
      refine ⟨j, hj, fun x hx => ?_⟩
      have := hval x hx
      rw [negF_eq_inv] at this
      exact this
    · intro hS
      subst hS
      exact zero_circuit_works A p

private lemma keepsRow_iff_surv {n : ℕ} (m : ℕ) (row : Fin m → W n) :
    keepsRow m row ↔
    ∀ (lost : Finset (Fin m)), lost.card < 3 →
      ∀ i : Fin n, (edgeLows ((Finset.univ \ lost).image row) i).Nonempty := by
  constructor
  · intro hk lost hlost
    rw [← keeps_surv_iff]
    intro S p
    have hk' := hk lost hlost S p
    dsimp only at hk' ⊢
    rw [← hk']
    constructor
    · rintro ⟨C, h1, h2, h3, h4, h5⟩
      refine ⟨C, h1, h2, h3, h4, fun i => ?_⟩
      obtain ⟨j, hj, hval⟩ := h5 i
      exact ⟨j, hj, fun k hkl => hval (row k) (Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkl⟩, rfl⟩)⟩
    · rintro ⟨C, h1, h2, h3, h4, h5⟩
      refine ⟨C, h1, h2, h3, h4, fun i => ?_⟩
      obtain ⟨j, hj, hval⟩ := h5 i
      refine ⟨j, hj, fun u hu => ?_⟩
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      exact hval k (Finset.mem_sdiff.mp hk).2
  · intro h lost hlost S p
    have hs := (keeps_surv_iff ((Finset.univ \ lost).image row)).mpr (h lost hlost) S p
    dsimp only at hs ⊢
    rw [← hs]
    constructor
    · rintro ⟨C, h1, h2, h3, h4, h5⟩
      refine ⟨C, h1, h2, h3, h4, fun i => ?_⟩
      obtain ⟨j, hj, hval⟩ := h5 i
      refine ⟨j, hj, fun u hu => ?_⟩
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      exact hval k (Finset.mem_sdiff.mp hk).2
    · rintro ⟨C, h1, h2, h3, h4, h5⟩
      refine ⟨C, h1, h2, h3, h4, fun i => ?_⟩
      obtain ⟨j, hj, hval⟩ := h5 i
      exact ⟨j, hj, fun k hkl => hval (row k) (Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkl⟩, rfl⟩)⟩

private def validMult {n : ℕ} (m : ℕ) (A : Finset (W n)) (w : W n → ℕ) : Prop :=
  (∀ u ∈ A, 0 < w u) ∧ A.sum w = m ∧
  ∀ i : Fin n, 3 ≤ (edgeLows A i).sum (fun u => min (w u) (w (insert i u)))

private lemma pair_robust_iff {n : ℕ} (A : Finset (W n)) (w : W n → ℕ) (i : Fin n) :
    (∀ Z ⊆ A, Z.sum w ≤ 2 → (edgeLows (A \ Z) i).Nonempty) ↔
    3 ≤ (edgeLows A i).sum (fun u => min (w u) (w (insert i u))) := by
  let L := edgeLows A i
  let pick : (W n → Bool) → W n → W n := fun sel u => if sel u then u else insert i u
  have hside : ∀ sel u, u ∈ L → pick sel u ∈ A := by
    intro sel u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, _, hins⟩
    dsimp only [pick]; split_ifs <;> assumption
  have hrec : ∀ sel u, u ∈ L → (pick sel u).erase i = u := by
    intro sel u hu
    have hni : i ∉ u := (Finset.mem_filter.mp hu).2.1
    dsimp only [pick]; split_ifs
    · exact Finset.erase_eq_of_notMem hni
    · exact Finset.erase_insert hni
  have hinj : ∀ sel, Set.InjOn (pick sel) L := fun sel u hu v hv heq =>
    (hrec sel u hu).symm.trans ((congrArg (fun z => z.erase i) heq).trans (hrec sel v hv))
  constructor
  · intro hrob
    by_contra hlt
    push Not at hlt
    let sel : W n → Bool := fun u => decide (w u ≤ w (insert i u))
    let Z : Finset (W n) := L.image (pick sel)
    have hZsub : Z ⊆ A := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact hside sel u hu
    have hZsum : Z.sum w = L.sum (fun u => min (w u) (w (insert i u))) := by
      rw [Finset.sum_image (hinj sel)]
      apply Finset.sum_congr rfl; intro u _
      dsimp only [pick, sel]
      by_cases h : w u ≤ w (insert i u)
      · simp [h, min_eq_left h]
      · simp [h, min_eq_right (le_of_not_ge h)]
    obtain ⟨u, hu⟩ := hrob Z hZsub (by rw [hZsum]; exact Nat.le_of_lt_succ hlt)
    rcases Finset.mem_filter.mp hu with ⟨huAZ, hni, hinsAZ⟩
    have huL : u ∈ L := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huAZ).1, hni, (Finset.mem_sdiff.mp hinsAZ).1⟩
    have hmem : pick sel u ∈ Z := Finset.mem_image_of_mem _ huL
    dsimp only [pick] at hmem
    split_ifs at hmem
    · exact (Finset.mem_sdiff.mp huAZ).2 hmem
    · exact (Finset.mem_sdiff.mp hinsAZ).2 hmem
  · intro hge Z _ hZle
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let sel : W n → Bool := fun u => decide (u ∈ Z)
    have hsub : L.image (pick sel) ⊆ Z := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨huA, hni, hinsA⟩
      by_cases huZ : u ∈ Z
      · simp [pick, sel, huZ]
      · have hinsZ : insert i u ∈ Z := by
          by_contra hniZ
          have hmem : u ∈ edgeLows (A \ Z) i :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huA, huZ⟩, hni, Finset.mem_sdiff.mpr ⟨hinsA, hniZ⟩⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty _ hmem
        simpa [pick, sel, huZ] using hinsZ
    have hsum : L.sum (fun u => min (w u) (w (insert i u))) ≤ (L.image (pick sel)).sum w := by
      rw [Finset.sum_image (hinj sel)]
      apply Finset.sum_le_sum; intro u _
      dsimp only [pick]; split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hle := le_trans hsum (le_trans (Finset.sum_le_sum_of_subset hsub) hZle)
    exact (by omega : ¬ ((3 : ℕ) ≤ 2)) (le_trans hge hle)

private lemma keepsRow_iff_validMult {n : ℕ} (m : ℕ) (row : Fin m → W n) :
    let A := Finset.univ.image row
    let w : W n → ℕ := fun u => (Finset.univ.filter (fun k : Fin m => row k = u)).card
    keepsRow m row ↔ validMult m A w := by
  intro A w
  have hpos : ∀ u ∈ A, 0 < w u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hsum : A.sum w = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := row) (s := Finset.univ) (t := A)
      (fun k _ => Finset.mem_image_of_mem row (Finset.mem_univ k))
    simpa [w] using h1.symm
  rw [keepsRow_iff_surv]
  constructor
  · intro h
    refine ⟨hpos, hsum, fun i => (pair_robust_iff A w i).mp (fun Z hZsub hZle => ?_)⟩
    let lost : Finset (Fin m) := Finset.univ.filter (fun k => row k ∈ Z)
    have hlost_card : lost.card = Z.sum w := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := row) (s := lost) (t := Z)
        (fun k hk => (Finset.mem_filter.mp hk).2)
      rw [h1]
      apply Finset.sum_congr rfl; intro u hu
      congr 1; ext k; simp only [lost, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨h2 ▸ hu, h2⟩⟩
    have himg : (Finset.univ \ lost).image row = A \ Z := by
      ext u
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, lost, Finset.mem_filter, A]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hk⟩
      · rintro ⟨⟨k, rfl⟩, hnu⟩; exact ⟨k, hnu, rfl⟩
    rw [← himg]
    exact h lost (by omega) i
  · rintro ⟨_, _, hmult⟩ lost hlost i
    let Z : Finset (W n) := A.filter (fun u => w u ≤ (lost.filter (fun k => row k = u)).card)
    have hZsub : Z ⊆ A := Finset.filter_subset _ _
    have hZsum : Z.sum w ≤ lost.card := by
      calc Z.sum w
          ≤ Z.sum (fun u => (lost.filter (fun k => row k = u)).card) :=
            Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
        _ ≤ A.sum (fun u => (lost.filter (fun k => row k = u)).card) :=
            Finset.sum_le_sum_of_subset hZsub
        _ = lost.card := by
            have h1 := Finset.card_eq_sum_card_fiberwise (f := row) (s := lost) (t := A)
              (fun k _ => Finset.mem_image_of_mem row (Finset.mem_univ k))
            exact h1.symm
    have hsub : A \ Z ⊆ (Finset.univ \ lost).image row := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huA, hnuZ⟩
      have hlt : (lost.filter (fun k => row k = u)).card < (Finset.univ.filter (fun k => row k = u)).card := by
        by_contra hge; push Not at hge
        exact hnuZ (Finset.mem_filter.mpr ⟨huA, hge⟩)
      have hne : ((Finset.univ.filter (fun k => row k = u)) \ (lost.filter (fun k => row k = u))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub' : Finset.univ.filter (fun k => row k = u) ⊆ lost.filter (fun k => row k = u) :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub'
        omega
      obtain ⟨k, hk⟩ := hne
      rcases Finset.mem_sdiff.mp hk with ⟨hk1, hk2⟩
      have hku : row k = u := (Finset.mem_filter.mp hk1).2
      have hkl : k ∉ lost := fun h => hk2 (Finset.mem_filter.mpr ⟨h, hku⟩)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkl⟩, hku⟩
    obtain ⟨u, hu⟩ := (pair_robust_iff A w i).mpr (hmult i) Z hZsub (by omega)
    rcases Finset.mem_filter.mp hu with ⟨hu1, hni, hu2⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨hsub hu1, hni, hsub hu2⟩⟩

private lemma exists_row_iff_validMult {n : ℕ} (m : ℕ) (A : Finset (W n)) :
    (∃ row : Fin m → W n, Finset.univ.image row = A ∧ keepsRow m row) ↔
    ∃ w : W n → ℕ, validMult m A w := by
  constructor
  · rintro ⟨row, rfl, hk⟩
    exact ⟨fun u => (Finset.univ.filter (fun k : Fin m => row k = u)).card,
      (keepsRow_iff_validMult m row).mp hk⟩
  · rintro ⟨w, hpos, hsum, hmult⟩
    have hcard : Fintype.card (Σ u : A, Fin (w u.1)) = m := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.univ_eq_attach, Finset.sum_attach A w]
      exact hsum
    let e : Fin m ≃ (Σ u : A, Fin (w u.1)) := (Fintype.equivFinOfCardEq hcard).symm
    let row : Fin m → W n := fun k => (e k).1.1
    have himg : Finset.univ.image row = A := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, row]
      constructor
      · rintro ⟨k, rfl⟩; exact (e k).1.2
      · intro hu
        refine ⟨e.symm ⟨⟨u, hu⟩, ⟨0, hpos u hu⟩⟩, ?_⟩
        simp
    have hfib : ∀ u ∈ A, (Finset.univ.filter (fun k : Fin m => row k = u)).card = w u := by
      intro u hu
      have h1 : (Finset.univ.filter (fun k : Fin m => row k = u)).card =
          (Finset.univ.filter (fun σ : (Σ v : A, Fin (w v.1)) => σ.1.1 = u)).card := by
        refine Finset.card_bij' (fun k _ => e k) (fun σ _ => e.symm σ) ?_ ?_ ?_ ?_
        · intro k hk; simpa [row] using hk
        · intro σ hσ; simpa [row] using hσ
        · intro k _; simp
        · intro σ _; simp
      have h2 : (Finset.univ.filter (fun σ : (Σ v : A, Fin (w v.1)) => σ.1.1 = u)) =
          (Finset.univ : Finset (Fin (w u))).map
            ⟨fun t => (⟨⟨u, hu⟩, t⟩ : Σ v : A, Fin (w v.1)), fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩ := by
        ext ⟨⟨v, hv⟩, t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro rfl; exact ⟨t, rfl⟩
        · rintro ⟨t', h⟩
          exact (congrArg (fun σ : (Σ v : A, Fin (w v.1)) => σ.1.1) h).symm
      rw [h1, h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine ⟨row, himg, ?_⟩
    have hkv := keepsRow_iff_validMult m row
    dsimp only at hkv
    rw [hkv, himg]
    unfold validMult
    refine ⟨fun u hu => by beta_reduce; rw [hfib u hu]; exact hpos u hu,
      (Finset.sum_congr rfl (fun u hu => hfib u hu)).trans hsum,
      fun i => ?_⟩
    have hcong : (edgeLows A i).sum (fun u => min (Finset.univ.filter (fun k => row k = u)).card
        (Finset.univ.filter (fun k => row k = insert i u)).card) =
        (edgeLows A i).sum (fun u => min (w u) (w (insert i u))) := by
      apply Finset.sum_congr rfl; intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huA, _, hinsA⟩
      rw [hfib u huA, hfib (insert i u) hinsA]
    exact le_of_le_of_eq (hmult i) hcong.symm

private def phi : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 4

private lemma phi_add_sub {r q : ℕ} (hqr : q ≤ r) :
    2 * (phi (r + q) - phi r) ≤ phi q := by
  match q with
  | 0 => simp [phi]
  | 1 =>
    match r with
    | 0 => omega
    | 1 => simp [phi]
    | 2 => simp [phi]
    | _ + 3 => simp [phi]
  | 2 =>
    match r with
    | 0 | 1 => omega
    | 2 => simp [phi]
    | _ + 3 => simp [phi]
  | _ + 3 =>
    match r with
    | 0 | 1 | 2 => omega
    | _ + 3 => simp [phi]

private lemma phi_add_sub_strict {r q : ℕ} (hqr : q ≤ r) (hq2 : 2 ≤ q) :
    2 * (phi (r + q) - phi r) < phi q := by
  match q with
  | 0 | 1 => omega
  | 2 =>
    match r with
    | 0 | 1 => omega
    | 2 => simp [phi]
    | _ + 3 => simp [phi]
  | _ + 3 =>
    match r with
    | 0 | 1 | 2 => omega
    | _ + 3 => simp [phi]

private lemma phi_subadd (a b : ℕ) : phi (a + b) ≤ phi a + phi b := by
  have hle4 : ∀ x : ℕ, phi x ≤ 4 := fun x => by
    rcases x with _ | _ | _ | x <;> simp [phi]
  match a, b with
  | 0, _ => simp [phi]
  | _, 0 => simp [phi]
  | 1, 1 => simp [phi]
  | 1, 2 => simp [phi]
  | 1, _ + 3 => simp [phi]
  | 2, 1 => simp [phi]
  | 2, 2 => simp [phi]
  | 2, _ + 3 => simp [phi]
  | _ + 3, _ + 1 =>
    calc phi (_ + 3 + (_ + 1)) ≤ 4 := hle4 _
      _ ≤ phi (_ + 3) + phi (_ + 1) := by simp [phi]

private lemma phi_mono {a b : ℕ} (h : a ≤ b) : phi a ≤ phi b := by
  match a, b with
  | 0, _ => simp [phi]
  | 1, 0 => omega
  | 1, 1 => simp [phi]
  | 1, 2 => simp [phi]
  | 1, _ + 3 => simp [phi]
  | 2, 0 | 2, 1 => omega
  | 2, 2 => simp [phi]
  | 2, _ + 3 => simp [phi]
  | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 => omega
  | _ + 3, _ + 3 => simp [phi]

private lemma erase_coord_stats {n : ℕ} (S : Finset (W n)) (i : Fin n) :
    let B := edgeLows S i
    let S' := S.image (fun u => u.erase i)
    S'.card + B.card = S.card ∧
    ∀ j : Fin n, j ≠ i →
      (edgeLows S j).card ≤ (edgeLows S' j).card + (edgeLows B j).card ∧
      (edgeLows B j).card ≤ (edgeLows S' j).card := by
  intro B S'
  have hS_split : S'.card + B.card = S.card := by
    let B1 := B.image (fun u => insert i u)
    have hB1_sub : B1 ⊆ S := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2.2
    have hB1_card : B1.card = B.card := by
      refine Finset.card_image_of_injOn (fun u hu v hv heq => ?_)
      have h1 := (Finset.mem_filter.mp hu).2.1
      have h2 := (Finset.mem_filter.mp hv).2.1
      have := congrArg (fun z => z.erase i) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    have hS'_eq : S' = (S \ B1).image (fun u => u.erase i) := by
      ext y
      simp only [S', Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        by_cases hxB1 : x ∈ B1
        · rcases Finset.mem_image.mp hxB1 with ⟨u, huB, rfl⟩
          have huS := (Finset.mem_filter.mp huB).1
          have hni := (Finset.mem_filter.mp huB).2.1
          have hnuB1 : u ∉ B1 := by
            intro h; rcases Finset.mem_image.mp h with ⟨v, _, hv⟩
            exact hni (hv ▸ Finset.mem_insert_self i v)
          exact ⟨u, ⟨huS, hnuB1⟩, by rw [Finset.erase_eq_of_notMem hni, Finset.erase_insert hni]⟩
        · exact ⟨x, ⟨hxS, hxB1⟩, rfl⟩
      · rintro ⟨x, ⟨hxS, _⟩, rfl⟩; exact ⟨x, hxS, rfl⟩
    have hinj : Set.InjOn (fun u : W n => u.erase i) ↑(S \ B1) := by
      intro x hx y hy heq
      dsimp only at heq
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hx) with ⟨hxS, hnxB1⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hy) with ⟨hyS, hnyB1⟩
      by_cases hxi : i ∈ x <;> by_cases hyi : i ∈ y
      · rw [← Finset.insert_erase hxi, ← Finset.insert_erase hyi, heq]
      · exfalso
        have hy_eq : x.erase i = y := by rw [heq, Finset.erase_eq_of_notMem hyi]
        have hx_ins : insert i y = x := by rw [← hy_eq, Finset.insert_erase hxi]
        have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hyS, hyi, hx_ins.symm ▸ hxS⟩
        exact hnxB1 (Finset.mem_image.mpr ⟨y, hyB, hx_ins⟩)
      · exfalso
        have hx_eq : y.erase i = x := by rw [← heq, Finset.erase_eq_of_notMem hxi]
        have hy_ins : insert i x = y := by rw [← hx_eq, Finset.insert_erase hyi]
        have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxS, hxi, hy_ins.symm ▸ hyS⟩
        exact hnyB1 (Finset.mem_image.mpr ⟨x, hxB, hy_ins⟩)
      · rwa [Finset.erase_eq_of_notMem hxi, Finset.erase_eq_of_notMem hyi] at heq
    have hcard' : S'.card = (S \ B1).card := by
      rw [hS'_eq, Finset.card_image_of_injOn hinj]
    rw [hcard', ← hB1_card]
    exact Finset.card_sdiff_add_card_eq_card hB1_sub
  refine ⟨hS_split, fun j hji => ?_⟩
  let Ej := edgeLows S j
  let Ej0 := Ej.filter (fun u => i ∉ u)
  let Ej1 := Ej.filter (fun u => i ∈ u)
  let Bj := edgeLows B j
  let Sj := edgeLows S' j
  have hEj_split : Ej.card = Ej0.card + Ej1.card := by
    have hu : Ej0 ∪ Ej1 = Ej := by ext u; simp [Ej0, Ej1]; tauto
    have hd : Disjoint Ej0 Ej1 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd, hu]
  let E1_er := Ej1.image (fun u => u.erase i)
  have hE1_card : E1_er.card = Ej1.card := by
    refine Finset.card_image_of_injOn (fun u hu v hv heq => ?_)
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
  have hBj_eq : Ej0 ∩ E1_er = Bj := by
    ext u
    simp only [Finset.mem_inter, Ej0, E1_er, Ej1, Ej, Bj, B, edgeLows, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨huS, hnj, hjS⟩, hni⟩, ⟨v, ⟨⟨hvS, hnjv, hjvS⟩, hiv⟩, hvu⟩⟩
      have hv_eq : v = insert i u := by rw [← hvu, Finset.insert_erase hiv]
      subst hv_eq
      have hcomm : insert j (insert i u) = insert i (insert j u) := Finset.insert_comm j i u
      rw [hcomm] at hjvS
      exact ⟨⟨huS, hni, hvS⟩, hnj, hjS, fun h => hni ((Finset.mem_insert.mp h).resolve_left hji.symm), hjvS⟩
    · rintro ⟨⟨huS, hni, hiS⟩, hnj, hjS, _, hijS⟩
      refine ⟨⟨⟨huS, hnj, hjS⟩, hni⟩, insert i u, ⟨⟨hiS, ?_, ?_⟩, Finset.mem_insert_self i u⟩, Finset.erase_insert hni⟩
      · intro h; exact hnj ((Finset.mem_insert.mp h).resolve_left hji)
      · rwa [Finset.insert_comm j i u]
  have hSj_sub : Ej0 ∪ E1_er ⊆ Sj := by
    intro u hu
    simp only [Finset.mem_union, Ej0, E1_er, Ej1, Ej, Sj, S', edgeLows, Finset.mem_filter, Finset.mem_image] at hu ⊢
    rcases hu with ⟨⟨huS, hnj, hjS⟩, hni⟩ | ⟨v, ⟨⟨hvS, hnjv, hjvS⟩, hiv⟩, rfl⟩
    · refine ⟨⟨u, huS, Finset.erase_eq_of_notMem hni⟩, hnj, insert j u, hjS, ?_⟩
      exact Finset.erase_eq_of_notMem (fun h => hni ((Finset.mem_insert.mp h).resolve_left hji.symm))
    · refine ⟨⟨v, hvS, rfl⟩, fun h => hnjv (Finset.mem_of_mem_erase h), insert j v, hjvS, ?_⟩
      ext k; simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hk : k = j <;> by_cases hki : k = i <;> simp [hk, hki, hji, hji.symm]
  have hu_card := Finset.card_union_add_card_inter Ej0 E1_er
  have hle_Sj : (Ej0 ∪ E1_er).card ≤ Sj.card := Finset.card_le_card hSj_sub
  rw [hBj_eq, hE1_card] at hu_card
  have hsub : Bj ⊆ Sj := by
    rw [← hBj_eq]
    exact Finset.inter_subset_left.trans (Finset.subset_union_left.trans hSj_sub)
  exact ⟨by dsimp only [Ej, Sj, Bj] at *; omega, Finset.card_le_card hsub⟩

private lemma master_ineq {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (W n)), S.card = m → S.Nonempty →
      (∑ i : Fin n, phi (edgeLows S i).card) ≤ 2 * (S.card - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hcard hne
    by_cases hall0 : ∀ i : Fin n, (edgeLows S i).card = 0
    · simp [hall0, phi]
    · push Not at hall0
      obtain ⟨i, hi_pos⟩ := hall0
      have hi_ge : 1 ≤ (edgeLows S i).card := Nat.pos_of_ne_zero hi_pos
      let B := edgeLows S i
      let S' := S.image (fun u => u.erase i)
      obtain ⟨hsplit, hstep⟩ := erase_coord_stats S i
      change S'.card + B.card = S.card at hsplit
      change 1 ≤ B.card at hi_ge
      have hB_ne : B.Nonempty := Finset.card_pos.mp hi_ge
      have hS'_ne : S'.Nonempty := hne.image _
      have hB_lt : B.card < m := by
        have hdisj : Disjoint B (B.image (fun u => insert i u)) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          rcases Finset.mem_image.mp hu2 with ⟨v, _, rfl⟩
          exact (Finset.mem_filter.mp hu1).2.1 (Finset.mem_insert_self i v)
        have hsub : B ∪ B.image (fun u => insert i u) ⊆ S := by
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2.2
        have hinj : (B.image (fun u => insert i u)).card = B.card := by
          refine Finset.card_image_of_injOn (fun a ha b hb heq => ?_)
          have := congrArg (fun z => z.erase i) heq
          rwa [Finset.erase_insert (Finset.mem_filter.mp ha).2.1,
               Finset.erase_insert (Finset.mem_filter.mp hb).2.1] at this
        have h2B : 2 * B.card ≤ S.card := by
          have := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hinj] at this
          omega
        omega
      have hS'_lt : S'.card < m := by omega
      have hIH_S' := ih S'.card hS'_lt S' rfl hS'_ne
      have hIH_B := ih B.card hB_lt B rfl hB_ne
      have hBi_zero : (edgeLows B i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2.2).2.1
        exact this (Finset.mem_insert_self i u)
      have hS'i_zero : (edgeLows S' i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).2.2 with ⟨x, _, hx⟩
        exact Finset.notMem_erase i x (hx ▸ Finset.mem_insert_self i u)
      have hdiff_sum : 2 * (∑ j ∈ Finset.univ.erase i, (phi (edgeLows S j).card - phi (edgeLows S' j).card)) ≤
          2 * (B.card - 1) := by
        calc 2 * (∑ j ∈ Finset.univ.erase i, (phi (edgeLows S j).card - phi (edgeLows S' j).card))
            = ∑ j ∈ Finset.univ.erase i, 2 * (phi (edgeLows S j).card - phi (edgeLows S' j).card) := by
                rw [Finset.mul_sum]
          _ ≤ ∑ j ∈ Finset.univ.erase i, phi (edgeLows B j).card := by
                apply Finset.sum_le_sum; intro j hj
                have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                obtain ⟨hle1, hle2⟩ := hstep j hji
                change (edgeLows S j).card ≤ (edgeLows S' j).card + (edgeLows B j).card at hle1
                change (edgeLows B j).card ≤ (edgeLows S' j).card at hle2
                have hm1 := phi_mono hle1
                have hm2 := phi_add_sub hle2
                omega
          _ = ∑ j : Fin n, phi (edgeLows B j).card := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hBi_zero]; simp [phi]
          _ ≤ 2 * (B.card - 1) := hIH_B
      have hS'_sum : (∑ j ∈ Finset.univ.erase i, phi (edgeLows S' j).card) ≤ 2 * (S'.card - 1) := by
        have : (∑ j : Fin n, phi (edgeLows S' j).card) = ∑ j ∈ Finset.univ.erase i, phi (edgeLows S' j).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hS'i_zero]; simp [phi]
        omega
      have hsum_le : (∑ j ∈ Finset.univ.erase i, phi (edgeLows S j).card) ≤
          (∑ j ∈ Finset.univ.erase i, phi (edgeLows S' j).card) +
          (∑ j ∈ Finset.univ.erase i, (phi (edgeLows S j).card - phi (edgeLows S' j).card)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun j _ => by omega)
      have hphi_k : phi B.card + (B.card - 1) ≤ 2 * B.card := by
        rcases hBk : B.card with _ | _ | _ | _ | k
        · omega
        · simp [phi]
        · simp [phi]
        · simp [phi]
        · simp [phi]; omega
      have hS'_pos : 1 ≤ S'.card := Finset.card_pos.mpr hS'_ne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      change phi B.card + ∑ j ∈ Finset.univ.erase i, phi (edgeLows S j).card ≤ 2 * (S.card - 1)
      omega

private lemma validMult_ge_2n1 {n m : ℕ} (hn : 1 ≤ n) (A : Finset (W n)) (w : W n → ℕ)
    (hv : validMult m A w) :
    2 * n + 1 ≤ m ∧
    (m = 2 * n + 1 → A.card = 2 * n + 1 ∧ (∀ u ∈ A, w u = 1) ∧ ∀ i : Fin n, 3 ≤ (edgeLows A i).card) := by
  rcases hv with ⟨hpos, hsum, hmult⟩
  have hAne : A.Nonempty := by
    have h0 := hmult ⟨0, hn⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp; simp [edgeLows] at h0
  let M : ℕ := A.sup w
  have hM_pos : 1 ≤ M := by
    obtain ⟨u0, hu0⟩ := hAne
    exact le_trans (hpos u0 hu0) (Finset.le_sup hu0)
  let lev : ℕ → Finset (W n) := fun k => A.filter (fun u => k + 1 ≤ w u)
  have hlev_ne : ∀ k < M, (lev k).Nonempty := by
    intro k hk
    obtain ⟨u, huA, huM⟩ := Finset.exists_mem_eq_sup A hAne w
    exact ⟨u, Finset.mem_filter.mpr ⟨huA, by omega⟩⟩
  have hsum_lev : (∑ k ∈ Finset.range M, (lev k).card) = m := by
    rw [← hsum]
    have h1 : ∀ u ∈ A, w u = ∑ k ∈ Finset.range M, if k + 1 ≤ w u then 1 else 0 := by
      intro u hu
      have hle : w u ≤ M := Finset.le_sup hu
      have hf : (Finset.range M).filter (fun k => k + 1 ≤ w u) = Finset.range (w u) := by
        ext k; simp; omega
      rw [Finset.sum_boole, Nat.cast_id, hf, Finset.card_range]
    calc (∑ k ∈ Finset.range M, (lev k).card)
        = ∑ k ∈ Finset.range M, ∑ u ∈ A, if k + 1 ≤ w u then 1 else 0 := by
            apply Finset.sum_congr rfl; intro k _; simp [lev]
      _ = ∑ u ∈ A, ∑ k ∈ Finset.range M, if k + 1 ≤ w u then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ A, w u := Finset.sum_congr rfl (fun u hu => (h1 u hu).symm)
  have hedge_lev : ∀ i : Fin n,
      (∑ k ∈ Finset.range M, (edgeLows (lev k) i).card) =
      (edgeLows A i).sum (fun u => min (w u) (w (insert i u))) := by
    intro i
    have h1 : ∀ u ∈ edgeLows A i,
        min (w u) (w (insert i u)) = ∑ k ∈ Finset.range M, if k + 1 ≤ w u ∧ k + 1 ≤ w (insert i u) then 1 else 0 := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huA, _, hinsA⟩
      have hle : min (w u) (w (insert i u)) ≤ M := le_trans (min_le_left _ _) (Finset.le_sup huA)
      have hf : (Finset.range M).filter (fun k => k + 1 ≤ w u ∧ k + 1 ≤ w (insert i u)) =
          Finset.range (min (w u) (w (insert i u))) := by
        ext k; simp; omega
      rw [Finset.sum_boole, Nat.cast_id, hf, Finset.card_range]
    have h2 : ∀ k ∈ Finset.range M,
        (edgeLows (lev k) i).card =
        ∑ u ∈ edgeLows A i, if k + 1 ≤ w u ∧ k + 1 ≤ w (insert i u) then 1 else 0 := by
      intro k _
      have heq : edgeLows (lev k) i = (edgeLows A i).filter (fun u => k + 1 ≤ w u ∧ k + 1 ≤ w (insert i u)) := by
        ext u; simp only [edgeLows, lev, Finset.mem_filter]; tauto
      rw [heq]; simp
    calc (∑ k ∈ Finset.range M, (edgeLows (lev k) i).card)
        = ∑ k ∈ Finset.range M, ∑ u ∈ edgeLows A i, if k + 1 ≤ w u ∧ k + 1 ≤ w (insert i u) then 1 else 0 :=
            Finset.sum_congr rfl h2
      _ = ∑ u ∈ edgeLows A i, ∑ k ∈ Finset.range M, if k + 1 ≤ w u ∧ k + 1 ≤ w (insert i u) then 1 else 0 :=
            Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun u hu => (h1 u hu).symm)
  have hphi_sub_sum : ∀ (S : Finset ℕ) (g : ℕ → ℕ),
      phi (S.sum g) ≤ S.sum (fun k => phi (g k)) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp [phi]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (phi_subadd _ _) (Nat.add_le_add_left ih _)
  have h4n_le : 4 * n ≤ ∑ k ∈ Finset.range M, ∑ i : Fin n, phi (edgeLows (lev k) i).card := by
    rw [Finset.sum_comm]
    calc 4 * n = ∑ _i : Fin n, 4 := by simp; ring
      _ ≤ ∑ i : Fin n, phi (∑ k ∈ Finset.range M, (edgeLows (lev k) i).card) := by
            apply Finset.sum_le_sum; intro i _
            rw [hedge_lev i]
            have h3 := hmult i
            have h4 : phi 3 = 4 := rfl
            rw [← h4]; exact phi_mono h3
      _ ≤ ∑ i : Fin n, ∑ k ∈ Finset.range M, phi (edgeLows (lev k) i).card :=
            Finset.sum_le_sum (fun i _ => hphi_sub_sum _ _)
  have hlev_ub : (∑ k ∈ Finset.range M, ∑ i : Fin n, phi (edgeLows (lev k) i).card) ≤
      2 * (m - M) := by
    have h1 : (∑ k ∈ Finset.range M, ∑ i : Fin n, phi (edgeLows (lev k) i).card) ≤
        ∑ k ∈ Finset.range M, 2 * ((lev k).card - 1) :=
      Finset.sum_le_sum (fun k hk => master_ineq (lev k).card (lev k) rfl (hlev_ne k (Finset.mem_range.mp hk)))
    have h2 : (∑ k ∈ Finset.range M, 2 * ((lev k).card - 1)) = 2 * (m - M) := by
      have hge1 : ∀ k ∈ Finset.range M, 1 ≤ (lev k).card := fun k hk =>
        Finset.card_pos.mpr (hlev_ne k (Finset.mem_range.mp hk))
      have hadd : (∑ k ∈ Finset.range M, ((lev k).card - 1)) + M = m := by
        rw [← hsum_lev]
        have hM : M = ∑ _k ∈ Finset.range M, 1 := by simp
        conv_lhs => arg 2; rw [hM]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k hk; have := hge1 k hk; omega
      rw [← Finset.mul_sum]; omega
    omega
  have hm_ge : 2 * n + M ≤ m := by omega
  refine ⟨by omega, fun hm_eq => ?_⟩
  have hM1 : M = 1 := by omega
  have hw1 : ∀ u ∈ A, w u = 1 := fun u hu => by
    have h1 := hpos u hu
    have h2 : w u ≤ M := Finset.le_sup hu
    omega
  have hAcard : A.card = 2 * n + 1 := by
    have : A.sum w = A.card := by
      calc A.sum w = A.sum (fun _ => 1) := Finset.sum_congr rfl hw1
        _ = A.card := by simp
    omega
  refine ⟨hAcard, hw1, fun i => ?_⟩
  have h3 := hmult i
  have hcong : (edgeLows A i).sum (fun u => min (w u) (w (insert i u))) = (edgeLows A i).card := by
    calc (edgeLows A i).sum (fun u => min (w u) (w (insert i u)))
        = (edgeLows A i).sum (fun _ => 1) := by
            apply Finset.sum_congr rfl; intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huA, _, hinsA⟩
            rw [hw1 u huA, hw1 (insert i u) hinsA]; simp
      _ = (edgeLows A i).card := by simp
  omega

private def flipBit {n : ℕ} (i : Fin n) (x : W n) : W n :=
  if i ∈ x then x.erase i else insert i x

private lemma flipBit_invol {n : ℕ} (i : Fin n) (x : W n) : flipBit i (flipBit i x) = x := by
  unfold flipBit
  by_cases hi : i ∈ x
  · simp [hi, Finset.notMem_erase, Finset.insert_erase hi]
  · simp [hi, Finset.erase_insert hi]

private lemma flipBit_ne {n : ℕ} (i : Fin n) (x : W n) : flipBit i x ≠ x := by
  intro h
  have := congrArg (fun z => i ∈ z) h
  unfold flipBit at this
  by_cases hi : i ∈ x <;> simp [hi] at this

private lemma flipBit_comm {n : ℕ} (i j : Fin n) (x : W n) :
    flipBit i (flipBit j x) = flipBit j (flipBit i x) := by
  ext k
  unfold flipBit
  by_cases hi : i ∈ x <;> by_cases hj : j ∈ x <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [hi, hj, hki, hkj] <;> grind

private lemma mem_flipBit {n : ℕ} (i k : Fin n) (x : W n) :
    k ∈ flipBit i x ↔ (if k = i then i ∉ x else k ∈ x) := by
  unfold flipBit
  by_cases hi : i ∈ x <;> by_cases hki : k = i <;> simp [hi, hki]

private lemma case_n_lt_3 {n : ℕ} (hn : n < 3) :
    (2 * n + 1) * (Finset.univ.filter (optimumA (n := n))).card = 2 * n + 1 := by
  have hcard1 : (Finset.univ.filter (optimumA (n := n))).card = 1 := by
    interval_cases n
    · have heq : Finset.univ.filter (optimumA (n := 0)) = {∅} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨m, row, rfl, _, hmin⟩
          have h0 : keepsRow (n := 0) 0 Fin.elim0 := by
            rw [keepsRow_iff_surv]; intro _ _ i; exact Fin.elim0 i
          have hm0 : m ≤ 0 := hmin 0 Fin.elim0 h0
          have hm : m = 0 := by omega
          subst hm
          ext u; simp
        · intro hA; subst hA
          refine ⟨0, Fin.elim0, by ext u; simp, ?_, fun _ _ _ => Nat.zero_le _⟩
          rw [keepsRow_iff_surv]; intro _ _ i; exact Fin.elim0 i
      rw [heq]; simp
    · have heq : Finset.univ.filter (optimumA (n := 1)) = {Finset.univ} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hex6 : ∃ row : Fin 6 → W 1, Finset.univ.image row = Finset.univ ∧ keepsRow 6 row := by
          rw [exists_row_iff_validMult]
          refine ⟨fun _ => 3, fun _ _ => by simp, ?_, fun i => ?_⟩
          · have hcu : (Finset.univ : Finset (W 1)).card = 2 := by simp
            simp [hcu]
          · have hi0 : i = 0 := Subsingleton.elim i 0
            subst hi0
            have hmem : (∅ : W 1) ∈ edgeLows Finset.univ 0 := by
              simp [edgeLows]
            have hle := Finset.single_le_sum (f := fun _ : W 1 => min 3 3) (fun _ _ => Nat.zero_le _) hmem
            simpa using hle
        have hlb : ∀ (b : ℕ) (other : Fin b → W 1), keepsRow b other → 6 ≤ b := by
          intro b other hk
          let A' := Finset.univ.image other
          let w' : W 1 → ℕ := fun u => (Finset.univ.filter (fun k : Fin b => other k = u)).card
          have hv : validMult b A' w' := (keepsRow_iff_validMult b other).mp hk
          rcases hv with ⟨_, hsum, hmult⟩
          have h3 := hmult 0
          have hsub : edgeLows A' 0 ⊆ {∅} := by
            intro u hu
            have h0 : (0 : Fin 1) ∉ u := (Finset.mem_filter.mp hu).2.1
            rw [Finset.mem_singleton]; ext x
            have hx0 : x = 0 := Subsingleton.elim x 0
            subst hx0; simp [h0]
          have hle1 : (edgeLows A' 0).sum (fun u => min (w' u) (w' (insert 0 u))) ≤
              min (w' ∅) (w' {0}) := by
            by_cases hmem : (∅ : W 1) ∈ edgeLows A' 0
            · have heq' : edgeLows A' 0 = {∅} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
              rw [heq']; simp
            · have hemp : edgeLows A' 0 = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro u hu; exact hmem ((Finset.mem_singleton.mp (hsub hu)) ▸ hu)
              rw [hemp]; simp
          have hdisj : (∅ : W 1) ≠ {0} := by simp
          have hmem0 : (∅ : W 1) ∈ A' := by
            by_contra hne
            have hemp : edgeLows A' 0 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have hu0 := Finset.mem_singleton.mp (hsub hu)
              exact hne (hu0 ▸ (Finset.mem_filter.mp hu).1)
            rw [hemp] at h3; simp at h3
          have hmem1 : ({0} : W 1) ∈ A' := by
            by_contra hne
            have hemp : edgeLows A' 0 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have hu0 := Finset.mem_singleton.mp (hsub hu)
              exact hne (by simpa [hu0] using (Finset.mem_filter.mp hu).2.2)
            rw [hemp] at h3; simp at h3
          have hsubA : ({∅, {0}} : Finset (W 1)) ⊆ A' := by
            intro u hu; rcases Finset.mem_insert.mp hu with rfl | h
            · exact hmem0
            · rw [Finset.mem_singleton.mp h]; exact hmem1
          have hsum_ge : w' ∅ + w' {0} ≤ A'.sum w' := by
            have := Finset.sum_le_sum_of_subset (f := w') hsubA
            rwa [Finset.sum_pair hdisj] at this
          omega
        constructor
        · rintro ⟨m, row, rfl, hk, hmin⟩
          obtain ⟨row6, _, hk6⟩ := hex6
          have hm6 : m = 6 := le_antisymm (hmin 6 row6 hk6) (hlb m row hk)
          have hv := (keepsRow_iff_validMult m row).mp hk
          have h3 := hv.2.2 0
          have hsub : edgeLows (Finset.univ.image row) 0 ⊆ {∅} := by
            intro u hu
            have h0 : (0 : Fin 1) ∉ u := (Finset.mem_filter.mp hu).2.1
            rw [Finset.mem_singleton]; ext x
            have hx0 : x = 0 := Subsingleton.elim x 0
            subst hx0; simp [h0]
          have hmem0 : (∅ : W 1) ∈ Finset.univ.image row := by
            by_contra hne
            have hemp : edgeLows (Finset.univ.image row) 0 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro u hu; exact hne ((Finset.mem_singleton.mp (hsub hu)) ▸ (Finset.mem_filter.mp hu).1)
            rw [hemp] at h3; simp at h3
          have hmem1 : ({0} : W 1) ∈ Finset.univ.image row := by
            by_contra hne
            have hemp : edgeLows (Finset.univ.image row) 0 = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro u hu; exact hne (by simpa [Finset.mem_singleton.mp (hsub hu)] using (Finset.mem_filter.mp hu).2.2)
            rw [hemp] at h3; simp at h3
          ext u; simp only [Finset.mem_univ, iff_true]
          by_cases h0 : (0 : Fin 1) ∈ u
          · have hu : u = {0} := by ext x; rw [Subsingleton.elim x 0]; simp [h0]
            rwa [hu]
          · have hu : u = ∅ := by ext x; rw [Subsingleton.elim x 0]; simp [h0]
            rwa [hu]
        · intro hA; subst hA
          obtain ⟨row6, himg6, hk6⟩ := hex6
          exact ⟨6, row6, himg6, hk6, hlb⟩
      rw [heq]; simp
    · have heq : Finset.univ.filter (optimumA (n := 2)) = {Finset.univ} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        let u00 : W 2 := ∅
        let u10 : W 2 := {0}
        let u01 : W 2 := {1}
        let u11 : W 2 := {0, 1}
        have hu_all : ∀ u : W 2, u = u00 ∨ u = u10 ∨ u = u01 ∨ u = u11 := by
          intro u
          by_cases h0 : (0 : Fin 2) ∈ u <;> by_cases h1 : (1 : Fin 2) ∈ u
          · right; right; right; ext x; fin_cases x <;> simp [u11, h0, h1]
          · right; left; ext x; fin_cases x <;> simp [u10, h0, h1]
          · right; right; left; ext x; fin_cases x <;> simp [u01, h0, h1]
          · left; ext x; fin_cases x <;> simp [u00, h0, h1]
        have hex7 : ∃ row : Fin 7 → W 2, Finset.univ.image row = Finset.univ ∧ keepsRow 7 row := by
          rw [exists_row_iff_validMult]
          let w7 : W 2 → ℕ := fun u => if u = u01 then 1 else 2
          refine ⟨w7, fun u _ => by dsimp only [w7]; split_ifs <;> omega, ?_, fun i => ?_⟩
          · have huniv : (Finset.univ : Finset (W 2)) = {u00, u10, u01, u11} := by
              ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              exact hu_all u
            rw [huniv]
            have hne : u00 ≠ u10 ∧ u00 ≠ u01 ∧ u00 ≠ u11 ∧ u10 ≠ u01 ∧ u10 ≠ u11 ∧ u01 ≠ u11 := by
              refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
            simp [w7, hne, hne.2.2.2.2.2.symm]
          · fin_cases i
            · show 3 ≤ ∑ u ∈ edgeLows (Finset.univ : Finset (W 2)) 0, min (w7 u) (w7 (insert 0 u))
              have he0 : edgeLows (Finset.univ : Finset (W 2)) 0 = {u00, u01} := by
                ext u; simp only [edgeLows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
                rcases hu_all u with rfl | rfl | rfl | rfl <;> decide
              rw [he0, Finset.sum_pair (by decide : u00 ≠ u01)]
              have h1 : insert (0 : Fin 2) u00 = u10 := by decide
              have h2 : insert (0 : Fin 2) u01 = u11 := by decide
              rw [h1, h2]; simp [w7, show u00 ≠ u01 by decide, show u10 ≠ u01 by decide, show u11 ≠ u01 by decide]
            · show 3 ≤ ∑ u ∈ edgeLows (Finset.univ : Finset (W 2)) 1, min (w7 u) (w7 (insert 1 u))
              have he1 : edgeLows (Finset.univ : Finset (W 2)) 1 = {u00, u10} := by
                ext u; simp only [edgeLows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
                rcases hu_all u with rfl | rfl | rfl | rfl <;> decide
              rw [he1, Finset.sum_pair (by decide : u00 ≠ u10)]
              have h1 : insert (1 : Fin 2) u00 = u01 := by decide
              have h2 : insert (1 : Fin 2) u10 = u11 := by decide
              rw [h1, h2]; simp [w7, show u00 ≠ u01 by decide, show u10 ≠ u01 by decide, show u11 ≠ u01 by decide]
        have hlb : ∀ (b : ℕ) (other : Fin b → W 2), keepsRow b other → 7 ≤ b ∧ (b = 7 → Finset.univ.image other = Finset.univ) := by
          intro b other hk
          let A' := Finset.univ.image other
          let w' : W 2 → ℕ := fun u => (Finset.univ.filter (fun k : Fin b => other k = u)).card
          have hv : validMult b A' w' := (keepsRow_iff_validMult b other).mp hk
          rcases hv with ⟨_, hsum, hmult⟩
          have hw_zero : ∀ u : W 2, u ∉ A' → w' u = 0 := fun u hu => by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro k hk'; exact hu (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩)
          have htot : w' u00 + w' u10 + w' u01 + w' u11 = b := by
            have huniv : (Finset.univ : Finset (W 2)) = {u00, u10, u01, u11} := by
              ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              exact hu_all u
            have hsum_all : (Finset.univ : Finset (W 2)).sum w' = A'.sum w' := by
              symm; apply Finset.sum_subset (Finset.subset_univ _)
              intro u _ hu; exact hw_zero u hu
            rw [← hsum, ← hsum_all, huniv]
            have hne : u00 ≠ u10 ∧ u00 ≠ u01 ∧ u00 ≠ u11 ∧ u10 ≠ u01 ∧ u10 ≠ u11 ∧ u01 ≠ u11 := by
              refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
            simp [hne]; omega
          have h0 : 3 ≤ min (w' u00) (w' u10) + min (w' u01) (w' u11) := by
            have h3 := hmult 0
            have hsub : edgeLows A' 0 ⊆ {u00, u01} := by
              intro u hu
              have hni : (0 : Fin 2) ∉ u := (Finset.mem_filter.mp hu).2.1
              rcases hu_all u with rfl | rfl | rfl | rfl <;> simp_all [u00, u10, u01, u11]
            have hle := Finset.sum_le_sum_of_subset (f := fun u => min (w' u) (w' (insert 0 u))) hsub
            rw [Finset.sum_pair (by decide : u00 ≠ u01)] at hle
            have hi1 : insert (0 : Fin 2) u00 = u10 := by decide
            have hi2 : insert (0 : Fin 2) u01 = u11 := by decide
            rw [hi1, hi2] at hle
            omega
          have h1 : 3 ≤ min (w' u00) (w' u01) + min (w' u10) (w' u11) := by
            have h3 := hmult 1
            have hsub : edgeLows A' 1 ⊆ {u00, u10} := by
              intro u hu
              have hni : (1 : Fin 2) ∉ u := (Finset.mem_filter.mp hu).2.1
              rcases hu_all u with rfl | rfl | rfl | rfl <;> simp_all [u00, u10, u01, u11]
            have hle := Finset.sum_le_sum_of_subset (f := fun u => min (w' u) (w' (insert 1 u))) hsub
            rw [Finset.sum_pair (by decide : u00 ≠ u10)] at hle
            have hi1 : insert (1 : Fin 2) u00 = u01 := by decide
            have hi2 : insert (1 : Fin 2) u10 = u11 := by decide
            rw [hi1, hi2] at hle
            omega
          refine ⟨by omega, fun hb7 => ?_⟩
          have hall_pos : 0 < w' u00 ∧ 0 < w' u10 ∧ 0 < w' u01 ∧ 0 < w' u11 := by omega
          ext u; simp only [Finset.mem_univ, iff_true]
          rcases hu_all u with rfl | rfl | rfl | rfl <;>
          · by_contra hnu; have := hw_zero _ hnu; omega
        constructor
        · rintro ⟨m, row, rfl, hk, hmin⟩
          obtain ⟨row7, _, hk7⟩ := hex7
          have hm7 : m = 7 := le_antisymm (hmin 7 row7 hk7) (hlb m row hk).1
          exact (hlb m row hk).2 hm7
        · intro hA; subst hA
          obtain ⟨row7, himg7, hk7⟩ := hex7
          exact ⟨7, row7, himg7, hk7, fun b other hk => (hlb b other hk).1⟩
      rw [heq]; simp
  rw [hcard1]; simp

private def IsWheelSupport {n : ℕ} (A : Finset (W n)) : Prop :=
  A.card = 2 * n + 1 ∧ ∀ i : Fin n, 3 ≤ (edgeLows A i).card

private lemma exists_wheel_support {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : Finset (W n), IsWheelSupport A := by
  let S0 : Finset (W n) := {∅}
  let S1 : Finset (W n) := Finset.univ.image (fun i : Fin n => ({i} : W n))
  let nxt : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let S2 : Finset (W n) := Finset.univ.image (fun i : Fin n => ({i, nxt i} : W n))
  let A : Finset (W n) := S0 ∪ S1 ∪ S2
  have hnxt_ne : ∀ i : Fin n, nxt i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp only [nxt] at hv
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hi : i.val = n - 1 := by omega
      rw [hi, show n - 1 + 1 = n by omega, Nat.mod_self] at hv; omega
  have hnxt_inj : Function.Injective nxt := by
    intro a b h
    have hv := congrArg Fin.val h
    dsimp only [nxt] at hv
    apply Fin.ext
    by_cases ha : a.val + 1 < n <;> by_cases hb : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
    · have hbe : b.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt ha, hbe, Nat.mod_self] at hv; omega
    · have hae : a.val + 1 = n := by omega
      rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
    · omega
  have hnxt_no2 : ∀ a b : Fin n, nxt a = b → nxt b ≠ a := by
    intro a b hab hba
    have h1 := congrArg Fin.val hab
    have h2 := congrArg Fin.val hba
    dsimp only [nxt] at h1 h2
    have hmod : (a.val + 2) % n = a.val := by
      have : (a.val + 2) % n = ((a.val + 1) % n + 1) % n := by
        have hme := Nat.ModEq.add_right 1 (Nat.mod_modEq (a.val + 1) n)
        rw [show a.val + 2 = a.val + 1 + 1 by omega]
        exact hme.symm
      rw [this, h1, h2]
    by_cases ha : a.val + 2 < n
    · rw [Nat.mod_eq_of_lt ha] at hmod; omega
    · have hsub : a.val + 2 = n + (a.val + 2 - n) := by omega
      have hlt2 : a.val + 2 - n < n := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2] at hmod; omega
  have hS1_card : S1.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h)]; simp
  have hS2_card : S2.card = n := by
    have hinj : Function.Injective (fun i : Fin n => ({i, nxt i} : W n)) := by
      intro a b h
      have h' : ({a, nxt a} : W n) = {b, nxt b} := h
      have ha : a ∈ ({b, nxt b} : W n) := by rw [← h']; exact Finset.mem_insert_self a _
      rcases Finset.mem_insert.mp ha with rfl | h1
      · rfl
      · have hab : a = nxt b := Finset.mem_singleton.mp h1
        have hnb : nxt a ∈ ({b, nxt b} : W n) := by
          rw [← h']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hnb with h2 | h2
        · exact absurd hab.symm (hnxt_no2 a b h2)
        · exact hnxt_inj (Finset.mem_singleton.mp h2)
    rw [Finset.card_image_of_injective _ hinj]; simp
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro u h0 h1
    rw [Finset.mem_singleton.mp h0] at h1
    rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
    exact absurd (hi ▸ Finset.mem_singleton_self i) (by simp)
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro u h01 h2
    rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
    have hc2 : ({i, nxt i} : W n).card = 2 := Finset.card_pair (hnxt_ne i).symm
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rw [Finset.mem_singleton.mp h0] at hc2; simp at hc2
    · rcases Finset.mem_image.mp h1 with ⟨j, _, hj⟩
      rw [← hj] at hc2; simp at hc2
  have hAcard : A.card = 2 * n + 1 := by
    dsimp only [A]
    rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01, hS1_card, hS2_card]
    simp [S0]; ring
  refine ⟨A, hAcard, fun i => ?_⟩
  let prev : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hprev_nxt : nxt prev = i := by
    apply Fin.ext; dsimp only [nxt, prev]
    by_cases hi0 : i.val = 0
    · rw [hi0, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (show n - 1 < n by omega),
          show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        have : i.val + n - 1 = n + (i.val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have hprev_ne : prev ≠ i := fun h => hnxt_ne prev (hprev_nxt.trans h.symm)
  have hprev_ne_nxt : prev ≠ nxt i := fun h => hnxt_no2 i prev h.symm hprev_nxt
  have hsub : ({∅, {prev}, {nxt i}} : Finset (W n)) ⊆ edgeLows A i := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)),
        by simp, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨prev, Finset.mem_univ _, rfl⟩)),
        by simp [hprev_ne.symm], Finset.mem_union_right _ (Finset.mem_image.mpr ⟨prev, Finset.mem_univ _, ?_⟩)⟩
      rw [hprev_nxt]; ext k; simp; tauto
    · refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨nxt i, Finset.mem_univ _, rfl⟩)),
        by simp [(hnxt_ne i).symm], Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  have hc3 : ({∅, {prev}, {nxt i}} : Finset (W n)).card = 3 := by
    have h1 : (∅ : W n) ≠ {prev} := by simp
    have h2 : (∅ : W n) ≠ {nxt i} := by simp
    have h3 : ({prev} : W n) ≠ {nxt i} := fun h => hprev_ne_nxt (Finset.singleton_injective h)
    simp [h1, h2, h3]
  exact hc3 ▸ Finset.card_le_card hsub

private lemma optimumA_iff_wheel {n : ℕ} (hn : 3 ≤ n) (A : Finset (W n)) :
    optimumA A ↔ IsWheelSupport A := by
  have h1 : 1 ≤ n := by omega
  obtain ⟨A0, hA0card, hA0e⟩ := exists_wheel_support hn
  have hex0 : ∃ row0 : Fin (2 * n + 1) → W n, Finset.univ.image row0 = A0 ∧ keepsRow (2 * n + 1) row0 := by
    rw [exists_row_iff_validMult]
    refine ⟨fun _ => 1, fun _ _ => Nat.one_pos, by simp [hA0card], fun i => ?_⟩
    simpa using hA0e i
  constructor
  · rintro ⟨m, row, rfl, hk, hmin⟩
    obtain ⟨row0, _, hk0⟩ := hex0
    have hle := hmin (2 * n + 1) row0 hk0
    have hv := (keepsRow_iff_validMult m row).mp hk
    obtain ⟨hge, heq⟩ := validMult_ge_2n1 h1 _ _ hv
    have hm : m = 2 * n + 1 := le_antisymm hle hge
    obtain ⟨hAc, _, hAe⟩ := heq hm
    exact ⟨hAc, hAe⟩
  · rintro ⟨hAc, hAe⟩
    have hexA : ∃ row : Fin (2 * n + 1) → W n, Finset.univ.image row = A ∧ keepsRow (2 * n + 1) row := by
      rw [exists_row_iff_validMult]
      refine ⟨fun _ => 1, fun _ _ => Nat.one_pos, by simp [hAc], fun i => ?_⟩
      simpa using hAe i
    obtain ⟨row, himg, hk⟩ := hexA
    refine ⟨2 * n + 1, row, himg, hk, fun b other hk' => ?_⟩
    exact (validMult_ge_2n1 h1 _ _ ((keepsRow_iff_validMult b other).mp hk')).1

private def sqAdj {n : ℕ} (A : Finset (W n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ (edgeLows (edgeLows A i) j).card = 1

private lemma edgeLows_edgeLows_comm {n : ℕ} (A : Finset (W n)) (i j : Fin n) (hji : i ≠ j) :
    edgeLows (edgeLows A i) j = edgeLows (edgeLows A j) i := by
  ext u
  simp only [edgeLows, Finset.mem_filter]
  constructor
  · rintro ⟨⟨huA, hni, hiA⟩, hnj, hjA, _, hijA⟩
    rw [Finset.insert_comm] at hijA
    exact ⟨⟨huA, hnj, hjA⟩, hni, hiA, fun h => hnj ((Finset.mem_insert.mp h).resolve_left hji.symm), hijA⟩
  · rintro ⟨⟨huA, hnj, hjA⟩, hni, hiA, _, hjiA⟩
    rw [Finset.insert_comm] at hjiA
    exact ⟨⟨huA, hni, hiA⟩, hnj, hjA, fun h => hni ((Finset.mem_insert.mp h).resolve_left hji), hjiA⟩

private lemma sqAdj_symm {n : ℕ} (A : Finset (W n)) {i j : Fin n} (h : sqAdj A i j) :
    sqAdj A j i := by
  refine ⟨h.1.symm, ?_⟩
  rw [edgeLows_edgeLows_comm A j i h.1.symm]
  exact h.2

private lemma wheel_eq_stats {n : ℕ} (A : Finset (W n)) (hw : IsWheelSupport A) :
    (∀ i : Fin n, (edgeLows A i).card = 3) ∧
    (∀ i j : Fin n, j ≠ i → (edgeLows (edgeLows A i) j).card ≤ 1) ∧
    (∀ i : Fin n, (Finset.univ.filter (sqAdj A i)).card = 2) := by
  rcases hw with ⟨hAc, hAe⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_eq : (∑ i : Fin n, phi (edgeLows A i).card) = 4 * n := by
    have h1 : ∀ i : Fin n, phi (edgeLows A i).card = 4 := fun i => by
      have h3 := hAe i
      rcases hc : (edgeLows A i).card with _ | _ | _ | k
      · omega
      · omega
      · omega
      · simp [phi]
    simp [h1]; ring
  have hcoord : ∀ i : Fin n,
      (edgeLows A i).card = 3 ∧
      (∀ j : Fin n, j ≠ i → (edgeLows (edgeLows A i) j).card ≤ 1) ∧
      (Finset.univ.filter (sqAdj A i)).card = 2 := by
    intro i
    let B := edgeLows A i
    let S' := A.image (fun u => u.erase i)
    obtain ⟨hsplit, hstep⟩ : S'.card + B.card = A.card ∧
        ∀ j : Fin n, j ≠ i →
          (edgeLows A j).card ≤ (edgeLows S' j).card + (edgeLows B j).card ∧
          (edgeLows B j).card ≤ (edgeLows S' j).card := erase_coord_stats A i
    have hB_ge3 : 3 ≤ B.card := hAe i
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hS'_ne : S'.Nonempty := hAne.image _
    have hIH_S' := master_ineq S'.card S' rfl hS'_ne
    have hIH_B := master_ineq B.card B rfl hB_ne
    have hBi_zero : (edgeLows B i).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2.2).2.1 (Finset.mem_insert_self i u)
    have hS'i_zero : (edgeLows S' i).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).2.2 with ⟨x, _, hx⟩
      exact Finset.notMem_erase i x (hx ▸ Finset.mem_insert_self i u)
    have hterm_le : ∀ j ∈ Finset.univ.erase i,
        2 * (phi (edgeLows A j).card - phi (edgeLows S' j).card) ≤ phi (edgeLows B j).card := by
      intro j hj
      obtain ⟨hle1, hle2⟩ := hstep j (Finset.mem_erase.mp hj).1
      have hm1 := phi_mono hle1
      have hm2 := phi_add_sub hle2
      omega
    have hdiff_sum : 2 * (∑ j ∈ Finset.univ.erase i, (phi (edgeLows A j).card - phi (edgeLows S' j).card)) ≤
        ∑ j ∈ Finset.univ.erase i, phi (edgeLows B j).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hB_sum_le : (∑ j ∈ Finset.univ.erase i, phi (edgeLows B j).card) ≤ 2 * (B.card - 1) := by
      have : (∑ j : Fin n, phi (edgeLows B j).card) = ∑ j ∈ Finset.univ.erase i, phi (edgeLows B j).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hBi_zero]; simp [phi]
      omega
    have hS'_sum_le : (∑ j ∈ Finset.univ.erase i, phi (edgeLows S' j).card) ≤ 2 * (S'.card - 1) := by
      have : (∑ j : Fin n, phi (edgeLows S' j).card) = ∑ j ∈ Finset.univ.erase i, phi (edgeLows S' j).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hS'i_zero]; simp [phi]
      omega
    have hsum_le : (∑ j ∈ Finset.univ.erase i, phi (edgeLows A j).card) ≤
        (∑ j ∈ Finset.univ.erase i, phi (edgeLows S' j).card) +
        (∑ j ∈ Finset.univ.erase i, (phi (edgeLows A j).card - phi (edgeLows S' j).card)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ => by omega)
    have hphiB4 : phi B.card = 4 := by
      rcases hBk : B.card with _ | _ | _ | k
      · omega
      · omega
      · omega
      · simp [phi]
    have hS'_pos : 1 ≤ S'.card := Finset.card_pos.mpr hS'_ne
    have hsplitA : phi B.card + ∑ j ∈ Finset.univ.erase i, phi (edgeLows A j).card = 4 * n := by
      rw [← hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hB3 : B.card = 3 := by omega
    have hBsum4 : (∑ j ∈ Finset.univ.erase i, phi (edgeLows B j).card) = 4 := by omega
    have hterm_eq : ∀ j ∈ Finset.univ.erase i,
        2 * (phi (edgeLows A j).card - phi (edgeLows S' j).card) = phi (edgeLows B j).card := by
      intro j hj
      by_contra hne
      have hlt : 2 * (phi (edgeLows A j).card - phi (edgeLows S' j).card) < phi (edgeLows B j).card :=
        lt_of_le_of_ne (hterm_le j hj) hne
      have hsum_lt : (∑ k ∈ Finset.univ.erase i, 2 * (phi (edgeLows A k).card - phi (edgeLows S' k).card)) <
          ∑ k ∈ Finset.univ.erase i, phi (edgeLows B k).card :=
        Finset.sum_lt_sum hterm_le ⟨j, hj, hlt⟩
      rw [← Finset.mul_sum] at hsum_lt
      omega
    have hle1 : ∀ j : Fin n, j ≠ i → (edgeLows B j).card ≤ 1 := by
      intro j hji
      by_contra hge2; push Not at hge2
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
      obtain ⟨h1, h2⟩ := hstep j hji
      have hm1 := phi_mono h1
      have hst := phi_add_sub_strict h2 hge2
      have heq := hterm_eq j hj
      omega
    have hdeg2 : (Finset.univ.filter (sqAdj A i)).card = 2 := by
      have hfilt : Finset.univ.filter (sqAdj A i) = (Finset.univ.erase i).filter (fun j => (edgeLows B j).card = 1) := by
        ext j; simp only [sqAdj, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
      rw [hfilt]
      have hsum2 : (∑ j ∈ Finset.univ.erase i, phi (edgeLows B j).card) =
          2 * ((Finset.univ.erase i).filter (fun j => (edgeLows B j).card = 1)).card := by
        have hpt : ∀ j ∈ Finset.univ.erase i, phi (edgeLows B j).card =
            if (edgeLows B j).card = 1 then 2 else 0 := by
          intro j hj
          have h1 := hle1 j (Finset.mem_erase.mp hj).1
          rcases hc : (edgeLows B j).card with _ | k
          · simp [phi]
          · have hk : k = 0 := by omega
            subst hk; simp [phi]
        rw [Finset.sum_congr rfl hpt]
        simp [Finset.sum_ite]; ring
      omega
    exact ⟨hB3, hle1, hdeg2⟩
  exact ⟨fun i => (hcoord i).1, fun i j hji => (hcoord i).2.1 j hji, fun i => (hcoord i).2.2⟩

private def ordPair {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  if a < b then (a, b) else (b, a)

private def gAdj {n : ℕ} (E : Finset (Fin n × Fin n)) (i j : Fin n) : Prop :=
  (i, j) ∈ E ∨ (j, i) ∈ E

private lemma gAdj_symm {n : ℕ} {E : Finset (Fin n × Fin n)} {i j : Fin n} (h : gAdj E i j) :
    gAdj E j i := h.symm

private lemma gAdj_ne {n : ℕ} {E : Finset (Fin n × Fin n)} (hord : ∀ e ∈ E, e.1 < e.2)
    {i j : Fin n} (h : gAdj E i j) : i ≠ j := by
  rcases h with h | h
  · exact ne_of_lt (hord _ h)
  · exact ne_of_gt (hord _ h)

private lemma gAdj_ordPair {n : ℕ} {E : Finset (Fin n × Fin n)} (hord : ∀ e ∈ E, e.1 < e.2)
    {i j : Fin n} (hne : i ≠ j) :
    ordPair i j ∈ E ↔ gAdj E i j := by
  unfold ordPair gAdj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [hlt, ite_true]
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd (hord _ h') (not_lt_of_gt hlt))⟩
  · have hnl : ¬ i < j := not_lt_of_gt hgt
    simp only [hnl, ite_false]
    exact ⟨Or.inr, fun h => h.elim (fun h' => absurd (hord _ h') hnl) id⟩

private def IsCycleOn {n : ℕ} (B : Finset (Fin n)) (E : Finset (Fin n × Fin n)) : Prop :=
  3 ≤ B.card ∧
  (∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ B ∧ e.2 ∈ B) ∧
  (∀ i ∈ B, (B.filter (fun j => gAdj E i j)).card = 2) ∧
  (∀ i ∈ B, ∀ j ∈ B, Relation.ReflTransGen (gAdj E) i j)

private noncomputable def partsN (n : ℕ) : Finset (Finset (W n)) :=
  Finset.univ.filter (fun P : Finset (W n) =>
    (∀ B ∈ P, 3 ≤ B.card) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    ∀ i : Fin n, ∃ B ∈ P, i ∈ B)

private lemma two_reg_decomp {n : ℕ} (G : Finset (Fin n × Fin n))
    (hord : ∀ e ∈ G, e.1 < e.2)
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j => gAdj G i j)).card = 2) :
    let comp : Fin n → W n := fun i => Finset.univ.filter (fun j => Relation.ReflTransGen (gAdj G) i j)
    let P : Finset (W n) := Finset.univ.image comp
    P ∈ partsN n ∧
    (∀ B ∈ P, IsCycleOn B (G.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B))) ∧
    (∀ i : Fin n, comp i ∈ P ∧ i ∈ comp i) ∧
    (∀ e ∈ G, ∃ B ∈ P, e.1 ∈ B ∧ e.2 ∈ B) := by
  intro comp P
  have hsymm : ∀ a b : Fin n, Relation.ReflTransGen (gAdj G) a b → Relation.ReflTransGen (gAdj G) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (gAdj_symm hstep) ih
  have hcomp_eq : ∀ a b : Fin n, Relation.ReflTransGen (gAdj G) a b → comp a = comp b := by
    intro a b hab
    ext c
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hac => Relation.ReflTransGen.trans (hsymm a b hab) hac,
           fun hbc => Relation.ReflTransGen.trans hab hbc⟩
  have hcomp_mem : ∀ i : Fin n, i ∈ comp i := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hcomp_card : ∀ i : Fin n, 3 ≤ (comp i).card := by
    intro i
    let N := Finset.univ.filter (fun j => gAdj G i j)
    have hNsub : insert i N ⊆ comp i := by
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjN
      · rw [hji]; exact hcomp_mem i
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.single (Finset.mem_filter.mp hjN).2⟩
    have hniN : i ∉ N := fun h => gAdj_ne hord (Finset.mem_filter.mp h).2 rfl
    have hc3 : (insert i N).card = 3 := by rw [Finset.card_insert_of_notMem hniN, hdeg i]
    exact hc3 ▸ Finset.card_le_card hNsub
  have hP_mem : P ∈ partsN n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro B hB; rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩; exact hcomp_card i
    · intro B hB C hC hne
      rcases Finset.mem_image.mp hB with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨b, _, rfl⟩
      rw [Finset.disjoint_left]
      intro x hxa hxb
      have h1 := (Finset.mem_filter.mp hxa).2
      have h2 := (Finset.mem_filter.mp hxb).2
      exact hne (hcomp_eq a b (Relation.ReflTransGen.trans h1 (hsymm b x h2)))
    · intro i; exact ⟨comp i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hcomp_mem i⟩
  refine ⟨hP_mem, ?_, fun i => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hcomp_mem i⟩, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨a, _, rfl⟩
    let EB := G.filter (fun e => e.1 ∈ comp a ∧ e.2 ∈ comp a)
    refine ⟨hcomp_card a, fun e he => ⟨hord e (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩, ?_, ?_⟩
    · intro i hi
      have hfilt : (comp a).filter (fun j => gAdj EB i j) = Finset.univ.filter (fun j => gAdj G i j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold gAdj EB
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩
          · exact Or.inl h
          · exact Or.inr h
        · intro h
          have hj : j ∈ comp a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hi).2 h⟩
          refine ⟨hj, ?_⟩
          rcases h with h | h
          · exact Or.inl ⟨h, hi, hj⟩
          · exact Or.inr ⟨h, hj, hi⟩
      rw [hfilt]
      exact hdeg i
    · intro i hi j hj
      have hreach : Relation.ReflTransGen (gAdj G) i j :=
        Relation.ReflTransGen.trans (hsymm a i (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hj).2
      have hlift : ∀ x y : Fin n, x ∈ comp a → Relation.ReflTransGen (gAdj G) x y →
          Relation.ReflTransGen (gAdj EB) x y := by
        intro x y hx hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail y z hxy hyz ih =>
          have hy : y ∈ comp a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Relation.ReflTransGen.trans (Finset.mem_filter.mp hx).2 hxy⟩
          have hz : z ∈ comp a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hy).2 hyz⟩
          refine Relation.ReflTransGen.tail ih ?_
          rcases hyz with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨h, hy, hz⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨h, hz, hy⟩)
      exact hlift i j hi hreach
  · intro e he
    refine ⟨comp e.1, Finset.mem_image_of_mem _ (Finset.mem_univ e.1), hcomp_mem e.1, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.single (Or.inl he)⟩

private noncomputable def nextStep {n : ℕ} (B : W n) (E : Finset (Fin n × Fin n))
    (cur prev : Fin n) : Fin n :=
  let s := (B.filter (fun j => gAdj E cur j)).erase prev
  if h : s.Nonempty then h.choose else cur

private lemma nextStep_spec {n : ℕ} {B : W n} {E : Finset (Fin n × Fin n)}
    (hcyc : IsCycleOn B E) {cur prev : Fin n} (hcur : cur ∈ B) (hprev : prev ∈ B)
    (hadj : gAdj E prev cur) :
    let nxt := nextStep B E cur prev
    nxt ∈ B ∧ gAdj E cur nxt ∧ nxt ≠ prev ∧
    (∀ z ∈ B, gAdj E cur z → z = prev ∨ z = nxt) := by
  let N := B.filter (fun j => gAdj E cur j)
  have hN2 : N.card = 2 := hcyc.2.2.1 cur hcur
  have hprevN : prev ∈ N := Finset.mem_filter.mpr ⟨hprev, gAdj_symm hadj⟩
  have her1 : (N.erase prev).card = 1 := by rw [Finset.card_erase_of_mem hprevN, hN2]
  have hne : (N.erase prev).Nonempty := Finset.card_pos.mp (by omega)
  have hnxt_eq : nextStep B E cur prev = hne.choose := by
    unfold nextStep; simp [N, hne]
  have hmem : nextStep B E cur prev ∈ N.erase prev := by
    rw [hnxt_eq]; exact hne.choose_spec
  rcases Finset.mem_erase.mp hmem with ⟨hne_prev, hmemN⟩
  rcases Finset.mem_filter.mp hmemN with ⟨hnxtB, hadj_nxt⟩
  refine ⟨hnxtB, hadj_nxt, hne_prev, fun z hzB hzadj => ?_⟩
  by_cases hzp : z = prev
  · exact Or.inl hzp
  · right
    have hz1 : z ∈ N.erase prev := Finset.mem_erase.mpr ⟨hzp, Finset.mem_filter.mpr ⟨hzB, hzadj⟩⟩
    exact Finset.card_le_one.mp (le_of_eq her1) z hz1 _ hmem

private noncomputable def cycWalk {n : ℕ} (B : W n) (E : Finset (Fin n × Fin n))
    (u0 u1 : Fin n) : ℕ → Fin n
  | 0 => u0
  | 1 => u1
  | k + 2 => nextStep B E (cycWalk B E u0 u1 (k + 1)) (cycWalk B E u0 u1 k)

private lemma walk_of_cycle {n : ℕ} {B : W n} {E : Finset (Fin n × Fin n)}
    (hcyc : IsCycleOn B E) {u0 u1 : Fin n} (hu0 : u0 ∈ B) (hu1 : u1 ∈ B) (h01 : gAdj E u0 u1) :
    let w := cycWalk B E u0 u1
    let r := B.card
    (∀ k, w k ∈ B ∧ gAdj E (w k) (w (k + 1)) ∧ w (k + 2) ≠ w k) ∧
    (∀ a b, a < r → b < r → w a = w b → a = b) ∧
    (∀ v ∈ B, ∃ k < r, w k = v) ∧
    w r = u0 ∧ w (r + 1) = u1 ∧
    E = (Finset.range r).image (fun k => ordPair (w k) (w (k + 1))) := by
  intro w r
  have hstep : ∀ k, w k ∈ B ∧ w (k + 1) ∈ B ∧ gAdj E (w k) (w (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨hu0, hu1, h01⟩
    | succ k ih =>
      have hsp := nextStep_spec hcyc ih.2.1 ih.1 ih.2.2
      exact ⟨ih.2.1, hsp.1, hsp.2.1⟩
  have hbasic : ∀ k, w k ∈ B ∧ gAdj E (w k) (w (k + 1)) ∧ w (k + 2) ≠ w k := by
    intro k
    have hk := hstep k
    have hsp := nextStep_spec hcyc hk.2.1 hk.1 hk.2.2
    exact ⟨hk.1, hk.2.2, hsp.2.2.1⟩
  have hrep : ∃ t, 1 ≤ t ∧ ∃ j < t, w j = w t := by
    by_contra hno
    push Not at hno
    have hinj : Set.InjOn w (Finset.range (r + 1)) := by
      intro a ha b hb heq
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd heq (hno b (by omega) a hlt)
      · rfl
      · exact absurd heq.symm (hno a (by omega) b hgt)
    have hsub : (Finset.range (r + 1)).image w ⊆ B := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact (hbasic k).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    omega
  let T := Nat.find hrep
  have hT_spec := Nat.find_spec hrep
  have hT_min : ∀ t < T, ∀ j < t, w j ≠ w t := by
    intro t ht j hjt
    have hnt := Nat.find_min hrep ht
    push Not at hnt
    exact hnt (by omega) j hjt
  obtain ⟨hT1, j0, hj0T, hwj0⟩ := hT_spec
  change w j0 = w T at hwj0
  have hj0_zero : j0 = 0 := by
    by_contra hj0_pos
    have hj0_ge1 : 1 ≤ j0 := Nat.pos_of_ne_zero hj0_pos
    have hprev_eq : w (T - 1) = w (j0 - 1) ∨ w (T - 1) = w (j0 + 1) := by
      have hk := hstep (j0 - 1)
      have h1 : j0 - 1 + 1 = j0 := by omega
      have h2 : j0 - 1 + 2 = j0 + 1 := by omega
      have hsp := nextStep_spec hcyc (h1 ▸ hk.2.1) hk.1 (h1 ▸ hk.2.2)
      have hT_adj : gAdj E (w j0) (w (T - 1)) := by
        rw [hwj0]
        have := (hbasic (T - 1)).2.1
        rw [show T - 1 + 1 = T by omega] at this
        exact gAdj_symm this
      have hor := hsp.2.2.2 (w (T - 1)) (hbasic (T - 1)).1 hT_adj
      rcases hor with h | h
      · exact Or.inl h
      · right
        have hstep' : nextStep B E (w j0) (w (j0 - 1)) = w (j0 + 1) := by
          rw [← h2]
          change nextStep B E (w j0) (w (j0 - 1)) = nextStep B E (w (j0 - 1 + 1)) (w (j0 - 1))
          rw [h1]
        exact h.trans hstep'
    rcases hprev_eq with h1 | h2
    · exact hT_min (T - 1) (by omega) (j0 - 1) (by omega) h1.symm
    · by_cases heq : j0 + 1 = T - 1
      · have hT2 : T = j0 + 2 := by omega
        rw [hT2] at hwj0
        exact (hbasic j0).2.2 hwj0.symm
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact hT_min (T - 1) (by omega) (j0 + 1) hlt h2.symm
        · have hT_eq : T = j0 + 1 := by omega
          rw [hT_eq] at hwj0
          exact gAdj_ne (fun e he => (hcyc.2.1 e he).1) (hbasic j0).2.1 hwj0
  subst hj0_zero
  have hT_ge3 : 3 ≤ T := by
    by_contra hlt
    have h1 : T = 1 ∨ T = 2 := by omega
    rcases h1 with h | h
    · rw [h] at hwj0; exact gAdj_ne (fun e he => (hcyc.2.1 e he).1) h01 hwj0
    · rw [h] at hwj0; exact (hbasic 0).2.2 hwj0.symm
  let S : Finset (Fin n) := (Finset.range T).image w
  have hS_closed : ∀ x ∈ S, ∀ y ∈ B, gAdj E x y → y ∈ S := by
    intro x hx y hyB hxy
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hkT : k < T := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      have hsp := nextStep_spec hcyc (hbasic (T - 1)).1 (hbasic (T - 2)).1
        (by have := (hbasic (T - 2)).2.1; rwa [show T - 2 + 1 = T - 1 by omega] at this)
      have hTm1_ne_1 : w (T - 1) ≠ w 1 := (hT_min (T - 1) (by omega) 1 (by omega)).symm
      have hN0_eq : ({w 1, w (T - 1)} : Finset (Fin n)) = B.filter (fun z => gAdj E (w 0) z) := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hu1, h01⟩
          · rw [Finset.mem_singleton.mp hz']
            refine Finset.mem_filter.mpr ⟨(hbasic (T - 1)).1, ?_⟩
            rw [hwj0]
            have := (hbasic (T - 1)).2.1
            rw [show T - 1 + 1 = T by omega] at this
            exact gAdj_symm this
        · rw [Finset.card_pair hTm1_ne_1.symm, hcyc.2.2.1 (w 0) hu0]
      have hyN : y ∈ ({w 1, w (T - 1)} : Finset (Fin n)) := by
        rw [hN0_eq]; exact Finset.mem_filter.mpr ⟨hyB, hxy⟩
      rcases Finset.mem_insert.mp hyN with rfl | hy'
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [Finset.mem_singleton.mp hy']
        exact Finset.mem_image.mpr ⟨T - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsp := nextStep_spec hcyc (hbasic k).1 (hbasic (k - 1)).1
        (by have := (hbasic (k - 1)).2.1; rwa [show k - 1 + 1 = k by omega] at this)
      have hor := hsp.2.2.2 y hyB hxy
      rcases hor with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hnxt_eq : nextStep B E (w k) (w (k - 1)) = w (k + 1) := by
          have : k + 1 = (k - 1) + 2 := by omega
          conv_rhs => rw [this]
          change nextStep B E (w k) (w (k - 1)) = nextStep B E (w ((k - 1) + 1)) (w (k - 1))
          rw [show k - 1 + 1 = k by omega]
        rw [hnxt_eq]
        by_cases hkl : k + 1 < T
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkl, rfl⟩
        · have hkT' : k + 1 = T := by omega
          rw [hkT', ← hwj0]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hB_sub_S : B ⊆ S := by
    intro v hvB
    have hreach := hcyc.2.2.2 u0 hu0 v hvB
    have hstep_S : ∀ x y : Fin n, x ∈ S → Relation.ReflTransGen (gAdj E) x y → y ∈ S := by
      intro x y hx hxy
      induction hxy with
      | refl => exact hx
      | @tail y z _ hyz ih =>
        have hzB : z ∈ B := by
          rcases hyz with h | h
          · exact (hcyc.2.1 _ h).2.2
          · exact (hcyc.2.1 _ h).2.1
        exact hS_closed y ih z hzB hyz
    exact hstep_S u0 v (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩) hreach
  have hS_sub_B : S ⊆ B := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact (hbasic k).1
  have hS_eq_B : S = B := Finset.Subset.antisymm hS_sub_B hB_sub_S
  have hinjT : Set.InjOn w (Finset.range T) := by
    intro a ha b hb heq
    have haT := Finset.mem_range.mp ha
    have hbT := Finset.mem_range.mp hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd heq (hT_min b hbT a hlt)
    · rfl
    · exact absurd heq.symm (hT_min a haT b hgt)
  have hTr : T = r := by
    calc T = (Finset.range T).card := (Finset.card_range T).symm
      _ = S.card := (Finset.card_image_of_injOn hinjT).symm
      _ = B.card := by rw [hS_eq_B]
  have hwr : w r = u0 := by rw [← hTr]; exact hwj0.symm
  have hwr1 : w (r + 1) = u1 := by
    have hsp := nextStep_spec hcyc (hwr ▸ hu0) (hbasic (r - 1)).1
      (by have := (hbasic (r - 1)).2.1; rwa [show r - 1 + 1 = r by omega] at this)
    have hstep1 : w (r + 1) = nextStep B E (w r) (w (r - 1)) := by
      have : r + 1 = (r - 1) + 2 := by omega
      conv_lhs => rw [this]
      change nextStep B E (w ((r - 1) + 1)) (w (r - 1)) = _
      rw [show r - 1 + 1 = r by omega]
    have hor := hsp.2.2.2 u1 hu1 (by rw [hwr]; exact h01)
    rcases hor with hu1_eq | hu1_eq
    · exfalso
      have hne : w (r - 1) ≠ w 1 := (hT_min (r - 1) (by omega) 1 (by omega)).symm
      exact hne hu1_eq.symm
    · rw [hstep1, hu1_eq]
  refine ⟨hbasic, fun a b ha hb heq => hinjT (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq,
    fun v hvB => ?_, hwr, hwr1, ?_⟩
  · have hvS : v ∈ S := hS_eq_B ▸ hvB
    rcases Finset.mem_image.mp hvS with ⟨k, hk, rfl⟩
    exact ⟨k, hTr ▸ Finset.mem_range.mp hk, rfl⟩
  · ext e
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro he
      obtain ⟨hlt, he1, he2⟩ := hcyc.2.1 e he
      have h1S : e.1 ∈ S := hS_eq_B ▸ he1
      rcases Finset.mem_image.mp h1S with ⟨k, hk, hk1⟩
      have hkT := Finset.mem_range.mp hk
      by_cases hk0 : k = 0
      · subst hk0
        have hsp := nextStep_spec hcyc (hwr ▸ hu0) (hbasic (r - 1)).1
          (by have := (hbasic (r - 1)).2.1; rwa [show r - 1 + 1 = r by omega] at this)
        have hor := hsp.2.2.2 e.2 he2 (by rw [hwr]; change gAdj E (w 0) e.2; rw [hk1]; exact Or.inl he)
        rcases hor with he2_eq | he2_eq
        · refine ⟨r - 1, by omega, ?_⟩
          rw [show r - 1 + 1 = r by omega, hwr]
          change ordPair (w (r - 1)) (w 0) = e
          rw [hk1, ← he2_eq]
          unfold ordPair
          have hnl : ¬ e.2 < e.1 := not_lt_of_gt hlt
          simp [hnl]
        · refine ⟨0, by omega, ?_⟩
          have hstep1 : nextStep B E (w r) (w (r - 1)) = w 1 := by
            have h1' : w (r + 1) = nextStep B E (w r) (w (r - 1)) := by
              have : r + 1 = (r - 1) + 2 := by omega
              conv_lhs => rw [this]
              change nextStep B E (w ((r - 1) + 1)) (w (r - 1)) = _
              rw [show r - 1 + 1 = r by omega]
            rw [← h1', hwr1]; rfl
          rw [hstep1] at he2_eq
          change ordPair (w 0) (w 1) = e
          rw [hk1, ← he2_eq]
          unfold ordPair; simp [hlt]
      · have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hsp := nextStep_spec hcyc (hbasic k).1 (hbasic (k - 1)).1
          (by have := (hbasic (k - 1)).2.1; rwa [show k - 1 + 1 = k by omega] at this)
        have hor := hsp.2.2.2 e.2 he2 (by rw [hk1]; exact Or.inl he)
        rcases hor with he2_eq | he2_eq
        · refine ⟨k - 1, by omega, ?_⟩
          rw [show k - 1 + 1 = k by omega, hk1, ← he2_eq]
          unfold ordPair; simp [not_lt_of_gt hlt]
        · refine ⟨k, by omega, ?_⟩
          have hnxt_eq : nextStep B E (w k) (w (k - 1)) = w (k + 1) := by
            have : k + 1 = (k - 1) + 2 := by omega
            conv_rhs => rw [this]
            change nextStep B E (w k) (w (k - 1)) = nextStep B E (w ((k - 1) + 1)) (w (k - 1))
            rw [show k - 1 + 1 = k by omega]
          rw [hnxt_eq] at he2_eq
          rw [hk1, ← he2_eq]
          unfold ordPair; simp [hlt]
    · rintro ⟨k, _, rfl⟩
      have hadj := (hbasic k).2.1
      have hne := gAdj_ne (fun e he => (hcyc.2.1 e he).1) hadj
      exact (gAdj_ordPair (fun e he => (hcyc.2.1 e he).1) hne).mpr hadj

private lemma card_cycles_on {n : ℕ} (B : W n) (hB3 : 3 ≤ B.card) :
    2 * (Finset.univ.filter (fun E : Finset (Fin n × Fin n) => IsCycleOn B E)).card =
    Nat.factorial (B.card - 1) := by
  let r := B.card
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let b0 : Fin n := B.min' hBne
  have hb0B : b0 ∈ B := Finset.min'_mem B hBne
  let Perms : Finset (Fin r ≃ B) := Finset.univ.filter (fun π => (π ⟨0, by omega⟩).1 = b0)
  have hPerms_card : Perms.card = Nat.factorial (r - 1) := by
    let B' : Finset (Fin n) := B.erase b0
    have hB'card : B'.card = r - 1 := Finset.card_erase_of_mem hb0B
    let eB' : Fin (r - 1) ≃ B' := (Fintype.equivFinOfCardEq (by simp [hB'card])).symm
    have hbij : Perms.card = (Finset.univ : Finset (Equiv.Perm (Fin (r - 1)))).card := by
      refine Finset.card_bij
        (fun π hπ =>
          let h0 : (π ⟨0, by omega⟩).1 = b0 := (Finset.mem_filter.mp hπ).2
          let fwd : Fin (r - 1) → Fin (r - 1) := fun k =>
            have hk_ne : (π ⟨k.val + 1, by omega⟩).1 ≠ b0 := fun heq => by
              have := π.injective (Subtype.ext (heq.trans h0.symm))
              have hv := congrArg Fin.val this; simp at hv
            eB'.symm ⟨(π ⟨k.val + 1, by omega⟩).1, Finset.mem_erase.mpr ⟨hk_ne, (π ⟨k.val + 1, by omega⟩).2⟩⟩
          let bwd : Fin (r - 1) → Fin (r - 1) := fun k =>
            have hbk : (eB' k).1 ≠ b0 := (Finset.mem_erase.mp (eB' k).2).1
            have hbB : (eB' k).1 ∈ B := Finset.mem_of_mem_erase (eB' k).2
            let j := π.symm ⟨(eB' k).1, hbB⟩
            have hj_ne0 : j.val ≠ 0 := fun hj0 => by
              have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
              have := congrArg (fun x => (π x).1) hj
              simp [j, h0] at this
              exact hbk this
            ⟨j.val - 1, by omega⟩
          ⟨fwd, bwd, fun k => by
            dsimp only [fwd, bwd]
            apply Fin.ext
            simp only [Equiv.apply_symm_apply, Subtype.coe_eta, Equiv.symm_apply_apply]
            omega,
          fun k => by
            dsimp only [fwd, bwd]
            have hbk : (eB' k).1 ≠ b0 := (Finset.mem_erase.mp (eB' k).2).1
            have hbB : (eB' k).1 ∈ B := Finset.mem_of_mem_erase (eB' k).2
            let j := π.symm ⟨(eB' k).1, hbB⟩
            have hj_ne0 : j.val ≠ 0 := fun hj0 => by
              have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
              have := congrArg (fun x => (π x).1) hj
              simp [j, h0] at this
              exact hbk this
            have hjlt := j.isLt
            have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin r) = j :=
              Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj_ne0))
            have hval : (π ⟨j.val - 1 + 1, by omega⟩).1 = (eB' k).1 := by
              rw [hidx]; simp [j]
            apply eB'.injective
            apply Subtype.ext
            rw [Equiv.apply_symm_apply]
            exact hval⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun π1 h1 π2 h2 hEq => by
          apply Equiv.ext; rintro ⟨k, hk⟩; apply Subtype.ext
          cases k with
          | zero =>
            exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
          | succ k' =>
            have hfk := congrArg (fun σ : Equiv.Perm (Fin (r - 1)) => (eB' (σ ⟨k', by omega⟩)).1) hEq
            simpa using hfk)
        (fun σ _ => by
          let fwd : Fin r → B := fun k =>
            if hk0 : k.val = 0 then ⟨b0, hb0B⟩
            else ⟨(eB' (σ ⟨k.val - 1, by omega⟩)).1, Finset.mem_of_mem_erase (eB' _).2⟩
          let bwd : B → Fin r := fun x =>
            if hx0 : x.1 = b0 then ⟨0, by omega⟩
            else ⟨(σ.symm (eB'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx0, x.2⟩⟩)).val + 1, by omega⟩
          let π : Fin r ≃ B := ⟨fwd, bwd,
            fun ⟨k, hk⟩ => by
              cases k with
              | zero => simp [fwd, bwd]
              | succ k' =>
                dsimp only [fwd, bwd]
                have hne : (eB' (σ ⟨k', by omega⟩)).1 ≠ b0 := (Finset.mem_erase.mp (eB' _).2).1
                simp only [Nat.succ_ne_zero, dite_false, hne, Nat.add_sub_cancel]
                apply Fin.ext
                dsimp only
                have h1 : eB'.symm ⟨(eB' (σ ⟨k', by omega⟩)).1, Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (eB' (σ ⟨k', by omega⟩)).2⟩⟩ =
                    σ ⟨k', by omega⟩ := eB'.symm_apply_apply _
                rw [h1, Equiv.symm_apply_apply]
            ,
            fun ⟨x, hx⟩ => by
              dsimp only [fwd, bwd]
              by_cases hx0 : x = b0
              · subst hx0; simp
              · simp only [hx0, dite_false, Nat.succ_ne_zero, Nat.add_sub_cancel]
                apply Subtype.ext
                simp⟩
          refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [π, fwd]⟩, ?_⟩
          apply Equiv.ext; intro k; apply eB'.injective; apply Subtype.ext
          dsimp only [π, fwd]; simp)
    rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  let cycleOf : (Fin r ≃ B) → Finset (Fin n × Fin n) := fun π =>
    (Finset.univ : Finset (Fin r)).image (fun k =>
      ordPair (π k).1 (π ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1)
  have hcycOf_mem : ∀ π ∈ Perms, cycleOf π ∈ Finset.univ.filter (fun E => IsCycleOn B E) := by
    intro π _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB3, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      have hne : (π k).1 ≠ (π ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1 := fun h => by
        have h1 := congrArg Fin.val (π.injective (Subtype.ext h))
        dsimp only at h1
        by_cases hlt : k.val + 1 < r
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have hk : k.val = r - 1 := by omega
          rw [hk, show r - 1 + 1 = r by omega, Nat.mod_self] at h1; omega
      unfold ordPair
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, (π _).2]
      · simp [not_lt_of_gt hgt, hgt, (π _).2]
    · intro i hi
      let k := π.symm ⟨i, hi⟩
      let knxt : Fin r := ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩
      let kprv : Fin r := ⟨(k.val + r - 1) % r, Nat.mod_lt _ (by omega)⟩
      have hordE : ∀ e ∈ cycleOf π, e.1 < e.2 := by
        intro e he; rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
        have hne : (π m).1 ≠ (π ⟨(m.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1 := fun h => by
          have h1 := congrArg Fin.val (π.injective (Subtype.ext h))
          dsimp only at h1
          by_cases hlt : m.val + 1 < r
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · have hm : m.val = r - 1 := by omega
            rw [hm, show r - 1 + 1 = r by omega, Nat.mod_self] at h1; omega
        unfold ordPair; rcases lt_or_gt_of_ne hne with h | h <;> simp [h, not_lt_of_gt]
      have hprv_nxt : (⟨(kprv.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = k := by
        apply Fin.ext; dsimp only [kprv]
        by_cases hk0 : k.val = 0
        · have h0 : (0 + r - 1) % r = r - 1 := by
            rw [show 0 + r - 1 = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hk0, h0, show r - 1 + 1 = r by omega, Nat.mod_self]
        · have h1 : (k.val + r - 1) % r = k.val - 1 := by
            have : k.val + r - 1 = r + (k.val - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      have hne_pn : (π knxt).1 ≠ (π kprv).1 := fun h => by
        have h1 := congrArg Fin.val (π.injective (Subtype.ext h))
        have h2 : (kprv.val + 2) % r = knxt.val := by
          have hpn := congrArg Fin.val hprv_nxt
          dsimp only at hpn
          dsimp only [knxt]
          calc (kprv.val + 2) % r = ((kprv.val + 1) + 1) % r := rfl
            _ = ((kprv.val + 1) % r + 1 % r) % r := Nat.add_mod _ _ _
            _ = (k.val + 1 % r) % r := by rw [hpn]
            _ = (k.val + 1) % r := by rw [Nat.mod_eq_of_lt (by omega : 1 < r)]
        rw [h1] at h2
        by_cases hlt : kprv.val + 2 < r
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · have hs : kprv.val + 2 = r + (kprv.val + 2 - r) := by omega
          rw [hs, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hfilt : B.filter (fun j => gAdj (cycleOf π) i j) = {(π knxt).1, (π kprv).1} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hjB, hadj⟩
          have hne_ij := gAdj_ne hordE hadj
          have hmem := (gAdj_ordPair hordE hne_ij).mpr hadj
          rcases Finset.mem_image.mp hmem with ⟨m, _, hm⟩
          have hstep_m : ({(π m).1, (π ⟨(m.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1} : Finset (Fin n)) = {i, j} := by
            have hset : ∀ a b : Fin n, ({(ordPair a b).1, (ordPair a b).2} : Finset (Fin n)) = {a, b} := by
              intro a b; unfold ordPair; split_ifs <;> (ext x; simp [or_comm])
            rw [← hset, hm, hset]
          have hi_in : i ∈ ({(π m).1, (π ⟨(m.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1} : Finset (Fin n)) := by
            rw [hstep_m]; simp
          rcases Finset.mem_insert.mp hi_in with hm1 | hm2
          · have hmk : m = k := by apply π.injective; apply Subtype.ext; simpa [k] using hm1.symm
            subst hmk
            have hj_in : j ∈ ({i, (π knxt).1} : Finset (Fin n)) := by
              have : (π k).1 = i := by simp [k]
              rw [← this]; change j ∈ ({(π k).1, (π knxt).1} : Finset (Fin n)); rw [hstep_m]; simp
            rcases Finset.mem_insert.mp hj_in with rfl | hj2
            · exact absurd rfl hne_ij
            · exact Or.inl (Finset.mem_singleton.mp hj2)
          · have hm_eq : (⟨(m.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = k := by
              apply π.injective; apply Subtype.ext; simpa [k] using (Finset.mem_singleton.mp hm2).symm
            have hmp : m = kprv := by
              apply Fin.ext
              have h1 := congrArg Fin.val hm_eq
              have h2 := congrArg Fin.val hprv_nxt
              have h3 : (m.val + 1) % r = (kprv.val + 1) % r := h1.trans h2.symm
              by_cases h1lt : m.val + 1 < r <;> by_cases h2lt : kprv.val + 1 < r
              · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h3; omega
              · have h2e : kprv.val + 1 = r := by omega
                rw [Nat.mod_eq_of_lt h1lt, h2e, Nat.mod_self] at h3; omega
              · have h1e : m.val + 1 = r := by omega
                rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2lt] at h3; omega
              · omega
            subst hmp
            have hj_in : j ∈ ({(π kprv).1, i} : Finset (Fin n)) := by
              have : (π k).1 = i := by simp [k]
              rw [← this, ← hprv_nxt]; rw [hstep_m]; simp
            rcases Finset.mem_insert.mp hj_in with rfl | hj2
            · exact Or.inr rfl
            · exact absurd (Finset.mem_singleton.mp hj2).symm hne_ij
        · rintro (rfl | rfl)
          · refine ⟨(π knxt).2, ?_⟩
            have hne : i ≠ (π knxt).1 := fun h => by
              have h1 : k = knxt := by
                have : π k = π knxt := Subtype.ext (by simpa [k] using h)
                exact π.injective this
              have hv := congrArg Fin.val h1; dsimp only [knxt] at hv
              by_cases hlt : k.val + 1 < r
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have hk : k.val = r - 1 := by omega
                rw [hk, show r - 1 + 1 = r by omega, Nat.mod_self] at hv; omega
            rw [← gAdj_ordPair hordE hne]
            have : (π k).1 = i := by simp [k]
            rw [← this]
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
          · refine ⟨(π kprv).2, ?_⟩
            have hne : (π kprv).1 ≠ i := fun h => by
              have h1 : kprv = k := π.injective (Subtype.ext (by simpa [k] using h))
              have h2 := congrArg Fin.val (h1.trans hprv_nxt.symm)
              dsimp only at h2
              by_cases hlt : kprv.val + 1 < r
              · rw [Nat.mod_eq_of_lt hlt] at h2; omega
              · have hk : kprv.val = r - 1 := by omega
                rw [hk, show r - 1 + 1 = r by omega, Nat.mod_self] at h2; omega
            apply gAdj_symm
            rw [← gAdj_ordPair hordE hne]
            have : (π k).1 = i := by simp [k]
            rw [← this, ← hprv_nxt]
            exact Finset.mem_image.mpr ⟨kprv, Finset.mem_univ _, rfl⟩
      rw [hfilt, Finset.card_pair hne_pn]
    · intro i hi j hj
      have hreach0 : ∀ k : ℕ, (hk : k < r) → Relation.ReflTransGen (gAdj (cycleOf π)) (π ⟨0, by omega⟩).1 (π ⟨k, hk⟩).1 := by
        intro k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hlt
          refine Relation.ReflTransGen.tail (ih (by omega)) ?_
          have hordE : ∀ e ∈ cycleOf π, e.1 < e.2 := by
            intro e he; rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
            have hne : (π m).1 ≠ (π ⟨(m.val + 1) % r, Nat.mod_lt _ (by omega)⟩).1 := fun h => by
              have h1 := congrArg Fin.val (π.injective (Subtype.ext h))
              dsimp only at h1
              by_cases h1lt : m.val + 1 < r
              · rw [Nat.mod_eq_of_lt h1lt] at h1; omega
              · have hm : m.val = r - 1 := by omega
                rw [hm, show r - 1 + 1 = r by omega, Nat.mod_self] at h1; omega
            unfold ordPair; rcases lt_or_gt_of_ne hne with h | h <;> simp [h, not_lt_of_gt]
          have hne : (π ⟨k, by omega⟩).1 ≠ (π ⟨k + 1, hlt⟩).1 := fun h => by
            have := congrArg Fin.val (π.injective (Subtype.ext h)); simp at this
          rw [← gAdj_ordPair hordE hne]
          refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_⟩
          have hmod : (⟨(k + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨k + 1, hlt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hlt)
          rw [hmod]
      have hsymm : ∀ a b, Relation.ReflTransGen (gAdj (cycleOf π)) a b → Relation.ReflTransGen (gAdj (cycleOf π)) b a := by
        intro a b h; induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact Relation.ReflTransGen.head (gAdj_symm hs) ih
      have hi' : (π (π.symm ⟨i, hi⟩)).1 = i := by simp
      have hj' : (π (π.symm ⟨j, hj⟩)).1 = j := by simp
      rw [← hi', ← hj']
      exact Relation.ReflTransGen.trans (hsymm _ _ (hreach0 _ (π.symm ⟨i, hi⟩).isLt)) (hreach0 _ (π.symm ⟨j, hj⟩).isLt)
  have hfib : ∀ E ∈ Finset.univ.filter (fun E => IsCycleOn B E),
      (Perms.filter (fun π => cycleOf π = E)).card = 2 := by
    intro E hE
    have hcyc : IsCycleOn B E := (Finset.mem_filter.mp hE).2
    let N0 := B.filter (fun u => gAdj E b0 u)
    have hN0_card : N0.card = 2 := hcyc.2.2.1 b0 hb0B
    have hbij : (Perms.filter (fun π => cycleOf π = E)).card = N0.card := by
      refine Finset.card_bij
        (fun π _ => (π ⟨1, by omega⟩).1)
        (fun π hπ => ?_)
        (fun π1 h1 π2 h2 hEq => ?_)
        (fun u hu => ?_)
      · rcases Finset.mem_filter.mp hπ with ⟨hπP, hEqE⟩
        have h0 : (π ⟨0, by omega⟩).1 = b0 := (Finset.mem_filter.mp hπP).2
        refine Finset.mem_filter.mpr ⟨(π ⟨1, by omega⟩).2, ?_⟩
        have hordE : ∀ e ∈ E, e.1 < e.2 := fun e he => (hcyc.2.1 e he).1
        have hne : b0 ≠ (π ⟨1, by omega⟩).1 := fun h => by
          have := congrArg Fin.val (π.injective (Subtype.ext (h0.trans h)))
          simp at this
        rw [← gAdj_ordPair hordE hne, ← hEqE, ← h0]
        refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
        have hmod : (⟨(0 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hmod]
      · rcases Finset.mem_filter.mp h1 with ⟨h1P, h1E⟩
        rcases Finset.mem_filter.mp h2 with ⟨h2P, h2E⟩
        have h1_0 : (π1 ⟨0, by omega⟩).1 = b0 := (Finset.mem_filter.mp h1P).2
        have h2_0 : (π2 ⟨0, by omega⟩).1 = b0 := (Finset.mem_filter.mp h2P).2
        have hadj_step : ∀ (π : Fin r ≃ B), cycleOf π = E → ∀ k : ℕ, (hk : k + 1 < r) →
            gAdj E (π ⟨k, by omega⟩).1 (π ⟨k + 1, hk⟩).1 := by
          intro π hπE k hk
          have hordE : ∀ e ∈ E, e.1 < e.2 := fun e he => (hcyc.2.1 e he).1
          have hne : (π ⟨k, by omega⟩).1 ≠ (π ⟨k + 1, hk⟩).1 := fun h => by
            have := congrArg Fin.val (π.injective (Subtype.ext h)); simp at this
          rw [← gAdj_ordPair hordE hne, ← hπE]
          refine Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_⟩
          have hmod : (⟨(k + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨k + 1, hk⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hk)
          rw [hmod]
        have hall : ∀ k : ℕ, (hk : k < r) → (π1 ⟨k, hk⟩).1 = (π2 ⟨k, hk⟩).1 := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            intro hk
            match k with
            | 0 => exact h1_0.trans h2_0.symm
            | 1 => exact hEq
            | k' + 2 =>
              have hprev : (π1 ⟨k', by omega⟩).1 = (π2 ⟨k', by omega⟩).1 := ih k' (by omega) (by omega)
              have hcur : (π1 ⟨k' + 1, by omega⟩).1 = (π2 ⟨k' + 1, by omega⟩).1 := ih (k' + 1) (by omega) (by omega)
              have ha1 := hadj_step π1 h1E k' (by omega)
              have hb1 := hadj_step π1 h1E (k' + 1) hk
              have hb2 := hadj_step π2 h2E (k' + 1) hk
              have hsp := nextStep_spec hcyc (π1 ⟨k' + 1, by omega⟩).2 (π1 ⟨k', by omega⟩).2 ha1
              have hne1 : (π1 ⟨k' + 2, hk⟩).1 ≠ (π1 ⟨k', by omega⟩).1 := fun h => by
                have := congrArg Fin.val (π1.injective (Subtype.ext h)); simp at this
              have hne2 : (π2 ⟨k' + 2, hk⟩).1 ≠ (π1 ⟨k', by omega⟩).1 := fun h => by
                rw [hprev] at h
                have := congrArg Fin.val (π2.injective (Subtype.ext h)); simp at this
              have h1n := (hsp.2.2.2 _ (π1 ⟨k' + 2, hk⟩).2 hb1).resolve_left hne1
              have h2n := (hsp.2.2.2 _ (π2 ⟨k' + 2, hk⟩).2 (hcur ▸ hb2)).resolve_left hne2
              exact h1n.trans h2n.symm
        apply Equiv.ext; rintro ⟨k, hk⟩
        exact Subtype.ext (hall k hk)
      · rcases Finset.mem_filter.mp hu with ⟨huB, h0u⟩
        obtain ⟨hbasic, hinj, hsurj, hwr, _, hE_eq⟩ := walk_of_cycle hcyc hb0B huB h0u
        let f0 : Fin r → B := fun k => ⟨cycWalk B E b0 u k.val, (hbasic k.val).1⟩
        have hf0_inj : Function.Injective f0 := fun a b h =>
          Fin.ext (hinj a.val b.val a.isLt b.isLt (congrArg Subtype.val h))
        let π : Fin r ≃ B := Equiv.ofBijective f0
          ((Fintype.bijective_iff_injective_and_card f0).mpr ⟨hf0_inj, by simp [r]⟩)
        refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩, rfl⟩
        rw [hE_eq]
        ext e
        simp only [cycleOf, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨k.val, k.isLt, ?_⟩
          by_cases hlt : k.val + 1 < r
          · simp [π, f0, Nat.mod_eq_of_lt hlt]
          · have hk : k.val + 1 = r := by omega
            have hwr' : cycWalk B E b0 u r = b0 := hwr
            simp only [π, Equiv.ofBijective_apply, f0, hk, Nat.mod_self, cycWalk, hwr']
        · rintro ⟨k, hk, rfl⟩
          refine ⟨⟨k, hk⟩, ?_⟩
          by_cases hlt : k + 1 < r
          · simp [π, f0, Nat.mod_eq_of_lt hlt]
          · have hke : k + 1 = r := by omega
            have hwr' : cycWalk B E b0 u r = b0 := hwr
            simp only [π, Equiv.ofBijective_apply, f0, hke, Nat.mod_self, cycWalk, hwr']
    rw [hbij, hN0_card]
  have hcnt := Finset.card_eq_sum_card_fiberwise (f := cycleOf) (s := Perms)
    (t := Finset.univ.filter (fun E => IsCycleOn B E)) hcycOf_mem
  rw [Finset.sum_congr rfl hfib] at hcnt
  simp only [Finset.sum_const, smul_eq_mul] at hcnt
  rw [hPerms_card] at hcnt
  dsimp only [r] at hcnt
  omega

private def bipAdj {α β : Type*} (E : Finset (α × β)) : Sum α β → Sum α β → Prop
  | .inl a, .inr b => (a, b) ∈ E
  | .inr b, .inl a => (a, b) ∈ E
  | _, _ => False

private lemma bipAdj_symm {α β : Type*} {E : Finset (α × β)} {x y : Sum α β}
    (h : bipAdj E x y) : bipAdj E y x := by
  cases x <;> cases y <;> simpa [bipAdj] using h

private lemma bipReach_symm {α β : Type*} {E : Finset (α × β)} {x y : Sum α β}
    (h : Relation.ReflTransGen (bipAdj E) x y) : Relation.ReflTransGen (bipAdj E) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (bipAdj_symm hstep) ih

private lemma bipReach_mono {α β : Type*} {E1 E2 : Finset (α × β)} (hsub : E1 ⊆ E2)
    {x y : Sum α β} (h : Relation.ReflTransGen (bipAdj E1) x y) :
    Relation.ReflTransGen (bipAdj E2) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    cases ‹Sum α β› <;> cases ‹Sum α β› <;> simp only [bipAdj] at hstep ⊢
    · exact hsub hstep
    · exact hsub hstep

private noncomputable def bipVerts {α β : Type*} (L : Finset α) (R : Finset β) : Finset (Sum α β) :=
  L.image Sum.inl ∪ R.image Sum.inr

private lemma card_bipVerts {α β : Type*} (L : Finset α) (R : Finset β) :
    (bipVerts L R).card = L.card + R.card := by
  have hd : Disjoint (L.image Sum.inl) (R.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
    cases h
  rw [bipVerts, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

private lemma inl_mem_bipVerts {α β : Type*} {L : Finset α} {R : Finset β} {a : α} (h : a ∈ L) :
    (Sum.inl a : Sum α β) ∈ bipVerts L R :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

private lemma inr_mem_bipVerts {α β : Type*} {L : Finset α} {R : Finset β} {b : β} (h : b ∈ R) :
    (Sum.inr b : Sum α β) ∈ bipVerts L R :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

private lemma mem_bipVerts_cases {α β : Type*} {L : Finset α} {R : Finset β} {x : Sum α β}
    (h : x ∈ bipVerts L R) : (∃ a ∈ L, x = Sum.inl a) ∨ (∃ b ∈ R, x = Sum.inr b) := by
  rcases Finset.mem_union.mp h with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    exact Or.inl ⟨a, ha, rfl⟩
  · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩
    exact Or.inr ⟨b, hb, rfl⟩

private lemma bipAdj_empty {α β : Type*} {x y : Sum α β} : ¬ bipAdj (∅ : Finset (α × β)) x y := by
  cases x <;> cases y <;> simp [bipAdj]

private def IsBipTree {α β : Type*} (L : Finset α) (R : Finset β) (E : Finset (α × β)) : Prop :=
  L.Nonempty ∧ R.Nonempty ∧ E ⊆ L ×ˢ R ∧ E.card + 1 = L.card + R.card ∧
  ∀ x ∈ bipVerts L R, ∀ y ∈ bipVerts L R, Relation.ReflTransGen (bipAdj E) x y

private noncomputable def degL {α β : Type*} (E : Finset (α × β)) (a : α) : ℕ :=
  (E.filter (fun e => e.1 = a)).card

private noncomputable def degR {α β : Type*} (E : Finset (α × β)) (b : β) : ℕ :=
  (E.filter (fun e => e.2 = b)).card

private lemma sum_degL {α β : Type*} {L : Finset α} {R : Finset β} {E : Finset (α × β)}
    (hE : E ⊆ L ×ˢ R) : L.sum (degL E) = E.card := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := L)
    (fun e he => (Finset.mem_product.mp (hE he)).1)
  exact h1.symm

private lemma sum_degR {α β : Type*} {L : Finset α} {R : Finset β} {E : Finset (α × β)}
    (hE : E ⊆ L ×ˢ R) : R.sum (degR E) = E.card := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := R)
    (fun e he => (Finset.mem_product.mp (hE he)).2)
  exact h1.symm

private lemma bip_connected_edges_ge {α β : Type*} [LinearOrder α] [LinearOrder β]
    (L : Finset α) (R : Finset β) (E : Finset (α × β))
    (hL : L.Nonempty) (hR : R.Nonempty) (hE : E ⊆ L ×ˢ R)
    (hconn : ∀ x ∈ bipVerts L R, ∀ y ∈ bipVerts L R, Relation.ReflTransGen (bipAdj E) x y) :
    L.card + R.card ≤ E.card + 1 := by
  let V := bipVerts L R
  let ltS : Sum α β → Sum α β → Prop := fun x y =>
    match x, y with
    | .inl a, .inl a' => a < a'
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr b, .inr b' => b < b'
  have hlt_irrefl : ∀ x, ¬ ltS x x := by rintro (a | b) <;> simp [ltS]
  have hlt_trans : ∀ x y z, ltS x y → ltS y z → ltS x z := by
    rintro (a | b) (c | d) (e | f) h1 h2 <;> simp [ltS] at h1 h2 ⊢ <;> exact lt_trans h1 h2
  have hlt_trich : ∀ x y, ltS x y ∨ x = y ∨ ltS y x := by
    rintro (a | b) (c | d)
    · rcases lt_trichotomy a c with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    · exact Or.inl trivial
    · exact Or.inr (Or.inr trivial)
    · rcases lt_trichotomy b d with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
  let nonMin : Finset (α × β) → Finset (Sum α β) := fun F =>
    V.filter (fun x => ∃ y ∈ V, ltS y x ∧ Relation.ReflTransGen (bipAdj F) x y)
  have hbound : ∀ F : Finset (α × β), (nonMin F).card ≤ F.card := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have hemp : nonMin ∅ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨y, _, hlt, hreach⟩
        cases hreach with
        | refl => exact hlt_irrefl x hlt
        | tail _ hs => exact bipAdj_empty hs
      rw [hemp]; simp
    | insert e F' he ih =>
      rw [Finset.card_insert_of_notMem he]
      have hreach_ins : ∀ x y : Sum α β, Relation.ReflTransGen (bipAdj (insert e F')) x y →
          Relation.ReflTransGen (bipAdj F') x y ∨
          (Relation.ReflTransGen (bipAdj F') x (.inl e.1) ∧ Relation.ReflTransGen (bipAdj F') (.inr e.2) y) ∨
          (Relation.ReflTransGen (bipAdj F') x (.inr e.2) ∧ Relation.ReflTransGen (bipAdj F') (.inl e.1) y) := by
        intro x y h
        induction h with
        | refl => exact Or.inl Relation.ReflTransGen.refl
        | @tail y z _ hyz ih' =>
          have hstep : bipAdj F' y z ∨ (y = .inl e.1 ∧ z = .inr e.2) ∨ (y = .inr e.2 ∧ z = .inl e.1) := by
            cases y <;> cases z <;> simp only [bipAdj, Finset.mem_insert] at hyz ⊢
            · rcases hyz with h1 | h2
              · right; left
                exact ⟨congrArg Sum.inl (congrArg Prod.fst h1), congrArg Sum.inr (congrArg Prod.snd h1)⟩
              · exact Or.inl h2
            · rcases hyz with h1 | h2
              · right; right
                exact ⟨congrArg Sum.inr (congrArg Prod.snd h1), congrArg Sum.inl (congrArg Prod.fst h1)⟩
              · exact Or.inl h2
          rcases hstep with hs | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Relation.ReflTransGen.tail h1 hs)
            · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.tail h2 hs⟩)
            · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.tail h2 hs⟩)
          · rcases ih' with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inl h1
          · rcases ih' with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
      have hnew_le1 : (nonMin (insert e F') \ nonMin F').card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x1 hx1 x2 hx2
        rcases Finset.mem_sdiff.mp hx1 with ⟨hx1in, hx1out⟩
        rcases Finset.mem_sdiff.mp hx2 with ⟨hx2in, hx2out⟩
        rcases Finset.mem_filter.mp hx1in with ⟨hx1V, y1, hy1V, hlt1, hr1⟩
        rcases Finset.mem_filter.mp hx2in with ⟨hx2V, y2, hy2V, hlt2, hr2⟩
        have hmin1 : ∀ z ∈ V, Relation.ReflTransGen (bipAdj F') x1 z → ¬ ltS z x1 := fun z hz hr hlt =>
          hx1out (Finset.mem_filter.mpr ⟨hx1V, z, hz, hlt, hr⟩)
        have hmin2 : ∀ z ∈ V, Relation.ReflTransGen (bipAdj F') x2 z → ¬ ltS z x2 := fun z hz hr hlt =>
          hx2out (Finset.mem_filter.mpr ⟨hx2V, z, hz, hlt, hr⟩)
        have h1not : ¬ Relation.ReflTransGen (bipAdj F') x1 y1 := fun h => hmin1 y1 hy1V h hlt1
        have h2not : ¬ Relation.ReflTransGen (bipAdj F') x2 y2 := fun h => hmin2 y2 hy2V h hlt2
        rcases hreach_ins x1 y1 hr1 with h | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · exact absurd h h1not
        · rcases hreach_ins x2 y2 hr2 with h | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact absurd h h2not
          · have h12 : Relation.ReflTransGen (bipAdj F') x1 x2 :=
              Relation.ReflTransGen.trans h1a (bipReach_symm h2a)
            rcases hlt_trich x1 x2 with hlt | rfl | hlt
            · exact absurd hlt (hmin2 x1 hx1V (bipReach_symm h12))
            · rfl
            · exact absurd hlt (hmin1 x2 hx2V h12)
          · exfalso
            have hx1_y2 : Relation.ReflTransGen (bipAdj F') x1 y2 := Relation.ReflTransGen.trans h1a h2b
            have hx2_y1 : Relation.ReflTransGen (bipAdj F') x2 y1 := Relation.ReflTransGen.trans h2a h1b
            have hny2 : ¬ ltS y2 x1 := hmin1 y2 hy2V hx1_y2
            have hny1 : ¬ ltS y1 x2 := hmin2 y1 hy1V hx2_y1
            rcases hlt_trich x1 x2 with hlt | rfl | hlt
            · exact hny1 (hlt_trans y1 x1 x2 hlt1 hlt)
            · exact hny1 hlt1
            · exact hny2 (hlt_trans y2 x2 x1 hlt2 hlt)
        · rcases hreach_ins x2 y2 hr2 with h | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact absurd h h2not
          · exfalso
            have hx1_y2 : Relation.ReflTransGen (bipAdj F') x1 y2 := Relation.ReflTransGen.trans h1a h2b
            have hx2_y1 : Relation.ReflTransGen (bipAdj F') x2 y1 := Relation.ReflTransGen.trans h2a h1b
            have hny2 : ¬ ltS y2 x1 := hmin1 y2 hy2V hx1_y2
            have hny1 : ¬ ltS y1 x2 := hmin2 y1 hy1V hx2_y1
            rcases hlt_trich x1 x2 with hlt | rfl | hlt
            · exact hny1 (hlt_trans y1 x1 x2 hlt1 hlt)
            · exact hny1 hlt1
            · exact hny2 (hlt_trans y2 x2 x1 hlt2 hlt)
          · have h12 : Relation.ReflTransGen (bipAdj F') x1 x2 :=
              Relation.ReflTransGen.trans h1a (bipReach_symm h2a)
            rcases hlt_trich x1 x2 with hlt | rfl | hlt
            · exact absurd hlt (hmin2 x1 hx1V (bipReach_symm h12))
            · rfl
            · exact absurd hlt (hmin1 x2 hx2V h12)
      have hsub : nonMin F' ⊆ nonMin (insert e F') := by
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxV, y, hyV, hlt, hr⟩
        exact Finset.mem_filter.mpr ⟨hxV, y, hyV, hlt, bipReach_mono (Finset.subset_insert e F') hr⟩
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      omega
  let a0 := L.min' hL
  have ha0V : Sum.inl a0 ∈ V := inl_mem_bipVerts (Finset.min'_mem L hL)
  have hsubV : V.erase (.inl a0) ⊆ nonMin E := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hxV⟩
    refine Finset.mem_filter.mpr ⟨hxV, .inl a0, ha0V, ?_, hconn x hxV (.inl a0) ha0V⟩
    rcases mem_bipVerts_cases hxV with ⟨a, haL, rfl⟩ | ⟨b, _, rfl⟩
    · have hle : a0 ≤ a := Finset.min'_le L a haL
      have hnea : a ≠ a0 := fun h => hne (congrArg Sum.inl h)
      exact lt_of_le_of_ne hle hnea.symm
    · exact trivial
  have hc1 := Finset.card_le_card hsubV
  rw [Finset.card_erase_of_mem ha0V, card_bipVerts] at hc1
  have hc2 := hbound E
  omega

private lemma bipTree_bridge {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    {a : α} {b : β} (hab : (a, b) ∈ E) :
    ¬ Relation.ReflTransGen (bipAdj (E.erase (a, b))) (.inl a) (.inr b) := by
  intro hreach
  have hconn' : ∀ x ∈ bipVerts L R, ∀ y ∈ bipVerts L R,
      Relation.ReflTransGen (bipAdj (E.erase (a, b))) x y := by
    intro x hx y hy
    have hxy := hT.2.2.2.2 x hx y hy
    clear hx hy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      refine Relation.ReflTransGen.trans ih ?_
      rcases y with u | u <;> rcases z with w | w <;> simp only [bipAdj] at hyz
      · by_cases heq : (u, w) = (a, b)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact hreach
        · exact Relation.ReflTransGen.single (Finset.mem_erase.mpr ⟨heq, hyz⟩)
      · by_cases heq : (w, u) = (a, b)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact bipReach_symm hreach
        · exact Relation.ReflTransGen.single (Finset.mem_erase.mpr ⟨heq, hyz⟩)
  have hge := bip_connected_edges_ge L R (E.erase (a, b)) hT.1 hT.2.1
    ((Finset.erase_subset _ _).trans hT.2.2.1) hconn'
  rw [Finset.card_erase_of_mem hab] at hge
  have hpos : 1 ≤ E.card := Finset.card_pos.mpr ⟨(a, b), hab⟩
  have hc := hT.2.2.2.1
  omega

private lemma bipTree_degL_pos {α β : Type*} {L : Finset α} {R : Finset β} {E : Finset (α × β)}
    (hT : IsBipTree L R E) {a : α} (ha : a ∈ L) : 1 ≤ degL E a := by
  obtain ⟨b0, hb0⟩ := hT.2.1
  have hr := hT.2.2.2.2 (.inl a) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    (.inr b0) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb0))
  cases hr using Relation.ReflTransGen.head_induction_on with
  | @head x y hxy _ =>
    cases y with
    | inl _ => simp [bipAdj] at hxy
    | inr b =>
      exact Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hxy, rfl⟩⟩

private lemma bipTree_degR_pos {α β : Type*} {L : Finset α} {R : Finset β} {E : Finset (α × β)}
    (hT : IsBipTree L R E) {b : β} (hb : b ∈ R) : 1 ≤ degR E b := by
  obtain ⟨a0, ha0⟩ := hT.1
  have hr := hT.2.2.2.2 (.inr b) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
    (.inl a0) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha0))
  cases hr using Relation.ReflTransGen.head_induction_on with
  | @head x y hxy _ =>
    cases y with
    | inr _ => simp [bipAdj] at hxy
    | inl a =>
      exact Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hxy, rfl⟩⟩

private lemma bipTree_unique_portal {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    {b : β} (hb : b ∈ R) {a : α} (ha : a ∈ L) :
    ∃! v : α, v ∈ L ∧ (v, b) ∈ E ∧
      Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) (.inl a) (.inl v) := by
  let E' := E.filter (fun e => e.2 ≠ b)
  have hex : ∃ v : α, v ∈ L ∧ (v, b) ∈ E ∧ Relation.ReflTransGen (bipAdj E') (.inl a) (.inl v) := by
    have hreach := hT.2.2.2.2 (.inl a) (inl_mem_bipVerts ha) (.inr b) (inr_mem_bipVerts hb)
    have haux : ∀ x : Sum α β, Relation.ReflTransGen (bipAdj E) x (.inr b) →
        x ≠ .inr b → ∃ v : α, v ∈ L ∧ (v, b) ∈ E ∧ Relation.ReflTransGen (bipAdj E') x (.inl v) := by
      intro x h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => intro hne; exact absurd rfl hne
      | @head x y hxy hyb ih =>
        intro hxne
        by_cases hy : y = .inr b
        · subst hy
          cases x with
          | inl v =>
            have hvL : v ∈ L := (Finset.mem_product.mp (hT.2.2.1 hxy)).1
            exact ⟨v, hvL, hxy, Relation.ReflTransGen.refl⟩
          | inr _ => simp [bipAdj] at hxy
        · obtain ⟨v, hvL, hvb, hvreach⟩ := ih hy
          refine ⟨v, hvL, hvb, Relation.ReflTransGen.head ?_ hvreach⟩
          cases x <;> cases y <;> simp only [bipAdj] at hxy ⊢
          · refine Finset.mem_filter.mpr ⟨hxy, fun hEq => hy (congrArg Sum.inr hEq)⟩
          · refine Finset.mem_filter.mpr ⟨hxy, fun hEq => hxne (congrArg Sum.inr hEq)⟩
    exact haux (.inl a) hreach (by simp)
  obtain ⟨v, hvL, hvb, hvr⟩ := hex
  refine ⟨v, ⟨hvL, hvb, hvr⟩, fun v' ⟨_, hv'b, hv'r⟩ => ?_⟩
  by_contra hne
  have h1 : Relation.ReflTransGen (bipAdj E') (.inl v) (.inl v') :=
    Relation.ReflTransGen.trans (bipReach_symm hvr) hv'r
  have hsub : E' ⊆ E.erase (v, b) := by
    intro e he; rcases Finset.mem_filter.mp he with ⟨heE, hneb⟩
    exact Finset.mem_erase.mpr ⟨fun h => hneb (congrArg Prod.snd h), heE⟩
  have h2 : Relation.ReflTransGen (bipAdj (E.erase (v, b))) (.inl v) (.inl v') := bipReach_mono hsub h1
  have h3 : (v', b) ∈ E.erase (v, b) := Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h), hv'b⟩
  exact bipTree_bridge hT hvb (Relation.ReflTransGen.tail h2 h3)

private lemma bipTree_sep {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    {a1 a2 : α} (ha1 : a1 ∈ L) (ha2 : a2 ∈ L) (hne : a1 ≠ a2) :
    ∃ b ∈ R, ¬ Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) (.inl a1) (.inl a2) := by
  have hreach := hT.2.2.2.2 (.inl a1) (inl_mem_bipVerts ha1) (.inl a2) (inl_mem_bipVerts ha2)
  have hpath : ∃ b ∈ R, (a1, b) ∈ E ∧ Relation.ReflTransGen (bipAdj (E.erase (a1, b))) (.inr b) (.inl a2) := by
    let P : ℕ → Prop := fun len => ∃ (f : ℕ → Sum α β),
      f 0 = .inl a1 ∧ f len = .inl a2 ∧ ∀ k < len, bipAdj E (f k) (f (k + 1))
    have hexP : ∃ len, P len := by
      have hconv : ∀ x y : Sum α β, Relation.ReflTransGen (bipAdj E) x y →
          ∃ (len : ℕ) (f : ℕ → Sum α β), f 0 = x ∧ f len = y ∧ ∀ k < len, bipAdj E (f k) (f (k + 1)) := by
        intro x y h
        induction h with
        | refl => exact ⟨0, fun _ => x, rfl, rfl, fun _ hk => by omega⟩
        | @tail y z _ hyz ih =>
          obtain ⟨len, f, hf0, hflen, hfstep⟩ := ih
          refine ⟨len + 1, fun k => if k ≤ len then f k else z, by simp [hf0], by simp, fun k hk => ?_⟩
          by_cases hlt : k < len
          · simp only [show k ≤ len by omega, show k + 1 ≤ len by omega, ite_true]
            exact hfstep k hlt
          · have hke : k = len := by omega
            rw [hke]
            simp only [le_refl, ite_true, show ¬ len + 1 ≤ len by omega, hflen]
            exact hyz
      exact hconv (.inl a1) (.inl a2) hreach
    let len := Nat.find hexP
    obtain ⟨f, hf0, hflen, hfstep⟩ := Nat.find_spec hexP
    change f len = .inl a2 at hflen
    have hlen_pos : 0 < len := by
      by_contra h0; have hlen0 : len = 0 := by omega
      rw [hlen0] at hflen; exact hne (Sum.inl.inj (hf0.symm.trans hflen))
    have hstep0 := hfstep 0 hlen_pos
    rw [hf0] at hstep0
    cases hf1 : f 1 with
    | inl _ => rw [hf1] at hstep0; simp [bipAdj] at hstep0
    | inr b =>
      rw [hf1] at hstep0
      have hbR : b ∈ R := (Finset.mem_product.mp (hT.2.2.1 hstep0)).2
      have hno_ret : ∀ k, 1 ≤ k → k ≤ len → f k ≠ .inl a1 := by
        intro k hk1 hklen heq
        have hlt : len - k < len := by omega
        have hmin := Nat.find_min hexP hlt
        apply hmin
        refine ⟨fun t => f (k + t), by simp [heq], by dsimp only; rw [show k + (len - k) = len by omega, hflen],
          fun t ht => ?_⟩
        have := hfstep (k + t) (by omega)
        rwa [Nat.add_assoc] at this
      have hreach_rem : ∀ k, 1 ≤ k → k ≤ len →
          Relation.ReflTransGen (bipAdj (E.erase (a1, b))) (.inr b) (f k) := by
        intro k hk1 hklen
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; rw [hf1]
          · refine Relation.ReflTransGen.tail (ih (by omega) (by omega)) ?_
            have hst := hfstep k (by omega)
            have hne1 : f k ≠ .inl a1 := hno_ret k (by omega) (by omega)
            have hne2 : f (k + 1) ≠ .inl a1 := hno_ret (k + 1) (by omega) hklen
            cases hfk : f k <;> cases hfk1 : f (k + 1) <;>
              simp only [hfk, hfk1, bipAdj] at hst hne1 hne2 ⊢
            · exact Finset.mem_erase.mpr ⟨fun h => hne1 (congrArg Sum.inl (congrArg Prod.fst h)), hst⟩
            · exact Finset.mem_erase.mpr ⟨fun h => hne2 (congrArg Sum.inl (congrArg Prod.fst h)), hst⟩
      exact ⟨b, hbR, hstep0, hflen ▸ hreach_rem len hlen_pos (le_refl _)⟩
  obtain ⟨b, hbR, ha1b, hrem⟩ := hpath
  refine ⟨b, hbR, fun hconn => ?_⟩
  have hsub : E.filter (fun e => e.2 ≠ b) ⊆ E.erase (a1, b) := by
    intro e he; rcases Finset.mem_filter.mp he with ⟨heE, hneb⟩
    exact Finset.mem_erase.mpr ⟨fun h => hneb (congrArg Prod.snd h), heE⟩
  have h1 := bipReach_mono hsub hconn
  exact bipTree_bridge hT ha1b (Relation.ReflTransGen.trans h1 (bipReach_symm hrem))

private lemma bipTree_eraseL {α β : Type*} {L : Finset α} {R : Finset β} {E : Finset (α × β)}
    (hT : IsBipTree L R E) (hL2 : 2 ≤ L.card) {a : α} {b : β}
    (haL : a ∈ L) (hab : (a, b) ∈ E) (hdeg1 : degL E a = 1) :
    IsBipTree (L.erase a) R (E.erase (a, b)) := by
  have hL'ne : (L.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haL]; omega)
  have huniq : ∀ b' : β, (a, b') ∈ E → b' = b := by
    intro b' hab'
    have h1 : (a, b) ∈ E.filter (fun e => e.1 = a) := Finset.mem_filter.mpr ⟨hab, rfl⟩
    have h2 : (a, b') ∈ E.filter (fun e => e.1 = a) := Finset.mem_filter.mpr ⟨hab', rfl⟩
    exact congrArg Prod.snd (Finset.card_le_one.mp (le_of_eq hdeg1) _ h2 _ h1)
  have hE'sub : E.erase (a, b) ⊆ (L.erase a) ×ˢ R := by
    intro e he
    rcases Finset.mem_erase.mp he with ⟨hne, heE⟩
    rcases Finset.mem_product.mp (hT.2.2.1 heE) with ⟨he1, he2⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨fun h => ?_, he1⟩, he2⟩
    have hb' : e.2 = b := huniq e.2 (by rwa [← h])
    exact hne (Prod.ext h hb')
  have hcard' : (E.erase (a, b)).card + 1 = (L.erase a).card + R.card := by
    rw [Finset.card_erase_of_mem hab, Finset.card_erase_of_mem haL]
    have h1 : 1 ≤ E.card := Finset.card_pos.mpr ⟨(a, b), hab⟩
    have h0 := hT.2.2.2.1
    have h2 : 1 ≤ L.card := Finset.card_pos.mpr ⟨a, haL⟩
    omega
  refine ⟨hL'ne, hT.2.1, hE'sub, hcard', fun x hx y hy => ?_⟩
  have hsubV : bipVerts (L.erase a) R ⊆ bipVerts L R := by
    intro z hz; rcases Finset.mem_union.mp hz with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hu))
    · exact Finset.mem_union_right _ h2
  have hxne : x ≠ .inl a := by
    intro h; subst h
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨u, hu, heq⟩
      exact (Finset.mem_erase.mp hu).1 (Sum.inl.inj heq)
    · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
  have hyne : y ≠ .inl a := by
    intro h; subst h
    rcases Finset.mem_union.mp hy with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨u, hu, heq⟩
      exact (Finset.mem_erase.mp hu).1 (Sum.inl.inj heq)
    · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
  have hreach := hT.2.2.2.2 x (hsubV hx) y (hsubV hy)
  let proj : Sum α β → Sum α β := fun z => if z = .inl a then .inr b else z
  have hproj : ∀ u v : Sum α β, Relation.ReflTransGen (bipAdj E) u v →
      Relation.ReflTransGen (bipAdj (E.erase (a, b))) (proj u) (proj v) := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail v w _ hvw ih =>
      refine Relation.ReflTransGen.trans ih ?_
      cases v <;> cases w <;> simp only [bipAdj] at hvw
      · by_cases hv : ‹α› = a
        · subst hv
          have hw : ‹β› = b := huniq _ hvw
          subst hw
          simp [proj]
          try exact Relation.ReflTransGen.refl
        · have hne_e : (‹α›, ‹β›) ≠ (a, b) := fun h => hv (congrArg Prod.fst h)
          simp only [proj, show Sum.inl ‹α› ≠ Sum.inl a from fun h => hv (Sum.inl.inj h), ite_false]
          exact Relation.ReflTransGen.single (Finset.mem_erase.mpr ⟨hne_e, hvw⟩)
      · by_cases hw : ‹α› = a
        · subst hw
          have hv : ‹β› = b := huniq _ hvw
          subst hv
          simp [proj]
          try exact Relation.ReflTransGen.refl
        · have hne_e : (‹α›, ‹β›) ≠ (a, b) := fun h => hw (congrArg Prod.fst h)
          simp only [proj, show Sum.inl ‹α› ≠ Sum.inl a from fun h => hw (Sum.inl.inj h), ite_false]
          exact Relation.ReflTransGen.single (Finset.mem_erase.mpr ⟨hne_e, hvw⟩)
  simpa [proj, hxne, hyne] using hproj x y hreach

private lemma bipTree_eraseR {α β : Type*} {L : Finset α} {R : Finset β} {E : Finset (α × β)}
    (hT : IsBipTree L R E) (hR2 : 2 ≤ R.card) {a : α} {b : β}
    (hbR : b ∈ R) (hab : (a, b) ∈ E) (hdeg1 : degR E b = 1) :
    IsBipTree L (R.erase b) (E.erase (a, b)) := by
  have hR'ne : (R.erase b).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbR]; omega)
  have huniq : ∀ a' : α, (a', b) ∈ E → a' = a := by
    intro a' ha'b
    have h1 : (a, b) ∈ E.filter (fun e => e.2 = b) := Finset.mem_filter.mpr ⟨hab, rfl⟩
    have h2 : (a', b) ∈ E.filter (fun e => e.2 = b) := Finset.mem_filter.mpr ⟨ha'b, rfl⟩
    exact congrArg Prod.fst (Finset.card_le_one.mp (le_of_eq hdeg1) _ h2 _ h1)
  have hE'sub : E.erase (a, b) ⊆ L ×ˢ (R.erase b) := by
    intro e he
    rcases Finset.mem_erase.mp he with ⟨hne, heE⟩
    rcases Finset.mem_product.mp (hT.2.2.1 heE) with ⟨he1, he2⟩
    refine Finset.mem_product.mpr ⟨he1, Finset.mem_erase.mpr ⟨fun h => ?_, he2⟩⟩
    have ha' : e.1 = a := huniq e.1 (by rwa [← h])
    exact hne (Prod.ext ha' h)
  have hcard' : (E.erase (a, b)).card + 1 = L.card + (R.erase b).card := by
    rw [Finset.card_erase_of_mem hab, Finset.card_erase_of_mem hbR]
    have h1 : 1 ≤ E.card := Finset.card_pos.mpr ⟨(a, b), hab⟩
    have h0 := hT.2.2.2.1
    have h2 : 1 ≤ R.card := Finset.card_pos.mpr ⟨b, hbR⟩
    omega
  refine ⟨hT.1, hR'ne, hE'sub, hcard', fun x hx y hy => ?_⟩
  have hsubV : bipVerts L (R.erase b) ⊆ bipVerts L R := by
    intro z hz; rcases Finset.mem_union.mp hz with h1 | h2
    · exact Finset.mem_union_left _ h1
    · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hu))
  have hxne : x ≠ .inr b := by
    intro h; subst h
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h2 with ⟨u, hu, heq⟩
      exact (Finset.mem_erase.mp hu).1 (Sum.inr.inj heq)
  have hyne : y ≠ .inr b := by
    intro h; subst h
    rcases Finset.mem_union.mp hy with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h2 with ⟨u, hu, heq⟩
      exact (Finset.mem_erase.mp hu).1 (Sum.inr.inj heq)
  have hreach := hT.2.2.2.2 x (hsubV hx) y (hsubV hy)
  let proj : Sum α β → Sum α β := fun z => if z = .inr b then .inl a else z
  have hproj : ∀ u v : Sum α β, Relation.ReflTransGen (bipAdj E) u v →
      Relation.ReflTransGen (bipAdj (E.erase (a, b))) (proj u) (proj v) := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail v w _ hvw ih =>
      refine Relation.ReflTransGen.trans ih ?_
      cases v <;> cases w <;> simp only [bipAdj] at hvw
      · by_cases hw : ‹β› = b
        · subst hw
          have hv : ‹α› = a := huniq _ hvw
          subst hv
          simp [proj]
          try exact Relation.ReflTransGen.refl
        · have hne_e : (‹α›, ‹β›) ≠ (a, b) := fun h => hw (congrArg Prod.snd h)
          simp only [proj, show Sum.inr ‹β› ≠ Sum.inr b from fun h => hw (Sum.inr.inj h), ite_false]
          exact Relation.ReflTransGen.single (Finset.mem_erase.mpr ⟨hne_e, hvw⟩)
      · by_cases hv : ‹β› = b
        · subst hv
          have hw : ‹α› = a := huniq _ hvw
          subst hw
          simp [proj]
          try exact Relation.ReflTransGen.refl
        · have hne_e : (‹α›, ‹β›) ≠ (a, b) := fun h => hv (congrArg Prod.snd h)
          simp only [proj, show Sum.inr ‹β› ≠ Sum.inr b from fun h => hv (Sum.inr.inj h), ite_false]
          exact Relation.ReflTransGen.single (Finset.mem_erase.mpr ⟨hne_e, hvw⟩)
  simpa [proj, hxne, hyne] using hproj x y hreach

private lemma bipTree_insertL {α β : Type*} {L : Finset α} {R : Finset β} {E' : Finset (α × β)}
    {a : α} {b : β} (haL : a ∈ L) (hbR : b ∈ R) (hT' : IsBipTree (L.erase a) R E') :
    IsBipTree L R (insert (a, b) E') := by
  have hna : (a, b) ∉ E' := fun h => (Finset.mem_erase.mp (Finset.mem_product.mp (hT'.2.2.1 h)).1).1 rfl
  have hsub : insert (a, b) E' ⊆ L ×ˢ R := by
    intro e he; rcases Finset.mem_insert.mp he with rfl | he'
    · exact Finset.mem_product.mpr ⟨haL, hbR⟩
    · rcases Finset.mem_product.mp (hT'.2.2.1 he') with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase h1, h2⟩
  have hcard : (insert (a, b) E').card + 1 = L.card + R.card := by
    rw [Finset.card_insert_of_notMem hna]
    have := hT'.2.2.2.1
    rw [Finset.card_erase_of_mem haL] at this
    have hL1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨a, haL⟩
    omega
  refine ⟨⟨a, haL⟩, hT'.2.1, hsub, hcard, fun x hx y hy => ?_⟩
  have htoB : ∀ z ∈ bipVerts L R, Relation.ReflTransGen (bipAdj (insert (a, b) E')) z (.inr b) := by
    intro z hz
    by_cases hza : z = .inl a
    · subst hza; exact Relation.ReflTransGen.single (Finset.mem_insert_self _ _)
    · have hz' : z ∈ bipVerts (L.erase a) R := by
        rcases Finset.mem_union.mp hz with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h => hza (congrArg Sum.inl h), hu⟩))
        · exact Finset.mem_union_right _ h2
      exact bipReach_mono (Finset.subset_insert _ _)
        (hT'.2.2.2.2 z hz' (.inr b) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbR)))
  exact Relation.ReflTransGen.trans (htoB x hx) (bipReach_symm (htoB y hy))

private lemma bipTree_insertR {α β : Type*} {L : Finset α} {R : Finset β} {E' : Finset (α × β)}
    {a : α} {b : β} (haL : a ∈ L) (hbR : b ∈ R) (hT' : IsBipTree L (R.erase b) E') :
    IsBipTree L R (insert (a, b) E') := by
  have hnb : (a, b) ∉ E' := fun h => (Finset.mem_erase.mp (Finset.mem_product.mp (hT'.2.2.1 h)).2).1 rfl
  have hsub : insert (a, b) E' ⊆ L ×ˢ R := by
    intro e he; rcases Finset.mem_insert.mp he with rfl | he'
    · exact Finset.mem_product.mpr ⟨haL, hbR⟩
    · rcases Finset.mem_product.mp (hT'.2.2.1 he') with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨h1, Finset.mem_of_mem_erase h2⟩
  have hcard : (insert (a, b) E').card + 1 = L.card + R.card := by
    rw [Finset.card_insert_of_notMem hnb]
    have := hT'.2.2.2.1
    rw [Finset.card_erase_of_mem hbR] at this
    have hR1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨b, hbR⟩
    omega
  refine ⟨hT'.1, ⟨b, hbR⟩, hsub, hcard, fun x hx y hy => ?_⟩
  have htoA : ∀ z ∈ bipVerts L R, Relation.ReflTransGen (bipAdj (insert (a, b) E')) z (.inl a) := by
    intro z hz
    by_cases hzb : z = .inr b
    · subst hzb; exact Relation.ReflTransGen.single (Finset.mem_insert_self _ _)
    · have hz' : z ∈ bipVerts L (R.erase b) := by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Finset.mem_union_left _ h1
        · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h => hzb (congrArg Sum.inr h), hu⟩))
      exact bipReach_mono (Finset.subset_insert _ _)
        (hT'.2.2.2.2 z hz' (.inl a) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ haL)))
  exact Relation.ReflTransGen.trans (htoA x hx) (bipReach_symm (htoA y hy))

private noncomputable def pruferEncode {N t : ℕ} :
    (L : Finset (Fin N)) → (R : Finset (Fin t)) → Finset (Fin N × Fin t) → List (Fin N) × List (Fin t) :=
  fun L R E =>
    if hsz : L.card + R.card ≤ 2 then ([], [])
    else
      let leavesL := L.filter (fun a => degL E a = 1)
      if hL : 2 ≤ L.card ∧ leavesL.Nonempty then
        let a := leavesL.min' hL.2
        let nbrs := E.filter (fun e => e.1 = a)
        if hn : nbrs.Nonempty then
          let b := hn.choose.2
          have _ : (L.erase a).card + R.card < L.card + R.card := by
            have haL : a ∈ L := (Finset.mem_filter.mp (Finset.min'_mem leavesL hL.2)).1
            rw [Finset.card_erase_of_mem haL]; omega
          let res := pruferEncode (L.erase a) R (E.erase (a, b))
          (res.1, b :: res.2)
        else ([], [])
      else
        let leavesR := R.filter (fun b => degR E b = 1)
        if hR : 2 ≤ R.card ∧ leavesR.Nonempty then
          let b := leavesR.min' hR.2
          let nbrs := E.filter (fun e => e.2 = b)
          if hn : nbrs.Nonempty then
            let a := hn.choose.1
            have _ : L.card + (R.erase b).card < L.card + R.card := by
              have hbR : b ∈ R := (Finset.mem_filter.mp (Finset.min'_mem leavesR hR.2)).1
              rw [Finset.card_erase_of_mem hbR]; omega
            let res := pruferEncode L (R.erase b) (E.erase (a, b))
            (a :: res.1, res.2)
          else ([], [])
        else ([], [])
termination_by L R _ => L.card + R.card
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Finset.min'_mem _ _)).1) _
    | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Finset.min'_mem _ _)).1) _
    | exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private noncomputable def pruferDecode {N t : ℕ} :
    (L : Finset (Fin N)) → (R : Finset (Fin t)) → List (Fin N) → List (Fin t) → Finset (Fin N × Fin t) :=
  fun L R sL sR =>
    if hsz : L.card + R.card ≤ 2 then
      if hne : L.Nonempty ∧ R.Nonempty then {(L.min' hne.1, R.min' hne.2)} else ∅
    else
      let freeL := L.filter (fun a => a ∉ sL)
      if hL : 2 ≤ L.card ∧ freeL.Nonempty then
        match sR with
        | [] => ∅
        | b :: sR' =>
          let a := freeL.min' hL.2
          have _ : (L.erase a).card + R.card < L.card + R.card := by
            have haL : a ∈ L := (Finset.mem_filter.mp (Finset.min'_mem freeL hL.2)).1
            rw [Finset.card_erase_of_mem haL]; omega
          insert (a, b) (pruferDecode (L.erase a) R sL sR')
      else
        let freeR := R.filter (fun b => b ∉ sR)
        if hR : 2 ≤ R.card ∧ freeR.Nonempty then
          match sL with
          | [] => ∅
          | a :: sL' =>
            let b := freeR.min' hR.2
            have _ : L.card + (R.erase b).card < L.card + R.card := by
              have hbR : b ∈ R := (Finset.mem_filter.mp (Finset.min'_mem freeR hR.2)).1
              rw [Finset.card_erase_of_mem hbR]; omega
            insert (a, b) (pruferDecode L (R.erase b) sL' sR)
        else ∅
termination_by L R _ _ => L.card + R.card
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Finset.min'_mem _ _)).1) _
    | exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Finset.min'_mem _ _)).1) _
    | exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

private lemma degL_erase_self {α β : Type*} {E : Finset (α × β)} {a : α} {b : β}
    (hab : (a, b) ∈ E) : degL (E.erase (a, b)) a + 1 = degL E a := by
  unfold degL
  have heq : (E.erase (a, b)).filter (fun e => e.1 = a) = (E.filter (fun e => e.1 = a)).erase (a, b) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hab, rfl⟩)

private lemma degR_erase_self {α β : Type*} {E : Finset (α × β)} {a : α} {b : β}
    (hab : (a, b) ∈ E) : degR (E.erase (a, b)) b + 1 = degR E b := by
  unfold degR
  have heq : (E.erase (a, b)).filter (fun e => e.2 = b) = (E.filter (fun e => e.2 = b)).erase (a, b) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hab, rfl⟩)

private lemma degL_singleton {α β : Type*} (a : α) (b : β) : degL {(a, b)} a = 1 := by
  unfold degL
  have hf : ({(a, b)} : Finset (α × β)).filter (fun e => e.1 = a) = {(a, b)} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ rfl⟩⟩
  rw [hf, Finset.card_singleton]

private lemma degR_singleton {α β : Type*} (a : α) (b : β) : degR {(a, b)} b = 1 := by
  unfold degR
  have hf : ({(a, b)} : Finset (α × β)).filter (fun e => e.2 = b) = {(a, b)} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ rfl⟩⟩
  rw [hf, Finset.card_singleton]

private lemma degL_insert_self {α β : Type*} {E : Finset (α × β)} {a : α} {b : β}
    (h : (a, b) ∉ E) : degL (insert (a, b) E) a = degL E a + 1 := by
  unfold degL
  have heq : (insert (a, b) E).filter (fun e => e.1 = a) = insert (a, b) (E.filter (fun e => e.1 = a)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h' => Or.inl h') (fun h' => Or.inr ⟨h', h2⟩),
           fun h1 => h1.elim (fun h' => ⟨Or.inl h', h' ▸ rfl⟩) (fun ⟨h', h2⟩ => ⟨Or.inr h', h2⟩)⟩
  rw [heq, Finset.card_insert_of_notMem (fun hm => h (Finset.mem_filter.mp hm).1)]

private lemma degL_insert_ne {α β : Type*} {E : Finset (α × β)} {a x : α} {b : β}
    (hne : x ≠ a) : degL (insert (a, b) E) x = degL E x := by
  unfold degL; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun heq => hne (by rw [heq] at h2; exact h2.symm)), h2⟩,
         fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩

private lemma degR_insert_self {α β : Type*} {E : Finset (α × β)} {a : α} {b : β}
    (h : (a, b) ∉ E) : degR (insert (a, b) E) b = degR E b + 1 := by
  unfold degR
  have heq : (insert (a, b) E).filter (fun e => e.2 = b) = insert (a, b) (E.filter (fun e => e.2 = b)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h' => Or.inl h') (fun h' => Or.inr ⟨h', h2⟩),
           fun h1 => h1.elim (fun h' => ⟨Or.inl h', h' ▸ rfl⟩) (fun ⟨h', h2⟩ => ⟨Or.inr h', h2⟩)⟩
  rw [heq, Finset.card_insert_of_notMem (fun hm => h (Finset.mem_filter.mp hm).1)]

private lemma degR_insert_ne {α β : Type*} {E : Finset (α × β)} {a : α} {b y : β}
    (hne : y ≠ b) : degR (insert (a, b) E) y = degR E y := by
  unfold degR; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun heq => hne (by rw [heq] at h2; exact h2.symm)), h2⟩,
         fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩

private lemma degL_eq_zero_of_forall {α β : Type*} {E : Finset (α × β)} {a : α}
    (h : ∀ e ∈ E, e.1 ≠ a) : degL E a = 0 := by
  unfold degL; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h

private lemma degR_eq_zero_of_forall {α β : Type*} {E : Finset (α × β)} {b : β}
    (h : ∀ e ∈ E, e.2 ≠ b) : degR E b = 0 := by
  unfold degR; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h

private lemma prufer_encode_spec {N t : ℕ} :
    ∀ (k : ℕ) (L : Finset (Fin N)) (R : Finset (Fin t)) (E : Finset (Fin N × Fin t)),
      L.card + R.card = k → IsBipTree L R E →
      let res := pruferEncode L R E
      res.1.length = R.card - 1 ∧ res.2.length = L.card - 1 ∧
      (∀ a ∈ res.1, a ∈ L) ∧ (∀ b ∈ res.2, b ∈ R) ∧
      (∀ a ∈ L, res.1.count a + 1 = degL E a) ∧
      (∀ b ∈ R, res.2.count b + 1 = degR E b) ∧
      pruferDecode L R res.1 res.2 = E := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro L R E hk hT
    by_cases hsz : L.card + R.card ≤ 2
    · have hL1 : L.card = 1 := by have := Finset.card_pos.mpr hT.1; have := Finset.card_pos.mpr hT.2.1; omega
      have hR1 : R.card = 1 := by have := Finset.card_pos.mpr hT.1; have := Finset.card_pos.mpr hT.2.1; omega
      have hE1 : E.card = 1 := by have := hT.2.2.2.1; omega
      have hL_eq : L = {L.min' hT.1} := (Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.min'_mem _ _,
        fun x hx => Finset.card_le_one.mp (le_of_eq hL1) x hx _ (Finset.min'_mem _ _)⟩)
      have hR_eq : R = {R.min' hT.2.1} := (Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.min'_mem _ _,
        fun x hx => Finset.card_le_one.mp (le_of_eq hR1) x hx _ (Finset.min'_mem _ _)⟩)
      have hE_eq : E = {(L.min' hT.1, R.min' hT.2.1)} := by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
        have he1 : e.1 = L.min' hT.1 := Finset.mem_singleton.mp (hL_eq ▸ (Finset.mem_product.mp (hT.2.2.1 he)).1)
        have he2 : e.2 = R.min' hT.2.1 := Finset.mem_singleton.mp (hR_eq ▸ (Finset.mem_product.mp (hT.2.2.1 he)).2)
        have heq : e = (L.min' hT.1, R.min' hT.2.1) := Prod.ext he1 he2
        rw [heq] at he
        exact Finset.eq_singleton_iff_unique_mem.mpr ⟨he, fun x hx => Finset.card_le_one.mp (le_of_eq hE1) x hx _ he⟩
      have henc : pruferEncode L R E = ([], []) := by rw [pruferEncode]; simp [hsz]
      have hdec : pruferDecode L R [] [] = {(L.min' hT.1, R.min' hT.2.1)} := by
        rw [pruferDecode]; simp [hsz, hT.1, hT.2.1]
      rw [henc]
      refine ⟨by simp [hR1], by simp [hL1], by simp, by simp, fun a ha => ?_, fun b hb => ?_, by rw [hdec]; exact hE_eq.symm⟩
      · have ha' : a = L.min' hT.1 := Finset.mem_singleton.mp (hL_eq ▸ ha)
        subst ha'
        have hd1 : degL E (L.min' hT.1) = 1 := by
          have : degL {(L.min' hT.1, R.min' hT.2.1)} (L.min' hT.1) = 1 := degL_singleton _ _
          exact (congrArg (fun F => degL F (L.min' hT.1)) hE_eq).trans this
        simp [hd1]
      · have hb' : b = R.min' hT.2.1 := Finset.mem_singleton.mp (hR_eq ▸ hb)
        subst hb'
        have hd1 : degR E (R.min' hT.2.1) = 1 := by
          have : degR {(L.min' hT.1, R.min' hT.2.1)} (R.min' hT.2.1) = 1 := degR_singleton _ _
          exact (congrArg (fun F => degR F (R.min' hT.2.1)) hE_eq).trans this
        simp [hd1]
    · let leavesL := L.filter (fun a => degL E a = 1)
      by_cases hL : 2 ≤ L.card ∧ leavesL.Nonempty
      · let a := leavesL.min' hL.2
        have ha_mem : a ∈ leavesL := Finset.min'_mem leavesL hL.2
        have haL : a ∈ L := (Finset.mem_filter.mp ha_mem).1
        have hdeg_a : degL E a = 1 := (Finset.mem_filter.mp ha_mem).2
        let nbrs := E.filter (fun e => e.1 = a)
        have hnbrs_ne : nbrs.Nonempty := Finset.card_pos.mp (by
          have : nbrs.card = degL E a := by unfold degL; congr 1; ext e; simp [nbrs, Finset.mem_filter]
          omega)
        let e0 := hnbrs_ne.choose
        have he0 : e0 ∈ nbrs := hnbrs_ne.choose_spec
        have he0E : e0 ∈ E := (Finset.mem_filter.mp he0).1
        have he01 : e0.1 = a := (Finset.mem_filter.mp he0).2
        let b := e0.2
        have hab : (a, b) ∈ E := by rwa [← he01]
        have hbR : b ∈ R := (Finset.mem_product.mp (hT.2.2.1 hab)).2
        have hT' : IsBipTree (L.erase a) R (E.erase (a, b)) := by convert bipTree_eraseL hT hL.1 haL hab hdeg_a
        have hk' : (L.erase a).card + R.card < k := by rw [Finset.card_erase_of_mem haL]; omega
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih _ hk' (L.erase a) R (E.erase (a, b)) rfl hT'
        set res' := pruferEncode (L.erase a) R (E.erase (a, b))
        have henc : pruferEncode L R E = (res'.1, b :: res'.2) := by
          conv_lhs => rw [pruferEncode]
          rw [dif_neg hsz, dif_pos hL]
          dsimp only [nbrs, e0, b, res', a, leavesL]
          rw [dif_pos hnbrs_ne]
        have hfreeL : L.filter (fun x => x ∉ res'.1) = leavesL := by
          ext x
          simp only [leavesL, Finset.mem_filter]
          constructor
          · rintro ⟨hxL, hnx⟩
            refine ⟨hxL, ?_⟩
            by_cases hxa : x = a
            · rw [hxa]; exact hdeg_a
            · have hx' : x ∈ L.erase a := Finset.mem_erase.mpr ⟨hxa, hxL⟩
              have hc0 : res'.1.count x = 0 := List.count_eq_zero.mpr hnx
              have hd := h5 x hx'
              rw [hc0] at hd
              have hdeq : degL (E.erase (a, b)) x = degL E x := by
                unfold degL; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hxa (h2.symm.trans (congrArg Prod.fst h)), h1⟩, h2⟩⟩
              omega
          · rintro ⟨hxL, hdx⟩
            refine ⟨hxL, ?_⟩
            by_cases hxa : x = a
            · subst hxa; intro hm; exact (Finset.mem_erase.mp (h3 a hm)).1 rfl
            · have hx' : x ∈ L.erase a := Finset.mem_erase.mpr ⟨hxa, hxL⟩
              have hd := h5 x hx'
              have hdeq : degL (E.erase (a, b)) x = degL E x := by
                unfold degL; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hxa (h2.symm.trans (congrArg Prod.fst h)), h1⟩, h2⟩⟩
              have hc0 : res'.1.count x = 0 := by omega
              exact List.count_eq_zero.mp hc0
        have hdec : pruferDecode L R res'.1 (b :: res'.2) = E := by
          conv_lhs => rw [pruferDecode]
          rw [dif_neg hsz]
          have hL' : 2 ≤ L.card ∧ (L.filter (fun x => x ∉ res'.1)).Nonempty := by rw [hfreeL]; exact hL
          rw [dif_pos hL']
          dsimp only
          have hmin_eq : (L.filter (fun x => x ∉ res'.1)).min' hL'.2 = a := by
            congr 1
          rw [hmin_eq, h7, Finset.insert_erase hab]
        rw [henc]
        refine ⟨h1, by simp [h2, Finset.card_erase_of_mem haL]; omega,
          fun x hx => Finset.mem_of_mem_erase (h3 x hx),
          fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hbR; exact h4 y hy',
          fun x hxL => ?_, fun y hyR => ?_, hdec⟩
        · by_cases hxa : x = a
          · subst hxa
            have hnx : a ∉ res'.1 := fun hm => (Finset.mem_erase.mp (h3 a hm)).1 rfl
            rw [List.count_eq_zero.mpr hnx, zero_add, hdeg_a]
          · have hx' : x ∈ L.erase a := Finset.mem_erase.mpr ⟨hxa, hxL⟩
            have hdeq : degL (E.erase (a, b)) x = degL E x := by
              unfold degL; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hxa (by rw [h] at h2; exact h2.symm), h1⟩, h2⟩⟩
            rw [← hdeq]; exact h5 x hx'
        · have hd := h6 y hyR
          by_cases hyb : y = b
          · subst hyb
            have hdeq : degR (E.erase (a, b)) b + 1 = degR E b := by convert degR_erase_self hab
            rw [List.count_cons_self]; omega
          · have hdeq : degR (E.erase (a, b)) y = degR E y := by
              unfold degR; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hyb (by rw [h] at h2; exact h2.symm), h1⟩, h2⟩⟩
            rw [List.count_cons_of_ne (Ne.symm hyb), ← hdeq]; exact hd
      · let leavesR := R.filter (fun b => degR E b = 1)
        have hR : 2 ≤ R.card ∧ leavesR.Nonempty := by
          have hLpos := Finset.card_pos.mpr hT.1
          have hRpos := Finset.card_pos.mpr hT.2.1
          have hsumL := sum_degL hT.2.2.1
          have hsumR := sum_degR hT.2.2.1
          have hEc := hT.2.2.2.1
          have hR2 : 2 ≤ R.card := by
            by_cases hL2 : 2 ≤ L.card
            · have hnoL : ∀ a ∈ L, 2 ≤ degL E a := fun a ha => by
                have h1 := bipTree_degL_pos hT ha
                by_contra hlt; have hd1 : degL E a = 1 := by omega
                exact hL ⟨hL2, ⟨a, Finset.mem_filter.mpr ⟨ha, hd1⟩⟩⟩
              have h2L : 2 * L.card ≤ E.card := by
                calc 2 * L.card = L.sum (fun _ => 2) := by simp; ring
                  _ ≤ L.sum (degL E) := Finset.sum_le_sum hnoL
                  _ = E.card := hsumL
              omega
            · omega
          refine ⟨hR2, ?_⟩
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hnoR : ∀ b ∈ R, 2 ≤ degR E b := fun b hb => by
            have h1 := bipTree_degR_pos hT hb
            by_contra hlt; have hd1 : degR E b = 1 := by omega
            have hm : b ∈ leavesR := Finset.mem_filter.mpr ⟨hb, hd1⟩
            rw [hemp] at hm; exact Finset.notMem_empty _ hm
          have h2R : 2 * R.card ≤ E.card := by
            calc 2 * R.card = R.sum (fun _ => 2) := by simp; ring
              _ ≤ R.sum (degR E) := Finset.sum_le_sum hnoR
              _ = E.card := hsumR
          by_cases hL2 : 2 ≤ L.card
          · have hnoL : ∀ a ∈ L, 2 ≤ degL E a := fun a ha => by
              have h1 := bipTree_degL_pos hT ha
              by_contra hlt; have hd1 : degL E a = 1 := by omega
              exact hL ⟨hL2, ⟨a, Finset.mem_filter.mpr ⟨ha, hd1⟩⟩⟩
            have h2L : 2 * L.card ≤ E.card := by
              calc 2 * L.card = L.sum (fun _ => 2) := by simp; ring
                _ ≤ L.sum (degL E) := Finset.sum_le_sum hnoL
                _ = E.card := hsumL
            omega
          · omega
        let b := leavesR.min' hR.2
        have hb_mem : b ∈ leavesR := Finset.min'_mem leavesR hR.2
        have hbR : b ∈ R := (Finset.mem_filter.mp hb_mem).1
        have hdeg_b : degR E b = 1 := (Finset.mem_filter.mp hb_mem).2
        let nbrs := E.filter (fun e => e.2 = b)
        have hnbrs_ne : nbrs.Nonempty := Finset.card_pos.mp (by
          have : nbrs.card = degR E b := by unfold degR; congr 1; ext e; simp [nbrs, Finset.mem_filter]
          omega)
        let e0 := hnbrs_ne.choose
        have he0 : e0 ∈ nbrs := hnbrs_ne.choose_spec
        have he0E : e0 ∈ E := (Finset.mem_filter.mp he0).1
        have he02 : e0.2 = b := (Finset.mem_filter.mp he0).2
        let a := e0.1
        have hab : (a, b) ∈ E := by rwa [← he02]
        have haL : a ∈ L := (Finset.mem_product.mp (hT.2.2.1 hab)).1
        have hT' : IsBipTree L (R.erase b) (E.erase (a, b)) := by convert bipTree_eraseR hT hR.1 hbR hab hdeg_b
        have hk' : L.card + (R.erase b).card < k := by rw [Finset.card_erase_of_mem hbR]; omega
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih _ hk' L (R.erase b) (E.erase (a, b)) rfl hT'
        set res' := pruferEncode L (R.erase b) (E.erase (a, b))
        have henc : pruferEncode L R E = (a :: res'.1, res'.2) := by
          conv_lhs => rw [pruferEncode]
          rw [dif_neg hsz, dif_neg hL, dif_pos hR]
          dsimp only [nbrs, e0, a, res', b, leavesR]
          rw [dif_pos hnbrs_ne]
        have hfreeL : L.filter (fun x => x ∉ a :: res'.1) = leavesL := by
          ext x
          simp only [leavesL, Finset.mem_filter]
          constructor
          · rintro ⟨hxL, hnx⟩
            have hxa : x ≠ a := fun h => hnx (h ▸ List.mem_cons_self)
            have hnx' : x ∉ res'.1 := fun h => hnx (List.mem_cons_of_mem _ h)
            have hc0 : res'.1.count x = 0 := List.count_eq_zero.mpr hnx'
            have hd := h5 x hxL
            rw [hc0] at hd
            have hdeq : degL (E.erase (a, b)) x = degL E x := by
              unfold degL; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hxa (by rw [h] at h2; exact h2.symm), h1⟩, h2⟩⟩
            exact ⟨hxL, by omega⟩
          · rintro ⟨hxL, hdx⟩
            refine ⟨hxL, ?_⟩
            have hxa : x ≠ a := by
              intro h
              rw [h] at hdx
              have hd := h5 a haL
              have hdeq : degL (E.erase (a, b)) a + 1 = degL E a := by convert degL_erase_self hab
              have hpos' := bipTree_degL_pos hT' haL
              omega
            have hdeq : degL (E.erase (a, b)) x = degL E x := by
              unfold degL; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hxa (by rw [h] at h2; exact h2.symm), h1⟩, h2⟩⟩
            have hd := h5 x hxL
            have hc0 : res'.1.count x = 0 := by omega
            intro hm; rcases List.mem_cons.mp hm with rfl | hm'
            · exact hxa rfl
            · exact List.count_eq_zero.mp hc0 hm'
        have hfreeR : R.filter (fun y => y ∉ res'.2) = leavesR := by
          ext y
          simp only [leavesR, Finset.mem_filter]
          constructor
          · rintro ⟨hyR, hny⟩
            refine ⟨hyR, ?_⟩
            by_cases hyb : y = b
            · rw [hyb]; exact hdeg_b
            · have hy' : y ∈ R.erase b := Finset.mem_erase.mpr ⟨hyb, hyR⟩
              have hc0 : res'.2.count y = 0 := List.count_eq_zero.mpr hny
              have hd := h6 y hy'
              rw [hc0] at hd
              have hdeq : degR (E.erase (a, b)) y = degR E y := by
                unfold degR; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hyb (by rw [h] at h2; exact h2.symm), h1⟩, h2⟩⟩
              omega
          · rintro ⟨hyR, hdy⟩
            refine ⟨hyR, ?_⟩
            by_cases hyb : y = b
            · subst hyb; intro hm; exact (Finset.mem_erase.mp (h4 b hm)).1 rfl
            · have hy' : y ∈ R.erase b := Finset.mem_erase.mpr ⟨hyb, hyR⟩
              have hd := h6 y hy'
              have hdeq : degR (E.erase (a, b)) y = degR E y := by
                unfold degR; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hyb (by rw [h] at h2; exact h2.symm), h1⟩, h2⟩⟩
              have hc0 : res'.2.count y = 0 := by omega
              exact List.count_eq_zero.mp hc0
        have hdec : pruferDecode L R (a :: res'.1) res'.2 = E := by
          conv_lhs => rw [pruferDecode]
          rw [dif_neg hsz]
          have hL' : ¬ (2 ≤ L.card ∧ (L.filter (fun x => x ∉ a :: res'.1)).Nonempty) := by rw [hfreeL]; exact hL
          have hR' : 2 ≤ R.card ∧ (R.filter (fun y => y ∉ res'.2)).Nonempty := by rw [hfreeR]; exact hR
          rw [dif_neg hL', dif_pos hR']
          dsimp only
          have hmin_eq : (R.filter (fun y => y ∉ res'.2)).min' hR'.2 = b := by congr 1
          rw [hmin_eq, h7, Finset.insert_erase hab]
        rw [henc]
        refine ⟨by simp [h1, Finset.card_erase_of_mem hbR]; omega, h2,
          fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact haL; exact h3 x hx',
          fun y hy => Finset.mem_of_mem_erase (h4 y hy),
          fun x hxL => ?_, fun y hyR => ?_, hdec⟩
        · have hd := h5 x hxL
          by_cases hxa : x = a
          · subst hxa
            have hdeq : degL (E.erase (a, b)) a + 1 = degL E a := by convert degL_erase_self hab
            rw [List.count_cons_self]; omega
          · have hdeq : degL (E.erase (a, b)) x = degL E x := by
              unfold degL; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hxa (by rw [h] at h2; exact h2.symm), h1⟩, h2⟩⟩
            rw [List.count_cons_of_ne (Ne.symm hxa), ← hdeq]; exact hd
        · by_cases hyb : y = b
          · subst hyb
            have hny : b ∉ res'.2 := fun hm => (Finset.mem_erase.mp (h4 b hm)).1 rfl
            rw [List.count_eq_zero.mpr hny, zero_add, hdeg_b]
          · have hy' : y ∈ R.erase b := Finset.mem_erase.mpr ⟨hyb, hyR⟩
            have hdeq : degR (E.erase (a, b)) y = degR E y := by
              unfold degR; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hyb (by rw [h] at h2; exact h2.symm), h1⟩, h2⟩⟩
            rw [← hdeq]; exact h6 y hy'

private lemma prufer_decode_spec {N t : ℕ} :
    ∀ (k : ℕ) (L : Finset (Fin N)) (R : Finset (Fin t)) (sL : List (Fin N)) (sR : List (Fin t)),
      L.card + R.card = k → L.Nonempty → R.Nonempty →
      sL.length = R.card - 1 → sR.length = L.card - 1 →
      (∀ a ∈ sL, a ∈ L) → (∀ b ∈ sR, b ∈ R) →
      let E := pruferDecode L R sL sR
      IsBipTree L R E ∧
      (∀ a ∈ L, degL E a = sL.count a + 1) ∧
      (∀ b ∈ R, degR E b = sR.count b + 1) ∧
      pruferEncode L R E = (sL, sR) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro L R sL sR hk hLne hRne hsLlen hsRlen hsLmem hsRmem
    by_cases hsz : L.card + R.card ≤ 2
    · have hL1 : L.card = 1 := by have := Finset.card_pos.mpr hLne; have := Finset.card_pos.mpr hRne; omega
      have hR1 : R.card = 1 := by have := Finset.card_pos.mpr hLne; have := Finset.card_pos.mpr hRne; omega
      have hsL0 : sL = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsR0 : sR = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hsL0; subst hsR0
      have hL_eq : L = {L.min' hLne} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.min'_mem _ _, fun x hx => Finset.card_le_one.mp (le_of_eq hL1) x hx _ (Finset.min'_mem _ _)⟩
      have hR_eq : R = {R.min' hRne} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.min'_mem _ _, fun x hx => Finset.card_le_one.mp (le_of_eq hR1) x hx _ (Finset.min'_mem _ _)⟩
      have hdec : pruferDecode L R [] [] = {(L.min' hLne, R.min' hRne)} := by
        rw [pruferDecode]; simp [hsz, hLne, hRne]
      rw [hdec]
      have hT : IsBipTree L R {(L.min' hLne, R.min' hRne)} := by
        refine ⟨hLne, hRne, ?_, by simp [hL1, hR1], fun x hx y hy => ?_⟩
        · intro e he; rw [Finset.mem_singleton.mp he]
          exact Finset.mem_product.mpr ⟨Finset.min'_mem L hLne, Finset.min'_mem R hRne⟩
        · have hx' : x = .inl (L.min' hLne) ∨ x = .inr (R.min' hRne) := by
            rcases mem_bipVerts_cases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
            · exact Or.inl (congrArg Sum.inl (Finset.mem_singleton.mp (hL_eq ▸ hu)))
            · exact Or.inr (congrArg Sum.inr (Finset.mem_singleton.mp (hR_eq ▸ hu)))
          have hy' : y = .inl (L.min' hLne) ∨ y = .inr (R.min' hRne) := by
            rcases mem_bipVerts_cases hy with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
            · exact Or.inl (congrArg Sum.inl (Finset.mem_singleton.mp (hL_eq ▸ hu)))
            · exact Or.inr (congrArg Sum.inr (Finset.mem_singleton.mp (hR_eq ▸ hu)))
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single (Finset.mem_singleton_self _)
          · exact Relation.ReflTransGen.single (Finset.mem_singleton_self _)
          · exact Relation.ReflTransGen.refl
      refine ⟨hT, fun a ha => ?_, fun b hb => ?_, by rw [pruferEncode]; simp [hsz]⟩
      · have ha' : a = L.min' hLne := Finset.mem_singleton.mp (hL_eq ▸ ha)
        rw [ha', degL_singleton]; simp
      · have hb' : b = R.min' hRne := Finset.mem_singleton.mp (hR_eq ▸ hb)
        rw [hb', degR_singleton]; simp
    · let freeL := L.filter (fun a => a ∉ sL)
      by_cases hL : 2 ≤ L.card ∧ freeL.Nonempty
      · cases sR with
        | nil => simp at hsRlen; omega
        | cons b sR' =>
          let a := freeL.min' hL.2
          have ha_mem : a ∈ freeL := Finset.min'_mem freeL hL.2
          have haL : a ∈ L := (Finset.mem_filter.mp ha_mem).1
          have hna : a ∉ sL := (Finset.mem_filter.mp ha_mem).2
          have hbR : b ∈ R := hsRmem b List.mem_cons_self
          have hL'ne : (L.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haL]; omega)
          have hk' : (L.erase a).card + R.card < k := by rw [Finset.card_erase_of_mem haL]; omega
          have hsL'mem : ∀ x ∈ sL, x ∈ L.erase a := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hna (h ▸ hx), hsLmem x hx⟩
          have hsR'mem : ∀ y ∈ sR', y ∈ R := fun y hy => hsRmem y (List.mem_cons_of_mem _ hy)
          obtain ⟨hT', hdL', hdR', henc'⟩ := ih _ hk' (L.erase a) R sL sR' rfl hL'ne hRne hsLlen
            (by simp at hsRlen; rw [Finset.card_erase_of_mem haL]; omega) hsL'mem hsR'mem
          set E' := pruferDecode (L.erase a) R sL sR'
          have hdec : pruferDecode L R sL (b :: sR') = insert (a, b) E' := by
            conv_lhs => rw [pruferDecode]
            rw [dif_neg hsz, dif_pos hL]
          have hT : IsBipTree L R (insert (a, b) E') := by convert bipTree_insertL haL hbR (by convert hT')
          have hnab : (a, b) ∉ E' := fun h => (Finset.mem_erase.mp (Finset.mem_product.mp (hT'.2.2.1 h)).1).1 rfl
          have hdL : ∀ x ∈ L, degL (insert (a, b) E') x = sL.count x + 1 := by
            intro x hxL
            by_cases hxa : x = a
            · rw [hxa]
              have h1 : degL (insert (a, b) E') a = degL E' a + 1 := by convert degL_insert_self hnab
              have h0 : degL E' a = 0 := degL_eq_zero_of_forall (fun e he =>
                (Finset.mem_erase.mp (Finset.mem_product.mp (hT'.2.2.1 he)).1).1)
              rw [h1, h0, List.count_eq_zero.mpr hna]
            · have h1 : degL (insert (a, b) E') x = degL E' x := by convert degL_insert_ne hxa
              rw [h1]; exact hdL' x (Finset.mem_erase.mpr ⟨hxa, hxL⟩)
          have hdR : ∀ y ∈ R, degR (insert (a, b) E') y = (b :: sR').count y + 1 := by
            intro y hyR
            by_cases hyb : y = b
            · rw [hyb]
              have h1 : degR (insert (a, b) E') b = degR E' b + 1 := by convert degR_insert_self hnab
              rw [h1, hdR' b hbR, List.count_cons_self]
            · have h1 : degR (insert (a, b) E') y = degR E' y := by convert degR_insert_ne hyb
              rw [h1, List.count_cons_of_ne (Ne.symm hyb)]
              exact hdR' y hyR
          have hleavesL : L.filter (fun x => degL (insert (a, b) E') x = 1) = freeL := by
            ext x; simp only [freeL, Finset.mem_filter]
            constructor
            · rintro ⟨hxL, hd1⟩; rw [hdL x hxL] at hd1; exact ⟨hxL, List.count_eq_zero.mp (by omega)⟩
            · rintro ⟨hxL, hnx⟩; exact ⟨hxL, by rw [hdL x hxL, List.count_eq_zero.mpr hnx]⟩
          have henc : pruferEncode L R (insert (a, b) E') = (sL, b :: sR') := by
            have hnbrs : (insert (a, b) E').filter (fun e => e.1 = a) = {(a, b)} := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | he', he1⟩; rfl
                exact absurd he1 (Finset.mem_erase.mp (Finset.mem_product.mp (hT'.2.2.1 he')).1).1
              · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
            have hnbrs_ne : ((insert (a, b) E').filter (fun e => e.1 = a)).Nonempty := ⟨(a, b), by rw [hnbrs]; simp⟩
            have hch' : ∀ (h : ((insert (a, b) E').filter (fun e => e.1 = a)).Nonempty), h.choose.2 = b := fun h => by
              have hm : h.choose ∈ ({(a, b)} : Finset (Fin N × Fin t)) := by rw [← hnbrs]; exact h.choose_spec
              exact congrArg Prod.snd (Finset.mem_singleton.mp hm)
            conv_lhs => rw [pruferEncode]
            rw [dif_neg hsz]
            have hL'' : 2 ≤ L.card ∧ (L.filter (fun x => degL (insert (a, b) E') x = 1)).Nonempty := by rw [hleavesL]; exact hL
            rw [dif_pos hL'']
            dsimp only
            have hmin_eq : (L.filter (fun x => degL (insert (a, b) E') x = 1)).min' hL''.2 = a := by congr 1
            simp only [hmin_eq, hnbrs_ne, dite_true, hch' hnbrs_ne, Finset.erase_insert hnab, henc']
          rw [hdec]
          exact ⟨hT, hdL, hdR, henc⟩
      · let freeR := R.filter (fun b => b ∉ sR)
        have hR : 2 ≤ R.card ∧ freeR.Nonempty := by
          have hLpos := Finset.card_pos.mpr hLne
          have hRpos := Finset.card_pos.mpr hRne
          have hR2 : 2 ≤ R.card := by
            by_cases hL2 : 2 ≤ L.card
            · have hsub : L ⊆ sL.toFinset := by
                intro x hx; by_contra hnx
                exact hL ⟨hL2, ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using hnx⟩⟩⟩
              have hle := le_trans (Finset.card_le_card hsub) (List.toFinset_card_le sL)
              omega
            · omega
          refine ⟨hR2, ?_⟩
          have hltR : sR.toFinset.card < R.card := by
            have h1 := List.toFinset_card_le sR
            by_cases hL2 : 2 ≤ L.card
            · have hsub : L ⊆ sL.toFinset := by
                intro x hx; by_contra hnx
                exact hL ⟨hL2, ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using hnx⟩⟩⟩
              have hle := le_trans (Finset.card_le_card hsub) (List.toFinset_card_le sL)
              omega
            · omega
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : R ⊆ sR.toFinset := by
            intro y hy; by_contra hny
            have hm : y ∈ freeR := Finset.mem_filter.mpr ⟨hy, by simpa using hny⟩
            rw [hemp] at hm; exact Finset.notMem_empty _ hm
          have := Finset.card_le_card hsub; omega
        cases sL with
        | nil => simp at hsLlen; omega
        | cons a sL' =>
          let b := freeR.min' hR.2
          have hb_mem : b ∈ freeR := Finset.min'_mem freeR hR.2
          have hbR : b ∈ R := (Finset.mem_filter.mp hb_mem).1
          have hnb : b ∉ sR := (Finset.mem_filter.mp hb_mem).2
          have haL : a ∈ L := hsLmem a List.mem_cons_self
          have hR'ne : (R.erase b).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbR]; omega)
          have hk' : L.card + (R.erase b).card < k := by rw [Finset.card_erase_of_mem hbR]; omega
          have hsL'mem : ∀ x ∈ sL', x ∈ L := fun x hx => hsLmem x (List.mem_cons_of_mem _ hx)
          have hsR'mem : ∀ y ∈ sR, y ∈ R.erase b := fun y hy =>
            Finset.mem_erase.mpr ⟨fun h => hnb (h ▸ hy), hsRmem y hy⟩
          obtain ⟨hT', hdL', hdR', henc'⟩ := ih _ hk' L (R.erase b) sL' sR rfl hLne hR'ne
            (by simp at hsLlen; rw [Finset.card_erase_of_mem hbR]; omega) hsRlen hsL'mem hsR'mem
          set E' := pruferDecode L (R.erase b) sL' sR
          have hdec : pruferDecode L R (a :: sL') sR = insert (a, b) E' := by
            conv_lhs => rw [pruferDecode]
            rw [dif_neg hsz, dif_neg hL, dif_pos hR]
          have hT : IsBipTree L R (insert (a, b) E') := by convert bipTree_insertR haL hbR (by convert hT')
          have hnab : (a, b) ∉ E' := fun h => (Finset.mem_erase.mp (Finset.mem_product.mp (hT'.2.2.1 h)).2).1 rfl
          have hdL : ∀ x ∈ L, degL (insert (a, b) E') x = (a :: sL').count x + 1 := by
            intro x hxL
            by_cases hxa : x = a
            · rw [hxa]
              have h1 : degL (insert (a, b) E') a = degL E' a + 1 := by convert degL_insert_self hnab
              rw [h1, hdL' a haL, List.count_cons_self]
            · have h1 : degL (insert (a, b) E') x = degL E' x := by convert degL_insert_ne hxa
              rw [h1, List.count_cons_of_ne (Ne.symm hxa)]
              exact hdL' x hxL
          have hdR : ∀ y ∈ R, degR (insert (a, b) E') y = sR.count y + 1 := by
            intro y hyR
            by_cases hyb : y = b
            · rw [hyb]
              have h1 : degR (insert (a, b) E') b = degR E' b + 1 := by convert degR_insert_self hnab
              have h0 : degR E' b = 0 := degR_eq_zero_of_forall (fun e he =>
                (Finset.mem_erase.mp (Finset.mem_product.mp (hT'.2.2.1 he)).2).1)
              rw [h1, h0, List.count_eq_zero.mpr hnb]
            · have h1 : degR (insert (a, b) E') y = degR E' y := by convert degR_insert_ne hyb
              rw [h1]
              exact hdR' y (Finset.mem_erase.mpr ⟨hyb, hyR⟩)
          have hleavesL : L.filter (fun x => degL (insert (a, b) E') x = 1) = freeL := by
            ext x; simp only [freeL, Finset.mem_filter]
            constructor
            · rintro ⟨hxL, hd1⟩; rw [hdL x hxL] at hd1; exact ⟨hxL, List.count_eq_zero.mp (by omega)⟩
            · rintro ⟨hxL, hnx⟩; exact ⟨hxL, by rw [hdL x hxL, List.count_eq_zero.mpr hnx]⟩
          have hleavesR : R.filter (fun y => degR (insert (a, b) E') y = 1) = freeR := by
            ext y; simp only [freeR, Finset.mem_filter]
            constructor
            · rintro ⟨hyR, hd1⟩; rw [hdR y hyR] at hd1; exact ⟨hyR, List.count_eq_zero.mp (by omega)⟩
            · rintro ⟨hyR, hny⟩; exact ⟨hyR, by rw [hdR y hyR, List.count_eq_zero.mpr hny]⟩
          have henc : pruferEncode L R (insert (a, b) E') = (a :: sL', sR) := by
            have hnbrs : (insert (a, b) E').filter (fun e => e.2 = b) = {(a, b)} := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | he', he2⟩; rfl
                exact absurd he2 (Finset.mem_erase.mp (Finset.mem_product.mp (hT'.2.2.1 he')).2).1
              · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
            have hnbrs_ne : ((insert (a, b) E').filter (fun e => e.2 = b)).Nonempty := ⟨(a, b), by rw [hnbrs]; simp⟩
            have hch' : ∀ (h : ((insert (a, b) E').filter (fun e => e.2 = b)).Nonempty), h.choose.1 = a := fun h => by
              have hm : h.choose ∈ ({(a, b)} : Finset (Fin N × Fin t)) := by rw [← hnbrs]; exact h.choose_spec
              exact congrArg Prod.fst (Finset.mem_singleton.mp hm)
            conv_lhs => rw [pruferEncode]
            rw [dif_neg hsz]
            have hL'' : ¬ (2 ≤ L.card ∧ (L.filter (fun x => degL (insert (a, b) E') x = 1)).Nonempty) := by rw [hleavesL]; exact hL
            have hR'' : 2 ≤ R.card ∧ (R.filter (fun y => degR (insert (a, b) E') y = 1)).Nonempty := by rw [hleavesR]; exact hR
            rw [dif_neg hL'', dif_pos hR'']
            dsimp only
            have hmin_eq : (R.filter (fun y => degR (insert (a, b) E') y = 1)).min' hR''.2 = b := by congr 1
            simp only [hmin_eq, hnbrs_ne, dite_true, hch' hnbrs_ne, Finset.erase_insert hnab, henc']
          rw [hdec]
          exact ⟨hT, hdL, hdR, henc⟩

private lemma card_fun_with_counts {t : ℕ} :
    ∀ (m : ℕ) (c : Fin t → ℕ), (∑ b : Fin t, c b) = m →
      (Finset.univ.filter (fun f : Fin m → Fin t =>
        ∀ b : Fin t, (Finset.univ.filter (fun k : Fin m => f k = b)).card = c b)).card *
      (∏ b : Fin t, Nat.factorial (c b)) = Nat.factorial m := by
  intro m
  induction m with
  | zero =>
    intro c hc
    have hc0 : ∀ b : Fin t, c b = 0 := fun b => by
      have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      omega
    have hfilt : Finset.univ.filter (fun f : Fin 0 → Fin t =>
        ∀ b : Fin t, (Finset.univ.filter (fun k : Fin 0 => f k = b)).card = c b) = Finset.univ := by
      ext f; simp [hc0]
    rw [hfilt]
    simp [hc0]
  | succ m ih =>
    intro c hc
    let S := Finset.univ.filter (fun f : Fin (m + 1) → Fin t =>
      ∀ b : Fin t, (Finset.univ.filter (fun k : Fin (m + 1) => f k = b)).card = c b)
    have hpart : S.card = ∑ b0 : Fin t, (S.filter (fun f => f (Fin.last m) = b0)).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (m + 1) → Fin t => f (Fin.last m))
        (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      exact this
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ b0 : Fin t,
        (S.filter (fun f => f (Fin.last m) = b0)).card * (∏ b : Fin t, Nat.factorial (c b)) =
        c b0 * Nat.factorial m := by
      intro b0
      by_cases hb0 : c b0 = 0
      · have hemp : S.filter (fun f => f (Fin.last m) = b0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfS, hflast⟩
          have h1 := (Finset.mem_filter.mp hfS).2 b0
          have hmem : Fin.last m ∈ Finset.univ.filter (fun k : Fin (m + 1) => f k = b0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflast⟩
          have hpos := Finset.card_pos.mpr ⟨Fin.last m, hmem⟩
          omega
        rw [hemp, hb0]; simp
      · let c' : Fin t → ℕ := fun b => if b = b0 then c b - 1 else c b
        have hc'_sum : (∑ b : Fin t, c' b) = m := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)] at hc ⊢
          have h1 : (∑ b ∈ Finset.univ.erase b0, c' b) = ∑ b ∈ Finset.univ.erase b0, c b :=
            Finset.sum_congr rfl (fun b hb => by simp [c', (Finset.mem_erase.mp hb).1])
          rw [h1]; dsimp only [c']; simp; omega
        have hbij : (S.filter (fun f => f (Fin.last m) = b0)).card =
            (Finset.univ.filter (fun g : Fin m → Fin t =>
              ∀ b : Fin t, (Finset.univ.filter (fun k : Fin m => g k = b)).card = c' b)).card := by
          refine Finset.card_bij
            (fun f _ => fun k : Fin m => f k.castSucc)
            (fun f hf => ?_)
            (fun f1 h1 f2 h2 hEq => ?_)
            (fun g hg => ?_)
          · rcases Finset.mem_filter.mp hf with ⟨hfS, hflast⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩
            have hfb := (Finset.mem_filter.mp hfS).2 b
            have hsplit : (Finset.univ.filter (fun k : Fin (m + 1) => f k = b)).card =
                (Finset.univ.filter (fun k : Fin m => f k.castSucc = b)).card +
                (if f (Fin.last m) = b then 1 else 0) := by
              have h1 := Fin.sum_univ_castSucc (fun k : Fin (m + 1) => if f k = b then 1 else 0)
              simpa [Finset.sum_ite] using h1
            rw [hflast] at hsplit
            by_cases hbb0 : b = b0
            · subst hbb0
              rw [if_pos rfl] at hsplit
              have hcb : c' b = c b - 1 := if_pos rfl
              dsimp only; rw [hcb]; omega
            · dsimp only; simp [c', hbb0, Ne.symm hbb0] at hsplit ⊢; omega
          · rcases Finset.mem_filter.mp h1 with ⟨_, h1l⟩
            rcases Finset.mem_filter.mp h2 with ⟨_, h2l⟩
            funext k
            refine Fin.lastCases ?_ (fun k' => congrFun hEq k') k
            exact h1l.trans h2l.symm
          · have hg' := (Finset.mem_filter.mp hg).2
            let f : Fin (m + 1) → Fin t := Fin.lastCases b0 g
            refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩, by simp [f]⟩, ?_⟩
            · have hsplit : (Finset.univ.filter (fun k : Fin (m + 1) => f k = b)).card =
                  (Finset.univ.filter (fun k : Fin m => g k = b)).card + (if b0 = b then 1 else 0) := by
                have h1 := Fin.sum_univ_castSucc (fun k : Fin (m + 1) => if f k = b then 1 else 0)
                simpa [f, Finset.sum_ite] using h1
              rw [hsplit, hg' b]
              by_cases hbb0 : b = b0
              · subst hbb0; simp [c']; omega
              · simp [c', hbb0, Ne.symm hbb0]
            · funext k; simp [f]
        rw [hbij]
        have hprod : (∏ b : Fin t, Nat.factorial (c b)) = c b0 * ∏ b : Fin t, Nat.factorial (c' b) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b0), ← Finset.mul_prod_erase _ _ (Finset.mem_univ b0)]
          have h1 : (∏ b ∈ Finset.univ.erase b0, Nat.factorial (c b)) =
              ∏ b ∈ Finset.univ.erase b0, Nat.factorial (c' b) :=
            Finset.prod_congr rfl (fun b hb => by simp [c', (Finset.mem_erase.mp hb).1])
          rw [h1]
          have hfac : Nat.factorial (c b0) = c b0 * Nat.factorial (c' b0) := by
            dsimp only [c']; simp only [ite_true]
            have : c b0 = (c b0 - 1) + 1 := by omega
            conv_lhs => rw [this]
            rw [Nat.factorial_succ, ← this]
          rw [hfac]; ring
        rw [hprod, ← mul_assoc, mul_comm _ (c b0), mul_assoc, ih c' hc'_sum]
    rw [Finset.sum_congr rfl (fun b0 _ => hterm b0), ← Finset.sum_mul, hc, Nat.factorial_succ]

private lemma cnt_card_get {α : Type*} [DecidableEq α] (n : ℕ) (l : List α) (hl : l.length = n)
    (b : α) : (Finset.univ.filter (fun k : Fin n => l.get ⟨k.val, hl ▸ k.isLt⟩ = b)).card =
      l.count b := by
  subst hl
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.count_ofFn]

private lemma bipTree_count {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) (d : Fin t → ℕ)
    (hd : ∀ b : Fin t, 1 ≤ d b) (hsum : (∑ b : Fin t, d b) = N + t - 1) :
    ((Finset.univ : Finset (Fin N × Fin t)).powerset.filter (fun E =>
      IsBipTree Finset.univ Finset.univ E ∧ ∀ b : Fin t, degR E b = d b)).card *
    (∏ b : Fin t, Nat.factorial (d b - 1)) =
    N ^ (t - 1) * Nat.factorial (N - 1) := by
  let Trees := (Finset.univ : Finset (Fin N × Fin t)).powerset.filter (fun E =>
    IsBipTree Finset.univ Finset.univ E ∧ ∀ b : Fin t, degR E b = d b)
  let SeqL := (Finset.univ : Finset (Fin (t - 1) → Fin N))
  let SeqR := (Finset.univ : Finset (Fin (N - 1) → Fin t)).filter (fun f =>
    ∀ b : Fin t, (Finset.univ.filter (fun k : Fin (N - 1) => f k = b)).card = d b - 1)
  have hLne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hRne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  have hbij : Trees.card = (SeqL ×ˢ SeqR).card := by
    refine Finset.card_bij
      (fun E hE =>
        let res := pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E
        have hT := (Finset.mem_filter.mp hE).2.1
        have hsp := prufer_encode_spec (N + t) Finset.univ Finset.univ E (by simp) hT
        (fun k : Fin (t - 1) => res.1.get ⟨k.val, by rw [hsp.1]; simpa using k.isLt⟩,
         fun k : Fin (N - 1) => res.2.get ⟨k.val, by rw [hsp.2.1]; simpa using k.isLt⟩))
      (fun E hE => ?_)
      (fun E1 h1 E2 h2 hEq => ?_)
      (fun p hp => ?_)
    · rcases Finset.mem_filter.mp hE with ⟨_, hT, hdeg⟩
      have hsp := prufer_encode_spec (N + t) Finset.univ Finset.univ E (by simp) hT
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩⟩
      set res := pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E
      have hlen : res.2.length = N - 1 := by simpa using hsp.2.1
      have hcnt_eq : (Finset.univ.filter (fun k : Fin (N - 1) => res.2.get ⟨k.val, by omega⟩ = b)).card =
          res.2.count b := by
        exact cnt_card_get (N - 1) res.2 hlen b
      rw [hcnt_eq]
      have hrb := hsp.2.2.2.2.2.1 b (Finset.mem_univ b)
      have hdb := hdeg b
      omega
    · rcases Finset.mem_filter.mp h1 with ⟨_, hT1, _⟩
      rcases Finset.mem_filter.mp h2 with ⟨_, hT2, _⟩
      have hsp1 := prufer_encode_spec (N + t) Finset.univ Finset.univ E1 (by simp) hT1
      have hsp2 := prufer_encode_spec (N + t) Finset.univ Finset.univ E2 (by simp) hT2
      have h1lenL : (pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E1).1.length = t - 1 := by
        simpa using hsp1.1
      have h2lenL : (pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E2).1.length = t - 1 := by
        simpa using hsp2.1
      have h1lenR : (pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E1).2.length = N - 1 := by
        simpa using hsp1.2.1
      have h2lenR : (pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E2).2.length = N - 1 := by
        simpa using hsp2.2.1
      have hEq1 : (pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E1).1 =
          (pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E2).1 := by
        apply List.ext_getElem (h1lenL.trans h2lenL.symm)
        intro i hi1 hi2
        have := congrFun (congrArg Prod.fst hEq) ⟨i, by omega⟩
        simpa using this
      have hEq2 : (pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E1).2 =
          (pruferEncode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) E2).2 := by
        apply List.ext_getElem (h1lenR.trans h2lenR.symm)
        intro i hi1 hi2
        have := congrFun (congrArg Prod.snd hEq) ⟨i, by omega⟩
        simpa using this
      rw [← hsp1.2.2.2.2.2.2, ← hsp2.2.2.2.2.2.2, hEq1, hEq2]
    · rcases p with ⟨fL, fR⟩
      rcases Finset.mem_product.mp hp with ⟨_, hfR⟩
      have hfRcnt := (Finset.mem_filter.mp hfR).2
      let sL := List.ofFn fL
      let sR := List.ofFn fR
      have hsp := prufer_decode_spec (N + t) Finset.univ Finset.univ sL sR (by simp) hLne hRne
        (by simp [sL]) (by simp [sR]) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      set E := pruferDecode (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) sL sR
      refine ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hsp.1, fun b => ?_⟩, ?_⟩
      · rw [hsp.2.2.1 b (Finset.mem_univ b)]
        have hcnt : sR.count b = d b - 1 := by
          dsimp only [sR]; rw [List.count_ofFn]; exact hfRcnt b
        have := hd b; omega
      · apply Prod.ext
        · funext k
          have he := congrArg Prod.fst hsp.2.2.2
          have := List.getElem_of_eq he (i := k.val) (by rw [he]; simp [sL])
          simpa [sL] using this
        · funext k
          have he := congrArg Prod.snd hsp.2.2.2
          have := List.getElem_of_eq he (i := k.val) (by rw [he]; simp [sR])
          simpa [sR] using this
  have hc_sum : (∑ b : Fin t, (d b - 1)) = N - 1 := by
    have hadd : (∑ b : Fin t, (d b - 1)) + ∑ _b : Fin t, 1 = ∑ b : Fin t, d b := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _; have := hd b; omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    omega
  rw [hbij, Finset.card_product, mul_assoc, card_fun_with_counts (N - 1) (fun b => d b - 1) hc_sum]
  have hSeqL : SeqL.card = N ^ (t - 1) := by simp [SeqL]
  rw [hSeqL]

private noncomputable def localWheel {n : ℕ} (B : W n) (E : Finset (Fin n × Fin n)) (cB : W n) :
    Finset (W n) :=
  {cB} ∪ B.image (fun i => flipBit i cB) ∪ E.image (fun e => flipBit e.1 (flipBit e.2 cB))

private lemma symmDiff_flipBit_card {n : ℕ} (cB : W n) (i : Fin n) :
    (symmDiff (flipBit i cB) cB).card = 1 := by
  have heq : symmDiff (flipBit i cB) cB = {i} := by
    ext k
    simp only [Finset.mem_symmDiff, mem_flipBit, Finset.mem_singleton]
    by_cases hki : k = i
    · subst hki; by_cases hi : k ∈ cB <;> simp [hi]
    · simp [hki]
  rw [heq]; simp

private lemma symmDiff_flipBit2_card {n : ℕ} (cB : W n) {i j : Fin n} (hne : i ≠ j) :
    (symmDiff (flipBit i (flipBit j cB)) cB).card = 2 := by
  have heq : symmDiff (flipBit i (flipBit j cB)) cB = {i, j} := by
    ext k
    simp only [Finset.mem_symmDiff, mem_flipBit, Finset.mem_insert, Finset.mem_singleton]
    by_cases hki : k = i
    · subst hki; by_cases hi : k ∈ cB <;> simp [hi, hne]
    · by_cases hkj : k = j
      · subst hkj; by_cases hj : k ∈ cB <;> simp [hj, hki]
      · simp [hki, hkj]
  rw [heq, Finset.card_pair hne]

private lemma flipBit2_ne_self {n : ℕ} (u : W n) {i j : Fin n} (hne : i ≠ j) :
    u ≠ flipBit i (flipBit j u) := by
  intro h
  have h1 : i ∈ u ↔ i ∈ flipBit i (flipBit j u) := by rw [← h]
  rw [mem_flipBit, if_pos rfl, mem_flipBit, if_neg hne] at h1
  tauto

private lemma flipBit_pos' {n : ℕ} {i : Fin n} {x : W n} (h : i ∈ x) : flipBit i x = x.erase i := if_pos h

private lemma flipBit_neg' {n : ℕ} {i : Fin n} {x : W n} (h : i ∉ x) : flipBit i x = insert i x := if_neg h

private lemma card_localWheel {n : ℕ} {B : W n} {E : Finset (Fin n × Fin n)}
    (hcyc : IsCycleOn B E) (cB : W n) :
    (localWheel B E cB).card = 2 * B.card + 1 ∧
    (cB ⊆ B → ∀ s ∈ localWheel B E cB, s ⊆ B) ∧
    (∀ i ∈ B, 3 ≤ (edgeLows (localWheel B E cB) i).card) ∧
    (∀ x ∈ localWheel B E cB, ∀ k ∉ B, k ∈ x ↔ k ∈ cB) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by have := hcyc.1; omega)
  obtain ⟨u0, hu0⟩ := hBne
  have hN0 : (B.filter (fun j => gAdj E u0 j)).Nonempty :=
    Finset.card_pos.mp (by rw [hcyc.2.2.1 u0 hu0]; omega)
  obtain ⟨u1, hu1f⟩ := hN0
  rcases Finset.mem_filter.mp hu1f with ⟨hu1, h01⟩
  obtain ⟨hbasic, hinjW, hsurjW, hwr, _, hE_eq⟩ := walk_of_cycle hcyc hu0 hu1 h01
  have hE_card : E.card = B.card := by
    rw [hE_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hEq
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hset : ∀ x y : Fin n, ({(ordPair x y).1, (ordPair x y).2} : Finset (Fin n)) = {x, y} := by
      intro x y; unfold ordPair; split_ifs <;> (ext z; simp <;> tauto)
    have hpair : ({cycWalk B E u0 u1 a, cycWalk B E u0 u1 (a + 1)} : Finset (Fin n)) =
        {cycWalk B E u0 u1 b, cycWalk B E u0 u1 (b + 1)} := by
      rw [← hset, show ordPair (cycWalk B E u0 u1 a) (cycWalk B E u0 u1 (a + 1)) =
        ordPair (cycWalk B E u0 u1 b) (cycWalk B E u0 u1 (b + 1)) from hEq, hset]
    have ha_in : cycWalk B E u0 u1 a ∈ ({cycWalk B E u0 u1 b, cycWalk B E u0 u1 (b + 1)} : Finset (Fin n)) := by
      rw [← hpair]; simp
    rcases Finset.mem_insert.mp ha_in with h1 | h2
    · exact hinjW a b ha' hb' h1
    · have h2' : cycWalk B E u0 u1 a = cycWalk B E u0 u1 (b + 1) := Finset.mem_singleton.mp h2
      have ha1_in : cycWalk B E u0 u1 (a + 1) ∈ ({cycWalk B E u0 u1 b, cycWalk B E u0 u1 (b + 1)} : Finset (Fin n)) := by
        rw [← hpair]; simp
      have hne_a : cycWalk B E u0 u1 (a + 1) ≠ cycWalk B E u0 u1 a :=
        (gAdj_ne (fun e he => (hcyc.2.1 e he).1) (hbasic a).2.1).symm
      have ha1_b : cycWalk B E u0 u1 (a + 1) = cycWalk B E u0 u1 b := by
        rcases Finset.mem_insert.mp ha1_in with h | h
        · exact h
        · exact absurd ((Finset.mem_singleton.mp h).trans h2'.symm) hne_a
      have hmod : ∀ k, k ≤ B.card → cycWalk B E u0 u1 k = cycWalk B E u0 u1 (k % B.card) := by
        intro k hk; by_cases hlt : k < B.card
        · rw [Nat.mod_eq_of_lt hlt]
        · have hke : k = B.card := by omega
          subst hke; rw [Nat.mod_self, hwr]; rfl
      have h1_idx : a = (b + 1) % B.card := hinjW a ((b + 1) % B.card) ha' (Nat.mod_lt _ (by have := hcyc.1; omega))
        (h2'.trans (hmod (b + 1) (by omega)))
      have h2_idx : (a + 1) % B.card = b := hinjW ((a + 1) % B.card) b (Nat.mod_lt _ (by have := hcyc.1; omega)) hb'
        ((hmod (a + 1) (by omega)).symm.trans ha1_b)
      have h3 : (b + 2) % B.card = b := by
        calc (b + 2) % B.card = ((b + 1) % B.card + 1) % B.card := by rw [Nat.mod_add_mod, show b + 1 + 1 = b + 2 from rfl]
          _ = (a + 1) % B.card := by rw [← h1_idx]
          _ = b := h2_idx
      have hB3 := hcyc.1
      by_cases hlt2 : b + 2 < B.card
      · rw [Nat.mod_eq_of_lt hlt2] at h3; omega
      · have hs : b + 2 = B.card + (b + 2 - B.card) := by omega
        rw [hs, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h3; omega
  have hS1_card : (B.image (fun i => flipBit i cB)).card = B.card := by
    refine Finset.card_image_of_injOn (fun i _ j _ hEq => ?_)
    have h1 : symmDiff (flipBit i cB) cB = {i} := by
      ext k; simp only [Finset.mem_symmDiff, mem_flipBit, Finset.mem_singleton]
      by_cases hki : k = i
      · subst hki; by_cases hi : k ∈ cB <;> simp [hi]
      · simp [hki]
    have h2 : symmDiff (flipBit j cB) cB = {j} := by
      ext k; simp only [Finset.mem_symmDiff, mem_flipBit, Finset.mem_singleton]
      by_cases hkj : k = j
      · subst hkj; by_cases hj : k ∈ cB <;> simp [hj]
      · simp [hkj]
    exact Finset.singleton_injective (h1.symm.trans ((congrArg (fun x => symmDiff x cB) hEq).trans h2))
  have hS2_card : (E.image (fun e => flipBit e.1 (flipBit e.2 cB))).card = E.card := by
    refine Finset.card_image_of_injOn (fun e1 h1 e2 h2 hEq => ?_)
    have hlt1 := (hcyc.2.1 e1 h1).1
    have hlt2 := (hcyc.2.1 e2 h2).1
    have hs1 : symmDiff (flipBit e1.1 (flipBit e1.2 cB)) cB = {e1.1, e1.2} := by
      ext k; simp only [Finset.mem_symmDiff, mem_flipBit, Finset.mem_insert, Finset.mem_singleton]
      by_cases hk1 : k = e1.1
      · subst hk1; by_cases h : e1.1 ∈ cB <;> simp [h, ne_of_lt hlt1]
      · by_cases hk2 : k = e1.2
        · subst hk2; by_cases h : e1.2 ∈ cB <;> simp [h, hk1]
        · simp [hk1, hk2]
    have hs2 : symmDiff (flipBit e2.1 (flipBit e2.2 cB)) cB = {e2.1, e2.2} := by
      ext k; simp only [Finset.mem_symmDiff, mem_flipBit, Finset.mem_insert, Finset.mem_singleton]
      by_cases hk1 : k = e2.1
      · subst hk1; by_cases h : e2.1 ∈ cB <;> simp [h, ne_of_lt hlt2]
      · by_cases hk2 : k = e2.2
        · subst hk2; by_cases h : e2.2 ∈ cB <;> simp [h, hk1]
        · simp [hk1, hk2]
    have hpeq : ({e1.1, e1.2} : Finset (Fin n)) = {e2.1, e2.2} :=
      hs1.symm.trans ((congrArg (fun x => symmDiff x cB) hEq).trans hs2)
    have hm1 : e1.1 ∈ ({e2.1, e2.2} : Finset (Fin n)) := hpeq ▸ Finset.mem_insert_self _ _
    have hm2 : e1.2 ∈ ({e2.1, e2.2} : Finset (Fin n)) := hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm1 with h11 | h12 <;> rcases Finset.mem_insert.mp hm2 with h21 | h22
    · exact absurd (h11.trans h21.symm) (ne_of_lt hlt1)
    · exact Prod.ext h11 (Finset.mem_singleton.mp h22)
    · have := Finset.mem_singleton.mp h12
      exact absurd (lt_trans hlt1 (h21.symm ▸ (this ▸ hlt2))) (lt_irrefl _)
    · exact absurd ((Finset.mem_singleton.mp h12).trans (Finset.mem_singleton.mp h22).symm) (ne_of_lt hlt1)
  have hd01 : Disjoint ({cB} : Finset (W n)) (B.image (fun i => flipBit i cB)) := by
    rw [Finset.disjoint_left]; intro x h0 h1
    rw [Finset.mem_singleton.mp h0] at h1
    rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
    exact flipBit_ne i cB hi
  have hd01_2 : Disjoint ({cB} ∪ B.image (fun i => flipBit i cB))
      (E.image (fun e => flipBit e.1 (flipBit e.2 cB))) := by
    rw [Finset.disjoint_left]; intro x h01 h2
    rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
    have hc2 := symmDiff_flipBit2_card cB (ne_of_lt (hcyc.2.1 e he).1)
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rw [Finset.mem_singleton.mp h0] at hc2; simp at hc2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
      rw [← hi, symmDiff_flipBit_card] at hc2; omega
  have hcard : (localWheel B E cB).card = 2 * B.card + 1 := by
    unfold localWheel
    rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01,
      hS1_card, hS2_card, hE_card]
    rw [Finset.card_singleton]; ring
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro hcB s hs k hk
    unfold localWheel at hs
    rcases Finset.mem_union.mp hs with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact hcB (Finset.mem_singleton.mp h0 ▸ hk)
      · rcases Finset.mem_image.mp h1 with ⟨i, hiB, rfl⟩
        rw [mem_flipBit] at hk; split_ifs at hk with hki
        · exact hki ▸ hiB
        · exact hcB hk
    · rcases Finset.mem_image.mp h2 with ⟨e, heE, rfl⟩
      rw [mem_flipBit] at hk; split_ifs at hk with hk1
      · exact hk1 ▸ (hcyc.2.1 e heE).2.1
      · rw [mem_flipBit] at hk; split_ifs at hk with hk2
        · exact hk2 ▸ (hcyc.2.1 e heE).2.2
        · exact hcB hk
  · intro i hiB
    let N := B.filter (fun j => gAdj E i j)
    have hN2 : N.card = 2 := hcyc.2.2.1 i hiB
    obtain ⟨j1, j2, hne12, hNeq⟩ := Finset.card_eq_two.mp hN2
    have hj1 : j1 ∈ B ∧ gAdj E i j1 :=
      Finset.mem_filter.mp (show j1 ∈ N by rw [hNeq]; exact Finset.mem_insert_self _ _)
    have hj2 : j2 ∈ B ∧ gAdj E i j2 :=
      Finset.mem_filter.mp (show j2 ∈ N by rw [hNeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne_i1 : i ≠ j1 := gAdj_ne (fun e he => (hcyc.2.1 e he).1) hj1.2
    have hne_i2 : i ≠ j2 := gAdj_ne (fun e he => (hcyc.2.1 e he).1) hj2.2
    let lowOf : W n → W n := fun x => if i ∈ x then flipBit i x else x
    have hlow_edge : ∀ x : W n, x ∈ localWheel B E cB → flipBit i x ∈ localWheel B E cB →
        lowOf x ∈ edgeLows (localWheel B E cB) i := by
      intro x hx hfx
      dsimp only [lowOf]; split_ifs with hi
      · refine Finset.mem_filter.mpr ⟨hfx, ?_, ?_⟩
        · simp [flipBit, hi]
        · have : insert i (flipBit i x) = x := by simp [flipBit, hi, Finset.insert_erase hi]
          rwa [this]
      · refine Finset.mem_filter.mpr ⟨hx, hi, ?_⟩
        have : insert i x = flipBit i x := by simp [flipBit, hi]
        rwa [this]
    have hpair_mem : ∀ j, j ∈ B → gAdj E i j → flipBit i (flipBit j cB) ∈ localWheel B E cB := by
      intro j hjB hij
      have hne := gAdj_ne (fun e he => (hcyc.2.1 e he).1) hij
      have hop := (gAdj_ordPair (fun e he => (hcyc.2.1 e he).1) hne).mpr hij
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ordPair i j, hop, ?_⟩)
      unfold ordPair; split_ifs
      · rfl
      · exact flipBit_comm j i cB
    have hm0 : lowOf cB ∈ edgeLows (localWheel B E cB) i :=
      hlow_edge cB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiB)))
    have hm1 : lowOf (flipBit j1 cB) ∈ edgeLows (localWheel B E cB) i :=
      hlow_edge (flipBit j1 cB)
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj1.1)))
        (hpair_mem j1 hj1.1 hj1.2)
    have hm2 : lowOf (flipBit j2 cB) ∈ edgeLows (localWheel B E cB) i :=
      hlow_edge (flipBit j2 cB)
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj2.1)))
        (hpair_mem j2 hj2.1 hj2.2)
    have hdiff_k : ∀ x k, k ≠ i → (k ∈ lowOf x ↔ k ∈ x) := by
      intro x k hki; dsimp only [lowOf]; split_ifs <;> simp [mem_flipBit, hki]
    have hd01' : lowOf cB ≠ lowOf (flipBit j1 cB) := by
      intro h; have := congrArg (fun z => j1 ∈ z) h
      rw [hdiff_k _ j1 hne_i1.symm, hdiff_k _ j1 hne_i1.symm, mem_flipBit] at this
      by_cases hj : j1 ∈ cB <;> simp [hj] at this
    have hd02' : lowOf cB ≠ lowOf (flipBit j2 cB) := by
      intro h; have := congrArg (fun z => j2 ∈ z) h
      rw [hdiff_k _ j2 hne_i2.symm, hdiff_k _ j2 hne_i2.symm, mem_flipBit] at this
      by_cases hj : j2 ∈ cB <;> simp [hj] at this
    have hd12' : lowOf (flipBit j1 cB) ≠ lowOf (flipBit j2 cB) := by
      intro h; have := congrArg (fun z => j1 ∈ z) h
      rw [hdiff_k _ j1 hne_i1.symm, hdiff_k _ j1 hne_i1.symm, mem_flipBit, mem_flipBit] at this
      by_cases hj : j1 ∈ cB <;> simp [hj, hne12] at this
    have hsub : ({lowOf cB, lowOf (flipBit j1 cB), lowOf (flipBit j2 cB)} : Finset (W n)) ⊆
        edgeLows (localWheel B E cB) i := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | h1
      · exact hm0
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact hm1
        · rw [Finset.mem_singleton.mp h2]; exact hm2
    have hc3 : ({lowOf cB, lowOf (flipBit j1 cB), lowOf (flipBit j2 cB)} : Finset (W n)).card = 3 := by
      simp [hd01', hd02', hd12']
    exact hc3 ▸ Finset.card_le_card hsub
  · intro x hx k hkB
    unfold localWheel at hx
    rcases Finset.mem_union.mp hx with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · rw [Finset.mem_singleton.mp h0]
      · rcases Finset.mem_image.mp h1 with ⟨i, hiB, rfl⟩
        rw [mem_flipBit]; simp [show k ≠ i from fun h => hkB (h ▸ hiB)]
    · rcases Finset.mem_image.mp h2 with ⟨e, heE, rfl⟩
      rw [mem_flipBit, mem_flipBit]
      simp [mem_flipBit, show k ≠ e.1 from fun h => hkB (h ▸ (hcyc.2.1 e heE).2.1),
            show k ≠ e.2 from fun h => hkB (h ▸ (hcyc.2.1 e heE).2.2)]

private noncomputable def sqGraph {n : ℕ} (A : Finset (W n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ sqAdj A e.1 e.2)

private lemma sqGraph_gAdj {n : ℕ} (A : Finset (W n)) (i j : Fin n) :
    gAdj (sqGraph A) i j ↔ sqAdj A i j := by
  unfold gAdj sqGraph
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact sqAdj_symm A h
  · intro h
    rcases lt_or_gt_of_ne h.1 with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hgt, sqAdj_symm A h⟩

private noncomputable def eSet {n : ℕ} (A : Finset (W n)) (i : Fin n) : Finset (W n) :=
  A.filter (fun x => flipBit i x ∈ A)

private lemma card_eSet {n : ℕ} (A : Finset (W n)) (i : Fin n) :
    (eSet A i).card = 2 * (edgeLows A i).card := by
  let L := edgeLows A i
  let H := L.image (fun u => insert i u)
  have hd : Disjoint L H := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_image.mp h2 with ⟨v, _, rfl⟩
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_insert_self i v)
  have hu : L ∪ H = eSet A i := by
    ext x
    simp only [Finset.mem_union, L, H, edgeLows, eSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro (⟨hxA, hni, hiA⟩ | ⟨u, ⟨huA, hni, hiA⟩, rfl⟩)
      · exact ⟨hxA, by simp [flipBit, hni, hiA]⟩
      · exact ⟨hiA, by simp [flipBit, Finset.erase_insert hni, huA]⟩
    · rintro ⟨hxA, hfxA⟩
      by_cases hxi : i ∈ x
      · right
        refine ⟨x.erase i, ⟨by simpa [flipBit, hxi] using hfxA, Finset.notMem_erase i x,
          by rwa [Finset.insert_erase hxi]⟩, Finset.insert_erase hxi⟩
      · left
        exact ⟨hxA, hxi, by simpa [flipBit, hxi] using hfxA⟩
  have hHcard : H.card = L.card := by
    refine Finset.card_image_of_injOn (fun a ha b hb hEq => ?_)
    have := congrArg (fun z => z.erase i) hEq
    rwa [Finset.erase_insert (Finset.mem_filter.mp ha).2.1,
         Finset.erase_insert (Finset.mem_filter.mp hb).2.1] at this
  rw [← hu, Finset.card_union_of_disjoint hd, hHcard]; ring

private noncomputable def sq4 {n : ℕ} (A : Finset (W n)) (i j : Fin n) : Finset (W n) :=
  A.filter (fun x => flipBit i x ∈ A ∧ flipBit j x ∈ A ∧ flipBit i (flipBit j x) ∈ A)

private lemma sq4_props {n : ℕ} (A : Finset (W n)) {i j : Fin n} (hsq : sqAdj A i j) :
    ∃ u : W n, u ∈ A ∧
      sq4 A i j = {u, flipBit i u, flipBit j u, flipBit i (flipBit j u)} ∧
      (sq4 A i j).card = 4 ∧
      sq4 A i j ⊆ eSet A i ∧ sq4 A i j ⊆ eSet A j ∧
      (∀ x ∈ sq4 A i j, flipBit i x ∈ sq4 A i j ∧ flipBit j x ∈ sq4 A i j) := by
  have hne : i ≠ j := hsq.1
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsq.2
  have hu_mem : u ∈ edgeLows (edgeLows A i) j := hu_eq.symm ▸ Finset.mem_singleton_self u
  rcases Finset.mem_filter.mp hu_mem with ⟨hu1, hnj, hj1⟩
  rcases Finset.mem_filter.mp hu1 with ⟨huA, hni, hiA⟩
  rcases Finset.mem_filter.mp hj1 with ⟨hjA, _, hijA⟩
  have hfi : flipBit i u = insert i u := by simp [flipBit, hni]
  have hfj : flipBit j u = insert j u := by simp [flipBit, hnj]
  have hfij : flipBit i (flipBit j u) = insert i (insert j u) := by
    rw [hfj]; simp [flipBit, hni, hne]
  have hsq_eq : sq4 A i j = {u, flipBit i u, flipBit j u, flipBit i (flipBit j u)} := by
    ext x
    simp only [sq4, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxA, hxi, hxj, hxij⟩
      let x0 := (x.erase i).erase j
      have hx0_mem : x0 ∈ edgeLows (edgeLows A i) j := by
        have h1 : x.erase i ∈ A := by
          by_cases hi : i ∈ x
          · simpa [flipBit, hi] using hxi
          · rwa [Finset.erase_eq_of_notMem hi]
        have h2 : insert i (x.erase i) ∈ A := by
          by_cases hi : i ∈ x
          · rwa [Finset.insert_erase hi]
          · rw [Finset.erase_eq_of_notMem hi]; simpa [flipBit, hi] using hxi
        have hfl_er : ∀ (k : Fin n) (z : W n), k ∈ z → z.erase k = flipBit k z := fun k z hk => by simp [flipBit, hk]
        have hfl_in : ∀ (k : Fin n) (z : W n), k ∉ z → insert k z = flipBit k z := fun k z hk => by simp [flipBit, hk]
        have h3 : (flipBit j x).erase i ∈ A := by
          by_cases hi : i ∈ flipBit j x
          · rw [hfl_er i _ hi]; exact hxij
          · rwa [Finset.erase_eq_of_notMem hi]
        have h4 : insert i ((flipBit j x).erase i) ∈ A := by
          by_cases hi : i ∈ flipBit j x
          · rwa [Finset.insert_erase hi]
          · rw [Finset.erase_eq_of_notMem hi, hfl_in i _ hi]; exact hxij
        have h3' : (flipBit j x).erase i = flipBit j (x.erase i) := by
          ext k; simp only [Finset.mem_erase, mem_flipBit]
          by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hne, hne.symm]
        have h4' : insert i ((flipBit j x).erase i) = flipBit j (insert i (x.erase i)) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_erase, mem_flipBit]
          by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hne, hne.symm]
        rw [h3'] at h3; rw [h4'] at h4
        have hx0A : x0 ∈ A := by
          dsimp only [x0]
          by_cases hj : j ∈ x.erase i
          · rw [hfl_er j _ hj]; exact h3
          · rwa [Finset.erase_eq_of_notMem hj]
        have hx0iA : insert i x0 ∈ A := by
          dsimp only [x0]
          have hcomm : insert i ((x.erase i).erase j) = (insert i (x.erase i)).erase j := by
            ext k; simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hne, hne.symm]
          rw [hcomm]
          by_cases hj : j ∈ insert i (x.erase i)
          · rw [hfl_er j _ hj]; exact h4
          · rwa [Finset.erase_eq_of_notMem hj]
        have hx0jA : insert j x0 ∈ A := by
          dsimp only [x0]
          by_cases hj : j ∈ x.erase i
          · rwa [Finset.insert_erase hj]
          · rw [Finset.erase_eq_of_notMem hj, hfl_in j _ hj]; exact h3
        have hx0ijA : insert i (insert j x0) ∈ A := by
          dsimp only [x0]
          have hcomm : insert i (insert j ((x.erase i).erase j)) = insert j ((insert i (x.erase i)).erase j) := by
            ext k; simp only [Finset.mem_insert, Finset.mem_erase]
            by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hne, hne.symm]
          rw [hcomm]
          by_cases hj : j ∈ insert i (x.erase i)
          · rwa [Finset.insert_erase hj]
          · rw [Finset.erase_eq_of_notMem hj, hfl_in j _ hj]; exact h4
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx0A, ?_, hx0iA⟩, Finset.notMem_erase j _,
          Finset.mem_filter.mpr ⟨hx0jA, ?_, hx0ijA⟩⟩
        · intro h; exact Finset.notMem_erase i x (Finset.mem_of_mem_erase h)
        · intro h; exact Finset.notMem_erase i x (Finset.mem_of_mem_erase ((Finset.mem_insert.mp h).resolve_left hne))
      have hx0_u : x0 = u := Finset.mem_singleton.mp (hu_eq ▸ hx0_mem)
      by_cases hi : i ∈ x <;> by_cases hj : j ∈ x
      · right; right; right
        rw [hfij, ← hx0_u]; ext k
        simp only [x0, Finset.mem_insert, Finset.mem_erase]
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hi, hj, hne, hne.symm]
      · right; left
        rw [hfi, ← hx0_u]; ext k
        simp only [x0, Finset.mem_insert, Finset.mem_erase]
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hi, hj, hne, hne.symm]
      · right; right; left
        rw [hfj, ← hx0_u]; ext k
        simp only [x0, Finset.mem_insert, Finset.mem_erase]
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hi, hj, hne, hne.symm]
      · left
        rw [← hx0_u]; ext k
        simp only [x0, Finset.mem_erase]
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hi, hj]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨huA, hfi ▸ hiA, hfj ▸ hjA, hfij ▸ hijA⟩
      · exact ⟨hfi ▸ hiA, by rw [flipBit_invol]; exact huA,
          by rw [flipBit_comm]; exact hfij ▸ hijA,
          by rw [flipBit_comm, flipBit_invol]; exact hfj ▸ hjA⟩
      · exact ⟨hfj ▸ hjA, hfij ▸ hijA, by rw [flipBit_invol]; exact huA,
          by rw [flipBit_invol]; exact hfi ▸ hiA⟩
      · exact ⟨hfij ▸ hijA, by rw [flipBit_invol]; exact hfj ▸ hjA,
          by rw [flipBit_comm, flipBit_invol]; exact hfi ▸ hiA,
          by rw [flipBit_comm, flipBit_invol, flipBit_invol]; exact huA⟩
  have hcard4 : (sq4 A i j).card = 4 := by
    rw [hsq_eq]
    have h1 : u ≠ flipBit i u := (flipBit_ne i u).symm
    have h2 : u ≠ flipBit j u := (flipBit_ne j u).symm
    have h3 : u ≠ flipBit i (flipBit j u) := flipBit2_ne_self u hne
    have h4 : flipBit i u ≠ flipBit j u := fun h => by
      have := congrArg (fun z => i ∈ z) h; rw [mem_flipBit, mem_flipBit] at this; simp [hni, hne] at this
    have h5 : flipBit i u ≠ flipBit i (flipBit j u) := fun h => by
      have := congrArg (flipBit i) h; rw [flipBit_invol, flipBit_invol] at this; exact h2 this
    have h6 : flipBit j u ≠ flipBit i (flipBit j u) := (flipBit_ne i (flipBit j u)).symm
    simp [h1, h2, h3, h4, h5, h6]
  refine ⟨u, huA, hsq_eq, hcard4,
    fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩,
    fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.2.1⟩,
    fun x hx => ?_⟩
  rcases Finset.mem_filter.mp hx with ⟨hxA, hxi, hxj, hxij⟩
  exact ⟨Finset.mem_filter.mpr ⟨hxi, by rwa [flipBit_invol], by rwa [flipBit_comm],
      by rw [flipBit_comm, flipBit_invol]; exact hxj⟩,
    Finset.mem_filter.mpr ⟨hxj, hxij, by rwa [flipBit_invol], by rwa [flipBit_invol]⟩⟩

private noncomputable def midEdge {n : ℕ} (A : Finset (W n)) (i : Fin n) : Finset (W n) :=
  (eSet A i).filter (fun x => ∀ j : Fin n, sqAdj A i j → x ∈ sq4 A i j)

private lemma midEdge_props {n : ℕ} (A : Finset (W n)) (hw : IsWheelSupport A) (i : Fin n) :
    ∃ x : W n, x ∈ A ∧ midEdge A i = {x, flipBit i x} ∧
      (∀ j : Fin n, sqAdj A i j → midEdge A i ⊆ sq4 A i j) := by
  obtain ⟨h3, _, hdeg2⟩ := wheel_eq_stats A hw
  obtain ⟨j1, j2, hne12, hNeq⟩ := Finset.card_eq_two.mp (hdeg2 i)
  have hj1 : sqAdj A i j1 := (Finset.mem_filter.mp (hNeq ▸ Finset.mem_insert_self _ _)).2
  have hj2 : sqAdj A i j2 := (Finset.mem_filter.mp (hNeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  obtain ⟨u1, _, hsq1_eq, hsq1_c, hsq1_sub, _, hsq1_cl⟩ := sq4_props A hj1
  obtain ⟨u2, _, hsq2_eq, hsq2_c, hsq2_sub, _, hsq2_cl⟩ := sq4_props A hj2
  have hmid_eq : midEdge A i = sq4 A i j1 ∩ sq4 A i j2 := by
    ext x; simp only [midEdge, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨_, hall⟩; exact ⟨hall j1 hj1, hall j2 hj2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hsq1_sub h1, fun j hj => ?_⟩
      have hjN : j ∈ ({j1, j2} : Finset (Fin n)) := hNeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rcases Finset.mem_insert.mp hjN with rfl | hj'
      · exact h1
      · rw [Finset.mem_singleton.mp hj']; exact h2
  have hne_sq : sq4 A i j1 ≠ sq4 A i j2 := by
    intro heq
    have hu2_in : u2 ∈ sq4 A i j1 := heq ▸ (hsq2_eq.symm ▸ Finset.mem_insert_self _ _)
    have hfj2_in : flipBit j2 u2 ∈ sq4 A i j1 :=
      heq ▸ (hsq2_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hconst : ∀ x ∈ sq4 A i j1, j2 ∈ x ↔ j2 ∈ u1 := by
      intro x hx; rw [hsq1_eq] at hx
      have hne_j2i : j2 ≠ i := hj2.1.symm
      rcases Finset.mem_insert.mp hx with rfl | h1
      · rfl
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · simp [mem_flipBit, hne_j2i]
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · simp [mem_flipBit, hne12.symm]
          · rw [Finset.mem_singleton.mp h3]; simp [mem_flipBit, hne_j2i, hne12.symm]
    have h1 := (hconst u2 hu2_in).trans (hconst (flipBit j2 u2) hfj2_in).symm
    rw [mem_flipBit] at h1; by_cases hj : j2 ∈ u2 <;> simp [hj] at h1
  have hcard_ge2 : 2 ≤ (midEdge A i).card := by
    have hun : (sq4 A i j1 ∪ sq4 A i j2).card ≤ (eSet A i).card :=
      Finset.card_le_card (Finset.union_subset hsq1_sub hsq2_sub)
    have he6 : (eSet A i).card = 6 := by rw [card_eSet, h3 i]
    have hinc := Finset.card_union_add_card_inter (sq4 A i j1) (sq4 A i j2)
    rw [hmid_eq]; omega
  have hcard_lt4 : (midEdge A i).card < 4 := by
    by_contra hge; push Not at hge
    have hsub1 : sq4 A i j1 ∩ sq4 A i j2 ⊆ sq4 A i j1 := Finset.inter_subset_left
    have hsub2 : sq4 A i j1 ∩ sq4 A i j2 ⊆ sq4 A i j2 := Finset.inter_subset_right
    rw [hmid_eq] at hge
    have eq1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have eq2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hne_sq (eq1.symm.trans eq2)
  have hmid_cl : ∀ x ∈ midEdge A i, flipBit i x ∈ midEdge A i := by
    intro x hx; rw [hmid_eq] at hx ⊢
    exact Finset.mem_inter.mpr ⟨(hsq1_cl x (Finset.mem_inter.mp hx).1).1, (hsq2_cl x (Finset.mem_inter.mp hx).2).1⟩
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (midEdge A i).card)
  have hfx0 : flipBit i x0 ∈ midEdge A i := hmid_cl x0 hx0
  have hpair_sub : ({x0, flipBit i x0} : Finset (W n)) ⊆ midEdge A i := by
    intro y hy; rcases Finset.mem_insert.mp hy with rfl | h1
    · exact hx0
    · rw [Finset.mem_singleton.mp h1]; exact hfx0
  have hpair_eq : midEdge A i = {x0, flipBit i x0} := by
    by_contra hne_eq
    have hex : ∃ y ∈ midEdge A i, y ∉ ({x0, flipBit i x0} : Finset (W n)) := by
      by_contra hall; push Not at hall
      exact hne_eq (Finset.Subset.antisymm hall hpair_sub)
    obtain ⟨y, hy, hny⟩ := hex
    have hfy : flipBit i y ∈ midEdge A i := hmid_cl y hy
    have hnfy : flipBit i y ∉ ({x0, flipBit i x0} : Finset (W n)) := by
      intro hm; rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hny (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by rw [← h1, flipBit_invol])))
      · exact hny (Finset.mem_insert_self _ _ |> fun h => by
          have := congrArg (flipBit i) (Finset.mem_singleton.mp h2); rw [flipBit_invol, flipBit_invol] at this; rwa [this])
    have hsub4 : ({x0, flipBit i x0, y, flipBit i y} : Finset (W n)) ⊆ midEdge A i := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | h1
      · exact hx0
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact hfx0
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact hy
          · rw [Finset.mem_singleton.mp h3]; exact hfy
    have hne1 : x0 ≠ flipBit i x0 := (flipBit_ne i x0).symm
    have hne2 : y ≠ flipBit i y := (flipBit_ne i y).symm
    have hy1 : y ≠ x0 := fun h => hny (Finset.mem_insert.mpr (Or.inl h))
    have hy2 : y ≠ flipBit i x0 := fun h => hny (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    have hfy1 : flipBit i y ≠ x0 := fun h => hnfy (Finset.mem_insert.mpr (Or.inl h))
    have hfy2 : flipBit i y ≠ flipBit i x0 := fun h => hnfy (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    have hc4 : ({x0, flipBit i x0, y, flipBit i y} : Finset (W n)).card = 4 := by
      simp [hne1, hne2, hy1.symm, hy2.symm, hfy1.symm, hfy2.symm]
    have := Finset.card_le_card hsub4
    omega
  exact ⟨x0, (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).1, hpair_eq,
    fun j hj x hx => (Finset.mem_filter.mp hx).2 j hj⟩

private lemma midEdge_inter_unique {n : ℕ} (A : Finset (W n)) (hw : IsWheelSupport A)
    {i j : Fin n} (hsq : sqAdj A i j) :
    ∃! c : W n, c ∈ midEdge A i ∧ c ∈ midEdge A j := by
  obtain ⟨xi, _, hmi, hsi⟩ := midEdge_props A hw i
  obtain ⟨xj, _, hmj, hsj⟩ := midEdge_props A hw j
  obtain ⟨u, _, hsq_eq, _, _, _, _⟩ := sq4_props A hsq
  have hsubi : ({xi, flipBit i xi} : Finset (W n)) ⊆ {u, flipBit i u, flipBit j u, flipBit i (flipBit j u)} := by
    rw [← hmi, ← hsq_eq]; exact hsi j hsq
  have hsubj : ({xj, flipBit j xj} : Finset (W n)) ⊆ {u, flipBit i u, flipBit j u, flipBit i (flipBit j u)} := by
    rw [← hmj, ← hsq_eq]
    have hsq_symm : sq4 A j i = sq4 A i j := by
      ext x; simp only [sq4, Finset.mem_filter, flipBit_comm j i x]; tauto
    rw [← hsq_symm]; exact hsj i (sqAdj_symm A hsq)
  have hxi_in : xi ∈ ({u, flipBit i u, flipBit j u, flipBit i (flipBit j u)} : Finset (W n)) :=
    hsubi (Finset.mem_insert_self _ _)
  have hxj_in : xj ∈ ({u, flipBit i u, flipBit j u, flipBit i (flipBit j u)} : Finset (W n)) :=
    hsubj (Finset.mem_insert_self _ _)
  have hmi_cases : midEdge A i = {u, flipBit i u} ∨ midEdge A i = {flipBit j u, flipBit i (flipBit j u)} := by
    rw [hmi]
    rcases Finset.mem_insert.mp hxi_in with rfl | h1
    · left; rfl
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · left; rw [flipBit_invol]; ext z; simp; tauto
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · right; rfl
        · right; rw [Finset.mem_singleton.mp h3, flipBit_invol]; ext z; simp; tauto
  have hmj_cases : midEdge A j = {u, flipBit j u} ∨ midEdge A j = {flipBit i u, flipBit i (flipBit j u)} := by
    rw [hmj]
    rcases Finset.mem_insert.mp hxj_in with rfl | h1
    · left; rfl
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · right; rw [flipBit_comm j i u]
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · left; rw [flipBit_invol]; ext z; simp; tauto
        · right; rw [Finset.mem_singleton.mp h3, flipBit_comm j i (flipBit j u), flipBit_invol, Finset.pair_comm]
  have hne := hsq.1
  have hd_u_i : u ≠ flipBit i u := (flipBit_ne i u).symm
  have hd_u_j : u ≠ flipBit j u := (flipBit_ne j u).symm
  have hd_i_j : flipBit i u ≠ flipBit j u := fun h => by
    have := congrArg (fun z => i ∈ z) h; rw [mem_flipBit, mem_flipBit] at this; by_cases hi : i ∈ u <;> simp [hi, hne] at this
  have hd_u_ij : u ≠ flipBit i (flipBit j u) := flipBit2_ne_self u hne
  have hd_i_ij : flipBit i u ≠ flipBit i (flipBit j u) := fun h =>
    hd_u_j (by have := congrArg (flipBit i) h; rwa [flipBit_invol, flipBit_invol] at this)
  have hd_j_ij : flipBit j u ≠ flipBit i (flipBit j u) := (flipBit_ne i _).symm
  rcases hmi_cases with hi | hi <;> rcases hmj_cases with hj | hj
  · refine ⟨u, ⟨by simp [hi], by simp [hj]⟩, fun c ⟨hc1, hc2⟩ => ?_⟩
    rw [hi] at hc1; rw [hj] at hc2
    rcases Finset.mem_insert.mp hc1 with rfl | h1
    · rfl
    · rw [Finset.mem_singleton.mp h1] at hc2
      rcases Finset.mem_insert.mp hc2 with h2 | h2
      · exact absurd h2.symm hd_u_i
      · exact absurd (Finset.mem_singleton.mp h2) hd_i_j
  · refine ⟨flipBit i u, ⟨by simp [hi], by simp [hj]⟩, fun c ⟨hc1, hc2⟩ => ?_⟩
    rw [hi] at hc1; rw [hj] at hc2
    rcases Finset.mem_insert.mp hc1 with rfl | h1
    · rcases Finset.mem_insert.mp hc2 with h2 | h2
      · exact absurd h2 hd_u_i
      · exact absurd (Finset.mem_singleton.mp h2) hd_u_ij
    · exact Finset.mem_singleton.mp h1
  · refine ⟨flipBit j u, ⟨by simp [hi], by simp [hj]⟩, fun c ⟨hc1, hc2⟩ => ?_⟩
    rw [hi] at hc1; rw [hj] at hc2
    rcases Finset.mem_insert.mp hc1 with rfl | h1
    · rfl
    · rw [Finset.mem_singleton.mp h1] at hc2
      rcases Finset.mem_insert.mp hc2 with h2 | h2
      · exact absurd h2.symm hd_u_ij
      · exact absurd (Finset.mem_singleton.mp h2).symm hd_j_ij
  · refine ⟨flipBit i (flipBit j u), ⟨by simp [hi], by simp [hj]⟩, fun c ⟨hc1, hc2⟩ => ?_⟩
    rw [hi] at hc1; rw [hj] at hc2
    rcases Finset.mem_insert.mp hc1 with rfl | h1
    · rcases Finset.mem_insert.mp hc2 with h2 | h2
      · exact absurd h2.symm hd_i_j
      · exact absurd (Finset.mem_singleton.mp h2) hd_j_ij
    · exact Finset.mem_singleton.mp h1

private lemma extract_block_center {n : ℕ} (A : Finset (W n)) (hw : IsWheelSupport A)
    {B : W n} {EB : Finset (Fin n × Fin n)}
    (hcyc : IsCycleOn B EB) (hEB_sq : ∀ i ∈ B, ∀ j ∈ B, gAdj EB i j → sqAdj A i j) :
    ∃! cB : W n, cB ∈ A ∧
      localWheel B EB cB ⊆ A ∧
      (∀ i ∈ B, midEdge A i = {cB, flipBit i cB}) ∧
      (∀ i ∈ B, eSet A i ⊆ localWheel B EB cB) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by have := hcyc.1; omega)
  obtain ⟨u0, hu0⟩ := hBne
  obtain ⟨u1, hu1f⟩ := Finset.card_pos.mp (by rw [hcyc.2.2.1 u0 hu0]; omega : 0 < (B.filter (fun j => gAdj EB u0 j)).card)
  rcases Finset.mem_filter.mp hu1f with ⟨hu1, h01⟩
  obtain ⟨hbasic, hinjW, hsurjW, hwr, hwr1, hE_eq⟩ := walk_of_cycle hcyc hu0 hu1 h01
  let w := cycWalk B EB u0 u1
  let r := B.card
  let v : ℕ → W n := fun k =>
    (midEdge_inter_unique A hw (hEB_sq (w k) (hbasic k).1 (w (k + 1)) (hbasic (k + 1)).1 (hbasic k).2.1)).exists.choose
  have hv_mem : ∀ k, v k ∈ midEdge A (w k) ∧ v k ∈ midEdge A (w (k + 1)) := fun k =>
    (midEdge_inter_unique A hw (hEB_sq (w k) (hbasic k).1 (w (k + 1)) (hbasic (k + 1)).1 (hbasic k).2.1)).exists.choose_spec
  have hvr : v r = v 0 := by
    have h1 := hv_mem r
    have hwr' : w r = u0 := hwr
    have hwr1' : w (r + 1) = u1 := hwr1
    rw [hwr', hwr1'] at h1
    exact (midEdge_inter_unique A hw (hEB_sq (w 0) hu0 (w 1) hu1 h01)).unique h1 (hv_mem 0)
  have hstep_v : ∀ k, v (k + 1) = v k ∨ v (k + 1) = flipBit (w (k + 1)) (v k) := by
    intro k
    obtain ⟨x, _, hmx, _⟩ := midEdge_props A hw (w (k + 1))
    have h1 : v k ∈ ({x, flipBit (w (k + 1)) x} : Finset (W n)) := hmx ▸ (hv_mem k).2
    have h2 : v (k + 1) ∈ ({x, flipBit (w (k + 1)) x} : Finset (W n)) := hmx ▸ (hv_mem (k + 1)).1
    rcases Finset.mem_insert.mp h1 with h1a | h1b <;> rcases Finset.mem_insert.mp h2 with h2a | h2b
    · left; rw [h2a, h1a]
    · right; rw [Finset.mem_singleton.mp h2b, h1a]
    · right; rw [h2a, Finset.mem_singleton.mp h1b, flipBit_invol]
    · left; rw [Finset.mem_singleton.mp h2b, Finset.mem_singleton.mp h1b]
  have hstep_coord : ∀ (k : ℕ) (m : Fin n), m ≠ w (k + 1) → (m ∈ v (k + 1) ↔ m ∈ v k) := by
    intro k m hm
    rcases hstep_v k with h | h
    · rw [h]
    · rw [h, mem_flipBit]; simp [hm]
  have hv_const : ∀ t < r, v (t + 1) = v t := by
    intro t ht
    let m := w (t + 1)
    have hne_other : ∀ k < r, k ≠ t → m ≠ w (k + 1) := by
      intro k hk hkt heq
      have hmod : ∀ a ≤ r, w a = w (a % r) := fun a ha => by
        by_cases hlt : a < r
        · rw [Nat.mod_eq_of_lt hlt]
        · have hae : a = r := by omega
          subst hae; rw [Nat.mod_self]; exact hwr
      have h1 : (t + 1) % r = (k + 1) % r :=
        hinjW _ _ (Nat.mod_lt _ (by have := hcyc.1; omega)) (Nat.mod_lt _ (by have := hcyc.1; omega))
          ((hmod (t + 1) (by omega)).symm.trans (heq.trans (hmod (k + 1) (by omega))))
      by_cases ht' : t + 1 < r <;> by_cases hk' : k + 1 < r
      · rw [Nat.mod_eq_of_lt ht', Nat.mod_eq_of_lt hk'] at h1; omega
      · have hke : k + 1 = r := by omega
        rw [Nat.mod_eq_of_lt ht', hke, Nat.mod_self] at h1; omega
      · have hte : t + 1 = r := by omega
        rw [hte, Nat.mod_self, Nat.mod_eq_of_lt hk'] at h1; omega
      · omega
    have hpre : ∀ k ≤ t, m ∈ v k ↔ m ∈ v 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; exact (hstep_coord k m (hne_other k (by omega) (by omega))).trans (ih (by omega))
    have hpost : ∀ k, t + 1 ≤ k → k ≤ r → (m ∈ v k ↔ m ∈ v (t + 1)) := by
      intro k h1 h2
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = t
        · rw [hk]
        · exact (hstep_coord k m (hne_other k (by omega) hk)).trans (ih (by omega) (by omega))
    have hmeq : m ∈ v (t + 1) ↔ m ∈ v t := by
      rw [hpre t (le_refl _), ← hvr, hpost r (by omega) (le_refl _)]
    rcases hstep_v t with h | h
    · exact h
    · exfalso; rw [h, mem_flipBit] at hmeq; by_cases hm : m ∈ v t <;> simp [m, hm] at hmeq
  have hv_all : ∀ k ≤ r, v k = v 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [hv_const k (by omega), ih (by omega)]
  let cB := v 0
  have hcB_mid : ∀ i ∈ B, midEdge A i = {cB, flipBit i cB} := by
    intro i hiB
    obtain ⟨k, hk, rfl⟩ := hsurjW i hiB
    have hcB_in : v 0 ∈ midEdge A (w k) := by rw [← hv_all k (le_of_lt hk)]; exact (hv_mem k).1
    obtain ⟨x, _, hmx, _⟩ := midEdge_props A hw (w k)
    rw [hmx] at hcB_in ⊢
    rcases Finset.mem_insert.mp hcB_in with rfl | h1
    · rfl
    · dsimp only [cB]; rw [Finset.mem_singleton.mp h1, flipBit_invol]; ext z; simp; tauto
  have hcB_A : cB ∈ A := by
    have hm := hcB_mid u0 hu0
    have hin : cB ∈ midEdge A u0 := hm.symm ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hin).1).1
  have hW_sub : localWheel B EB cB ⊆ A := by
    intro x hx
    unfold localWheel at hx
    rcases Finset.mem_union.mp hx with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact Finset.mem_singleton.mp h0 ▸ hcB_A
      · rcases Finset.mem_image.mp h1 with ⟨i, hiB, rfl⟩
        have hin : flipBit i cB ∈ midEdge A i := (hcB_mid i hiB).symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hin).1).1
    · rcases Finset.mem_image.mp h2 with ⟨e, heE, rfl⟩
      have he1 := (hcyc.2.1 e heE).2.1
      have he2 := (hcyc.2.1 e heE).2.2
      have hsq := hEB_sq e.1 he1 e.2 he2 (Or.inl heE)
      obtain ⟨_, _, _, _, _, _, hcl⟩ := sq4_props A hsq
      have hcB_sq : cB ∈ sq4 A e.1 e.2 :=
        (midEdge_props A hw e.1).choose_spec.2.2 e.2 hsq ((hcB_mid e.1 he1).symm ▸ Finset.mem_insert_self _ _)
      have h2_sq : flipBit e.2 cB ∈ sq4 A e.1 e.2 := (hcl cB hcB_sq).2
      have h12_sq : flipBit e.1 (flipBit e.2 cB) ∈ sq4 A e.1 e.2 := (hcl _ h2_sq).1
      exact (Finset.mem_filter.mp h12_sq).1
  have heSet_sub : ∀ i ∈ B, eSet A i ⊆ localWheel B EB cB := by
    intro i hiB
    have hsub : eSet (localWheel B EB cB) i ⊆ eSet A i := by
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hW_sub h1, hW_sub h2⟩
    have hc1 : 6 ≤ (eSet (localWheel B EB cB) i).card := by
      rw [card_eSet]; have := (card_localWheel hcyc cB).2.2.1 i hiB; omega
    have hc2 : (eSet A i).card = 6 := by rw [card_eSet, (wheel_eq_stats A hw).1 i]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq]
    exact Finset.filter_subset _ _
  refine ⟨cB, ⟨hcB_A, hW_sub, hcB_mid, heSet_sub⟩, fun c' ⟨_, _, hc'mid, _⟩ => ?_⟩
  have h1 : c' ∈ midEdge A u0 := (hc'mid u0 hu0).symm ▸ Finset.mem_insert_self _ _
  have h2 : c' ∈ midEdge A u1 := (hc'mid u1 hu1).symm ▸ Finset.mem_insert_self _ _
  have h1' : cB ∈ midEdge A u0 := (hcB_mid u0 hu0).symm ▸ Finset.mem_insert_self _ _
  have h2' : cB ∈ midEdge A u1 := (hcB_mid u1 hu1).symm ▸ Finset.mem_insert_self _ _
  exact (midEdge_inter_unique A hw (hEB_sq u0 hu0 u1 hu1 h01)).unique ⟨h1, h2⟩ ⟨h1', h2'⟩

private lemma wheel_qAdj_connected {n : ℕ} (A : Finset (W n)) (hw : IsWheelSupport A) :
    let qAdj : W n → W n → Prop := fun x y => x ∈ A ∧ y ∈ A ∧ ∃ i : Fin n, y = flipBit i x
    ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen qAdj x y := by
  intro qAdj x hxA
  let A1 : Finset (W n) := A.filter (fun y => Relation.ReflTransGen qAdj x y)
  let A2 : Finset (W n) := A \ A1
  have hA1ne : A1.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxA, Relation.ReflTransGen.refl⟩⟩
  have hA1sub : A1 ⊆ A := Finset.filter_subset _ _
  have hA2_empty : A2 = ∅ := by
    by_contra hne
    have hA2ne : A2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hcard_sum : A1.card + A2.card = 2 * n + 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hA1sub
      rw [hw.1] at h
      have h' : A2.card = (A \ A1).card := rfl
      omega
    have hedge_split : ∀ i : Fin n, (edgeLows A i).card = (edgeLows A1 i).card + (edgeLows A2 i).card := by
      intro i
      have hdisj : Disjoint (edgeLows A1 i) (edgeLows A2 i) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hun : edgeLows A1 i ∪ edgeLows A2 i = edgeLows A i := by
        ext u
        simp only [Finset.mem_union, edgeLows, A2, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hu1, hni, hi1⟩ | ⟨⟨huA, _⟩, hni, ⟨hiA, _⟩⟩)
          · exact ⟨hA1sub hu1, hni, hA1sub hi1⟩
          · exact ⟨huA, hni, hiA⟩
        · rintro ⟨huA, hni, hiA⟩
          have hstep : qAdj u (insert i u) := ⟨huA, hiA, i, by simp [flipBit, hni]⟩
          have hstep' : qAdj (insert i u) u := ⟨hiA, huA, i, by simp [flipBit, Finset.erase_insert hni]⟩
          by_cases hu1 : u ∈ A1
          · left
            have hi1 : insert i u ∈ A1 := Finset.mem_filter.mpr ⟨hiA,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hu1).2 hstep⟩
            exact ⟨hu1, hni, hi1⟩
          · right
            have hni1 : insert i u ∉ A1 := fun hi1 =>
              hu1 (Finset.mem_filter.mpr ⟨huA, Relation.ReflTransGen.tail (Finset.mem_filter.mp hi1).2 hstep'⟩)
            exact ⟨⟨huA, hu1⟩, hni, ⟨hiA, hni1⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    have h1 := master_ineq A1.card A1 rfl hA1ne
    have h2 := master_ineq A2.card A2 rfl hA2ne
    have h4n : 4 * n ≤ (∑ i : Fin n, phi (edgeLows A1 i).card) + (∑ i : Fin n, phi (edgeLows A2 i).card) := by
      rw [← Finset.sum_add_distrib]
      calc 4 * n = ∑ _i : Fin n, 4 := by simp; ring
        _ ≤ ∑ i : Fin n, phi (edgeLows A i).card := by
              apply Finset.sum_le_sum; intro i _
              have h3 := hw.2 i
              have h4 : phi 3 = 4 := rfl
              rw [← h4]; exact phi_mono h3
        _ ≤ ∑ i : Fin n, (phi (edgeLows A1 i).card + phi (edgeLows A2 i).card) := by
              apply Finset.sum_le_sum; intro i _
              rw [hedge_split i]; exact phi_subadd _ _
    have hpos1 : 1 ≤ A1.card := Finset.card_pos.mpr hA1ne
    have hpos2 : 1 ≤ A2.card := Finset.card_pos.mpr hA2ne
    omega
  intro y hyA
  have hy1 : y ∈ A1 := by
    by_contra hny
    have : y ∈ A2 := Finset.mem_sdiff.mpr ⟨hyA, hny⟩
    rw [hA2_empty] at this
    exact Finset.notMem_empty _ this
  exact (Finset.mem_filter.mp hy1).2

private lemma parts_sum_card {n : ℕ} {P : Finset (W n)} (hP : P ∈ partsN n) :
    P.sum Finset.card = n := by
  rcases (Finset.mem_filter.mp hP).2 with ⟨_, hdisj, hcov⟩
  have hbi : P.biUnion id = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact hcov i
  have hpw : (P : Set (W n)).PairwiseDisjoint id := fun B hB C hC hne => hdisj B hB C hC hne
  have := Finset.card_biUnion hpw
  rw [hbi] at this
  simpa using this.symm

private lemma block_of_coord_unique {n : ℕ} {P : Finset (W n)} (hP : P ∈ partsN n) (i : Fin n) :
    ∃! B : W n, B ∈ P ∧ i ∈ B := by
  rcases (Finset.mem_filter.mp hP).2 with ⟨_, hdisj, hcov⟩
  obtain ⟨B, hBP, hiB⟩ := hcov i
  refine ⟨B, ⟨hBP, hiB⟩, fun C ⟨hCP, hiC⟩ => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj C hCP B hBP hne) hiC hiB

private noncomputable def portalV {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    (b : β) (hb : b ∈ R) (a : α) (ha : a ∈ L) : α :=
  (bipTree_unique_portal hT hb ha).exists.choose

private lemma portalV_spec {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    {b : β} (hb : b ∈ R) {a : α} (ha : a ∈ L) :
    let v := portalV hT b hb a ha
    v ∈ L ∧ (v, b) ∈ E ∧
    Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) (.inl a) (.inl v) :=
  (bipTree_unique_portal hT hb ha).exists.choose_spec

private lemma portalV_eq_of_mem {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    {b : β} (hb : b ∈ R) {a : α} (ha : a ∈ L) (hab : (a, b) ∈ E) :
    portalV hT b hb a ha = a :=
  (bipTree_unique_portal hT hb ha).unique (portalV_spec hT hb ha) ⟨ha, hab, Relation.ReflTransGen.refl⟩

private lemma portalV_eq_of_reach {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    {b : β} (hb : b ∈ R) {a1 a2 : α} (ha1 : a1 ∈ L) (ha2 : a2 ∈ L)
    (hr : Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) (.inl a1) (.inl a2)) :
    portalV hT b hb a1 ha1 = portalV hT b hb a2 ha2 := by
  have h2 := portalV_spec hT hb ha2
  exact (bipTree_unique_portal hT hb ha1).unique (portalV_spec hT hb ha1)
    ⟨h2.1, h2.2.1, Relation.ReflTransGen.trans hr h2.2.2⟩

private lemma portalV_reach_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    {b : β} (hb : b ∈ R) {a1 a2 : α} (ha1 : a1 ∈ L) (ha2 : a2 ∈ L) :
    portalV hT b hb a1 ha1 = portalV hT b hb a2 ha2 ↔
    Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) (.inl a1) (.inl a2) := by
  constructor
  · intro heq
    have h1 := portalV_spec hT hb ha1
    have h2 := portalV_spec hT hb ha2
    rw [heq] at h1
    exact Relation.ReflTransGen.trans h1.2.2 (bipReach_symm h2.2.2)
  · exact portalV_eq_of_reach hT hb ha1 ha2

private lemma bipTree_adj_of_only_block_sep {α β : Type*} [LinearOrder α] [LinearOrder β]
    {L : Finset α} {R : Finset β} {E : Finset (α × β)} (hT : IsBipTree L R E)
    {b : β} (hb : b ∈ R) {a1 a2 : α} (ha1 : a1 ∈ L) (ha2 : a2 ∈ L) (hne : a1 ≠ a2)
    (hother : ∀ b' ∈ R, b' ≠ b →
      Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b'))) (.inl a1) (.inl a2)) :
    (a1, b) ∈ E ∧ (a2, b) ∈ E := by
  have hnot_b : ¬ Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) (.inl a1) (.inl a2) := by
    intro hrb
    obtain ⟨b', hb'R, hnb'⟩ := bipTree_sep hT ha1 ha2 hne
    by_cases hbb' : b' = b
    · subst hbb'; exact hnb' hrb
    · exact hnb' (hother b' hb'R hbb')
  have hmem_one : ∀ u1 u2 : α, u1 ∈ L → u2 ∈ L →
      ¬ Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) (.inl u1) (.inl u2) →
      (∀ b' ∈ R, b' ≠ b → Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b'))) (.inl u1) (.inl u2)) →
      (u1, b) ∈ E := by
    intro u1 u2 hu1 _ hnb hoth
    by_contra hnu1
    let v1 := portalV hT b hb u1 hu1
    have hv1_sp := portalV_spec hT hb hu1
    have hne_u1v1 : u1 ≠ v1 := fun h => hnu1 (h ▸ hv1_sp.2.1)
    obtain ⟨b', hb'R, hsep'⟩ := bipTree_sep hT hu1 hv1_sp.1 hne_u1v1
    have hb'_ne : b' ≠ b := fun h => by subst h; exact hsep' hv1_sp.2.2
    have hr12 := hoth b' hb'R hb'_ne
    have hreach_b : Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b'))) (.inl u1) (.inr b) := by
      have haux : ∀ x y : Sum α β, Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b'))) x y →
          ¬ Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) x y →
          Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b'))) x (.inr b) := by
        intro x y h
        induction h with
        | refl => intro hnr; exact absurd Relation.ReflTransGen.refl hnr
        | @tail y z hxy hyz ih =>
          intro hnr
          by_cases hxyb : Relation.ReflTransGen (bipAdj (E.filter (fun e => e.2 ≠ b))) x y
          · have hstep_b : y = .inr b ∨ z = .inr b := by
              by_contra hneither; push Not at hneither
              apply hnr
              refine Relation.ReflTransGen.tail hxyb ?_
              cases y <;> cases z <;> simp only [bipAdj, Finset.mem_filter] at hyz ⊢
              · exact ⟨hyz.1, fun h => hneither.2 (congrArg Sum.inr h)⟩
              · exact ⟨hyz.1, fun h => hneither.1 (congrArg Sum.inr h)⟩
            rcases hstep_b with rfl | rfl
            · exact hxy
            · exact Relation.ReflTransGen.tail hxy hyz
          · exact ih hxyb
      exact haux (.inl u1) (.inl u2) hr12 hnb
    have hv1_edge : bipAdj (E.filter (fun e => e.2 ≠ b')) (.inr b) (.inl v1) :=
      Finset.mem_filter.mpr ⟨hv1_sp.2.1, hb'_ne.symm⟩
    exact hsep' (Relation.ReflTransGen.tail hreach_b hv1_edge)
  exact ⟨hmem_one a1 a2 ha1 ha2 hnot_b hother,
    hmem_one a2 a1 ha2 ha1 (fun h => hnot_b (bipReach_symm h))
      (fun b' hb' hne' => bipReach_symm (hother b' hb' hne'))⟩

private abbrev LabType {n : ℕ} (P : Finset (W n)) : Type :=
  let t := P.card
  let N := 2 * n + 1
  let eP : Fin t ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  Σ (cyc : ∀ k : Fin t, {E : Finset (Fin n × Fin n) // IsCycleOn (eP k).1 E})
    (c : W n)
    (T : {E : Finset (Fin N × Fin t) //
      IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin t, degR E k = 2 * (eP k).1.card + 1}),
    ∀ k : Fin t, {u : Fin N // (u, k) ∈ T.1} ≃ {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)}

private lemma card_labType {n : ℕ} (hn : 3 ≤ n) (P : Finset (W n)) (hP : P ∈ partsN n) :
    Fintype.card (LabType P) =
    Nat.factorial (2 * n) * (2 ^ n * (2 * n + 1) ^ (P.card - 1) *
      P.prod (fun B => (Nat.factorial (B.card - 1) / 2) * (2 * B.card + 1))) := by
  let t := P.card
  let N := 2 * n + 1
  let eP : Fin t ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  have ht_pos : 1 ≤ t := by
    have hsum := parts_sum_card hP
    by_contra h0; have ht0 : P.card = 0 := by omega
    rw [Finset.card_eq_zero.mp ht0] at hsum; simp at hsum; omega
  have hsum_d : (∑ k : Fin t, (2 * (eP k).1.card + 1)) = N + t - 1 := by
    have h1 : (∑ k : Fin t, (eP k).1.card) = n := by
      have := Fintype.sum_equiv eP (fun k => (eP k).1.card) (fun B : P => B.1.card) (fun _ => rfl)
      rw [this, Finset.univ_eq_attach, Finset.sum_attach P Finset.card, parts_sum_card hP]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    dsimp only [N, t]; omega
  have htree_cnt := bipTree_count (N := N) (t := t) (by omega) ht_pos
    (fun k => 2 * (eP k).1.card + 1) (fun _ => by omega) hsum_d
  have hbij_card : ∀ (cyc : ∀ k : Fin t, {E : Finset (Fin n × Fin n) // IsCycleOn (eP k).1 E})
      (c : W n)
      (T : {E : Finset (Fin N × Fin t) //
        IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin t, degR E k = 2 * (eP k).1.card + 1}),
      Fintype.card (∀ k : Fin t, {u : Fin N // (u, k) ∈ T.1} ≃
        {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)}) =
      ∏ k : Fin t, Nat.factorial (2 * (eP k).1.card + 1) := by
    intro cyc c T
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl; intro k _
    have hc1 : Fintype.card {u : Fin N // (u, k) ∈ T.1} = 2 * (eP k).1.card + 1 := by
      have hfilt : (Finset.univ.filter (fun u : Fin N => (u, k) ∈ T.1)).card = degR T.1 k := by
        unfold degR
        refine Finset.card_bij (fun u _ => (u, k)) (fun u hu => ?_)
          (fun _ _ _ _ h => congrArg Prod.fst h) (fun e he => ?_)
        · exact (@Finset.mem_filter _ (fun e : Fin N × Fin t => e.2 = k) (fun _ => Classical.propDecidable _) T.1 (u, k)).mpr
            ⟨(Finset.mem_filter.mp hu).2, rfl⟩
        · have he' : e ∈ T.1 ∧ e.2 = k :=
            (@Finset.mem_filter _ (fun e : Fin N × Fin t => e.2 = k) (fun _ => Classical.propDecidable _) T.1 e).mp he
          have hek : (e.1, k) = e := Prod.ext rfl he'.2.symm
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hek.symm ▸ he'.1⟩, hek⟩
      rw [Fintype.card_subtype, hfilt, T.2.2 k]
    have hc2 : Fintype.card {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)} =
        2 * (eP k).1.card + 1 := by
      rw [Fintype.card_coe]
      exact (card_localWheel (cyc k).2 _).1
    have heq : {u : Fin N // (u, k) ∈ T.1} ≃ {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)} ≃
        Equiv.Perm (Fin (2 * (eP k).1.card + 1)) := by
      let e1 : {u : Fin N // (u, k) ∈ T.1} ≃ Fin (2 * (eP k).1.card + 1) := Fintype.equivFinOfCardEq hc1
      let e2 : {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)} ≃ Fin (2 * (eP k).1.card + 1) :=
        Fintype.equivFinOfCardEq hc2
      exact Equiv.equivCongr e1 e2
    rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
  have hcyc_card : Fintype.card (∀ k : Fin t, {E : Finset (Fin n × Fin n) // IsCycleOn (eP k).1 E}) =
      P.prod (fun B => Nat.factorial (B.card - 1) / 2) := by
    rw [Fintype.card_pi]
    have h1 : ∀ k : Fin t, Fintype.card {E : Finset (Fin n × Fin n) // IsCycleOn (eP k).1 E} =
        Nat.factorial ((eP k).1.card - 1) / 2 := fun k => by
      rw [Fintype.card_subtype]
      have h3 := (Finset.mem_filter.mp hP).2.1 (eP k).1 (eP k).2
      have := card_cycles_on (eP k).1 h3
      omega
    rw [Finset.prod_congr rfl (fun k _ => h1 k)]
    rw [Fintype.prod_equiv eP (fun k => Nat.factorial ((eP k).1.card - 1) / 2)
      (fun B : P => Nat.factorial (B.1.card - 1) / 2) (fun _ => rfl)]
    rw [Finset.univ_eq_attach, Finset.prod_attach P (fun B => Nat.factorial (B.card - 1) / 2)]
  have hT_type : Fintype.card {E : Finset (Fin N × Fin t) //
      IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin t, degR E k = 2 * (eP k).1.card + 1} =
      ((Finset.univ : Finset (Fin N × Fin t)).powerset.filter (fun E =>
        IsBipTree Finset.univ Finset.univ E ∧ ∀ b : Fin t, degR E b = 2 * (eP b).1.card + 1)).card := by
    rw [Fintype.card_subtype]
    congr 1
  have hTree_mul : Fintype.card {E : Finset (Fin N × Fin t) //
      IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin t, degR E k = 2 * (eP k).1.card + 1} *
      (∏ k : Fin t, Nat.factorial (2 * (eP k).1.card + 1)) =
      N ^ (t - 1) * Nat.factorial (N - 1) * P.prod (fun B => 2 * B.card + 1) := by
    have hfac_split : (∏ k : Fin t, Nat.factorial (2 * (eP k).1.card + 1)) =
        (∏ k : Fin t, Nat.factorial (2 * (eP k).1.card)) * (∏ k : Fin t, (2 * (eP k).1.card + 1)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro k _
      rw [Nat.factorial_succ, mul_comm]
    have hPprod : (∏ k : Fin t, (2 * (eP k).1.card + 1)) = P.prod (fun B => 2 * B.card + 1) := by
      rw [Fintype.prod_equiv eP (fun k => 2 * (eP k).1.card + 1) (fun B : P => 2 * B.1.card + 1) (fun _ => rfl)]
      rw [Finset.univ_eq_attach, Finset.prod_attach P (fun B => 2 * B.card + 1)]
    rw [hT_type, hfac_split, ← mul_assoc, hPprod]
    have htr' : ((Finset.univ : Finset (Fin N × Fin t)).powerset.filter (fun E =>
        IsBipTree Finset.univ Finset.univ E ∧ ∀ b : Fin t, degR E b = 2 * (eP b).1.card + 1)).card *
        (∏ k : Fin t, Nat.factorial (2 * (eP k).1.card)) = N ^ (t - 1) * Nat.factorial (N - 1) := by
      simpa using htree_cnt
    rw [htr']
  have hcW : Fintype.card (W n) = 2 ^ n := by simp [W]
  have hLab : Fintype.card (LabType P) =
      Fintype.card (∀ k : Fin t, {E : Finset (Fin n × Fin n) // IsCycleOn (eP k).1 E}) *
      Fintype.card (W n) *
      (Fintype.card {E : Finset (Fin N × Fin t) //
        IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin t, degR E k = 2 * (eP k).1.card + 1} *
       (∏ k : Fin t, Nat.factorial (2 * (eP k).1.card + 1))) := by
    have e1 : Fintype.card (LabType P) = Fintype.card (Σ (cyc : ∀ k : Fin t, {E : Finset (Fin n × Fin n) // IsCycleOn (eP k).1 E})
        (c : W n)
        (T : {E : Finset (Fin N × Fin t) //
          IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin t, degR E k = 2 * (eP k).1.card + 1}),
        ∀ k : Fin t, {u : Fin N // (u, k) ∈ T.1} ≃ {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)}) := rfl
    rw [e1]
    simp only [Fintype.card_sigma, hbij_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  rw [hLab, hcyc_card, hcW, hTree_mul, Finset.prod_mul_distrib]
  have hNsub : N - 1 = 2 * n := by dsimp only [N]; omega
  rw [hNsub]
  dsimp only [N, t]
  ring

private lemma inter_union_sdiff' {n : ℕ} (s t : W n) : s ∩ t ∪ s \ t = s := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private lemma mem_filter_any {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

private lemma bip_two_step {α β : Type*} {F : Finset (α × β)} {u1 u2 : α} {k : β}
    (h1 : (u1, k) ∈ F) (h2 : (u2, k) ∈ F) :
    Relation.ReflTransGen (bipAdj F) (.inl u1) (.inl u2) := by
  have ha : bipAdj F (.inl u1) (.inr k) := h1
  have hb : bipAdj F (.inr k) (.inl u2) := h2
  exact Relation.ReflTransGen.head ha (Relation.ReflTransGen.single hb)

private lemma recover_labType_props {n : ℕ}
    (P : Finset (W n)) (hP : P ∈ partsN n)
    (cyc : ∀ k : Fin P.card,
      {E : Finset (Fin n × Fin n) //
        IsCycleOn (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1 E})
    (c : W n)
    (T : {E : Finset (Fin (2 * n + 1) × Fin P.card) //
      IsBipTree Finset.univ Finset.univ E ∧
      ∀ k : Fin P.card, degR E k = 2 * (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1.card + 1})
    (bij : ∀ k : Fin P.card, {u : Fin (2 * n + 1) // (u, k) ∈ T.1} ≃
      {s : W n // s ∈ localWheel (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1 (cyc k).1
        (c ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1)})
    (row : Fin (2 * n + 1) → W n)
    (hW : IsWheelSupport (Finset.univ.image row))
    (hrow_inter : ∀ u : Fin (2 * n + 1), ∀ k : Fin P.card,
      row u ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1 =
      (bij k ⟨portalV T.2.1 k (Finset.mem_univ k) u (Finset.mem_univ u),
        (portalV_spec T.2.1 (Finset.mem_univ k) (Finset.mem_univ u)).2.1⟩).1) :
    let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
    let A := Finset.univ.image row
    (∀ k : Fin P.card, ∀ u1 u2 : Fin (2 * n + 1), ∀ i ∈ (eP k).1,
      row u2 = flipBit i (row u1) → (u1, k) ∈ T.1 ∧ (u2, k) ∈ T.1) ∧
    (∀ i j : Fin n, sqAdj A i j ↔ ∃ k : Fin P.card, gAdj (cyc k).1 i j) ∧
    (∀ k : Fin P.card, ∀ u : Fin (2 * n + 1), (u, k) ∈ T.1 ↔
      ∃ i ∈ (eP k).1, flipBit i (row u) ∈ A) ∧
    (∀ k : Fin P.card, ∀ hEB_sq : (∀ i ∈ (eP k).1, ∀ j ∈ (eP k).1, gAdj (cyc k).1 i j → sqAdj A i j),
      c ∩ (eP k).1 = (extract_block_center A hW (cyc k).2 hEB_sq).exists.choose ∩ (eP k).1) := by
  intro eP A
  let N := 2 * n + 1
  let t := P.card
  let blk : Fin n → Fin t := fun i => eP.symm ⟨(block_of_coord_unique hP i).exists.choose,
    (block_of_coord_unique hP i).exists.choose_spec.1⟩
  have hblk_mem : ∀ i : Fin n, i ∈ (eP (blk i)).1 := fun i => by
    dsimp only [blk]; simp [(block_of_coord_unique hP i).exists.choose_spec.2]
  have hblk_eq : ∀ (k : Fin t) (i : Fin n), i ∈ (eP k).1 → blk i = k := fun k i hik => by
    dsimp only [blk]
    have huniq := (block_of_coord_unique hP i).unique
      (block_of_coord_unique hP i).exists.choose_spec ⟨(eP k).2, hik⟩
    exact eP.symm_apply_eq.mpr (Subtype.ext huniq)
  have hedge_mem : ∀ k : Fin t, ∀ u1 u2 : Fin N, ∀ i ∈ (eP k).1,
      row u2 = flipBit i (row u1) → (u1, k) ∈ T.1 ∧ (u2, k) ∈ T.1 := by
    intro k u1 u2 i hi hflip
    have hne : u1 ≠ u2 := fun h => by
      subst h; exact (flipBit_ne i (row u1)) hflip.symm
    refine bipTree_adj_of_only_block_sep T.2.1 (Finset.mem_univ k) (Finset.mem_univ u1)
      (Finset.mem_univ u2) hne (fun k' _ hne' => ?_)
    have hni' : i ∉ (eP k').1 := fun hm => hne' (hblk_eq k' i hm ▸ hblk_eq k i hi)
    have hinter_eq : row u1 ∩ (eP k').1 = row u2 ∩ (eP k').1 := by
      rw [hflip]; ext j; simp only [Finset.mem_inter, mem_flipBit]
      constructor
      · rintro ⟨hj1, hjk'⟩
        have hji : j ≠ i := fun h => hni' (h ▸ hjk')
        exact ⟨by simp [hji, hj1], hjk'⟩
      · rintro ⟨hj2, hjk'⟩
        have hji : j ≠ i := fun h => hni' (h ▸ hjk')
        exact ⟨by simpa [hji] using hj2, hjk'⟩
    have h1 := hrow_inter u1 k'
    have h2 := hrow_inter u2 k'
    rw [hinter_eq] at h1
    have hp_eq : portalV T.2.1 k' (Finset.mem_univ k') u1 (Finset.mem_univ u1) =
        portalV T.2.1 k' (Finset.mem_univ k') u2 (Finset.mem_univ u2) :=
      congrArg Subtype.val ((bij k').injective (Subtype.ext (h1.symm.trans h2)))
    exact (portalV_reach_iff T.2.1 (Finset.mem_univ k') (Finset.mem_univ u1) (Finset.mem_univ u2)).mp hp_eq
  have hcenter_mem : ∀ k : Fin t, c ∩ (eP k).1 ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1) := fun k => by
    unfold localWheel
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  let uc : Fin t → Fin N := fun k => ((bij k).symm ⟨c ∩ (eP k).1, hcenter_mem k⟩).1
  have hucT : ∀ k : Fin t, (uc k, k) ∈ T.1 := fun k => ((bij k).symm ⟨c ∩ (eP k).1, hcenter_mem k⟩).2
  let ck : Fin t → W n := fun k => row (uc k)
  have hck_inter : ∀ k : Fin t, ck k ∩ (eP k).1 = c ∩ (eP k).1 := fun k => by
    dsimp only [ck]
    rw [hrow_inter (uc k) k]
    have hself := portalV_eq_of_mem T.2.1 (Finset.mem_univ k) (Finset.mem_univ (uc k)) (hucT k)
    have hsub : (⟨portalV T.2.1 k (Finset.mem_univ k) (uc k) (Finset.mem_univ (uc k)),
        (portalV_spec T.2.1 (Finset.mem_univ k) (Finset.mem_univ (uc k))).2.1⟩ : {u : Fin N // (u, k) ∈ T.1}) =
        (bij k).symm ⟨c ∩ (eP k).1, hcenter_mem k⟩ := Subtype.ext hself
    rw [hsub, Equiv.apply_symm_apply]
  have hfiber_k : ∀ (k : Fin t) (u : Fin N) (huk : (u, k) ∈ T.1),
      row u = (bij k ⟨u, huk⟩).1 ∪ (ck k \ (eP k).1) := by
    intro k u huk
    have hin : row u ∩ (eP k).1 = (bij k ⟨u, huk⟩).1 := by
      rw [hrow_inter u k]
      congr 2; exact Subtype.ext (portalV_eq_of_mem T.2.1 (Finset.mem_univ k) (Finset.mem_univ u) huk)
    have hout : row u \ (eP k).1 = ck k \ (eP k).1 := by
      ext j; simp only [Finset.mem_sdiff]
      by_cases hjk : j ∈ (eP k).1
      · simp [hjk]
      · simp only [hjk, not_false_eq_true, and_true]
        let k' := blk j
        have hjk' : j ∈ (eP k').1 := hblk_mem j
        have hkk' : k' ≠ k := fun h => hjk (h ▸ hjk')
        have hr_u : Relation.ReflTransGen (bipAdj (T.1.filter (fun e => e.2 ≠ k'))) (.inl u) (.inl (uc k)) :=
          bip_two_step (Finset.mem_filter.mpr ⟨huk, hkk'.symm⟩) (Finset.mem_filter.mpr ⟨hucT k, hkk'.symm⟩)
        have hp_eq := portalV_eq_of_reach T.2.1 (Finset.mem_univ k') (Finset.mem_univ u) (Finset.mem_univ (uc k)) hr_u
        have h1 := congrArg (fun z => j ∈ z) (hrow_inter u k')
        have h2 := congrArg (fun z => j ∈ z) (hrow_inter (uc k) k')
        simp only [Finset.mem_inter, eP] at h1 h2
        dsimp only [eP] at hjk'
        simp only [hjk', and_true] at h1 h2
        dsimp only [ck]
        rw [h1, h2]
        have hsub : (⟨portalV T.2.1 k' (Finset.mem_univ k') u (Finset.mem_univ u),
            (portalV_spec T.2.1 (Finset.mem_univ k') (Finset.mem_univ u)).2.1⟩ : {v : Fin N // (v, k') ∈ T.1}) =
            ⟨portalV T.2.1 k' (Finset.mem_univ k') (uc k) (Finset.mem_univ (uc k)),
            (portalV_spec T.2.1 (Finset.mem_univ k') (Finset.mem_univ (uc k))).2.1⟩ := Subtype.ext hp_eq
        rw [hsub]
    calc row u = row u ∩ (eP k).1 ∪ row u \ (eP k).1 := (inter_union_sdiff' _ _).symm
      _ = _ := by rw [hin, hout]
  have hflip_shift : ∀ (k : Fin t) (s : W n), s ⊆ (eP k).1 → ∀ i ∈ (eP k).1,
      flipBit i (s ∪ (ck k \ (eP k).1)) = flipBit i s ∪ (ck k \ (eP k).1) := by
    intro k s hs i hi
    ext j; simp only [mem_flipBit, Finset.mem_union, Finset.mem_sdiff]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  have hlw_shift : ∀ (k : Fin t) (s : W n),
      s ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1) →
      s ∪ (ck k \ (eP k).1) ∈ localWheel (eP k).1 (cyc k).1 (ck k) := by
    intro k s hs
    have hck_eq : (c ∩ (eP k).1) ∪ (ck k \ (eP k).1) = ck k := by
      rw [← hck_inter k, inter_union_sdiff']
    unfold localWheel at hs ⊢
    rcases Finset.mem_union.mp hs with h1 | h2
    · rcases Finset.mem_union.mp h1 with h1a | h1b
      · rw [Finset.mem_singleton.mp h1a, hck_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · rcases Finset.mem_image.mp h1b with ⟨i, hiB, rfl⟩
        rw [← hflip_shift k (c ∩ (eP k).1) Finset.inter_subset_right i hiB, hck_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiB, rfl⟩))
    · rcases Finset.mem_image.mp h2 with ⟨e, heE, rfl⟩
      have he1 := ((cyc k).2.2.1 e heE).2.1
      have he2 := ((cyc k).2.2.1 e heE).2.2
      have hsub2 : flipBit e.2 (c ∩ (eP k).1) ⊆ (eP k).1 := by
        intro j hj; rw [mem_flipBit] at hj
        by_cases hje : j = e.2
        · exact hje ▸ he2
        · exact (Finset.mem_inter.mp (by simpa [hje] using hj)).2
      rw [← hflip_shift k (flipBit e.2 (c ∩ (eP k).1)) hsub2 e.1 he1,
          ← hflip_shift k (c ∩ (eP k).1) Finset.inter_subset_right e.2 he2, hck_eq]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heE, rfl⟩)
  have hlw_sub_A : ∀ k : Fin t, localWheel (eP k).1 (cyc k).1 (ck k) ⊆ A := by
    intro k x hx
    have hck_eq : (c ∩ (eP k).1) ∪ (ck k \ (eP k).1) = ck k := by
      rw [← hck_inter k, inter_union_sdiff']
    have hx_split : ∃ s ∈ localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1), x = s ∪ (ck k \ (eP k).1) := by
      unfold localWheel at hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · refine ⟨c ∩ (eP k).1, hcenter_mem k, ?_⟩
          rw [Finset.mem_singleton.mp h1a, hck_eq]
        · rcases Finset.mem_image.mp h1b with ⟨i, hiB, rfl⟩
          refine ⟨flipBit i (c ∩ (eP k).1), ?_, ?_⟩
          · unfold localWheel
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiB, rfl⟩))
          · rw [← hflip_shift k (c ∩ (eP k).1) Finset.inter_subset_right i hiB, hck_eq]
      · rcases Finset.mem_image.mp h2 with ⟨e, heE, rfl⟩
        have he1 := ((cyc k).2.2.1 e heE).2.1
        have he2 := ((cyc k).2.2.1 e heE).2.2
        have hsub2 : flipBit e.2 (c ∩ (eP k).1) ⊆ (eP k).1 := by
          intro j hj; rw [mem_flipBit] at hj
          by_cases hje : j = e.2
          · exact hje ▸ he2
          · exact (Finset.mem_inter.mp (by simpa [hje] using hj)).2
        refine ⟨flipBit e.1 (flipBit e.2 (c ∩ (eP k).1)), ?_, ?_⟩
        · unfold localWheel
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, heE, rfl⟩)
        · rw [← hflip_shift k (flipBit e.2 (c ∩ (eP k).1)) hsub2 e.1 he1,
              ← hflip_shift k (c ∩ (eP k).1) Finset.inter_subset_right e.2 he2, hck_eq]
    rcases hx_split with ⟨s, hs, rfl⟩
    let u := ((bij k).symm ⟨s, hs⟩).1
    have huT : (u, k) ∈ T.1 := ((bij k).symm ⟨s, hs⟩).2
    have hru : row u = s ∪ (ck k \ (eP k).1) := by
      rw [hfiber_k k u huT]
      have hact : (bij k ⟨u, huT⟩).1 = s := by
        have hsub : (⟨u, huT⟩ : {v : Fin N // (v, k) ∈ T.1}) = (bij k).symm ⟨s, hs⟩ := rfl
        rw [hsub, Equiv.apply_symm_apply]
      rw [hact]
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hru⟩
  have hsq_back : ∀ (k : Fin t) (i j : Fin n), gAdj (cyc k).1 i j → sqAdj A i j := by
    intro k i j hg
    have hne : i ≠ j := gAdj_ne (fun e he => ((cyc k).2.2.1 e he).1) hg
    have hiB : i ∈ (eP k).1 := by
      rcases hg with h1 | h2
      · exact ((cyc k).2.2.1 (i, j) h1).2.1
      · exact ((cyc k).2.2.1 (j, i) h2).2.2
    have hjB : j ∈ (eP k).1 := by
      rcases hg with h1 | h2
      · exact ((cyc k).2.2.1 (i, j) h1).2.2
      · exact ((cyc k).2.2.1 (j, i) h2).2.1
    have h0A : ck k ∈ A := hlw_sub_A k (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
    have hiA : flipBit i (ck k) ∈ A := hlw_sub_A k (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiB, rfl⟩)))
    have hjA : flipBit j (ck k) ∈ A := hlw_sub_A k (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjB, rfl⟩)))
    have hijA : flipBit i (flipBit j (ck k)) ∈ A := hlw_sub_A k (by
      unfold localWheel; apply Finset.mem_union_right
      rcases hg with h1 | h2
      · exact Finset.mem_image.mpr ⟨(i, j), h1, rfl⟩
      · exact Finset.mem_image.mpr ⟨(j, i), h2, by dsimp only; exact flipBit_comm j i (ck k)⟩)
    let x0 := ((ck k).erase i).erase j
    have hx0_mem : x0 ∈ edgeLows (edgeLows A i) j := by
      have h1 : (ck k).erase i ∈ A := by
        by_cases h : i ∈ ck k
        · simpa [flipBit, h] using hiA
        · rwa [Finset.erase_eq_of_notMem h]
      have h2 : insert i ((ck k).erase i) ∈ A := by
        by_cases h : i ∈ ck k
        · rwa [Finset.insert_erase h]
        · rw [Finset.erase_eq_of_notMem h]; simpa [flipBit, h] using hiA
      have hfl_er : ∀ (m : Fin n) (z : W n), m ∈ z → z.erase m = flipBit m z := fun m z hm => by simp [flipBit, hm]
      have hfl_in : ∀ (m : Fin n) (z : W n), m ∉ z → insert m z = flipBit m z := fun m z hm => by simp [flipBit, hm]
      have h3 : (flipBit j (ck k)).erase i ∈ A := by
        by_cases h : i ∈ flipBit j (ck k)
        · rw [hfl_er i _ h]; exact hijA
        · rwa [Finset.erase_eq_of_notMem h]
      have h4 : insert i ((flipBit j (ck k)).erase i) ∈ A := by
        by_cases h : i ∈ flipBit j (ck k)
        · rwa [Finset.insert_erase h]
        · rw [Finset.erase_eq_of_notMem h, hfl_in i _ h]; exact hijA
      have h3' : (flipBit j (ck k)).erase i = flipBit j ((ck k).erase i) := by
        ext m; simp only [Finset.mem_erase, mem_flipBit]
        by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [hmi, hmj, hne, hne.symm]
      have h4' : insert i ((flipBit j (ck k)).erase i) = flipBit j (insert i ((ck k).erase i)) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_erase, mem_flipBit]
        by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [hmi, hmj, hne, hne.symm]
      rw [h3'] at h3; rw [h4'] at h4
      have hx0A : x0 ∈ A := by
        dsimp only [x0]
        by_cases h : j ∈ (ck k).erase i
        · rw [hfl_er j _ h]; exact h3
        · rwa [Finset.erase_eq_of_notMem h]
      have hx0iA : insert i x0 ∈ A := by
        dsimp only [x0]
        have hc : insert i (((ck k).erase i).erase j) = (insert i ((ck k).erase i)).erase j := by
          ext m; simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [hmi, hmj, hne, hne.symm]
        rw [hc]
        by_cases h : j ∈ insert i ((ck k).erase i)
        · rw [hfl_er j _ h]; exact h4
        · rwa [Finset.erase_eq_of_notMem h]
      have hx0jA : insert j x0 ∈ A := by
        dsimp only [x0]
        by_cases h : j ∈ (ck k).erase i
        · rwa [Finset.insert_erase h]
        · rw [Finset.erase_eq_of_notMem h, hfl_in j _ h]; exact h3
      have hx0ijA : insert i (insert j x0) ∈ A := by
        dsimp only [x0]
        have hc : insert i (insert j (((ck k).erase i).erase j)) = insert j ((insert i ((ck k).erase i)).erase j) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [hmi, hmj, hne, hne.symm]
        rw [hc]
        by_cases h : j ∈ insert i ((ck k).erase i)
        · rwa [Finset.insert_erase h]
        · rw [Finset.erase_eq_of_notMem h, hfl_in j _ h]; exact h4
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx0A, ?_, hx0iA⟩, Finset.notMem_erase j _,
        Finset.mem_filter.mpr ⟨hx0jA, ?_, hx0ijA⟩⟩
      · intro h; exact Finset.notMem_erase i (ck k) (Finset.mem_of_mem_erase h)
      · intro h; exact Finset.notMem_erase i (ck k) (Finset.mem_of_mem_erase ((Finset.mem_insert.mp h).resolve_left hne))
    have hpos : 1 ≤ (edgeLows (edgeLows A i) j).card := Finset.card_pos.mpr ⟨x0, hx0_mem⟩
    have hle1 : (edgeLows (edgeLows A i) j).card ≤ 1 := (wheel_eq_stats A hW).2.1 i j hne.symm
    exact ⟨hne, by omega⟩
  have hsq_iff : ∀ i j : Fin n, sqAdj A i j ↔ ∃ k : Fin t, gAdj (cyc k).1 i j := by
    intro i j
    let S1 := Finset.univ.filter (fun m : Fin n => ∃ k : Fin t, gAdj (cyc k).1 i m)
    let S2 := Finset.univ.filter (sqAdj A i)
    have hsub : S1 ⊆ S2 := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, let ⟨k, hg⟩ := (Finset.mem_filter.mp hm).2; hsq_back k i m hg⟩
    have hS2_card : S2.card = 2 := (wheel_eq_stats A hW).2.2 i
    let k0 := blk i
    have hi0 : i ∈ (eP k0).1 := hblk_mem i
    have hsub0 : (eP k0).1.filter (fun m => gAdj (cyc k0).1 i m) ⊆ S1 := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, ⟨k0, (Finset.mem_filter.mp hm).2⟩⟩
    have h2le : 2 ≤ S1.card := by
      have hdeg := (cyc k0).2.2.2.1 i hi0
      calc 2 = ((eP k0).1.filter (fun m => gAdj (cyc k0).1 i m)).card := hdeg.symm
        _ ≤ S1.card := Finset.card_le_card hsub0
    have hS1_eq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hj_iff := congrArg (fun Z => j ∈ Z) hS1_eq
    simpa [S1, S2] using hj_iff.symm
  have hT_iff : ∀ k : Fin t, ∀ u : Fin N, (u, k) ∈ T.1 ↔ ∃ i ∈ (eP k).1, flipBit i (row u) ∈ A := by
    intro k u
    constructor
    · intro huk
      have hru : row u ∈ localWheel (eP k).1 (cyc k).1 (ck k) := by
        rw [hfiber_k k u huk]; exact hlw_shift k _ (bij k ⟨u, huk⟩).2
      unfold localWheel at hru
      rcases Finset.mem_union.mp hru with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · rw [Finset.mem_singleton.mp h1a]
          have hBne : (eP k).1.Nonempty := Finset.card_pos.mp (by have := (cyc k).2.1; dsimp only [eP]; omega)
          obtain ⟨i, hiB⟩ := hBne
          exact ⟨i, hiB, hlw_sub_A k (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiB, rfl⟩)))⟩
        · rcases Finset.mem_image.mp h1b with ⟨i, hiB, hEq⟩
          refine ⟨i, hiB, ?_⟩
          rw [← hEq, flipBit_invol]
          exact hlw_sub_A k (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
      · rcases Finset.mem_image.mp h2 with ⟨e, heE, hEq⟩
        have he1 := ((cyc k).2.2.1 e heE).2.1
        have he2 := ((cyc k).2.2.1 e heE).2.2
        refine ⟨e.1, he1, ?_⟩
        rw [← hEq, flipBit_invol]
        exact hlw_sub_A k (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, he2, rfl⟩)))
    · rintro ⟨i, hiB, hfA⟩
      rcases Finset.mem_image.mp hfA with ⟨u2, _, hu2⟩
      exact (hedge_mem k u u2 i hiB hu2).1
  have hc_eq : ∀ k : Fin t, ∀ hEB_sq : (∀ i ∈ (eP k).1, ∀ j ∈ (eP k).1, gAdj (cyc k).1 i j → sqAdj A i j),
      c ∩ (eP k).1 = (extract_block_center A hW (cyc k).2 hEB_sq).exists.choose ∩ (eP k).1 := by
    intro k hEB_sq
    let cB := (extract_block_center A hW (cyc k).2 hEB_sq).exists.choose
    have hcB := (extract_block_center A hW (cyc k).2 hEB_sq).exists.choose_spec
    have hck_mid : ∀ i ∈ (eP k).1, ck k ∈ midEdge A i := by
      intro i hiB
      have h0A : ck k ∈ A := hlw_sub_A k (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
      have hiA : flipBit i (ck k) ∈ A := hlw_sub_A k (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiB, rfl⟩)))
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h0A, hiA⟩, fun j hsq => ?_⟩
      obtain ⟨k', hg'⟩ := (hsq_iff i j).mp hsq
      have hiB' : i ∈ (eP k').1 := by
        rcases hg' with h1 | h2
        · exact ((cyc k').2.2.1 (i, j) h1).2.1
        · exact ((cyc k').2.2.1 (j, i) h2).2.2
      have hk' : k' = k := (hblk_eq k' i hiB').symm.trans (hblk_eq k i hiB)
      subst hk'
      have hjB : j ∈ (eP k').1 := by
        rcases hg' with h1 | h2
        · exact ((cyc k').2.2.1 (i, j) h1).2.2
        · exact ((cyc k').2.2.1 (j, i) h2).2.1
      have hjA : flipBit j (ck k') ∈ A := hlw_sub_A k' (by unfold localWheel; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjB, rfl⟩)))
      have hijA : flipBit i (flipBit j (ck k')) ∈ A := hlw_sub_A k' (by
        unfold localWheel; apply Finset.mem_union_right
        rcases hg' with h1 | h2
        · exact Finset.mem_image.mpr ⟨(i, j), h1, rfl⟩
        · exact Finset.mem_image.mpr ⟨(j, i), h2, by dsimp only; exact flipBit_comm j i (ck k')⟩)
      exact Finset.mem_filter.mpr ⟨h0A, hiA, hjA, hijA⟩
    have hBne : (eP k).1.Nonempty := Finset.card_pos.mp (by have := (cyc k).2.1; dsimp only [eP]; omega)
    obtain ⟨i1, hi1⟩ := hBne
    obtain ⟨i2, hi2f⟩ := Finset.card_pos.mp (by rw [(cyc k).2.2.2.1 i1 hi1]; omega :
      0 < ((eP k).1.filter (fun j => gAdj (cyc k).1 i1 j)).card)
    rcases Finset.mem_filter.mp hi2f with ⟨hi2, hg12⟩
    have hsq12 : sqAdj A i1 i2 := hEB_sq i1 hi1 i2 hi2 hg12
    have hcB_m1 : cB ∈ midEdge A i1 := by rw [hcB.2.2.1 i1 hi1]; exact Finset.mem_insert_self _ _
    have hcB_m2 : cB ∈ midEdge A i2 := by rw [hcB.2.2.1 i2 hi2]; exact Finset.mem_insert_self _ _
    have hck_eq_cB : ck k = cB :=
      (midEdge_inter_unique A hW hsq12).unique ⟨hck_mid i1 hi1, hck_mid i2 hi2⟩ ⟨hcB_m1, hcB_m2⟩
    rw [← hck_inter k, hck_eq_cB]
  exact ⟨hedge_mem, hsq_iff, hT_iff, hc_eq⟩

private lemma fwd_build {n : ℕ} (P : Finset (W n)) (hP : P ∈ partsN n)
    (cyc : ∀ k : Fin P.card,
      {E : Finset (Fin n × Fin n) // IsCycleOn (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1 E})
    (c : W n)
    (T : {E : Finset (Fin (2 * n + 1) × Fin P.card) //
      IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin P.card, degR E k = 2 * (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1.card + 1})
    (bij : ∀ k : Fin P.card, {u : Fin (2 * n + 1) // (u, k) ∈ T.1} ≃
      {s : W n // s ∈ localWheel (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1 (cyc k).1 (c ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1)}) :
    ∃ (row : Fin (2 * n + 1) → W n), Function.Injective row ∧ IsWheelSupport (Finset.univ.image row) ∧
      ∀ u : Fin (2 * n + 1), ∀ k : Fin P.card,
      row u ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1 =
      (bij k ⟨portalV T.2.1 k (Finset.mem_univ k) u (Finset.mem_univ u),
        (portalV_spec T.2.1 (Finset.mem_univ k) (Finset.mem_univ u)).2.1⟩).1 := by
  let N := 2 * n + 1
  let t := P.card
  let eP : Fin t ≃ P := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let blk : Fin n → Fin t := fun i => eP.symm ⟨(block_of_coord_unique hP i).exists.choose,
    (block_of_coord_unique hP i).exists.choose_spec.1⟩
  have hblk_mem : ∀ i : Fin n, i ∈ (eP (blk i)).1 := fun i => by
    dsimp only [blk]; simp [(block_of_coord_unique hP i).exists.choose_spec.2]
  have hblk_eq : ∀ (k : Fin t) (i : Fin n), i ∈ (eP k).1 → blk i = k := fun k i hik => by
    dsimp only [blk]
    have huniq := (block_of_coord_unique hP i).unique
      (block_of_coord_unique hP i).exists.choose_spec ⟨(eP k).2, hik⟩
    exact eP.symm_apply_eq.mpr (Subtype.ext huniq)
  let row : Fin N → W n := fun u =>
    Finset.univ.filter (fun i : Fin n =>
      i ∈ (bij (blk i) ⟨portalV T.2.1 (blk i) (Finset.mem_univ _) u (Finset.mem_univ _),
        (portalV_spec T.2.1 (Finset.mem_univ _) (Finset.mem_univ _)).2.1⟩).1)
  have hrow_inter : ∀ u : Fin N, ∀ k : Fin t,
      row u ∩ (eP k).1 = (bij k ⟨portalV T.2.1 k (Finset.mem_univ k) u (Finset.mem_univ u),
        (portalV_spec T.2.1 (Finset.mem_univ k) (Finset.mem_univ u)).2.1⟩).1 := by
    intro u k
    have hsubB : (bij k ⟨portalV T.2.1 k (Finset.mem_univ k) u (Finset.mem_univ u),
        (portalV_spec T.2.1 (Finset.mem_univ k) (Finset.mem_univ u)).2.1⟩).1 ⊆ (eP k).1 :=
      (card_localWheel (cyc k).2 (c ∩ (eP k).1)).2.1 Finset.inter_subset_right _ (bij k _).2
    ext i
    simp only [row, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi1, hik⟩
      have hb := hblk_eq k i hik
      subst hb; exact hi1
    · intro hik
      have hiB := hsubB hik
      have hb := hblk_eq k i hiB
      subst hb; exact ⟨hik, hiB⟩
  have hinj : Function.Injective row := by
    intro u1 u2 hEq
    by_contra hne
    obtain ⟨k, _, hsep⟩ := bipTree_sep T.2.1 (Finset.mem_univ u1) (Finset.mem_univ u2) hne
    have hp_ne : portalV T.2.1 k (Finset.mem_univ k) u1 (Finset.mem_univ u1) ≠
        portalV T.2.1 k (Finset.mem_univ k) u2 (Finset.mem_univ u2) := fun h =>
      hsep ((portalV_reach_iff T.2.1 (Finset.mem_univ k) (Finset.mem_univ u1) (Finset.mem_univ u2)).mp h)
    have h1 := hrow_inter u1 k
    have h2 := hrow_inter u2 k
    rw [hEq] at h1
    have hbij_eq := Subtype.ext (h1.symm.trans h2)
    exact hp_ne (congrArg Subtype.val ((bij k).injective hbij_eq))
  have hWheel : IsWheelSupport (Finset.univ.image row) := by
    refine ⟨by rw [Finset.card_image_of_injective _ hinj]; simp [N], fun i => ?_⟩
    let k := blk i
    have hiB : i ∈ (eP k).1 := hblk_mem i
    have hdeg_pos : 1 ≤ degR T.1 k := bipTree_degR_pos T.2.1 (Finset.mem_univ k)
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp hdeg_pos
    rcases mem_filter_any.mp he0 with ⟨he0T, he0k⟩
    let u0 := e0.1
    have hu0k : (u0, k) ∈ T.1 := by rwa [← he0k]
    let outMask : W n := row u0 \ (eP k).1
    have hfiber : ∀ u : Fin N, ∀ huk : (u, k) ∈ T.1,
        row u = (bij k ⟨u, huk⟩).1 ∪ outMask := by
      intro u huk
      have hself : portalV T.2.1 k (Finset.mem_univ k) u (Finset.mem_univ u) = u :=
        portalV_eq_of_mem T.2.1 (Finset.mem_univ k) (Finset.mem_univ u) huk
      have hin : row u ∩ (eP k).1 = (bij k ⟨u, huk⟩).1 := by
        rw [hrow_inter u k]
        congr 2; exact Subtype.ext hself
      have hout : row u \ (eP k).1 = outMask := by
        ext j
        simp only [outMask, Finset.mem_sdiff]
        by_cases hjk : j ∈ (eP k).1
        · simp [hjk]
        · simp only [hjk, not_false_eq_true, and_true]
          let k' := blk j
          have hjk' : j ∈ (eP k').1 := hblk_mem j
          have hkk' : k' ≠ k := fun h => hjk (h ▸ hjk')
          have hr_uu0 : Relation.ReflTransGen (bipAdj (T.1.filter (fun e => e.2 ≠ k'))) (.inl u) (.inl u0) :=
            bip_two_step (Finset.mem_filter.mpr ⟨huk, hkk'.symm⟩) (Finset.mem_filter.mpr ⟨hu0k, hkk'.symm⟩)
          have hp_eq := portalV_eq_of_reach T.2.1 (Finset.mem_univ k') (Finset.mem_univ u) (Finset.mem_univ u0) hr_uu0
          have hi1 := congrArg (fun z => j ∈ z) (hrow_inter u k')
          have hi2 := congrArg (fun z => j ∈ z) (hrow_inter u0 k')
          have heq_b : (bij k' ⟨portalV T.2.1 k' (Finset.mem_univ k') u (Finset.mem_univ u),
              (portalV_spec T.2.1 (Finset.mem_univ k') (Finset.mem_univ u)).2.1⟩).1 =
              (bij k' ⟨portalV T.2.1 k' (Finset.mem_univ k') u0 (Finset.mem_univ u0),
              (portalV_spec T.2.1 (Finset.mem_univ k') (Finset.mem_univ u0)).2.1⟩).1 := by
            congr 2; exact Subtype.ext hp_eq
          simp only [Finset.mem_inter, hjk', and_true] at hi1 hi2
          rw [hi1, heq_b, ← hi2]
      ext j; by_cases hjk : j ∈ (eP k).1
      · have := congrArg (fun z => j ∈ z) hin
        simp only [Finset.mem_inter, hjk, and_true] at this
        have hno : j ∉ outMask := fun h => (Finset.mem_sdiff.mp h).2 hjk
        simp [this, hno]
      · have := congrArg (fun z => j ∈ z) hout
        simp only [Finset.mem_sdiff, hjk, not_false_eq_true, and_true] at this
        have hno : j ∉ (bij k ⟨u, huk⟩).1 := fun h => hjk ((card_localWheel (cyc k).2 _).2.1 Finset.inter_subset_right _ (bij k _).2 h)
        simp [this, hno]
    have himg_sub : (localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)).image (fun s => s ∪ outMask) ⊆ Finset.univ.image row := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      let u := (bij k).symm ⟨s, hs⟩
      have hrow_u := hfiber u.1 u.2
      have hbu : (bij k u).1 = s := congrArg Subtype.val ((bij k).apply_symm_apply ⟨s, hs⟩)
      rw [hbu] at hrow_u
      exact Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, hrow_u⟩
    have hlow_sub : (edgeLows (localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)) i).image (fun s => s ∪ outMask) ⊆
        edgeLows (Finset.univ.image row) i := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      rcases Finset.mem_filter.mp hs with ⟨hsW, hni, hisW⟩
      have hnio : i ∉ outMask := fun h => (Finset.mem_sdiff.mp h).2 hiB
      refine Finset.mem_filter.mpr ⟨himg_sub (Finset.mem_image_of_mem _ hsW),
        fun h => (Finset.mem_union.mp h).elim hni hnio, ?_⟩
      rw [← Finset.insert_union]
      exact himg_sub (Finset.mem_image_of_mem _ hisW)
    have hinj_un : Set.InjOn (fun s : W n => s ∪ outMask) (edgeLows (localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)) i) := by
      intro s1 h1 s2 h2 hEq
      have hs1 := (card_localWheel (cyc k).2 _).2.1 Finset.inter_subset_right s1 (Finset.mem_filter.mp h1).1
      have hs2 := (card_localWheel (cyc k).2 _).2.1 Finset.inter_subset_right s2 (Finset.mem_filter.mp h2).1
      have hd1 : Disjoint s1 outMask := Finset.disjoint_of_subset_left hs1 Finset.disjoint_sdiff
      have hd2 : Disjoint s2 outMask := Finset.disjoint_of_subset_left hs2 Finset.disjoint_sdiff
      have := congrArg (fun z => z \ outMask) hEq
      rwa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] at this
    have hc3 := (card_localWheel (cyc k).2 (c ∩ (eP k).1)).2.2.1 i hiB
    calc 3 ≤ (edgeLows (localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)) i).card := hc3
      _ = ((edgeLows (localWheel (eP k).1 (cyc k).1 (c ∩ (eP k).1)) i).image (fun s => s ∪ outMask)).card :=
          (Finset.card_image_of_injOn hinj_un).symm
      _ ≤ (edgeLows (Finset.univ.image row) i).card := Finset.card_le_card hlow_sub
  exact ⟨row, hinj, hWheel, hrow_inter⟩

private noncomputable def toFunW {n : ℕ} :
    (Σ P : {P : Finset (W n) // P ∈ partsN n}, LabType P.1) →
    (Σ A : {A : Finset (W n) // IsWheelSupport A}, Fin (2 * n + 1) ≃ A.1)
  | ⟨⟨P, hP⟩, ⟨cyc, c, T, bij⟩⟩ =>
    ⟨⟨Finset.univ.image (fwd_build P hP cyc c T bij).choose, (fwd_build P hP cyc c T bij).choose_spec.2.1⟩,
      Equiv.ofBijective (fun u => ⟨(fwd_build P hP cyc c T bij).choose u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
        ⟨fun a b h => (fwd_build P hP cyc c T bij).choose_spec.1 (congrArg Subtype.val h),
         fun x => by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp x.2
          exact ⟨u, Subtype.ext hu⟩⟩⟩

private lemma toFunW_spec {n : ℕ} (P : Finset (W n)) (hP : P ∈ partsN n)
    (cyc : ∀ k : Fin P.card,
      {E : Finset (Fin n × Fin n) // IsCycleOn (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1 E})
    (c : W n)
    (T : {E : Finset (Fin (2 * n + 1) × Fin P.card) //
      IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin P.card, degR E k = 2 * (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1.card + 1})
    (bij : ∀ k : Fin P.card, {u : Fin (2 * n + 1) // (u, k) ∈ T.1} ≃
      {s : W n // s ∈ localWheel (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1 (cyc k).1 (c ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P.card ≃ P) k).1)}) :
    (toFunW ⟨⟨P, hP⟩, ⟨cyc, c, T, bij⟩⟩).1.1 = Finset.univ.image (fwd_build P hP cyc c T bij).choose ∧
    ∀ u, ((toFunW ⟨⟨P, hP⟩, ⟨cyc, c, T, bij⟩⟩).2 u).1 = (fwd_build P hP cyc c T bij).choose u :=
  ⟨rfl, fun _ => rfl⟩

private lemma sigmaW_ext {n : ℕ} {x y : Σ A : {A : Finset (W n) // IsWheelSupport A}, Fin (2 * n + 1) ≃ A.1}
    (h1 : x.1.1 = y.1.1) (h2 : ∀ u, (x.2 u).1 = (y.2 u).1) : x = y := by
  obtain ⟨⟨A1, hA1⟩, f1⟩ := x
  obtain ⟨⟨A2, hA2⟩, f2⟩ := y
  dsimp only at h1 h2
  subst h1
  have hf : f1 = f2 := Equiv.ext (fun u => Subtype.ext (h2 u))
  subst hf
  rfl

private lemma sigmaW_inj {n : ℕ} {x y : Σ A : {A : Finset (W n) // IsWheelSupport A}, Fin (2 * n + 1) ≃ A.1}
    (h : x = y) : x.1.1 = y.1.1 ∧ ∀ u, (x.2 u).1 = (y.2 u).1 := by
  subst h; exact ⟨rfl, fun _ => rfl⟩

private lemma back_build {n : ℕ} (hn : 3 ≤ n) (A : {A : Finset (W n) // IsWheelSupport A}) (σ : Fin (2 * n + 1) ≃ A.1) :
    ∃ x, toFunW x = ⟨A, σ⟩ := by
  obtain ⟨A, hWheel⟩ := A
  let N := 2 * n + 1
  let G := sqGraph A
  have hG_ord : ∀ e ∈ G, e.1 < e.2 := fun e he => (Finset.mem_filter.mp he).2.1
  have hG_deg : ∀ i : Fin n, (Finset.univ.filter (fun j => gAdj G i j)).card = 2 := fun i => by
    have h1 : Finset.univ.filter (fun j => gAdj G i j) = Finset.univ.filter (sqAdj A i) := by
      ext j; simp [G, sqGraph_gAdj]
    rw [h1]; exact (wheel_eq_stats A hWheel).2.2 i
  obtain ⟨hP_mem, hP_cyc, hcomp_mem, hG_blocks⟩ := two_reg_decomp G hG_ord hG_deg
  let P : Finset (W n) := Finset.univ.image (fun i : Fin n => Finset.univ.filter (fun j => Relation.ReflTransGen (gAdj G) i j))
  let t := P.card
  let eP : Fin t ≃ P := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let cyc : ∀ k : Fin t, {E : Finset (Fin n × Fin n) // IsCycleOn (eP k).1 E} := fun k =>
    ⟨G.filter (fun e => e.1 ∈ (eP k).1 ∧ e.2 ∈ (eP k).1), hP_cyc (eP k).1 (eP k).2⟩
  have hEB_sq : ∀ k : Fin t, ∀ i ∈ (eP k).1, ∀ j ∈ (eP k).1, gAdj (cyc k).1 i j → sqAdj A i j := by
    intro k i _ j _ h
    rw [← sqGraph_gAdj]
    rcases h with h | h
    · exact Or.inl (Finset.mem_filter.mp h).1
    · exact Or.inr (Finset.mem_filter.mp h).1
  let cBlk : Fin t → W n := fun k =>
    (extract_block_center A hWheel (cyc k).2 (hEB_sq k)).exists.choose
  have hcBlk_sp : ∀ k : Fin t,
      cBlk k ∈ A ∧ localWheel (eP k).1 (cyc k).1 (cBlk k) ⊆ A ∧
      (∀ i ∈ (eP k).1, midEdge A i = {cBlk k, flipBit i (cBlk k)}) ∧
      (∀ i ∈ (eP k).1, eSet A i ⊆ localWheel (eP k).1 (cyc k).1 (cBlk k)) := fun k =>
    (extract_block_center A hWheel (cyc k).2 (hEB_sq k)).exists.choose_spec
  let cGlobal : W n := Finset.univ.filter (fun i : Fin n =>
    ∃ k : Fin t, i ∈ (eP k).1 ∧ i ∈ cBlk k)
  have hcGlobal_inter : ∀ k : Fin t, cGlobal ∩ (eP k).1 = cBlk k ∩ (eP k).1 := by
    intro k; ext i; simp only [cGlobal, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k', hik', hic'⟩, hik⟩
      have hkk' : k' = k := eP.injective (Subtype.ext ((block_of_coord_unique hP_mem i).unique
        ⟨(eP k').2, hik'⟩ ⟨(eP k).2, hik⟩))
      subst hkk'; exact ⟨hic', hik⟩
    · rintro ⟨hic, hik⟩; exact ⟨⟨k, hik, hic⟩, hik⟩
  let T_edges : Finset (Fin N × Fin t) :=
    Finset.univ.filter (fun p => (σ p.1).1 ∈ localWheel (eP p.2).1 (cyc p.2).1 (cBlk p.2))
  have hdegR_T : ∀ k : Fin t, degR T_edges k = 2 * (eP k).1.card + 1 := by
    intro k
    unfold degR
    refine Eq.trans (Finset.card_bij (t := localWheel (eP k).1 (cyc k).1 (cBlk k))
      (fun e _ => (σ e.1).1)
      (fun e he => by
        rcases mem_filter_any.mp he with ⟨heT, hek⟩
        have := (Finset.mem_filter.mp heT).2
        rwa [hek] at this)
      (fun e1 h1 e2 h2 hEq => by
        have hk1 := (mem_filter_any.mp h1).2
        have hk2 := (mem_filter_any.mp h2).2
        exact Prod.ext (σ.injective (Subtype.ext hEq)) (hk1.trans hk2.symm))
      (fun x hx => by
        have hxA : x ∈ A := (hcBlk_sp k).2.1 hx
        refine ⟨(σ.symm ⟨x, hxA⟩, k), mem_filter_any.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, rfl⟩,
          by simp⟩)) (card_localWheel (cyc k).2 (cBlk k)).1
  have hT_card : T_edges.card + 1 = N + t := by
    have hsum := sum_degR (L := (Finset.univ : Finset (Fin N))) (R := (Finset.univ : Finset (Fin t)))
      (E := T_edges) (Finset.subset_univ _)
    rw [← hsum, Finset.sum_congr rfl (fun k _ => hdegR_T k)]
    have h1 : (∑ k : Fin t, (eP k).1.card) = n := by
      have := Fintype.sum_equiv eP (fun k => (eP k).1.card) (fun B : P => B.1.card) (fun _ => rfl)
      rw [this, Finset.univ_eq_attach, Finset.sum_attach P Finset.card, parts_sum_card hP_mem]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    dsimp only [N, t]; omega
  have hT_tree : IsBipTree (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin t)) T_edges := by
    have ht_pos : 1 ≤ t := by
      have hsum := parts_sum_card hP_mem
      by_contra h0; have ht0 : P.card = 0 := by omega
      dsimp only [P] at ht0
      rw [Finset.card_eq_zero.mp ht0] at hsum; simp at hsum; omega
    refine ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, ⟨⟨0, ht_pos⟩, Finset.mem_univ _⟩,
      Finset.subset_univ _, by simpa [N, t] using hT_card, ?_⟩
    have hreachL : ∀ u1 u2 : Fin N, Relation.ReflTransGen (bipAdj T_edges) (.inl u1) (.inl u2) := by
      intro u1 u2
      have hq := wheel_qAdj_connected A hWheel (σ u1).1 (σ u1).2 (σ u2).1 (σ u2).2
      have hlift : ∀ x y : W n, (hx : x ∈ A) → (hy : y ∈ A) →
          Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ ∃ i : Fin n, b = flipBit i a) x y →
          Relation.ReflTransGen (bipAdj T_edges) (.inl (σ.symm ⟨x, hx⟩)) (.inl (σ.symm ⟨y, hy⟩)) := by
        intro x y hx hy hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | @tail y z hxy hyz ih =>
          rcases hyz with ⟨hyA, hzA, i, rfl⟩
          refine Relation.ReflTransGen.trans (ih hyA) ?_
          obtain ⟨B, hBP, hiB⟩ := (Finset.mem_filter.mp hP_mem).2.2.2 i
          let k := eP.symm ⟨B, hBP⟩
          have hiBk : i ∈ (eP k).1 := by simpa [k] using hiB
          have hy_e : y ∈ eSet A i := Finset.mem_filter.mpr ⟨hyA, hzA⟩
          have hz_e : flipBit i y ∈ eSet A i := Finset.mem_filter.mpr ⟨hzA, by rwa [flipBit_invol]⟩
          have hyW : y ∈ localWheel (eP k).1 (cyc k).1 (cBlk k) := (hcBlk_sp k).2.2.2 i hiBk hy_e
          have hzW : flipBit i y ∈ localWheel (eP k).1 (cyc k).1 (cBlk k) := (hcBlk_sp k).2.2.2 i hiBk hz_e
          have he1 : (σ.symm ⟨y, hyA⟩, k) ∈ T_edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hyW⟩
          have he2 : (σ.symm ⟨flipBit i y, hzA⟩, k) ∈ T_edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hzW⟩
          exact bip_two_step he1 he2
      simpa using hlift (σ u1).1 (σ u2).1 (σ u1).2 (σ u2).2 hq
    have hreachR : ∀ k : Fin t, ∃ u : Fin N, (u, k) ∈ T_edges := fun k => by
      refine ⟨σ.symm ⟨cBlk k, (hcBlk_sp k).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [localWheel]
    intro x _ y _
    cases x with
    | inl u1 =>
      cases y with
      | inl u2 => exact hreachL u1 u2
      | inr k2 =>
        obtain ⟨u2, hu2⟩ := hreachR k2
        exact Relation.ReflTransGen.tail (hreachL u1 u2) (hu2 : bipAdj T_edges (.inl u2) (.inr k2))
    | inr k1 =>
      obtain ⟨u1, hu1⟩ := hreachR k1
      have hu1' : bipAdj T_edges (.inr k1) (.inl u1) := hu1
      cases y with
      | inl u2 => exact Relation.ReflTransGen.head hu1' (hreachL u1 u2)
      | inr k2 =>
        obtain ⟨u2, hu2⟩ := hreachR k2
        have hu2' : bipAdj T_edges (.inl u2) (.inr k2) := hu2
        exact Relation.ReflTransGen.head hu1' (Relation.ReflTransGen.tail (hreachL u1 u2) hu2')
  have hlocal_inter : ∀ k : Fin t, ∀ x ∈ localWheel (eP k).1 (cyc k).1 (cBlk k),
      x ∩ (eP k).1 ∈ localWheel (eP k).1 (cyc k).1 (cGlobal ∩ (eP k).1) := by
    intro k x hx
    rw [hcGlobal_inter k]
    have hflip_inter : ∀ (i : Fin n) (y : W n), i ∈ (eP k).1 →
        flipBit i y ∩ (eP k).1 = flipBit i (y ∩ (eP k).1) := by
      intro i y hi; ext j; simp only [Finset.mem_inter, mem_flipBit]
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
    unfold localWheel at hx ⊢
    rcases Finset.mem_union.mp hx with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · rw [Finset.mem_singleton.mp h0]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · rcases Finset.mem_image.mp h1 with ⟨i, hiB, rfl⟩
        rw [hflip_inter i (cBlk k) hiB]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiB))
    · rcases Finset.mem_image.mp h2 with ⟨e, heE, rfl⟩
      have he1 := ((cyc k).2.2.1 e heE).2.1
      have he2 := ((cyc k).2.2.1 e heE).2.2
      rw [hflip_inter e.1 _ he1, hflip_inter e.2 _ he2]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ heE)
  let bij : ∀ k : Fin t, {u : Fin N // (u, k) ∈ T_edges} ≃
      {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (cGlobal ∩ (eP k).1)} := fun k =>
    let f0 : {u : Fin N // (u, k) ∈ T_edges} → {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (cGlobal ∩ (eP k).1)} :=
      fun u => ⟨(σ u.1).1 ∩ (eP k).1, hlocal_inter k (σ u.1).1 (Finset.mem_filter.mp u.2).2⟩
    have hf0_inj : Function.Injective f0 := by
      rintro ⟨u1, hu1⟩ ⟨u2, hu2⟩ hEq
      have h1W := (Finset.mem_filter.mp hu1).2
      have h2W := (Finset.mem_filter.mp hu2).2
      have hEq' : (σ u1).1 ∩ (eP k).1 = (σ u2).1 ∩ (eP k).1 := congrArg Subtype.val hEq
      have hfull : (σ u1).1 = (σ u2).1 := by
        ext i
        by_cases hik : i ∈ (eP k).1
        · have := congrArg (fun z => i ∈ z) hEq'
          simpa [Finset.mem_inter, hik] using this
        · have ha := (card_localWheel (cyc k).2 (cBlk k)).2.2.2 (σ u1).1 h1W i hik
          have hb := (card_localWheel (cyc k).2 (cBlk k)).2.2.2 (σ u2).1 h2W i hik
          exact ha.trans hb.symm
      exact Subtype.ext (σ.injective (Subtype.ext hfull))
    have hcard_eq : Fintype.card {u : Fin N // (u, k) ∈ T_edges} =
        Fintype.card {s : W n // s ∈ localWheel (eP k).1 (cyc k).1 (cGlobal ∩ (eP k).1)} := by
      rw [Fintype.card_coe, (card_localWheel (cyc k).2 _).1, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter (fun u : Fin N => (u, k) ∈ T_edges)).card = degR T_edges k := by
        unfold degR
        refine Finset.card_bij (fun u _ => (u, k))
          (fun u hu => mem_filter_any.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩)
          (fun _ _ _ _ h => congrArg Prod.fst h)
          (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← (mem_filter_any.mp he).2]; exact (mem_filter_any.mp he).1⟩,
            Prod.ext rfl (mem_filter_any.mp he).2.symm⟩)
      rw [hfilt, hdegR_T k]
    Equiv.ofBijective f0 ((Fintype.bijective_iff_injective_and_card f0).mpr ⟨hf0_inj, hcard_eq⟩)
  obtain ⟨row, hrow_def⟩ : ∃ r, r = (fwd_build P hP_mem cyc cGlobal ⟨T_edges, hT_tree, hdegR_T⟩ bij).choose := ⟨_, rfl⟩
  have hsp := (fwd_build P hP_mem cyc cGlobal ⟨T_edges, hT_tree, hdegR_T⟩ bij).choose_spec
  rw [← hrow_def] at hsp
  have hrow_eq : ∀ u : Fin N, row u = (σ u).1 := by
    intro u
    ext i
    obtain ⟨B, hBP, hiB⟩ := (Finset.mem_filter.mp hP_mem).2.2.2 i
    let k := eP.symm ⟨B, hBP⟩
    have hiBk : i ∈ (eP k).1 := by simpa [k] using hiB
    have h1 := congrArg (fun z => i ∈ z) (hsp.2.2 u k)
    simp only [Finset.mem_inter, eP] at h1
    dsimp only [eP] at hiBk
    simp only [hiBk, and_true] at h1
    rw [h1]
    set v := portalV hT_tree k (Finset.mem_univ k) u (Finset.mem_univ u)
    have hv_sp := portalV_spec hT_tree (Finset.mem_univ k) (Finset.mem_univ u)
    change i ∈ (σ v).1 ∩ (eP k).1 ↔ i ∈ (σ u).1
    simp only [eP, Finset.mem_inter, hiBk, and_true]
    have hstep_u : ∀ z : Sum (Fin N) (Fin t),
        Relation.ReflTransGen (bipAdj (T_edges.filter (fun e => e.2 ≠ k))) (.inl u) z →
        match z with
        | .inl u' => (i ∈ (σ u).1 ↔ i ∈ (σ u').1)
        | .inr k' => (k' ≠ k ∧ (i ∈ (σ u).1 ↔ i ∈ cBlk k')) := by
      intro z hrz
      induction hrz with
      | refl => exact Iff.rfl
      | @tail y z _ hyz ih =>
        rcases y with y | y <;> rcases z with z | z
        · exact absurd hyz id
        · have hyz' : (y, z) ∈ T_edges.filter (fun e => e.2 ≠ k) := hyz
          rcases mem_filter_any.mp hyz' with ⟨heT, hnek⟩
          have huW := (Finset.mem_filter.mp heT).2
          have hni : i ∉ (eP z).1 := fun hm =>
            hnek (eP.injective (Subtype.ext ((block_of_coord_unique hP_mem i).unique
              ⟨(eP z).2, hm⟩ ⟨(eP k).2, hiBk⟩)))
          have hconst := (card_localWheel (cyc z).2 (cBlk z)).2.2.2 _ huW i hni
          exact ⟨hnek, (ih : i ∈ (σ u).1 ↔ i ∈ (σ y).1).trans hconst⟩
        · have hyz' : (z, y) ∈ T_edges.filter (fun e => e.2 ≠ k) := hyz
          rcases mem_filter_any.mp hyz' with ⟨heT, hnek⟩
          have huW := (Finset.mem_filter.mp heT).2
          have hni : i ∉ (eP y).1 := fun hm =>
            hnek (eP.injective (Subtype.ext ((block_of_coord_unique hP_mem i).unique
              ⟨(eP y).2, hm⟩ ⟨(eP k).2, hiBk⟩)))
          have hconst := (card_localWheel (cyc y).2 (cBlk y)).2.2.2 _ huW i hni
          exact (ih : y ≠ k ∧ (i ∈ (σ u).1 ↔ i ∈ cBlk y)).2.trans hconst.symm
        · exact absurd hyz id
    exact (hstep_u (.inl v) hv_sp.2.2).symm
  have hA_eq : Finset.univ.image row = A := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow_eq]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ (σ u).2, fun hx => ⟨σ.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨⟨⟨P, hP_mem⟩, ⟨cyc, cGlobal, ⟨T_edges, hT_tree, hdegR_T⟩, bij⟩⟩, ?_⟩
  obtain ⟨hs1, hs2⟩ := toFunW_spec P hP_mem cyc cGlobal ⟨T_edges, hT_tree, hdegR_T⟩ bij
  refine sigmaW_ext ?_ ?_
  · rw [hs1, ← hrow_def]; exact hA_eq
  · intro u; rw [hs2, ← hrow_def]; exact hrow_eq u


private lemma labType_eq_of_rows {n : ℕ} (P1 : Finset (W n)) (hP1 : P1 ∈ partsN n)
    (cyc1 : ∀ k : Fin P1.card,
      {E : Finset (Fin n × Fin n) // IsCycleOn (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P1.card ≃ P1) k).1 E})
    (c1 : W n)
    (T1 : {E : Finset (Fin (2 * n + 1) × Fin P1.card) //
      IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin P1.card, degR E k = 2 * (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P1.card ≃ P1) k).1.card + 1})
    (bij1 : ∀ k : Fin P1.card, {u : Fin (2 * n + 1) // (u, k) ∈ T1.1} ≃
      {s : W n // s ∈ localWheel (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P1.card ≃ P1) k).1 (cyc1 k).1 (c1 ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P1.card ≃ P1) k).1)})
    (P2 : Finset (W n)) (hP2 : P2 ∈ partsN n)
    (cyc2 : ∀ k : Fin P2.card,
      {E : Finset (Fin n × Fin n) // IsCycleOn (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P2.card ≃ P2) k).1 E})
    (c2 : W n)
    (T2 : {E : Finset (Fin (2 * n + 1) × Fin P2.card) //
      IsBipTree Finset.univ Finset.univ E ∧ ∀ k : Fin P2.card, degR E k = 2 * (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P2.card ≃ P2) k).1.card + 1})
    (bij2 : ∀ k : Fin P2.card, {u : Fin (2 * n + 1) // (u, k) ∈ T2.1} ≃
      {s : W n // s ∈ localWheel (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P2.card ≃ P2) k).1 (cyc2 k).1 (c2 ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P2.card ≃ P2) k).1)})
    (row : Fin (2 * n + 1) → W n) (hW : IsWheelSupport (Finset.univ.image row))
    (hs1 : ∀ u : Fin (2 * n + 1), ∀ k : Fin P1.card,
      row u ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P1.card ≃ P1) k).1 =
      (bij1 k ⟨portalV T1.2.1 k (Finset.mem_univ k) u (Finset.mem_univ u),
        (portalV_spec T1.2.1 (Finset.mem_univ k) (Finset.mem_univ u)).2.1⟩).1)
    (hs2 : ∀ u : Fin (2 * n + 1), ∀ k : Fin P2.card,
      row u ∩ (((Fintype.equivFinOfCardEq (by simp)).symm : Fin P2.card ≃ P2) k).1 =
      (bij2 k ⟨portalV T2.2.1 k (Finset.mem_univ k) u (Finset.mem_univ u),
        (portalV_spec T2.2.1 (Finset.mem_univ k) (Finset.mem_univ u)).2.1⟩).1) :
    (⟨⟨P1, hP1⟩, ⟨cyc1, c1, T1, bij1⟩⟩ : Σ P : {P : Finset (W n) // P ∈ partsN n}, LabType P.1) =
      ⟨⟨P2, hP2⟩, ⟨cyc2, c2, T2, bij2⟩⟩ := by
  have hrec1 := recover_labType_props P1 hP1 cyc1 c1 T1 bij1 row hW hs1
  have hrec2 := recover_labType_props P2 hP2 cyc2 c2 T2 bij2 row hW hs2
  have hP_eq : P1 = P2 := by
    let eP1 : Fin P1.card ≃ P1 := (Fintype.equivFinOfCardEq (by simp)).symm
    let eP2 : Fin P2.card ≃ P2 := (Fintype.equivFinOfCardEq (by simp)).symm
    have hsq12 : ∀ i j : Fin n, (∃ k1, gAdj (cyc1 k1).1 i j) ↔ (∃ k2, gAdj (cyc2 k2).1 i j) := by
      intro i j
      rw [← hrec1.2.1 i j, hrec2.2.1 i j]
    have hsub_block : ∀ (Pa Pb : Finset (W n)) (hPa : Pa ∈ partsN n) (hPb : Pb ∈ partsN n)
        (cyca : ∀ k : Fin Pa.card, {E : Finset (Fin n × Fin n) // IsCycleOn (((Fintype.equivFinOfCardEq (by simp)).symm : Fin Pa.card ≃ Pa) k).1 E})
        (cycb : ∀ k : Fin Pb.card, {E : Finset (Fin n × Fin n) // IsCycleOn (((Fintype.equivFinOfCardEq (by simp)).symm : Fin Pb.card ≃ Pb) k).1 E}),
        (∀ i j : Fin n, (∃ ka, gAdj (cyca ka).1 i j) ↔ (∃ kb, gAdj (cycb kb).1 i j)) →
        ∀ Ba ∈ Pa, ∀ Bb ∈ Pb, (∃ i0, i0 ∈ Ba ∧ i0 ∈ Bb) → Ba ⊆ Bb := by
      intro Pa Pb hPa hPb cyca cycb hiff Ba hBa Bb hBb ⟨i0, hi0a, hi0b⟩
      let ePa : Fin Pa.card ≃ Pa := (Fintype.equivFinOfCardEq (by simp)).symm
      let ePb : Fin Pb.card ≃ Pb := (Fintype.equivFinOfCardEq (by simp)).symm
      let ka := ePa.symm ⟨Ba, hBa⟩
      let kb := ePb.symm ⟨Bb, hBb⟩
      have hBa_eq : (ePa ka).1 = Ba := by simp [ka]
      have hBb_eq : (ePb kb).1 = Bb := by simp [kb]
      intro x hx
      have hreach : Relation.ReflTransGen (gAdj (cyca ka).1) i0 x := by
        have := (cyca ka).2.2.2.2 i0 (hBa_eq.symm ▸ hi0a) x (hBa_eq.symm ▸ hx)
        exact this
      have hstay : ∀ y, Relation.ReflTransGen (gAdj (cyca ka).1) i0 y → y ∈ Bb := by
        intro y hr
        induction hr with
        | refl => exact hi0b
        | @tail u v _ huv ih =>
          obtain ⟨kb', hgb'⟩ := (hiff u v).mp ⟨ka, huv⟩
          have hu_in : u ∈ (ePb kb').1 := by
            rcases hgb' with h1 | h2
            · exact ((cycb kb').2.2.1 (u, v) h1).2.1
            · exact ((cycb kb').2.2.1 (v, u) h2).2.2
          have hv_in : v ∈ (ePb kb').1 := by
            rcases hgb' with h1 | h2
            · exact ((cycb kb').2.2.1 (u, v) h1).2.2
            · exact ((cycb kb').2.2.1 (v, u) h2).2.1
          have hBeq : (ePb kb').1 = Bb := (block_of_coord_unique hPb u).unique ⟨(ePb kb').2, hu_in⟩ ⟨hBb, ih⟩
          exact hBeq ▸ hv_in
      exact hstay x hreach
    ext B
    constructor
    · intro hB1
      have hBne : B.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hP1).2.1 B hB1; omega)
      obtain ⟨i0, hi0⟩ := hBne
      obtain ⟨B2, hB2, hi02⟩ := (Finset.mem_filter.mp hP2).2.2.2 i0
      have h12 : B ⊆ B2 := hsub_block P1 P2 hP1 hP2 cyc1 cyc2 hsq12 B hB1 B2 hB2 ⟨i0, hi0, hi02⟩
      have h21 : B2 ⊆ B := hsub_block P2 P1 hP2 hP1 cyc2 cyc1 (fun i j => (hsq12 i j).symm) B2 hB2 B hB1 ⟨i0, hi02, hi0⟩
      exact (Finset.Subset.antisymm h12 h21) ▸ hB2
    · intro hB2
      have hBne : B.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hP2).2.1 B hB2; omega)
      obtain ⟨i0, hi0⟩ := hBne
      obtain ⟨B1, hB1, hi01⟩ := (Finset.mem_filter.mp hP1).2.2.2 i0
      have h21 : B ⊆ B1 := hsub_block P2 P1 hP2 hP1 cyc2 cyc1 (fun i j => (hsq12 i j).symm) B hB2 B1 hB1 ⟨i0, hi0, hi01⟩
      have h12 : B1 ⊆ B := hsub_block P1 P2 hP1 hP2 cyc1 cyc2 hsq12 B1 hB1 B hB2 ⟨i0, hi01, hi0⟩
      exact (Finset.Subset.antisymm h21 h12) ▸ hB1
  subst hP_eq
  let eP : Fin P1.card ≃ P1 := (Fintype.equivFinOfCardEq (by simp)).symm
  have hcyc_eq : cyc1 = cyc2 := by
    funext k; apply Subtype.ext; ext e
    have hmem_iff : ∀ (cy : ∀ k' : Fin P1.card, {E : Finset (Fin n × Fin n) // IsCycleOn (eP k').1 E}),
        (∀ i j : Fin n, sqAdj (Finset.univ.image row) i j ↔ ∃ k', gAdj (cy k').1 i j) →
        (e ∈ (cy k).1 ↔ e.1 < e.2 ∧ e.1 ∈ (eP k).1 ∧ e.2 ∈ (eP k).1 ∧ sqAdj (Finset.univ.image row) e.1 e.2) := by
      intro cy hsq_c
      constructor
      · intro he
        have hord := (cy k).2.2.1 e he
        exact ⟨hord.1, hord.2.1, hord.2.2, (hsq_c e.1 e.2).mpr ⟨k, Or.inl (by rwa [Prod.mk.eta])⟩⟩
      · rintro ⟨hlt, h1B, _, hsq⟩
        obtain ⟨k', hg'⟩ := (hsq_c e.1 e.2).mp hsq
        have h1B' : e.1 ∈ (eP k').1 := by
          rcases hg' with ha | hb
          · exact ((cy k').2.2.1 (e.1, e.2) ha).2.1
          · exact ((cy k').2.2.1 (e.2, e.1) hb).2.2
        have hk' : k' = k := eP.injective (Subtype.ext ((block_of_coord_unique hP1 e.1).unique ⟨(eP k').2, h1B'⟩ ⟨(eP k).2, h1B⟩))
        subst hk'
        rcases hg' with ha | hb
        · rwa [Prod.mk.eta] at ha
        · exact absurd ((cy k').2.2.1 (e.2, e.1) hb).1 (not_lt_of_gt hlt)
    rw [hmem_iff cyc1 hrec1.2.1, hmem_iff cyc2 hrec2.2.1]
  subst hcyc_eq
  have hc_eq : c1 = c2 := by
    ext i
    obtain ⟨B, hB, hiB⟩ := (Finset.mem_filter.mp hP1).2.2.2 i
    let k := eP.symm ⟨B, hB⟩
    have hiBk : i ∈ (eP k).1 := by simpa [k] using hiB
    have hEB1 : ∀ a ∈ (eP k).1, ∀ b ∈ (eP k).1, gAdj (cyc1 k).1 a b → sqAdj (Finset.univ.image row) a b :=
      fun a _ b _ hg => (hrec1.2.1 a b).mpr ⟨k, hg⟩
    have hc1_eq := hrec1.2.2.2 k hEB1
    have hEB2 : ∀ a ∈ (eP k).1, ∀ b ∈ (eP k).1, gAdj (cyc1 k).1 a b → sqAdj (Finset.univ.image row) a b :=
      fun a _ b _ hg => (hrec2.2.1 a b).mpr ⟨k, hg⟩
    have hc2_eq := hrec2.2.2.2 k hEB2
    have hchoose_eq : (extract_block_center (Finset.univ.image row) hW (cyc1 k).2 hEB1).exists.choose =
        (extract_block_center (Finset.univ.image row) hW (cyc1 k).2 hEB2).exists.choose := rfl
    have h12 : c1 ∩ (eP k).1 = c2 ∩ (eP k).1 := by rw [hc1_eq, hc2_eq, hchoose_eq]
    have hm := congrArg (fun z => i ∈ z) h12
    simpa [hiBk] using hm
  subst hc_eq
  have hT_eq : T1 = T2 := by
    apply Subtype.ext; ext ⟨u, k⟩
    rw [hrec1.2.2.1 k u, hrec2.2.2.1 k u]
  subst hT_eq
  have hbij_eq : bij1 = bij2 := by
    funext k; apply Equiv.ext; rintro ⟨u, huk⟩; apply Subtype.ext
    have h1 := hs1 u k
    have h2 := hs2 u k
    have hself := portalV_eq_of_mem T1.2.1 (Finset.mem_univ k) (Finset.mem_univ u) huk
    have hsub : (⟨portalV T1.2.1 k (Finset.mem_univ k) u (Finset.mem_univ u),
        (portalV_spec T1.2.1 (Finset.mem_univ k) (Finset.mem_univ u)).2.1⟩ : {v : Fin (2 * n + 1) // (v, k) ∈ T1.1}) =
        ⟨u, huk⟩ := Subtype.ext hself
    rw [hsub] at h1 h2
    rw [← h1, ← h2]
  subst hbij_eq
  rfl

private lemma wheel_count_equiv {n : ℕ} (hn : 3 ≤ n) :
    Nonempty ((Σ P : {P : Finset (W n) // P ∈ partsN n}, LabType P.1) ≃
      (Σ A : {A : Finset (W n) // IsWheelSupport A}, Fin (2 * n + 1) ≃ A.1)) := by
  refine ⟨Equiv.ofBijective toFunW ⟨?_, fun y => ?_⟩⟩
  · rintro ⟨⟨P1, hP1⟩, cyc1, c1, T1, bij1⟩ ⟨⟨P2, hP2⟩, cyc2, c2, T2, bij2⟩ hEq
    obtain ⟨_, hu⟩ := sigmaW_inj hEq
    obtain ⟨_, hs1⟩ := toFunW_spec P1 hP1 cyc1 c1 T1 bij1
    obtain ⟨_, hs2⟩ := toFunW_spec P2 hP2 cyc2 c2 T2 bij2
    have hrow_eq : (fwd_build P1 hP1 cyc1 c1 T1 bij1).choose = (fwd_build P2 hP2 cyc2 c2 T2 bij2).choose := by
      funext u; rw [← hs1 u, ← hs2 u]; exact hu u
    have hsp1 := (fwd_build P1 hP1 cyc1 c1 T1 bij1).choose_spec
    have hsp2 := (fwd_build P2 hP2 cyc2 c2 T2 bij2).choose_spec
    rw [← hrow_eq] at hsp2
    exact labType_eq_of_rows P1 hP1 cyc1 c1 T1 bij1 P2 hP2 cyc2 c2 T2 bij2 _ hsp1.2.1 hsp1.2.2 hsp2.2.2
  · obtain ⟨A, σ⟩ := y
    exact back_build hn A σ

private lemma case_n_ge_3 {n : ℕ} (hn : 3 ≤ n) :
    (2 * n + 1) * (Finset.univ.filter (optimumA (n := n))).card =
    2 ^ n * (partsN n).sum (fun P => (2 * n + 1) ^ (P.card - 1) *
      P.prod (fun B => (Nat.factorial (B.card - 1) / 2) * (2 * B.card + 1))) := by
  obtain ⟨e⟩ := wheel_count_equiv hn
  have hcard := Fintype.card_congr e
  have hlhs : Fintype.card (Σ P : {P : Finset (W n) // P ∈ partsN n}, LabType P.1) =
      Nat.factorial (2 * n) * (2 ^ n * (partsN n).sum (fun P => (2 * n + 1) ^ (P.card - 1) *
        P.prod (fun B => (Nat.factorial (B.card - 1) / 2) * (2 * B.card + 1)))) := by
    rw [Fintype.card_sigma, Finset.univ_eq_attach]
    have hsum1 : ∑ P ∈ (partsN n).attach, Fintype.card (LabType P.1) =
        ∑ P ∈ partsN n, Nat.factorial (2 * n) * (2 ^ n * (2 * n + 1) ^ (P.card - 1) *
          P.prod (fun B => (Nat.factorial (B.card - 1) / 2) * (2 * B.card + 1))) := by
      rw [← Finset.sum_attach (partsN n)]
      apply Finset.sum_congr rfl; intro P _
      exact card_labType hn P.1 P.2
    rw [hsum1, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro P _; ring
  have hrhs : Fintype.card (Σ A : {A : Finset (W n) // IsWheelSupport A}, Fin (2 * n + 1) ≃ A.1) =
      Nat.factorial (2 * n) * ((2 * n + 1) * (Finset.univ.filter (optimumA (n := n))).card) := by
    rw [Fintype.card_sigma]
    have hfib : ∀ A : {A : Finset (W n) // IsWheelSupport A},
        Fintype.card (Fin (2 * n + 1) ≃ A.1) = Nat.factorial (2 * n + 1) := fun A => by
      have hcA : Fintype.card A.1 = 2 * n + 1 := by rw [Fintype.card_coe]; exact A.2.1
      let eA : Fin (2 * n + 1) ≃ A.1 := (Fintype.equivFinOfCardEq hcA).symm
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eA.symm), Fintype.card_perm, Fintype.card_fin]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (IsWheelSupport (n := n)) = Finset.univ.filter (optimumA (n := n)) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (optimumA_iff_wheel hn A).symm
    rw [hfilt, Nat.factorial_succ]
    ring
  rw [hlhs, hrhs] at hcard
  exact (Nat.mul_left_cancel (Nat.factorial_pos (2 * n)) hcard).symm

end PEqualNP.Outside.L_meta_57949

theorem PEqualNP.Outside.L_meta_57949 :
  ∀ n : Nat,
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let keeps := fun (m : Nat) (row : Fin m → W) =>
      ∀ (lost : Finset (Fin m)), lost.card < 3 → ∀ (S : W) (p : Nat),
        let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : W) => !(bit i x)
        let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
            ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
          S = Finset.univ
    let optimum := fun A : Finset W => ∃ (m : Nat) (row : Fin m → W),
      Finset.univ.image row = A ∧ keeps m row ∧
      ∀ (b : Nat) (other : Fin b → W), keeps b other → m ≤ b
    let parts := Finset.univ.filter (fun P : Finset W =>
      (∀ B ∈ P, 3 ≤ B.card) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
      ∀ i : Fin n, ∃ B ∈ P, i ∈ B)
    let N := 2*n+1
    N * (Finset.univ.filter optimum).card =
      if n < 3 then N else
        2^n * parts.sum (fun P => N^(P.card-1) *
          P.prod (fun B => (Nat.factorial (B.card-1)/2) * (2*B.card+1))) := by
  intro n
  dsimp only
  have hbit : (fun (i : Fin n) (x : Finset (Fin n)) => @decide (i ∈ x) (Classical.propDecidable _)) =
      PEqualNP.Outside.L_meta_57949.bitF := by
    funext i x; unfold PEqualNP.Outside.L_meta_57949.bitF
    by_cases h : i ∈ x <;> simp [h]
  have hneg : (fun (i : Fin n) (x : Finset (Fin n)) => !(@decide (i ∈ x) (Classical.propDecidable _))) =
      PEqualNP.Outside.L_meta_57949.negF := by
    funext i x; unfold PEqualNP.Outside.L_meta_57949.negF PEqualNP.Outside.L_meta_57949.bitF
    by_cases h : i ∈ x <;> simp [h]
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hk_iff : ∀ (m : Nat) (row : Fin m → Finset (Fin n)),
      (∀ (lost : Finset (Fin m)), lost.card < 3 → ∀ (S : Finset (Fin n)) (p : Nat),
        let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
        let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
            ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
          S = Finset.univ) ↔ PEqualNP.Outside.L_meta_57949.keepsRow m row := by
    intro m row
    have hraw : ({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x))) =
        PEqualNP.Outside.L_meta_57949.rawF n := by
      ext f; unfold PEqualNP.Outside.L_meta_57949.rawF
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      have hbi : ∀ i : Fin n, (fun x : Finset (Fin n) => decide (i ∈ x)) = PEqualNP.Outside.L_meta_57949.bitF i :=
        fun i => congrFun hbit i
      simp only [hbi]
    have hL : ∀ S : Finset (Fin n),
        (({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x))) ∪
          S.image (fun (i : Fin n) (x : Finset (Fin n)) => !(decide (i ∈ x)))).toList =
        PEqualNP.Outside.L_meta_57949.bankL S := by
      intro S; unfold PEqualNP.Outside.L_meta_57949.bankL; congr 1
      ext f; simp only [Finset.mem_union, Finset.mem_image, hraw]
      have hni : ∀ i : Fin n, (fun x : Finset (Fin n) => !(decide (i ∈ x))) = PEqualNP.Outside.L_meta_57949.negF i :=
        fun i => congrFun hneg i
      simp only [hni]
    dsimp only [PEqualNP.Outside.L_meta_57949.keepsRow]
    refine forall_congr' fun lost => imp_congr_right fun _ => forall_congr' fun S => forall_congr' fun p => ?_
    have hni : ∀ i x, (!(decide (i ∈ x))) = PEqualNP.Outside.L_meta_57949.negF i x :=
      fun i x => congrFun (congrFun hneg i) x
    rw [hL S]
    simp only [hni]
  have hfilt_opt : (Finset.univ.filter (fun A : Finset (Finset (Fin n)) => ∃ (m : Nat) (row : Fin m → Finset (Fin n)),
      Finset.univ.image row = A ∧
      (∀ (lost : Finset (Fin m)), lost.card < 3 → ∀ (S : Finset (Fin n)) (p : Nat),
        let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
        let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
            ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
          S = Finset.univ) ∧
      ∀ (b : Nat) (other : Fin b → Finset (Fin n)),
        (∀ (lost : Finset (Fin b)), lost.card < 3 → ∀ (S : Finset (Fin n)) (p : Nat),
          let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
          let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
          let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
          let L := (raw ∪ S.image neg).toList
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
              ∀ k : Fin b, k ∉ lost → (C.wires (L.map (fun g => g (other k)))).getD j false = neg i (other k)) ↔
            S = Finset.univ) → m ≤ b)) = Finset.univ.filter (PEqualNP.Outside.L_meta_57949.optimumA (n := n)) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, PEqualNP.Outside.L_meta_57949.optimumA]
    refine exists_congr fun m => exists_congr fun row => ?_
    exact and_congr ⟨fun h => by rw [← h]; ext x; simp, fun h => by rw [← h]; ext x; simp⟩
      (and_congr (hk_iff m row) (forall_congr' fun b => forall_congr' fun other => imp_congr_left (hk_iff b other)))
  have hparts_eq : Finset.univ.filter (fun P : Finset (Finset (Fin n)) =>
      (∀ B ∈ P, 3 ≤ B.card) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
      ∀ i : Fin n, ∃ B ∈ P, i ∈ B) = PEqualNP.Outside.L_meta_57949.partsN n := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, PEqualNP.Outside.L_meta_57949.partsN]
  rw [hfilt_opt, hparts_eq]
  by_cases hn : n < 3
  · rw [if_pos hn]; exact PEqualNP.Outside.L_meta_57949.case_n_lt_3 hn
  · rw [if_neg hn]; exact PEqualNP.Outside.L_meta_57949.case_n_ge_3 (Nat.le_of_not_lt hn)
