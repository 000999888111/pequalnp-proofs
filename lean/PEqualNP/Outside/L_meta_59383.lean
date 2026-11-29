import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59383

noncomputable section

open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GraphInversionSeeds

private abbrev W (n : Nat) := Finset (Fin n)

private def compOf {n c : Nat} (color : Fin n → Fin c) (j : Fin c) : W n :=
  Finset.univ.filter fun i : Fin n => color i = j

private def highOf {n c : Nat} (color : Fin n → Fin c) (x : W n) : Finset (Fin c) :=
  Finset.univ.filter fun j : Fin c => compOf color j ⊆ x

private def availOf {n c : Nat} (color : Fin n → Fin c) (z : W n) : Finset (Fin c) :=
  Finset.univ.filter fun j : Fin c => Disjoint (compOf color j) z

private def normOf {n c : Nat} (color : Fin n → Fin c) (x : W n) : W n :=
  x.filter fun i : Fin n => ¬ compOf color (color i) ⊆ x

private def canonMassOf {n c : Nat} (color : Fin n → Fin c) (w : W n → Nat) (z : W n) : Nat :=
  (Finset.univ.filter fun x : W n => normOf color x = z).sum w

private def overlapOf {n c : Nat} (color : Fin n → Fin c) (w : W n → Nat) (j : Fin c) : Nat :=
  (Finset.univ.filter fun u : W n => Disjoint u (compOf color j)).sum
    fun u => min (w u) (w (u ∪ compOf color j))

private def offCenterOf {n c : Nat} (color : Fin n → Fin c) (w : W n → Nat) : Nat :=
  (Finset.univ.filter fun x : W n => normOf color x ≠ x).sum w

private def potOf {n c : Nat} (color : Fin n → Fin c) (w : W n → Nat) : Nat :=
  Finset.univ.sum fun x : W n => (highOf color x).card * w x

private def cubeWord {n c : Nat} (color : Fin n → Fin c) (z : W n) (S : Finset (Fin c)) : W n :=
  z ∪ S.biUnion (compOf color)

private def gapOf {n : Nat} (w : W n → Nat) (f g : F n) : Nat :=
  (Finset.univ.filter fun u : W n => GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u).sum w

private theorem compOf_nonempty {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (j : Fin c) : (compOf color j).Nonempty := by
  obtain ⟨i, hi⟩ := hsurj j
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private theorem compOf_disjoint {n c : Nat} (color : Fin n → Fin c) {j k : Fin c} (hjk : j ≠ k) :
    Disjoint (compOf color j) (compOf color k) := by
  rw [Finset.disjoint_left]
  intro i hj hk
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
  exact hjk (hj.symm.trans hk)

private theorem color_eq_of_edge {n c : Nat} {E : Finset (Fin n × Fin n)} {color : Fin n → Fin c}
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {e : Fin n × Fin n} (he : e ∈ E) : color e.1 = color e.2 := by
  have hclosed : ∀ e' ∈ E, e'.1 ∈ compOf color (color e.1) ↔ e'.2 ∈ compOf color (color e.1) := by
    apply (hpart (compOf color (color e.1))).mpr
    intro i j hij
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, hij]
  have h1 : e.1 ∈ compOf color (color e.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have h2 := (hclosed e he).mp h1
  exact (Finset.mem_filter.mp h2).2.symm

private theorem normOf_sub {n c : Nat} (color : Fin n → Fin c) (x : W n) :
    normOf color x ⊆ x := Finset.filter_subset _ _

private theorem normOf_not_comp_sub {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (x : W n) (j : Fin c) :
    ¬ compOf color j ⊆ normOf color x := by
  intro hsub
  obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
  have hci : color i = j := (Finset.mem_filter.mp hi).2
  have hin : i ∈ normOf color x := hsub hi
  have hns : ¬ compOf color (color i) ⊆ x := (Finset.mem_filter.mp hin).2
  rw [hci] at hns
  exact hns (hsub.trans (normOf_sub color x))

private theorem normOf_idem {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (x : W n) :
    normOf color (normOf color x) = normOf color x := by
  ext i
  change i ∈ (normOf color x).filter (fun i => ¬ compOf color (color i) ⊆ normOf color x) ↔
    i ∈ normOf color x
  rw [Finset.mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, normOf_not_comp_sub hsurj x (color i)⟩⟩

private theorem normOf_eq_self_iff {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (x : W n) :
    normOf color x = x ↔ highOf color x = ∅ := by
  constructor
  · intro h
    ext j
    simp only [highOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rw [← h]
    exact normOf_not_comp_sub hsurj x j
  · intro h
    ext i
    simp only [normOf, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ hsub
    have hmem : color i ∈ highOf color x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem

private theorem normOf_ne_self_iff {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (x : W n) :
    normOf color x ≠ x ↔ (highOf color x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, not_iff_not]
  exact normOf_eq_self_iff hsurj x

private theorem normOf_disjoint_high {n c : Nat} (color : Fin n → Fin c) (x : W n)
    {j : Fin c} (hj : j ∈ highOf color x) :
    Disjoint (compOf color j) (normOf color x) := by
  rw [Finset.disjoint_left]
  intro i hi hin
  have hci : color i = j := (Finset.mem_filter.mp hi).2
  have hsub : compOf color j ⊆ x := (Finset.mem_filter.mp hj).2
  exact (Finset.mem_filter.mp hin).2 (hci.symm ▸ hsub)

private theorem normOf_union_comp {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {u : W n} {j : Fin c}
    (hd : Disjoint u (compOf color j)) :
    normOf color (u ∪ compOf color j) = normOf color u := by
  ext i
  simp only [normOf, Finset.mem_filter, Finset.mem_union]
  by_cases hci : color i = j
  · have hic : i ∈ compOf color j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
    have hsub : compOf color (color i) ⊆ u ∪ compOf color j := hci.symm ▸ Finset.subset_union_right
    have hiu : i ∉ u := fun h => Finset.disjoint_left.mp hd h hic
    simp [hsub, hiu]
  · have hdis : Disjoint (compOf color (color i)) (compOf color j) := compOf_disjoint color hci
    have hiu : i ∉ compOf color j := fun h => hci (Finset.mem_filter.mp h).2
    have hsub_iff : compOf color (color i) ⊆ u ∪ compOf color j ↔ compOf color (color i) ⊆ u := by
      constructor
      · intro h a ha
        rcases Finset.mem_union.mp (h ha) with hau | haj
        · exact hau
        · exact absurd haj (Finset.disjoint_left.mp hdis ha)
      · intro h; exact h.trans Finset.subset_union_left
    simp [hiu, hsub_iff]

private theorem normOf_sdiff_comp {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {x : W n} {j : Fin c}
    (hsub : compOf color j ⊆ x) :
    normOf color (x \ compOf color j) = normOf color x := by
  have hd : Disjoint (x \ compOf color j) (compOf color j) := Finset.sdiff_disjoint
  have hu : (x \ compOf color j) ∪ compOf color j = x := Finset.sdiff_union_of_subset hsub
  rw [← normOf_union_comp hsurj hd, hu]

private theorem highOf_union_comp {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {u : W n} {j : Fin c}
    (hd : Disjoint u (compOf color j)) :
    highOf color (u ∪ compOf color j) = insert j (highOf color u) := by
  ext k
  simp only [highOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hkj : k = j
  · subst hkj; simp [Finset.subset_union_right]
  · have hdis : Disjoint (compOf color k) (compOf color j) := compOf_disjoint color hkj
    constructor
    · intro h
      right
      intro i hi
      rcases Finset.mem_union.mp (h hi) with hiu | hij
      · exact hiu
      · exact absurd hij (Finset.disjoint_left.mp hdis hi)
    · rintro (rfl | h)
      · exact absurd rfl hkj
      · exact h.trans Finset.subset_union_left

private theorem not_mem_highOf_of_disjoint {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {u : W n} {j : Fin c}
    (hd : Disjoint u (compOf color j)) :
    j ∉ highOf color u := by
  intro hj
  have hsub : compOf color j ⊆ u := (Finset.mem_filter.mp hj).2
  obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
  exact Finset.disjoint_left.mp hd (hsub hi) hi

private theorem highOf_union_comp_card {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {u : W n} {j : Fin c}
    (hd : Disjoint u (compOf color j)) :
    (highOf color (u ∪ compOf color j)).card = (highOf color u).card + 1 := by
  rw [highOf_union_comp hsurj hd, Finset.card_insert_of_notMem (not_mem_highOf_of_disjoint hsurj hd)]

private theorem cubeWord_eq_self {n c : Nat} (color : Fin n → Fin c) (x : W n) :
    cubeWord color (normOf color x) (highOf color x) = x := by
  ext i
  simp only [cubeWord, normOf, highOf, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hix, _⟩ | ⟨j, hj, hij⟩)
    · exact hix
    · exact hj hij
  · intro hix
    by_cases hsub : compOf color (color i) ⊆ x
    · right
      exact ⟨color i, hsub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · left
      exact ⟨hix, hsub⟩

private theorem cubeWord_disjoint {n c : Nat} (color : Fin n → Fin c) {z : W n}
    {S : Finset (Fin c)} (hS : S ⊆ availOf color z) {j : Fin c} (hj : j ∈ availOf color z)
    (hjS : j ∉ S) :
    Disjoint (cubeWord color z S) (compOf color j) := by
  rw [Finset.disjoint_left]
  intro i hi hij
  simp only [cubeWord, Finset.mem_union, Finset.mem_biUnion] at hi
  rcases hi with hiz | ⟨k, hkS, hik⟩
  · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hj).2 hij hiz
  · have hkj : k ≠ j := fun h => hjS (h ▸ hkS)
    exact Finset.disjoint_left.mp (compOf_disjoint color hkj) hik hij

private theorem cubeWord_insert {n c : Nat} (color : Fin n → Fin c) (z : W n)
    (S : Finset (Fin c)) (j : Fin c) :
    cubeWord color z (insert j S) = cubeWord color z S ∪ compOf color j := by
  simp only [cubeWord, Finset.biUnion_insert]
  ext i; simp only [Finset.mem_union]; tauto

private theorem highOf_cubeWord {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {z : W n} (hz : normOf color z = z)
    {S : Finset (Fin c)} (hS : S ⊆ availOf color z) :
    highOf color (cubeWord color z S) = S := by
  ext j
  simp only [highOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hsub
    by_contra hjS
    obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
    have hci : color i = j := (Finset.mem_filter.mp hi).2
    have hmem : ∀ a ∈ compOf color j, a ∈ z := by
      intro a ha
      rcases Finset.mem_union.mp (hsub ha) with haz | hab
      · exact haz
      · obtain ⟨k, hkS, hak⟩ := Finset.mem_biUnion.mp hab
        have hkj : k ≠ j := fun h => hjS (h ▸ hkS)
        exact absurd ha (Finset.disjoint_left.mp (compOf_disjoint color hkj) hak)
    have hsubz : compOf color j ⊆ z := hmem
    have hne := normOf_not_comp_sub hsurj z j
    rw [hz] at hne
    exact hne hsubz
  · intro hjS i hi
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjS, hi⟩)

private theorem normOf_cubeWord {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {z : W n} (hz : normOf color z = z)
    {S : Finset (Fin c)} (hS : S ⊆ availOf color z) :
    normOf color (cubeWord color z S) = z := by
  ext i
  simp only [normOf, Finset.mem_filter]
  have hh := highOf_cubeWord hsurj hz hS
  have hsub_iff : compOf color (color i) ⊆ cubeWord color z S ↔ color i ∈ S := by
    have h1 : color i ∈ highOf color (cubeWord color z S) ↔ compOf color (color i) ⊆ cubeWord color z S := by
      simp [highOf]
    rw [← h1, hh]
  rw [hsub_iff]
  constructor
  · rintro ⟨hi, hni⟩
    rcases Finset.mem_union.mp hi with hiz | hib
    · exact hiz
    · obtain ⟨k, hkS, hik⟩ := Finset.mem_biUnion.mp hib
      have hck : color i = k := (Finset.mem_filter.mp hik).2
      exact absurd (hck.symm ▸ hkS) hni
  · intro hiz
    refine ⟨Finset.mem_union_left _ hiz, ?_⟩
    intro hciS
    have hd : Disjoint (compOf color (color i)) z := (Finset.mem_filter.mp (hS hciS)).2
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hiz

private theorem cubeWord_injOn {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {z : W n} (hz : normOf color z = z) :
    Set.InjOn (cubeWord color z) (availOf color z).powerset := by
  intro S1 hS1 S2 hS2 heq
  have h1 := highOf_cubeWord hsurj hz (Finset.mem_powerset.mp hS1)
  have h2 := highOf_cubeWord hsurj hz (Finset.mem_powerset.mp hS2)
  rw [← h1, ← h2, heq]

private theorem fiber_eq_image_powerset {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {z : W n} (hz : normOf color z = z) :
    Finset.univ.filter (fun x : W n => normOf color x = z) =
      (availOf color z).powerset.image (cubeWord color z) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
  constructor
  · intro hnx
    refine ⟨highOf color x, ?_, ?_⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnx ▸ normOf_disjoint_high color x hj⟩
    · rw [← hnx, cubeWord_eq_self]
  · rintro ⟨S, hS, rfl⟩
    exact normOf_cubeWord hsurj hz hS

private theorem valid_iff_criterion {n c : Nat} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hsort : ∀ e ∈ E, e.1 < e.2) (hsurj : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (D : Nat) (hD : 0 < D) (w : W n → Nat) :
    (∀ lost : W n → Nat, (∑ x, lost x) < D →
      ∀ (S : W n) (p : Nat),
        let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : W n) => !(bit i x)
        let same := fun (e : Fin n × Fin n) (x : W n) => bit e.1 x == bit e.2 x
        let rawS : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
          E.image same ∪ E.image (fun e x => !(same e x))
        let needS := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
          E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
        let L := (rawS ∪ S.image neg).toList
        (∃ C : Circuit,
          Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needS, ∃ j < L.length + C.size,
            ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
              (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
    ((∀ j : Fin c, D ≤ overlapOf color w j) ∧
     (∀ f ∈ target E, ∀ g ∈ target E, f ≠ g → D ≤ gapOf w f g) ∧
     (∀ f ∈ target E, ∀ g ∈ raw E, D ≤ gapOf w f g)) := by
  let A := Finset.univ.filter fun u : W n => 0 < w u
  have hpos : ∀ u ∈ A, 0 < w u := fun u hu => (Finset.mem_filter.mp hu).2
  let d := D - 1
  have hcrit := GraphSampleDistance.criterion n c E color hsurj hsort hpart A w d hpos
  dsimp only at hcrit
  have hbank : ∀ S : W n,
      (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
        Finset.univ.image (fun (i : Fin n) (x : W n) => decide (i ∈ x)) ∪
        E.image (fun e x => decide (e.1 ∈ x) == decide (e.2 ∈ x)) ∪
        E.image (fun e x => !(decide (e.1 ∈ x) == decide (e.2 ∈ x))) ∪
        S.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))).toList =
      (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
        Finset.univ.image (fun i u => decide (i ∈ u)) ∪
        E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
        E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
        S.image (fun i u => decide (i ∉ u))).toList := by
    intro S
    apply congrArg Finset.toList
    ext f
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    have hsame : ∀ e : Fin n × Fin n,
        (fun x : W n => decide (e.1 ∈ x) == decide (e.2 ∈ x)) =
        (fun u : W n => decide (e.1 ∈ u ↔ e.2 ∈ u)) := by
      intro e; funext x; by_cases h1 : e.1 ∈ x <;> by_cases h2 : e.2 ∈ x <;> simp [h1, h2]
    have hnsame : ∀ e : Fin n × Fin n,
        (fun x : W n => !(decide (e.1 ∈ x) == decide (e.2 ∈ x))) =
        (fun u : W n => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) := by
      intro e; funext x; by_cases h1 : e.1 ∈ x <;> by_cases h2 : e.2 ∈ x <;> simp [h1, h2]
    have hneg : ∀ i : Fin n,
        (fun x : W n => !(decide (i ∈ x))) = (fun u : W n => decide (i ∉ u)) := by
      intro i; funext x; by_cases h1 : i ∈ x <;> simp [h1]
    simp only [hsame, hnsame, hneg]
  have hneed :
      (Finset.univ.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x))) ∪
        E.image (fun e x => !(decide (e.1 ∈ x)) && !(decide (e.2 ∈ x))) ∪
        E.image (fun e x => decide (e.1 ∈ x) && !(decide (e.2 ∈ x))) ∪
        E.image (fun e x => !(decide (e.1 ∈ x)) && decide (e.2 ∈ x))) =
      (target E).image (fun f u => f (fun i => decide (i ∈ u))) := by
    ext f
    simp only [target, Finset.image_union, Finset.image_image, Function.comp_def]
  have hAfilter : ∀ lost : W n → Nat,
      Finset.univ.filter (fun x => lost x < w x) = A.filter (fun x => lost x < w x) := by
    intro lost; ext x; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  have hlhs_eq :
      (∀ lost : W n → Nat, (∑ x, lost x) < D →
        ∀ (S : W n) (p : Nat),
          let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
          let neg := fun (i : Fin n) (x : W n) => !(bit i x)
          let same := fun (e : Fin n × Fin n) (x : W n) => bit e.1 x == bit e.2 x
          let rawS : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
            E.image same ∪ E.image (fun e x => !(same e x))
          let needS := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
            E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
          let L := (rawS ∪ S.image neg).toList
          (∃ C : Circuit,
            Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needS, ∃ j < L.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
          (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
      (∀ lost : W n → Nat, A.sum lost ≤ d →
        ∀ (S : W n) (p : Nat),
          let bank := (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
            Finset.univ.image (fun i u => decide (i ∈ u)) ∪
            E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
            E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
            S.image (fun i u => decide (i ∉ u))).toList
          (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack bank.length C ∧
            C.output < bank.length + C.size ∧ C.size ≤ p ∧
            ∀ f ∈ (target E).image (fun f u => f (fun i => decide (i ∈ u))),
              ∃ j < bank.length + C.size,
                ∀ u ∈ A.filter (fun u => lost u < w u),
                  (C.wires (bank.map (fun g => g u))).getD j false = f u) ↔
          (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) := by
    constructor
    · intro h lost hsum S p
      let lost' : W n → Nat := fun u => if u ∈ A then lost u else 0
      have hsum' : (∑ x, lost' x) < D := by
        have heq : (∑ x, lost' x) = A.sum lost := by
          simp only [lost', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        omega
      have hfil : Finset.univ.filter (fun x => lost' x < w x) = A.filter (fun u => lost u < w u) := by
        ext x
        simp only [A, lost', Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : 0 < w x <;> simp [hx]
      have hsp := h lost' hsum' S p
      dsimp only at hsp ⊢
      rw [hbank S, hneed, hfil] at hsp
      exact hsp
    · intro h lost hsum S p
      have hA : A.sum lost ≤ d := by
        have hle : A.sum lost ≤ ∑ x, lost x := Finset.sum_le_sum_of_subset (f := lost) (Finset.subset_univ A)
        dsimp only [d]; omega
      have hsp := h lost hA S p
      dsimp only at hsp ⊢
      rw [hbank S, hneed, hAfilter lost]
      exact hsp
  have hraw_eq : raw E = ({fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
      E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))) := rfl
  have htgt_eq : target E = (Finset.univ.image (fun i x => !(x i)) ∪
      E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
      E.image (fun e x => !(x e.1) && x e.2)) := rfl
  have hov_eq : ∀ j : Fin c,
      (A.filter (fun u => Disjoint u (compOf color j) ∧ u ∪ compOf color j ∈ A)).sum
        (fun u => min (w u) (w (u ∪ compOf color j))) = overlapOf color w j := by
    intro j
    unfold overlapOf
    apply Finset.sum_subset
    · intro u hu
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2.1
    · intro u hu hnot
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu hnot
      by_cases h1 : 0 < w u
      · have h2 : ¬ 0 < w (u ∪ compOf color j) := fun h => hnot ⟨h1, hu, h⟩
        have h2z : w (u ∪ compOf color j) = 0 := by omega
        simp [h2z]
      · have h1z : w u = 0 := by omega
        simp [h1z]
  have hgap_eq : ∀ f g : F n,
      (A.filter (fun u => GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u)).sum w =
      gapOf w f g := by
    intro f g
    unfold gapOf
    apply Finset.sum_subset
    · intro u hu
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
    · intro u hu hnot
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu hnot
      have hz : ¬ 0 < w u := fun h => hnot ⟨h, hu⟩
      omega
  rw [hlhs_eq]
  refine hcrit.trans ?_
  have hd_iff : ∀ m : Nat, d < m ↔ D ≤ m := fun m => by dsimp only [d]; omega
  have hcomp_eq_raw : ∀ j : Fin c, (Finset.univ.filter fun i : Fin n => color i = j) = compOf color j := by
    intro j; ext i; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j => ?_, fun f hf g hg hne => ?_, fun f hf g hg => ?_⟩
    · have h1j := h1 j
      have heq : (A.filter (fun u => Disjoint u (Finset.univ.filter fun i => color i = j) ∧
          u ∪ (Finset.univ.filter fun i => color i = j) ∈ A)).sum
          (fun u => min (w u) (w (u ∪ (Finset.univ.filter fun i => color i = j)))) =
          overlapOf color w j :=
        (Finset.sum_congr (by ext u; simp only [Finset.mem_filter, hcomp_eq_raw j])
          (fun u _ => by rw [hcomp_eq_raw j])).trans (hov_eq j)
      rw [heq, hd_iff] at h1j; exact h1j
    · have h2fg := h2 f hf g hg hne
      have heq : (A.filter (fun u => GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u)).sum w =
          gapOf w f g :=
        (Finset.sum_congr (by ext u; simp only [Finset.mem_filter]) (fun _ _ => rfl)).trans (hgap_eq f g)
      rw [heq, hd_iff] at h2fg; exact h2fg
    · have h3fg := h3 f hf g hg
      have heq : (A.filter (fun u => GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u)).sum w =
          gapOf w f g :=
        (Finset.sum_congr (by ext u; simp only [Finset.mem_filter]) (fun _ _ => rfl)).trans (hgap_eq f g)
      rw [heq, hd_iff] at h3fg; exact h3fg
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j => ?_, fun f hf g hg hne => ?_, fun f hf g hg => ?_⟩
    · have heq : (A.filter (fun u => Disjoint u (Finset.univ.filter fun i => color i = j) ∧
          u ∪ (Finset.univ.filter fun i => color i = j) ∈ A)).sum
          (fun u => min (w u) (w (u ∪ (Finset.univ.filter fun i => color i = j)))) =
          overlapOf color w j :=
        (Finset.sum_congr (by ext u; simp only [Finset.mem_filter, hcomp_eq_raw j])
          (fun u _ => by rw [hcomp_eq_raw j])).trans (hov_eq j)
      rw [heq, hd_iff]; exact h1 j
    · have heq : (A.filter (fun u => GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u)).sum w =
          gapOf w f g :=
        (Finset.sum_congr (by ext u; simp only [Finset.mem_filter]) (fun _ _ => rfl)).trans (hgap_eq f g)
      rw [heq, hd_iff]; exact h2 f hf g hg hne
    · have heq : (A.filter (fun u => GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u)).sum w =
          gapOf w f g :=
        (Finset.sum_congr (by ext u; simp only [Finset.mem_filter]) (fun _ _ => rfl)).trans (hgap_eq f g)
      rw [heq, hd_iff]; exact h3 f hf g hg

private theorem gap_ge_overlap_of_pair {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (v : W n → Nat) (j : Fin c) (P : W n → Prop)
    (hP : ∀ u : W n, Disjoint u (compOf color j) → P u ∨ P (u ∪ compOf color j)) :
    overlapOf color v j ≤ (Finset.univ.filter P).sum v := by
  let S0 := Finset.univ.filter fun u : W n => Disjoint u (compOf color j)
  let S1 := S0.image (fun u => u ∪ compOf color j)
  have hinj : Set.InjOn (fun u => u ∪ compOf color j) S0 := by
    intro u1 hu1 u2 hu2 heq
    dsimp only at heq
    have h1 := Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hu1).2
    have h2 := Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hu2).2
    rw [← h1, ← h2, heq]
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hx0).2 (Finset.mem_union_right _ hi) hi
  have hstep1 : overlapOf color v j ≤
      S0.sum (fun u => (if P u then v u else 0) + (if P (u ∪ compOf color j) then v (u ∪ compOf color j) else 0)) := by
    unfold overlapOf
    apply Finset.sum_le_sum
    intro u hu
    rcases hP u (Finset.mem_filter.mp hu).2 with h1 | h2
    · simp only [h1, ↓reduceIte]; exact (min_le_left _ _).trans (Nat.le_add_right _ _)
    · simp only [h2, ↓reduceIte]; exact (min_le_right _ _).trans (Nat.le_add_left _ _)
  have hstep2 :
      S0.sum (fun u => (if P u then v u else 0) + (if P (u ∪ compOf color j) then v (u ∪ compOf color j) else 0)) =
      (S0 ∪ S1).sum (fun x => if P x then v x else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_union hdisj, Finset.sum_image hinj]
  have hstep3 : (S0 ∪ S1).sum (fun x => if P x then v x else 0) ≤
      (Finset.univ.filter P).sum v := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact hstep1.trans (hstep2.le.trans hstep3)

private theorem sum_eq_of_fiber_inv {n c : Nat} (color : Fin n → Fin c)
    (v w : W n → Nat) (hcm : canonMassOf color v = canonMassOf color w)
    (P : W n → Prop) (hinv : ∀ x : W n, P x ↔ P (normOf color x)) :
    (Finset.univ.filter P).sum v = (Finset.univ.filter P).sum w := by
  have hdecomp : ∀ u : W n → Nat,
      (Finset.univ.filter P).sum u =
      (Finset.univ.filter P).sum (fun z => canonMassOf color u z) := by
    intro u
    have h1 : (Finset.univ.filter P).sum u =
        (Finset.univ : Finset (W n)).sum (fun z =>
          ((Finset.univ.filter P).filter (fun x => normOf color x = z)).sum u) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    rw [h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hPz : P z
    · simp only [hPz, ↓reduceIte, canonMassOf]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hxz; exact ⟨(hinv x).mpr (hxz.symm ▸ hPz), hxz⟩
    · simp only [hPz, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact absurd ((hinv x).mp hx.1) (hx.2.symm ▸ hPz)
  rw [hdecomp v, hdecomp w, hcm]

private inductive FuncClass {n c : Nat} (color : Fin n → Fin c) (f : F n) : Prop
  | inv : (∀ x : W n, GraphSampleDistance.asWord f x = GraphSampleDistance.asWord f (normOf color x)) →
      FuncClass color f
  | flipTrue (j : Fin c) :
      (∀ u : W n, Disjoint u (compOf color j) →
        GraphSampleDistance.asWord f u = true ∧ GraphSampleDistance.asWord f (u ∪ compOf color j) = false) →
      (∀ x : W n, j ∉ highOf color x →
        GraphSampleDistance.asWord f x = GraphSampleDistance.asWord f (normOf color x)) →
      (∀ x : W n, j ∈ highOf color x →
        GraphSampleDistance.asWord f x = false ∧ GraphSampleDistance.asWord f (normOf color x) = true) →
      FuncClass color f
  | flipFalse (j : Fin c) :
      (∀ u : W n, Disjoint u (compOf color j) →
        GraphSampleDistance.asWord f u = false ∧ GraphSampleDistance.asWord f (u ∪ compOf color j) = true) →
      (∀ x : W n, j ∉ highOf color x →
        GraphSampleDistance.asWord f x = GraphSampleDistance.asWord f (normOf color x)) →
      (∀ x : W n, j ∈ highOf color x →
        GraphSampleDistance.asWord f x = true ∧ GraphSampleDistance.asWord f (normOf color x) = false) →
      FuncClass color f

private theorem mem_norm_iff_of_not_high {n c : Nat} (color : Fin n → Fin c) (x : W n)
    (i : Fin n) (hnh : color i ∉ highOf color x) :
    i ∈ normOf color x ↔ i ∈ x := by
  simp only [highOf, Finset.mem_filter, Finset.mem_univ, true_and] at hnh
  simp only [normOf, Finset.mem_filter, hnh, not_false_eq_true, and_true]

private theorem mem_of_high {n c : Nat} (color : Fin n → Fin c) (x : W n)
    (i : Fin n) (hh : color i ∈ highOf color x) :
    i ∈ x ∧ i ∉ normOf color x := by
  have hsub : compOf color (color i) ⊆ x := (Finset.mem_filter.mp hh).2
  have hic : i ∈ compOf color (color i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact ⟨hsub hic, fun hin => (Finset.mem_filter.mp hin).2 hsub⟩

private theorem funcClass_neg {n c : Nat} (color : Fin n → Fin c) (i : Fin n) :
    FuncClass color (neg i) := by
  apply FuncClass.flipTrue (color i)
  · intro u hd
    have hiu : i ∉ u := fun h => Finset.disjoint_left.mp hd h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    have hic : i ∈ u ∪ compOf color (color i) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    simp [GraphSampleDistance.asWord, neg, hiu, hic]
  · intro x hnh
    simp [GraphSampleDistance.asWord, neg, mem_norm_iff_of_not_high color x i hnh]
  · intro x hh
    obtain ⟨h1, h2⟩ := mem_of_high color x i hh
    simp [GraphSampleDistance.asWord, neg, h1, h2]

private theorem funcClass_pos {n c : Nat} (color : Fin n → Fin c) (i : Fin n) :
    FuncClass color (pos i) := by
  apply FuncClass.flipFalse (color i)
  · intro u hd
    have hiu : i ∉ u := fun h => Finset.disjoint_left.mp hd h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    have hic : i ∈ u ∪ compOf color (color i) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    simp [GraphSampleDistance.asWord, pos, hiu, hic]
  · intro x hnh
    simp [GraphSampleDistance.asWord, pos, mem_norm_iff_of_not_high color x i hnh]
  · intro x hh
    obtain ⟨h1, h2⟩ := mem_of_high color x i hh
    simp [GraphSampleDistance.asWord, pos, h1, h2]

private theorem funcClass_zz {n c : Nat} {E : Finset (Fin n × Fin n)} {color : Fin n → Fin c}
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {e : Fin n × Fin n} (he : e ∈ E) :
    FuncClass color (zz e) := by
  have hc : color e.1 = color e.2 := color_eq_of_edge hpart he
  apply FuncClass.flipTrue (color e.1)
  · intro u hd
    have h1u : e.1 ∉ u := fun h => Finset.disjoint_left.mp hd h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    have h2u : e.2 ∉ u := fun h => Finset.disjoint_left.mp hd h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩)
    have h1c : e.1 ∈ u ∪ compOf color (color e.1) := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    simp [GraphSampleDistance.asWord, zz, h1u, h2u, h1c]
  · intro x hnh
    have h1 := mem_norm_iff_of_not_high color x e.1 hnh
    have h2 := mem_norm_iff_of_not_high color x e.2 (hc ▸ hnh)
    simp [GraphSampleDistance.asWord, zz, h1, h2]
  · intro x hh
    obtain ⟨a1, b1⟩ := mem_of_high color x e.1 hh
    obtain ⟨a2, b2⟩ := mem_of_high color x e.2 (hc ▸ hh)
    simp [GraphSampleDistance.asWord, zz, a1, b1, a2, b2]

private theorem funcClass_edge_inv {n c : Nat} {E : Finset (Fin n × Fin n)} {color : Fin n → Fin c}
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    {e : Fin n × Fin n} (he : e ∈ E) :
    FuncClass color (oz e) ∧ FuncClass color (zo e) ∧
    FuncClass color (eqBit e) ∧ FuncClass color (xorBit e) := by
  have hc : color e.1 = color e.2 := color_eq_of_edge hpart he
  have hstep : ∀ (op : Bool → Bool → Bool), op false false = op true true →
      FuncClass color (fun x => op (x e.1) (x e.2)) := by
    intro op hop
    apply FuncClass.inv
    intro x
    by_cases hh : color e.1 ∈ highOf color x
    · obtain ⟨a1, b1⟩ := mem_of_high color x e.1 hh
      obtain ⟨a2, b2⟩ := mem_of_high color x e.2 (hc ▸ hh)
      simp [GraphSampleDistance.asWord, a1, b1, a2, b2, hop]
    · have h1 := mem_norm_iff_of_not_high color x e.1 hh
      have h2 := mem_norm_iff_of_not_high color x e.2 (hc ▸ hh)
      simp [GraphSampleDistance.asWord, h1, h2]
  exact ⟨hstep (fun a b => a && !b) rfl, hstep (fun a b => !a && b) rfl,
    hstep (fun a b => a == b) rfl, hstep (fun a b => xor a b) rfl⟩

private theorem funcClass_target_raw {n c : Nat} {E : Finset (Fin n × Fin n)} {color : Fin n → Fin c}
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) :
    (∀ f ∈ target E, FuncClass color f) ∧ (∀ g ∈ raw E, FuncClass color g) := by
  constructor
  · intro f hf
    simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact funcClass_neg color i
    · exact funcClass_zz hpart he
    · exact (funcClass_edge_inv hpart he).1
    · exact (funcClass_edge_inv hpart he).2.1
  · intro g hg
    simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact FuncClass.inv (fun _ => rfl)
    · exact FuncClass.inv (fun _ => rfl)
    · exact funcClass_pos color i
    · exact (funcClass_edge_inv hpart he).2.2.1
    · exact (funcClass_edge_inv hpart he).2.2.2

private theorem funcClass_const_on_other {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {f : F n} {j k : Fin c} (hjk : j ≠ k)
    (hnh : ∀ x : W n, k ∉ highOf color x →
      GraphSampleDistance.asWord f x = GraphSampleDistance.asWord f (normOf color x))
    (hh : ∀ x : W n, k ∈ highOf color x →
      GraphSampleDistance.asWord f x = b1 ∧ GraphSampleDistance.asWord f (normOf color x) = b2)
    {u : W n} (hd : Disjoint u (compOf color j)) :
    GraphSampleDistance.asWord f (u ∪ compOf color j) = GraphSampleDistance.asWord f u := by
  have hnorm : normOf color (u ∪ compOf color j) = normOf color u := normOf_union_comp hsurj hd
  have hmem : k ∈ highOf color (u ∪ compOf color j) ↔ k ∈ highOf color u := by
    rw [highOf_union_comp hsurj hd, Finset.mem_insert]
    simp [hjk.symm]
  by_cases hk : k ∈ highOf color u
  · have h1 := (hh (u ∪ compOf color j) (hmem.mpr hk)).1
    have h2 := (hh u hk).1
    exact h1.trans h2.symm
  · have h1 := hnh (u ∪ compOf color j) (fun h => hk (hmem.mp h))
    have h2 := hnh u hk
    rw [h1, h2, hnorm]

private theorem gap_preserved_of_overlap {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (v w : W n → Nat) (D : Nat)
    (hcm : canonMassOf color v = canonMassOf color w)
    (hov : ∀ j : Fin c, D ≤ overlapOf color v j)
    {f g : F n} (hcf : FuncClass color f) (hcg : FuncClass color g)
    (hw : D ≤ gapOf w f g) : D ≤ gapOf v f g := by
  have hInvPair : ∀ (hinv : ∀ x : W n,
      (GraphSampleDistance.asWord f x ≠ GraphSampleDistance.asWord g x) ↔
      (GraphSampleDistance.asWord f (normOf color x) ≠ GraphSampleDistance.asWord g (normOf color x))),
      D ≤ gapOf v f g := by
    intro hinv
    have heq : gapOf v f g = gapOf w f g := by
      unfold gapOf
      convert sum_eq_of_fiber_inv color v w hcm _ hinv
    rw [heq]; exact hw
  have hFlipPair : ∀ (j : Fin c),
      (∀ u : W n, Disjoint u (compOf color j) →
        (GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u) ∨
        (GraphSampleDistance.asWord f (u ∪ compOf color j) ≠ GraphSampleDistance.asWord g (u ∪ compOf color j))) →
      D ≤ gapOf v f g := by
    intro j hpair
    refine (hov j).trans ?_
    unfold gapOf
    convert gap_ge_overlap_of_pair hsurj v j _ hpair
  rcases hcf with hfi | ⟨jf, hff, hfnh, hfh⟩ | ⟨jf, hff, hfnh, hfh⟩
  · rcases hcg with hgi | ⟨jg, hgf, _, _⟩ | ⟨jg, hgf, _, _⟩
    · exact hInvPair (fun x => by rw [hfi x, hgi x])
    · apply hFlipPair jg
      intro u hd
      have hfeq : GraphSampleDistance.asWord f (u ∪ compOf color jg) = GraphSampleDistance.asWord f u := by
        rw [hfi (u ∪ compOf color jg), hfi u, normOf_union_comp hsurj hd]
      obtain ⟨hg1, hg2⟩ := hgf u hd
      rw [hfeq, hg1, hg2]
      cases GraphSampleDistance.asWord f u <;> simp
    · apply hFlipPair jg
      intro u hd
      have hfeq : GraphSampleDistance.asWord f (u ∪ compOf color jg) = GraphSampleDistance.asWord f u := by
        rw [hfi (u ∪ compOf color jg), hfi u, normOf_union_comp hsurj hd]
      obtain ⟨hg1, hg2⟩ := hgf u hd
      rw [hfeq, hg1, hg2]
      cases GraphSampleDistance.asWord f u <;> simp
  · rcases hcg with hgi | ⟨jg, hgf, hgnh, hgh⟩ | ⟨jg, hgf, hgnh, hgh⟩
    · apply hFlipPair jf
      intro u hd
      have hgeq : GraphSampleDistance.asWord g (u ∪ compOf color jf) = GraphSampleDistance.asWord g u := by
        rw [hgi (u ∪ compOf color jf), hgi u, normOf_union_comp hsurj hd]
      obtain ⟨hf1, hf2⟩ := hff u hd
      rw [hgeq, hf1, hf2]
      cases GraphSampleDistance.asWord g u <;> simp
    · by_cases hjj : jf = jg
      · subst hjj
        apply hInvPair
        intro x
        by_cases hx : jf ∈ highOf color x
        · obtain ⟨a1, b1⟩ := hfh x hx
          obtain ⟨a2, b2⟩ := hgh x hx
          rw [a1, b1, a2, b2]; simp
        · rw [hfnh x hx, hgnh x hx]
      · apply hFlipPair jf
        intro u hd
        have hgeq := funcClass_const_on_other hsurj hjj hgnh hgh hd
        obtain ⟨hf1, hf2⟩ := hff u hd
        rw [hgeq, hf1, hf2]
        cases GraphSampleDistance.asWord g u <;> simp
    · by_cases hjj : jf = jg
      · subst hjj
        apply hInvPair
        intro x
        by_cases hx : jf ∈ highOf color x
        · obtain ⟨a1, b1⟩ := hfh x hx
          obtain ⟨a2, b2⟩ := hgh x hx
          rw [a1, b1, a2, b2]; simp
        · rw [hfnh x hx, hgnh x hx]
      · apply hFlipPair jf
        intro u hd
        have hgeq := funcClass_const_on_other hsurj hjj hgnh hgh hd
        obtain ⟨hf1, hf2⟩ := hff u hd
        rw [hgeq, hf1, hf2]
        cases GraphSampleDistance.asWord g u <;> simp
  · rcases hcg with hgi | ⟨jg, hgf, hgnh, hgh⟩ | ⟨jg, hgf, hgnh, hgh⟩
    · apply hFlipPair jf
      intro u hd
      have hgeq : GraphSampleDistance.asWord g (u ∪ compOf color jf) = GraphSampleDistance.asWord g u := by
        rw [hgi (u ∪ compOf color jf), hgi u, normOf_union_comp hsurj hd]
      obtain ⟨hf1, hf2⟩ := hff u hd
      rw [hgeq, hf1, hf2]
      cases GraphSampleDistance.asWord g u <;> simp
    · by_cases hjj : jf = jg
      · subst hjj
        apply hInvPair
        intro x
        by_cases hx : jf ∈ highOf color x
        · obtain ⟨a1, b1⟩ := hfh x hx
          obtain ⟨a2, b2⟩ := hgh x hx
          rw [a1, b1, a2, b2]; simp
        · rw [hfnh x hx, hgnh x hx]
      · apply hFlipPair jf
        intro u hd
        have hgeq := funcClass_const_on_other hsurj hjj hgnh hgh hd
        obtain ⟨hf1, hf2⟩ := hff u hd
        rw [hgeq, hf1, hf2]
        cases GraphSampleDistance.asWord g u <;> simp
    · by_cases hjj : jf = jg
      · subst hjj
        apply hInvPair
        intro x
        by_cases hx : jf ∈ highOf color x
        · obtain ⟨a1, b1⟩ := hfh x hx
          obtain ⟨a2, b2⟩ := hgh x hx
          rw [a1, b1, a2, b2]; simp
        · rw [hfnh x hx, hgnh x hx]
      · apply hFlipPair jf
        intro u hd
        have hgeq := funcClass_const_on_other hsurj hjj hgnh hgh hd
        obtain ⟨hf1, hf2⟩ := hff u hd
        rw [hgeq, hf1, hf2]
        cases GraphSampleDistance.asWord g u <;> simp

private def shiftDir {n c : Nat} (color : Fin n → Fin c) (k : Fin c) (v : W n → Nat) (x : W n) : Nat :=
  if Disjoint x (compOf color k) then max (v x) (v (x ∪ compOf color k))
  else if compOf color k ⊆ x then min (v (x \ compOf color k)) (v x)
  else v x

private theorem shiftDir_disjoint {n c : Nat} (color : Fin n → Fin c) (k : Fin c) (v : W n → Nat)
    {u : W n} (hd : Disjoint u (compOf color k)) :
    shiftDir color k v u = max (v u) (v (u ∪ compOf color k)) := by
  simp [shiftDir, hd]

private theorem shiftDir_union {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (k : Fin c) (v : W n → Nat)
    {u : W n} (hd : Disjoint u (compOf color k)) :
    shiftDir color k v (u ∪ compOf color k) = min (v u) (v (u ∪ compOf color k)) := by
  have hnd : ¬ Disjoint (u ∪ compOf color k) (compOf color k) := by
    intro h
    obtain ⟨i, hi⟩ := compOf_nonempty hsurj k
    exact Finset.disjoint_left.mp h (Finset.mem_union_right _ hi) hi
  have hsub : compOf color k ⊆ u ∪ compOf color k := Finset.subset_union_right
  have hsdiff : (u ∪ compOf color k) \ compOf color k = u := Finset.union_sdiff_cancel_right hd
  simp [shiftDir, hnd, hsub, hsdiff]

private theorem shiftDir_other {n c : Nat} (color : Fin n → Fin c) (k : Fin c) (v : W n → Nat)
    {x : W n} (hnd : ¬ Disjoint x (compOf color k)) (hns : ¬ compOf color k ⊆ x) :
    shiftDir color k v x = v x := by
  simp [shiftDir, hnd, hns]

private theorem sum_pair_decomp {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (k : Fin c) (A : Finset (W n)) (f : W n → Nat)
    (hclosed : ∀ u : W n, Disjoint u (compOf color k) → (u ∈ A ↔ u ∪ compOf color k ∈ A)) :
    A.sum f =
      (A.filter fun u => Disjoint u (compOf color k)).sum (fun u => f u + f (u ∪ compOf color k)) +
      (A.filter fun x => ¬ Disjoint x (compOf color k) ∧ ¬ compOf color k ⊆ x).sum f := by
  let S0 := A.filter fun u => Disjoint u (compOf color k)
  let S1 := S0.image (fun u => u ∪ compOf color k)
  let Sm := A.filter fun x => ¬ Disjoint x (compOf color k) ∧ ¬ compOf color k ⊆ x
  have hinj : Set.InjOn (fun u => u ∪ compOf color k) S0 := by
    intro u1 hu1 u2 hu2 heq
    dsimp only at heq
    have h1 := Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hu1).2
    have h2 := Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hu2).2
    rw [← h1, ← h2, heq]
  have hS1_eq : S1 = A.filter (fun x => compOf color k ⊆ x) := by
    ext x
    simp only [S1, S0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨huA, hud⟩, rfl⟩
      exact ⟨(hclosed u hud).mp huA, Finset.subset_union_right⟩
    · rintro ⟨hxA, hsub⟩
      refine ⟨x \ compOf color k, ⟨?_, Finset.sdiff_disjoint⟩, Finset.sdiff_union_of_subset hsub⟩
      exact (hclosed _ Finset.sdiff_disjoint).mpr (by rwa [Finset.sdiff_union_of_subset hsub])
  have hdis01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [hS1_eq] at hx1
    obtain ⟨i, hi⟩ := compOf_nonempty hsurj k
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hx0).2 ((Finset.mem_filter.mp hx1).2 hi) hi
  have hdis01m : Disjoint (S0 ∪ S1) Sm := by
    rw [Finset.disjoint_left]
    intro x hx hxm
    simp only [Sm, Finset.mem_filter] at hxm
    rcases Finset.mem_union.mp hx with hx0 | hx1
    · exact hxm.2.1 (Finset.mem_filter.mp hx0).2
    · rw [hS1_eq] at hx1; exact hxm.2.2 (Finset.mem_filter.mp hx1).2
  have hunion : A = (S0 ∪ S1) ∪ Sm := by
    ext x
    simp only [Finset.mem_union, hS1_eq, S0, Sm, Finset.mem_filter]
    constructor
    · intro hxA
      by_cases hd : Disjoint x (compOf color k)
      · exact Or.inl (Or.inl ⟨hxA, hd⟩)
      · by_cases hs : compOf color k ⊆ x
        · exact Or.inl (Or.inr ⟨hxA, hs⟩)
        · exact Or.inr ⟨hxA, hd, hs⟩
    · rintro ((⟨hxA, _⟩ | ⟨hxA, _⟩) | ⟨hxA, _, _⟩) <;> exact hxA
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdis01m, Finset.sum_union hdis01, Finset.sum_image hinj, ← Finset.sum_add_distrib]

private theorem shiftDir_canonMass {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (k : Fin c) (v : W n → Nat) :
    canonMassOf color (shiftDir color k v) = canonMassOf color v := by
  funext z
  unfold canonMassOf
  have hcl : ∀ u : W n, Disjoint u (compOf color k) →
      (u ∈ Finset.univ.filter (fun x : W n => normOf color x = z) ↔
       u ∪ compOf color k ∈ Finset.univ.filter (fun x : W n => normOf color x = z)) := by
    intro u hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, normOf_union_comp hsurj hd]
  rw [sum_pair_decomp hsurj k _ (shiftDir color k v) hcl,
      sum_pair_decomp hsurj k _ v hcl]
  congr 1
  · apply Finset.sum_congr rfl
    intro u hu
    have hd := (Finset.mem_filter.mp hu).2
    rw [shiftDir_disjoint color k v hd, shiftDir_union hsurj k v hd]
    omega
  · apply Finset.sum_congr rfl
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rw [shiftDir_other color k v hx'.1 hx'.2]

private theorem shiftDir_overlap_same {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (k : Fin c) (v : W n → Nat) :
    overlapOf color (shiftDir color k v) k = overlapOf color v k := by
  unfold overlapOf
  apply Finset.sum_congr rfl
  intro u hu
  have hd := (Finset.mem_filter.mp hu).2
  rw [shiftDir_disjoint color k v hd, shiftDir_union hsurj k v hd]
  omega

private theorem shiftDir_overlap_ne {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {j k : Fin c} (hjk : j ≠ k) (v : W n → Nat) :
    overlapOf color v j ≤ overlapOf color (shiftDir color k v) j := by
  unfold overlapOf
  have hdis_jk : Disjoint (compOf color j) (compOf color k) := compOf_disjoint color hjk
  have hcl : ∀ u : W n, Disjoint u (compOf color k) →
      (u ∈ Finset.univ.filter (fun u : W n => Disjoint u (compOf color j)) ↔
       u ∪ compOf color k ∈ Finset.univ.filter (fun u : W n => Disjoint u (compOf color j))) := by
    intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_union_left]
    exact ⟨fun h => ⟨h, hdis_jk.symm⟩, fun h => h.1⟩
  rw [sum_pair_decomp hsurj k _ (fun u => min (v u) (v (u ∪ compOf color j))) hcl,
      sum_pair_decomp hsurj k _ (fun u => min (shiftDir color k v u) (shiftDir color k v (u ∪ compOf color j))) hcl]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro u hu
    have hduj : Disjoint u (compOf color j) := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hduk : Disjoint u (compOf color k) := (Finset.mem_filter.mp hu).2
    have hd_uj_k : Disjoint (u ∪ compOf color j) (compOf color k) :=
      Finset.disjoint_union_left.mpr ⟨hduk, hdis_jk⟩
    have hcomm : (u ∪ compOf color k) ∪ compOf color j = (u ∪ compOf color j) ∪ compOf color k := by
      ext i; simp only [Finset.mem_union]; tauto
    rw [shiftDir_disjoint color k v hduk, shiftDir_disjoint color k v hd_uj_k,
        shiftDir_union hsurj k v hduk, hcomm, shiftDir_union hsurj k v hd_uj_k]
    omega
  · apply Finset.sum_le_sum
    intro u hu
    have hduj : Disjoint u (compOf color j) := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hmix := (Finset.mem_filter.mp hu).2
    have hnd2 : ¬ Disjoint (u ∪ compOf color j) (compOf color k) := fun h =>
      hmix.1 (Finset.disjoint_union_left.mp h).1
    have hns2 : ¬ compOf color k ⊆ u ∪ compOf color j := by
      intro hsub
      apply hmix.2
      intro i hi
      rcases Finset.mem_union.mp (hsub hi) with hiu | hij
      · exact hiu
      · exact absurd hij (Finset.disjoint_left.mp hdis_jk.symm hi)
    rw [shiftDir_other color k v hmix.1 hmix.2, shiftDir_other color k v hnd2 hns2]

private theorem shiftDir_lex_lt {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (k : Fin c) (v : W n → Nat)
    {u0 : W n} (hd0 : Disjoint u0 (compOf color k)) (hlt : v u0 < v (u0 ∪ compOf color k)) :
    offCenterOf color (shiftDir color k v) < offCenterOf color v ∨
    (offCenterOf color (shiftDir color k v) = offCenterOf color v ∧
     potOf color (shiftDir color k v) < potOf color v) := by
  have hcl_univ : ∀ u : W n, Disjoint u (compOf color k) →
      (u ∈ (Finset.univ : Finset (W n)) ↔ u ∪ compOf color k ∈ (Finset.univ : Finset (W n))) := by
    intro _ _; simp
  have hoff_le : offCenterOf color (shiftDir color k v) ≤ offCenterOf color v := by
    have hrewrite : ∀ w : W n → Nat,
        offCenterOf color w = Finset.univ.sum (fun x => if normOf color x ≠ x then w x else 0) := by
      intro w; unfold offCenterOf; rw [Finset.sum_filter]
    rw [hrewrite, hrewrite,
        sum_pair_decomp hsurj k Finset.univ _ hcl_univ,
        sum_pair_decomp hsurj k Finset.univ _ hcl_univ]
    apply Nat.add_le_add
    · apply Finset.sum_le_sum
      intro u hu
      have hd := (Finset.mem_filter.mp hu).2
      have hne2 : normOf color (u ∪ compOf color k) ≠ u ∪ compOf color k := by
        rw [normOf_ne_self_iff hsurj, highOf_union_comp hsurj hd]
        exact Finset.insert_nonempty _ _
      rw [shiftDir_disjoint color k v hd, shiftDir_union hsurj k v hd]
      by_cases hne1 : normOf color u ≠ u
      · simp [hne1, hne2]
      · simp [hne1, hne2]
    · apply Finset.sum_le_sum
      intro x hx
      have hmix := (Finset.mem_filter.mp hx).2
      rw [shiftDir_other color k v hmix.1 hmix.2]
  by_cases hstrict : offCenterOf color (shiftDir color k v) < offCenterOf color v
  · exact Or.inl hstrict
  · right
    refine ⟨by omega, ?_⟩
    unfold potOf
    rw [sum_pair_decomp hsurj k Finset.univ _ hcl_univ,
        sum_pair_decomp hsurj k Finset.univ _ hcl_univ]
    have hright :
        (Finset.univ.filter fun x => ¬ Disjoint x (compOf color k) ∧ ¬ compOf color k ⊆ x).sum
          (fun x => (highOf color x).card * shiftDir color k v x) =
        (Finset.univ.filter fun x => ¬ Disjoint x (compOf color k) ∧ ¬ compOf color k ⊆ x).sum
          (fun x => (highOf color x).card * v x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hmix := (Finset.mem_filter.mp hx).2
      rw [shiftDir_other color k v hmix.1 hmix.2]
    rw [hright]
    apply Nat.add_lt_add_right
    apply Finset.sum_lt_sum
    · intro u hu
      have hd := (Finset.mem_filter.mp hu).2
      rw [shiftDir_disjoint color k v hd, shiftDir_union hsurj k v hd, highOf_union_comp_card hsurj hd]
      have hmin : min (v u) (v (u ∪ compOf color k)) ≤ v (u ∪ compOf color k) := min_le_right _ _
      have hsum : max (v u) (v (u ∪ compOf color k)) + min (v u) (v (u ∪ compOf color k)) =
          v u + v (u ∪ compOf color k) := max_add_min _ _
      nlinarith
    · refine ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩, ?_⟩
      rw [shiftDir_disjoint color k v hd0, shiftDir_union hsurj k v hd0, highOf_union_comp_card hsurj hd0]
      have hmax : max (v u0) (v (u0 ∪ compOf color k)) = v (u0 ∪ compOf color k) := max_eq_right hlt.le
      have hmin : min (v u0) (v (u0 ∪ compOf color k)) = v u0 := min_eq_left hlt.le
      rw [hmax, hmin]
      nlinarith

private def shiftDown {n c : Nat} (color : Fin n → Fin c) (x0 : W n) (v : W n → Nat) (x : W n) : Nat :=
  if x = x0 then v x0 - 1
  else if x = normOf color x0 then v (normOf color x0) + 1
  else v x

private theorem shiftDown_canonMass {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {x0 : W n} (hne : normOf color x0 ≠ x0)
    (v : W n → Nat) (hpos : 0 < v x0) :
    canonMassOf color (shiftDown color x0 v) = canonMassOf color v := by
  funext z
  unfold canonMassOf
  let Fz := Finset.univ.filter fun x : W n => normOf color x = z
  by_cases hz : normOf color x0 = z
  · change Fz.sum (shiftDown color x0 v) = Fz.sum v
    have hx0 : x0 ∈ Fz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have hnx0 : normOf color x0 ∈ Fz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (normOf_idem hsurj x0).trans hz⟩
    have hnx0_er : normOf color x0 ∈ Fz.erase x0 := Finset.mem_erase.mpr ⟨hne, hnx0⟩
    rw [← Finset.add_sum_erase Fz _ hx0, ← Finset.add_sum_erase (Fz.erase x0) _ hnx0_er]
    rw [← Finset.add_sum_erase Fz v hx0, ← Finset.add_sum_erase (Fz.erase x0) v hnx0_er]
    have hrest :
        (∑ y ∈ (Fz.erase x0).erase (normOf color x0), shiftDown color x0 v y) =
        (∑ y ∈ (Fz.erase x0).erase (normOf color x0), v y) := by
      apply Finset.sum_congr rfl
      intro y hy
      have h1 : y ≠ normOf color x0 := (Finset.mem_erase.mp hy).1
      have h2 : y ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      simp [shiftDown, h1, h2]
    rw [hrest]
    have hsd_x0 : shiftDown color x0 v x0 = v x0 - 1 := by simp [shiftDown]
    have hsd_nx0 : shiftDown color x0 v (normOf color x0) = v (normOf color x0) + 1 := by
      simp [shiftDown, hne]
    rw [hsd_x0, hsd_nx0]
    omega
  · apply Finset.sum_congr rfl
    intro y hy
    have hyz : normOf color y = z := (Finset.mem_filter.mp hy).2
    have h1 : y ≠ x0 := fun h => hz (h ▸ hyz)
    have h2 : y ≠ normOf color x0 := fun h => hz ((normOf_idem hsurj x0).symm.trans (h ▸ hyz))
    simp [shiftDown, h1, h2]

private theorem shiftDown_offCenter {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {x0 : W n} (hne : normOf color x0 ≠ x0)
    (v : W n → Nat) (hpos : 0 < v x0) :
    offCenterOf color (shiftDown color x0 v) < offCenterOf color v := by
  unfold offCenterOf
  let Off := Finset.univ.filter fun x : W n => normOf color x ≠ x
  have hx0 : x0 ∈ Off := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  rw [← Finset.add_sum_erase Off _ hx0, ← Finset.add_sum_erase Off v hx0]
  have hrest : (Off.erase x0).sum (shiftDown color x0 v) = (Off.erase x0).sum v := by
    apply Finset.sum_congr rfl
    intro y hy
    have h1 : y ≠ x0 := (Finset.mem_erase.mp hy).1
    have h2 : y ≠ normOf color x0 := by
      intro heq
      have hyne : normOf color y ≠ y := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
      rw [heq] at hyne
      exact hyne (normOf_idem hsurj x0)
    simp [shiftDown, h1, h2]
  rw [hrest]
  simp [shiftDown]
  omega

private theorem shiftDown_overlap_drop {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) {x0 : W n} (hne : normOf color x0 ≠ x0)
    (v : W n → Nat) (j : Fin c)
    (hdrop : overlapOf color (shiftDown color x0 v) j < overlapOf color v j) :
    overlapOf color v j ≤ overlapOf color (shiftDown color x0 v) j + 1 ∧
    ((Disjoint x0 (compOf color j) ∧ v x0 ≤ v (x0 ∪ compOf color j)) ∨
     (compOf color j ⊆ x0 ∧ v x0 ≤ v (x0 \ compOf color j))) := by
  let S0 := Finset.univ.filter fun u : W n => Disjoint u (compOf color j)
  have hge_other : ∀ u ∈ S0, u ≠ x0 → u ∪ compOf color j ≠ x0 →
      min (v u) (v (u ∪ compOf color j)) ≤
      min (shiftDown color x0 v u) (shiftDown color x0 v (u ∪ compOf color j)) := by
    intro u _ h1 h2
    have ha : v u ≤ shiftDown color x0 v u := by
      unfold shiftDown; split_ifs with ha1 ha2
      · exact absurd ha1 h1
      · subst ha2; omega
      · omega
    have hb : v (u ∪ compOf color j) ≤ shiftDown color x0 v (u ∪ compOf color j) := by
      unfold shiftDown; split_ifs with hb1 hb2
      · exact absurd hb1 h2
      · rw [hb2]; omega
      · omega
    omega
  have hdrop1 : ∀ u ∈ S0,
      min (v u) (v (u ∪ compOf color j)) ≤
      min (shiftDown color x0 v u) (shiftDown color x0 v (u ∪ compOf color j)) + 1 := by
    intro u _
    have ha : v u ≤ shiftDown color x0 v u + 1 := by
      unfold shiftDown; split_ifs with ha1 ha2
      · subst ha1; omega
      · subst ha2; omega
      · omega
    have hb : v (u ∪ compOf color j) ≤ shiftDown color x0 v (u ∪ compOf color j) + 1 := by
      unfold shiftDown; split_ifs with hb1 hb2
      · rw [hb1]; omega
      · rw [hb2]; omega
      · omega
    omega
  by_cases hd0 : Disjoint x0 (compOf color j)
  · have hx0 : x0 ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩
    have hrest :
        (S0.erase x0).sum (fun u => min (v u) (v (u ∪ compOf color j))) ≤
        (S0.erase x0).sum (fun u => min (shiftDown color x0 v u) (shiftDown color x0 v (u ∪ compOf color j))) := by
      apply Finset.sum_le_sum
      intro u hu
      have hu0 : u ≠ x0 := (Finset.mem_erase.mp hu).1
      have hu1 : u ∪ compOf color j ≠ x0 := by
        intro heq
        obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
        exact Finset.disjoint_left.mp hd0 (heq ▸ Finset.mem_union_right _ hi) hi
      exact hge_other u (Finset.mem_erase.mp hu).2 hu0 hu1
    have hsum1 : overlapOf color v j ≤ overlapOf color (shiftDown color x0 v) j + 1 := by
      unfold overlapOf
      change S0.sum _ ≤ S0.sum _ + 1
      rw [← Finset.add_sum_erase S0 _ hx0, ← Finset.add_sum_erase S0 _ hx0]
      have h1 := hdrop1 x0 hx0
      omega
    have hlt_x0 : min (shiftDown color x0 v x0) (shiftDown color x0 v (x0 ∪ compOf color j)) <
        min (v x0) (v (x0 ∪ compOf color j)) := by
      unfold overlapOf at hdrop
      change S0.sum _ < S0.sum _ at hdrop
      rw [← Finset.add_sum_erase S0 _ hx0, ← Finset.add_sum_erase S0 _ hx0] at hdrop
      omega
    have hne_u : x0 ∪ compOf color j ≠ x0 := by
      intro heq
      obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
      exact Finset.disjoint_left.mp hd0 (heq ▸ Finset.mem_union_right _ hi) hi
    have hsd1 : shiftDown color x0 v x0 = v x0 - 1 := by simp [shiftDown]
    have hsd2 : v (x0 ∪ compOf color j) ≤ shiftDown color x0 v (x0 ∪ compOf color j) := by
      unfold shiftDown; split_ifs with h1 h2
      · exact absurd h1 hne_u
      · rw [h2]; omega
      · omega
    rw [hsd1] at hlt_x0
    exact ⟨hsum1, Or.inl ⟨hd0, by omega⟩⟩
  · by_cases hs0 : compOf color j ⊆ x0
    · let u0 := x0 \ compOf color j
      have hu0d : Disjoint u0 (compOf color j) := Finset.sdiff_disjoint
      have hu0mem : u0 ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0d⟩
      have hu0un : u0 ∪ compOf color j = x0 := Finset.sdiff_union_of_subset hs0
      have hrest :
          (S0.erase u0).sum (fun u => min (v u) (v (u ∪ compOf color j))) ≤
          (S0.erase u0).sum (fun u => min (shiftDown color x0 v u) (shiftDown color x0 v (u ∪ compOf color j))) := by
        apply Finset.sum_le_sum
        intro u hu
        have hne1 : u ≠ x0 := fun h => hd0 (h ▸ (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2)
        have hne2 : u ∪ compOf color j ≠ x0 := by
          intro heq
          have hud := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
          have hu_eq : u = u0 := by
            rw [← Finset.union_sdiff_cancel_right hud, heq]
          exact (Finset.mem_erase.mp hu).1 hu_eq
        exact hge_other u (Finset.mem_erase.mp hu).2 hne1 hne2
      have hsum1 : overlapOf color v j ≤ overlapOf color (shiftDown color x0 v) j + 1 := by
        unfold overlapOf
        change S0.sum _ ≤ S0.sum _ + 1
        rw [← Finset.add_sum_erase S0 _ hu0mem, ← Finset.add_sum_erase S0 _ hu0mem]
        have h1 := hdrop1 u0 hu0mem
        omega
      have hlt_u0 : min (shiftDown color x0 v u0) (shiftDown color x0 v (u0 ∪ compOf color j)) <
          min (v u0) (v (u0 ∪ compOf color j)) := by
        unfold overlapOf at hdrop
        change S0.sum _ < S0.sum _ at hdrop
        rw [← Finset.add_sum_erase S0 _ hu0mem, ← Finset.add_sum_erase S0 _ hu0mem] at hdrop
        omega
      rw [hu0un] at hlt_u0
      have hu0_ne : u0 ≠ x0 := fun h => hd0 (h ▸ hu0d)
      have hsd1 : v u0 ≤ shiftDown color x0 v u0 := by
        unfold shiftDown; split_ifs with h1 h2
        · exact absurd h1 hu0_ne
        · rw [h2]; omega
        · omega
      have hsd2 : shiftDown color x0 v x0 = v x0 - 1 := by simp [shiftDown]
      rw [hsd2] at hlt_u0
      dsimp only [u0] at hlt_u0 hsd1
      exact ⟨hsum1, Or.inr ⟨hs0, by omega⟩⟩
    · exfalso
      have hle : overlapOf color v j ≤ overlapOf color (shiftDown color x0 v) j := by
        unfold overlapOf
        apply Finset.sum_le_sum
        intro u hu
        have hud := (Finset.mem_filter.mp hu).2
        have h1 : u ≠ x0 := fun h => hd0 (h ▸ hud)
        have h2 : u ∪ compOf color j ≠ x0 := fun h => hs0 (h ▸ Finset.subset_union_right)
        exact hge_other u hu h1 h2
      omega

private theorem downMono_subset {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (v : W n → Nat)
    (hdm : ∀ u : W n, ∀ k : Fin c, Disjoint u (compOf color k) → v (u ∪ compOf color k) ≤ v u)
    {z : W n} {A B : Finset (Fin c)} (hAB : A ⊆ B) (hB : B ⊆ availOf color z) :
    v (cubeWord color z B) ≤ v (cubeWord color z A) := by
  have hgen : ∀ (D : Finset (Fin c)) (A : Finset (Fin c)),
      Disjoint A D → A ∪ D ⊆ availOf color z →
      v (cubeWord color z (A ∪ D)) ≤ v (cubeWord color z A) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro A _ _; simp
    | insert k D hk ih =>
      intro A hdis hsub
      have hA_sub : A ⊆ availOf color z := Finset.subset_union_left.trans hsub
      have hk_av : k ∈ availOf color z := hsub (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      have hkA : k ∉ A := fun h => Finset.disjoint_left.mp hdis h (Finset.mem_insert_self _ _)
      have hAD_sub : insert k A ∪ D ⊆ availOf color z := by
        intro j hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hk_av
          · exact hA_sub h1'
        · exact hsub (Finset.mem_union_right _ (Finset.mem_insert_of_mem h2))
      have hAD_dis : Disjoint (insert k A) D := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hk, Disjoint.mono_right (Finset.subset_insert _ _) hdis⟩
      have heq : A ∪ insert k D = insert k A ∪ D := by
        ext j; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [heq]
      have h1 := ih (insert k A) hAD_dis hAD_sub
      have h2 : v (cubeWord color z (insert k A)) ≤ v (cubeWord color z A) := by
        rw [cubeWord_insert]
        exact hdm _ k (cubeWord_disjoint color hA_sub hk_av hkA)
      exact h1.trans h2
  have hun : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hun]
  exact hgen (B \ A) A Finset.disjoint_sdiff (hun.symm ▸ hB)

private theorem overlap_ge_two_pow_of_downMono {n c : Nat} {color : Fin n → Fin c}
    (hsurj : Function.Surjective color) (v : W n → Nat)
    (hdm : ∀ u : W n, ∀ k : Fin c, Disjoint u (compOf color k) → v (u ∪ compOf color k) ≤ v u)
    {x0 : W n} (hpos : 0 < v x0) {j : Fin c} (hj : j ∈ highOf color x0) :
    2 ^ ((highOf color x0).card - 1) ≤ overlapOf color v j := by
  let z := normOf color x0
  let S := highOf color x0
  have hz : normOf color z = z := normOf_idem hsurj x0
  have hS_av : S ⊆ availOf color z := fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, normOf_disjoint_high color x0 hk⟩
  have hx0_eq : cubeWord color z S = x0 := cubeWord_eq_self color x0
  let P := (S.erase j).powerset
  have hP_card : P.card = 2 ^ (S.card - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem hj]
  let img := P.image (cubeWord color z)
  have hinj : Set.InjOn (cubeWord color z) P := by
    intro A hA B hB heq
    exact cubeWord_injOn hsurj hz
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans ((Finset.erase_subset _ _).trans hS_av)))
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans ((Finset.erase_subset _ _).trans hS_av)))
      heq
  have himg_sub : img ⊆ Finset.univ.filter (fun u : W n => Disjoint u (compOf color j)) := by
    intro u hu
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hu
    have hAe : A ⊆ S.erase j := Finset.mem_powerset.mp hA
    have hjA : j ∉ A := fun h => (Finset.mem_erase.mp (hAe h)).1 rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cubeWord_disjoint color (hAe.trans ((Finset.erase_subset _ _).trans hS_av)) (hS_av hj) hjA⟩
  have hterm : ∀ A ∈ P, 1 ≤ min (v (cubeWord color z A)) (v (cubeWord color z A ∪ compOf color j)) := by
    intro A hA
    have hAe : A ⊆ S.erase j := Finset.mem_powerset.mp hA
    have hAS : A ⊆ S := hAe.trans (Finset.erase_subset _ _)
    have hAiS : insert j A ⊆ S := Finset.insert_subset_iff.mpr ⟨hj, hAS⟩
    have h1 : v x0 ≤ v (cubeWord color z A) := hx0_eq ▸ downMono_subset hsurj v hdm hAS hS_av
    have h2 : v x0 ≤ v (cubeWord color z A ∪ compOf color j) := by
      rw [← cubeWord_insert]
      exact hx0_eq ▸ downMono_subset hsurj v hdm hAiS hS_av
    omega
  calc 2 ^ (S.card - 1)
      = P.sum (fun _ => 1) := by simp [hP_card]
    _ ≤ P.sum (fun A => min (v (cubeWord color z A)) (v (cubeWord color z A ∪ compOf color j))) :=
        Finset.sum_le_sum hterm
    _ = img.sum (fun u => min (v u) (v (u ∪ compOf color j))) :=
        (Finset.sum_image (f := fun u => min (v u) (v (u ∪ compOf color j))) hinj).symm
    _ ≤ overlapOf color v j := Finset.sum_le_sum_of_subset himg_sub

private theorem backward_dir (D r : Nat) (hDr : D < 2 ^ r)
    (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (hsort : ∀ e ∈ E, e.1 < e.2) (hsurj : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (w : W n → Nat)
    (hvalid : ∀ lost : W n → Nat, (∑ x, lost x) < D →
      ∀ (S : W n) (p : Nat),
        let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : W n) => !(bit i x)
        let same := fun (e : Fin n × Fin n) (x : W n) => bit e.1 x == bit e.2 x
        let rawS : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
          E.image same ∪ E.image (fun e x => !(same e x))
        let needS := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
          E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
        let L := (rawS ∪ S.image neg).toList
        (∃ C : Circuit,
          Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needS, ∃ j < L.length + C.size,
            ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
              (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) :
    ∃ v : W n → Nat,
      canonMassOf color v = canonMassOf color w ∧
      (∀ lost : W n → Nat, (∑ x, lost x) < D →
        ∀ (S : W n) (p : Nat),
          let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
          let neg := fun (i : Fin n) (x : W n) => !(bit i x)
          let same := fun (e : Fin n × Fin n) (x : W n) => bit e.1 x == bit e.2 x
          let rawS : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
            E.image same ∪ E.image (fun e x => !(same e x))
          let needS := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
            E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
          let L := (rawS ∪ S.image neg).toList
          (∃ C : Circuit,
            Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needS, ∃ j < L.length + C.size,
              ∀ x ∈ Finset.univ.filter (fun x => lost x < v x),
                (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
          (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ∧
      (∀ x : W n, 0 < v x → (highOf color x).card ≤ r) ∧
      offCenterOf color v ≤ 2 * c * D := by
  by_cases hD0 : D = 0
  · subst hD0
    let v : W n → Nat := fun x => if normOf color x = x then canonMassOf color w x else 0
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · funext z
      unfold canonMassOf
      by_cases hz : normOf color z = z
      · have h1 : (Finset.univ.filter fun x : W n => normOf color x = z).sum v = v z := by
          apply Finset.sum_eq_single z
          · intro x hx hne
            have hnx : normOf color x = z := (Finset.mem_filter.mp hx).2
            have hnx_ne : normOf color x ≠ x := fun h => hne (hnx.symm.trans h).symm
            exact if_neg hnx_ne
          · intro hnot
            exfalso
            apply hnot
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rw [h1]
        exact if_pos hz
      · have hempty : ∀ x : W n, normOf color x ≠ z := by
          intro x hxz
          exact hz (hxz ▸ normOf_idem hsurj x)
        have hf : Finset.univ.filter (fun x : W n => normOf color x = z) = ∅ := by
          ext x; simp [hempty x]
        simp [hf]
    · intro lost hsum; omega
    · intro x hpos
      have hnx : normOf color x = x := by
        by_contra h; simp [v, h] at hpos
      rw [(normOf_eq_self_iff hsurj x).mp hnx]
      simp
    · unfold offCenterOf
      have hz : (Finset.univ.filter fun x : W n => normOf color x ≠ x).sum v = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hne := (Finset.mem_filter.mp hx).2
        simp [v, hne]
      omega
  · have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
    obtain ⟨hov_w, hgap_tt_w, hgap_tr_w⟩ :=
      (valid_iff_criterion E color hsort hsurj hpart D hDpos w).mp hvalid
    have hex1 : ∃ m : Nat, ∃ u : W n → Nat,
        canonMassOf color u = canonMassOf color w ∧ (∀ j, D ≤ overlapOf color u j) ∧
        offCenterOf color u = m := ⟨offCenterOf color w, w, rfl, hov_w, rfl⟩
    let m1 := Nat.find hex1
    have hm1_spec := Nat.find_spec hex1
    have hm1_min : ∀ u : W n → Nat, canonMassOf color u = canonMassOf color w →
        (∀ j, D ≤ overlapOf color u j) → m1 ≤ offCenterOf color u := by
      intro u h1 h2
      exact Nat.find_min' hex1 ⟨u, h1, h2, rfl⟩
    have hex2 : ∃ m : Nat, ∃ u : W n → Nat,
        canonMassOf color u = canonMassOf color w ∧ (∀ j, D ≤ overlapOf color u j) ∧
        offCenterOf color u = m1 ∧ potOf color u = m := by
      obtain ⟨u, h1, h2, h3⟩ := hm1_spec
      exact ⟨potOf color u, u, h1, h2, h3, rfl⟩
    let m2 := Nat.find hex2
    obtain ⟨v, hcm_v, hov_v, hoff_v, hpot_v⟩ := Nat.find_spec hex2
    have hm2_min : ∀ u : W n → Nat, canonMassOf color u = canonMassOf color w →
        (∀ j, D ≤ overlapOf color u j) → offCenterOf color u = m1 → m2 ≤ potOf color u := by
      intro u h1 h2 h3
      exact Nat.find_min' hex2 ⟨u, h1, h2, h3, rfl⟩
    have hdm : ∀ u : W n, ∀ k : Fin c, Disjoint u (compOf color k) →
        v (u ∪ compOf color k) ≤ v u := by
      intro u k hd
      by_contra hlt
      have hlt' : v u < v (u ∪ compOf color k) := by omega
      let v' := shiftDir color k v
      have hcm' : canonMassOf color v' = canonMassOf color w :=
        (shiftDir_canonMass hsurj k v).trans hcm_v
      have hov' : ∀ j : Fin c, D ≤ overlapOf color v' j := by
        intro j
        by_cases hjk : j = k
        · subst hjk; rw [shiftDir_overlap_same hsurj j v]; exact hov_v j
        · exact (hov_v j).trans (shiftDir_overlap_ne hsurj hjk v)
      have hlex := shiftDir_lex_lt hsurj k v hd hlt'
      have hm1_le := hm1_min v' hcm' hov'
      dsimp only [v'] at hm1_le
      rcases hlex with h1 | ⟨h1, h2⟩
      · omega
      · have hm2_le := hm2_min v' hcm' hov' (h1.trans hoff_v)
        dsimp only [v'] at hm2_le
        omega
    have htight : ∀ x : W n, normOf color x ≠ x → 0 < v x →
        ∃ j : Fin c, overlapOf color v j = D ∧
          ((Disjoint x (compOf color j) ∧ v x ≤ v (x ∪ compOf color j)) ∨
           (compOf color j ⊆ x ∧ v x ≤ v (x \ compOf color j))) := by
      intro x hne hpos
      let v' := shiftDown color x v
      have hcm' : canonMassOf color v' = canonMassOf color w :=
        (shiftDown_canonMass hsurj hne v hpos).trans hcm_v
      have hoff' : offCenterOf color v' < offCenterOf color v :=
        shiftDown_offCenter hsurj hne v hpos
      have hnot_ov : ¬ ∀ j : Fin c, D ≤ overlapOf color v' j := by
        intro hall
        have hm1_le := hm1_min v' hcm' hall
        omega
      push Not at hnot_ov
      obtain ⟨j, hjlt⟩ := hnot_ov
      have hdrop : overlapOf color v' j < overlapOf color v j := lt_of_lt_of_le hjlt (hov_v j)
      obtain ⟨h1, h2⟩ := shiftDown_overlap_drop hsurj hne v j hdrop
      have hov_eq : overlapOf color v j = D := by
        have hvj := hov_v j
        dsimp only [v'] at hjlt
        omega
      exact ⟨j, hov_eq, h2⟩
    have hvalid_v := (valid_iff_criterion E color hsort hsurj hpart D hDpos v).mpr (by
      obtain ⟨hct, hcr⟩ := funcClass_target_raw hpart
      exact ⟨hov_v,
        fun f hf g hg hne => gap_preserved_of_overlap hsurj v w D hcm_v hov_v (hct f hf) (hct g hg) (hgap_tt_w f hf g hg hne),
        fun f hf g hg => gap_preserved_of_overlap hsurj v w D hcm_v hov_v (hct f hf) (hcr g hg) (hgap_tr_w f hf g hg)⟩)
    have hrad : ∀ x : W n, 0 < v x → (highOf color x).card ≤ r := by
      intro x hpos
      by_cases hne : normOf color x = x
      · rw [(normOf_eq_self_iff hsurj x).mp hne]; simp
      · obtain ⟨j, hjD, hcase⟩ := htight x hne hpos
        rcases hcase with ⟨hd, hle⟩ | ⟨hsub, _⟩
        · have hpos2 : 0 < v (x ∪ compOf color j) := by omega
          have hjmem : j ∈ highOf color (x ∪ compOf color j) := by
            rw [highOf_union_comp hsurj hd]; exact Finset.mem_insert_self _ _
          have hpow := overlap_ge_two_pow_of_downMono hsurj v hdm hpos2 hjmem
          rw [highOf_union_comp_card hsurj hd, Nat.add_sub_cancel, hjD] at hpow
          have hlt2 : 2 ^ (highOf color x).card < 2 ^ r := lt_of_le_of_lt hpow hDr
          have hlt_r : (highOf color x).card < r := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2
          omega
        · have hjmem : j ∈ highOf color x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
          have hpow := overlap_ge_two_pow_of_downMono hsurj v hdm hpos hjmem
          rw [hjD] at hpow
          have hlt2 : 2 ^ ((highOf color x).card - 1) < 2 ^ r := lt_of_le_of_lt hpow hDr
          have hlt_r : (highOf color x).card - 1 < r :=
            (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2
          omega
    have hoff_bound : offCenterOf color v ≤ 2 * c * D := by
      let term (j : Fin c) (x : W n) : Nat :=
        if overlapOf color v j = D then
          if Disjoint x (compOf color j) then min (v x) (v (x ∪ compOf color j))
          else if compOf color j ⊆ x then min (v (x \ compOf color j)) (v x)
          else 0
        else 0
      have hv_le : ∀ x ∈ Finset.univ.filter (fun x : W n => normOf color x ≠ x),
          v x ≤ Finset.univ.sum (fun j : Fin c => term j x) := by
        intro x hx
        by_cases hpos : 0 < v x
        · obtain ⟨j, hjD, hcase⟩ := htight x (Finset.mem_filter.mp hx).2 hpos
          have htj : v x ≤ term j x := by
            rcases hcase with ⟨hd, hle⟩ | ⟨hsub, hle⟩
            · simp only [term, hjD, hd, ↓reduceIte]; omega
            · have hnd : ¬ Disjoint x (compOf color j) := by
                intro hd
                obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
                exact Finset.disjoint_left.mp hd (hsub hi) hi
              simp only [term, hjD, hnd, hsub, ↓reduceIte]; omega
          exact htj.trans (Finset.single_le_sum (f := fun j => term j x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        · omega
      have h1 : offCenterOf color v ≤
          (Finset.univ : Finset (W n)).sum (fun x => Finset.univ.sum (fun j : Fin c => term j x)) :=
        (Finset.sum_le_sum hv_le).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      rw [Finset.sum_comm] at h1
      have h2 : ∀ j : Fin c, (Finset.univ : Finset (W n)).sum (term j) ≤ 2 * D := by
        intro j
        have hcl : ∀ u : W n, Disjoint u (compOf color j) →
            (u ∈ (Finset.univ : Finset (W n)) ↔ u ∪ compOf color j ∈ (Finset.univ : Finset (W n))) := by
          intro _ _; simp
        rw [sum_pair_decomp hsurj j Finset.univ (term j) hcl]
        have hmix0 : (Finset.univ.filter fun x : W n =>
            ¬ Disjoint x (compOf color j) ∧ ¬ compOf color j ⊆ x).sum (term j) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have h := (Finset.mem_filter.mp hx).2
          simp [term, h.1, h.2]
        rw [hmix0, Nat.add_zero]
        by_cases hjD : overlapOf color v j = D
        · have heq : (Finset.univ.filter fun u : W n => Disjoint u (compOf color j)).sum
              (fun u => term j u + term j (u ∪ compOf color j)) =
              2 * overlapOf color v j := by
            unfold overlapOf
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u hu
            have hd := (Finset.mem_filter.mp hu).2
            have hnd : ¬ Disjoint (u ∪ compOf color j) (compOf color j) := by
              intro h; obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
              exact Finset.disjoint_left.mp h (Finset.mem_union_right _ hi) hi
            have hsub : compOf color j ⊆ u ∪ compOf color j := Finset.subset_union_right
            have hsdiff : (u ∪ compOf color j) \ compOf color j = u := Finset.union_sdiff_cancel_right hd
            simp only [term, hjD, hd, hnd, hsub, hsdiff, ↓reduceIte]
            omega
          rw [heq, hjD]
        · have hz : (Finset.univ.filter fun u : W n => Disjoint u (compOf color j)).sum
              (fun u => term j u + term j (u ∪ compOf color j)) = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            simp [term, hjD]
          omega
      calc offCenterOf color v
          ≤ Finset.univ.sum (fun j : Fin c => Finset.univ.sum (term j)) := h1
        _ ≤ Finset.univ.sum (fun _ : Fin c => 2 * D) := Finset.sum_le_sum (fun j _ => h2 j)
        _ = c * (2 * D) := by simp
        _ = 2 * c * D := by ring
    exact ⟨v, hcm_v, hvalid_v, hrad, hoff_bound⟩

private theorem forward_dir (D r : Nat) (hge : 2 ^ r ≤ D)
    (hAll : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
      (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
      (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
        ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
      ∀ w : W n → Nat,
        (∀ lost : W n → Nat, (∑ x, lost x) < D →
          ∀ (S : W n) (p : Nat),
            let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
            let neg := fun (i : Fin n) (x : W n) => !(bit i x)
            let same := fun (e : Fin n × Fin n) (x : W n) => bit e.1 x == bit e.2 x
            let rawS : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
              E.image same ∪ E.image (fun e x => !(same e x))
            let needS := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
              E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
            let L := (rawS ∪ S.image neg).toList
            (∃ C : Circuit,
              Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
              C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needS, ∃ j < L.length + C.size,
                ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                  (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
            (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) →
        ∃ v : W n → Nat,
          canonMassOf color v = canonMassOf color w ∧
          (∀ lost : W n → Nat, (∑ x, lost x) < D →
            ∀ (S : W n) (p : Nat),
              let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
              let neg := fun (i : Fin n) (x : W n) => !(bit i x)
              let same := fun (e : Fin n × Fin n) (x : W n) => bit e.1 x == bit e.2 x
              let rawS : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
                E.image same ∪ E.image (fun e x => !(same e x))
              let needS := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
                E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
              let L := (rawS ∪ S.image neg).toList
              (∃ C : Circuit,
                Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
                C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needS, ∃ j < L.length + C.size,
                  ∀ x ∈ Finset.univ.filter (fun x => lost x < v x),
                    (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
              (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ∧
          (∀ x : W n, 0 < v x → (highOf color x).card ≤ r) ∧
          offCenterOf color v ≤ 2 * c * D) : False := by
  have hDpos : 0 < D := lt_of_lt_of_le (Nat.two_pow_pos r) hge
  let k := Nat.log 2 D
  let H := 2 ^ k
  have hHD : H ≤ D := Nat.pow_log_le_self 2 (by omega)
  have hDlt : D < 2 * H := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) D
    rw [Nat.pow_succ] at this
    dsimp only [H, k]; omega
  have hrk : r ≤ k := Nat.le_log_of_pow_le (by omega : 1 < 2) hge
  let c := k + 1
  let n := 2 * c
  let a : Fin c → Fin n := fun j => ⟨2 * j.val, by omega⟩
  let b : Fin c → Fin n := fun j => ⟨2 * j.val + 1, by omega⟩
  let color : Fin n → Fin c := fun i => ⟨i.val / 2, by omega⟩
  let E : Finset (Fin n × Fin n) := Finset.univ.image fun j : Fin c => (a j, b j)
  have hsort : ∀ e ∈ E, e.1 < e.2 := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    simp [Fin.lt_def, a, b]
  have hsurj : Function.Surjective color := by
    intro j
    exact ⟨a j, Fin.ext (by simp [color, a])⟩
  have hca : ∀ j : Fin c, color (a j) = j := fun j => Fin.ext (by simp [color, a])
  have hcb : ∀ j : Fin c, color (b j) = j := fun j => Fin.ext (by simp [color, b]; omega)
  have ha_inj : Function.Injective a := fun j1 j2 h => Fin.ext (by have := congrArg Fin.val h; dsimp [a] at this; omega)
  have hb_inj : Function.Injective b := fun j1 j2 h => Fin.ext (by have := congrArg Fin.val h; dsimp [b] at this; omega)
  have hab_ne : ∀ j1 j2 : Fin c, a j1 ≠ b j2 := fun j1 j2 h => by
    have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hcomp_eq : ∀ j : Fin c, compOf color j = {a j, b j} := by
    intro j; ext i
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, color, a, b]
    omega
  have hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z) := by
    intro Z
    constructor
    · intro hE i1 i2 hci
      let j := color i1
      have h1 : i1 = a j ∨ i1 = b j := by
        have : i1 ∈ compOf color j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [hcomp_eq] at this; simpa using this
      have h2 : i2 = a j ∨ i2 = b j := by
        have : i2 ∈ compOf color j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci.symm⟩
        rw [hcomp_eq] at this; simpa using this
      have hab : a j ∈ Z ↔ b j ∈ Z := hE (a j, b j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> tauto
    · intro hC e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact hC (a j) (b j) ((hca j).trans (hcb j).symm)
  let zOf : Fin c → W n := fun j => (Finset.univ.erase j).image a
  let row10 : W n := Finset.univ.image a
  let sw01 : Fin c → W n := fun j => insert (b j) ((Finset.univ.erase j).image a)
  have ha_row10 : ∀ l : Fin c, a l ∈ row10 := fun l => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hb_row10 : ∀ l : Fin c, b l ∉ row10 := by
    intro l h; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact hab_ne j l hj
  have ha_sw01 : ∀ j l : Fin c, a l ∈ sw01 j ↔ l ≠ j := by
    intro j l
    simp only [sw01, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨m, hmj, hml⟩)
      · exact absurd h (hab_ne l j)
      · rw [← ha_inj hml]; exact hmj
    · intro hlj; right; exact ⟨l, hlj, rfl⟩
  have hb_sw01 : ∀ j l : Fin c, b l ∈ sw01 j ↔ l = j := by
    intro j l
    simp only [sw01, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨m, _, hml⟩)
      · exact hb_inj h
      · exact absurd hml (hab_ne m l)
    · rintro rfl; left; rfl
  have ha_zOf : ∀ j l : Fin c, a l ∈ zOf j ↔ l ≠ j := by
    intro j l
    simp only [zOf, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨m, hmj, hml⟩ => ha_inj hml ▸ hmj, fun h => ⟨l, h, rfl⟩⟩
  have hb_zOf : ∀ j l : Fin c, b l ∉ zOf j := by
    intro j l h; obtain ⟨m, _, hm⟩ := Finset.mem_image.mp h; exact hab_ne m l hm
  have hnorm_empty : normOf color (∅ : W n) = ∅ := by simp [normOf]
  have hnorm_zOf : ∀ j : Fin c, normOf color (zOf j) = zOf j := by
    intro j
    rw [normOf_eq_self_iff hsurj]
    ext l
    simp only [highOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hsub
    exact hb_zOf j l (hsub (by rw [hcomp_eq]; simp))
  have hnorm_row10 : normOf color row10 = row10 := by
    rw [normOf_eq_self_iff hsurj]
    ext l
    simp only [highOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hsub
    exact hb_row10 l (hsub (by rw [hcomp_eq]; simp))
  have hnorm_sw01 : ∀ j : Fin c, normOf color (sw01 j) = sw01 j := by
    intro j
    rw [normOf_eq_self_iff hsurj]
    ext l
    simp only [highOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hsub
    by_cases hlj : l = j
    · subst hlj
      have := hsub (show a l ∈ compOf color l by rw [hcomp_eq]; simp)
      exact (ha_sw01 l l).mp this rfl
    · have := hsub (show b l ∈ compOf color l by rw [hcomp_eq]; simp)
      exact hlj ((hb_sw01 j l).mp this)
  have hav_empty : availOf color (∅ : W n) = Finset.univ := by
    ext j; simp [availOf]
  have hav_zOf : ∀ j : Fin c, availOf color (zOf j) = {j} := by
    intro j; ext l
    simp only [availOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hcomp_eq, Finset.disjoint_insert_left, Finset.disjoint_singleton_left, hb_zOf j l,
      not_false_eq_true, and_true, ha_zOf j l, not_not]
  have hav_row10 : availOf color row10 = ∅ := by
    ext l
    simp only [availOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      hcomp_eq, Finset.disjoint_insert_left, ha_row10 l, not_true_eq_false, false_and, not_false_eq_true]
  have hav_sw01 : ∀ j : Fin c, availOf color (sw01 j) = ∅ := by
    intro j; ext l
    simp only [availOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      hcomp_eq, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    by_cases hlj : l = j
    · subst hlj; simp [hb_sw01]
    · simp [ha_sw01, hlj]
  have hrow10_ne_empty : row10 ≠ ∅ := by
    intro h
    have h0 : a ⟨0, by omega⟩ ∈ row10 := ha_row10 ⟨0, by omega⟩
    rw [h] at h0; exact Finset.notMem_empty _ h0
  have hsw01_ne_empty : ∀ j : Fin c, sw01 j ≠ ∅ := by
    intro j h
    have h0 : b j ∈ sw01 j := (hb_sw01 j j).mpr rfl
    rw [h] at h0; exact Finset.notMem_empty _ h0
  have hsw01_ne_row10 : ∀ j : Fin c, sw01 j ≠ row10 := by
    intro j h
    have h0 : b j ∈ sw01 j := (hb_sw01 j j).mpr rfl
    rw [h] at h0; exact hb_row10 j h0
  have hsw01_inj : Function.Injective sw01 := by
    intro j1 j2 h
    have h0 : b j1 ∈ sw01 j1 := (hb_sw01 j1 j1).mpr rfl
    rw [h] at h0; exact (hb_sw01 j2 j1).mp h0
  have hzOf_ne_row10 : ∀ j : Fin c, zOf j ≠ row10 := by
    intro j h
    have h0 : a j ∈ row10 := ha_row10 j
    rw [← h] at h0; exact (ha_zOf j j).mp h0 rfl
  have hzOf_ne_sw01 : ∀ j1 j2 : Fin c, zOf j1 ≠ sw01 j2 := by
    intro j1 j2 h
    have h0 : b j2 ∈ sw01 j2 := (hb_sw01 j2 j2).mpr rfl
    rw [← h] at h0; exact hb_zOf j1 j2 h0
  have hzOf_inj : Function.Injective zOf := by
    intro j1 j2 h
    by_contra hne
    have h0 : a j1 ∈ zOf j2 := (ha_zOf j2 j1).mpr hne
    rw [← h] at h0; exact (ha_zOf j1 j1).mp h0 rfl
  have hzOf_ne_empty : 1 < c → ∀ j : Fin c, zOf j ≠ ∅ := by
    intro hc1 j h
    have hex : ∃ l : Fin c, l ≠ j := by
      by_cases hj0 : j.val = 0
      · exact ⟨⟨1, hc1⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
    obtain ⟨l, hlj⟩ := hex
    have hl : a l ∈ zOf j := (ha_zOf j l).mpr hlj
    rw [h] at hl; exact Finset.notMem_empty _ hl
  let wPure : W n → Nat := fun x => if normOf color x = ∅ then 1 else 0
  let wSing : W n → Nat := fun x => if ∃ j : Fin c, normOf color x = zOf j ∧ 1 < c then D - H else 0
  let wComp : W n → Nat := fun x => if x = row10 ∨ ∃ j : Fin c, x = sw01 j then D else 0
  let w : W n → Nat := fun x => wPure x + wSing x + wComp x
  have hnorm_row10_fib : ∀ x : W n, normOf color x = row10 ↔ x = row10 := by
    intro x
    constructor
    · intro h
      have hmem : x ∈ Finset.univ.filter (fun y : W n => normOf color y = row10) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [fiber_eq_image_powerset hsurj hnorm_row10, hav_row10] at hmem
      simp only [Finset.powerset_empty, Finset.image_singleton, Finset.mem_singleton] at hmem
      simpa [cubeWord] using hmem
    · rintro rfl; exact hnorm_row10
  have hnorm_sw01_fib : ∀ j : Fin c, ∀ x : W n, normOf color x = sw01 j ↔ x = sw01 j := by
    intro j x
    constructor
    · intro h
      have hmem : x ∈ Finset.univ.filter (fun y : W n => normOf color y = sw01 j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [fiber_eq_image_powerset hsurj (hnorm_sw01 j), hav_sw01 j] at hmem
      simp only [Finset.powerset_empty, Finset.image_singleton, Finset.mem_singleton] at hmem
      simpa [cubeWord] using hmem
    · rintro rfl; exact hnorm_sw01 j
  have hw_pure : ∀ S : Finset (Fin c), w (cubeWord color ∅ S) = 1 := by
    intro S
    have hn : normOf color (cubeWord color ∅ S) = ∅ :=
      normOf_cubeWord hsurj hnorm_empty (by rw [hav_empty]; exact Finset.subset_univ _)
    have hp : wPure (cubeWord color ∅ S) = 1 := by simp [wPure, hn]
    have hs : wSing (cubeWord color ∅ S) = 0 := by
      simp only [wSing, hn]
      split_ifs with h
      · obtain ⟨j, hj, hc1⟩ := h; exact absurd hj.symm (hzOf_ne_empty hc1 j)
      · rfl
    have hc0 : wComp (cubeWord color ∅ S) = 0 := by
      simp only [wComp]
      split_ifs with h
      · rcases h with h1 | ⟨j, h1⟩
        · exact absurd (hn.symm.trans ((hnorm_row10_fib _).mpr h1)).symm hrow10_ne_empty
        · exact absurd (hn.symm.trans ((hnorm_sw01_fib j _).mpr h1)).symm (hsw01_ne_empty j)
      · rfl
    dsimp only [w]; omega
  have hd_zOf : ∀ j : Fin c, Disjoint (zOf j) (compOf color j) := by
    intro j
    have hj_av : j ∈ availOf color (zOf j) := by rw [hav_zOf j]; exact Finset.mem_singleton_self j
    exact (Finset.mem_filter.mp hj_av).2.symm
  have hw_zOf : 1 < c → ∀ j : Fin c, w (zOf j) = D - H ∧ w (zOf j ∪ compOf color j) = D - H := by
    intro hc1 j
    have hd : Disjoint (zOf j) (compOf color j) := hd_zOf j
    have hfor : ∀ x : W n, normOf color x = zOf j → w x = D - H := by
      intro x hx
      have hp : wPure x = 0 := by simp [wPure, hx, hzOf_ne_empty hc1 j]
      have hs : wSing x = D - H := by
        simp only [wSing]
        rw [if_pos ⟨j, hx, hc1⟩]
      have hc0 : wComp x = 0 := by
        simp only [wComp]
        split_ifs with h
        · rcases h with rfl | ⟨l, rfl⟩
          · rw [hnorm_row10] at hx; exact absurd hx.symm (hzOf_ne_row10 j)
          · rw [hnorm_sw01 l] at hx; exact absurd hx.symm (hzOf_ne_sw01 j l)
        · rfl
      dsimp only [w]; omega
    exact ⟨hfor (zOf j) (hnorm_zOf j),
      hfor (zOf j ∪ compOf color j) ((normOf_union_comp hsurj hd).trans (hnorm_zOf j))⟩
  have hw_row10 : w row10 = D := by
    have hp : wPure row10 = 0 := by simp [wPure, hnorm_row10, hrow10_ne_empty]
    have hs : wSing row10 = 0 := by
      simp only [wSing, hnorm_row10]
      split_ifs with h
      · obtain ⟨j, hj, _⟩ := h; exact absurd hj.symm (hzOf_ne_row10 j)
      · rfl
    have hc0 : wComp row10 = D := by simp [wComp]
    dsimp only [w]; omega
  have hw_sw01 : ∀ j : Fin c, w (sw01 j) = D := by
    intro j
    have hp : wPure (sw01 j) = 0 := by simp [wPure, hnorm_sw01 j, hsw01_ne_empty j]
    have hs : wSing (sw01 j) = 0 := by
      simp only [wSing, hnorm_sw01 j]
      split_ifs with h
      · obtain ⟨l, hl, _⟩ := h; exact absurd hl.symm (hzOf_ne_sw01 l j)
      · rfl
    have hc0 : wComp (sw01 j) = D := by
      simp only [wComp]; rw [if_pos (Or.inr ⟨j, rfl⟩)]
    dsimp only [w]; omega
  have hcm_empty : canonMassOf color w ∅ = 2 * H := by
    unfold canonMassOf
    rw [fiber_eq_image_powerset hsurj hnorm_empty, hav_empty,
        Finset.sum_image (by
          intro S1 _ S2 _ heq
          exact cubeWord_injOn hsurj hnorm_empty (by simp [hav_empty]) (by simp [hav_empty]) heq)]
    have h1 : (Finset.univ : Finset (Fin c)).powerset.sum (fun S => w (cubeWord color ∅ S)) =
        (Finset.univ : Finset (Fin c)).powerset.sum (fun _ => 1) :=
      Finset.sum_congr rfl (fun S _ => hw_pure S)
    rw [h1]
    simp only [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    dsimp only [c, H]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hcm_zOf : 1 < c → ∀ j : Fin c, canonMassOf color w (zOf j) = 2 * (D - H) := by
    intro hc1 j
    unfold canonMassOf
    rw [fiber_eq_image_powerset hsurj (hnorm_zOf j), hav_zOf j]
    have hps : ({j} : Finset (Fin c)).powerset = {∅, {j}} := by
      ext S; simp [Finset.subset_singleton_iff]
    rw [hps, Finset.image_insert, Finset.image_singleton]
    have hcw0 : cubeWord color (zOf j) ∅ = zOf j := by simp [cubeWord]
    have hcw1 : cubeWord color (zOf j) {j} = zOf j ∪ compOf color j := by simp [cubeWord]
    rw [hcw0, hcw1]
    have hne : zOf j ≠ zOf j ∪ compOf color j := by
      intro h
      have hb : b j ∈ zOf j ∪ compOf color j := Finset.mem_union_right _ (by rw [hcomp_eq]; simp)
      rw [← h] at hb; exact hb_zOf j j hb
    rw [Finset.sum_pair hne]
    change w (zOf j) + w (zOf j ∪ compOf color j) = 2 * (D - H)
    rw [(hw_zOf hc1 j).1, (hw_zOf hc1 j).2]
    omega
  have hcm_zero : ∀ z : W n, z ≠ ∅ → (∀ j : Fin c, 1 < c → z ≠ zOf j) →
      z ≠ row10 → (∀ j : Fin c, z ≠ sw01 j) → canonMassOf color w z = 0 := by
    intro z h1 h2 h3 h4
    unfold canonMassOf
    apply Finset.sum_eq_zero
    intro x hx
    have hnx : normOf color x = z := (Finset.mem_filter.mp hx).2
    have hp : wPure x = 0 := by simp [wPure, hnx, h1]
    have hs : wSing x = 0 := by
      simp only [wSing, hnx]
      split_ifs with h
      · obtain ⟨j, hj, hc1⟩ := h; exact absurd hj (h2 j hc1)
      · rfl
    have hc0 : wComp x = 0 := by
      simp only [wComp]
      split_ifs with h
      · rcases h with rfl | ⟨j, rfl⟩
        · rw [hnorm_row10] at hnx; exact absurd hnx.symm h3
        · rw [hnorm_sw01 j] at hnx; exact absurd hnx.symm (h4 j)
      · rfl
    change wPure x + wSing x + wComp x = 0
    omega
  have hov_w : ∀ j : Fin c, D ≤ overlapOf color w j := by
    intro j
    let Pj := (Finset.univ.erase j : Finset (Fin c)).powerset
    have hPj_card : Pj.card = H := by
      rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      dsimp only [c, H]; simp
    let img := Pj.image (cubeWord color ∅)
    have hinj : Set.InjOn (cubeWord color ∅) Pj := by
      intro S1 _ S2 _ heq
      exact cubeWord_injOn hsurj hnorm_empty (by simp [hav_empty]) (by simp [hav_empty]) heq
    have himg_sub : img ⊆ Finset.univ.filter (fun u : W n => Disjoint u (compOf color j)) := by
      intro u hu
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
      have hjS : j ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        cubeWord_disjoint color (by simp [hav_empty]) (by simp [hav_empty]) hjS⟩
    have himg_sum : img.sum (fun u => min (w u) (w (u ∪ compOf color j))) = H := by
      rw [Finset.sum_image hinj]
      have h1 : Pj.sum (fun S => min (w (cubeWord color ∅ S)) (w (cubeWord color ∅ S ∪ compOf color j))) =
          Pj.sum (fun _ => 1) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← cubeWord_insert, hw_pure S, hw_pure (insert j S)]
        simp
      rw [h1]; simp [hPj_card]
    by_cases hc1 : 1 < c
    · have hz_not_img : zOf j ∉ img := by
        intro hz
        obtain ⟨S, _, hS⟩ := Finset.mem_image.mp hz
        have h1 : normOf color (cubeWord color ∅ S) = ∅ :=
          normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])
        rw [hS, hnorm_zOf j] at h1
        exact hzOf_ne_empty hc1 j h1
      have hz_mem : zOf j ∈ Finset.univ.filter (fun u : W n => Disjoint u (compOf color j)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_zOf j⟩
      have hsub2 : insert (zOf j) img ⊆ Finset.univ.filter (fun u : W n => Disjoint u (compOf color j)) :=
        Finset.insert_subset_iff.mpr ⟨hz_mem, himg_sub⟩
      have hsum2 : (insert (zOf j) img).sum (fun u => min (w u) (w (u ∪ compOf color j))) = D := by
        rw [Finset.sum_insert hz_not_img, himg_sum, (hw_zOf hc1 j).1, (hw_zOf hc1 j).2, min_self]
        omega
      exact hsum2 ▸ Finset.sum_le_sum_of_subset hsub2
    · have hk0 : k = 0 := by dsimp only [c] at hc1; omega
      have hD1 : D = 1 := by dsimp only [H] at hHD hDlt; rw [hk0] at hHD hDlt; omega
      have hH1 : H = 1 := by dsimp only [H]; rw [hk0]; rfl
      calc D = H := by omega
        _ = img.sum (fun u => min (w u) (w (u ∪ compOf color j))) := himg_sum.symm
        _ ≤ overlapOf color w j := Finset.sum_le_sum_of_subset himg_sub
  have hgap_of_row : ∀ {f g : F n} {x : W n}, w x = D →
      GraphSampleDistance.asWord f x ≠ GraphSampleDistance.asWord g x → D ≤ gapOf w f g := by
    intro f g x hwx hne
    unfold gapOf
    have hx : x ∈ Finset.univ.filter (fun u : W n => GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact hwx ▸ Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hx
  have hvalid_w : ∀ lost : W n → Nat, (∑ x, lost x) < D →
      ∀ (S : W n) (p : Nat),
        let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
        let neg := fun (i : Fin n) (x : W n) => !(bit i x)
        let same := fun (e : Fin n × Fin n) (x : W n) => bit e.1 x == bit e.2 x
        let rawS : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
          E.image same ∪ E.image (fun e x => !(same e x))
        let needS := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
          E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
        let L := (rawS ∪ S.image neg).toList
        (∃ C : Circuit,
          Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needS, ∃ j < L.length + C.size,
            ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
              (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p := by
    apply (valid_iff_criterion E color hsort hsurj hpart D hDpos w).mpr
    have hsep_any : ∀ f ∈ target E, ∀ g ∈ target E ∪ raw E, f ≠ g → D ≤ gapOf w f g := by
      intro f hf g hg hne
      have hne_or_flip : ∀ (j : Fin c),
          (∀ u : W n, Disjoint u (compOf color j) →
            GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u ∨
            GraphSampleDistance.asWord f (u ∪ compOf color j) ≠ GraphSampleDistance.asWord g (u ∪ compOf color j)) →
          D ≤ gapOf w f g := fun j hp => (hov_w j).trans (by
            unfold gapOf; convert gap_ge_overlap_of_pair hsurj w j _ hp)
      have hdiff_row10 : GraphSampleDistance.asWord f row10 ≠ GraphSampleDistance.asWord g row10 → D ≤ gapOf w f g :=
        hgap_of_row hw_row10
      have hdiff_sw : ∀ j : Fin c,
          GraphSampleDistance.asWord f (sw01 j) ≠ GraphSampleDistance.asWord g (sw01 j) → D ≤ gapOf w f g :=
        fun j => hgap_of_row (hw_sw01 j)
      have hval_row10 : ∀ l : Fin c,
          GraphSampleDistance.asWord (pos (a l)) row10 = true ∧
          GraphSampleDistance.asWord (pos (b l)) row10 = false ∧
          GraphSampleDistance.asWord (neg (a l)) row10 = false ∧
          GraphSampleDistance.asWord (neg (b l)) row10 = true ∧
          GraphSampleDistance.asWord (eqBit (a l, b l)) row10 = false ∧
          GraphSampleDistance.asWord (xorBit (a l, b l)) row10 = true ∧
          GraphSampleDistance.asWord (zz (a l, b l)) row10 = false ∧
          GraphSampleDistance.asWord (oz (a l, b l)) row10 = true ∧
          GraphSampleDistance.asWord (zo (a l, b l)) row10 = false := by
        intro l; simp [GraphSampleDistance.asWord, pos, neg, eqBit, xorBit, zz, oz, zo, ha_row10 l, hb_row10 l]
      have hval_sw01_eq : ∀ j : Fin c,
          GraphSampleDistance.asWord (pos (a j)) (sw01 j) = false ∧
          GraphSampleDistance.asWord (pos (b j)) (sw01 j) = true ∧
          GraphSampleDistance.asWord (neg (a j)) (sw01 j) = true ∧
          GraphSampleDistance.asWord (neg (b j)) (sw01 j) = false ∧
          GraphSampleDistance.asWord (eqBit (a j, b j)) (sw01 j) = false ∧
          GraphSampleDistance.asWord (xorBit (a j, b j)) (sw01 j) = true ∧
          GraphSampleDistance.asWord (zz (a j, b j)) (sw01 j) = false ∧
          GraphSampleDistance.asWord (oz (a j, b j)) (sw01 j) = false ∧
          GraphSampleDistance.asWord (zo (a j, b j)) (sw01 j) = true := by
        intro j; simp [GraphSampleDistance.asWord, pos, neg, eqBit, xorBit, zz, oz, zo, ha_sw01 j j, hb_sw01 j j]
      have hval_sw01_ne : ∀ j l : Fin c, l ≠ j →
          GraphSampleDistance.asWord (eqBit (a l, b l)) (sw01 j) = false ∧
          GraphSampleDistance.asWord (xorBit (a l, b l)) (sw01 j) = true ∧
          GraphSampleDistance.asWord (oz (a l, b l)) (sw01 j) = true ∧
          GraphSampleDistance.asWord (zo (a l, b l)) (sw01 j) = false := by
        intro j l hlj
        simp [GraphSampleDistance.asWord, eqBit, xorBit, oz, zo, ha_sw01 j l, hb_sw01 j l, hlj]
      have hcf := (funcClass_target_raw hpart).1 f hf
      have hcg : FuncClass color g := by
        rcases Finset.mem_union.mp hg with hgt | hgr
        · exact (funcClass_target_raw hpart).1 g hgt
        · exact (funcClass_target_raw hpart).2 g hgr
      have hflip_auto : ∀ {jf : Fin c} {bf1 bf2 : Bool}, bf1 ≠ bf2 →
          (∀ u : W n, Disjoint u (compOf color jf) →
            GraphSampleDistance.asWord f u = bf1 ∧ GraphSampleDistance.asWord f (u ∪ compOf color jf) = bf2) →
          (∀ u : W n, Disjoint u (compOf color jf) →
            GraphSampleDistance.asWord g (u ∪ compOf color jf) = GraphSampleDistance.asWord g u) →
          D ≤ gapOf w f g := by
        intro jf bf1 bf2 hne_b hf' hg'
        apply hne_or_flip jf
        intro u hd
        obtain ⟨h1, h2⟩ := hf' u hd
        rw [h1, h2, hg' u hd]
        by_contra h
        push Not at h
        exact hne_b (h.1.trans h.2.symm)
      have hflip_auto_g : ∀ {jg : Fin c} {bg1 bg2 : Bool}, bg1 ≠ bg2 →
          (∀ u : W n, Disjoint u (compOf color jg) →
            GraphSampleDistance.asWord g u = bg1 ∧ GraphSampleDistance.asWord g (u ∪ compOf color jg) = bg2) →
          (∀ u : W n, Disjoint u (compOf color jg) →
            GraphSampleDistance.asWord f (u ∪ compOf color jg) = GraphSampleDistance.asWord f u) →
          D ≤ gapOf w f g := by
        intro jg bg1 bg2 hne_b hg' hf'
        apply hne_or_flip jg
        intro u hd
        obtain ⟨h1, h2⟩ := hg' u hd
        rw [h1, h2, hf' u hd]
        by_contra h
        push Not at h
        exact hne_b (h.1.symm.trans h.2)
      have hflip_opp : ∀ {j : Fin c} {b1 b2 : Bool}, b1 ≠ b2 →
          (∀ u : W n, Disjoint u (compOf color j) →
            GraphSampleDistance.asWord f u = b1 ∧ GraphSampleDistance.asWord f (u ∪ compOf color j) = b2) →
          (∀ u : W n, Disjoint u (compOf color j) →
            GraphSampleDistance.asWord g u = b2 ∧ GraphSampleDistance.asWord g (u ∪ compOf color j) = b1) →
          D ≤ gapOf w f g := by
        intro j b1 b2 hne_b hf' hg'
        apply hne_or_flip j
        intro u hd
        obtain ⟨h1, _⟩ := hf' u hd
        obtain ⟨h2, _⟩ := hg' u hd
        left; rw [h1, h2]; exact hne_b
      simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      have hmem_E : ∀ e ∈ E, ∃ j : Fin c, e = (a j, b j) := by
        intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact ⟨j, rfl⟩
      have hmem_i : ∀ i : Fin n, ∃ j : Fin c, i = a j ∨ i = b j := by
        intro i
        have : i ∈ compOf color (color i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [hcomp_eq] at this
        exact ⟨color i, by simpa using this⟩
      rcases hcf with hfi | ⟨jf, hff, hfnh, hfh⟩ | ⟨jf, hff, hfnh, hfh⟩
      · rcases hcg with hgi | ⟨jg, hgf, _, _⟩ | ⟨jg, hgf, _, _⟩
        · rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
          · exfalso
            have := hfi (cubeWord color ∅ {color i})
            have h1 : normOf color (cubeWord color ∅ {color i}) = ∅ :=
              normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])
            rw [h1] at this
            have hi1 : i ∈ cubeWord color ∅ {color i} := by
              simp [cubeWord, compOf]
            simp [GraphSampleDistance.asWord, neg, hi1] at this
          · exfalso
            obtain ⟨j, rfl⟩ := hmem_E e he
            have := hfi (cubeWord color ∅ {j})
            have h1 : normOf color (cubeWord color ∅ {j}) = ∅ :=
              normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])
            rw [h1] at this
            have ha1 : a j ∈ cubeWord color ∅ {j} := by
              simp [cubeWord, hcomp_eq]
            simp [GraphSampleDistance.asWord, zz, ha1] at this
          · obtain ⟨j, rfl⟩ := hmem_E e he
            simp only [Finset.mem_union, target, raw, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, Finset.mem_univ, true_and] at hg
            rcases hg with (((⟨i', rfl⟩ | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩) |
                ((((rfl | rfl) | ⟨i', rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
            · exfalso
              have := hgi (cubeWord color ∅ {color i'})
              rw [normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])] at this
              have hi1 : i' ∈ cubeWord color ∅ {color i'} := by simp [cubeWord, compOf]
              simp [GraphSampleDistance.asWord, neg, hi1] at this
            · exfalso
              obtain ⟨l, rfl⟩ := hmem_E e' he'
              have := hgi (cubeWord color ∅ {l})
              rw [normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])] at this
              have ha1 : a l ∈ cubeWord color ∅ {l} := by simp [cubeWord, hcomp_eq]
              simp [GraphSampleDistance.asWord, zz, ha1] at this
            · obtain ⟨l, rfl⟩ := hmem_E e' he'
              have hlj : l ≠ j := fun h => hne (by subst h; rfl)
              exact hdiff_sw j (by rw [(hval_sw01_eq j).2.2.2.2.2.2.2.1, (hval_sw01_ne j l hlj).2.2.1]; decide)
            · obtain ⟨l, rfl⟩ := hmem_E e' he'
              exact hdiff_row10 (by rw [(hval_row10 j).2.2.2.2.2.2.2.1, (hval_row10 l).2.2.2.2.2.2.2.2]; decide)
            · exact hdiff_row10 (by rw [(hval_row10 j).2.2.2.2.2.2.2.1]; simp [GraphSampleDistance.asWord])
            · exact hdiff_sw j (by rw [(hval_sw01_eq j).2.2.2.2.2.2.2.1]; simp [GraphSampleDistance.asWord])
            · exfalso
              have := hgi (cubeWord color ∅ {color i'})
              rw [normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])] at this
              have hi1 : i' ∈ cubeWord color ∅ {color i'} := by simp [cubeWord, compOf]
              simp [GraphSampleDistance.asWord, pos, hi1] at this
            · obtain ⟨l, rfl⟩ := hmem_E e' he'
              exact hdiff_row10 (by rw [(hval_row10 j).2.2.2.2.2.2.2.1, (hval_row10 l).2.2.2.2.1]; decide)
            · obtain ⟨l, rfl⟩ := hmem_E e' he'
              by_cases hlj : l = j
              · subst hlj
                exact hdiff_sw l (by rw [(hval_sw01_eq l).2.2.2.2.2.2.2.1, (hval_sw01_eq l).2.2.2.2.2.1]; decide)
              · exact hdiff_sw j (by rw [(hval_sw01_eq j).2.2.2.2.2.2.2.1, (hval_sw01_ne j l hlj).2.1]; decide)
          · obtain ⟨j, rfl⟩ := hmem_E e he
            simp only [Finset.mem_union, target, raw, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, Finset.mem_univ, true_and] at hg
            rcases hg with (((⟨i', rfl⟩ | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩) |
                ((((rfl | rfl) | ⟨i', rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
            · exfalso
              have := hgi (cubeWord color ∅ {color i'})
              rw [normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])] at this
              have hi1 : i' ∈ cubeWord color ∅ {color i'} := by simp [cubeWord, compOf]
              simp [GraphSampleDistance.asWord, neg, hi1] at this
            · exfalso
              obtain ⟨l, rfl⟩ := hmem_E e' he'
              have := hgi (cubeWord color ∅ {l})
              rw [normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])] at this
              have ha1 : a l ∈ cubeWord color ∅ {l} := by simp [cubeWord, hcomp_eq]
              simp [GraphSampleDistance.asWord, zz, ha1] at this
            · obtain ⟨l, rfl⟩ := hmem_E e' he'
              exact hdiff_row10 (by rw [(hval_row10 j).2.2.2.2.2.2.2.2, (hval_row10 l).2.2.2.2.2.2.2.1]; decide)
            · obtain ⟨l, rfl⟩ := hmem_E e' he'
              have hlj : l ≠ j := fun h => hne (by subst h; rfl)
              exact hdiff_sw j (by rw [(hval_sw01_eq j).2.2.2.2.2.2.2.2, (hval_sw01_ne j l hlj).2.2.2]; decide)
            · exact hdiff_sw j (by rw [(hval_sw01_eq j).2.2.2.2.2.2.2.2]; simp [GraphSampleDistance.asWord])
            · exact hdiff_row10 (by rw [(hval_row10 j).2.2.2.2.2.2.2.2]; simp [GraphSampleDistance.asWord])
            · exfalso
              have := hgi (cubeWord color ∅ {color i'})
              rw [normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])] at this
              have hi1 : i' ∈ cubeWord color ∅ {color i'} := by simp [cubeWord, compOf]
              simp [GraphSampleDistance.asWord, pos, hi1] at this
            · obtain ⟨l, rfl⟩ := hmem_E e' he'
              by_cases hlj : l = j
              · subst hlj
                exact hdiff_sw l (by rw [(hval_sw01_eq l).2.2.2.2.2.2.2.2, (hval_sw01_eq l).2.2.2.2.1]; decide)
              · exact hdiff_sw j (by rw [(hval_sw01_eq j).2.2.2.2.2.2.2.2, (hval_sw01_ne j l hlj).1]; decide)
            · obtain ⟨l, rfl⟩ := hmem_E e' he'
              exact hdiff_row10 (by rw [(hval_row10 j).2.2.2.2.2.2.2.2, (hval_row10 l).2.2.2.2.2.1]; decide)
        · exact hflip_auto_g (by decide) hgf (fun u hd => by rw [hfi (u ∪ compOf color jg), hfi u, normOf_union_comp hsurj hd])
        · exact hflip_auto_g (by decide) hgf (fun u hd => by rw [hfi (u ∪ compOf color jg), hfi u, normOf_union_comp hsurj hd])
      · rcases hcg with hgi | ⟨jg, hgf, hgnh, hgh⟩ | ⟨jg, hgf, hgnh, hgh⟩
        · exact hflip_auto (by decide) hff (fun u hd => by rw [hgi (u ∪ compOf color jf), hgi u, normOf_union_comp hsurj hd])
        · by_cases hjj : jf = jg
          · subst hjj
            have hident : ∀ h : F n, h ∈ target E ∪ raw E →
                (∀ u : W n, Disjoint u (compOf color jf) →
                  GraphSampleDistance.asWord h u = true ∧ GraphSampleDistance.asWord h (u ∪ compOf color jf) = false) →
                h = neg (a jf) ∨ h = neg (b jf) ∨ h = zz (a jf, b jf) := by
              intro h hh hfl
              have hval_fl := hfl (∅ : W n) (by simp)
              have hval_u : (∅ : W n) ∪ compOf color jf = {a jf, b jf} := by simp [hcomp_eq]
              rw [hval_u] at hval_fl
              simp only [Finset.mem_union, target, raw, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_image, Finset.mem_univ, true_and] at hh
              rcases hh with (((⟨i', rfl⟩ | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩) |
                  ((((rfl | rfl) | ⟨i', rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩)
              · obtain ⟨l, rfl | rfl⟩ := hmem_i i'
                · by_cases hlj : l = jf
                  · subst hlj; exact Or.inl rfl
                  · exfalso
                    have hne1 : a l ≠ a jf := fun h => hlj (ha_inj h)
                    have hne2 : a l ≠ b jf := hab_ne l jf
                    simp [GraphSampleDistance.asWord, neg, hne1, hne2] at hval_fl
                · by_cases hlj : l = jf
                  · subst hlj; exact Or.inr (Or.inl rfl)
                  · exfalso
                    have hne1 : b l ≠ a jf := fun h => hab_ne jf l h.symm
                    have hne2 : b l ≠ b jf := fun h => hlj (hb_inj h)
                    simp [GraphSampleDistance.asWord, neg, hne1, hne2] at hval_fl
              · obtain ⟨l, rfl⟩ := hmem_E e' he'
                by_cases hlj : l = jf
                · subst hlj; exact Or.inr (Or.inr rfl)
                · exfalso
                  have h1 : a l ≠ a jf := fun h => hlj (ha_inj h)
                  have h2 : a l ≠ b jf := hab_ne l jf
                  have h3 : b l ≠ a jf := fun h => hab_ne jf l h.symm
                  have h4 : b l ≠ b jf := fun h => hlj (hb_inj h)
                  simp [GraphSampleDistance.asWord, zz, h1, h2, h3, h4] at hval_fl
              · exfalso; simp [GraphSampleDistance.asWord, oz] at hval_fl
              · exfalso; simp [GraphSampleDistance.asWord, zo] at hval_fl
              · exfalso; simp [GraphSampleDistance.asWord] at hval_fl
              · exfalso; simp [GraphSampleDistance.asWord] at hval_fl
              · exfalso; simp [GraphSampleDistance.asWord, pos] at hval_fl
              · exfalso
                obtain ⟨l, rfl⟩ := hmem_E e' he'
                by_cases hlj : l = jf
                · subst hlj; simp [GraphSampleDistance.asWord, eqBit] at hval_fl
                · have h1 : a l ≠ a jf := fun h => hlj (ha_inj h)
                  have h2 : a l ≠ b jf := hab_ne l jf
                  have h3 : b l ≠ a jf := fun h => hab_ne jf l h.symm
                  have h4 : b l ≠ b jf := fun h => hlj (hb_inj h)
                  simp [GraphSampleDistance.asWord, eqBit, h1, h2, h3, h4] at hval_fl
              · exfalso; simp [GraphSampleDistance.asWord, xorBit] at hval_fl
            have hf_id := hident f (Finset.mem_union_left _ (by
              simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; exact hf)) hff
            have hg_id := hident g hg hgf
            rcases hf_id with rfl | rfl | rfl <;> rcases hg_id with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact hdiff_row10 (by rw [(hval_row10 jf).2.2.1, (hval_row10 jf).2.2.2.1]; decide)
            · exact hdiff_sw jf (by rw [(hval_sw01_eq jf).2.2.1, (hval_sw01_eq jf).2.2.2.2.2.2.1]; decide)
            · exact hdiff_row10 (by rw [(hval_row10 jf).2.2.2.1, (hval_row10 jf).2.2.1]; decide)
            · exact absurd rfl hne
            · exact hdiff_row10 (by rw [(hval_row10 jf).2.2.2.1, (hval_row10 jf).2.2.2.2.2.2.1]; decide)
            · exact hdiff_sw jf (by rw [(hval_sw01_eq jf).2.2.2.2.2.2.1, (hval_sw01_eq jf).2.2.1]; decide)
            · exact hdiff_row10 (by rw [(hval_row10 jf).2.2.2.2.2.2.1, (hval_row10 jf).2.2.2.1]; decide)
            · exact absurd rfl hne
          · exact hflip_auto (by decide) hff (fun u hd => funcClass_const_on_other hsurj hjj hgnh hgh hd)
        · by_cases hjj : jf = jg
          · subst hjj; exact hflip_opp (by decide) hff hgf
          · exact hflip_auto (by decide) hff (fun u hd => funcClass_const_on_other hsurj hjj hgnh hgh hd)
      · exfalso
        have hfl := hff (∅ : W n) (by simp)
        have hval_u : (∅ : W n) ∪ compOf color jf = {a jf, b jf} := by simp [hcomp_eq]
        rw [hval_u] at hfl
        rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
        · simp [GraphSampleDistance.asWord, neg] at hfl
        · simp [GraphSampleDistance.asWord, zz] at hfl
        · obtain ⟨l, rfl⟩ := hmem_E e he
          by_cases hlj : l = jf
          · subst hlj; simp [GraphSampleDistance.asWord, oz] at hfl
          · have h1 : a l ≠ a jf := fun h => hlj (ha_inj h)
            have h2 : a l ≠ b jf := hab_ne l jf
            simp [GraphSampleDistance.asWord, oz, h1, h2] at hfl
        · obtain ⟨l, rfl⟩ := hmem_E e he
          by_cases hlj : l = jf
          · subst hlj; simp [GraphSampleDistance.asWord, zo] at hfl
          · have h3 : b l ≠ a jf := fun h => hab_ne jf l h.symm
            have h4 : b l ≠ b jf := fun h => hlj (hb_inj h)
            simp [GraphSampleDistance.asWord, zo, h3, h4] at hfl
    exact ⟨hov_w,
      fun f hf g hg hne => hsep_any f hf g (Finset.mem_union_left _ hg) hne,
      fun f hf g hg => hsep_any f hf g (Finset.mem_union_right _ hg) (by
        intro heq
        subst heq
        have hdis : ∀ x : W n, ¬ (f ∈ target E ∧ f ∈ raw E) := by
          intro _
          have h1 := hf
          have h2 := hg
          simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1
          simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h1 with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
          · rcases h2 with (((h | h) | ⟨i', h⟩) | ⟨e', he', h⟩) | ⟨e', he', h⟩
            · have := congrFun h (fun _ => false); simp [neg] at this
            · have := congrFun h (fun _ => true); simp [neg] at this
            · have := congrFun h (fun _ => false); simp [neg, pos] at this
            · have := congrFun h (fun _ => true); simp [neg, eqBit] at this
            · have := congrFun h (fun _ => false); simp [neg, xorBit] at this
          · rcases h2 with (((h | h) | ⟨i', h⟩) | ⟨e', he', h⟩) | ⟨e', he', h⟩
            · have := congrFun h (fun _ => false); simp [zz] at this
            · have := congrFun h (fun _ => true); simp [zz] at this
            · have := congrFun h (fun _ => false); simp [zz, pos] at this
            · have := congrFun h (fun _ => true); simp [zz, eqBit] at this
            · have := congrFun h (fun _ => false); simp [zz, xorBit] at this
          · rcases h2 with (((h | h) | ⟨i', h⟩) | ⟨e', he', h⟩) | ⟨e', he', h⟩
            · have hlt := hsort e he
              have := congrFun h (fun u => decide (u = e.1))
              have hne' : e.2 ≠ e.1 := ne_of_gt hlt
              simp [oz, hne'] at this
            · have := congrFun h (fun _ => false); simp [oz] at this
            · have := congrFun h (fun _ => true); simp [oz, pos] at this
            · have := congrFun h (fun _ => false); simp [oz, eqBit] at this
            · have hlt := hsort e he
              have := congrFun h (fun u => decide (u = e'.2))
              have hlt' := hsort e' he'
              have hne' : e'.1 ≠ e'.2 := ne_of_lt hlt'
              by_cases h1 : e.1 = e'.2
              · have := congrFun h (fun u => decide (u = e'.1))
                have h2 : e.1 ≠ e'.1 := by rw [h1]; exact hne'.symm
                simp [oz, xorBit, h2, hne'.symm] at this
              · simp [oz, xorBit, h1, hne'] at this
          · rcases h2 with (((h | h) | ⟨i', h⟩) | ⟨e', he', h⟩) | ⟨e', he', h⟩
            · have hlt := hsort e he
              have := congrFun h (fun u => decide (u = e.2))
              have hne' : e.1 ≠ e.2 := ne_of_lt hlt
              simp [zo, hne'] at this
            · have := congrFun h (fun _ => false); simp [zo] at this
            · have := congrFun h (fun _ => true); simp [zo, pos] at this
            · have := congrFun h (fun _ => false); simp [zo, eqBit] at this
            · have hlt' := hsort e' he'
              have hne' : e'.1 ≠ e'.2 := ne_of_lt hlt'
              by_cases h1 : e.2 = e'.1
              · have := congrFun h (fun u => decide (u = e'.2))
                have h2 : e.2 ≠ e'.2 := by rw [h1]; exact hne'
                simp [zo, xorBit, h2, hne'] at this
              · have := congrFun h (fun u => decide (u = e'.1))
                simp [zo, xorBit, h1, hne'.symm] at this
        exact hdis ∅ ⟨hf, hg⟩)⟩
  obtain ⟨v, hcm_v, hvalid_v, hrad_v, _⟩ := hAll n c E color hsort hsurj hpart w hvalid_w
  obtain ⟨hov_v, _, _⟩ := (valid_iff_criterion E color hsort hsurj hpart D hDpos v).mp hvalid_v
  have hcm_v_empty : canonMassOf color v ∅ = 2 * H := by rw [hcm_v, hcm_empty]
  have hpure_ov : ∀ j : Fin c,
      H ≤ (Finset.univ.erase j : Finset (Fin c)).powerset.sum
        (fun S => min (v (cubeWord color ∅ S)) (v (cubeWord color ∅ (insert j S)))) := by
    intro j
    let Pj := (Finset.univ.erase j : Finset (Fin c)).powerset
    let S0 := Finset.univ.filter fun u : W n => Disjoint u (compOf color j)
    have hsplit : overlapOf color v j =
        (Finset.univ : Finset (W n)).sum (fun z =>
          (S0.filter (fun u => normOf color u = z)).sum (fun u => min (v u) (v (u ∪ compOf color j)))) := by
      unfold overlapOf
      change S0.sum _ = _
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    have hzero_fib : ∀ z : W n, z ≠ ∅ → (∀ hc1 : 1 < c, z ≠ zOf j) →
        (S0.filter (fun u => normOf color u = z)).sum (fun u => min (v u) (v (u ∪ compOf color j))) = 0 := by
      intro z hz1 hz2
      apply Finset.sum_eq_zero
      intro u hu
      have hud : Disjoint u (compOf color j) := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have huz : normOf color u = z := (Finset.mem_filter.mp hu).2
      have hnz : normOf color z = z := huz ▸ normOf_idem hsurj u
      have hj_av : j ∈ availOf color z := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← huz]
        exact Disjoint.mono_right (normOf_sub color u) hud.symm
      have hz_ne_row : z ≠ row10 := by
        intro heq; rw [heq, hav_row10] at hj_av; exact Finset.notMem_empty _ hj_av
      have hz_ne_sw : ∀ l : Fin c, z ≠ sw01 l := by
        intro l heq; rw [heq, hav_sw01 l] at hj_av; exact Finset.notMem_empty _ hj_av
      have hz_ne_other : ∀ l : Fin c, 1 < c → z ≠ zOf l := by
        intro l hc1 heq
        by_cases hlj : l = j
        · subst hlj; exact hz2 hc1 heq
        · rw [heq, hav_zOf l] at hj_av
          exact hlj (Finset.mem_singleton.mp hj_av).symm
      have hcmz : canonMassOf color v z = 0 := by
        rw [hcm_v]; exact hcm_zero z hz1 hz_ne_other hz_ne_row hz_ne_sw
      have hvu0 : v u = 0 := by
        have hle : v u ≤ canonMassOf color v z :=
          Finset.single_le_sum (s := Finset.univ.filter fun x : W n => normOf color x = z)
            (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩)
        omega
      simp [hvu0]
    have hfib_empty :
        (S0.filter (fun u => normOf color u = ∅)).sum (fun u => min (v u) (v (u ∪ compOf color j))) =
        Pj.sum (fun S => min (v (cubeWord color ∅ S)) (v (cubeWord color ∅ (insert j S)))) := by
      have hset : S0.filter (fun u => normOf color u = ∅) = Pj.image (cubeWord color ∅) := by
        ext u
        simp only [S0, Pj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨hud, hu0⟩
          refine ⟨highOf color u, ?_, ?_⟩
          · intro l hl
            exact Finset.mem_erase.mpr ⟨fun hlj => by
              subst hlj
              exact not_mem_highOf_of_disjoint hsurj hud hl, Finset.mem_univ _⟩
          · rw [← hu0, cubeWord_eq_self]
        · rintro ⟨S, hS, rfl⟩
          have hjS : j ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
          exact ⟨cubeWord_disjoint color (by simp [hav_empty]) (by simp [hav_empty]) hjS,
            normOf_cubeWord hsurj hnorm_empty (by simp [hav_empty])⟩
      rw [hset, Finset.sum_image (by
        intro S1 _ S2 _ heq
        exact cubeWord_injOn hsurj hnorm_empty (by simp [hav_empty]) (by simp [hav_empty]) heq)]
      apply Finset.sum_congr rfl
      intro S _
      rw [cubeWord_insert]
    have hovj := hov_v j
    rw [hsplit] at hovj
    by_cases hc1 : 1 < c
    · have htwo : (Finset.univ : Finset (W n)).sum (fun z =>
          (S0.filter (fun u => normOf color u = z)).sum (fun u => min (v u) (v (u ∪ compOf color j)))) =
          (S0.filter (fun u => normOf color u = ∅)).sum (fun u => min (v u) (v (u ∪ compOf color j))) +
          (S0.filter (fun u => normOf color u = zOf j)).sum (fun u => min (v u) (v (u ∪ compOf color j))) := by
        rw [← Finset.sum_subset (s₁ := {∅, zOf j}) (Finset.subset_univ _)]
        · exact Finset.sum_pair (hzOf_ne_empty hc1 j).symm
        · intro z _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hzero_fib z hnot.1 (fun _ => hnot.2)
      have hzj_le : (S0.filter (fun u => normOf color u = zOf j)).sum
          (fun u => min (v u) (v (u ∪ compOf color j))) ≤ D - H := by
        have hset : S0.filter (fun u => normOf color u = zOf j) = {zOf j} := by
          ext u
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hud, huz⟩
            have hmem : u ∈ Finset.univ.filter (fun y : W n => normOf color y = zOf j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
            rw [fiber_eq_image_powerset hsurj (hnorm_zOf j), hav_zOf j] at hmem
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hmem
            rcases Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hS) with rfl | rfl
            · simp [cubeWord]
            · exfalso
              obtain ⟨i, hi⟩ := compOf_nonempty hsurj j
              exact Finset.disjoint_left.mp hud (Finset.mem_union_right _ (by simp [hi])) hi
          · rintro rfl
            exact ⟨hd_zOf j, hnorm_zOf j⟩
        rw [hset, Finset.sum_singleton]
        have hcm_vz : canonMassOf color v (zOf j) = 2 * (D - H) := by rw [hcm_v, hcm_zOf hc1 j]
        have hne : zOf j ≠ zOf j ∪ compOf color j := by
          intro h
          have hb : b j ∈ zOf j ∪ compOf color j := Finset.mem_union_right _ (by rw [hcomp_eq]; simp)
          rw [← h] at hb; exact hb_zOf j j hb
        have hhd : Disjoint (zOf j) (compOf color j) := hd_zOf j
        have hpair_sub : ({zOf j, zOf j ∪ compOf color j} : Finset (W n)) ⊆
            Finset.univ.filter (fun x : W n => normOf color x = zOf j) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnorm_zOf j⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (normOf_union_comp hsurj hhd).trans (hnorm_zOf j)⟩
        have hsum_le := Finset.sum_le_sum_of_subset (f := v) hpair_sub
        rw [Finset.sum_pair hne] at hsum_le
        change v (zOf j) + v (zOf j ∪ compOf color j) ≤ canonMassOf color v (zOf j) at hsum_le
        omega
      rw [htwo, hfib_empty] at hovj
      dsimp only [Pj] at hovj
      omega
    · have hk0 : k = 0 := by dsimp only [c] at hc1; omega
      have hD1 : D = 1 := by dsimp only [H] at hHD hDlt; rw [hk0] at hHD hDlt; omega
      have hH1 : H = 1 := by dsimp only [H]; rw [hk0]; rfl
      have hone : (Finset.univ : Finset (W n)).sum (fun z =>
          (S0.filter (fun u => normOf color u = z)).sum (fun u => min (v u) (v (u ∪ compOf color j)))) =
          (S0.filter (fun u => normOf color u = ∅)).sum (fun u => min (v u) (v (u ∪ compOf color j))) := by
        rw [Finset.sum_eq_single (∅ : W n)]
        · intro z _ hz0; exact hzero_fib z hz0 (fun h => absurd h hc1)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hone, hfib_empty] at hovj
      dsimp only [Pj] at hovj
      omega
  have hconst_step : ∀ (j : Fin c) (S : Finset (Fin c)), j ∉ S →
      v (cubeWord color ∅ S) = v (cubeWord color ∅ (insert j S)) := by
    intro j
    let Pj := (Finset.univ.erase j : Finset (Fin c)).powerset
    have hsum_eq : Pj.sum (fun S => v (cubeWord color ∅ S) + v (cubeWord color ∅ (insert j S))) = 2 * H := by
      rw [← hcm_v_empty]
      unfold canonMassOf
      rw [fiber_eq_image_powerset hsurj hnorm_empty, hav_empty,
          Finset.sum_image (by
            intro S1 _ S2 _ heq
            exact cubeWord_injOn hsurj hnorm_empty (by simp [hav_empty]) (by simp [hav_empty]) heq)]
      let f := fun S : Finset (Fin c) => v (cubeWord color ∅ S)
      have hdisj : Disjoint Pj (Pj.image (insert j)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
        exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j T))).1 rfl
      have hinj_ins : Set.InjOn (insert j) (Pj : Set (Finset (Fin c))) := by
        intro S1 hS1 S2 hS2 heq
        have h1 : j ∉ S1 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS1 h)).1 rfl
        have h2 : j ∉ S2 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS2 h)).1 rfl
        have := congrArg (fun T => T.erase j) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      have hunion : (Finset.univ : Finset (Fin c)).powerset = Pj ∪ Pj.image (insert j) := by
        ext S
        simp only [Pj, Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
        constructor
        · intro _
          by_cases hj : j ∈ S
          · right
            refine ⟨S.erase j, fun l hl => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, Finset.mem_univ _⟩,
              Finset.insert_erase hj⟩
          · left
            intro l hl
            exact Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hl), Finset.mem_univ _⟩
        · intro _; exact Finset.subset_univ _
      rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj_ins, Finset.sum_add_distrib]
    have h2H : 2 * H ≤ Pj.sum (fun S => 2 * min (v (cubeWord color ∅ S)) (v (cubeWord color ∅ (insert j S)))) := by
      rw [← Finset.mul_sum]
      have hpo := hpure_ov j
      dsimp only [Pj]
      omega
    have hle_pt : ∀ S ∈ Pj,
        2 * min (v (cubeWord color ∅ S)) (v (cubeWord color ∅ (insert j S))) ≤
        v (cubeWord color ∅ S) + v (cubeWord color ∅ (insert j S)) := fun S _ => by omega
    have hall_eq : ∀ S ∈ Pj,
        2 * min (v (cubeWord color ∅ S)) (v (cubeWord color ∅ (insert j S))) =
        v (cubeWord color ∅ S) + v (cubeWord color ∅ (insert j S)) := by
      intro S hS
      by_contra hne
      have hlt_S : 2 * min (v (cubeWord color ∅ S)) (v (cubeWord color ∅ (insert j S))) <
          v (cubeWord color ∅ S) + v (cubeWord color ∅ (insert j S)) :=
        lt_of_le_of_ne (hle_pt S hS) hne
      have hsum_lt := Finset.sum_lt_sum hle_pt ⟨S, hS, hlt_S⟩
      omega
    intro S hjS
    have hSP : S ∈ Pj := Finset.mem_powerset.mpr (fun l hl =>
      Finset.mem_erase.mpr ⟨fun h => hjS (h ▸ hl), Finset.mem_univ _⟩)
    have := hall_eq S hSP
    omega
  have hconst_all : ∀ S : Finset (Fin c), v (cubeWord color ∅ S) = v (cubeWord color ∅ ∅) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rfl
    | insert j S hj ih => rw [← hconst_step j S hj, ih]
  have hv0_pos : 0 < v (cubeWord color ∅ ∅) := by
    have htot : (Finset.univ : Finset (Fin c)).powerset.sum (fun S => v (cubeWord color ∅ S)) = 2 * H := by
      rw [← hcm_v_empty]
      unfold canonMassOf
      rw [fiber_eq_image_powerset hsurj hnorm_empty, hav_empty,
          Finset.sum_image (by
            intro S1 _ S2 _ heq
            exact cubeWord_injOn hsurj hnorm_empty (by simp [hav_empty]) (by simp [hav_empty]) heq)]
    have hconst_sum : (Finset.univ : Finset (Fin c)).powerset.sum (fun S => v (cubeWord color ∅ S)) =
        (2 * H) * v (cubeWord color ∅ ∅) := by
      have h1 : (Finset.univ : Finset (Fin c)).powerset.sum (fun S => v (cubeWord color ∅ S)) =
          (Finset.univ : Finset (Fin c)).powerset.sum (fun _ => v (cubeWord color ∅ ∅)) :=
        Finset.sum_congr rfl (fun S _ => hconst_all S)
      rw [h1]
      simp only [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      dsimp only [c, H]
      rw [Nat.pow_succ]; ring
    have hHpos : 0 < H := Nat.two_pow_pos k
    have hmul : (2 * H) * v (cubeWord color ∅ ∅) = 2 * H := hconst_sum.symm.trans htot
    by_contra h0
    have hvz : v (cubeWord color ∅ ∅) = 0 := by omega
    rw [hvz, Nat.mul_zero] at hmul
    omega
  have hv_top : 0 < v (cubeWord color ∅ Finset.univ) := by
    rw [hconst_all Finset.univ]; exact hv0_pos
  have hrad_top := hrad_v (cubeWord color ∅ Finset.univ) hv_top
  rw [highOf_cubeWord hsurj hnorm_empty (by simp [hav_empty]), Finset.card_univ, Fintype.card_fin] at hrad_top
  dsimp only [c] at hrad_top
  omega

end

end PEqualNP.Outside.L_meta_59383

theorem PEqualNP.Outside.L_meta_59383 : (∀ D r : Nat,
  (
    ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
      (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
      (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
        ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let W := Finset (Fin n)
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
      let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
        E.image same ∪ E.image (fun e x => !(same e x))
      let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
        E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
      let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
      let valid := fun (D : Nat) (w : W → Nat) =>
        ∀ lost : W → Nat, (∑ x, lost x) < D →
          keeps (Finset.univ.filter (fun x => lost x < w x))
      let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
      let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
      let canonMass := fun (w : W → Nat) (z : W) =>
        (Finset.univ.filter (fun x : W => norm x = z)).sum w
      ∀ w : W → Nat, valid D w →
        ∃ v : W → Nat, canonMass v = canonMass w ∧ valid D v ∧
          (∀ x : W, 0 < v x →
            ((Finset.univ : Finset (Fin c)).filter (fun j => comp j ⊆ x)).card ≤ r) ∧
          ((Finset.univ : Finset W).filter (fun x => norm x ≠ x)).sum v ≤ 2*c*D
  ) ↔ D < 2^r) := by
  intro D r
  constructor
  · intro hAll
    by_contra hge
    push Not at hge
    refine PEqualNP.Outside.L_meta_59383.forward_dir D r hge (fun n c E color hsort hsurj hpart w hw => ?_)
    have hInst := hAll n c E color hsort hsurj hpart
    dsimp only at hInst
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    have hcomp_f : ∀ j : Fin c,
        (Finset.univ.filter fun i : Fin n => color i = j) = PEqualNP.Outside.L_meta_59383.compOf color j := by
      intro j; ext i; simp only [PEqualNP.Outside.L_meta_59383.compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnorm_f : ∀ x : Finset (Fin n),
        x.filter (fun i => ¬ (Finset.univ.filter fun i_1 : Fin n => color i_1 = color i) ⊆ x) =
        PEqualNP.Outside.L_meta_59383.normOf color x := by
      intro x; ext i; simp only [PEqualNP.Outside.L_meta_59383.normOf, Finset.mem_filter, hcomp_f]
    obtain ⟨v, h1, h2, h3, h4⟩ := hInst w (by convert hw)
    refine ⟨v, ?_, by convert h2, ?_, ?_⟩
    · funext z
      have h1z := congrFun h1 z
      have hl : PEqualNP.Outside.L_meta_59383.canonMassOf color v z =
          (Finset.univ.filter fun x : Finset (Fin n) =>
            x.filter (fun i => ¬ (Finset.univ.filter fun i_1 : Fin n => color i_1 = color i) ⊆ x) = z).sum v :=
        Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnorm_f]) (fun _ _ => rfl)
      have hr : (Finset.univ.filter fun x : Finset (Fin n) =>
            x.filter (fun i => ¬ (Finset.univ.filter fun i_1 : Fin n => color i_1 = color i) ⊆ x) = z).sum w =
          PEqualNP.Outside.L_meta_59383.canonMassOf color w z :=
        Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnorm_f]) (fun _ _ => rfl)
      exact hl.trans (h1z.trans hr)
    · intro x hx
      have h3x := h3 x hx
      have hcard : (PEqualNP.Outside.L_meta_59383.highOf color x).card =
          ((Finset.univ : Finset (Fin c)).filter (fun j => (Finset.univ.filter (fun i : Fin n => color i = j)) ⊆ x)).card :=
        congrArg Finset.card (by ext j; simp only [PEqualNP.Outside.L_meta_59383.highOf, Finset.mem_filter, Finset.mem_univ, true_and, hcomp_f])
      rw [hcard]; exact h3x
    · have hsum : PEqualNP.Outside.L_meta_59383.offCenterOf color v =
          ((Finset.univ : Finset (Finset (Fin n))).filter (fun x =>
            x.filter (fun i => ¬ (Finset.univ.filter (fun i_1 : Fin n => color i_1 = color i)) ⊆ x) ≠ x)).sum v :=
        Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnorm_f]) (fun _ _ => rfl)
      rw [hsum]; exact h4
  · intro hDr n c E color hsort hsurj hpart
    dsimp only
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    have hcomp_f : ∀ j : Fin c,
        (Finset.univ.filter fun i : Fin n => color i = j) = PEqualNP.Outside.L_meta_59383.compOf color j := by
      intro j; ext i; simp only [PEqualNP.Outside.L_meta_59383.compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnorm_f : ∀ x : Finset (Fin n),
        x.filter (fun i => ¬ (Finset.univ.filter fun i_1 : Fin n => color i_1 = color i) ⊆ x) =
        PEqualNP.Outside.L_meta_59383.normOf color x := by
      intro x; ext i; simp only [PEqualNP.Outside.L_meta_59383.normOf, Finset.mem_filter, hcomp_f]
    intro w hw
    obtain ⟨v, h1, h2, h3, h4⟩ := PEqualNP.Outside.L_meta_59383.backward_dir D r hDr n c E color hsort hsurj hpart w (by convert hw)
    refine ⟨v, ?_, by convert h2, ?_, ?_⟩
    · funext z
      have h1z := congrFun h1 z
      have hl : (Finset.univ.filter fun x : Finset (Fin n) =>
            x.filter (fun i => ¬ (Finset.univ.filter fun i_1 : Fin n => color i_1 = color i) ⊆ x) = z).sum v =
          PEqualNP.Outside.L_meta_59383.canonMassOf color v z :=
        Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnorm_f]) (fun _ _ => rfl)
      have hr : PEqualNP.Outside.L_meta_59383.canonMassOf color w z =
          (Finset.univ.filter fun x : Finset (Fin n) =>
            x.filter (fun i => ¬ (Finset.univ.filter fun i_1 : Fin n => color i_1 = color i) ⊆ x) = z).sum w :=
        Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnorm_f]) (fun _ _ => rfl)
      exact hl.trans (h1z.trans hr)
    · intro x hx
      have h3x := h3 x hx
      have hcard : ((Finset.univ : Finset (Fin c)).filter (fun j => (Finset.univ.filter (fun i : Fin n => color i = j)) ⊆ x)).card =
          (PEqualNP.Outside.L_meta_59383.highOf color x).card :=
        congrArg Finset.card (by ext j; simp only [PEqualNP.Outside.L_meta_59383.highOf, Finset.mem_filter, Finset.mem_univ, true_and, hcomp_f])
      rw [hcard]; exact h3x
    · have hsum : ((Finset.univ : Finset (Finset (Fin n))).filter (fun x =>
            x.filter (fun i => ¬ (Finset.univ.filter (fun i_1 : Fin n => color i_1 = color i)) ⊆ x) ≠ x)).sum v =
          PEqualNP.Outside.L_meta_59383.offCenterOf color v :=
        Finset.sum_congr (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnorm_f]) (fun _ _ => rfl)
      rw [hsum]; exact h4
