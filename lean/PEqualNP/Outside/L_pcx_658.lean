import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_658

noncomputable def nonadjacentPairs {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ adj x y

noncomputable def nonadjacentPairCount {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (A : Finset V) : ℕ := by
  classical
  exact ((nonadjacentPairs adj).filter fun e => e ⊆ A).card

noncomputable def setPrice {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (A : Finset V) : ℕ :=
  1 + A.card + nonadjacentPairCount adj A

theorem mem_nonadjacentPairs {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (e : Finset V) :
    e ∈ nonadjacentPairs adj ↔ e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ adj x y := by
  classical
  simp [nonadjacentPairs]

theorem nonadjacentPairCount_eq_zero_of_card_le_one
    {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    {A : Finset V} (hA : A.card ≤ 1) : nonadjacentPairCount adj A = 0 := by
  classical
  unfold nonadjacentPairCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro e he hsub
  have hcard := ((mem_nonadjacentPairs adj e).mp he).1
  have hle := Finset.card_le_card hsub
  omega

theorem setPrice_empty {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) : setPrice adj ∅ = 1 := by
  rw [setPrice, nonadjacentPairCount_eq_zero_of_card_le_one adj (by simp)]
  simp

theorem setPrice_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (a : V) : setPrice adj {a} = 2 := by
  rw [setPrice, nonadjacentPairCount_eq_zero_of_card_le_one adj (by simp)]
  simp

theorem nonadjacentPairCount_mono {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) {A D : Finset V} (hAD : A ⊆ D) :
    nonadjacentPairCount adj A ≤ nonadjacentPairCount adj D := by
  classical
  apply Finset.card_le_card
  intro e he
  obtain ⟨he, hsub⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨he, hsub.trans hAD⟩

theorem setPrice_strictMono {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) {A D : Finset V} (hAD : A ⊂ D) :
    setPrice adj A < setPrice adj D := by
  have hcard := Finset.card_lt_card hAD
  have hpairs := nonadjacentPairCount_mono adj hAD.1
  simp only [setPrice]
  omega

theorem mem_nonadjacentPairs_pair {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsym : ∀ ⦃x y⦄, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {a b : V} (hab : a ≠ b) :
    {a, b} ∈ nonadjacentPairs adj ↔ ¬ adj a b := by
  classical
  have hba : adj b a ↔ adj a b := ⟨fun h => hsym h, fun h => hsym h⟩
  simp [nonadjacentPairs, Finset.card_pair hab, hirr a, hirr b, hba]

theorem nonadjacentPairCount_insert {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ ⦃x y⦄, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (A : Finset V) (b : V) (hb : b ∉ A) :
    nonadjacentPairCount adj (insert b A) = nonadjacentPairCount adj A +
      (A.filter fun a => ¬ adj a b).card := by
  classical
  let oldPairs := (nonadjacentPairs adj).filter fun e => e ⊆ A
  let addedPairs := (A.filter fun a => ¬ adj a b).image fun a => ({b, a} : Finset V)
  have hall : (nonadjacentPairs adj).filter (fun e => e ⊆ insert b A) =
      oldPairs ∪ addedPairs := by
    ext e
    constructor
    · intro he
      obtain ⟨hE, hsub⟩ := Finset.mem_filter.mp he
      by_cases hbe : b ∈ e
      · apply Finset.mem_union.mpr
        right
        obtain ⟨hcard, hnoadj⟩ := (mem_nonadjacentPairs adj _).mp hE
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
        have hby : b = x ∨ b = y := by simpa using hbe
        rcases hby with rfl | rfl
        · apply Finset.mem_image.mpr
          refine ⟨y, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · have hy := hsub (by simp : y ∈ ({b, y} : Finset V))
            exact (Finset.mem_insert.mp hy).resolve_left hxy.symm
          · exact hnoadj y (by simp) b (by simp)
        · apply Finset.mem_image.mpr
          refine ⟨x, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp [Finset.pair_comm]⟩
          · have hx := hsub (by simp : x ∈ ({x, b} : Finset V))
            exact (Finset.mem_insert.mp hx).resolve_left hxy
          · exact hnoadj x (by simp) b (by simp)
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        refine ⟨hE, ?_⟩
        intro a ha
        exact (Finset.mem_insert.mp (hsub ha)).resolve_left (fun hab => hbe (hab ▸ ha))
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨hE, hsub⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨hE, fun a ha => Finset.mem_insert_of_mem (hsub ha)⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨haA, hnoadj⟩ := Finset.mem_filter.mp ha
        have hba : b ≠ a := fun h => hb (h.symm ▸ haA)
        apply Finset.mem_filter.mpr
        refine ⟨(mem_nonadjacentPairs_pair adj hsym hirr hba).mpr (fun h => hnoadj (hsym h)), ?_⟩
        simp [haA]
  have hdis : Disjoint oldPairs addedPairs := by
    apply Finset.disjoint_left.mpr
    intro e heold headd
    have hsub := (Finset.mem_filter.mp heold).2
    obtain ⟨a, _, hea⟩ := Finset.mem_image.mp headd
    apply hb
    apply hsub
    rw [← hea]
    simp
  have hinj : Function.Injective (fun a : V => ({b, a} : Finset V)) := by
    intro a c hac
    change ({b, a} : Finset V) = {b, c} at hac
    have ha : a ∈ ({b, c} : Finset V) := by rw [← hac]; simp
    have hc : c ∈ ({b, a} : Finset V) := by rw [hac]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with hab | hac
    · rcases hc with hcb | hca
      · exact hab.trans hcb.symm
      · exact hca.symm
    · exact hac
  unfold nonadjacentPairCount
  rw [hall, Finset.card_union_of_disjoint hdis]
  congr 1
  exact Finset.card_image_of_injective _ hinj

theorem setPrice_insert {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ ⦃x y⦄, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (A : Finset V) (b : V) (hb : b ∉ A) :
    setPrice adj (insert b A) = setPrice adj A + 1 +
      (A.filter fun a => ¬ adj a b).card := by
  classical
  simp only [setPrice, Finset.card_insert_of_notMem hb,
    nonadjacentPairCount_insert adj hsym hirr A b hb]
  omega

end PEqualNP.Outside.L_pcx_658

namespace PEqualNP.Outside.L_pcx_658

theorem threshold_values_eq {a b : ℕ} (h : ∀ t : ℕ, a ≤ t ↔ b ≤ t) : a = b := by
  exact le_antisymm ((h b).mpr le_rfl) ((h a).mp le_rfl)

theorem matching_codes_injective {ι : Type*} {B : ℕ}
    (encode : ι → Fin B) (readout : Fin B → ι → Prop)
    (hfit : ∀ i j, readout (encode i) j ↔ i = j) : Function.Injective encode := by
  intro i j hij
  have hi : readout (encode i) i := (hfit i i).mpr rfl
  rw [hij] at hi
  exact ((hfit j i).mp hi).symm

theorem matching_codes_card_le {k B : ℕ}
    (encode : Fin k → Fin B) (readout : Fin B → Fin k → Prop)
    (hfit : ∀ i j, readout (encode i) j ↔ i = j) : k ≤ B := by
  simpa using Fintype.card_le_of_injective encode (matching_codes_injective encode readout hfit)

theorem subset_codes_injective {ι : Type*} [DecidableEq ι] {B : ℕ}
    (price : Finset ι → ℕ) (encode : Finset ι → Fin B)
    (readout : Fin B → Option ι → ℕ → Prop)
    (hstrict : ∀ A D : Finset ι, A ⊂ D → price A < price D)
    (hbase : ∀ A b, price A ≤ b ↔ readout (encode A) none b)
    (hprobe : ∀ A i b,
      price A + A.card + (if i ∈ A then 0 else 1) ≤ b ↔
        readout (encode A) (some i) b) : Function.Injective encode := by
  intro A D hcode
  have hprice : price A = price D := threshold_values_eq fun b => by
    rw [hbase, hbase, hcode]
  by_contra hne
  by_cases hAD : A ⊆ D
  · have hlt := hstrict A D (Finset.ssubset_iff_subset_ne.mpr ⟨hAD, hne⟩)
    omega
  by_cases hDA : D ⊆ A
  · have hlt := hstrict D A (Finset.ssubset_iff_subset_ne.mpr ⟨hDA, Ne.symm hne⟩)
    omega
  obtain ⟨i, hiA, hiD⟩ := Finset.not_subset.mp hAD
  obtain ⟨j, hjD, hjA⟩ := Finset.not_subset.mp hDA
  have hi : price A + A.card + (if i ∈ A then 0 else 1) =
      price D + D.card + (if i ∈ D then 0 else 1) := threshold_values_eq fun b => by
    rw [hprobe, hprobe, hcode]
  have hj : price A + A.card + (if j ∈ A then 0 else 1) =
      price D + D.card + (if j ∈ D then 0 else 1) := threshold_values_eq fun b => by
    rw [hprobe, hprobe, hcode]
  simp only [hiA, hiD, hjA, hjD, ite_true, ite_false] at hi hj
  omega

theorem subset_codes_card_le {k B : ℕ}
    (price : Finset (Fin k) → ℕ) (encode : Finset (Fin k) → Fin B)
    (readout : Fin B → Option (Fin k) → ℕ → Prop)
    (hstrict : ∀ A D : Finset (Fin k), A ⊂ D → price A < price D)
    (hbase : ∀ A b, price A ≤ b ↔ readout (encode A) none b)
    (hprobe : ∀ A i b,
      price A + A.card + (if i ∈ A then 0 else 1) ≤ b ↔
        readout (encode A) (some i) b) : 2 ^ k ≤ B := by
  simpa using Fintype.card_le_of_injective encode
    (subset_codes_injective price encode readout hstrict hbase hprobe)

theorem matching_image_probe_price {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (price : Finset V → ℕ)
    (hinsert : ∀ (A : Finset V) (b : V), b ∉ A →
      price (insert b A) = price A + 1 + (A.filter fun a => ¬ adj a b).card)
    {k : ℕ} (row col : Fin k → V) (hrow : Function.Injective row)
    (hcross : ∀ i j, adj (row i) (col j) ↔ i = j)
    (hsep : ∀ i j, row i ≠ col j) (A : Finset (Fin k)) (i : Fin k) :
    price (A.image row ∪ {col i}) = price (A.image row) + A.card +
      (if i ∈ A then 0 else 1) := by
  classical
  have hb : col i ∉ A.image row := by
    rintro h
    obtain ⟨j, _, hji⟩ := Finset.mem_image.mp h
    exact hsep j i hji
  have hfilter : (A.image row).filter (fun a => adj a (col i)) =
      if i ∈ A then {row i} else ∅ := by
    by_cases hi : i ∈ A
    · simp only [hi, ite_true]
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hadj⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact congrArg row ((hcross j i).mp hadj)
      · intro hv
        subst v
        exact ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, (hcross i i).mpr rfl⟩
    · simp only [hi, ite_false]
      apply Finset.filter_eq_empty_iff.mpr
      intro v hv hadj
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hi ((hcross j i).mp hadj ▸ hj)
  have hcard : ((A.image row).filter fun a => adj a (col i)).card =
      if i ∈ A then 1 else 0 := by
    rw [hfilter]
    split <;> simp
  have hpartition := (A.image row).card_filter_add_card_filter_not (fun a => adj a (col i))
  have himage : (A.image row).card = A.card := Finset.card_image_of_injective _ hrow
  have hcost := hinsert (A.image row) (col i) hb
  rw [Finset.union_singleton]
  by_cases hi : i ∈ A <;> simp only [hi, ite_true, ite_false] at hcard ⊢ <;> omega

theorem matching_cut_all_budgets_card_le {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (price : Finset V → ℕ)
    (hstrict : ∀ A D : Finset V, A ⊂ D → price A < price D)
    (hinsert : ∀ (A : Finset V) (b : V), b ∉ A →
      price (insert b A) = price A + 1 + (A.filter fun a => ¬ adj a b).card)
    {k B : ℕ} (S : Finset V) (row col : Fin k → V)
    (hrow : Function.Injective row) (hrowS : ∀ i, row i ∈ S)
    (hcolS : ∀ i, col i ∉ S) (hcross : ∀ i j, adj (row i) (col j) ↔ i = j)
    (encode : Finset V → Fin B) (readout : Fin B → Finset V → ℕ → Prop)
    (hfit : ∀ X Y : Finset V, X ⊆ S → Disjoint S Y → ∀ b,
      price (X ∪ Y) ≤ b ↔ readout (encode X) Y b) : 2 ^ k ≤ B := by
  classical
  let subsetPrice := fun A : Finset (Fin k) => price (A.image row)
  let subsetEncode := fun A : Finset (Fin k) => encode (A.image row)
  let subsetReadout := fun (c : Fin B) (q : Option (Fin k)) (b : ℕ) =>
    readout c (q.elim ∅ fun i => {col i}) b
  have himageS : ∀ A : Finset (Fin k), A.image row ⊆ S := by
    intro A v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hrowS i
  have hsep : ∀ i j, row i ≠ col j := by
    intro i j hij
    exact hcolS j (hij ▸ hrowS i)
  apply subset_codes_card_le subsetPrice subsetEncode subsetReadout
  · intro A D hAD
    apply hstrict
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.image_subset_image hAD.1, ?_⟩
    intro heq
    have hcard := congrArg Finset.card heq
    have hlt := Finset.card_lt_card hAD
    simp only [Finset.card_image_of_injective _ hrow] at hcard
    omega
  · intro A b
    simpa [subsetPrice, subsetEncode, subsetReadout] using
      hfit (A.image row) ∅ (himageS A) (by simp) b
  · intro A i b
    have hdis : Disjoint S ({col i} : Finset V) := by simpa using hcolS i
    have hcost := matching_image_probe_price adj price hinsert row col hrow hcross hsep A i
    have hq := hfit (A.image row) {col i} (himageS A) hdis b
    rw [hcost] at hq
    simpa only [subsetPrice, subsetEncode, subsetReadout, Option.elim] using hq

theorem matching_cut_budget_three_card_le {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (price : Finset V → ℕ)
    (hsingle : ∀ a, price {a} = 2)
    (hinsert : ∀ (A : Finset V) (b : V), b ∉ A →
      price (insert b A) = price A + 1 + (A.filter fun a => ¬ adj a b).card)
    {k B : ℕ} (S : Finset V) (row col : Fin k → V)
    (hrowS : ∀ i, row i ∈ S) (hcolS : ∀ i, col i ∉ S)
    (hcross : ∀ i j, adj (row i) (col j) ↔ i = j)
    (encode : Finset V → Fin B) (readout : Fin B → Finset V → ℕ → Prop)
    (hfit : ∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
      (price (X ∪ Y) ≤ 3 ↔ readout (encode X) Y 3)) : k ≤ B := by
  classical
  apply matching_codes_card_le (fun i => encode {row i}) (fun c j => readout c {col j} 3)
  intro i j
  have hsub : ({row i} : Finset V) ⊆ S := by simpa using hrowS i
  have hdis : Disjoint S ({col j} : Finset V) := by simpa using hcolS j
  rw [← hfit _ _ hsub hdis]
  have hb : col j ∉ ({row i} : Finset V) := by
    simp only [Finset.mem_singleton]
    intro h
    exact hcolS j (h.symm ▸ hrowS i)
  rw [Finset.union_singleton, hinsert _ _ hb, hsingle]
  by_cases hij : i = j
  · subst j
    have hadj := (hcross i i).mpr rfl
    simp [hadj]
  · have hno : ¬ adj (row i) (col j) := fun h => hij ((hcross i j).mp h)
    simp [hno, hij]

end PEqualNP.Outside.L_pcx_658

namespace PEqualNP.Outside.L_pcx_658

def orderedPrefix {V : Type*} [Fintype V] (e : V ≃ Fin M) (t : ℕ) : Finset V :=
  Finset.univ.filter fun x => (e x).val < t

def orderedCuts {V : Type*} [Fintype V] [DecidableEq V] (e : V ≃ Fin M) : Finset (Finset V) :=
  Finset.univ.filter fun S => S.Nonempty ∧
    ((∃ x, S = {x}) ∨ ∃ t ≤ M, S = orderedPrefix e t)

theorem orderedCuts_hierarchy {V : Type*} [Fintype V] [DecidableEq V]
    (e : V ≃ Fin M) (hM : 0 < M) :
    Finset.univ ∈ orderedCuts e ∧
      (∀ S ∈ orderedCuts e, S.Nonempty) ∧
      (∀ S ∈ orderedCuts e, ∀ T ∈ orderedCuts e,
        S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
      (∀ S ∈ orderedCuts e, 2 ≤ S.card →
        ∃ L ∈ orderedCuts e, ∃ R ∈ orderedCuts e, Disjoint L R ∧ L ∪ R = S) := by
  classical
  have hwhole : orderedPrefix e M = Finset.univ := by
    ext x
    simp [orderedPrefix]
  have hnonempty : (Finset.univ : Finset V).Nonempty :=
    ⟨e.symm ⟨0, hM⟩, Finset.mem_univ _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonempty,
      Or.inr ⟨M, le_rfl, hwhole.symm⟩⟩
  · intro S hS
    exact (Finset.mem_filter.mp hS).2.1
  · intro S hS T hT
    obtain ⟨_, hSn, hshapeS⟩ := Finset.mem_filter.mp hS
    obtain ⟨_, hTn, hshapeT⟩ := Finset.mem_filter.mp hT
    rcases hshapeS with ⟨x, rfl⟩ | ⟨t, ht, rfl⟩
    · by_cases hx : x ∈ T
      · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hx))
    · rcases hshapeT with ⟨x, rfl⟩ | ⟨u, hu, rfl⟩
      · by_cases hx : x ∈ orderedPrefix e t
        · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hx))
        · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr hx))
      · by_cases htu : t ≤ u
        · left
          intro x hx
          simp only [orderedPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
        · right; left
          intro x hx
          simp only [orderedPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
  · intro S hS hcard
    obtain ⟨_, hSn, hshape⟩ := Finset.mem_filter.mp hS
    obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image S (fun x => (e x).val) hSn
    have hrem : (S.erase z).Nonempty :=
      (Finset.erase_nonempty hz).mpr (Finset.one_lt_card.mp (by omega))
    have hprefix : ∃ t ≤ M, S.erase z = orderedPrefix e t := by
      rcases hshape with ⟨x, rfl⟩ | ⟨t, ht, hS⟩
      · simp at hcard
      · refine ⟨(e z).val, Nat.le_of_lt (e z).isLt, ?_⟩
        ext x
        rw [Finset.mem_erase]
        have hzval : (e z).val < t := by
          simpa [hS, orderedPrefix] using hz
        constructor
        · rintro ⟨hxz, hx⟩
          have hle := hmax x hx
          have hne : (e x).val ≠ (e z).val := by
            intro heq
            exact hxz (e.injective (Fin.ext heq))
          simpa [orderedPrefix] using (show (e x).val < (e z).val by omega)
        · intro hx
          have hxval : (e x).val < (e z).val := by
            simpa [orderedPrefix] using hx
          refine ⟨?_, ?_⟩
          · intro h; subst x; omega
          · rw [hS]
            simp only [orderedPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
    refine ⟨S.erase z, ?_, {z}, ?_, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrem, Or.inr hprefix⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, Or.inl ⟨z, rfl⟩⟩
    · exact Finset.disjoint_singleton_right.mpr (by simp)
    · ext x
      by_cases hx : x = z
      · subst x; simp [hz]
      · simp [hx]

def gridAdj (x y : Fin n × Fin n) : Prop :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1

theorem gridCuts_frontier (n : ℕ) (hn : 2 ≤ n) :
    ∀ S ∈ orderedCuts (@finProdFinEquiv n n),
      ∃ F : Finset (Fin n × Fin n), F ⊆ S ∧ F.card ≤ 2*n ∧
        ∀ x ∈ S, ∀ y ∉ S, gridAdj x y → x ∈ F := by
  classical
  intro S hS
  obtain ⟨_, hSn, hshape⟩ := Finset.mem_filter.mp hS
  rcases hshape with ⟨z, rfl⟩ | ⟨t, ht, rfl⟩
  · refine ⟨{z}, le_rfl, ?_, ?_⟩
    · simp; omega
    · intro x hx y hy hxy
      exact hx
  · let R : Finset (Fin n) := Finset.univ.filter fun r => r.val = t/n ∨ r.val + 1 = t/n
    let F := orderedPrefix (@finProdFinEquiv n n) t ∩ R.product Finset.univ
    have hR : R.card ≤ 2 := by
      have himage : R.image Fin.val ⊆ ({t/n, t/n-1} : Finset ℕ) := by
        intro r hr
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
        have haval : a.val = t/n ∨ a.val+1 = t/n := (Finset.mem_filter.mp ha).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard := Finset.card_le_card himage
      have heq : (R.image Fin.val).card = R.card :=
        Finset.card_image_iff.mpr (Fin.val_injective.injOn)
      have htwo : ({t/n, t/n-1} : Finset ℕ).card ≤ 2 := by
        exact le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    refine ⟨F, Finset.inter_subset_left, ?_, ?_⟩
    · calc
        F.card ≤ (R.product (Finset.univ : Finset (Fin n))).card :=
          Finset.card_le_card Finset.inter_subset_right
        _ = R.card * n := by simp
        _ ≤ 2*n := Nat.mul_le_mul_right n hR
    · intro x hx y hy hxy
      have hnpos : 0 < n := by omega
      have hxrank : x.2.val + n*x.1.val < t := by
        exact (Finset.mem_filter.mp hx).2
      have hyrank : t ≤ y.2.val + n*y.1.val := by
        have hnot : ¬ y.2.val + n*y.1.val < t := by
          intro h
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hxdiv : (x.2.val+n*x.1.val)/n = x.1.val := by
        rw [Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt x.2.isLt, Nat.zero_add]
      have hydiv : (y.2.val+n*y.1.val)/n = y.1.val := by
        rw [Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt y.2.isLt, Nat.zero_add]
      have hxle : x.1.val ≤ t/n := by
        have h : (x.2.val+n*x.1.val)/n ≤ t/n :=
          Nat.div_le_div_right (Nat.le_of_lt hxrank)
        simpa only [hxdiv] using h
      have hyle : t/n ≤ y.1.val := by
        have h : t/n ≤ (y.2.val+n*y.1.val)/n := Nat.div_le_div_right hyrank
        simpa only [hydiv] using h
      have hdist : Nat.dist x.1.val y.1.val ≤ 1 := by
        unfold gridAdj at hxy
        omega
      have hstep : y.1.val ≤ x.1.val+1 := by
        rcases le_total x.1.val y.1.val with h | h
        · rw [Nat.dist_eq_sub_of_le h] at hdist
          omega
        · omega
      have hxR : x.1 ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact Finset.mem_inter.mpr ⟨hx, Finset.mem_product.mpr ⟨hxR, Finset.mem_univ _⟩⟩

end PEqualNP.Outside.L_pcx_658

namespace PEqualNP.Outside.L_pcx_658.geometry

theorem balancedHierarchyCut {V : Type} [Fintype V] [DecidableEq V]
    (cuts : Finset (Finset V))
    (hroot : Finset.univ ∈ cuts)
    (hnonempty : ∀ S ∈ cuts, S.Nonempty)
    (hsplit : ∀ S ∈ cuts, 2 ≤ S.card →
      ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)
    (hsize : 2 ≤ Fintype.card V) :
    ∃ S ∈ cuts, Fintype.card V ≤ 3 * S.card ∧
      3 * S.card ≤ 2 * Fintype.card V := by
  classical
  let large := cuts.filter fun S => Fintype.card V ≤ 3 * S.card
  have hlarge : large.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨hroot, ?_⟩⟩
    simp only [Finset.card_univ]
    omega
  obtain ⟨S, hS, hmin⟩ := large.exists_min_image Finset.card hlarge
  obtain ⟨hScuts, hSbound⟩ := Finset.mem_filter.mp hS
  refine ⟨S, hScuts, hSbound, ?_⟩
  by_contra hupper
  have hSsize : 2 ≤ S.card := by omega
  obtain ⟨L, hL, R, hR, hdisjoint, hunion⟩ := hsplit S hScuts hSsize
  have hcard : L.card + R.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisjoint, hunion]
  have hLpos : 0 < L.card := Finset.card_pos.mpr (hnonempty L hL)
  have hRpos : 0 < R.card := Finset.card_pos.mpr (hnonempty R hR)
  have hLsmall : ¬ Fintype.card V ≤ 3 * L.card := by
    intro h
    have := hmin L (Finset.mem_filter.mpr ⟨hL, h⟩)
    omega
  have hRsmall : ¬ Fintype.card V ≤ 3 * R.card := by
    intro h
    have := hmin R (Finset.mem_filter.mpr ⟨hR, h⟩)
    omega
  omega

theorem lineCrossing {n : ℕ} (b : Fin n → Bool)
    (htrue : ∃ i, b i = true) (hfalse : ∃ i, b i = false) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ b i ≠ b j := by
  by_contra hcross
  have adjacent (i : ℕ) (hi : i < n) (hj : i + 1 < n) :
      b ⟨i, hi⟩ = b ⟨i + 1, hj⟩ := by
    by_contra hne
    exact hcross ⟨⟨i, hi⟩, ⟨i + 1, hj⟩, rfl, hne⟩
  obtain ⟨i, hi⟩ := htrue
  obtain ⟨j, hj⟩ := hfalse
  have hn : 0 < n := by have := i.isLt; omega
  have constant : ∀ k (hk : k < n), b ⟨k, hk⟩ = b ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      exact (adjacent k hkn hk).symm.trans (ih hkn)
  have heq : b i = b j := (constant i.val i.isLt).trans (constant j.val j.isLt).symm
  rw [hi, hj] at heq
  contradiction

theorem parityDistance {a b : ℕ} (hparity : a % 2 = b % 2) (hne : a ≠ b) :
    2 ≤ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    omega
  · rw [Nat.dist_eq_sub_of_le_right hba]
    omega

theorem separatedRows {n : ℕ} (R : Finset (Fin n)) :
    ∃ T ⊆ R, R.card ≤ 2 * T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 ≤ Nat.dist i.val j.val := by
  classical
  let evenRows := R.filter fun i => i.val % 2 = 0
  let oddRows := R.filter fun i => ¬ i.val % 2 = 0
  have hpartition : evenRows.card + oddRows.card = R.card :=
    R.card_filter_add_card_filter_not (fun i => i.val % 2 = 0)
  by_cases hhalf : oddRows.card ≤ evenRows.card
  · refine ⟨evenRows, Finset.filter_subset _ _, by omega, ?_⟩
    intro i hi j hj hne
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact parityDistance (hi'.trans hj'.symm) (fun h => hne (Fin.ext h))
  · refine ⟨oddRows, Finset.filter_subset _ _, by omega, ?_⟩
    intro i hi j hj hne
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hip : i.val % 2 < 2 := Nat.mod_lt _ (by omega)
    have hjp : j.val % 2 < 2 := Nat.mod_lt _ (by omega)
    have hparity : i.val % 2 = j.val % 2 := by omega
    exact parityDistance hparity (fun h => hne (Fin.ext h))

def mixedRows {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (∃ j, (i, j) ∈ S) ∧ ∃ j, (i, j) ∉ S

theorem balancedMixedRows {n : ℕ} (S : Finset (Fin n × Fin n))
    (hn : 0 < n) (hS : n * n ≤ 3 * S.card) (hcomp : n * n ≤ 3 * Sᶜ.card) :
    n ≤ 3 * (mixedRows S).card ∨
      ∀ j : Fin n, (∃ i, (i, j) ∈ S) ∧ ∃ i, (i, j) ∉ S := by
  classical
  by_cases hfull : ∃ i : Fin n, ∀ j : Fin n, (i, j) ∈ S
  · by_cases hempty : ∃ i : Fin n, ∀ j : Fin n, (i, j) ∉ S
    · obtain ⟨i, hi⟩ := hfull
      obtain ⟨k, hk⟩ := hempty
      exact Or.inr (fun j => ⟨⟨i, hi j⟩, ⟨k, hk j⟩⟩)
    · left
      have hsubset : Sᶜ ⊆ mixedRows S ×ˢ (Finset.univ : Finset (Fin n)) := by
        intro v hv
        have hv' : v ∉ S := Finset.mem_compl.mp hv
        apply Finset.mem_product.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        refine ⟨?_, ⟨v.2, hv'⟩⟩
        by_contra hnone
        push Not at hnone
        exact hempty ⟨v.1, hnone⟩
      have hcard := Finset.card_le_card hsubset
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
      nlinarith
  · left
    have hsubset : S ⊆ mixedRows S ×ˢ (Finset.univ : Finset (Fin n)) := by
      intro v hv
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      refine ⟨⟨v.2, hv⟩, ?_⟩
      by_contra hnone
      push Not at hnone
      exact hfull ⟨v.1, hnone⟩
    have hcard := Finset.card_le_card hsubset
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
    nlinarith

theorem lineCrossingMembership {n : ℕ} (p : Fin n → Prop)
    (ht : ∃ i, p i) (hf : ∃ i, ¬ p i) :
    ∃ a b : Fin n, p a ∧ ¬ p b ∧ Nat.dist a.val b.val = 1 := by
  classical
  have ht' : ∃ i, decide (p i) = true := by
    obtain ⟨i, hi⟩ := ht
    exact ⟨i, by simp [hi]⟩
  have hf' : ∃ i, decide (p i) = false := by
    obtain ⟨i, hi⟩ := hf
    exact ⟨i, by simp [hi]⟩
  obtain ⟨i, j, hadj, hne⟩ := lineCrossing (fun i => decide (p i)) ht' hf'
  have hdist : Nat.dist i.val j.val = 1 := by
    rw [Nat.dist_eq_sub_of_le (by omega), hadj]
    omega
  by_cases hi : p i
  · refine ⟨i, j, hi, ?_, hdist⟩
    intro hj
    apply hne
    simp [hi, hj]
  · refine ⟨j, i, ?_, hi, ?_⟩
    · by_contra hj
      apply hne
      simp [hi, hj]
    · rw [Nat.dist_comm]
      exact hdist

def gridAdj {n : ℕ} (a b : Fin n × Fin n) : Prop :=
  Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val = 1

theorem horizontalMatching {n k : ℕ} (S : Finset (Fin n × Fin n))
    (T : Finset (Fin n))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 ≤ Nat.dist i.val j.val)
    (hmixed : ∀ i ∈ T, (∃ j, (i, j) ∈ S) ∧ ∃ j, (i, j) ∉ S)
    (hsize : k ≤ T.card) :
    ∃ a b : Fin k → Fin n × Fin n,
      (∀ i, a i ∈ S ∧ b i ∉ S) ∧
      (∀ i j, gridAdj (a i) (b j) ↔ i = j) ∧
      ∀ i j, i ≠ j → ¬ gridAdj (a i) (a j) := by
  classical
  let row : Fin k → Fin n := fun i => T.orderEmbOfFin rfl (Fin.castLE hsize i)
  have row_mem (i : Fin k) : row i ∈ T := T.orderEmbOfFin_mem rfl _
  have row_injective : Function.Injective row := by
    intro i j hij
    have heq := (T.orderEmbOfFin rfl).injective hij
    exact Fin.ext (congrArg (fun z : Fin T.card => z.val) heq)
  have crossings (i : Fin k) : ∃ l r : Fin n,
      (row i, l) ∈ S ∧ (row i, r) ∉ S ∧ Nat.dist l.val r.val = 1 := by
    have h := hmixed (row i) (row_mem i)
    exact lineCrossingMembership (fun j => (row i, j) ∈ S) h.1 h.2
  choose left right hcross using crossings
  let a : Fin k → Fin n × Fin n := fun i => (row i, left i)
  let b : Fin k → Fin n × Fin n := fun i => (row i, right i)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hcross i).1, (hcross i).2.1⟩
  · intro i j
    constructor
    · intro hadj
      by_contra hne
      have hrows : row i ≠ row j := fun h => hne (row_injective h)
      have hdist := hsep (row i) (row_mem i) (row j) (row_mem j) hrows
      change Nat.dist (row i).val (row j).val +
        Nat.dist (left i).val (right j).val = 1 at hadj
      omega
    · intro hij
      subst j
      simpa [gridAdj, a, b] using (hcross i).2.2
  · intro i j hne hadj
    have hrows : row i ≠ row j := fun h => hne (row_injective h)
    have hdist := hsep (row i) (row_mem i) (row j) (row_mem j) hrows
    change Nat.dist (row i).val (row j).val +
      Nat.dist (left i).val (left j).val = 1 at hadj
    omega

theorem balancedGridMatching {n : ℕ} (S : Finset (Fin n × Fin n))
    (hn : 0 < n) (hS : n * n ≤ 3 * S.card) (hcomp : n * n ≤ 3 * Sᶜ.card) :
    ∃ a b : Fin ((n + 5) / 6) → Fin n × Fin n,
      (∀ i, a i ∈ S ∧ b i ∉ S) ∧
      (∀ i j, gridAdj (a i) (b j) ↔ i = j) ∧
      ∀ i j, i ≠ j → ¬ gridAdj (a i) (a j) := by
  classical
  rcases balancedMixedRows S hn hS hcomp with hrows | hcolumns
  · obtain ⟨T, hT, hhalf, hsep⟩ := separatedRows (mixedRows S)
    have hsize : (n + 5) / 6 ≤ T.card := by omega
    apply horizontalMatching S T hsep ?_ hsize
    intro i hi
    exact (Finset.mem_filter.mp (hT hi)).2
  · let transposed := S.image Prod.swap
    have mem_transposed (v : Fin n × Fin n) : v ∈ transposed ↔ v.swap ∈ S := by
      constructor
      · intro hv
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
        rw [← hwv]
        simpa using hw
      · intro hv
        apply Finset.mem_image.mpr
        exact ⟨v.swap, hv, by simp⟩
    obtain ⟨T, hT, hhalf, hsep⟩ := separatedRows (Finset.univ : Finset (Fin n))
    simp only [Finset.card_univ, Fintype.card_fin] at hhalf
    have hsize : (n + 5) / 6 ≤ T.card := by omega
    have hmixed : ∀ i ∈ T, (∃ j, (i, j) ∈ transposed) ∧ ∃ j, (i, j) ∉ transposed := by
      intro i _
      obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := hcolumns i
      refine ⟨⟨j, (mem_transposed (i, j)).mpr hj⟩, ⟨l, ?_⟩⟩
      intro h
      exact hl ((mem_transposed (i, l)).mp h)
    obtain ⟨a, b, hmem, hcross, hindependent⟩ := horizontalMatching transposed T hsep hmixed hsize
    refine ⟨fun i => (a i).swap, fun i => (b i).swap, ?_, ?_, ?_⟩
    · intro i
      refine ⟨(mem_transposed (a i)).mp (hmem i).1, ?_⟩
      intro h
      exact (hmem i).2 ((mem_transposed (b i)).mpr h)
    · intro i j
      simpa [gridAdj, Nat.add_comm] using hcross i j
    · intro i j hne
      simpa [gridAdj, Nat.add_comm] using hindependent i j hne

theorem hierarchyGridMatching {n : ℕ} (hn : 2 ≤ n)
    (cuts : Finset (Finset (Fin n × Fin n)))
    (hroot : Finset.univ ∈ cuts)
    (hnonempty : ∀ S ∈ cuts, S.Nonempty)
    (hsplit : ∀ S ∈ cuts, 2 ≤ S.card →
      ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S) :
    ∃ S ∈ cuts, ∃ a b : Fin ((n + 5) / 6) → Fin n × Fin n,
      (∀ i, a i ∈ S ∧ b i ∉ S) ∧
      (∀ i j, gridAdj (a i) (b j) ↔ i = j) ∧
      ∀ i j, i ≠ j → ¬ gridAdj (a i) (a j) := by
  classical
  have hsize : 2 ≤ Fintype.card (Fin n × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨S, hS, hlower, hupper⟩ := balancedHierarchyCut cuts hroot hnonempty hsplit hsize
  simp only [Fintype.card_prod, Fintype.card_fin] at hlower hupper
  have hcards : S.card + Sᶜ.card = n * n := by
    have hdisjoint : Disjoint S Sᶜ := by
      apply Finset.disjoint_left.mpr
      intro v hv hvc
      exact (Finset.mem_compl.mp hvc) hv
    rw [← Finset.card_union_of_disjoint hdisjoint]
    simp
  have hcomp : n * n ≤ 3 * Sᶜ.card := by omega
  obtain ⟨a, b, hmem, hcross, hindependent⟩ := balancedGridMatching S (by omega) hlower hcomp
  exact ⟨S, hS, a, b, hmem, hcross, hindependent⟩

theorem crossingMapsInjective {ι α β : Type} (R : α → β → Prop)
    (a : ι → α) (b : ι → β) (hcross : ∀ i j, R (a i) (b j) ↔ i = j) :
    Function.Injective a ∧ Function.Injective b := by
  constructor
  · intro i j hij
    have h := (hcross i i).mpr rfl
    rw [hij] at h
    exact ((hcross j i).mp h).symm
  · intro i j hij
    have h := (hcross i i).mpr rfl
    rw [hij] at h
    exact (hcross i j).mp h

theorem hierarchyGridMatchingInjective {n : ℕ} (hn : 2 ≤ n)
    (cuts : Finset (Finset (Fin n × Fin n)))
    (hroot : Finset.univ ∈ cuts)
    (hnonempty : ∀ S ∈ cuts, S.Nonempty)
    (hsplit : ∀ S ∈ cuts, 2 ≤ S.card →
      ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S) :
    ∃ S ∈ cuts, ∃ a b : Fin ((n + 5) / 6) → Fin n × Fin n,
      Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ S ∧ b i ∉ S) ∧
      (∀ i j, gridAdj (a i) (b j) ↔ i = j) ∧
      ∀ i j, i ≠ j → ¬ gridAdj (a i) (a j) := by
  obtain ⟨S, hS, a, b, hmem, hcross, hindependent⟩ :=
    hierarchyGridMatching hn cuts hroot hnonempty hsplit
  obtain ⟨ha, hb⟩ := crossingMapsInjective gridAdj a b hcross
  exact ⟨S, hS, a, b, ha, hb, hmem, hcross, hindependent⟩

end PEqualNP.Outside.L_pcx_658.geometry

namespace PEqualNP.Outside.L_pcx_658

def BudgetThree {V : Type*} [DecidableEq V] (adj : V → V → Prop) (A : Finset V) : Prop :=
  A.card ≤ 1 ∨ ∃ x y : V, adj x y ∧ A = {x, y}

theorem card_pair_le_two {V : Type*} [DecidableEq V] (x y : V) :
    ({x, y} : Finset V).card ≤ 2 := by
  by_cases h : x = y
  · simp [h]
  · simp [Finset.card_pair h]

theorem pair_family_card_le_square {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = 2) :
    E.card ≤ Fintype.card V * Fintype.card V := by
  classical
  have hsub : E ⊆ (Finset.univ : Finset (V × V)).image (fun p => ({p.1, p.2} : Finset V)) := by
    intro e he
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hE e he)
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_image_le (s := (Finset.univ : Finset (V × V))) (f := fun p => ({p.1, p.2} : Finset V)))

theorem budgetThree_iff_cost_le_three {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop)
    (hsym : ∀ ⦃x y⦄, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (E : Finset (Finset V))
    (hE : ∀ e, e ∈ E ↔ e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ adj x y)
    (A : Finset V) :
    BudgetThree adj A ↔ 1 + A.card + (E.filter fun e => e ⊆ A).card ≤ 3 := by
  classical
  have hsmall : A.card ≤ 1 → (E.filter fun e => e ⊆ A).card = 0 := by
    intro hA
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heE, heA⟩ := Finset.mem_filter.mp he
    have hecard := (hE e).mp heE |>.1
    have := Finset.card_le_card heA
    omega
  constructor
  · rintro (hA | ⟨x, y, hxy, rfl⟩)
    · rw [hsmall hA]
      omega
    · have hzero : (E.filter fun e => e ⊆ ({x, y} : Finset V)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heE, heA⟩ := Finset.mem_filter.mp he
        obtain ⟨hecard, hnon⟩ := (hE e).mp heE
        have heq : e = {x, y} := Finset.eq_of_subset_of_card_le heA (by simpa only [hecard] using card_pair_le_two x y)
        subst e
        exact hnon x (by simp) y (by simp) hxy
      rw [hzero]
      have := card_pair_le_two x y
      omega
  · intro hcost
    by_cases hA : A.card ≤ 1
    · exact Or.inl hA
    · have hcard : A.card = 2 := by omega
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hcard
      refine Or.inr ⟨x, y, ?_, heq⟩
      by_contra hnxy
      have hnyx : ¬ adj y x := fun h => hnxy (hsym h)
      have hAE : A ∈ E := by
        apply (hE A).mpr
        refine ⟨hcard, ?_⟩
        subst A
        intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
      have hmem : A ∈ E.filter (fun e => e ⊆ A) := Finset.mem_filter.mpr ⟨hAE, Finset.Subset.refl A⟩
      have hpos := Finset.card_pos.mpr ⟨A, hmem⟩
      omega

theorem budgetThree_union {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (hsym : ∀ ⦃x y⦄, adj x y → adj y x)
    (X Y : Finset V) (hdis : Disjoint X Y) :
    BudgetThree adj (X ∪ Y) ↔
      (X = ∅ ∧ BudgetThree adj Y) ∨ (Y = ∅ ∧ BudgetThree adj X) ∨
        ∃ x y : V, X = {x} ∧ Y = {y} ∧ adj x y := by
  classical
  constructor
  · intro h
    by_cases hX : X = ∅
    · exact Or.inl ⟨hX, by simpa [hX] using h⟩
    by_cases hY : Y = ∅
    · exact Or.inr (Or.inl ⟨hY, by simpa [hY] using h⟩)
    have hXpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX)
    have hYpos : 0 < Y.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hY)
    have hunion := Finset.card_union_of_disjoint hdis
    rcases h with hsmall | ⟨a, b, hab, hpair⟩
    · omega
    · have hpaircard := card_pair_le_two a b
      have hXone : X.card = 1 := by rw [hpair] at hunion; omega
      have hYone : Y.card = 1 := by rw [hpair] at hunion; omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hXone
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hYone
      refine Or.inr (Or.inr ⟨x, y, rfl, rfl, ?_⟩)
      have hneq : x ≠ y := by simpa using hdis
      have hpair' : ({x, y} : Finset V) = {a, b} := by simpa using hpair
      have hx : x = a ∨ x = b := by
        have : x ∈ ({a, b} : Finset V) := hpair' ▸ (by simp)
        simpa using this
      have hy : y = a ∨ y = b := by
        have : y ∈ ({a, b} : Finset V) := hpair' ▸ (by simp)
        simpa using this
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact False.elim (hneq (hx.trans hy.symm))
      · simpa only [hx, hy] using hab
      · simpa only [hx, hy] using hsym hab
      · exact False.elim (hneq (hx.trans hy.symm))
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨x, y, rfl, rfl, hxy⟩)
    · simpa using h
    · simpa using h
    · exact Or.inr ⟨x, y, hxy, by simp⟩

noncomputable def boundaryThreeStatistic {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (F X : Finset V) : Fin 3 ⊕ {v : V // v ∈ F} := by
  classical
  exact if X = ∅ then Sum.inl 0 else
    if h : ∃ x : {v : V // v ∈ F}, X = {x.val} then Sum.inr h.choose else
      if BudgetThree adj X then Sum.inl 1 else Sum.inl 2

def boundaryThreeReadout {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (F : Finset V) :
    (Fin 3 ⊕ {v : V // v ∈ F}) → Finset V → Prop
  | Sum.inl tag, Y => (tag = 0 ∧ BudgetThree adj Y) ∨ (tag = 1 ∧ Y = ∅)
  | Sum.inr x, Y => Y = ∅ ∨ ∃ y : V, Y = {y} ∧ adj x.val y

theorem boundaryThreeStatistic_sound {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (hsym : ∀ ⦃x y⦄, adj x y → adj y x)
    (S F X Y : Finset V)
    (boundary : ∀ x ∈ S, ∀ y ∉ S, adj x y → x ∈ F)
    (hX : X ⊆ S) (hY : Disjoint S Y) :
    BudgetThree adj (X ∪ Y) ↔
      boundaryThreeReadout adj F (boundaryThreeStatistic adj F X) Y := by
  classical
  have hdis : Disjoint X Y := hY.mono_left hX
  by_cases hzero : X = ∅
  · simp [boundaryThreeStatistic, boundaryThreeReadout, hzero]
  by_cases hlive : ∃ x : {v : V // v ∈ F}, X = {x.val}
  · have hx := hlive.choose_spec
    rw [boundaryThreeStatistic, ite_eq_right hzero, dite_eq_left hlive]
    change BudgetThree adj (X ∪ Y) ↔ Y = ∅ ∨ ∃ y : V, Y = {y} ∧ adj hlive.choose.val y
    constructor
    · intro h
      rcases (budgetThree_union adj hsym X Y hdis).mp h with ⟨hXzero, _⟩ | ⟨hYzero, _⟩ | ⟨a, b, ha, hb, hab⟩
      · exact False.elim (hzero hXzero)
      · exact Or.inl hYzero
      · have hpair : ({a} : Finset V) = {hlive.choose.val} := ha.symm.trans hx
        have ha' : a = hlive.choose.val := by simpa only [Finset.singleton_inj] using hpair
        exact Or.inr ⟨b, hb, ha' ▸ hab⟩
    · rintro (hYzero | ⟨y, hy, hxy⟩)
      · apply (budgetThree_union adj hsym X Y hdis).mpr
        refine Or.inr (Or.inl ⟨hYzero, Or.inl ?_⟩)
        rw [hx]
        simp
      · exact (budgetThree_union adj hsym X Y hdis).mpr (Or.inr (Or.inr ⟨hlive.choose.val, y, hx, hy, hxy⟩))
  have hcross : ¬ ∃ x y : V, X = {x} ∧ Y = {y} ∧ adj x y := by
    rintro ⟨x, y, hx, hy, hxy⟩
    have hxS : x ∈ S := hX (by simp [hx])
    have hyS : y ∉ S := fun hyS => Finset.disjoint_left.mp hY hyS (by simp [hy])
    have hxF := boundary x hxS y hyS hxy
    exact hlive ⟨⟨x, hxF⟩, hx⟩
  by_cases hgood : BudgetThree adj X
  · rw [boundaryThreeStatistic, ite_eq_right hzero, dite_eq_right hlive, ite_eq_left hgood]
    have hread : boundaryThreeReadout adj F (Sum.inl (1 : Fin 3)) Y ↔ Y = ∅ := by simp [boundaryThreeReadout]
    rw [hread]
    simpa only [hzero, false_and, false_or, hgood, and_true, hcross, or_false] using budgetThree_union adj hsym X Y hdis
  · rw [boundaryThreeStatistic, ite_eq_right hzero, dite_eq_right hlive, ite_eq_right hgood]
    have hread : boundaryThreeReadout adj F (Sum.inl (2 : Fin 3)) Y ↔ False := by simp [boundaryThreeReadout]
    rw [hread]
    simpa only [hzero, false_and, false_or, hgood, and_false, hcross, or_false] using budgetThree_union adj hsym X Y hdis

def FitsSummary {V : Type*} [DecidableEq V] (Q : Finset V → ℕ → Prop)
    (cuts : Finset (Finset V)) (allBudgets : Bool) (B : ℕ) : Prop :=
  ∃ (encode : Finset V → Finset V → Fin B)
    (readout : Finset V → Fin B → Finset V → ℕ → Prop),
    ∀ S ∈ cuts, ∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
      ∀ b, (allBudgets = true ∨ b = 3) →
        (Q (X ∪ Y) b ↔ readout S (encode S X) Y b)

theorem fitsSummary_of_local_codes {V : Type*} [DecidableEq V]
    (Q : Finset V → ℕ → Prop) (cuts : Finset (Finset V))
    (allBudgets : Bool) {B : ℕ} (hB : 0 < B)
    (localCode : ∀ S ∈ cuts, ∃ code : Finset V → Fin B,
      ∀ X X' Y : Finset V, X ⊆ S → X' ⊆ S → Disjoint S Y →
        code X = code X' → ∀ b, (allBudgets = true ∨ b = 3) →
          (Q (X ∪ Y) b ↔ Q (X' ∪ Y) b)) :
    FitsSummary Q cuts allBudgets B := by
  classical
  let encode : Finset V → Finset V → Fin B := fun S X =>
    if hS : S ∈ cuts then (localCode S hS).choose X else ⟨0, hB⟩
  let readout : Finset V → Fin B → Finset V → ℕ → Prop := fun S code Y b =>
    ∃ X : Finset V, X ⊆ S ∧ encode S X = code ∧ Q (X ∪ Y) b
  refine ⟨encode, readout, ?_⟩
  intro S hS X Y hX hY b hb
  constructor
  · intro h
    exact ⟨X, hX, rfl, h⟩
  · rintro ⟨X', hX', hcode, hquery⟩
    have hcode' : (localCode S hS).choose X' = (localCode S hS).choose X := by
      simpa only [encode, dite_eq_left hS] using hcode
    exact ((localCode S hS).choose_spec X' X Y hX' hX hY hcode' b hb).mp hquery

theorem local_codes_of_statistic {V σ : Type*} [DecidableEq V] [Fintype σ]
    (Q : Finset V → ℕ → Prop) (S : Finset V) (allBudgets : Bool)
    {B : ℕ} (hcard : Fintype.card σ ≤ B) (statistic : Finset V → σ)
    (agree : ∀ X X' Y : Finset V, X ⊆ S → X' ⊆ S → Disjoint S Y →
      statistic X = statistic X' → ∀ b, (allBudgets = true ∨ b = 3) →
        (Q (X ∪ Y) b ↔ Q (X' ∪ Y) b)) :
    ∃ code : Finset V → Fin B,
      ∀ X X' Y : Finset V, X ⊆ S → X' ⊆ S → Disjoint S Y →
        code X = code X' → ∀ b, (allBudgets = true ∨ b = 3) →
          (Q (X ∪ Y) b ↔ Q (X' ∪ Y) b) := by
  classical
  let embed : σ → Fin B := fun x =>
    ⟨(Fintype.equivFin σ x).val, lt_of_lt_of_le (Fintype.equivFin σ x).isLt hcard⟩
  have hinj : Function.Injective embed := by
    intro x y h
    apply (Fintype.equivFin σ).injective
    apply Fin.ext
    simpa only [embed] using congrArg (fun z : Fin B => z.val) h
  refine ⟨embed ∘ statistic, ?_⟩
  intro X X' Y hX hX' hY hcode b hb
  exact agree X X' Y hX hX' hY (hinj hcode) b hb

theorem budget_three_local_codes {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsym : ∀ ⦃x y⦄, adj x y → adj y x)
    (Q : Finset V → ℕ → Prop) (hQ : ∀ A, Q A 3 ↔ BudgetThree adj A)
    (S F : Finset V) (w : ℕ) (hF : F.card ≤ w)
    (boundary : ∀ x ∈ S, ∀ y ∉ S, adj x y → x ∈ F) :
    ∃ code : Finset V → Fin (w+3),
      ∀ X X' Y : Finset V, X ⊆ S → X' ⊆ S → Disjoint S Y →
        code X = code X' → ∀ b, (false = true ∨ b = 3) →
          (Q (X ∪ Y) b ↔ Q (X' ∪ Y) b) := by
  classical
  have hstatcard : Fintype.card (Fin 3 ⊕ {v : V // v ∈ F}) ≤ w+3 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  apply local_codes_of_statistic Q S false hstatcard (boundaryThreeStatistic adj F)
  intro X X' Y hX hX' hY hstat b hb
  have hb3 : b = 3 := by simpa using hb
  subst b
  rw [hQ, hQ, boundaryThreeStatistic_sound adj hsym S F X Y boundary hX hY,
    boundaryThreeStatistic_sound adj hsym S F X' Y boundary hX' hY, hstat]

theorem cost_agrees_of_boundary {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (cost : Finset V → ℕ)
    (insert_cost : ∀ (A : Finset V) (y : V), y ∉ A →
      cost (insert y A) = cost A + 1 + (A.filter fun x => ¬ adj x y).card)
    (S F X X' Y : Finset V)
    (boundary : ∀ x ∈ S, ∀ y ∉ S, adj x y → x ∈ F)
    (hX : X ⊆ S) (hX' : X' ⊆ S) (hY : Disjoint S Y)
    (hcard : X.card = X'.card) (hcost : cost X = cost X')
    (hfrontier : X ∩ F = X' ∩ F) :
    cost (X ∪ Y) = cost (X' ∪ Y) := by
  classical
  have adj_filter_eq : ∀ y ∉ S, X.filter (fun x => adj x y) =
      X'.filter (fun x => adj x y) := by
    intro y hy
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxy⟩
      have hxf := boundary x (hX hx) y hy hxy
      have : x ∈ X' ∩ F := hfrontier ▸ Finset.mem_inter.mpr ⟨hx, hxf⟩
      exact ⟨(Finset.mem_inter.mp this).1, hxy⟩
    · rintro ⟨hx, hxy⟩
      have hxf := boundary x (hX' hx) y hy hxy
      have : x ∈ X ∩ F := hfrontier.symm ▸ Finset.mem_inter.mpr ⟨hx, hxf⟩
      exact ⟨(Finset.mem_inter.mp this).1, hxy⟩
  have nonadj_card_eq : ∀ y ∉ S,
      (X.filter fun x => ¬ adj x y).card = (X'.filter fun x => ¬ adj x y).card := by
    intro y hy
    have hleft := Finset.card_filter_add_card_filter_not (p := fun x => adj x y) (s := X)
    have hright := Finset.card_filter_add_card_filter_not (p := fun x => adj x y) (s := X')
    have := congrArg Finset.card (adj_filter_eq y hy)
    omega
  induction Y using Finset.induction_on with
  | empty => simpa using hcost
  | @insert y Y hy ih =>
      have hSy : y ∉ S := fun hyS => Finset.disjoint_left.mp hY hyS (Finset.mem_insert_self y Y)
      have hSY : Disjoint S Y := hY.mono_right (Finset.subset_insert y Y)
      have hxy : y ∉ X ∪ Y := by
        intro h
        rcases Finset.mem_union.mp h with hx | hy'
        · exact hSy (hX hx)
        · exact hy hy'
      have hx'y : y ∉ X' ∪ Y := by
        intro h
        rcases Finset.mem_union.mp h with hx | hy'
        · exact hSy (hX' hx)
        · exact hy hy'
      have hXY : Disjoint X Y := hSY.mono_left hX
      have hX'Y : Disjoint X' Y := hSY.mono_left hX'
      have hfilter : ((X ∪ Y).filter fun x => ¬ adj x y).card =
          ((X' ∪ Y).filter fun x => ¬ adj x y).card := by
        rw [Finset.filter_union, Finset.filter_union,
          Finset.card_union_of_disjoint (hXY.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.card_union_of_disjoint (hX'Y.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          nonadj_card_eq y hSy]
      rw [Finset.union_insert, Finset.union_insert,
        insert_cost _ _ hxy, insert_cost _ _ hx'y, ih hSY, hfilter]

theorem all_budget_local_codes {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (cost internal : Finset V → ℕ)
    (cost_eq : ∀ A, cost A = 1 + A.card + internal A)
    (insert_cost : ∀ (A : Finset V) (y : V), y ∉ A →
      cost (insert y A) = cost A + 1 + (A.filter fun x => ¬ adj x y).card)
    (Q : Finset V → ℕ → Prop) (hQ : ∀ A b, Q A b ↔ cost A ≤ b)
    (m w : ℕ) (hV : Fintype.card V ≤ m)
    (hinternal : ∀ A, internal A ≤ m*m)
    (S F : Finset V) (hF : F.card ≤ w)
    (boundary : ∀ x ∈ S, ∀ y ∉ S, adj x y → x ∈ F) :
    ∃ code : Finset V → Fin ((m+1)*(m*m+1)*2^w),
      ∀ X X' Y : Finset V, X ⊆ S → X' ⊆ S → Disjoint S Y →
        code X = code X' → ∀ b, (true = true ∨ b = 3) →
          (Q (X ∪ Y) b ↔ Q (X' ∪ Y) b) := by
  classical
  let σ := (Fin (m+1) × Fin (m*m+1)) × Finset {v : V // v ∈ F}
  let statistic : Finset V → σ := fun X =>
    ((⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X |>.trans hV)⟩,
      ⟨internal X, Nat.lt_succ_of_le (hinternal X)⟩),
      Finset.univ.filter fun v : {v : V // v ∈ F} => v.val ∈ X)
  have hstatcard : Fintype.card σ ≤ (m+1)*(m*m+1)*2^w := by
    simp only [σ, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
      Fintype.card_coe]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hF)
  apply local_codes_of_statistic Q S true hstatcard statistic
  intro X X' Y hX hX' hY hstat b hb
  have hcard : X.card = X'.card := by
    exact congrArg (fun s : σ => s.1.1.val) hstat
  have hcount : internal X = internal X' := by
    exact congrArg (fun s : σ => s.1.2.val) hstat
  have hcost : cost X = cost X' := by rw [cost_eq, cost_eq, hcard, hcount]
  have hfrontier : X ∩ F = X' ∩ F := by
    have hlast := congrArg (fun s : σ => s.2) hstat
    ext x
    simp only [Finset.mem_inter]
    by_cases hxF : x ∈ F
    · have hmem := congrArg (fun T : Finset {v : V // v ∈ F} => (⟨x, hxF⟩ : {v : V // v ∈ F}) ∈ T) hlast
      simp only [statistic, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact and_congr hmem.to_iff Iff.rfl
    · simp only [hxF, and_false]
  rw [hQ, hQ, cost_agrees_of_boundary adj cost insert_cost S F X X' Y
    boundary hX hX' hY hcard hcost hfrontier]

theorem fitsSummary_of_frontiers {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ ⦃x y⦄, adj x y → adj y x)
    (cost internal : Finset V → ℕ)
    (cost_eq : ∀ A, cost A = 1 + A.card + internal A)
    (insert_cost : ∀ (A : Finset V) (y : V), y ∉ A →
      cost (insert y A) = cost A + 1 + (A.filter fun x => ¬ adj x y).card)
    (Q : Finset V → ℕ → Prop) (hQ : ∀ A b, Q A b ↔ cost A ≤ b)
    (hQthree : ∀ A, Q A 3 ↔ BudgetThree adj A)
    (m w : ℕ) (hV : Fintype.card V ≤ m)
    (hinternal : ∀ A, internal A ≤ m*m)
    (cuts : Finset (Finset V))
    (frontiers : ∀ S ∈ cuts, ∃ F : Finset V, F.card ≤ w ∧
      ∀ x ∈ S, ∀ y ∉ S, adj x y → x ∈ F) :
    FitsSummary Q cuts false (w+3) ∧
      FitsSummary Q cuts true ((m+1)*(m*m+1)*2^w) := by
  constructor
  · apply fitsSummary_of_local_codes Q cuts false (by omega)
    intro S hS
    obtain ⟨F, hF, hboundary⟩ := frontiers S hS
    exact budget_three_local_codes adj hsym Q hQthree S F w hF hboundary
  · apply fitsSummary_of_local_codes Q cuts true (by positivity)
    intro S hS
    obtain ⟨F, hF, hboundary⟩ := frontiers S hS
    exact all_budget_local_codes adj cost internal cost_eq insert_cost Q hQ m w hV hinternal S F hF hboundary

end PEqualNP.Outside.L_pcx_658

namespace PEqualNP.Outside.L_pcx_658

theorem gridSummary_lower_bounds {n : ℕ} (hn : 2 ≤ n)
    (Q : Finset (Fin n × Fin n) → ℕ → Prop)
    (hQ : ∀ A b, Q A b ↔ setPrice gridAdj A ≤ b)
    (cuts : Finset (Finset (Fin n × Fin n)))
    (hroot : Finset.univ ∈ cuts)
    (hnonempty : ∀ S ∈ cuts, S.Nonempty)
    (hsplit : ∀ S ∈ cuts, 2 ≤ S.card →
      ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)
    (B : ℕ) :
    (FitsSummary Q cuts false B → (n + 5) / 6 ≤ B) ∧
      (FitsSummary Q cuts true B → 2 ^ ((n + 5) / 6) ≤ B) := by
  classical
  obtain ⟨S, hS, row, col, hrow, hcol, hmem, hcross, hindependent⟩ :=
    PEqualNP.Outside.L_pcx_658.geometry.hierarchyGridMatchingInjective
      hn cuts hroot hnonempty hsplit
  have hsym : ∀ ⦃x y : Fin n × Fin n⦄, gridAdj x y → gridAdj y x := by
    intro x y h
    simpa only [gridAdj, Nat.dist_comm] using h
  have hirr : ∀ x : Fin n × Fin n, ¬ gridAdj x x := by
    intro x
    simp [gridAdj]
  have hcross' : ∀ i j, gridAdj (row i) (col j) ↔ i = j := by
    simpa only [gridAdj, PEqualNP.Outside.L_pcx_658.geometry.gridAdj] using hcross
  have hinsert : ∀ (A : Finset (Fin n × Fin n)) b, b ∉ A →
      setPrice gridAdj (insert b A) = setPrice gridAdj A + 1 +
        (A.filter fun a => ¬ gridAdj a b).card := by
    intro A b hb
    exact setPrice_insert gridAdj hsym hirr A b hb
  constructor
  · rintro ⟨encode, readout, hfit⟩
    apply matching_cut_budget_three_card_le gridAdj (setPrice gridAdj)
      (setPrice_singleton gridAdj) hinsert S row col
      (fun i => (hmem i).1) (fun i => (hmem i).2) hcross'
      (encode S) (readout S)
    intro X Y hX hY
    exact (hQ (X ∪ Y) 3).symm.trans (hfit S hS X Y hX hY 3 (Or.inr rfl))
  · rintro ⟨encode, readout, hfit⟩
    apply matching_cut_all_budgets_card_le gridAdj (setPrice gridAdj)
      (fun A D hAD => setPrice_strictMono gridAdj hAD) hinsert
      S row col hrow (fun i => (hmem i).1) (fun i => (hmem i).2) hcross'
      (encode S) (readout S)
    intro X Y hX hY b
    exact (hQ (X ∪ Y) b).symm.trans (hfit S hS X Y hX hY b (Or.inl rfl))

end PEqualNP.Outside.L_pcx_658

namespace PEqualNP.Outside.L_pcx_658

theorem gridSummary_upper_bounds {n : ℕ} (hn : 2 ≤ n)
    (Q : Finset (Fin n × Fin n) → ℕ → Prop)
    (hQ : ∀ A b, Q A b ↔ setPrice gridAdj A ≤ b) :
    ∃ cuts : Finset (Finset (Fin n × Fin n)),
      (Finset.univ ∈ cuts ∧ (∀ S ∈ cuts, S.Nonempty) ∧
        (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
        (∀ S ∈ cuts, 2 ≤ S.card →
          ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)) ∧
      FitsSummary Q cuts false (2*n+3) ∧
      FitsSummary Q cuts true ((n*n+1)*((n*n)*(n*n)+1)*2^(2*n)) := by
  classical
  let cuts := orderedCuts (@finProdFinEquiv n n)
  have hhierarchy := orderedCuts_hierarchy (@finProdFinEquiv n n) (by nlinarith : 0 < n*n)
  have hsym : ∀ ⦃x y : Fin n × Fin n⦄, gridAdj x y → gridAdj y x := by
    intro x y h
    simpa only [gridAdj, Nat.dist_comm] using h
  have hirr : ∀ x : Fin n × Fin n, ¬ gridAdj x x := by
    intro x
    simp [gridAdj]
  have hQthree : ∀ A, Q A 3 ↔ BudgetThree gridAdj A := by
    intro A
    rw [hQ]
    simpa only [setPrice, nonadjacentPairCount] using
      (budgetThree_iff_cost_le_three gridAdj hsym hirr
        (nonadjacentPairs gridAdj) (mem_nonadjacentPairs gridAdj) A).symm
  have hinternal : ∀ A : Finset (Fin n × Fin n),
      nonadjacentPairCount gridAdj A ≤ (n*n)*(n*n) := by
    intro A
    have hcount : nonadjacentPairCount gridAdj A ≤ (nonadjacentPairs gridAdj).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hfamily := pair_family_card_le_square (nonadjacentPairs (gridAdj (n := n)))
      (fun e he => ((mem_nonadjacentPairs gridAdj e).mp he).1)
    simp only [Fintype.card_prod, Fintype.card_fin] at hfamily
    exact hcount.trans hfamily
  refine ⟨cuts, hhierarchy, ?_⟩
  apply fitsSummary_of_frontiers gridAdj hsym (setPrice gridAdj)
    (nonadjacentPairCount gridAdj) (fun A => rfl)
    (fun A y hy => setPrice_insert gridAdj hsym hirr A y hy)
    Q hQ hQthree (n*n) (2*n) (by simp) hinternal cuts
  intro S hS
  obtain ⟨F, hFS, hcard, hboundary⟩ := gridCuts_frontier n hn S hS
  exact ⟨F, hcard, hboundary⟩

end PEqualNP.Outside.L_pcx_658

open PEqualNP.Outside.L_pcx_658 in
theorem PEqualNP.Outside.L_pcx_658 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : ℕ, 2 ≤ n →
  let V := Fin n × Fin n
  let m := n*n
  let k := (n+5)/6
  let grid := fun x y : V =>
    Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
  let E := (Finset.univ : Finset (Finset V)).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid x y)
  ∀ Q : Finset V → ℕ → Prop,
    (∀ A b, Q A b ↔ 1 + A.card + (E.filter (fun e => e ⊆ A)).card ≤ b) →
    let hierarchy := fun cuts : Finset (Finset V) => Finset.univ ∈ cuts ∧
        (∀ S ∈ cuts, S.Nonempty) ∧
        (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
        (∀ S ∈ cuts, 2 ≤ S.card →
          ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)
    let fits := fun (cuts : Finset (Finset V)) (allBudgets : Bool) (B : ℕ) =>
        ∃ (encode : Finset V → Finset V → Fin B)
          (readout : Finset V → Fin B → Finset V → ℕ → Prop),
          ∀ S ∈ cuts, ∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
            ∀ b, (allBudgets = true ∨ b = 3) →
              (Q (X ∪ Y) b ↔ readout S (encode S X) Y b)
    (∃ cuts, hierarchy cuts ∧ fits cuts false (2*n+3) ∧
       fits cuts true ((m+1)*(m*m+1)*2^(2*n))) ∧
      ∀ cuts, hierarchy cuts → ∀ B : ℕ,
        (fits cuts false B → k ≤ B) ∧ (fits cuts true B → 2^k ≤ B)) := by
  classical
  dsimp only
  intro n hn Q hQ
  have de : (fun a b : Fin n × Fin n => Classical.propDecidable (a = b)) =
      @instDecidableEqProd (Fin n) (Fin n) (instDecidableEqFin n) (instDecidableEqFin n) :=
    Subsingleton.elim _ _
  rw [de]
  have hprice : ∀ A b, Q A b ↔ setPrice gridAdj A ≤ b := by
    intro A b
    dsimp only [setPrice, nonadjacentPairCount, nonadjacentPairs, gridAdj]
    convert hQ A b using 1 <;> congr!
    funext s
    ext e
    simp
  constructor
  · simpa only [FitsSummary] using gridSummary_upper_bounds hn Q hprice
  · intro cuts hcuts B
    simpa only [FitsSummary] using
      gridSummary_lower_bounds hn Q hprice cuts hcuts.1 hcuts.2.1 hcuts.2.2.2 B
