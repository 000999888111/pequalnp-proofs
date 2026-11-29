import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60508

open Classical

def pm {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u))

theorem pairSum {n : ℕ} {β : Type} [AddCommMonoid β] (f : Finset (Fin n) → β) (X : Finset (Fin n))
    (j : Fin n) (hj : j ∈ X) :
    ∑ u ∈ X.powerset, f u = ∑ v ∈ (X.erase j).powerset, (f v + f (insert j v)) := by
  conv_lhs => rw [← Finset.insert_erase hj]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase j X), Finset.sum_add_distrib]

theorem notIn {n : ℕ} {X : Finset (Fin n)} {j : Fin n} {v : Finset (Fin n)}
    (hv : v ∈ (X.erase j).powerset) : j ∉ v := fun h => by
  simpa using (Finset.mem_powerset.mp hv) h

theorem decMem {n : ℕ} (i : Fin n) (x : Finset (Fin n)) :
    @decide (i ∈ x) (Classical.propDecidable (i ∈ x)) = decide (i ∈ x) :=
  decide_eq_decide.mpr Iff.rfl

noncomputable def Lst {n : ℕ} (S : Finset (Fin n)) : List (Finset (Fin n) → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
  let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  (raw ∪ S.image neg).toList

theorem pmEq {n : ℕ} (c : Finset (Fin n) → ℕ) (j : Fin n) :
    ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter
      (fun u => Disjoint u {j} ∧ u ∪ {j} ∈ Finset.univ.filter (fun u => 0 < c u)),
      min (c u) (c (u ∪ {j})) = pm c j := by
  have e : ∀ u : Finset (Fin n), u ∪ {j} = insert j u := fun u => by
    rw [Finset.union_comm, ← Finset.insert_eq]
  unfold pm
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.univ.filter (fun u => 0 < c u)).filter
      (fun u => Disjoint u {j} ∧ u ∪ {j} ∈ Finset.univ.filter (fun u => 0 < c u)))]
  · apply Finset.sum_congr rfl
    intro u _
    rw [e]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hu
    apply Finset.mem_powerset.mpr
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hu.2.1 (h ▸ hx), Finset.mem_univ x⟩
  · intro u hu hnot
    have hj : j ∉ u := notIn hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right, e,
      not_and] at hnot
    by_cases h0 : 0 < c u
    · have := hnot h0 hj
      have : c (insert j u) = 0 := by omega
      rw [this, Nat.min_zero]
    · have : c u = 0 := by omega
      rw [this, Nat.zero_min]

theorem gapLower {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) (P : Finset (Fin n) → Prop) {_ : DecidablePred P}
    (hP : ∀ u, i ∉ u → P u ∨ P (insert i u)) :
    pm c i ≤ ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter P, c u := by
  have hA : ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter P, c u =
      ∑ u ∈ Finset.univ.filter P, c u := by
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
    · intro u hu hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu hnot
      by_contra h0
      exact hnot (Nat.pos_of_ne_zero h0) hu
  rw [hA]
  unfold pm
  let pick := fun u : Finset (Fin n) => if P u then u else insert i u
  have le1 : ∀ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u)) ≤ c (pick u) := by
    intro u _
    simp only [pick]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  have inj : Set.InjOn pick ((Finset.univ.erase i).powerset : Set (Finset (Fin n))) := by
    intro u hu v hv h
    have hu' : i ∉ u := notIn hu
    have hv' : i ∉ v := notIn hv
    simp only [pick] at h
    split_ifs at h with h1 h2 h2
    · exact h
    · exact absurd (h ▸ Finset.mem_insert_self i v) hu'
    · exact absurd (h.symm ▸ Finset.mem_insert_self i u) hv'
    · rw [← Finset.erase_insert hu', h, Finset.erase_insert hv']
  have sub : (Finset.univ.erase i).powerset.image pick ⊆ Finset.univ.filter P := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hu' : i ∉ u := notIn hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pick]
    split_ifs with h
    · exact h
    · exact (hP u hu').resolve_left h
  calc ∑ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u))
      ≤ ∑ u ∈ (Finset.univ.erase i).powerset, c (pick u) := Finset.sum_le_sum le1
    _ = ∑ w ∈ (Finset.univ.erase i).powerset.image pick, c w := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset sub

def Circ {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (Z : Finset (Finset (Fin n))) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (Lst S).length C ∧
    C.output < (Lst S).length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < (Lst S).length + C.size,
      ∀ u ∈ Z, (C.wires ((Lst S).map (fun g => g u))).getD j false = !(@decide (i ∈ u) (Classical.propDecidable _))

theorem keepsCirc {n : ℕ} (Z : Finset (Finset (Fin n))) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
          ∀ x ∈ Z, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p) ↔
    ∀ S p, Circ S p Z ↔ (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p := by
  refine forall_congr' fun S => forall_congr' fun p => iff_congr ?_ Iff.rfl
  constructor
  · rintro ⟨C, h1, h2, h3, h4, h5⟩
    exact ⟨C, h1, h2, h3, h4, fun i => h5 _ (by simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨i, rfl⟩)⟩
  · rintro ⟨C, h1, h2, h3, h4, h5⟩
    refine ⟨C, h1, h2, h3, h4, ?_⟩
    intro f hf
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf
    obtain ⟨i, rfl⟩ := hf
    exact h5 i

theorem circEq {n : ℕ} {Z Z' : Finset (Finset (Fin n))} {X : Finset (Fin n) → ℕ → Prop}
    (h : ∀ x, x ∈ Z ↔ x ∈ Z') (k : ∀ S p, Circ S p Z ↔ X S p) : ∀ S p, Circ S p Z' ↔ X S p := by
  rw [← Finset.ext h]
  exact k

theorem validIff (n : ℕ) (w : Finset (Fin n) → ℕ) (D : ℕ) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))) ↔ ∀ j, D ≤ pm w j := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · constructor
    · intro _ j
      exact Nat.zero_le _
    · intro _ _ _ _ _ _ _ lost hl
      exact absurd hl (Nat.not_lt_zero _)
  have hb : ∀ S : Finset (Fin n), ((({fun _ => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
      Finset.univ.image (fun i u => decide (i ∈ u)) ∪ S.image (fun i u => decide (i ∉ u))).toList) = Lst S := by
    intro S
    simp only [Lst]
    congr 1
    ext f
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, decMem, decide_not]
  have crit := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp)
    (by intro V; simp) (Finset.univ.filter (fun u => 0 < w u)) w (D - 1)
    (fun u hu => (Finset.mem_filter.mp hu).2)
  dsimp only at crit
  have hblk : ∀ j : Fin n, Finset.univ.filter (fun i : Fin n => id i = j) = {j} := fun j => by
    ext; simp
  simp only [hblk] at crit
  refine Iff.trans (b := ∀ lost : Finset (Fin n) → ℕ, (Finset.univ.filter (fun u => 0 < w u)).sum lost ≤ D - 1 →
    ∀ S p, Circ S p ((Finset.univ.filter (fun u => 0 < w u)).filter (fun u => lost u < w u)) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ?_ ?_
  · constructor
    · intro h lf hl
      let lost' := fun u : Finset (Fin n) => if 0 < w u then lf u else 0
      have hs : ∑ x, lost' x < D := by
        have e : ∑ x, lost' x = (Finset.univ.filter (fun u => 0 < w u)).sum lf := by
          rw [Finset.sum_filter]
        omega
      refine circEq ?_ ((keepsCirc _).mp (h lost' hs))
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lost']
      by_cases h0 : 0 < w x
      · simp only [h0, if_true, true_and]
      · simp only [h0, if_false, false_and]
    · intro h
      have key : ∀ lost : Finset (Fin n) → ℕ, (Finset.univ.filter (fun u => 0 < w u)).sum lost ≤ ∑ x, lost x :=
        fun lost => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      intro _ _ _ _ _ _ lost hl
      refine (keepsCirc _).mpr ?_
      have hs : (Finset.univ.filter (fun u => 0 < w u)).sum lost ≤ D - 1 := by
        exact (key lost).trans (Nat.le_sub_one_of_lt hl)
      refine circEq ?_ (h lost hs)
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by omega, h⟩
  refine Iff.trans ?_ (Iff.trans crit ?_)
  · refine forall_congr' fun lf => imp_congr_right fun _ => forall_congr' fun S =>
      forall_congr' fun p => iff_congr ?_ ?_
    · unfold Circ
      simp only [Finset.image_empty, Finset.union_empty, decMem]
      rw [hb S]
      simp only [Finset.image_image, Function.comp_def, Finset.forall_mem_image, Finset.mem_univ,
        forall_const]
    · simp only [id, Finset.card_empty, mul_zero, add_zero]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun j => ⟨j, h1 j, rfl⟩, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun j => ?_, h2⟩
        obtain ⟨i, hi, rfl⟩ := h1 j
        exact hi
  · constructor
    · intro h i
      have := h.1 i
      rw [pmEq] at this
      omega
    · intro h
      refine ⟨fun j => by rw [pmEq]; have := h j; omega, ?_, ?_⟩
      · intro f hf g hg hne
        simp only [Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
          true_and] at hf hg
        obtain ⟨i, rfl⟩ := hf
        obtain ⟨j, rfl⟩ := hg
        have hij : i ≠ j := fun e => hne (e ▸ rfl)
        refine lt_of_lt_of_le ?_ (gapLower w i _ ?_)
        · have := h i
          omega
        · intro u hu
          by_cases hj : j ∈ u
          · left
            simp [hu, hj]
          · right
            simp [hj, Ne.symm hij]
      · intro f hf g hg
        simp only [Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hf hg
        obtain ⟨i, rfl⟩ := hf
        refine lt_of_lt_of_le ?_ (gapLower w i _ ?_)
        · have := h i
          omega
        · intro u hu
          rcases hg with (rfl | rfl) | ⟨j, rfl⟩
          · left
            simp [hu]
          · right
            simp
          · by_cases hj : j ∈ u
            · right
              simp [hj]
            · left
              simp [hu, hj]

theorem pmLe {n : ℕ} (w : Finset (Fin n) → ℕ) (b j : Fin n) (N : ℕ)
    (hN : ∀ x, b ∉ x → w x + w (insert b x) = N) : pm w b ≤ pm w j := by
  by_cases hjb : j = b
  · subst hjb
    exact le_refl _
  unfold pm
  rw [pairSum _ (Finset.univ.erase b) j (Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ _⟩),
    pairSum _ (Finset.univ.erase j) b (Finset.mem_erase.mpr ⟨Ne.symm hjb, Finset.mem_univ _⟩),
    Finset.erase_right_comm]
  apply Finset.sum_le_sum
  intro v hv
  have hbv : b ∉ v := fun h => by simpa using (Finset.mem_powerset.mp hv) h
  have e1 := hN v hbv
  have e2 := hN (insert j v) (by simp [hbv, Ne.symm hjb])
  rw [Finset.insert_comm j b v]
  generalize w v = a at *
  generalize w (insert b v) = a1 at *
  generalize w (insert j v) = c at *
  generalize w (insert b (insert j v)) = c1 at *
  simp only [Nat.min_def]
  split_ifs <;> omega

theorem pmPool {n P : ℕ} (b : Fin n) (row : Fin P ≃ {x : Finset (Fin n) // b ∉ x})
    (w : Finset (Fin n) → ℕ) (a a' : Fin P → ℕ) (N D : ℕ)
    (hlo : ∀ j, w (row j).val = a j) (hhi : ∀ j, w (insert b (row j).val) = a' j)
    (hsum : ∀ j, a j + a' j = N) :
    (∀ j, D ≤ pm w j) ↔ D ≤ ∑ j, min (a j) (a' j) := by
  have hN : ∀ x, b ∉ x → w x + w (insert b x) = N := by
    intro x hx
    have h1 := hlo (row.symm ⟨x, hx⟩)
    have h2 := hhi (row.symm ⟨x, hx⟩)
    have h3 := hsum (row.symm ⟨x, hx⟩)
    simp only [Equiv.apply_symm_apply] at h1 h2
    omega
  have himg : Finset.univ.image (fun j => (row j).val) = (Finset.univ.erase b).powerset := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      apply Finset.mem_powerset.mpr
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => (row j).property (e ▸ hy), Finset.mem_univ _⟩
    · intro hv
      have hb : b ∉ v := notIn hv
      exact ⟨row.symm ⟨v, hb⟩, by simp⟩
  have e : pm w b = ∑ j, min (a j) (a' j) := by
    unfold pm
    rw [← himg, Finset.sum_image (fun j _ k _ h => row.injective (Subtype.ext h))]
    simp only [hlo, hhi]
  constructor
  · intro h
    exact e ▸ h b
  · intro h j
    exact (e ▸ h).trans (pmLe w b j N hN)

def Rz (P k K : ℕ) (c : Finset (Fin K) → ℕ) : Prop :=
  ∃ (T : Finset (Fin P)) (F : Fin P → Finset (Fin K)), (∀ j ∈ T, (F j).card = k) ∧
    (∀ j : Fin P, j ∉ T → F j = ∅) ∧ ∀ H : Finset (Fin K), H.card = 2 → (T.filter (fun j => H ⊆ F j)).card = c H

theorem memLoHi {n P : ℕ} {_ : DecidableEq (Fin n)} {_ : DecidableEq (Finset (Fin n))} {_ : DecidableEq (Fin P)} (b : Fin n) (row : Fin P ≃ {x : Finset (Fin n) // b ∉ x}) (j : Fin P)
    (c : Finset (Fin P)) :
    ((row j).val ∈ c.image (fun j => (row j).val) ∪ (Finset.univ \ c).image (fun j => insert b (row j).val) ↔ j ∈ c) ∧
    (insert b (row j).val ∈ c.image (fun j => (row j).val) ∪ (Finset.univ \ c).image (fun j => insert b (row j).val) ↔ j ∉ c) := by
  constructor
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · have : k = j := row.injective (Subtype.ext e)
        exact this ▸ hk
      · have hb : b ∈ insert b (row k).val := Finset.mem_insert_self _ _
        rw [e] at hb
        exact absurd hb (row j).property
    · intro h
      exact Or.inl ⟨j, h, rfl⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · have hb : b ∈ insert b (row j).val := Finset.mem_insert_self _ _
        rw [← e] at hb
        exact absurd hb (row k).property
      · have : (row k).val = (row j).val := by
          ext y
          have hk' := (row k).property
          have hj' := (row j).property
          have hy' := congrArg (fun z => y ∈ z) e
          simp only [Finset.mem_insert, eq_iff_iff] at hy'
          by_cases hy : y = b
          · subst hy
            exact ⟨fun h => absurd h hk', fun h => absurd h hj'⟩
          · simpa [hy] using hy'
        have : k = j := row.injective (Subtype.ext this)
        exact this ▸ hk
    · intro h
      exact Or.inr ⟨j, h, rfl⟩

theorem memHi' {n P : ℕ} {d1 : DecidableEq (Fin n)} {d2 : DecidableEq (Fin n)} {_ : DecidableEq (Finset (Fin n))}
    {_ : DecidableEq (Fin P)} (b : Fin n) (row : Fin P ≃ {x : Finset (Fin n) // b ∉ x}) (j : Fin P)
    (c : Finset (Fin P)) :
    (@Insert.insert (Fin n) (Finset (Fin n)) (@Finset.instInsert (Fin n) d1) b (row j).val ∈
      c.image (fun j => (row j).val) ∪ (Finset.univ \ c).image
        (fun j => @Insert.insert (Fin n) (Finset (Fin n)) (@Finset.instInsert (Fin n) d2) b (row j).val)) ↔ j ∉ c := by
  obtain rfl : d1 = d2 := Subsingleton.elim _ _
  exact (memLoHi b row j c).2

theorem minOne {K k : ℕ} (hK : K = 2 * k + 1) (hk : 2 ≤ k) (A H : Finset (Fin K)) (hA : A.card = k)
    (hH : H.card = 2) :
    min (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ A)).card (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ A)).card +
      (if H ⊆ A then 1 else 0) = k - 1 := by
  have e1 : Finset.univ.filter (fun i => i ∉ H ∧ i ∈ A) = A \ H := by
    ext i; simp [and_comm]
  have e2 : Finset.univ.filter (fun i => i ∉ H ∧ i ∉ A) = Finset.univ \ (H ∪ A) := by
    ext i; simp
  rw [e1, e2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have h1 := Finset.card_sdiff_add_card_inter A H
  have h2 := Finset.card_union_add_card_inter H A
  have h3 : (A ∩ H).card ≤ 2 := hH ▸ Finset.card_le_card Finset.inter_subset_right
  have h4 : H ∩ A = A ∩ H := Finset.inter_comm _ _
  have h5 : H ⊆ A ↔ (A ∩ H).card = 2 := by
    constructor
    · intro h
      rw [Finset.inter_eq_right.mpr h, hH]
    · intro h
      have : A ∩ H = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← this]
      exact Finset.inter_subset_left
  have h6 : (H ∪ A).card ≤ K := by
    have := Finset.card_le_univ (H ∪ A)
    simpa using this
  rw [h4] at h2
  by_cases hs : H ⊆ A
  · rw [if_pos hs]
    have := h5.mp hs
    omega
  · rw [if_neg hs]
    have := mt h5.mpr hs
    rcases Nat.lt_or_ge (A ∩ H).card 2 with h | h
    · simp only [Nat.min_def]
      split_ifs <;> omega
    · omega

theorem minSum {P K k : ℕ} (hK : K = 2 * k + 1) (hk : 2 ≤ k) (T : Finset (Fin P)) (F : Fin P → Finset (Fin K))
    (hT : ∀ j ∈ T, (F j).card = k) (hO : ∀ j : Fin P, j ∉ T → F j = ∅) (H : Finset (Fin K)) (hH : H.card = 2) :
    ∑ j, min (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ F j)).card
      (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ F j)).card + (T.filter (fun j => H ⊆ F j)).card =
      (k - 1) * T.card := by
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl
      (fun j hj => minOne hK hk (F j) H (hT j hj) hH), Finset.sum_const, smul_eq_mul, mul_comm]
  · intro j _ hj
    rw [hO j hj]
    simp

theorem keyV (n : ℕ) (mark : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // mark ∉ x}) (k : ℕ)
    (hk : 2 ≤ k) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
    let valid := fun (D : Nat) (w : W → Nat) =>
      ∀ lost : W → Nat, (∑ x, lost x) < D →
        keeps (Finset.univ.filter (fun x => lost x < w x))
    let P := 2^(n-1)
    let lo := fun j : Fin P => (row j).val
    let hi := fun j : Fin P => insert mark (lo j)
    let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
    ∀ (T : Finset (Fin P)) (F : Fin P → Finset (Fin (2*k+1))), (∀ j ∈ T, (F j).card = k) →
      (∀ j : Fin P, j ∉ T → F j = ∅) → ∀ H : Finset (Fin (2*k+1)), H.card = 2 → ∀ d,
      (valid d (fun x => (Finset.univ.filter (fun i : Fin (2*k+1) => i ∉ H ∧
        x ∈ block (Finset.univ.filter (fun j : Fin P => i ∈ F j)))).card) ↔
      d + (T.filter (fun j => H ⊆ F j)).card ≤ (k-1)*T.card) := by
  intro W bit neg raw need keeps valid P lo hi block
  intro T F hT hO H hH d
  have hv := validIff n (fun x => (Finset.univ.filter (fun i : Fin (2*k+1) => i ∉ H ∧
      x ∈ block (Finset.univ.filter (fun j : Fin P => i ∈ F j)))).card) d
  refine Iff.trans ?_ (hv.trans ?_)
  · convert Iff.rfl
  have hs := minSum rfl hk T F hT hO H hH
  refine (pmPool mark row _ (fun j => (Finset.univ.filter (fun i => i ∉ H ∧ i ∈ F j)).card)
    (fun j => (Finset.univ.filter (fun i => i ∉ H ∧ i ∉ F j)).card) (2*k+1 - 2) d ?_ ?_ ?_).trans ?_
  · intro j
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [block, lo, hi]
    rw [(memLoHi mark row j _).1, Finset.mem_filter]
    simp
  · intro j
    congr 1
    apply Finset.filter_congr
    intro i _
    simp only [block, lo, hi]
    rw [memHi' mark row j _, Finset.mem_filter]
    simp
  · intro j
    rw [← Finset.card_union_of_disjoint]
    · have : Finset.univ.filter (fun i => i ∉ H ∧ i ∈ F j) ∪ Finset.univ.filter (fun i => i ∉ H ∧ i ∉ F j) =
          Finset.univ \ H := by
        ext i; by_cases h1 : i ∈ H <;> by_cases h2 : i ∈ F j <;> simp [h1, h2]
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hH]
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact h2.2 h1.2
  · beta_reduce
    rw [← hs]
    have e : ∀ c1 c2 X : ℕ, c1 = c2 → (d ≤ X ↔ d + c1 ≤ X + c2) := by
      intro c1 c2 X h
      omega
    refine e _ _ _ ?_
    congr 1
    ext j
    simp only [Finset.mem_filter]

theorem pairCount {K : ℕ} (A : Finset (Fin K)) (i : Fin K) (hi : i ∈ A) :
    ((A.powersetCard 2).filter (fun H => i ∈ H)).card = A.card - 1 := by
  have e : (A.powersetCard 2).filter (fun H => i ∈ H) = (A.erase i).image (fun j => {i, j}) := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hs, hc⟩, hH⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl
      · exact ⟨b, ⟨Ne.symm hab, hs (by simp)⟩, rfl⟩
      · exact ⟨a, ⟨hab, hs (by simp)⟩, Finset.pair_comm _ _⟩
    · rintro ⟨j, ⟨hj, hjA⟩, rfl⟩
      refine ⟨⟨?_, Finset.card_pair (Ne.symm hj)⟩, by simp⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hjA
  rw [e, Finset.card_image_of_injOn, Finset.card_erase_of_mem hi]
  intro a ha b hb h
  have hb' : b ∈ ({i, a} : Finset (Fin K)) := by
    simp only at h
    rw [h]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
  rcases hb' with h1 | h1
  · exact absurd h1 (Finset.mem_erase.mp (Finset.mem_coe.mp hb)).1
  · exact h1.symm

theorem pairSub {K : ℕ} (A : Finset (Fin K)) :
    ((Finset.univ : Finset (Fin K)).powersetCard 2).filter (fun H => H ⊆ A) = A.powersetCard 2 := by
  ext H
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩
    exact ⟨h', h⟩
  · rintro ⟨h', h⟩
    exact ⟨⟨Finset.subset_univ _, h⟩, h'⟩

theorem sumSwap {P K : ℕ} (c : Finset (Fin K) → ℕ) (T : Finset (Fin P)) (F : Fin P → Finset (Fin K))
    (hc : ∀ H : Finset (Fin K), H.card = 2 → (T.filter (fun j => H ⊆ F j)).card = c H)
    (E' : Finset (Finset (Fin K))) (hE : ∀ H ∈ E', H.card = 2) :
    E'.sum c = ∑ j ∈ T, (E'.filter (fun H => H ⊆ F j)).card := by
  rw [Finset.sum_congr rfl (fun H hH => (hc H (hE H hH)).symm)]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem nec {P k K : ℕ} (c : Finset (Fin K) → ℕ) (h : Rz P k K c) :
    Nat.choose k 2 ∣ ((Finset.univ : Finset (Fin K)).powersetCard 2).sum c ∧
    ∀ i : Fin K, k - 1 ∣ (((Finset.univ : Finset (Fin K)).powersetCard 2).filter (fun H => i ∈ H)).sum c := by
  obtain ⟨T, F, hT, -, hc⟩ := h
  constructor
  · rw [sumSwap c T F hc _ (fun H hH => (Finset.mem_powersetCard.mp hH).2)]
    apply Finset.dvd_sum
    intro j hj
    rw [pairSub, Finset.card_powersetCard, hT j hj]
  · intro i
    rw [sumSwap c T F hc _ (fun H hH => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2)]
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.filter_filter]
    by_cases hi : i ∈ F j
    · have e : ((Finset.univ : Finset (Fin K)).powersetCard 2).filter (fun H => i ∈ H ∧ H ⊆ F j) =
          ((F j).powersetCard 2).filter (fun H => i ∈ H) := by
        ext H
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        tauto
      rw [e, pairCount _ i hi, hT j hj]
    · have e : ((Finset.univ : Finset (Fin K)).powersetCard 2).filter (fun H => i ∈ H ∧ H ⊆ F j) = ∅ := by
        apply Finset.filter_false_of_mem
        rintro H - ⟨h1, h2⟩
        exact hi (h2 h1)
      rw [e, Finset.card_empty]
      exact dvd_zero _

def Fam (k K : ℕ) (c : Finset (Fin K) → ℕ) (N : ℕ) : Prop :=
  ∃ G : Fin N → Finset (Fin K), (∀ j, (G j).card = k) ∧
    ∀ H : Finset (Fin K), H.card = 2 → ∑ j, (if H ⊆ G j then 1 else 0) = c H

def FamB (k K : ℕ) (c : Finset (Fin K) → ℕ) (B : ℕ) : Prop := ∃ N, N ≤ B ∧ Fam k K c N

theorem famRz {P k K N : ℕ} {c : Finset (Fin K) → ℕ} (h : Fam k K c N) (hN : N ≤ P) : Rz P k K c := by
  obtain ⟨G, hG, hc⟩ := h
  refine ⟨Finset.univ.map (Fin.castLEEmb hN), fun j => if h : j.val < N then G ⟨j.val, h⟩ else ∅,
    ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, i.isLt, dite_true]
    exact hG _
  · intro j hj
    have : ¬ j.val < N := by
      intro hl
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, hl⟩, Finset.mem_univ _, by ext; simp⟩)
    simp only [this, dif_neg, not_false_eq_true]
  · intro H hH
    rw [← hc H hH, Finset.card_filter, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, i.isLt, dite_true]

theorem famAppend {k K N N' : ℕ} {c c' : Finset (Fin K) → ℕ} (h : Fam k K c N) (h' : Fam k K c' N') :
    Fam k K (fun H => c H + c' H) (N + N') := by
  obtain ⟨G, hG, hc⟩ := h
  obtain ⟨G', hG', hc'⟩ := h'
  refine ⟨Fin.append G G', fun j => ?_, fun H hH => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hG i
    · rw [Fin.append_right]; exact hG' i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hc H hH, hc' H hH]

theorem famZero (k K : ℕ) : Fam k K (fun _ => 0) 0 :=
  ⟨Fin.elim0, fun j => Fin.elim0 j, fun H _ => by simp⟩

theorem famOne {k K : ℕ} (S : Finset (Fin K)) (hS : S.card = k) :
    Fam k K (fun H => if H ⊆ S then 1 else 0) 1 :=
  ⟨fun _ => S, fun _ => hS, fun H _ => by simp⟩

theorem famCongr {k K N : ℕ} {c c' : Finset (Fin K) → ℕ} (h : Fam k K c N)
    (e : ∀ H : Finset (Fin K), H.card = 2 → c H = c' H) : Fam k K c' N := by
  obtain ⟨G, hG, hc⟩ := h
  exact ⟨G, hG, fun H hH => (hc H hH).trans (e H hH)⟩

theorem famRep {k K N : ℕ} {c : Finset (Fin K) → ℕ} (h : Fam k K c N) (m : ℕ) :
    Fam k K (fun H => m * c H) (m * N) := by
  induction m with
  | zero => exact famCongr (by simpa using famZero k K) (fun H _ => by simp)
  | succ m ih =>
    have := famAppend ih h
    rw [show (m + 1) * N = m * N + N by ring]
    exact famCongr this (fun H _ => by ring)

theorem famBSum {k K : ℕ} {ι : Type} (s : Finset ι) (g : ι → Finset (Fin K) → ℕ) (n : ι → ℕ)
    (h : ∀ i ∈ s, FamB k K (g i) (n i)) :
    FamB k K (fun H => ∑ i ∈ s, g i H) (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_refl _, famCongr (famZero k K) (fun H _ => by simp)⟩
  | insert a s ha ih =>
    obtain ⟨N1, h1, f1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨N2, h2, f2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨N1 + N2, ?_, famCongr (famAppend f1 f2) (fun H _ => ?_)⟩
    · rw [Finset.sum_insert ha]
      omega
    · rw [Finset.sum_insert ha]

theorem realize {k K : ℕ} (beta ND : ℕ) (hb : 1 ≤ beta)
    (hD : ∀ S : Finset (Fin K), S.card = k →
      FamB k K (fun H => beta - if H ⊆ S then 1 else 0) ND)
    (a : Finset (Fin K) → ℤ) (ha : ∀ S, a S ≠ 0 → S.card = k) :
    FamB k K (fun H => Int.toNat (∑ S, a S * (if H ⊆ S then 1 else 0) +
        (∑ S, (-a S).toNat : ℕ) * beta)) ((∑ S, (a S).natAbs) * (ND + 1)) := by
  have step := famBSum (k := k) (Finset.univ : Finset (Finset (Fin K)))
    (fun S H => (a S).toNat * (if H ⊆ S then 1 else 0) + (-a S).toNat * (beta - if H ⊆ S then 1 else 0))
    (fun S => (a S).natAbs * (ND + 1)) ?_
  · obtain ⟨N, hN, f⟩ := step
    refine ⟨N, by rw [Finset.sum_mul]; exact hN, famCongr f (fun H _ => ?_)⟩
    have e : ∀ S : Finset (Fin K), (((a S).toNat * (if H ⊆ S then 1 else 0) +
        (-a S).toNat * (beta - if H ⊆ S then 1 else 0) : ℕ) : ℤ) =
        a S * (if H ⊆ S then 1 else 0) + ((-a S).toNat : ℤ) * beta := by
      intro S
      have h1 := Int.toNat_sub_toNat_neg (a S)
      by_cases hs : H ⊆ S
      · simp only [hs, if_true]
        push_cast [Nat.cast_sub hb]
        linear_combination h1
      · simp only [hs, if_false, Nat.sub_zero]
        push_cast
        ring
    have e2 : ((∑ S, ((a S).toNat * (if H ⊆ S then 1 else 0) +
        (-a S).toNat * (beta - if H ⊆ S then 1 else 0)) : ℕ) : ℤ) =
        ∑ S, a S * (if H ⊆ S then 1 else 0) + ((∑ S, (-a S).toNat : ℕ) : ℤ) * beta := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S _
      have := e S
      push_cast at this
      exact this
    rw [← e2, Int.toNat_natCast]
  · intro S _
    by_cases h0 : a S = 0
    · refine ⟨0, Nat.zero_le _, famCongr (famZero k K) (fun H _ => ?_)⟩
      simp [h0]
    · obtain ⟨N, hN, f⟩ := hD S (ha S h0)
      have f1 := famRep (famOne (k := k) S (ha S h0)) (a S).toNat
      have f2 := famRep f (-a S).toNat
      refine ⟨(a S).toNat * 1 + (-a S).toNat * N, ?_, famAppend f1 f2⟩
      have h3 : (a S).toNat + (-a S).toNat = (a S).natAbs := by omega
      have h4 : (-a S).toNat * N ≤ (-a S).toNat * ND := Nat.mul_le_mul_left _ hN
      nlinarith

def ind {K : ℕ} (S : Finset (Fin K)) : Finset (Fin K) → ℤ := fun H => if H ⊆ S then 1 else 0

def ch {K : ℕ} (a b : Fin K) : Finset (Fin K) → ℤ := fun H => if a ∈ H ∧ b ∈ H then 1 else 0

def Lat (k K : ℕ) (v : Finset (Fin K) → ℤ) (B : ℕ) : Prop :=
  ∃ a : Finset (Fin K) → ℤ, (∀ S, a S ≠ 0 → S.card = k) ∧ ∑ S, (a S).natAbs ≤ B ∧
    ∀ H : Finset (Fin K), H.card = 2 → ∑ S, a S * ind S H = v H

def dg {K : ℕ} (v : Finset (Fin K) → ℤ) (i : Fin K) : ℤ :=
  ∑ H ∈ ((Finset.univ : Finset (Fin K)).powersetCard 2).filter (fun H => i ∈ H), v H

theorem latZero (k K : ℕ) : Lat k K (fun _ => 0) 0 :=
  ⟨fun _ => 0, fun S h => absurd rfl h, by simp, fun H _ => by simp⟩

theorem latAdd {k K B C : ℕ} {v w : Finset (Fin K) → ℤ} (h : Lat k K v B) (h' : Lat k K w C) :
    Lat k K (fun H => v H + w H) (B + C) := by
  obtain ⟨a, ha, hb, hv⟩ := h
  obtain ⟨a', ha', hb', hv'⟩ := h'
  refine ⟨fun S => a S + a' S, fun S hS => ?_, ?_, fun H hH => ?_⟩
  · have hS' : a S + a' S ≠ 0 := hS
    by_cases h0 : a S = 0
    · rw [h0, zero_add] at hS'
      exact ha' S hS'
    · exact ha S h0
  · calc ∑ S, (a S + a' S).natAbs ≤ ∑ S, ((a S).natAbs + (a' S).natAbs) :=
          Finset.sum_le_sum (fun S _ => Int.natAbs_add_le _ _)
      _ = ∑ S, (a S).natAbs + ∑ S, (a' S).natAbs := Finset.sum_add_distrib
      _ ≤ B + C := Nat.add_le_add hb hb'
  · simp only [add_mul, Finset.sum_add_distrib, hv H hH, hv' H hH]

theorem latSmul {k K B : ℕ} {v : Finset (Fin K) → ℤ} (h : Lat k K v B) (c : ℤ) :
    Lat k K (fun H => c * v H) (c.natAbs * B) := by
  obtain ⟨a, ha, hb, hv⟩ := h
  refine ⟨fun S => c * a S, fun S hS => ha S (fun h0 => hS (by simp only; rw [h0, mul_zero])), ?_, fun H hH => ?_⟩
  · simp only [Int.natAbs_mul, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hb
  · simp only [mul_assoc, ← Finset.mul_sum, hv H hH]

theorem latCongr {k K B C : ℕ} {v w : Finset (Fin K) → ℤ} (h : Lat k K v B)
    (e : ∀ H : Finset (Fin K), H.card = 2 → v H = w H) (hB : B ≤ C) : Lat k K w C := by
  obtain ⟨a, ha, hb, hv⟩ := h
  exact ⟨a, ha, hb.trans hB, fun H hH => (hv H hH).trans (e H hH)⟩

theorem latSub {k K B C : ℕ} {v w : Finset (Fin K) → ℤ} (h : Lat k K v B) (h' : Lat k K w C) :
    Lat k K (fun H => v H - w H) (B + C) := by
  have := latAdd h (latSmul h' (-1))
  exact latCongr this (fun H _ => by ring) (by simp)

theorem latInd {k K : ℕ} (S : Finset (Fin K)) (hS : S.card = k) : Lat k K (ind S) 1 := by
  refine ⟨fun T => if T = S then 1 else 0, fun T hT => ?_, ?_, fun H _ => ?_⟩
  · by_cases h : T = S
    · rw [h]; exact hS
    · simp [h] at hT
  · rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hT
      simp [hT]
    · simp
  · simp

theorem latSum {k K : ℕ} {ι : Type} (s : Finset ι) (f : ι → Finset (Fin K) → ℤ) (n : ι → ℕ)
    (h : ∀ i ∈ s, Lat k K (f i) (n i)) : Lat k K (fun H => ∑ i ∈ s, f i H) (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => exact latCongr (latZero k K) (fun H _ => by simp) (by simp)
  | insert a s ha ih =>
    have := latAdd (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    exact latCongr this (fun H _ => by rw [Finset.sum_insert ha]) (by rw [Finset.sum_insert ha])

theorem pairEq {K : ℕ} {H : Finset (Fin K)} {a b : Fin K} (hH : H.card = 2) (ha : a ∈ H) (hb : b ∈ H)
    (hab : a ≠ b) : H = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · rw [hH, Finset.card_pair hab]

def st {K : ℕ} (p : Fin K) (S : Finset (Fin K)) : Finset (Fin K) → ℤ :=
  fun H => if p ∈ H ∧ H ⊆ insert p S then 1 else 0

theorem indIns {K : ℕ} (p : Fin K) (S H : Finset (Fin K)) (hp : p ∉ S) :
    ind (insert p S) H = ind S H + st p S H := by
  unfold ind st
  by_cases h : p ∈ H
  · have : ¬ H ⊆ S := fun h' => hp (h' h)
    simp [h, this]
  · have : H ⊆ insert p S ↔ H ⊆ S := Finset.subset_insert_iff_of_notMem h
    simp [h, this]

theorem stIns {K : ℕ} (a b : Fin K) (F H : Finset (Fin K)) (hab : a ≠ b) (hbF : b ∉ F) (hH : H.card = 2) :
    st a (insert b F) H = ch a b H + st a F H := by
  unfold st ch
  by_cases ha : a ∈ H
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton, true_or, true_and]
      by_cases hy : y = b
      · subst hy
        simp [hbF, hab, Ne.symm hab]
      · simp [hy, Ne.symm hy, hab, Ne.symm hab, Ne.symm hxy]
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton, true_or, and_true]
      by_cases hx : x = b
      · subst hx
        simp [hbF, hab, Ne.symm hab]
      · simp [hx, Ne.symm hx, hab, Ne.symm hab, hxy]
  · simp [ha]

theorem latSw {k K : ℕ} (hK : K = 2 * k + 1) (hk : 2 ≤ k) (a b c d : Fin K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Lat k K (fun H => ch a b H + ch c d H - ch a c H - ch b d H) 4 := by
  have hcard : k - 2 ≤ (Finset.univ \ ({a, b, c, d} : Finset (Fin K))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have : ({a, b, c, d} : Finset (Fin K)).card ≤ 4 := Finset.card_le_four
    omega
  obtain ⟨F, hF, hFc⟩ := Finset.exists_subset_card_eq hcard
  have hnF : ∀ x, x ∈ F → x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
    intro x hx
    have := hF hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  have haF : a ∉ F := fun h => (hnF a h).1 rfl
  have hbF : b ∉ F := fun h => (hnF b h).2.1 rfl
  have hcF : c ∉ F := fun h => (hnF c h).2.2.1 rfl
  have hdF : d ∉ F := fun h => (hnF d h).2.2.2 rfl
  have cd2 : ∀ x y : Fin K, x ≠ y → x ∉ F → y ∉ F → (insert x (insert y F)).card = k := by
    intro x y hxy hx hy
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy, hFc]
    · omega
    · simp [hxy, hx]
  have dec : ∀ x y : Fin K, x ≠ y → x ∉ F → y ∉ F → ∀ H : Finset (Fin K), H.card = 2 →
      ind (insert x (insert y F)) H = ind F H + st y F H + ch x y H + st x F H := by
    intro x y hxy hx hy H hH
    rw [indIns x _ H (by simp [hxy, hx]), indIns y F H hy, stIns x y F H hxy hy hH]
    ring
  have L := latSub (latSub (latAdd (latInd (k := k) _ (cd2 a b hab haF hbF))
    (latInd (k := k) _ (cd2 c d hcd hcF hdF))) (latInd (k := k) _ (cd2 a c hac haF hcF)))
    (latInd (k := k) _ (cd2 b d hbd hbF hdF))
  refine latCongr L (fun H hH => ?_) (le_refl _)
  rw [dec a b hab haF hbF H hH, dec c d hcd hcF hdF H hH, dec a c hac haF hcF H hH, dec b d hbd hbF hdF H hH]
  ring

theorem pairImage {K : ℕ} (A : Finset (Fin K)) (i : Fin K) (hi : i ∈ A) :
    (A.powersetCard 2).filter (fun H => i ∈ H) = (A.erase i).image (fun j => {i, j}) := by
  ext H
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hs, hc⟩, hH⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact ⟨b, ⟨Ne.symm hab, hs (by simp)⟩, rfl⟩
    · exact ⟨a, ⟨hab, hs (by simp)⟩, Finset.pair_comm _ _⟩
  · rintro ⟨j, ⟨hj, hjA⟩, rfl⟩
    refine ⟨⟨?_, Finset.card_pair (Ne.symm hj)⟩, by simp⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hjA

theorem pairInj {K : ℕ} (A : Finset (Fin K)) (i : Fin K) :
    Set.InjOn (fun j => ({i, j} : Finset (Fin K))) ((A.erase i : Finset (Fin K)) : Set (Fin K)) := by
  intro a ha b hb h
  have hb' : b ∈ ({i, a} : Finset (Fin K)) := by
    simp only at h
    rw [h]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
  rcases hb' with h1 | h1
  · exact absurd h1 (Finset.mem_erase.mp (Finset.mem_coe.mp hb)).1
  · exact h1.symm

theorem dgEq {K : ℕ} (v : Finset (Fin K) → ℤ) (i : Fin K) :
    dg v i = ∑ j ∈ Finset.univ.erase i, v {i, j} := by
  unfold dg
  rw [pairImage _ i (Finset.mem_univ i), Finset.sum_image (pairInj _ i)]

theorem dgInd {k K : ℕ} (S : Finset (Fin K)) (hS : S.card = k) (i : Fin K) :
    dg (ind S) i = if i ∈ S then ((k : ℤ) - 1) else 0 := by
  unfold dg ind
  rw [Finset.sum_boole, Finset.filter_filter]
  by_cases hi : i ∈ S
  · have e : ((Finset.univ : Finset (Fin K)).powersetCard 2).filter (fun H => i ∈ H ∧ H ⊆ S) =
        (S.powersetCard 2).filter (fun H => i ∈ H) := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [e, pairCount _ i hi, hS, if_pos hi]
    have : 1 ≤ k := by
      rw [← hS]
      exact Finset.card_pos.mpr ⟨i, hi⟩
    push_cast [this]
    ring
  · have e : ((Finset.univ : Finset (Fin K)).powersetCard 2).filter (fun H => i ∈ H ∧ H ⊆ S) = ∅ := by
      apply Finset.filter_false_of_mem
      rintro H - ⟨h1, h2⟩
      exact hi (h2 h1)
    rw [e, if_neg hi]
    simp

theorem dgCh {K : ℕ} (a b : Fin K) (hab : a ≠ b) (i : Fin K) :
    dg (ch a b) i = if i = a ∨ i = b then 1 else 0 := by
  rw [dgEq]
  unfold ch
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : i = a
  · subst h1
    simp only [true_or, if_true]
    rw [Finset.sum_eq_single b]
    · simp [Ne.symm hab]
    · intro j _ hj
      simp [Ne.symm hab, Ne.symm hj]
    · intro hb
      exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) hb
  · by_cases h2 : i = b
    · subst h2
      simp only [or_true, if_true]
      rw [Finset.sum_eq_single a]
      · simp [hab]
      · intro j _ hj
        simp [hab, Ne.symm hj, h1]
      · intro ha
        exact absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) ha
    · simp only [h1, h2, or_self, if_false]
      apply Finset.sum_eq_zero
      intro j _
      have : ¬ ((a = i ∨ a = j) ∧ (b = i ∨ b = j)) := by
        rintro ⟨h3 | h3, h4 | h4⟩
        · exact h1 h3.symm
        · exact h1 h3.symm
        · exact h2 h4.symm
        · exact hab (h3.trans h4.symm)
      simp [this]

theorem dgAdd {K : ℕ} (v w : Finset (Fin K) → ℤ) (i : Fin K) :
    dg (fun H => v H + w H) i = dg v i + dg w i := by
  unfold dg
  exact Finset.sum_add_distrib

theorem dgSub {K : ℕ} (v w : Finset (Fin K) → ℤ) (i : Fin K) :
    dg (fun H => v H - w H) i = dg v i - dg w i := by
  unfold dg
  exact Finset.sum_sub_distrib _ _

theorem dgSmul {K : ℕ} (c : ℤ) (v : Finset (Fin K) → ℤ) (i : Fin K) :
    dg (fun H => c * v H) i = c * dg v i := by
  unfold dg
  rw [Finset.mul_sum]

theorem dgSum {K : ℕ} {ι : Type} (s : Finset ι) (f : ι → Finset (Fin K) → ℤ) (i : Fin K) :
    dg (fun H => ∑ j ∈ s, f j H) i = ∑ j ∈ s, dg (f j) i := by
  unfold dg
  exact Finset.sum_comm

theorem dgSw {K : ℕ} (a b c d : Fin K)
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (i : Fin K) :
    dg (fun H => ch a b H + ch c d H - ch a c H - ch b d H) i = 0 := by
  rw [dgSub, dgSub, dgAdd, dgCh a b hab, dgCh c d hcd, dgCh a c hac, dgCh b d hbd]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : i = c <;> by_cases h4 : i = d <;>
    simp_all

theorem chSum {K : ℕ} (a b : Fin K) (hab : a ≠ b) (X : Finset (Finset (Fin K)))
    (hX : X ⊆ (Finset.univ : Finset (Fin K)).powersetCard 2) : ∑ H ∈ X, |ch a b H| ≤ 1 := by
  have e : ∀ H ∈ X, |ch a b H| = if H = {a, b} then 1 else 0 := by
    intro H hH
    have hc := (Finset.mem_powersetCard.mp (hX hH)).2
    unfold ch
    by_cases h : a ∈ H ∧ b ∈ H
    · rw [if_pos h, if_pos (pairEq hc h.1 h.2 hab)]
      simp
    · rw [if_neg h]
      have : H ≠ {a, b} := by
        rintro rfl
        exact h ⟨by simp, by simp⟩
      simp [this]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  split_ifs <;> norm_num

def EE (K : ℕ) : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard 2

theorem memEE {K : ℕ} {H : Finset (Fin K)} : H ∈ EE K ↔ H.card = 2 := by
  unfold EE
  simp [Finset.mem_powersetCard]

def swv {K : ℕ} (a b c d : Fin K) : Finset (Fin K) → ℤ :=
  fun H => ch a b H + ch c d H - ch a c H - ch b d H

theorem swBound {K : ℕ} (a b c d : Fin K) (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (X : Finset (Finset (Fin K))) (hX : X ⊆ EE K) : ∑ H ∈ X, |swv a b c d H| ≤ 4 := by
  have e : ∀ H ∈ X, |swv a b c d H| ≤ |ch a b H| + |ch c d H| + |ch a c H| + |ch b d H| := by
    intro H _
    unfold swv
    calc |ch a b H + ch c d H - ch a c H - ch b d H| ≤ |ch a b H + ch c d H - ch a c H| + |ch b d H| :=
          abs_sub _ _
      _ ≤ |ch a b H + ch c d H| + |ch a c H| + |ch b d H| := by
          gcongr
          exact abs_sub _ _
      _ ≤ |ch a b H| + |ch c d H| + |ch a c H| + |ch b d H| := by
          gcongr
          exact abs_add_le _ _
  calc ∑ H ∈ X, |swv a b c d H| ≤ ∑ H ∈ X, (|ch a b H| + |ch c d H| + |ch a c H| + |ch b d H|) :=
        Finset.sum_le_sum e
    _ = ∑ H ∈ X, |ch a b H| + ∑ H ∈ X, |ch c d H| + ∑ H ∈ X, |ch a c H| + ∑ H ∈ X, |ch b d H| := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 1 + 1 + 1 + 1 := by
        gcongr
        · exact chSum a b hab X hX
        · exact chSum c d hcd X hX
        · exact chSum a c hac X hX
        · exact chSum b d hbd X hX
    _ = 4 := by norm_num

theorem dgSwv {K : ℕ} (a b c d : Fin K) (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i : Fin K) : dg (swv a b c d) i = 0 :=
  dgSw a b c d hab hac hbd hcd i

theorem elim {k K : ℕ} (Tg Z : Finset (Finset (Fin K))) (hTg : Tg ⊆ EE K)
    (sw : Finset (Fin K) → Finset (Fin K) → ℤ)
    (h1 : ∀ G ∈ Tg, Lat k K (sw G) 4) (h2 : ∀ G ∈ Tg, ∀ i, dg (sw G) i = 0)
    (h3 : ∀ G ∈ Tg, ∀ G' ∈ Tg, sw G G' = if G' = G then 1 else 0)
    (h4 : ∀ G ∈ Tg, ∀ G' ∈ Z, sw G G' = 0)
    (h5 : ∀ G ∈ Tg, ∑ H ∈ EE K \ Tg, |sw G H| ≤ 4) (r : Finset (Fin K) → ℤ) :
    ∃ r' : Finset (Fin K) → ℤ, Lat k K (fun H => r H - r' H) (4 * ∑ G ∈ Tg, (r G).natAbs) ∧
      (∀ i, dg r' i = dg r i) ∧ (∀ G' ∈ Tg, r' G' = 0) ∧ (∀ G' ∈ Z, r' G' = r G') ∧
      ∑ H ∈ EE K \ Tg, |r' H| ≤ ∑ H ∈ EE K \ Tg, |r H| + 4 * ∑ G ∈ Tg, |r G| := by
  refine ⟨fun H => r H - ∑ G ∈ Tg, r G * sw G H, ?_, ?_, ?_, ?_, ?_⟩
  · have := latSum (k := k) Tg (fun G H => r G * sw G H) (fun G => (r G).natAbs * 4)
      (fun G hG => latSmul (h1 G hG) (r G))
    refine latCongr this (fun H _ => by ring) ?_
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro G _
    ring
  · intro i
    rw [dgSub, show (fun H => ∑ G ∈ Tg, r G * sw G H) = (fun H => ∑ G ∈ Tg, (fun G H => r G * sw G H) G H)
      from rfl, dgSum, Finset.sum_eq_zero (fun G hG => ?_), sub_zero]
    show dg (fun H => r G * sw G H) i = 0
    rw [dgSmul, h2 G hG i, mul_zero]
  · intro G' hG'
    simp only
    rw [Finset.sum_congr rfl (fun G hG => by rw [h3 G hG G' hG'])]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Tg G' r, if_pos hG', sub_self]
  · intro G' hG'
    simp only
    rw [Finset.sum_eq_zero (fun G hG => by rw [h4 G hG G' hG', mul_zero]), sub_zero]
  · calc ∑ H ∈ EE K \ Tg, |r H - ∑ G ∈ Tg, r G * sw G H|
        ≤ ∑ H ∈ EE K \ Tg, (|r H| + ∑ G ∈ Tg, |r G| * |sw G H|) := by
          apply Finset.sum_le_sum
          intro H _
          refine (abs_sub _ _).trans ?_
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          apply le_of_eq
          apply Finset.sum_congr rfl
          intro G _
          exact abs_mul _ _
      _ = ∑ H ∈ EE K \ Tg, |r H| + ∑ G ∈ Tg, |r G| * ∑ H ∈ EE K \ Tg, |sw G H| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ H ∈ EE K \ Tg, |r H| + ∑ G ∈ Tg, |r G| * 4 := by
          gcongr with G hG
          exact h5 G hG
      _ = ∑ H ∈ EE K \ Tg, |r H| + 4 * ∑ G ∈ Tg, |r G| := by
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro G _
          ring

theorem sumSupp {α : Type} {s D : Finset α} (f : α → ℤ) (hD : D ⊆ s) (h : ∀ j ∈ s, j ∉ D → f j = 0) :
    ∑ j ∈ s, f j = ∑ j ∈ D, f j :=
  (Finset.sum_subset hD (fun j hj hn => h j hj hn)).symm

theorem vanish {K : ℕ} (z0 z1 z2 : Fin K) (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2)
    (r : Finset (Fin K) → ℤ) (hr : ∀ i, dg r i = 0)
    (v1 : ∀ H : Finset (Fin K), H.card = 2 → z0 ∉ H → z1 ∉ H → r H = 0)
    (v2 : ∀ H : Finset (Fin K), H.card = 2 → z1 ∈ H → z0 ∉ H → z2 ∉ H → r H = 0) :
    ∀ H : Finset (Fin K), H.card = 2 → r H = 0 := by
  have pc : ∀ x y : Fin K, x ≠ y → ({x, y} : Finset (Fin K)).card = 2 := fun x y h => Finset.card_pair h
  have s3 : ∀ c, c ≠ z0 → c ≠ z1 → c ≠ z2 → r {c, z0} = 0 := by
    intro c c0 c1 c2
    have h := hr c
    rw [dgEq, sumSupp _ (show {z0} ⊆ Finset.univ.erase c by simp [Ne.symm c0])] at h
    · simpa using h
    · intro j hj hn
      simp only [Finset.mem_singleton] at hn
      have hjc : j ≠ c := (Finset.mem_erase.mp hj).1
      by_cases hj1 : j = z1
      · subst hj1
        exact v2 _ (pc _ _ (Ne.symm hjc)) (by simp) (by simp [Ne.symm c0, h01]) (by simp [Ne.symm c2, h12, Ne.symm h12])
      · exact v1 _ (pc _ _ (Ne.symm hjc)) (by simp [Ne.symm c0, Ne.symm hn]) (by simp [Ne.symm c1, Ne.symm hj1])
  have e2 : r {z2, z0} + r {z2, z1} = 0 := by
    have h := hr z2
    rw [dgEq, sumSupp _ (show {z0, z1} ⊆ Finset.univ.erase z2 by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [h02, h12, Ne.symm h12])] at h
    · rwa [Finset.sum_pair h01] at h
    · intro j hj hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hjc : j ≠ z2 := (Finset.mem_erase.mp hj).1
      exact v1 _ (pc _ _ (Ne.symm hjc)) (by simp [h02, Ne.symm hn.1]) (by simp [h12, Ne.symm hn.2])
  have e1 : r {z1, z0} + r {z1, z2} = 0 := by
    have h := hr z1
    rw [dgEq, sumSupp _ (show {z0, z2} ⊆ Finset.univ.erase z1 by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [h01, Ne.symm h12, Ne.symm h12])] at h
    · rwa [Finset.sum_pair h02] at h
    · intro j hj hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hjc : j ≠ z1 := (Finset.mem_erase.mp hj).1
      exact v2 _ (pc _ _ (Ne.symm hjc)) (by simp) (by simp [h01, Ne.symm hn.1]) (by simp [h12, Ne.symm h12, Ne.symm hn.2])
  have e0 : r {z0, z1} + r {z0, z2} = 0 := by
    have h := hr z0
    rw [dgEq, sumSupp _ (show {z1, z2} ⊆ Finset.univ.erase z0 by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Ne.symm h01, Ne.symm h02])] at h
    · rwa [Finset.sum_pair h12] at h
    · intro j hj hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hjc : j ≠ z0 := (Finset.mem_erase.mp hj).1
      have := s3 j hjc hn.1 hn.2
      rwa [Finset.pair_comm] at this
  have c01 : ({z1, z0} : Finset (Fin K)) = {z0, z1} := Finset.pair_comm _ _
  have c02 : ({z2, z0} : Finset (Fin K)) = {z0, z2} := Finset.pair_comm _ _
  have c12 : ({z2, z1} : Finset (Fin K)) = {z1, z2} := Finset.pair_comm _ _
  rw [c01] at e1
  rw [c02, c12] at e2
  have r01 : r {z0, z1} = 0 := by linarith
  have r02 : r {z0, z2} = 0 := by linarith
  have r12 : r {z1, z2} = 0 := by linarith
  intro H hH
  by_cases a0 : z0 ∈ H
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hH
    have key : ∀ c, c ≠ z0 → r {z0, c} = 0 := by
      intro c hc
      by_cases d1 : c = z1
      · rw [d1]; exact r01
      · by_cases d2 : c = z2
        · rw [d2]; exact r02
        · rw [Finset.pair_comm]; exact s3 c hc d1 d2
    simp only [Finset.mem_insert, Finset.mem_singleton] at a0
    rcases a0 with rfl | rfl
    · exact key y (Ne.symm hxy)
    · rw [Finset.pair_comm]; exact key x hxy
  · by_cases a1 : z1 ∈ H
    · by_cases a2 : z2 ∈ H
      · rw [pairEq hH a1 a2 h12]; exact r12
      · exact v2 H hH a1 a0 a2
    · exact v1 H hH a0 a1

theorem latDeg0 {k K : ℕ} (hK : K = 2 * k + 1) (hk : 2 ≤ k) (r : Finset (Fin K) → ℤ)
    (hr : ∀ i, dg r i = 0) : Lat k K r (20 * ∑ H ∈ EE K, (r H).natAbs) := by
  let z0 : Fin K := ⟨0, by omega⟩
  let z1 : Fin K := ⟨1, by omega⟩
  let z2 : Fin K := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  have h02 : z0 ≠ z2 := by simp [z0, z2, Fin.ext_iff]
  have h12 : z1 ≠ z2 := by simp [z1, z2, Fin.ext_iff]
  let Tg1 := (EE K).filter (fun H => z0 ∉ H ∧ z1 ∉ H)
  let Tg2 := (EE K).filter (fun H => z1 ∈ H ∧ z0 ∉ H ∧ z2 ∉ H)
  have pk1 : ∀ G ∈ Tg1, ∃ p : Fin K × Fin K, p.1 ≠ p.2 ∧ G = {p.1, p.2} ∧ p.1 ≠ z0 ∧ p.1 ≠ z1 ∧
      p.2 ≠ z0 ∧ p.2 ≠ z1 := by
    intro G hG
    obtain ⟨hE, n0, n1⟩ := Finset.mem_filter.mp hG
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (memEE.mp hE)
    refine ⟨(x, y), hxy, rfl, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at n0 n1
  haveI : Nonempty (Fin K) := ⟨z0⟩
  choose! p1 hp1 using pk1
  have pk2 : ∀ G ∈ Tg2, ∃ c : Fin K, G = {c, z1} ∧ c ≠ z0 ∧ c ≠ z1 ∧ c ≠ z2 := by
    intro G hG
    obtain ⟨hE, n1, n0, n2⟩ := Finset.mem_filter.mp hG
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (memEE.mp hE)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n1 n0 n2
    rcases n1 with rfl | rfl
    · exact ⟨y, Finset.pair_comm _ _, Ne.symm n0.2, Ne.symm hxy, Ne.symm n2.2⟩
    · exact ⟨x, rfl, Ne.symm n0.1, hxy, Ne.symm n2.1⟩
  choose! c2 hc2 using pk2
  have sub1 : Tg1 ⊆ EE K := Finset.filter_subset _ _
  have sub2 : Tg2 ⊆ EE K := Finset.filter_subset _ _
  obtain ⟨r1, L1, d1, z1v, -, b1⟩ := elim (k := k) Tg1 ∅ sub1
    (fun G => swv (p1 G).1 (p1 G).2 z0 z1)
    (fun G hG => by
      obtain ⟨ne, -, a0, a1, b0, b1⟩ := hp1 G hG
      exact latSw hK hk _ _ _ _ ne a0 a1 b0 b1 h01)
    (fun G hG i => by
      obtain ⟨ne, -, a0, a1, b0, b1⟩ := hp1 G hG
      exact dgSwv _ _ _ _ ne a0 b1 h01 i)
    (fun G hG G' hG' => by
      obtain ⟨ne, e, a0, a1, b0, b1⟩ := hp1 G hG
      obtain ⟨hE', n0, n1⟩ := Finset.mem_filter.mp hG'
      unfold swv ch
      simp only [n0, n1, false_and, and_false, if_false, add_zero, sub_zero]
      by_cases h : (p1 G).1 ∈ G' ∧ (p1 G).2 ∈ G'
      · rw [if_pos h, if_pos (by rw [e]; exact pairEq (memEE.mp hE') h.1 h.2 ne)]
      · rw [if_neg h, if_neg]
        intro hGG
        apply h
        rw [hGG]
        have m1 : (p1 G).1 ∈ ({(p1 G).1, (p1 G).2} : Finset (Fin K)) := by simp
        have m2 : (p1 G).2 ∈ ({(p1 G).1, (p1 G).2} : Finset (Fin K)) := by simp
        rw [← e] at m1 m2
        exact ⟨m1, m2⟩)
    (fun G _ G' hG' => absurd hG' (Finset.notMem_empty _))
    (fun G hG => by
      obtain ⟨ne, -, a0, a1, b0, b1⟩ := hp1 G hG
      exact swBound _ _ _ _ ne a0 b1 h01 _ Finset.sdiff_subset)
    r
  obtain ⟨r2, L2, d2, z2v, z12, -⟩ := elim (k := k) Tg2 Tg1 sub2
    (fun G => swv (c2 G) z1 z0 z2)
    (fun G hG => by
      obtain ⟨-, a0, a1, a2⟩ := hc2 G hG
      exact latSw hK hk _ _ _ _ a1 a0 a2 (Ne.symm h01) h12 h02)
    (fun G hG i => by
      obtain ⟨-, a0, a1, a2⟩ := hc2 G hG
      exact dgSwv _ _ _ _ a1 a0 h12 h02 i)
    (fun G hG G' hG' => by
      obtain ⟨e, a0, a1, a2⟩ := hc2 G hG
      obtain ⟨hE', n1, n0, n2⟩ := Finset.mem_filter.mp hG'
      unfold swv ch
      simp only [n0, n2, n1, false_and, and_false, if_false, add_zero, sub_zero, and_true]
      by_cases h : c2 G ∈ G'
      · rw [if_pos h, if_pos (by rw [e]; exact pairEq (memEE.mp hE') h n1 a1)]
      · rw [if_neg h, if_neg]
        intro hGG
        apply h
        rw [hGG]
        have m1 : c2 G ∈ ({c2 G, z1} : Finset (Fin K)) := by simp
        rw [← e] at m1
        exact m1)
    (fun G hG G' hG' => by
      obtain ⟨-, n0, n1⟩ := Finset.mem_filter.mp hG'
      unfold swv ch
      simp [n0, n1])
    (fun G hG => by
      obtain ⟨-, a0, a1, a2⟩ := hc2 G hG
      exact swBound _ _ _ _ a1 a0 h12 h02 _ Finset.sdiff_subset)
    r1
  have zero : ∀ H : Finset (Fin K), H.card = 2 → r2 H = 0 := by
    refine vanish z0 z1 z2 h01 h02 h12 r2 (fun i => by rw [d2, d1, hr]) ?_ ?_
    · intro H hH n0 n1
      have hG : H ∈ Tg1 := Finset.mem_filter.mpr ⟨memEE.mpr hH, n0, n1⟩
      rw [z12 H hG, z1v H hG]
    · intro H hH a1 n0 n2
      exact z2v H (Finset.mem_filter.mpr ⟨memEE.mpr hH, a1, n0, n2⟩)
  have L := latAdd L1 L2
  refine latCongr L (fun H hH => by rw [zero H hH]; ring) ?_
  have t1 : Tg2 ⊆ EE K \ Tg1 := by
    intro H hH
    obtain ⟨hE, a1, -, -⟩ := Finset.mem_filter.mp hH
    refine Finset.mem_sdiff.mpr ⟨hE, fun h => ?_⟩
    exact (Finset.mem_filter.mp h).2.2 a1
  have q1 : ∑ H ∈ Tg2, |r1 H| ≤ ∑ H ∈ EE K \ Tg1, |r1 H| :=
    Finset.sum_le_sum_of_subset_of_nonneg t1 (fun _ _ _ => abs_nonneg _)
  have q2 : ∑ H ∈ EE K, |r H| = ∑ H ∈ EE K \ Tg1, |r H| + ∑ H ∈ Tg1, |r H| := (Finset.sum_sdiff sub1).symm
  have q4 : 0 ≤ ∑ H ∈ EE K \ Tg1, |r H| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  zify
  linarith

theorem degSum2 {K : ℕ} (y : Finset (Fin K) → ℤ) : ∑ i, dg y i = 2 * ∑ H ∈ EE K, y H := by
  unfold dg EE
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H hH
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    (Finset.mem_powersetCard.mp hH).2]
  simp

theorem indSum {K : ℕ} (S : Finset (Fin K)) : ∑ H ∈ EE K, |ind S H| = (Nat.choose S.card 2 : ℤ) := by
  have e : ∀ H ∈ EE K, |ind S H| = ind S H := by
    intro H _
    unfold ind
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e]
  unfold ind EE
  rw [Finset.sum_boole, pairSub, Finset.card_powersetCard]

theorem trBound {K : ℕ} (R : Finset (Fin K)) (v z : Fin K) (hv : v ∉ R) (hz : z ∉ R) :
    ∑ H ∈ EE K, |ind (insert v R) H - ind (insert z R) H| ≤ 2 * (R.card : ℤ) := by
  have pt : ∀ H ∈ EE K, |ind (insert v R) H - ind (insert z R) H| ≤
      (if v ∈ H ∧ H ⊆ insert v R then 1 else 0) + (if z ∈ H ∧ H ⊆ insert z R then 1 else 0) := by
    intro H _
    unfold ind
    by_cases h1 : H ⊆ insert v R <;> by_cases h2 : H ⊆ insert z R
    · simp [h1, h2]
      try (split_ifs <;> norm_num)
    · have : v ∈ H := by
        by_contra hn
        exact h2 (((Finset.subset_insert_iff_of_notMem hn).mp h1).trans (Finset.subset_insert _ _))
      simp [h1, h2, this]
      try (split_ifs <;> norm_num)
    · have : z ∈ H := by
        by_contra hn
        exact h1 (((Finset.subset_insert_iff_of_notMem hn).mp h2).trans (Finset.subset_insert _ _))
      simp [h1, h2, this]
      try (split_ifs <;> norm_num)
    · simp [h1, h2]
  have cnt : ∀ (w : Fin K), w ∉ R →
      ∑ H ∈ EE K, (if w ∈ H ∧ H ⊆ insert w R then (1 : ℤ) else 0) = R.card := by
    intro w hw
    rw [Finset.sum_boole]
    have e : (EE K).filter (fun H => w ∈ H ∧ H ⊆ insert w R) = ((insert w R).powersetCard 2).filter (fun H => w ∈ H) := by
      ext H
      unfold EE
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [e, pairCount _ w (Finset.mem_insert_self w R), Finset.card_insert_of_notMem hw]
    simp
  calc ∑ H ∈ EE K, |ind (insert v R) H - ind (insert z R) H|
      ≤ ∑ H ∈ EE K, ((if v ∈ H ∧ H ⊆ insert v R then 1 else 0) + (if z ∈ H ∧ H ⊆ insert z R then 1 else 0)) :=
        Finset.sum_le_sum pt
    _ = 2 * (R.card : ℤ) := by
        rw [Finset.sum_add_distrib, cnt v hv, cnt z hz]
        ring

theorem two_choose {k : ℕ} : 2 * Nat.choose k 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

theorem latMain {k K : ℕ} (hK : K = 2 * k + 1) (hk : 2 ≤ k) (y : Finset (Fin K) → ℕ)
    (hm : Nat.choose k 2 ∣ (EE K).sum y) (hd : ∀ i, k - 1 ∣ ((EE K).filter (fun H => i ∈ H)).sum y) :
    Lat k K (fun H => (y H : ℤ)) (400 * ((EE K).sum y + 1)) := by
  obtain ⟨M, hM⟩ := hm
  choose e he using hd
  have c2 := two_choose (k := k)
  have k1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have dgy : ∀ i, dg (fun H => (y H : ℤ)) i = ((k : ℤ) - 1) * e i := by
    intro i
    unfold dg
    have := congrArg (fun n : ℕ => (n : ℤ)) (he i)
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [k1] at this
    unfold EE at this
    exact this
  have hsum : ∑ i, (e i : ℤ) = k * M := by
    have h2 := degSum2 (fun H => (y H : ℤ))
    simp only [dgy] at h2
    rw [← Finset.mul_sum] at h2
    have h3 : ∑ H ∈ EE K, (y H : ℤ) = ((Nat.choose k 2 * M : ℕ) : ℤ) := by
      rw [← hM]; push_cast; rfl
    rw [h3] at h2
    have h4 : (2 * (Nat.choose k 2 : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
      rw [← k1]; exact_mod_cast c2
    have hne : (k : ℤ) - 1 ≠ 0 := by
      have : (2 : ℤ) ≤ k := by exact_mod_cast hk
      linarith
    apply mul_left_cancel₀ hne
    push_cast at h2
    linear_combination h2 + (M : ℤ) * h4
  let z0 : Fin K := ⟨0, by omega⟩
  obtain ⟨S0, -, hS0⟩ := Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset (Fin K)).card by
    rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hR : ∀ v : Fin K, ∃ R : Finset (Fin K), R ⊆ Finset.univ \ {z0, v} ∧ R.card = k - 1 := by
    intro v
    apply Finset.exists_subset_card_eq
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have : ({z0, v} : Finset (Fin K)).card ≤ 2 := Finset.card_le_two
    omega
  choose R hRs hRc using hR
  have nz : ∀ v, z0 ∉ R v := fun v h => by
    have := hRs v h
    simp at this
  have nv : ∀ v, v ∉ R v := fun v h => by
    have := hRs v h
    simp at this
  have cT : ∀ v, (insert v (R v)).card = k := fun v => by
    rw [Finset.card_insert_of_notMem (nv v), hRc v]; omega
  have cU : ∀ v, (insert z0 (R v)).card = k := fun v => by
    rw [Finset.card_insert_of_notMem (nz v), hRc v]; omega
  let t : Fin K → ℤ := fun v => (e v : ℤ) - M * (if v ∈ S0 then 1 else 0)
  let tr : Fin K → Finset (Fin K) → ℤ := fun v H => ind (insert v (R v)) H - ind (insert z0 (R v)) H
  let Pv : Finset (Fin K) → ℤ := fun H => (M : ℤ) * ind S0 H + ∑ v ∈ Finset.univ.erase z0, t v * tr v H
  have LP : Lat k K Pv ((M : ℤ).natAbs * 1 + ∑ v ∈ Finset.univ.erase z0, (t v).natAbs * (1 + 1)) :=
    latAdd (latSmul (latInd S0 hS0) M)
      (latSum (k := k) _ (fun v H => t v * tr v H) _ (fun v _ =>
        latSmul (latSub (latInd (k := k) _ (cT v)) (latInd (k := k) _ (cU v))) (t v)))
  let r : Finset (Fin K) → ℤ := fun H => (y H : ℤ) - Pv H
  have dtr : ∀ v, v ≠ z0 → ∀ i, dg (tr v) i = ((k : ℤ) - 1) * ((if i = v then 1 else 0) - (if i = z0 then 1 else 0)) := by
    intro v hv i
    show dg (fun H => ind (insert v (R v)) H - ind (insert z0 (R v)) H) i = _
    rw [dgSub, dgInd _ (cT v), dgInd _ (cU v)]
    simp only [Finset.mem_insert]
    by_cases hi : i ∈ R v
    · have a1 : i ≠ v := fun h => nv v (h ▸ hi)
      have a2 : i ≠ z0 := fun h => nz v (h ▸ hi)
      simp [hi, a1, a2]
    · by_cases a1 : i = v
      · subst a1
        simp [hi, hv]
      · by_cases a2 : i = z0
        · subst a2
          simp [hi, a1]
        · simp [hi, a1, a2]
  have dgr : ∀ i, dg r i = 0 := by
    intro i
    show dg (fun H => (y H : ℤ) - Pv H) i = 0
    rw [dgSub, dgy]
    show _ - dg (fun H => (M : ℤ) * ind S0 H + ∑ v ∈ Finset.univ.erase z0, (fun v H => t v * tr v H) v H) i = 0
    rw [dgAdd, dgSmul, dgSum, dgInd _ hS0]
    have hs : ∑ v ∈ Finset.univ.erase z0, dg (fun H => t v * tr v H) i =
        ∑ v ∈ Finset.univ.erase z0, t v * (((k : ℤ) - 1) * ((if i = v then 1 else 0) - (if i = z0 then 1 else 0))) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [dgSmul, dtr v (Finset.mem_erase.mp hv).1 i]
    rw [hs]
    have tot : ∑ v, t v = 0 := by
      simp only [t, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      rw [hsum, Finset.filter_mem_eq_inter, Finset.univ_inter, hS0]
      ring
    by_cases hi : i = z0
    · subst hi
      have : ∀ v ∈ Finset.univ.erase z0, t v * (((k : ℤ) - 1) * ((if z0 = v then 1 else 0) - (if z0 = z0 then 1 else 0))) =
          -(((k : ℤ) - 1) * t v) := by
        intro v hv
        have : z0 ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
        simp [this, Ne.symm this]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have h5 := Finset.add_sum_erase Finset.univ t (Finset.mem_univ z0)
      rw [tot] at h5
      have h6 : ∑ v ∈ Finset.univ.erase z0, t v = -t z0 := by linarith
      rw [h6]
      simp only [t]
      split_ifs <;> ring
    · have : ∀ v ∈ Finset.univ.erase z0, t v * (((k : ℤ) - 1) * ((if i = v then 1 else 0) - (if i = z0 then 1 else 0))) =
          if i = v then ((k : ℤ) - 1) * t v else 0 := by
        intro v hv
        have hv0 : v ≠ z0 := (Finset.mem_erase.mp hv).1
        by_cases h : i = v
        · subst h
          simp [hv0]
          ring
        · simp [h, hi]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
      simp only [t]
      split_ifs <;> ring
  have Lr := latDeg0 hK hk r dgr
  have ht : ∀ v, |t v| ≤ (e v : ℤ) + M * (if v ∈ S0 then 1 else 0) := by
    intro v
    have h0 : (0 : ℤ) ≤ e v := by positivity
    have h1 : (0 : ℤ) ≤ M * (if v ∈ S0 then 1 else 0) := by
      split_ifs <;> simp
    simp only [t]
    rw [abs_le]
    constructor <;> linarith
  have tb : ∑ v ∈ Finset.univ.erase z0, |t v| ≤ 2 * k * M := by
    calc ∑ v ∈ Finset.univ.erase z0, |t v| ≤ ∑ v, |t v| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ v, ((e v : ℤ) + M * (if v ∈ S0 then 1 else 0)) := Finset.sum_le_sum (fun v _ => ht v)
      _ = 2 * k * M := by
          rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.univ_inter, hS0]
          ring
  have massZ : ∑ H ∈ EE K, (y H : ℤ) = (Nat.choose k 2 : ℤ) * M := by
    rw [← Nat.cast_sum, hM]; push_cast; ring
  have l1 : ∑ H ∈ EE K, |r H| ≤ 10 * ((Nat.choose k 2 : ℤ) * M) := by
    have pt : ∀ H ∈ EE K, |r H| ≤ (y H : ℤ) + M * |ind S0 H| +
        ∑ v ∈ Finset.univ.erase z0, |t v| * |tr v H| := by
      intro H _
      simp only [r, Pv]
      have a1 := abs_sub ((y H : ℤ)) ((M : ℤ) * ind S0 H + ∑ v ∈ Finset.univ.erase z0, t v * tr v H)
      have a2 := abs_add_le ((M : ℤ) * ind S0 H) (∑ v ∈ Finset.univ.erase z0, t v * tr v H)
      have a3 := Finset.abs_sum_le_sum_abs (fun v => t v * tr v H) (Finset.univ.erase z0)
      have a4 : |(M : ℤ) * ind S0 H| = M * |ind S0 H| := by rw [abs_mul]; simp
      have a5 : ∑ v ∈ Finset.univ.erase z0, |t v * tr v H| = ∑ v ∈ Finset.univ.erase z0, |t v| * |tr v H| :=
        Finset.sum_congr rfl (fun v _ => abs_mul _ _)
      have a6 : |(y H : ℤ)| = y H := abs_of_nonneg (by positivity)
      linarith
    have s1 := Finset.sum_le_sum pt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, massZ, ← Finset.mul_sum, indSum, hS0,
      Finset.sum_comm] at s1
    have s2 : ∑ v ∈ Finset.univ.erase z0, ∑ H ∈ EE K, |t v| * |tr v H| ≤
        ∑ v ∈ Finset.univ.erase z0, |t v| * (2 * ((k : ℤ) - 1)) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := trBound (R v) v z0 (nv v) (nz v)
      rw [hRc v, k1] at this
      exact this
    rw [← Finset.sum_mul] at s2
    have h4 : (2 * (Nat.choose k 2 : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
      rw [← k1]; exact_mod_cast c2
    have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by
      have : (2 : ℤ) ≤ k := by exact_mod_cast hk
      linarith
    have s3 : (∑ v ∈ Finset.univ.erase z0, |t v|) * (2 * ((k : ℤ) - 1)) ≤ 2 * k * M * (2 * ((k : ℤ) - 1)) :=
      mul_le_mul_of_nonneg_right tb (by linarith)
    nlinarith
  refine latCongr (latAdd Lr LP) (fun H _ => by simp only [r]; ring) ?_
  have l1n : (∑ H ∈ EE K, (r H).natAbs : ℤ) ≤ 10 * ((Nat.choose k 2 : ℤ) * M) := by
    push_cast
    exact l1
  have hc1 : (1 : ℤ) ≤ Nat.choose k 2 := by
    have : 1 ≤ Nat.choose k 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have h4 : (2 * (Nat.choose k 2 : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
    rw [← k1]; exact_mod_cast c2
  have tbn : (∑ v ∈ Finset.univ.erase z0, (t v).natAbs : ℤ) ≤ 2 * k * M := by
    push_cast
    exact tb
  have hM0 : (0 : ℤ) ≤ M := by positivity
  have hkM : (k : ℤ) * M ≤ 2 * ((Nat.choose k 2 : ℤ) * M) := by
    have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have h6 : (0 : ℤ) ≤ k * (k - 2) * M := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM0
    have h5 : 2 * ((Nat.choose k 2 : ℤ) * M) = k * (k - 1) * M := by rw [← mul_assoc, h4]
    nlinarith [h5, h6]
  have hMC : (M : ℤ) ≤ (Nat.choose k 2 : ℤ) * M := by nlinarith
  have l1N : ∑ H ∈ EE K, (r H).natAbs ≤ 10 * (Nat.choose k 2 * M) := by exact_mod_cast l1n
  have tbN : ∑ v ∈ Finset.univ.erase z0, (t v).natAbs ≤ 2 * k * M := by exact_mod_cast tbn
  have hkMN : k * M ≤ 2 * (Nat.choose k 2 * M) := by exact_mod_cast hkM
  have hMCN : M ≤ Nat.choose k 2 * M := by exact_mod_cast hMC
  rw [hM, Int.natAbs_natCast, ← Finset.sum_mul]
  linarith

def dzDot {L : ℕ} (s u : Fin L → ZMod 2) : ZMod 2 := ∑ p, s p * u p

theorem dzLin {L : ℕ} (α β : ZMod 2) (w1 w2 u : Fin L → ZMod 2) :
    dzDot (fun p => α * w1 p + β * w2 p) u = α * dzDot w1 u + β * dzDot w2 u := by
  simp only [dzDot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem dzAddR {L : ℕ} (s w u : Fin L → ZMod 2) : dzDot (s + w) u = dzDot s u + dzDot w u := by
  simp only [dzDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dzSubR {L : ℕ} (s w u : Fin L → ZMod 2) : dzDot (s - w) u = dzDot s u - dzDot w u := by
  simp only [dzDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dzSingle {L : ℕ} (p : Fin L) (u : Fin L → ZMod 2) : dzDot (Pi.single p 1) u = u p := by
  simp [dzDot, Pi.single_apply]

theorem dzSpan {L : ℕ} (u v w1 w2 : Fin L → ZMod 2) (h1 : dzDot w1 u = 1) (h2 : dzDot w1 v = 0)
    (h3 : dzDot w2 v = 1) (a b : ZMod 2) : ∃ w, dzDot w u = a ∧ dzDot w v = b := by
  refine ⟨fun p => (a - b * dzDot w2 u) * w1 p + b * w2 p, ?_, ?_⟩
  · rw [dzLin, h1]; ring
  · rw [dzLin, h2, h3]; ring

theorem dzZ2 (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem dzWit {L : ℕ} (u v : Fin L → ZMod 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (a b : ZMod 2) :
    ∃ w, dzDot w u = a ∧ dzDot w v = b := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp huv
  rcases dzZ2 (u p) with h | h <;> rcases dzZ2 (v p) with h' | h'
  · exact absurd (h.trans h'.symm) hp
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp hu
    have hq1 : u q = 1 := (dzZ2 (u q)).resolve_left hq
    obtain ⟨w, hw1, hw2⟩ := dzSpan v u (Pi.single p 1) (Pi.single q 1)
      (by rw [dzSingle, h']) (by rw [dzSingle, h]) (by rw [dzSingle, hq1]) b a
    exact ⟨w, hw2, hw1⟩
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp hv
    have hq1 : v q = 1 := (dzZ2 (v q)).resolve_left hq
    exact dzSpan u v (Pi.single p 1) (Pi.single q 1)
      (by rw [dzSingle, h]) (by rw [dzSingle, h']) (by rw [dzSingle, hq1]) a b
  · exact absurd (h.trans h'.symm) hp

theorem dzClass {L : ℕ} (u v : Fin L → ZMod 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (a b : ZMod 2) :
    (Finset.univ.filter (fun s => dzDot s u = a ∧ dzDot s v = b)).card =
      (Finset.univ.filter (fun s => dzDot s u = 0 ∧ dzDot s v = 0)).card := by
  obtain ⟨w, hw1, hw2⟩ := dzWit u v hu hv huv a b
  symm
  apply Finset.card_nbij' (fun s => s + w) (fun s => s - w)
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    rw [dzAddR, dzAddR, hs.1, hs.2, hw1, hw2]
    simp
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    rw [dzSubR, dzSubR, hs.1, hs.2, hw1, hw2]
    simp
  · intro s _
    simp
  · intro s _
    simp

theorem dzCount {L : ℕ} (u v : Fin L → ZMod 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (a b : ZMod 2) :
    (Finset.univ.filter (fun s => dzDot s u = a ∧ dzDot s v = b)).card = 2 ^ L / 4 := by
  have htot : (Finset.univ : Finset (Fin L → ZMod 2)).card =
      ∑ c ∈ (Finset.univ : Finset (ZMod 2 × ZMod 2)),
        (Finset.univ.filter (fun s => (dzDot s u, dzDot s v) = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have hc : ∀ c : ZMod 2 × ZMod 2, (Finset.univ.filter (fun s => (dzDot s u, dzDot s v) = c)).card =
      (Finset.univ.filter (fun s => dzDot s u = 0 ∧ dzDot s v = 0)).card := by
    intro c
    rw [← dzClass u v hu hv huv c.1 c.2]
    congr 1
  rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin, smul_eq_mul] at htot
  rw [dzClass u v hu hv huv a b]
  omega

def dzLev (k : ℕ) (d : ZMod (2*k+1)) : ℕ := if d.val ≤ k then d.val else 2*k+1 - d.val

def dzSg (k : ℕ) (d : ZMod (2*k+1)) : ZMod 2 := if k < d.val then 1 else 0

theorem dzEnc (k : ℕ) (d : ZMod (2*k+1)) (hd : d ≠ 0) :
    1 ≤ dzLev k d ∧ dzLev k d ≤ k ∧
      d = (if dzSg k d = 1 then -((dzLev k d : ℕ) : ZMod (2*k+1)) else ((dzLev k d : ℕ) : ZMod (2*k+1))) := by
  have hv : d.val ≠ 0 := fun h => hd ((ZMod.val_eq_zero d).mp h)
  have hl := ZMod.val_lt d
  unfold dzLev dzSg
  by_cases h : d.val ≤ k
  · have hs : (if k < d.val then (1 : ZMod 2) else 0) = 0 := if_neg (by omega)
    rw [if_pos h, hs, if_neg zero_ne_one, ZMod.natCast_zmod_val]
    exact ⟨by omega, h, rfl⟩
  · have hs : (if k < d.val then (1 : ZMod 2) else 0) = 1 := if_pos (by omega)
    rw [if_neg h, hs, if_pos rfl, Nat.cast_sub hl.le, ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    exact ⟨by omega, by omega, by ring⟩

theorem dzDec1 (k t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ k) :
    dzLev k (t : ZMod (2*k+1)) = t ∧ dzSg k (t : ZMod (2*k+1)) = 0 := by
  have hv : (t : ZMod (2*k+1)).val = t := by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  unfold dzLev dzSg
  rw [hv, if_pos h2, if_neg (by omega)]
  exact ⟨rfl, rfl⟩

theorem dzDec2 (k t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ k) :
    dzLev k (-(t : ZMod (2*k+1))) = t ∧ dzSg k (-(t : ZMod (2*k+1))) = 1 := by
  have hv : (t : ZMod (2*k+1)).val = t := by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have hne : (t : ZMod (2*k+1)) ≠ 0 := fun h => by
    rw [h, ZMod.val_zero] at hv; omega
  have hv2 : (-(t : ZMod (2*k+1))).val = 2*k+1 - t := by
    rw [ZMod.neg_val, if_neg hne, hv]
  unfold dzLev dzSg
  rw [hv2, if_neg (by omega), if_pos (by omega)]
  exact ⟨by omega, rfl⟩

theorem dzNe (k t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ k) : (t : ZMod (2*k+1)) ≠ 0 := by
  intro h
  have hv : (t : ZMod (2*k+1)).val = t := by
    rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  rw [h, ZMod.val_zero] at hv; omega

theorem dzTwo (k : ℕ) (z : ZMod (2*k+1)) : ((k : ZMod (2*k+1)) + 1) * (2 * z) = z := by
  have h : ((2*k+1 : ℕ) : ZMod (2*k+1)) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination z * h

theorem dzSame (k : ℕ) (x y r : ZMod (2*k+1)) (hxy : x ≠ y) (hx : x ≠ r) (hy : y ≠ r) :
    dzLev k (x - r) = dzLev k (y - r) ↔ r = ((k : ZMod (2*k+1)) + 1) * (x + y) := by
  have hd : x - r ≠ 0 := sub_ne_zero.mpr hx
  have he : y - r ≠ 0 := sub_ne_zero.mpr hy
  obtain ⟨a1, a2, a3⟩ := dzEnc k (x - r) hd
  obtain ⟨b1, b2, b3⟩ := dzEnc k (y - r) he
  constructor
  · intro hl
    rw [← hl] at b3
    have hs : x - r + (y - r) = 0 := by
      rcases dzZ2 (dzSg k (x - r)) with h | h <;> rcases dzZ2 (dzSg k (y - r)) with h' | h'
      · rw [h, if_neg zero_ne_one] at a3
        rw [h', if_neg zero_ne_one] at b3
        exact absurd (sub_left_injective (a3.trans b3.symm)) hxy
      · rw [h, if_neg zero_ne_one] at a3
        rw [h', if_pos rfl] at b3
        rw [a3, b3]; ring
      · rw [h, if_pos rfl] at a3
        rw [h', if_neg zero_ne_one] at b3
        rw [a3, b3]; ring
      · rw [h, if_pos rfl] at a3
        rw [h', if_pos rfl] at b3
        exact absurd (sub_left_injective (a3.trans b3.symm)) hxy
    have : x + y = 2 * r := by linear_combination hs
    rw [this, dzTwo]
  · intro hr
    have h2 : 2 * r = x + y := by
      have := dzTwo k (x + y)
      rw [hr]
      linear_combination this
    have hyr : y - r = -(x - r) := by linear_combination -h2
    rw [hyr]
    rcases dzZ2 (dzSg k (x - r)) with h | h
    · rw [h, if_neg zero_ne_one] at a3
      rw [a3, (dzDec2 k _ a1 a2).1, ← a3]
    · rw [h, if_pos rfl] at a3
      rw [a3, neg_neg, (dzDec1 k _ a1 a2).1, ← a3]

def dzB (k L : ℕ) (φ : ℕ → (Fin L → ZMod 2)) (r : ZMod (2*k+1)) (s : Fin L → ZMod 2) :
    Finset (ZMod (2*k+1)) :=
  Finset.univ.filter (fun x => x ≠ r ∧ dzDot s (φ (dzLev k (x - r))) = dzSg k (x - r))

theorem dzCard (k L : ℕ) (φ : ℕ → (Fin L → ZMod 2)) (r : ZMod (2*k+1)) (s : Fin L → ZMod 2) :
    (dzB k L φ r s).card = k := by
  have hI : (Finset.Icc 1 k).card = k := by simp
  refine Eq.trans ?_ hI
  apply Finset.card_nbij' (fun x => dzLev k (x - r))
    (fun t => r + (if dzDot s (φ t) = 1 then -((t : ℕ) : ZMod (2*k+1)) else ((t : ℕ) : ZMod (2*k+1))))
  · intro x hx
    simp only [dzB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    obtain ⟨a1, a2, -⟩ := dzEnc k (x - r) (sub_ne_zero.mpr hx.1)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨a1, a2⟩
  · intro t ht
    simp only [Finset.coe_Icc, Set.mem_Icc] at ht
    simp only [dzB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, add_sub_cancel_left]
    rcases dzZ2 (dzDot s (φ t)) with h | h
    · rw [h, if_neg zero_ne_one, (dzDec1 k t ht.1 ht.2).1, (dzDec1 k t ht.1 ht.2).2, h]
      refine ⟨fun e => dzNe k t ht.1 ht.2 ?_, rfl⟩
      linear_combination e
    · rw [h, if_pos rfl, (dzDec2 k t ht.1 ht.2).1, (dzDec2 k t ht.1 ht.2).2, h]
      refine ⟨fun e => dzNe k t ht.1 ht.2 ?_, rfl⟩
      linear_combination -e
  · intro x hx
    simp only [dzB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    obtain ⟨-, -, a3⟩ := dzEnc k (x - r) (sub_ne_zero.mpr hx.1)
    simp only
    rw [hx.2, ← a3]
    ring
  · intro t ht
    simp only [Finset.coe_Icc, Set.mem_Icc] at ht
    simp only [add_sub_cancel_left]
    split_ifs
    · exact (dzDec2 k t ht.1 ht.2).1
    · exact (dzDec1 k t ht.1 ht.2).1

theorem dzC2 (k : ℕ) (x y : ZMod (2*k+1)) : 2 * (((k : ZMod (2*k+1)) + 1) * (x + y)) = x + y := by
  have := dzTwo k (x + y)
  linear_combination this

theorem dzMem (k L : ℕ) (φ : ℕ → (Fin L → ZMod 2)) (r x : ZMod (2*k+1)) (s : Fin L → ZMod 2) :
    x ∈ dzB k L φ r s ↔ x ≠ r ∧ dzDot s (φ (dzLev k (x - r))) = dzSg k (x - r) := by
  simp [dzB]

theorem dzPer (k L : ℕ) (φ : ℕ → (Fin L → ZMod 2))
    (hφ0 : ∀ t, 1 ≤ t → t ≤ k → φ t ≠ 0)
    (hφi : ∀ t t', 1 ≤ t → t ≤ k → 1 ≤ t' → t' ≤ k → φ t = φ t' → t = t')
    (x y : ZMod (2*k+1)) (hxy : x ≠ y) (r : ZMod (2*k+1)) :
    (∑ s : Fin L → ZMod 2, if x ∈ dzB k L φ r s ∧ y ∈ dzB k L φ r s then 1 else 0) =
      if r ≠ x ∧ r ≠ y ∧ r ≠ ((k : ZMod (2*k+1)) + 1) * (x + y) then 2 ^ L / 4 else 0 := by
  rw [← Finset.card_filter]
  split_ifs with hr
  · obtain ⟨h1, h2, h3⟩ := hr
    have hl : dzLev k (x - r) ≠ dzLev k (y - r) :=
      fun e => h3 ((dzSame k x y r hxy (Ne.symm h1) (Ne.symm h2)).mp e)
    obtain ⟨a1, a2, -⟩ := dzEnc k (x - r) (sub_ne_zero.mpr (Ne.symm h1))
    obtain ⟨b1, b2, -⟩ := dzEnc k (y - r) (sub_ne_zero.mpr (Ne.symm h2))
    rw [← dzCount (φ (dzLev k (x - r))) (φ (dzLev k (y - r))) (hφ0 _ a1 a2) (hφ0 _ b1 b2)
      (fun e => hl (hφi _ _ a1 a2 b1 b2 e)) (dzSg k (x - r)) (dzSg k (y - r))]
    congr 1
    apply Finset.filter_congr
    intro s _
    rw [dzMem, dzMem]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨Ne.symm h1, h.1⟩, ⟨Ne.symm h2, h.2⟩⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    rw [dzMem, dzMem] at hs
    obtain ⟨⟨hx, ex⟩, ⟨hy, ey⟩⟩ := hs
    have hc : r = ((k : ZMod (2*k+1)) + 1) * (x + y) := by
      by_contra hc
      exact hr ⟨Ne.symm hx, Ne.symm hy, hc⟩
    have hl := (dzSame k x y r hxy hx hy).mpr hc
    obtain ⟨-, -, a3⟩ := dzEnc k (x - r) (sub_ne_zero.mpr hx)
    obtain ⟨-, -, b3⟩ := dzEnc k (y - r) (sub_ne_zero.mpr hy)
    rw [hl] at ex a3
    rw [← ex] at a3
    rw [← ey] at b3
    exact hxy (sub_left_injective (a3.trans b3.symm))

theorem dzPair (k L : ℕ) (hk : 2 ≤ k) (φ : ℕ → (Fin L → ZMod 2))
    (hφ0 : ∀ t, 1 ≤ t → t ≤ k → φ t ≠ 0)
    (hφi : ∀ t t', 1 ≤ t → t ≤ k → 1 ≤ t' → t' ≤ k → φ t = φ t' → t = t')
    (x y : ZMod (2*k+1)) (hxy : x ≠ y) :
    (Finset.univ.filter (fun q : ZMod (2*k+1) × (Fin L → ZMod 2) =>
      x ∈ dzB k L φ q.1 q.2 ∧ y ∈ dzB k L φ q.1 q.2)).card = (2*k+1-3) * (2^L/4) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only
  rw [Finset.sum_congr rfl (fun r _ => dzPer k L φ hφ0 hφi x y hxy r), Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, add_zero]
  congr 1
  set c := ((k : ZMod (2*k+1)) + 1) * (x + y) with hcdef
  have hc2 := dzC2 k x y
  rw [← hcdef] at hc2
  have hcx : x ≠ c := by
    intro e
    rw [← e] at hc2
    exact hxy (by linear_combination hc2)
  have hcy : y ≠ c := by
    intro e
    rw [← e] at hc2
    exact hxy (by linear_combination -hc2)
  have hf : Finset.univ.filter (fun r : ZMod (2*k+1) => r ≠ x ∧ r ≠ y ∧ r ≠ c) =
      Finset.univ \ {x, y, c} := by
    ext r
    simp
  rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
    Finset.card_insert_of_notMem (by simp [hxy, hcx]), Finset.card_insert_of_notMem (by simp [hcy]),
    Finset.card_singleton]

theorem design (k : ℕ) (hk : 2 ≤ k) : ∃ (N : ℕ) (G : Fin N → Finset (Fin (2*k+1))),
    N ≤ (2*k+1) * (2*k) ∧ 0 < N ∧ (∀ j, (G j).card = k) ∧
    ∀ H : Finset (Fin (2*k+1)), H.card = 2 →
      (Finset.univ.filter (fun j => H ⊆ G j)).card = (2*k+1-3)*(2^(Nat.log2 k+1)/4) := by
  have hkL : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
  have hL2 : 2 ^ Nat.log2 k ≤ k := Nat.log2_self_le (by omega)
  obtain ⟨ψ⟩ : Nonempty (Fin (k+1) ↪ (Fin (Nat.log2 k + 1) → ZMod 2)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]; omega)
  let ψ' : ℕ → (Fin (Nat.log2 k + 1) → ZMod 2) := fun t => if h : t < k + 1 then ψ ⟨t, h⟩ else 0
  let φ : ℕ → (Fin (Nat.log2 k + 1) → ZMod 2) := fun t => ψ' t - ψ' 0
  have hψ : ∀ t t', t ≤ k → t' ≤ k → ψ' t = ψ' t' → t = t' := by
    intro t t' ht ht' e
    simp only [ψ', dif_pos (show t < k + 1 by omega), dif_pos (show t' < k + 1 by omega)] at e
    have := ψ.injective e
    simpa using this
  have hφ0 : ∀ t, 1 ≤ t → t ≤ k → φ t ≠ 0 := by
    intro t h1 h2 e
    have := hψ t 0 h2 (by omega) (sub_eq_zero.mp e)
    omega
  have hφi : ∀ t t', 1 ≤ t → t ≤ k → 1 ≤ t' → t' ≤ k → φ t = φ t' → t = t' := by
    intro t t' _ h2 _ h4 e
    exact hψ t t' h2 h4 (sub_left_injective e)
  let Q := ZMod (2*k+1) × (Fin (Nat.log2 k + 1) → ZMod 2)
  let e := Fintype.equivFin Q
  let g : Fin (2*k+1) ≃ ZMod (2*k+1) := (ZMod.finEquiv (2*k+1)).toEquiv
  have hN : Fintype.card Q = (2*k+1) * 2 ^ (Nat.log2 k + 1) := by
    simp only [Q, Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  refine ⟨Fintype.card Q, fun j => (dzB k (Nat.log2 k + 1) φ (e.symm j).1 (e.symm j).2).map g.symm.toEmbedding,
    ?_, ?_, ?_, ?_⟩
  · rw [hN, pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [hN]
    positivity
  · intro j
    rw [Finset.card_map, dzCard]
  · intro H hH
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hH
    rw [← dzPair k (Nat.log2 k + 1) hk φ hφ0 hφi (g a) (g b) (fun h => hab (g.injective h))]
    apply Finset.card_equiv e.symm
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.mem_map_equiv, Equiv.symm_symm]

theorem subMap {K : ℕ} (σ : Equiv.Perm (Fin K)) (A H : Finset (Fin K)) :
    H ⊆ A.map σ.toEmbedding ↔ H.map σ.symm.toEmbedding ⊆ A := by
  constructor
  · intro h y hy
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hy
    have := h hy
    rw [Finset.mem_map_equiv] at this
    simpa using this
  · intro h x hx
    rw [Finset.mem_map_equiv]
    apply h
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
    simpa using hx

theorem permTo {K : ℕ} (S0 S : Finset (Fin K)) (h : S0.card = S.card) :
    ∃ σ : Equiv.Perm (Fin K), S0.map σ.toEmbedding = S := by
  have e1 : {x // x ∈ S0} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [h])
  have e2 : {x // ¬ x ∈ S0} ≃ {x // ¬ x ∈ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [h])
  refine ⟨Equiv.subtypeCongr e1 e2, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    simp only [Equiv.toEmbedding_apply]
    have key : (Equiv.subtypeCongr e1 e2) a = e1 ⟨a, ha⟩ := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos ha]
    rw [key]
    exact (e1 ⟨a, ha⟩).property
  · rw [Finset.card_map, h]

theorem betaPos {k : ℕ} (hk : 2 ≤ k) : 1 ≤ (2*k+1-3)*(2^(Nat.log2 k+1)/4) := by
  have hkL : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
  have h4 : 1 ≤ 2^(Nat.log2 k+1)/4 := by
    rcases h : Nat.log2 k with _ | m
    · rw [h] at hkL
      simp at hkL
      omega
    · rw [show m + 1 + 1 = m + 2 by ring, pow_add]
      norm_num
      exact Nat.one_le_two_pow
  have : 1 ≤ 2*k+1-3 := by omega
  nlinarith

theorem designFam (k : ℕ) (hk : 2 ≤ k) : ∃ ND : ℕ, ND ≤ (2*k+1) * (2*k) ∧
    ∀ S : Finset (Fin (2*k+1)), S.card = k →
      FamB k (2*k+1) (fun H => (2*k+1-3)*(2^(Nat.log2 k+1)/4) - if H ⊆ S then 1 else 0) ND := by
  obtain ⟨N, G, hN, hpos, hG, hc⟩ := design k hk
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  refine ⟨N', by omega, fun S hS => ?_⟩
  obtain ⟨σ, hσ⟩ := permTo (G 0) S ((hG 0).trans hS.symm)
  refine ⟨N', le_refl _, fun j => (G j.succ).map σ.toEmbedding, fun j => by rw [Finset.card_map, hG], ?_⟩
  intro H hH
  have hH' : (H.map σ.symm.toEmbedding).card = 2 := by rw [Finset.card_map, hH]
  have c := hc _ hH'
  rw [Finset.card_filter, Fin.sum_univ_succ] at c
  have hs : (H ⊆ S) ↔ (H.map σ.symm.toEmbedding ⊆ G 0) := by rw [← hσ, subMap]
  simp only [subMap, hs]
  omega

theorem chooseK {k : ℕ} : Nat.choose (2*k+1) 2 = (2*k+1) * k := by
  rw [Nat.choose_two_right]
  rw [show (2*k+1) * (2*k+1-1) = 2 * ((2*k+1) * k) by
    rw [show 2*k+1-1 = 2*k by omega]; ring]
  omega

theorem degConst {K : ℕ} (i : Fin K) : (((EE K).filter (fun H => i ∈ H))).card = K - 1 := by
  unfold EE
  rw [pairCount _ i (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

theorem famT {P k K N : ℕ} {c : Finset (Fin K) → ℕ} (h : Fam k K c N) (hN : N < P) :
    ∃ (T : Finset (Fin P)) (F : Fin P → Finset (Fin K)) (z : Fin P), T.card = N ∧ z ∉ T ∧
      (∀ j ∈ T, (F j).card = k) ∧ (∀ j : Fin P, j ∉ T → F j = ∅) ∧
      ∀ H : Finset (Fin K), H.card = 2 → (T.filter (fun j => H ⊆ F j)).card = c H := by
  obtain ⟨G, hG, hc⟩ := h
  refine ⟨Finset.univ.map (Fin.castLEEmb hN.le), fun j => if h : j.val < N then G ⟨j.val, h⟩ else ∅,
    ⟨N, hN⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro hz
    obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hz
    have := congrArg Fin.val hi
    simp only [Fin.castLEEmb_apply, Fin.val_castLE] at this
    exact absurd i.isLt (by omega)
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, i.isLt, dite_true]
    exact hG _
  · intro j hj
    have : ¬ j.val < N := by
      intro hl
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, hl⟩, Finset.mem_univ _, by ext; simp⟩)
    simp only [this, dif_neg, not_false_eq_true]
  · intro H hH
    rw [← hc H hH, Finset.card_filter, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, i.isLt, dite_true]

theorem realG (k : ℕ) (hk : 2 ≤ k) (y : Finset (Fin (2*k+1)) → ℕ)
    (h1 : Nat.choose k 2 ∣ (EE (2*k+1)).sum y)
    (h2 : ∀ i : Fin (2*k+1), k - 1 ∣ ((EE (2*k+1)).filter (fun H => i ∈ H)).sum y) :
    ∃ z N : ℕ, N ≤ 400 * ((EE (2*k+1)).sum y + 1) * ((2*k+1)^2) ∧
      Fam k (2*k+1) (fun H => y H + z * ((2*k+1-3)*(2^(Nat.log2 k+1)/4))) N := by
  set beta := (2*k+1-3)*(2^(Nat.log2 k+1)/4) with hbeta
  have L := latMain (K := 2*k+1) rfl hk y h1 h2
  obtain ⟨ND, hND, hD⟩ := designFam k hk
  obtain ⟨a, ha, hab, hav⟩ := L
  obtain ⟨N, hN, f⟩ := realize beta ND (betaPos hk) hD a ha
  refine ⟨∑ S, (-a S).toNat, N, ?_, famCongr f (fun H hH => ?_)⟩
  · have m1 : (∑ S, (a S).natAbs) * (ND + 1) ≤ 400 * ((EE (2*k+1)).sum y + 1) * ((2*k+1)^2) := by
      apply Nat.mul_le_mul hab
      nlinarith
    exact hN.trans m1
  · have e := hav H hH
    unfold ind at e
    rw [e, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]

abbrev Ed (v : ℕ) := {e : Finset (Fin v) // e.card = 2}

noncomputable def eLo {v : ℕ} (e : Ed v) : Fin v := Classical.choose (Finset.card_eq_two.mp e.prop)

noncomputable def eHi {v : ℕ} (e : Ed v) : Fin v :=
  Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp e.prop))

theorem eSpec {v : ℕ} (e : Ed v) : eLo e ≠ eHi e ∧ e.val = {eLo e, eHi e} :=
  Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp e.prop))

abbrev Vx (v h p D : ℕ) := (Fin h × Fin v) ⊕ ((Fin v × Option (Fin h)) ⊕ ((Ed v × Bool × Bool) ⊕ (Fin p ⊕ Fin D)))

abbrev Gp (v h p : ℕ) := Fin h ⊕ (Fin v ⊕ (Ed v ⊕ Fin p))

def cf {v h p D : ℕ} : Vx v h p D → Vx v h p D → Prop
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), _ => True
  | Sum.inl (t, i), Sum.inl (t', i') => (t = t' ∧ i ≠ i') ∨ (t < t' ∧ i' ≤ i)
  | Sum.inr (Sum.inl (i, o)), Sum.inr (Sum.inl (i', o')) => i = i' ∧ o ≠ o'
  | Sum.inr (Sum.inl (i, some t)), Sum.inl (t', i') => t = t' ∧ i' ≠ i
  | Sum.inr (Sum.inl (i, none)), Sum.inl (_, i') => i' = i
  | Sum.inr (Sum.inr (Sum.inl (e, a, b))), Sum.inr (Sum.inr (Sum.inl (e', a', b'))) =>
      e = e' ∧ (a ≠ a' ∨ b ≠ b')
  | Sum.inr (Sum.inr (Sum.inl (e, a, b))), Sum.inr (Sum.inl (i, o)) =>
      (i = eLo e ∧ a ≠ o.isSome) ∨ (i = eHi e ∧ b ≠ o.isSome)
  | _, _ => False

def grp {v h p D : ℕ} : Vx v h p D → Option (Gp v h p)
  | Sum.inl (t, _) => some (Sum.inl t)
  | Sum.inr (Sum.inl (i, _)) => some (Sum.inr (Sum.inl i))
  | Sum.inr (Sum.inr (Sum.inl (e, _, _))) => some (Sum.inr (Sum.inr (Sum.inl e)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => some (Sum.inr (Sum.inr (Sum.inr j)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => none

abbrev Ch (v h : ℕ) := {S : Finset (Fin v) // S.card = h}

noncomputable def sig {v h : ℕ} (S : Ch v h) : Fin h → Fin v := S.val.orderEmbOfFin S.prop

noncomputable def rk {v h : ℕ} (S : Ch v h) (i : Fin v) : Option (Fin h) :=
  if hi : i ∈ S.val then some ((S.val.orderIsoOfFin S.prop).symm ⟨i, hi⟩) else none

noncomputable def gsel {v h p D : ℕ} (S : Ch v h) : Gp v h p → Vx v h p D
  | Sum.inl t => Sum.inl (t, sig S t)
  | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (i, rk S i))
  | Sum.inr (Sum.inr (Sum.inl e)) =>
      Sum.inr (Sum.inr (Sum.inl (e, decide (eLo e ∈ S.val), decide (eHi e ∈ S.val))))
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))

noncomputable def encV {v h p D : ℕ} (S : Ch v h) : Finset (Vx v h p D) := Finset.univ.image (gsel S)

theorem sigMono {v h : ℕ} (S : Ch v h) : StrictMono (sig S) := (S.val.orderEmbOfFin S.prop).strictMono

theorem sigMem {v h : ℕ} (S : Ch v h) (t : Fin h) : sig S t ∈ S.val := Finset.orderEmbOfFin_mem _ _ _

theorem rkSome {v h : ℕ} (S : Ch v h) (i : Fin v) (t : Fin h) : rk S i = some t ↔ sig S t = i := by
  unfold rk
  split_ifs with hi
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have := Finset.coe_orderIsoOfFin_apply S.val S.prop ((S.val.orderIsoOfFin S.prop).symm ⟨i, hi⟩)
      rw [OrderIso.apply_symm_apply] at this
      exact this.symm
    · intro e
      rw [OrderIso.symm_apply_eq]
      apply Subtype.ext
      rw [Finset.coe_orderIsoOfFin_apply]
      exact e.symm
  · simp only [reduceCtorEq, false_iff]
    intro e
    exact hi (e ▸ sigMem S t)

theorem rkNone {v h : ℕ} (S : Ch v h) (i : Fin v) : rk S i = none ↔ i ∉ S.val := by
  unfold rk
  split_ifs with hi <;> simp [hi]

theorem rkIs {v h : ℕ} (S : Ch v h) (i : Fin v) : (rk S i).isSome = decide (i ∈ S.val) := by
  unfold rk
  split_ifs with hi <;> simp [hi]

theorem grpSel {v h p D : ℕ} (S : Ch v h) (g : Gp v h p) : grp (gsel (D := D) S g) = some g := by
  rcases g with t | i | e | j <;> rfl

theorem selInj {v h p D : ℕ} (S : Ch v h) : Function.Injective (gsel (p := p) (D := D) S) := by
  intro g g' e
  have := congrArg grp e
  rw [grpSel, grpSel] at this
  exact Option.some_injective _ this

theorem encCard {v h p D : ℕ} (S : Ch v h) : (encV (p := p) (D := D) S).card = Fintype.card (Gp v h p) := by
  unfold encV
  rw [Finset.card_image_of_injective _ (selInj S), Finset.card_univ]

theorem selIndep {v h p D : ℕ} (S : Ch v h) (g g' : Gp v h p) :
    gsel (D := D) S g ≠ gsel S g' → ¬ cf (gsel (D := D) S g) (gsel S g') := by
  intro hne hc
  rcases g with t | i | e | j <;> rcases g' with t' | i' | e' | j' <;>
    simp only [gsel, cf, reduceCtorEq] at hc hne
  · rcases hc with ⟨rfl, h1⟩ | ⟨h1, h2⟩
    · exact h1 rfl
    · exact absurd (sigMono S h1) (not_lt.mpr h2)
  · cases hr : rk S i with
    | none =>
        rw [hr] at hc
        simp only [cf] at hc
        exact (rkNone S i).mp hr (hc ▸ sigMem S t')
    | some t =>
        rw [hr] at hc
        simp only [cf] at hc
        exact hc.2 ((rkSome S i t).mp hr ▸ hc.1 ▸ rfl)
  · exact hne (by rw [hc.1])
  · rcases hc with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact h1 (by rw [rkIs])
    · exact h1 (by rw [rkIs])
  · exact hne (by rw [hc.1])

theorem selMem {v h p D : ℕ} (S : Ch v h) (x : Vx v h p D) : x ∈ encV S ↔ ∃ g, gsel S g = x := by
  unfold encV
  simp

theorem deadCf {v h p D : ℕ} (x y : Vx v h p D) (hx : grp x = none) : cf x y := by
  rcases x with ⟨t, i⟩ | ⟨i, o⟩ | ⟨e, a, b⟩ | j | d <;> simp only [grp, reduceCtorEq] at hx
  rcases y with ⟨t, i⟩ | ⟨i, o⟩ | ⟨e, a, b⟩ | j | d' <;> trivial

theorem sameCf {v h p D : ℕ} (x y : Vx v h p D) (he : grp x = grp y) (hne : x ≠ y) : cf x y := by
  rcases x with ⟨t, i⟩ | ⟨i, o⟩ | ⟨e, a, b⟩ | j | d <;>
    rcases y with ⟨t', i'⟩ | ⟨i', o'⟩ | ⟨e', a', b'⟩ | j' | d' <;>
    simp only [grp, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq] at he
  · subst he
    left
    exact ⟨rfl, fun h => hne (by rw [h])⟩
  · subst he
    refine ⟨rfl, fun h => hne (by rw [h])⟩
  · subst he
    refine ⟨rfl, ?_⟩
    by_contra hc
    push_neg at hc
    exact hne (by rw [hc.1, hc.2])
  · subst he
    exact absurd rfl hne
  · trivial

theorem graphChar {v h p D : ℕ} (hk : 2 ≤ Fintype.card (Gp v h p)) (Bv : Finset (Vx v h p D)) :
    (Bv.card = Fintype.card (Gp v h p) ∧ ∀ x ∈ Bv, ∀ y ∈ Bv, x ≠ y → ¬ cf x y) ↔
      ∃ S : Ch v h, encV S = Bv := by
  constructor
  · rintro ⟨hc, hi⟩
    have nodead : ∀ x ∈ Bv, grp x ≠ none := by
      intro x hx hn
      have sub : Bv ⊆ {x} := by
        intro y hy
        by_contra hne
        rw [Finset.mem_singleton] at hne
        exact hi x hx y hy (Ne.symm hne) (deadCf x y hn)
      have := Finset.card_le_card sub
      rw [Finset.card_singleton] at this
      omega
    have sameg : ∀ x ∈ Bv, ∀ y ∈ Bv, grp x = grp y → x = y := by
      intro x hx y hy he
      by_contra hne
      exact hi x hx y hy hne (sameCf x y he hne)
    have allg : ∀ g, ∃ x ∈ Bv, grp x = some g := by
      have inj : Set.InjOn grp (Bv : Set (Vx v h p D)) := fun x hx y hy e => sameg x hx y hy e
      have c1 : (Bv.image grp).card = Fintype.card (Gp v h p) := by
        rw [Finset.card_image_of_injOn inj, hc]
      have sub : Bv.image grp ⊆ Finset.univ.map ⟨some, Option.some_injective _⟩ := by
        intro o ho
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
        cases hg : grp x with
        | none => exact absurd hg (nodead x hx)
        | some g => simp
      have eq := Finset.eq_of_subset_of_card_le sub (by rw [c1, Finset.card_map, Finset.card_univ])
      intro g
      have : some g ∈ Bv.image grp := by rw [eq]; simp
      simpa using this
    have slot : ∀ t : Fin h, ∃ i, (Sum.inl (t, i) : Vx v h p D) ∈ Bv := by
      intro t
      obtain ⟨x, hx, hg⟩ := allg (Sum.inl t)
      rcases x with ⟨t', i⟩ | ⟨i, o⟩ | ⟨e, a, b⟩ | j | d <;>
        simp only [grp, reduceCtorEq, Option.some.injEq, Sum.inl.injEq] at hg
      exact ⟨i, hg ▸ hx⟩
    choose σ hσ using slot
    have mono : StrictMono σ := by
      intro t t' htt'
      by_contra hle
      push_neg at hle
      apply hi _ (hσ t) _ (hσ t') (by simp [htt'.ne])
      exact Or.inr ⟨htt', hle⟩
    have hS0 : (Finset.univ.image σ).card = h := by
      rw [Finset.card_image_of_injective _ mono.injective, Finset.card_univ, Fintype.card_fin]
    let S : Ch v h := ⟨Finset.univ.image σ, hS0⟩
    have hsig : ∀ t, sig S t = σ t := by
      intro t
      have := Finset.orderEmbOfFin_unique hS0 (f := σ) (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) mono
      exact (congrFun this t).symm
    have elem : ∀ i o, (Sum.inr (Sum.inl (i, o)) : Vx v h p D) ∈ Bv → o = rk S i := by
      intro i o hx
      cases o with
      | some t =>
          have hc2 := hi _ hx _ (hσ t) (by simp)
          simp only [cf, true_and, not_not] at hc2
          exact ((rkSome S i t).mpr (by rw [hsig, hc2])).symm
      | none =>
          have hn : i ∉ S.val := by
            intro hm
            obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hm
            have hc2 := hi _ hx _ (hσ t) (by simp)
            exact hc2 ht
          exact ((rkNone S i).mpr hn).symm
    have elemEx : ∀ i, ∃ o, (Sum.inr (Sum.inl (i, o)) : Vx v h p D) ∈ Bv := by
      intro i
      obtain ⟨x, hx, hg⟩ := allg (Sum.inr (Sum.inl i))
      rcases x with ⟨t', i'⟩ | ⟨i', o⟩ | ⟨e, a, b⟩ | j | d <;>
        simp only [grp, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq] at hg
      exact ⟨o, hg ▸ hx⟩
    refine ⟨S, (Finset.eq_of_subset_of_card_le ?_ (by rw [hc, encCard])).symm⟩
    intro x hx
    rw [selMem]
    rcases x with ⟨t, i⟩ | ⟨i, o⟩ | ⟨e, a, b⟩ | j | d
    · refine ⟨Sum.inl t, ?_⟩
      have := sameg _ hx _ (hσ t) rfl
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      simp only [gsel, hsig, this]
    · refine ⟨Sum.inr (Sum.inl i), ?_⟩
      simp only [gsel, elem i o hx]
    · refine ⟨Sum.inr (Sum.inr (Sum.inl e)), ?_⟩
      obtain ⟨o1, h1⟩ := elemEx (eLo e)
      obtain ⟨o2, h2⟩ := elemEx (eHi e)
      have c1 := hi _ hx _ h1 (by simp)
      have c2 := hi _ hx _ h2 (by simp)
      simp only [cf, true_and, not_or, not_and, ne_eq, not_not] at c1 c2
      have a1 : a = decide (eLo e ∈ S.val) := by rw [← rkIs, ← elem _ _ h1]; exact c1.1
      have b1 : b = decide (eHi e ∈ S.val) := by rw [← rkIs, ← elem _ _ h2]; exact c2.2
      simp only [gsel, a1, b1]
    · exact ⟨Sum.inr (Sum.inr (Sum.inr j)), rfl⟩
    · exact absurd rfl (nodead _ hx)
  · rintro ⟨S, rfl⟩
    refine ⟨encCard S, ?_⟩
    intro x hx y hy hne
    obtain ⟨g, rfl⟩ := (selMem S x).mp hx
    obtain ⟨g', rfl⟩ := (selMem S y).mp hy
    exact selIndep S g g' hne

theorem pinMem {v h p D : ℕ} (S : Ch v h) (e : Ed v) :
    (Sum.inr (Sum.inr (Sum.inl (e, true, true))) : Vx v h p D) ∈ encV S ↔ e.val ⊆ S.val := by
  rw [selMem]
  constructor
  · rintro ⟨g, hg⟩
    rcases g with t | i | e' | j <;> simp only [gsel, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
      Prod.mk.injEq, decide_eq_true_eq] at hg
    obtain ⟨rfl, h1, h2⟩ := hg
    rw [(eSpec e').2]
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  · intro hs
    refine ⟨Sum.inr (Sum.inr (Sum.inl e)), ?_⟩
    have h1 : eLo e ∈ S.val := hs (by rw [(eSpec e).2]; simp)
    have h2 : eHi e ∈ S.val := hs (by rw [(eSpec e).2]; simp)
    simp only [gsel, h1, h2, decide_true]

theorem encInj {v h p D : ℕ} : Function.Injective (encV (v := v) (h := h) (p := p) (D := D)) := by
  intro S S' he
  have key : ∀ (T : Ch v h) (i : Fin v), (Sum.inr (Sum.inl (i, none)) : Vx v h p D) ∈ encV T ↔ i ∉ T.val := by
    intro T i
    rw [selMem, ← rkNone]
    constructor
    · rintro ⟨g, hg⟩
      rcases g with t | i' | e' | j <;> simp only [gsel, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq] at hg
      obtain ⟨rfl, h1⟩ := hg
      exact h1
    · intro hn
      exact ⟨Sum.inr (Sum.inl i), by simp only [gsel, hn]⟩
  apply Subtype.ext
  ext i
  have := (key S i).symm.trans (he ▸ key S' i)
  exact not_iff_not.mp this

def pp (v h : ℕ) : ℕ := 2*h*v + 2*Nat.choose v 2 + 32

def DD (v h : ℕ) : ℕ := 2*h + v + 33

def kk (v h : ℕ) : ℕ := h + v + Nat.choose v 2 + pp v h

theorem cardEd (v : ℕ) : Fintype.card (Ed v) = Nat.choose v 2 := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem cardGp (v h : ℕ) : Fintype.card (Gp v h (pp v h)) = kk v h := by
  simp only [Gp, Fintype.card_sum, Fintype.card_fin, cardEd, kk]
  ring

theorem cardVx (v h : ℕ) : Fintype.card (Vx v h (pp v h) (DD v h)) = 2 * kk v h + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Fintype.card_bool, cardEd]
  unfold kk pp DD
  ring

theorem combo (v h : ℕ) :
    ∃ (Γ : Finset (Finset (Fin (2*kk v h+1)))) (enc : Ch v h ↪ Finset (Fin (2*kk v h+1)))
      (pin : Ed v ↪ Fin (2*kk v h+1)),
      (∃ H0 ∈ Γ, H0.card = 2) ∧
      (∀ B : Finset (Fin (2*kk v h+1)), (B.card = kk v h ∧ ∀ H : Finset (Fin (2*kk v h+1)),
        H.card = 2 → H ∈ Γ → ¬ H ⊆ B) ↔ ∃ S, enc S = B) ∧
      ∀ S e, pin e ∈ enc S ↔ e.val ⊆ S.val := by
  let φ : Vx v h (pp v h) (DD v h) ≃ Fin (2*kk v h+1) := Fintype.equivFinOfCardEq (cardVx v h)
  let Γ : Finset (Finset (Fin (2*kk v h+1))) := ((Finset.univ : Finset (Fin (2*kk v h+1))).powersetCard 2).filter
    (fun H => ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ cf (φ.symm a) (φ.symm b))
  have encI : Function.Injective (fun S : Ch v h => (encV (p := pp v h) (D := DD v h) S).map φ.toEmbedding) := by
    intro S S' e
    exact encInj (Finset.map_injective φ.toEmbedding e)
  have pinI : Function.Injective (fun e : Ed v =>
      φ (Sum.inr (Sum.inr (Sum.inl (e, true, true))) : Vx v h (pp v h) (DD v h))) := by
    intro e e' he
    have := φ.injective he
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true] at this
    exact this
  refine ⟨Γ, ⟨_, encI⟩, ⟨_, pinI⟩, ?_, ?_, ?_⟩
  · have hD : 0 < DD v h := by unfold DD; omega
    have hP : 0 < pp v h := by unfold pp; omega
    let d0 : Vx v h (pp v h) (DD v h) := Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨0, hD⟩)))
    let j0 : Vx v h (pp v h) (DD v h) := Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨0, hP⟩)))
    have hne : φ d0 ≠ φ j0 := by
      intro e
      have := φ.injective e
      simp [d0, j0] at this
    refine ⟨{φ d0, φ j0}, ?_, Finset.card_pair hne⟩
    simp only [Γ, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨Finset.card_pair hne, φ d0, by simp, φ j0, by simp, hne, ?_⟩
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    trivial
  · intro B
    have indep : (∀ H : Finset (Fin (2*kk v h+1)), H.card = 2 → H ∈ Γ → ¬ H ⊆ B) ↔
        ∀ x ∈ B.map φ.symm.toEmbedding, ∀ y ∈ B.map φ.symm.toEmbedding, x ≠ y → ¬ cf x y := by
      constructor
      · intro hH x hx y hy hxy hc
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        have hab : a ≠ b := fun e => hxy (by rw [e])
        apply hH {a, b} (Finset.card_pair hab)
        · simp only [Γ, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact ⟨Finset.card_pair hab, a, by simp, b, by simp, hab, hc⟩
        · intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha
          · exact hb
      · intro hI H _ hΓ hsub
        simp only [Γ, Finset.mem_filter] at hΓ
        obtain ⟨-, a, ha, b, hb, hab, hc⟩ := hΓ
        exact hI _ (Finset.mem_map_of_mem _ (hsub ha)) _ (Finset.mem_map_of_mem _ (hsub hb))
          (fun e => hab (φ.symm.injective e)) hc
    have hk : 2 ≤ Fintype.card (Gp v h (pp v h)) := by rw [cardGp]; unfold kk pp; omega
    have g := graphChar (D := DD v h) hk (B.map φ.symm.toEmbedding)
    rw [Finset.card_map, cardGp] at g
    rw [indep, g]
    constructor
    · rintro ⟨S, hS⟩
      refine ⟨S, ?_⟩
      show (encV S).map φ.toEmbedding = B
      rw [hS, Finset.map_map]
      convert Finset.map_refl
      ext x
      simp
    · rintro ⟨S, hS⟩
      refine ⟨S, ?_⟩
      have hS' : (encV S).map φ.toEmbedding = B := hS
      rw [← hS', Finset.map_map]
      convert Finset.map_refl
      ext x
      simp
  · intro S e
    show φ _ ∈ (encV S).map φ.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact pinMem S e

theorem bigBound (k : ℕ) (hk : 32 ≤ k) (N : ℕ)
    (hN : N ≤ 400 * (k*(k-1)*((2*k+1)*k) + 1) * (2*k+1)^2) : N + 1 ≤ (2*k+1)^7 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e : m + 1 - 1 = m := by omega
  rw [e] at hN
  have a6 : 65 ≤ 2*(m+1)+1 := by omega
  have a0 : 2*(m+1) ≤ 2*(m+1)+1 := by omega
  generalize 2*(m+1)+1 = K at *
  have a1 : (m+1)*m*(K*(m+1)) + 1 ≤ (m+1)^3*K := by
    have q1 : (m+1)^3*K = (m+1)*m*(K*(m+1)) + (m+1)*(m+1)*K := by ring
    have q2 : 1 ≤ (m+1)*(m+1)*K := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have a2 : 8*(m+1)^3 ≤ K^3 := by
    have := Nat.pow_le_pow_left a0 3
    calc 8*(m+1)^3 = (2*(m+1))^3 := by ring
      _ ≤ K^3 := this
  have a3 : N ≤ 400*((m+1)^3*K)*K^2 :=
    hN.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a1))
  have a5 : 8*(400*((m+1)^3*K)*K^2) ≤ 400*K^6 := by
    calc 8*(400*((m+1)^3*K)*K^2) = 400*K^3*(8*(m+1)^3) := by ring
      _ ≤ 400*K^3*K^3 := Nat.mul_le_mul_left _ a2
      _ = 400*K^6 := by ring
  have a7 : 51*K^6 ≤ K^7 := by
    calc 51*K^6 ≤ K*K^6 := Nat.mul_le_mul_right _ (by omega)
      _ = K^7 := by ring
  have a8 : 1 ≤ K^6 := Nat.one_le_pow _ _ (by omega)
  omega

theorem arithF (k N L M : ℕ) (p q : Prop) [Decidable p] [Decidable q] (hk : 2 ≤ k) (hL : 1 ≤ L)
    (hM : L + M ≤ N) :
    (k-1)*(N+1) - (L+M) + ((if p then 1 else 0) + (L * (if q then 1 else 0) + M)) ≤ (k-1)*(N+1) ↔
      (q → ¬ p) := by
  have hk1 : N ≤ (k-1)*(N+1) := by
    have : 1 ≤ k - 1 := by omega
    nlinarith
  generalize (k-1)*(N+1) = Q at *
  obtain ⟨d, rfl⟩ : ∃ d, Q = d + (L + M) := ⟨Q - (L + M), by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hq : q <;> by_cases hp : p
  · rw [if_pos hq, if_pos hp]
    constructor
    · intro h
      omega
    · intro h
      exact absurd hp (h hq)
  · rw [if_pos hq, if_neg hp]
    exact ⟨fun _ _ => hp, fun _ => by omega⟩
  · rw [if_neg hq, if_pos hp]
    exact ⟨fun _ h => absurd h hq, fun _ => by omega⟩
  · rw [if_neg hq, if_neg hp]
    exact ⟨fun _ h => absurd h hq, fun _ => by omega⟩

theorem physIff (n : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (k : ℕ)
    (hk : 2 ≤ k) (T0 : Finset (Fin (2^(n-1)))) (F0 : Fin (2^(n-1)) → Finset (Fin (2*k+1)))
    (z : Fin (2^(n-1))) (hz : z ∉ T0) (hF : ∀ j ∈ T0, (F0 j).card = k) (hO : ∀ j, j ∉ T0 → F0 j = ∅)
    (Γ : Finset (Finset (Fin (2*k+1)))) (L M : ℕ) (hL : 1 ≤ L)
    (hc : ∀ H : Finset (Fin (2*k+1)), H.card = 2 →
      (T0.filter (fun j => H ⊆ F0 j)).card = L * (if H ∈ Γ then 1 else 0) + M)
    (hM : L + M ≤ T0.card) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
    let valid := fun (D : Nat) (w : W → Nat) =>
      ∀ lost : W → Nat, (∑ x, lost x) < D →
        keeps (Finset.univ.filter (fun x => lost x < w x))
    let P := 2^(n-1)
    let lo := fun j : Fin P => (row j).val
    let hi := fun j : Fin P => insert b (lo j)
    let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
    let K := 2*k+1
    let physical := fun (z : Fin P) (F : Fin P → Finset (Fin K))
        (d : Nat) (B : Finset (Fin K)) =>
      B.card = k ∧ ∀ H : Finset (Fin K), H.card = 2 →
        let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
          if j = z then i ∈ B else i ∈ F j)
        valid d (fun x => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
    ∀ B, physical z F0 ((k-1)*(T0.card+1) - (L+M)) B ↔
      (B.card = k ∧ ∀ H : Finset (Fin K), H.card = 2 → H ∈ Γ → ¬ H ⊆ B) := by
  intro W bit neg raw need keeps valid P lo hi block K physical B
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hc' : ∀ H : Finset (Fin (2*k+1)), H.card = 2 →
      (T0.filter (fun j => H ⊆ F0 j)).card = L * (if H ∈ Γ then 1 else 0) + M := by
    intro H hH
    have h1 := hc H hH
    by_cases hG : H ∈ Γ
    · rw [if_pos hG] at h1 ⊢
      rw [← h1]
      congr 1
      ext j
      simp only [Finset.mem_filter]
    · rw [if_neg hG] at h1 ⊢
      rw [← h1]
      congr 1
      ext j
      simp only [Finset.mem_filter]
  show (B.card = k ∧ _) ↔ _
  refine and_congr_right (fun hB => forall_congr' (fun H => imp_congr_right (fun hH => ?_)))
  let F' : Fin P → Finset (Fin K) := fun j => if j = z then B else F0 j
  have hT : ∀ j ∈ insert z T0, (F' j).card = k := by
    intro j hj
    by_cases e : j = z
    · simp only [F', e, if_true]
      exact hB
    · simp only [F', e, if_false]
      exact hF j ((Finset.mem_insert.mp hj).resolve_left e)
  have hO' : ∀ j : Fin P, j ∉ insert z T0 → F' j = ∅ := by
    intro j hj
    have e : j ≠ z := fun e => hj (e ▸ Finset.mem_insert_self _ _)
    simp only [F', e, if_false]
    exact hO j (fun h => hj (Finset.mem_insert_of_mem h))
  have kv := keyV n b row k hk (insert z T0) F' hT hO' H hH ((k-1)*(T0.card+1) - (L+M))
  have cnt : ((insert z T0).filter (fun j => H ⊆ F' j)).card =
      (if H ⊆ B then 1 else 0) + (T0.filter (fun j => H ⊆ F0 j)).card := by
    rw [Finset.filter_insert]
    have e2 : T0.filter (fun j => H ⊆ F' j) = T0.filter (fun j => H ⊆ F0 j) := by
      apply Finset.filter_congr
      intro j hj
      have e : j ≠ z := fun e => hz (e ▸ hj)
      simp only [F', e, if_false]
    have hzF : F' z = B := by simp only [F', if_true]
    rw [hzF]
    by_cases hs : H ⊆ B
    · rw [if_pos hs, if_pos hs, Finset.card_insert_of_notMem, e2]
      · ring
      · intro hm
        exact hz (Finset.mem_filter.mp hm).1
    · rw [if_neg hs, if_neg hs, e2, zero_add]
  have eC : ∀ i : Fin K, Finset.univ.filter (fun j : Fin P => if j = z then i ∈ B else i ∈ F0 j) =
      Finset.univ.filter (fun j => i ∈ F' j) := by
    intro i
    ext j
    simp only [Finset.mem_filter, F']
    split_ifs <;> rfl
  simp only [eC]
  refine kv.trans ?_
  rw [cnt, Finset.card_insert_of_notMem hz, hc' H hH]
  exact arithF k T0.card L M (H ⊆ B) (H ∈ Γ) hk hL hM

theorem kBound (v h : ℕ) (h2 : 2 ≤ h) (hv : h ≤ v) : 2*kk v h+1 ≤ 64*(v+1)^2 := by
  have hc2 : 2 * Nat.choose v 2 ≤ v*v := by
    rw [Nat.choose_two_right]
    have a := Nat.mul_div_le (v*(v-1)) 2
    have b := Nat.mul_le_mul_left v (Nat.sub_le v 1)
    rw [mul_comm] at a
    omega
  unfold kk pp
  nlinarith

theorem mainPart (v h : ℕ) (h2 : 2 ≤ h) (hv : h ≤ v) :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let V := Fin v
  let E := {e : Finset V // e.card = 2}
  let choices := {S : Finset V // S.card = h}
  ∀ k : Nat, k = kk v h →
  ∀ n : Nat,
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
  let K := 2*k+1
  let physical := fun (z : Fin P) (F : Fin P → Finset (Fin K))
      (d : Nat) (B : Finset (Fin K)) =>
    B.card = k ∧ ∀ H : Finset (Fin K), H.card = 2 →
      let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
        if j = z then i ∈ B else i ∈ F j)
      valid d (fun x => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
  let uniform := fun (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) =>
    T.card ≤ K^7 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → (F j).card = k) ∧
      ∀ j : Fin P, j ∉ T → F j = ∅
  K^7 ≤ P →
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) (d : Nat)
      (enc : choices ↪ Finset (Fin K)) (pin : E ↪ Fin K),
      uniform T z F ∧ (∀ B, physical z F d B ↔ ∃ S, enc S = B) ∧
      (∀ (S : choices) (e : E), pin e ∈ enc S ↔ e.val ⊆ S.val) ∧
      ∀ G : Finset E, ∀ B : Finset (Fin K),
        (physical z F d B ∧ ∀ e : E, pin e ∈ B → e ∈ G) ↔
          ∃ S : choices, enc S = B ∧ ∀ e : E, e.val ⊆ S.val → e ∈ G
  := by
  intro V E choices k hkk n W bit neg raw need keeps valid b P row lo hi block K physical uniform hP
  have cmb := combo v h
  rw [← hkk] at cmb
  obtain ⟨Γ, enc, pin, ⟨H0, hH0, hH0c⟩, hchar, hpin⟩ := cmb
  have hk32 : 32 ≤ k := by
    rw [hkk]
    unfold kk pp
    omega
  have hk : 2 ≤ k := by omega
  have hdv : Nat.choose k 2 ∣ k*(k-1) := ⟨2, by rw [← two_choose]; ring⟩
  let y : Finset (Fin (2*k+1)) → ℕ := fun H => k*(k-1) * (if H ∈ Γ then 1 else 0)
  have h1 : Nat.choose k 2 ∣ (EE (2*k+1)).sum y :=
    Finset.dvd_sum (fun H _ => Dvd.dvd.mul_right hdv _)
  have h2' : ∀ i : Fin (2*k+1), k - 1 ∣ ((EE (2*k+1)).filter (fun H => i ∈ H)).sum y :=
    fun i => Finset.dvd_sum (fun H _ => Dvd.dvd.mul_right (dvd_mul_left _ _) _)
  obtain ⟨zz, N, hN, hfam⟩ := realG k hk y h1 h2'
  have hmass : (EE (2*k+1)).sum y ≤ k*(k-1)*((2*k+1)*k) := by
    have s1 : (EE (2*k+1)).sum y ≤ (EE (2*k+1)).card • (k*(k-1)) := by
      apply Finset.sum_le_card_nsmul
      intro H _
      show k*(k-1) * (if H ∈ Γ then 1 else 0) ≤ k*(k-1)
      split_ifs <;> simp
    have s2 : (EE (2*k+1)).card = (2*k+1)*k := by
      unfold EE
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, chooseK]
    rw [s2, smul_eq_mul] at s1
    rw [mul_comm ((2*k+1)*k)] at s1
    exact s1
  have hN1 : N + 1 ≤ (2*k+1)^7 := by
    apply bigBound k hk32 N
    refine hN.trans ?_
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  have hNP : N < P := by
    have : (2*k+1)^7 ≤ P := hP
    omega
  obtain ⟨T0, F0, z, hT0c, hz, hF0, hO, hcnt⟩ := famT (P := P) hfam hNP
  have hL : 1 ≤ k*(k-1) := Nat.mul_pos (by omega) (by omega)
  have hM : k*(k-1) + zz * ((2*k+1-3)*(2^(Nat.log2 k+1)/4)) ≤ T0.card := by
    have := hcnt H0 hH0c
    have e : y H0 + zz * ((2*k+1-3)*(2^(Nat.log2 k+1)/4)) =
        k*(k-1) + zz * ((2*k+1-3)*(2^(Nat.log2 k+1)/4)) := by
      show k*(k-1) * (if H0 ∈ Γ then 1 else 0) + _ = _
      rw [if_pos hH0, mul_one]
    rw [e] at this
    rw [← this]
    exact Finset.card_filter_le _ _
  have pI := physIff n b row k hk T0 F0 z hz hF0 hO Γ (k*(k-1)) (zz * ((2*k+1-3)*(2^(Nat.log2 k+1)/4)))
    hL hcnt hM
  refine ⟨insert z T0, z, F0, (k-1)*(T0.card+1) - (k*(k-1) + zz * ((2*k+1-3)*(2^(Nat.log2 k+1)/4))),
    enc, pin, ?_, ?_, hpin, ?_⟩
  · refine ⟨?_, Finset.mem_insert_self _ _, hO z hz, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hz, hT0c]
      exact hN1
    · intro j hj hjz
      exact hF0 j ((Finset.mem_insert.mp hj).resolve_left hjz)
    · intro j hj
      exact hO j (fun h => hj (Finset.mem_insert_of_mem h))
  · intro B
    exact (pI B).trans (hchar B)
  · intro G B
    constructor
    · rintro ⟨hp, hG⟩
      obtain ⟨S, rfl⟩ := (hchar B).mp ((pI B).mp hp)
      exact ⟨S, rfl, fun e he => hG e ((hpin S e).mpr he)⟩
    · rintro ⟨S, rfl, hS⟩
      exact ⟨(pI _).mpr ((hchar _).mpr ⟨S, rfl⟩), fun e he => hS e ((hpin S e).mp he)⟩

end PEqualNP.Outside.L_meta_60508

theorem PEqualNP.Outside.L_meta_60508 : ∀ v h : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  2 ≤ h → h ≤ v →
  let V := Fin v
  let E := {e : Finset V // e.card = 2}
  let choices := {S : Finset V // S.card = h}
  ∃ k : Nat, 2 ≤ k ∧ 2*k+1 ≤ 64*(v+1)^2 ∧ ∀ n : Nat,
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
  let K := 2*k+1
  let physical := fun (z : Fin P) (F : Fin P → Finset (Fin K))
      (d : Nat) (B : Finset (Fin K)) =>
    B.card = k ∧ ∀ H : Finset (Fin K), H.card = 2 →
      let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
        if j = z then i ∈ B else i ∈ F j)
      valid d (fun x => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
  let uniform := fun (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) =>
    T.card ≤ K^7 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → (F j).card = k) ∧
      ∀ j : Fin P, j ∉ T → F j = ∅
  K^7 ≤ P →
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) (d : Nat)
      (enc : choices ↪ Finset (Fin K)) (pin : E ↪ Fin K),
      uniform T z F ∧ (∀ B, physical z F d B ↔ ∃ S, enc S = B) ∧
      (∀ (S : choices) (e : E), pin e ∈ enc S ↔ e.val ⊆ S.val) ∧
      ∀ G : Finset E, ∀ B : Finset (Fin K),
        (physical z F d B ∧ ∀ e : E, pin e ∈ B → e ∈ G) ↔
          ∃ S : choices, enc S = B ∧ ∀ e : E, e.val ⊆ S.val → e ∈ G := by
  intro v h h2 hv V E choices
  exact ⟨PEqualNP.Outside.L_meta_60508.kk v h, by unfold PEqualNP.Outside.L_meta_60508.kk; omega,
    PEqualNP.Outside.L_meta_60508.kBound v h h2 hv, PEqualNP.Outside.L_meta_60508.mainPart v h h2 hv _ rfl⟩
