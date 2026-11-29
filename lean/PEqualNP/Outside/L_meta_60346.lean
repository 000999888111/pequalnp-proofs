import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60346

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

theorem arA {a b c s t : ℕ} (e : a + b = t) (hS : s ≤ t) (sub : b ≤ c) : s - c ≤ a := by omega

theorem arB {a b c s : ℕ} (e : a + b = s) (sub : c ≤ b) : a ≤ s - c := by omega

theorem arC {x y z u : ℕ} (h : x + y = z) : u + y + x = z + u := by omega

theorem arD {a b x y : ℕ} (e : a + x = b + y) (hlt : y < x) (h : b ≤ a) : False := by omega

theorem distLe [∀ Q : Prop, Decidable Q] {P K : ℕ} (C : Fin K → Finset (Fin P)) (c : Finset (Fin P))
    (i : Fin K) : (C i \ c).card + (c \ C i).card ≤ P := by
  rw [← Finset.card_union_eq_card_add_card.mpr disjoint_sdiff_sdiff]
  exact (Finset.card_le_univ _).trans (by simp)

theorem minDist [∀ Q : Prop, Decidable Q] {P K : ℕ} (C : Fin K → Finset (Fin P)) (S : Finset (Fin K))
    (D : ℕ) :
    D ≤ ∑ j : Fin P, min (S.filter (fun i => j ∈ C i)).card (S.filter (fun i => j ∉ C i)).card ↔
      ∀ c : Finset (Fin P), D ≤ ∑ i ∈ S, ((C i \ c).card + (c \ C i).card) := by
  have cs : ∀ X : Finset (Fin P), X.card = ∑ j, if j ∈ X then 1 else 0 := by
    intro X
    rw [← Finset.card_filter]
    congr 1
    ext
    simp
  have distEq : ∀ c : Finset (Fin P), ∑ i ∈ S, ((C i \ c).card + (c \ C i).card) =
      ∑ j, if j ∈ c then (S.filter (fun i => j ∉ C i)).card else (S.filter (fun i => j ∈ C i)).card := by
    intro c
    have h1 : ∀ i, (C i \ c).card + (c \ C i).card =
        ∑ j, if j ∈ c then (if j ∈ C i then 0 else 1) else (if j ∈ C i then 1 else 0) := by
      intro i
      rw [cs (C i \ c), cs (c \ C i), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.mem_sdiff]
      by_cases h1 : j ∈ c <;> by_cases h2 : j ∈ C i <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_filter, Finset.card_filter]
    by_cases hj : j ∈ c
    · simp only [hj, ite_true]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : j ∈ C i <;> simp [h]
    · simp only [hj, ite_false]
  constructor
  · intro h c
    rw [distEq c]
    refine h.trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  · intro h
    have := h (Finset.univ.filter (fun j => (S.filter (fun i => j ∉ C i)).card ≤ (S.filter (fun i => j ∈ C i)).card))
    rw [distEq] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hh
    · exact (min_eq_right hh).symm
    · exact (min_eq_left (le_of_lt (not_le.mp hh))).symm

theorem sumSplit [∀ Q : Prop, Decidable Q] {K : ℕ} (d : Fin K → ℕ) (P : ℕ) (hd : ∀ i, d i ≤ P)
    (S : Finset (Fin K)) : ∑ i ∈ S, d i = ∑ h ∈ Finset.range P, (S.filter (fun i => h < d i)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  have : (Finset.range P).filter (fun h => h < d i) = Finset.range (d i) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h' => h'.2, fun h' => ⟨lt_of_lt_of_le h' (hd i), h'⟩⟩
  rw [this, Finset.card_range]

theorem lowB [∀ Q : Prop, Decidable Q] {K : ℕ} (d : Fin K → ℕ) (P s : ℕ) (hd : ∀ i, d i ≤ P)
    (S : Finset (Fin K)) (hS : s ≤ S.card) :
    ∑ h ∈ Finset.range P, (s - (Finset.univ.filter (fun i => d i ≤ h)).card) ≤ ∑ i ∈ S, d i := by
  rw [sumSplit d P hd S]
  apply Finset.sum_le_sum
  intro h _
  have e := Finset.card_filter_add_card_filter_not (s := S) (fun i => h < d i)
  have sub : (S.filter (fun i => ¬ h < d i)).card ≤ (Finset.univ.filter (fun i => d i ≤ h)).card :=
    Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact not_lt.mp hi.2)
  exact arA e hS sub

theorem upB [∀ Q : Prop, Decidable Q] {K : ℕ} (d : Fin K → ℕ) (P s : ℕ) (hd : ∀ i, d i ≤ P)
    (S : Finset (Fin K)) (hS : S.card = s) (near : ∀ i ∈ S, ∀ j, j ∉ S → d i ≤ d j) :
    ∑ i ∈ S, d i ≤ ∑ h ∈ Finset.range P, (s - (Finset.univ.filter (fun i => d i ≤ h)).card) := by
  rw [sumSplit d P hd S]
  apply Finset.sum_le_sum
  intro h _
  by_cases hex : ∃ i ∈ S, h < d i
  · obtain ⟨i0, hi0, hlt⟩ := hex
    have e := Finset.card_filter_add_card_filter_not (s := S) (fun i => h < d i)
    have sub : (Finset.univ.filter (fun i => d i ≤ h)).card ≤ (S.filter (fun i => ¬ h < d i)).card :=
      Finset.card_le_card (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases hjS : j ∈ S
        · exact ⟨hjS, not_lt.mpr hj⟩
        · have := near i0 hi0 j hjS
          exact absurd (lt_of_lt_of_le hlt this) (not_lt.mpr hj))
    exact arB (e.trans hS) sub
  · have : S.filter (fun i => h < d i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i hi hlt => hex ⟨i, hi, hlt⟩)
    rw [this, Finset.card_empty]
    exact Nat.zero_le _

theorem swapSum [∀ Q : Prop, Decidable Q] {K : ℕ} (d : Fin K → ℕ) (S : Finset (Fin K)) (i j : Fin K)
    (hi : i ∈ S) (hj : j ∉ S) :
    (insert j (S.erase i)).card = S.card ∧ ∑ x ∈ insert j (S.erase i), d x + d i = ∑ x ∈ S, d x + d j := by
  have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hj', Finset.sum_insert hj', Finset.card_erase_of_mem hi]
  have := Finset.add_sum_erase S d hi
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  exact ⟨Nat.sub_add_cancel hpos, arC this⟩

theorem exNear [∀ Q : Prop, Decidable Q] {K : ℕ} (d : Fin K → ℕ) (s : ℕ) (hs : s ≤ K) :
    ∃ S : Finset (Fin K), S.card = s ∧ ∀ i ∈ S, ∀ j, j ∉ S → d i ≤ d j := by
  have hne : (Finset.univ.powersetCard s : Finset (Finset (Fin K))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hs)
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ (fun S => ∑ x ∈ S, d x) hne
  have hc : S.card = s := (Finset.mem_powersetCard.mp hS).2
  refine ⟨S, hc, fun i hi j hj => ?_⟩
  by_contra hlt
  obtain ⟨e1, e2⟩ := swapSum d S i j hi hj
  have := hmin (insert j (S.erase i)) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e1.trans hc⟩)
  exact arD e2 (not_le.mp hlt) this

theorem poolCore [∀ Q : Prop, Decidable Q] (n : ℕ) (b : Fin n)
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (K : ℕ)
    (C : Fin K → Finset (Fin (2^(n-1)))) (D : ℕ) (S : Finset (Fin K)) :
    let lo := fun j : Fin (2^(n-1)) => (row j).val
    let hi := fun j : Fin (2^(n-1)) => insert b (lo j)
    let block := fun c : Finset (Fin (2^(n-1))) => c.image lo ∪ (Finset.univ \ c).image hi
    let pool := fun (S : Finset (Fin K)) (x : Finset (Fin n)) => (S.filter (fun i => x ∈ block (C i))).card
    (∀ j, D ≤ pm (pool S) j) ↔ ∀ c : Finset (Fin (2^(n-1))), D ≤ ∑ i ∈ S, ((C i \ c).card + (c \ C i).card) := by
  intro lo hi block pool
  have memLo : ∀ j c, lo j ∈ block c ↔ j ∈ c := by
    intro j c
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · have : k = j := row.injective (Subtype.ext e)
        exact this ▸ hk
      · have hb : b ∈ hi k := by simp [hi]
        rw [e] at hb
        exact absurd hb (row j).property
    · intro h
      exact Or.inl ⟨j, h, rfl⟩
  have memHi : ∀ j c, hi j ∈ block c ↔ j ∉ c := by
    intro j c
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · have hb : b ∈ hi j := by simp [hi]
        rw [← e] at hb
        exact absurd hb (row k).property
      · have : lo k = lo j := by
          ext y
          have hk' := (row k).property
          have hj' := (row j).property
          have hy' := congrArg (fun z => y ∈ z) e
          simp only [hi, Finset.mem_insert, eq_iff_iff] at hy'
          by_cases hy : y = b
          · subst hy
            exact ⟨fun h => absurd h hk', fun h => absurd h hj'⟩
          · simpa [hy] using hy'
        have : k = j := row.injective (Subtype.ext this)
        exact this ▸ hk
    · intro h
      exact Or.inr ⟨j, h, rfl⟩
  have hlo : ∀ j, pool S (lo j) = (S.filter (fun i => j ∈ C i)).card :=
    fun j => congrArg Finset.card (Finset.filter_congr (fun i _ => memLo j (C i)))
  have hhi : ∀ j, pool S (hi j) = (S.filter (fun i => j ∉ C i)).card :=
    fun j => congrArg Finset.card (Finset.filter_congr (fun i _ => memHi j (C i)))
  refine (pmPool b row (pool S) (fun j => (S.filter (fun i => j ∈ C i)).card)
    (fun j => (S.filter (fun i => j ∉ C i)).card) S.card D hlo ?_ ?_).trans (minDist C S D)
  · intro j
    refine Eq.trans ?_ (hhi j)
    congr 1
    ext y
    simp [hi, lo]
  · intro j
    exact Finset.card_filter_add_card_filter_not _

theorem poolValid (n : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (K : ℕ)
    (C : Fin K → Finset (Fin (2^(n-1)))) (D : ℕ) (S : Finset (Fin K)) :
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
    let lo := fun j : Fin (2^(n-1)) => (row j).val
    let hi := fun j : Fin (2^(n-1)) => insert b (lo j)
    let block := fun c : Finset (Fin (2^(n-1))) => c.image lo ∪ (Finset.univ \ c).image hi
    let pool := fun (S : Finset (Fin K)) (x : W) => (S.filter (fun i => x ∈ block (C i))).card
    valid D (pool S) ↔ ∀ c : Finset (Fin (2^(n-1))), D ≤ ∑ i ∈ S, ((C i \ c).card + (c \ C i).card) := by
  intro W bit neg raw need keeps valid lo hi block pool
  exact (validIff n (pool S) D).trans (@poolCore Classical.propDecidable n b row K C D S)

theorem core [∀ Q : Prop, Decidable Q] (P K : ℕ) (C : Fin K → Finset (Fin P)) (r : ℕ)
    (V : ℕ → Finset (Fin K) → Prop)
    (hV : ∀ D S, V D S ↔ ∀ c : Finset (Fin P), D ≤ ∑ i ∈ S, ((C i \ c).card + (c \ C i).card)) :
    let dist := fun (c : Finset (Fin P)) (i : Fin K) => (C i \ c).card + (c \ C i).card
    let s := K - r
    let cost := fun c : Finset (Fin P) => (Finset.range P).sum (fun h =>
      s - (Finset.univ.filter (fun i : Fin K => dist c i ≤ h)).card)
    (∀ D : Nat, (∀ S : Finset (Fin K), s ≤ S.card → V D S) ↔ ∀ c : Finset (Fin P), D ≤ cost c) ∧
    ∀ S : Finset (Fin K), S.card = s →
      ((∀ T : Finset (Fin K), T.card = s → ∀ D : Nat, V D S → V D T) ↔
        ∃ c : Finset (Fin P), (∀ z : Finset (Fin P), cost c ≤ cost z) ∧
          ∀ i ∈ S, ∀ j : Fin K, j ∉ S → dist c i ≤ dist c j) := by
  intro dist s cost
  have hd : ∀ c i, dist c i ≤ P := fun c i => distLe C c i
  have low : ∀ c S, s ≤ S.card → cost c ≤ ∑ i ∈ S, dist c i :=
    fun c S hS => lowB (dist c) P s (hd c) S hS
  have up : ∀ c S, S.card = s → (∀ i ∈ S, ∀ j, j ∉ S → dist c i ≤ dist c j) →
      ∑ i ∈ S, dist c i ≤ cost c :=
    fun c S hS hn => upB (dist c) P s (hd c) S hS hn
  have ex : ∀ c, ∃ S : Finset (Fin K), S.card = s ∧ ∀ i ∈ S, ∀ j, j ∉ S → dist c i ≤ dist c j :=
    fun c => exNear (dist c) s (Nat.sub_le K r)
  refine ⟨fun D => ⟨fun h c => ?_, fun h S hS => ?_⟩, fun S hS => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨S, hS, hn⟩ := ex c
    exact ((hV D S).mp (h S (le_of_eq hS.symm)) c).trans (up c S hS hn)
  · exact (hV D S).mpr fun c => (h c).trans (low c S hS)
  · obtain ⟨c0, -, hc0⟩ := Finset.exists_min_image Finset.univ (fun c => ∑ i ∈ S, dist c i)
      Finset.univ_nonempty
    have hVS : V (∑ i ∈ S, dist c0 i) S := (hV _ S).mpr fun c => hc0 c (Finset.mem_univ c)
    have allT : ∀ T : Finset (Fin K), T.card = s → ∀ z, ∑ i ∈ S, dist c0 i ≤ ∑ i ∈ T, dist z i :=
      fun T hT z => (hV _ T).mp (h T hT _ hVS) z
    have selfB : ∑ i ∈ S, dist c0 i ≤ cost c0 := by
      obtain ⟨T, hT, hn⟩ := ex c0
      exact (allT T hT c0).trans (up c0 T hT hn)
    refine ⟨c0, fun z => ?_, fun i hi j hj => ?_⟩
    · obtain ⟨T, hT, hn⟩ := ex z
      exact (low c0 S (le_of_eq hS.symm)).trans ((allT T hT z).trans (up z T hT hn))
    · by_contra hlt
      obtain ⟨e1, e2⟩ := swapSum (dist c0) S i j hi hj
      have h3 := low c0 (insert j (S.erase i)) (le_of_eq (e1.trans hS).symm)
      exact arD e2 (not_le.mp hlt) (selfB.trans h3)
  · rintro ⟨c, hmin, hnear⟩ T hT D hVS
    exact (hV D T).mpr fun z => (((hV D S).mp hVS c).trans (up c S hS hnear)).trans
      ((hmin z).trans (low z T (le_of_eq hT.symm)))

end PEqualNP.Outside.L_meta_60346

theorem PEqualNP.Outside.L_meta_60346 : ∀ n : Nat,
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

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ (K : Nat) (C : Fin K → Finset (Fin P)),
        let pool := fun (S : Finset (Fin K)) (x : W) => (S.filter (fun i => x ∈ block (C i))).card
        let dist := fun (c : Finset (Fin P)) (i : Fin K) => (C i \ c).card + (c \ C i).card
        ∀ r : Nat,
          let s := K-r
          let cost := fun c : Finset (Fin P) => (Finset.range P).sum (fun h =>
            s - (Finset.univ.filter (fun i : Fin K => dist c i ≤ h)).card)
          (∀ D : Nat, (∀ S : Finset (Fin K), s ≤ S.card → valid D (pool S)) ↔
            ∀ c : Finset (Fin P), D ≤ cost c) ∧
          ∀ S : Finset (Fin K), S.card = s →
            ((∀ T : Finset (Fin K), T.card = s → ∀ D : Nat, valid D (pool S) → valid D (pool T)) ↔
              ∃ c : Finset (Fin P), (∀ z : Finset (Fin P), cost c ≤ cost z) ∧
                ∀ i ∈ S, ∀ j : Fin K, j ∉ S → dist c i ≤ dist c j) := by
  intro n W bit neg raw need keeps valid b P row lo hi block K C pool dist r s cost
  exact @PEqualNP.Outside.L_meta_60346.core Classical.propDecidable P K C r (fun D S => valid D (pool S))
    (fun D S => PEqualNP.Outside.L_meta_60346.poolValid n b row K C D S)
