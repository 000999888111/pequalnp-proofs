import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60490
open Classical

def psiZ (h : ℕ) : ℕ → ℤ := fun s => ((max s (h-1-s) : ℕ) : ℤ)

theorem toDiff (h : ℕ) : (∑ s ∈ Finset.range (h+1), (-1:ℤ)^(h-s) * ((h.choose s : ℕ) : ℤ) * ((max s (h-1-s) : ℕ) : ℤ)) = (fwdDiff 1)^[h] (psiZ h) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro s _
  simp [psiZ, smul_eq_mul]

theorem two (f : ℕ → ℤ) (s : ℕ) : (fwdDiff 1)^[2] f s = f (s+2) - 2 * f (s+1) + f s := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff]
  ring_nf

theorem gOdd (p : ℕ) : (fwdDiff 1)^[2] (psiZ (2*p+3)) = fun s => if s = p then 2 else 0 := by
  funext s
  rw [two]
  simp only [psiZ, Nat.cast_max]
  split_ifs with hs <;> omega

theorem gEven (p : ℕ) : (fwdDiff 1)^[2] (psiZ (2*p+4)) = fun s => (if s = p then 1 else 0) + (if s = p+1 then 1 else 0) := by
  funext s
  rw [two]
  simp only [psiZ, Nat.cast_max]
  split_ifs with h1 h2 <;> omega

theorem cOdd (p : ℕ) : (fwdDiff 1)^[2*p+3] (psiZ (2*p+3)) 0 = (-1:ℤ)^(p+1) * ((2*p+1).choose p : ℤ) * 2 := by
  rw [show 2*p+3 = (2*p+1) + 2 by ring, Function.iterate_add_apply, ← show 2*p+3 = (2*p+1) + 2 by ring, gOdd,
    fwdDiff_iter_eq_sum_shift]
  simp only [smul_eq_mul, zero_add, mul_ite, mul_zero, nsmul_eq_mul, Nat.cast_id, mul_one]
  rw [Finset.sum_ite_eq' (Finset.range (2*p+1+1)) p]
  rw [if_pos (by simp; omega), show 2*p+1-p = p+1 by omega]

theorem cEven (p : ℕ) : (fwdDiff 1)^[2*p+4] (psiZ (2*p+4)) 0 = (-1:ℤ)^(p+2) * ((2*p+2).choose p : ℤ) + (-1:ℤ)^(p+1) * ((2*p+2).choose (p+1) : ℤ) := by
  rw [show 2*p+4 = (2*p+2) + 2 by ring, Function.iterate_add_apply, ← show 2*p+4 = (2*p+2) + 2 by ring, gEven,
    fwdDiff_iter_eq_sum_shift]
  simp only [smul_eq_mul, zero_add, mul_add, mul_ite, mul_zero, mul_one, nsmul_eq_mul, Nat.cast_id, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (Finset.range (2*p+2+1)) p, Finset.sum_ite_eq' (Finset.range (2*p+2+1)) (p+1)]
  rw [if_pos (by simp; omega), if_pos (by simp; omega), show 2*p+2-p = p+2 by omega, show 2*p+2-(p+1) = p+1 by omega]

theorem chooseLt (p : ℕ) : (2*p+2).choose p < (2*p+2).choose (p+1) := by
  have e := Nat.choose_succ_right_eq (2*p+2) p
  have pos : 0 < (2*p+2).choose (p+1) := Nat.choose_pos (by omega)
  rw [show 2*p+2-p = p+2 by omega] at e
  by_contra hc
  push_neg at hc
  nlinarith

theorem cNe (h : ℕ) (hh : 1 ≤ h) : (∑ s ∈ Finset.range (h+1), (-1:ℤ)^(h-s) * ((h.choose s : ℕ) : ℤ) * ((max s (h-1-s) : ℕ) : ℤ)) ≠ 0 := by
  rw [toDiff]
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' h
  · rcases q with _ | _ | p
    · omega
    · simp [psiZ, fwdDiff, Function.iterate_succ]
    · rw [show 2*(p+2) = 2*p+4 by ring, cEven]
      have hl := chooseLt p
      rw [pow_succ]
      intro e
      have : ((2*p+2).choose (p+1) : ℤ) = ((2*p+2).choose p : ℤ) := by
        rcases neg_one_pow_eq_or ℤ (p+1) with h1 | h1 <;> rw [h1] at e <;> linarith
      exact absurd (by exact_mod_cast this) (ne_of_gt hl)
  · rcases q with _ | p
    · simp [psiZ, fwdDiff]
    · rw [show 2*(p+1)+1 = 2*p+3 by ring, cOdd]
      have : 0 < (2*p+1).choose p := Nat.choose_pos (by omega)
      have hz : ((2*p+1).choose p : ℤ) ≠ 0 := by exact_mod_cast this.ne'
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hz) (by norm_num)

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

theorem iccFilter (M N : ℕ) (h : M ≤ N) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ d, p d ↔ d ≤ M) :
    ((Finset.Icc 1 N).filter p).card = M := by
  have e : (Finset.Icc 1 N).filter p = Finset.Icc 1 M := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, hp]
    omega
  rw [e, Nat.card_Icc]
  omega

theorem minSumLe {P K : ℕ} (a a' : Fin P → ℕ) (h : ∀ j, a j ≤ K) : ∑ j, min (a j) (a' j) ≤ K * P := by
  calc ∑ j, min (a j) (a' j) ≤ ∑ _j : Fin P, K := Finset.sum_le_sum (fun j _ => (min_le_left _ _).trans (h j))
    _ = K * P := by simp [mul_comm]

theorem scoreCore [∀ Q : Prop, Decidable Q] (n : ℕ) (b : Fin n)
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (K : ℕ)
    (F : Fin (2^(n-1)) → Finset (Fin K)) (H : Finset (Fin K))
    (valid : ℕ → (Finset (Fin n) → ℕ) → Prop) (hv : ∀ D w, valid D w ↔ ∀ j, D ≤ pm w j) :
    let lo := fun j : Fin (2^(n-1)) => (row j).val
    let hi := fun j : Fin (2^(n-1)) => insert b (lo j)
    let block := fun c : Finset (Fin (2^(n-1))) => c.image lo ∪ (Finset.univ \ c).image hi
    let C := fun i : Fin K => Finset.univ.filter (fun j : Fin (2^(n-1)) => i ∈ F j)
    let w := fun x : Finset (Fin n) => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
    ((Finset.Icc 1 (K*2^(n-1))).filter (fun d => valid d w)).card =
      ∑ j, min (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ F j)).card
        (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ F j)).card := by
  intro lo hi block C w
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
  have hlo : ∀ j, w (row j).val = (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ F j)).card := by
    intro j
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rw [memLo j (C i)]
    simp [C]
  have hhi : ∀ j, w (insert b (row j).val) = (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ F j)).card := by
    intro j
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rw [memHi j (C i)]
    simp [C]
  have hsum : ∀ j, (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ F j)).card +
      (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ F j)).card = (Finset.univ.filter (fun i : Fin K => i ∉ H)).card := by
    intro j
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact h2.2 h1.2
  have hhi' : ∀ j, w (@insert _ _ (@Finset.instInsert _ (instDecidableEqFin n)) b (row j).val) =
      (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ F j)).card := by
    intro j
    refine Eq.trans ?_ (hhi j)
    congr 1
    ext y
    simp
  have key := fun D => pmPool b row w _ _ _ D hlo hhi' hsum
  apply iccFilter
  · apply minSumLe
    intro j
    exact (Finset.card_filter_le _ _).trans (by simp)
  · intro d
    rw [hv]
    exact key d

section Core
variable {P K : ℕ}

def psi (h s : ℕ) : ℕ := max s (h-1-s)

def val (X H : Finset (Fin K)) : ℕ :=
  min (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ X)).card (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ X)).card

def sc (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) : ℕ := ∑ j, val (F j) H

def cnt (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) (S : Finset (Fin K)) : ℕ := (A.filter (fun j => F j = S)).card

def nu (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) (S : Finset (Fin K)) : ℤ := (cnt A F S : ℤ) - cnt A G S

def sh (ν : Finset (Fin K) → ℤ) (T : Finset (Fin K)) : ℤ := ∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), ν S

def gcl (ν : Finset (Fin K) → ℤ) (H U : Finset (Fin K)) : ℤ := ∑ S ∈ Finset.univ.filter (fun S => S ∩ H = U), ν S

def cc (h : ℕ) : ℤ := ∑ s ∈ Finset.range (h+1), (-1:ℤ)^(h-s) * ((h.choose s : ℕ) : ℤ) * ((max s (h-1-s) : ℕ) : ℤ)

def isBank (k : ℕ) (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) : Prop :=
  (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅

theorem arVal (k K h s u : ℕ) (hK : K = 2*k+1) (hs : s ≤ k) (hu : u + s = h + k) (huK : u ≤ K) :
    ((min (k - s) (K - u) : ℕ) : ℤ) = (k : ℤ) - ((max s (h-1-s) : ℕ) : ℤ) := by
  omega

theorem valForm (k : ℕ) (hK : K = 2*k+1) (X H : Finset (Fin K)) (hX : X.card = k) :
    (val X H : ℤ) = (k : ℤ) - (psi H.card (X ∩ H).card : ℤ) := by
  have e1 : Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ X) = X \ H := by
    ext i; simp [and_comm]
  have e2 : Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ X) = Finset.univ \ (H ∪ X) := by
    ext i; simp
  have c1 : (X \ H).card + (X ∩ H).card = X.card := Finset.card_sdiff_add_card_inter X H
  have c2 : (Finset.univ \ (H ∪ X)).card = K - (H ∪ X).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have c3 : (H ∪ X).card + (H ∩ X).card = H.card + X.card := Finset.card_union_add_card_inter H X
  have c4 : (H ∪ X).card ≤ K := by
    have := Finset.card_le_univ (H ∪ X); simpa using this
  have c5 : H ∩ X = X ∩ H := Finset.inter_comm H X
  have c6 : (X ∩ H).card ≤ k := hX ▸ Finset.card_le_card Finset.inter_subset_left
  unfold val psi
  rw [e1, e2, c2]
  have hsd : (X \ H).card = k - (X ∩ H).card := by omega
  rw [hsd]
  rw [c5] at c3
  exact arVal k K H.card (X ∩ H).card (H ∪ X).card hK c6 (by omega) c4

theorem val0 (H : Finset (Fin K)) : val (∅ : Finset (Fin K)) H = 0 := by
  unfold val; simp

theorem fiber (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) (f : Finset (Fin K) → ℤ) :
    ∑ j ∈ A, f (F j) = ∑ S, (cnt A F S : ℤ) * f S := by
  rw [← Finset.sum_fiberwise' A F f]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

theorem fiberDiff (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) (f : Finset (Fin K) → ℤ) :
    ∑ j ∈ A, f (F j) - ∑ j ∈ A, f (G j) = ∑ S, nu A F G S * f S := by
  rw [fiber, fiber, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  unfold nu
  ring

theorem shNu (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) (T : Finset (Fin K)) :
    sh (nu A F G) T = ((A.filter (fun j => T ⊆ F j)).card : ℤ) - (A.filter (fun j => T ⊆ G j)).card := by
  unfold sh
  rw [Finset.sum_filter]
  rw [show (∑ S, if T ⊆ S then nu A F G S else 0) = ∑ S, nu A F G S * (if T ⊆ S then (1:ℤ) else 0) from by
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp]
  rw [← fiberDiff]
  simp [Finset.sum_boole]

theorem shEmpty (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) :
    sh (nu A F G) ∅ = 0 := by
  rw [shNu]
  simp

theorem scZ (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) (hF : isBank k A F)
    (H : Finset (Fin K)) :
    (sc F H : ℤ) = ∑ j ∈ A, ((k : ℤ) - (psi H.card (F j ∩ H).card : ℤ)) := by
  unfold sc
  push_cast
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · apply Finset.sum_congr rfl
    intro j hj
    exact valForm k hK (F j) H (hF.1 j hj)
  · intro j _ hj
    rw [hF.2 j hj, val0]
    rfl

theorem regroup (ν : Finset (Fin K) → ℤ) (H : Finset (Fin K)) (φ : Finset (Fin K) → ℤ) :
    ∑ S, ν S * φ (S ∩ H) = ∑ U ∈ H.powerset, gcl ν H U * φ U := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := H.powerset) (g := fun S => S ∩ H)
    (fun S _ => Finset.mem_powerset.mpr Finset.inter_subset_right)]
  apply Finset.sum_congr rfl
  intro U _
  unfold gcl
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [Finset.mem_filter] at hS
  rw [hS.2]

theorem gclSplit (ν : Finset (Fin K) → ℤ) (R U : Finset (Fin K)) (u : Fin K) (hu : u ∈ R) (huU : u ∉ U)
    (hUR : U ⊆ R) : gcl ν (R.erase u) U = gcl ν R U + gcl ν R (insert u U) := by
  unfold gcl
  rw [← Finset.sum_union]
  · apply Finset.sum_congr
    · ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_cases hS : u ∈ S
        · right
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hx : x = u
            · left; exact hx
            · right; rw [← h]; simp [h1, h2, hx]
          · rintro (hx | hx)
            · rw [hx]; exact ⟨hS, hu⟩
            · have : x ∈ S ∩ R.erase u := h ▸ hx
              simp at this
              exact ⟨this.1, this.2.2⟩
        · left
          ext x
          simp only [Finset.mem_inter]
          constructor
          · rintro ⟨h1, h2⟩
            have hx : x ≠ u := fun e => hS (e ▸ h1)
            rw [← h]; simp [h1, h2, hx]
          · intro hx
            have : x ∈ S ∩ R.erase u := h ▸ hx
            simp at this
            exact ⟨this.1, this.2.2⟩
      · rintro (h | h)
        · rw [← h]
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            refine ⟨h1, ?_, h3⟩
            intro hxu
            rw [hxu] at h1 h3
            have : u ∈ S ∩ R := Finset.mem_inter.mpr ⟨h1, h3⟩
            rw [h] at this
            exact huU this
        · ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have : x ∈ S ∩ R := Finset.mem_inter.mpr ⟨h1, h3⟩
            rw [h] at this
            rcases Finset.mem_insert.mp this with e | e
            · exact absurd e h2
            · exact e
          · intro hx
            have : x ∈ insert u U := Finset.mem_insert_of_mem hx
            rw [← h] at this
            simp only [Finset.mem_inter] at this
            exact ⟨this.1, fun e => huU (e ▸ hx), this.2⟩
    · intro _ _; rfl
  · rw [Finset.disjoint_filter]
    intro S _ h1 h2
    have : u ∈ S ∩ R := by rw [h2]; exact Finset.mem_insert_self u U
    rw [h1] at this
    exact huU this

theorem gclTop (ν : Finset (Fin K) → ℤ) (H : Finset (Fin K)) : gcl ν H H = sh ν H := by
  unfold gcl sh
  apply Finset.sum_congr
  · ext S; simp [Finset.inter_eq_right]
  · intro _ _; rfl

theorem gclZero (ν : Finset (Fin K) → ℤ) : ∀ (m : ℕ) (R U : Finset (Fin K)), (R \ U).card = m →
    (∀ T ⊆ R, sh ν T = 0) → U ⊆ R → gcl ν R U = 0 := by
  intro m
  induction m with
  | zero =>
    intro R U hm hz hUR
    have : R = U := by
      apply Finset.Subset.antisymm _ hUR
      intro x hx
      by_contra hxU
      have : x ∈ R \ U := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      rw [Finset.card_eq_zero.mp hm] at this
      exact absurd this (Finset.notMem_empty x)
    subst this
    rw [gclTop]
    exact hz R (Finset.Subset.refl R)
  | succ m ih =>
    intro R U hm hz hUR
    obtain ⟨u, hu⟩ : (R \ U).Nonempty := Finset.card_pos.mp (by omega)
    have hu1 := (Finset.mem_sdiff.mp hu).1
    have hu2 := (Finset.mem_sdiff.mp hu).2
    have split := gclSplit ν R U u hu1 hu2 hUR
    have a1 : gcl ν (R.erase u) U = 0 := by
      apply ih
      · have : (R.erase u) \ U = (R \ U).erase u := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem hu, hm]; rfl
      · intro T hT; exact hz T (hT.trans (Finset.erase_subset u R))
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hu2 (e ▸ hx), hUR hx⟩
    have a2 : gcl ν R (insert u U) = 0 := by
      apply ih
      · have : R \ insert u U = (R \ U).erase u := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [this, Finset.card_erase_of_mem hu, hm]; rfl
      · exact hz
      · exact Finset.insert_subset hu1 hUR
    rw [a1, a2] at split
    omega

theorem cls (ν : Finset (Fin K) → ℤ) (H : Finset (Fin K)) (hz : ∀ T ⊂ H, sh ν T = 0) :
    ∀ (m : ℕ) (U : Finset (Fin K)), (H \ U).card = m → U ⊆ H → gcl ν H U = (-1:ℤ)^m * sh ν H := by
  intro m
  induction m with
  | zero =>
    intro U hm hUH
    have : H = U := by
      apply Finset.Subset.antisymm _ hUH
      intro x hx
      by_contra hxU
      have : x ∈ H \ U := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      rw [Finset.card_eq_zero.mp hm] at this
      exact absurd this (Finset.notMem_empty x)
    subst this
    rw [gclTop]
    ring
  | succ m ih =>
    intro U hm hUH
    obtain ⟨u, hu⟩ : (H \ U).Nonempty := Finset.card_pos.mp (by omega)
    have hu1 := (Finset.mem_sdiff.mp hu).1
    have hu2 := (Finset.mem_sdiff.mp hu).2
    have split := gclSplit ν H U u hu1 hu2 hUH
    have a1 : gcl ν (H.erase u) U = 0 := by
      apply gclZero ν _ (H.erase u) U rfl
      · intro T hT
        apply hz T
        exact Finset.ssubset_of_subset_of_ssubset hT (Finset.erase_ssubset hu1)
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hu2 (e ▸ hx), hUH hx⟩
    have a2 : gcl ν H (insert u U) = (-1:ℤ)^m * sh ν H := by
      apply ih
      · have : H \ insert u U = (H \ U).erase u := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [this, Finset.card_erase_of_mem hu, hm]; rfl
      · exact Finset.insert_subset hu1 hUH
    rw [a1, a2] at split
    rw [pow_succ]
    linarith

theorem diffMain (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (H : Finset (Fin K))
    (hz : ∀ T ⊂ H, sh (nu A F G) T = 0) :
    (sc F H : ℤ) - sc G H = -(sh (nu A F G) H * cc H.card) := by
  rw [scZ k hK A F hF, scZ k hK A G hG]
  have e : ∑ j ∈ A, ((k : ℤ) - (psi H.card (F j ∩ H).card : ℤ)) - ∑ j ∈ A, ((k : ℤ) - (psi H.card (G j ∩ H).card : ℤ))
      = -(∑ j ∈ A, (psi H.card (F j ∩ H).card : ℤ) - ∑ j ∈ A, (psi H.card (G j ∩ H).card : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  rw [e, fiberDiff A F G (fun S => (psi H.card (S ∩ H).card : ℤ))]
  rw [regroup (nu A F G) H (fun U => (psi H.card U.card : ℤ))]
  congr 1
  have e2 : ∀ U ∈ H.powerset, gcl (nu A F G) H U * (psi H.card U.card : ℤ) =
      sh (nu A F G) H * ((-1:ℤ)^(H.card - U.card) * (psi H.card U.card : ℤ)) := by
    intro U hU
    have hUH := Finset.mem_powerset.mp hU
    rw [cls (nu A F G) H hz (H.card - U.card) U (Finset.card_sdiff_of_subset hUH) hUH]
    ring
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_powerset_apply_card (fun m => (-1:ℤ)^(H.card - m) * (psi H.card m : ℤ))]
  unfold cc psi
  apply Finset.sum_congr rfl
  intro s _
  rw [nsmul_eq_mul]
  ring

end Core

section CoreD
variable {P K : ℕ}

theorem ccNe (h : ℕ) (hh : 1 ≤ h) : cc h ≠ 0 := cNe h hh

theorem castEq (a b : ℕ) (h : (a : ℤ) - b = 0) : a = b := by omega

theorem strength (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ)
    (hb : ∀ H : Finset (Fin K), H.card < r → sc F H = sc G H) :
    ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0 := by
  intro T
  induction' hT : T.card using Nat.strong_induction_on with m ih generalizing T
  intro hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · have : T = ∅ := Finset.card_eq_zero.mp (hT.trans h0)
    subst this
    exact shEmpty A F G
  · have hz : ∀ T' ⊂ T, sh (nu A F G) T' = 0 := by
      intro T' hT'
      have hc := Finset.card_lt_card hT'
      exact ih T'.card (hT ▸ hc) T' rfl (by omega)
    have d := diffMain k hK A F G hF hG T hz
    rw [hb T (hT ▸ hm), sub_self] at d
    have hc := ccNe T.card (by omega)
    have : sh (nu A F G) T * cc T.card = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hc

theorem beforeOf (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ)
    (hz : ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0) :
    ∀ H : Finset (Fin K), H.card < r → sc F H = sc G H := by
  intro H hH
  have d := diffMain k hK A F G hF hG H (fun T hT => hz T ((Finset.card_lt_card hT).trans hH))
  rw [hz H hH, zero_mul, neg_zero] at d
  exact castEq _ _ d

theorem topIff (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ) (hr : 1 ≤ r)
    (hz : ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0)
    (H : Finset (Fin K)) (hH : H.card = r) :
    sc F H = sc G H ↔ sh (nu A F G) H = 0 := by
  have d := diffMain k hK A F G hF hG H (fun T hT => hz T (hH ▸ Finset.card_lt_card hT))
  have hc := ccNe H.card (by omega)
  constructor
  · intro e
    rw [e, sub_self] at d
    have : sh (nu A F G) H * cc H.card = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hc
  · intro e
    rw [e, zero_mul, neg_zero] at d
    exact castEq _ _ d

def tog {α : Type} [DecidableEq α] (a : α) (U : Finset α) : Finset α := if a ∈ U then U.erase a else insert a U

theorem togTog {α : Type} [DecidableEq α] (a : α) (U : Finset α) : tog a (tog a U) = U := by
  unfold tog
  by_cases h : a ∈ U
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

theorem togSub {α : Type} [DecidableEq α] (X : Finset α) (a : α) (ha : a ∈ X) (U : Finset α) (hU : U ⊆ X) :
    tog a U ⊆ X := by
  unfold tog
  split_ifs
  · exact (Finset.erase_subset a U).trans hU
  · exact Finset.insert_subset ha hU

theorem togCard {α : Type} [DecidableEq α] (a : α) (U : Finset α) :
    (a ∈ U ∧ (tog a U).card + 1 = U.card) ∨ (a ∉ U ∧ (tog a U).card = U.card + 1) := by
  unfold tog
  by_cases h : a ∈ U
  · left; rw [if_pos h]; exact ⟨h, Finset.card_erase_add_one h⟩
  · right; rw [if_neg h]; exact ⟨h, Finset.card_insert_of_notMem h⟩

theorem halfQ {α : Type} [DecidableEq α] (X : Finset α) (a : α) (ha : a ∈ X) (Q : Finset α → Prop)
    [DecidablePred Q] (hQ : ∀ U ⊆ X, Q (tog a U) ↔ ¬ Q U) :
    (X.powerset.filter Q).card = 2^(X.card - 1) := by
  have c1 : (X.powerset.filter Q).card = (X.powerset.filter (fun U => ¬ Q U)).card := by
    apply Finset.card_nbij' (tog a) (tog a)
    · intro U hU
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hU ⊢
      exact ⟨togSub X a ha U hU.1, fun h => ((hQ U hU.1).mp h) hU.2⟩
    · intro U hU
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hU ⊢
      refine ⟨togSub X a ha U hU.1, ?_⟩
      exact (hQ U hU.1).mpr hU.2
    · intro U _; exact togTog a U
    · intro U _; exact togTog a U
  have c2 := Finset.card_filter_add_card_filter_not (s := X.powerset) Q
  rw [Finset.card_powerset] at c2
  have hn : 1 ≤ X.card := Finset.card_pos.mpr ⟨a, ha⟩
  have c3 : 2^X.card = 2 * 2^(X.card - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem bigA (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ) (hr : 1 ≤ r)
    (hz : ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0)
    (H : Finset (Fin K)) (hH : H.card = r) (hne : sh (nu A F G) H ≠ 0) : 2^(r-1) ≤ A.card := by
  set d := sh (nu A F G) H with hd
  obtain ⟨a, ha⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
  let Q := fun U : Finset (Fin K) => 0 < (-1:ℤ)^(H.card - U.card) * d
  have hQ : ∀ U ⊆ H, Q (tog a U) ↔ ¬ Q U := by
    intro U hU
    have hsub := togSub H a ha U hU
    have hcU := Finset.card_le_card hU
    have hct := Finset.card_le_card hsub
    have flip : (-1:ℤ)^(H.card - (tog a U).card) = -((-1:ℤ)^(H.card - U.card)) := by
      rcases togCard a U with ⟨_, h⟩ | ⟨_, h⟩
      · rw [show H.card - (tog a U).card = (H.card - U.card) + 1 by omega, pow_succ]; ring
      · rw [show H.card - U.card = (H.card - (tog a U).card) + 1 by omega, pow_succ]; ring
    have hx : (-1:ℤ)^(H.card - U.card) * d ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
    simp only [Q, flip]
    constructor
    · intro h1 h2; linarith
    · intro h1
      have : (-1:ℤ)^(H.card - U.card) * d < 0 := lt_of_le_of_ne (not_lt.mp h1) hx
      linarith
  have hcard : (H.powerset.filter Q).card = 2^(r-1) := by rw [halfQ H a ha Q hQ, hH]
  have hsub : H.powerset.filter Q ⊆ A.image (fun j => F j ∩ H) := by
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_powerset] at hU
    have hU' := hU.2
    simp only [Q] at hU'
    have g := cls (nu A F G) H (fun T hT => hz T (hH ▸ Finset.card_lt_card hT)) (H.card - U.card) U
      (Finset.card_sdiff_of_subset hU.1) hU.1
    rw [← hd] at g
    rw [← g] at hU'
    unfold gcl at hU'
    obtain ⟨S, hS, hpos⟩ : ∃ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S ∩ H = U), 0 < nu A F G S := by
      by_contra hc
      push_neg at hc
      have := Finset.sum_nonpos hc
      linarith
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hcnt : 0 < cnt A F S := by
      unfold nu at hpos
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcnt
    simp only [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, by rw [hj.2, hS]⟩
  calc 2^(r-1) = (H.powerset.filter Q).card := hcard.symm
    _ ≤ (A.image (fun j => F j ∩ H)).card := Finset.card_le_card hsub
    _ ≤ A.card := Finset.card_image_le

end CoreD

section Build
variable {P K : ℕ}

def boxE {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) : Finset (Finset (Fin K)) :=
  Finset.univ.image (fun s : Fin r → Bool => Finset.univ.image (fun i : Fin r => e (i, s i)))

def Tv {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (V : Finset (Fin r)) : Finset (Fin K) :=
  Finset.univ.image (fun i : Fin r => e (i, decide (i ∈ V)))

def ind (T Y : Finset (Fin K)) : ℤ := if T ⊆ Y then 1 else 0

def Dd {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z T : Finset (Fin K)) : ℤ :=
  ∑ V : Finset (Fin r), (-1:ℤ)^V.card * ind T (Tv e V ∪ Z)

theorem tvCard {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (s : Fin r → Bool) :
    (Finset.univ.image (fun i : Fin r => e (i, s i))).card = r := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    have := e.injective h
    simp only [Prod.mk.injEq] at this
    exact this.1

theorem memX {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (V : Finset (Fin r)) (x : Fin K) :
    x ∈ Tv e V ∪ Z ↔ x ∈ Z ∨ ∃ i, e (i, decide (i ∈ V)) = x := by
  unfold Tv
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  tauto

theorem eInX {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (hZ : ∀ p, e p ∉ Z)
    (V : Finset (Fin r)) (i : Fin r) (b : Bool) : e (i, b) ∈ Tv e V ∪ Z ↔ b = decide (i ∈ V) := by
  rw [memX]
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact absurd h (hZ _)
    · have := e.injective hj
      simp only [Prod.mk.injEq] at this
      rw [← this.1]; exact this.2.symm
  · intro h
    right
    exact ⟨i, by rw [h]⟩

theorem togMem {r : ℕ} (i j : Fin r) (hij : j ≠ i) (V : Finset (Fin r)) : (j ∈ tog i V ↔ j ∈ V) := by
  unfold tog
  split_ifs
  · simp [Finset.mem_erase, hij]
  · simp [Finset.mem_insert, hij]

theorem indTog {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z T : Finset (Fin K)) (i : Fin r)
    (h1 : e (i, true) ∉ T) (h0 : e (i, false) ∉ T) (V : Finset (Fin r)) :
    ind T (Tv e (tog i V) ∪ Z) = ind T (Tv e V ∪ Z) := by
  have key : ∀ W : Finset (Fin r), T ⊆ Tv e W ∪ Z → T ⊆ Tv e (tog i W) ∪ Z := by
    intro W hW x hx
    have hxW := hW hx
    rw [memX] at hxW ⊢
    rcases hxW with h | ⟨j, hj⟩
    · left; exact h
    · right
      have hji : j ≠ i := by
        rintro rfl
        cases hb : decide (j ∈ W)
        · rw [hb] at hj; exact h0 (hj ▸ hx)
        · rw [hb] at hj; exact h1 (hj ▸ hx)
      refine ⟨j, ?_⟩
      rw [← hj]
      congr 2
      exact decide_eq_decide.mpr (togMem i j hji W)
  unfold ind
  by_cases h : T ⊆ Tv e V ∪ Z
  · rw [if_pos (key V h), if_pos h]
  · have : ¬ T ⊆ Tv e (tog i V) ∪ Z := fun h' => h (by have := key _ h'; rwa [togTog] at this)
    rw [if_neg this, if_neg h]

theorem ddZero {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z T : Finset (Fin K)) (i : Fin r)
    (h1 : e (i, true) ∉ T) (h0 : e (i, false) ∉ T) : Dd e Z T = 0 := by
  have hs : Dd e Z T = -Dd e Z T := by
    unfold Dd
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_nbij' (tog i) (tog i)
    · intro V _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro V _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro V _; exact togTog i V
    · intro V _; exact togTog i V
    · intro V _
      rw [indTog e Z T i h1 h0 V]
      rcases togCard i V with ⟨_, h⟩ | ⟨_, h⟩
      · rw [← h, pow_succ]; ring
      · rw [h, pow_succ]; ring
  linarith

theorem untouched {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (T : Finset (Fin K)) (hT : T.card < r) :
    ∃ i, e (i, true) ∉ T ∧ e (i, false) ∉ T := by
  by_contra hc
  push_neg at hc
  have hb : ∀ i, ∃ b, e (i, b) ∈ T := by
    intro i
    by_cases h : e (i, true) ∈ T
    · exact ⟨true, h⟩
    · exact ⟨false, hc i h⟩
  choose s hs using hb
  have hsub : Finset.univ.image (fun i : Fin r => e (i, s i)) ⊆ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hs i
  have := Finset.card_le_card hsub
  rw [tvCard] at this
  omega

theorem ddBox {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (hZ : ∀ p, e p ∉ Z)
    (H : Finset (Fin K)) (hH : H.card = r) (hne : Dd e Z H ≠ 0) : H ∈ boxE e := by
  have hall : ∀ i, ∃ b, e (i, b) ∈ H := by
    intro i
    by_contra hc
    push_neg at hc
    exact hne (ddZero e Z H i (hc true) (hc false))
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin r), H ⊆ Tv e V ∪ Z := by
    by_contra hc
    push_neg at hc
    apply hne
    unfold Dd
    apply Finset.sum_eq_zero
    intro V _
    unfold ind
    rw [if_neg (hc V), mul_zero]
  have hT : Tv e V ⊆ H := by
    intro x hx
    unfold Tv at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb⟩ := hall i
    have := (eInX e Z hZ V i b).mp (hV hb)
    rw [← this]; exact hb
  have heq : Tv e V = H := Finset.eq_of_subset_of_card_le hT (by unfold Tv; rw [tvCard, hH])
  unfold boxE
  rw [Finset.mem_image]
  exact ⟨fun i => decide (i ∈ V), Finset.mem_univ _, heq⟩

theorem ddH0 {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (hZ : ∀ p, e p ∉ Z) :
    Dd e Z (Tv e ∅) = 1 := by
  unfold Dd
  rw [Finset.sum_eq_single (∅ : Finset (Fin r))]
  · unfold ind
    rw [if_pos Finset.subset_union_left]
    simp
  · intro V _ hV
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hV
    have : ¬ Tv e ∅ ⊆ Tv e V ∪ Z := by
      intro h
      have hx : e (i, false) ∈ Tv e ∅ := by
        unfold Tv
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp⟩
      have := (eInX e Z hZ V i false).mp (h hx)
      simp [hi] at this
    unfold ind
    rw [if_neg this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem xCard {r k : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (hZ : ∀ p, e p ∉ Z)
    (hZc : Z.card = k - r) (hrk : r ≤ k) (V : Finset (Fin r)) : (Tv e V ∪ Z).card = k := by
  rw [Finset.card_union_of_disjoint]
  · unfold Tv; rw [tvCard, hZc]; omega
  · rw [Finset.disjoint_left]
    intro x hx hxZ
    unfold Tv at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hZ _ hxZ

theorem evCard (r : ℕ) (hr : 1 ≤ r) :
    ((Finset.univ : Finset (Finset (Fin r))).filter (fun V => Even V.card)).card = 2^(r-1) := by
  have a0 : (⟨0, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
  have h := halfQ (Finset.univ : Finset (Fin r)) ⟨0, by omega⟩ a0 (fun V => Even V.card) (by
    intro U _
    rcases togCard (⟨0, by omega⟩ : Fin r) U with ⟨_, h⟩ | ⟨_, h⟩
    · rw [← h, Nat.even_add_one, not_not]
    · rw [h, Nat.even_add_one])
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem sumSplitSign {r : ℕ} (g : Finset (Fin r) → ℤ) :
    ∑ V : Finset (Fin r), (-1:ℤ)^V.card * g V =
      ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => Even V.card), g V -
      ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => ¬ Even V.card), g V := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun V : Finset (Fin r) => Even V.card)]
  have e1 : ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => Even V.card), (-1:ℤ)^V.card * g V =
      ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => Even V.card), g V := by
    apply Finset.sum_congr rfl
    intro V hV
    simp only [Finset.mem_filter] at hV
    rw [hV.2.neg_one_pow, one_mul]
  have e2 : ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => ¬ Even V.card), (-1:ℤ)^V.card * g V =
      -∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => ¬ Even V.card), g V := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro V hV
    simp only [Finset.mem_filter] at hV
    rw [(Nat.not_even_iff_odd.mp hV.2).neg_one_pow]
    ring
  rw [e1, e2]
  ring

theorem build (k r : ℕ) (hK : K = 2*k+1) (hr : 1 ≤ r) (hrk : r ≤ k) (e : (Fin r × Bool) ↪ Fin K)
    (A : Finset (Fin P)) (hA : 2^(r-1) ≤ A.card) :
    ∃ F G : Fin P → Finset (Fin K), isBank k A F ∧ isBank k A G ∧
      (∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0) ∧
      (∀ H : Finset (Fin K), H.card = r → sh (nu A F G) H ≠ 0 → H ∈ boxE e) ∧
      sh (nu A F G) (Tv e ∅) ≠ 0 := by
  obtain ⟨Z, hZs, hZc⟩ : ∃ Z ⊆ Finset.univ \ Finset.univ.image e, Z.card = k - r := by
    apply Finset.exists_subset_card_eq
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    omega
  have hZ : ∀ p, e p ∉ Z := by
    intro p hp
    have := hZs hp
    simp at this
  set Ev := (Finset.univ : Finset (Finset (Fin r))).filter (fun V => Even V.card) with hEv
  have hEvc := evCard r hr
  obtain ⟨A', hA's, hA'c⟩ := Finset.exists_subset_card_eq hA
  have hcardEq : Fintype.card A' = Fintype.card Ev := by
    rw [Fintype.card_coe, Fintype.card_coe, hA'c, ← hEvc]
  let β : A' ≃ Ev := Fintype.equivOfCardEq hcardEq
  let a0 : Fin r := ⟨0, by omega⟩
  let X := fun V : Finset (Fin r) => Tv e V ∪ Z
  let F := fun j : Fin P => if h : j ∈ A' then X (β ⟨j, h⟩).1 else if j ∈ A then X ∅ else ∅
  let G := fun j : Fin P => if h : j ∈ A' then X (tog a0 (β ⟨j, h⟩).1) else if j ∈ A then X ∅ else ∅
  have hFb : isBank k A F := by
    constructor
    · intro j hj
      simp only [F]
      split_ifs
      · exact xCard e Z hZ hZc hrk _
      · exact xCard e Z hZ hZc hrk _
    · intro j hj
      simp only [F]
      have : j ∉ A' := fun h => hj (hA's h)
      rw [dif_neg this, if_neg hj]
  have hGb : isBank k A G := by
    constructor
    · intro j hj
      simp only [G]
      split_ifs
      · exact xCard e Z hZ hZc hrk _
      · exact xCard e Z hZ hZc hrk _
    · intro j hj
      simp only [G]
      have : j ∉ A' := fun h => hj (hA's h)
      rw [dif_neg this, if_neg hj]
  have hsh : ∀ T, sh (nu A F G) T = Dd e Z T := by
    intro T
    rw [shNu, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sdiff hA's, ← Finset.sum_sdiff hA's (f := fun j => if T ⊆ G j then (1:ℤ) else 0)]
    have rest : ∑ j ∈ A \ A', (if T ⊆ F j then (1:ℤ) else 0) = ∑ j ∈ A \ A', (if T ⊆ G j then (1:ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h1 : j ∉ A' := (Finset.mem_sdiff.mp hj).2
      simp only [F, G, dif_neg h1]
    rw [rest]
    have mainF : ∑ j ∈ A', (if T ⊆ F j then (1:ℤ) else 0) = ∑ V ∈ Ev, ind T (X V) := by
      rw [← Finset.sum_coe_sort A', ← Finset.sum_coe_sort Ev]
      rw [← Equiv.sum_comp β (fun V => ind T (X V.1))]
      apply Finset.sum_congr rfl
      intro j _
      simp only [F, dif_pos j.2]
      rfl
    have mainG : ∑ j ∈ A', (if T ⊆ G j then (1:ℤ) else 0) = ∑ V ∈ Ev, ind T (X (tog a0 V)) := by
      rw [← Finset.sum_coe_sort A', ← Finset.sum_coe_sort Ev]
      rw [← Equiv.sum_comp β (fun V => ind T (X (tog a0 V.1)))]
      apply Finset.sum_congr rfl
      intro j _
      simp only [G, dif_pos j.2]
      rfl
    have odd : ∑ V ∈ Ev, ind T (X (tog a0 V)) =
        ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => ¬ Even V.card), ind T (X V) := by
      apply Finset.sum_nbij' (tog a0) (tog a0)
      · intro V hV
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Ev] at hV ⊢
        rcases togCard a0 V with ⟨_, h⟩ | ⟨_, h⟩
        · rw [← h, Nat.even_add_one] at hV; exact hV
        · rw [h, Nat.even_add_one, not_not]; exact hV
      · intro V hV
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Ev] at hV ⊢
        rcases togCard a0 V with ⟨_, h⟩ | ⟨_, h⟩
        · rw [← h, Nat.even_add_one, not_not] at hV; exact hV
        · rw [h, Nat.even_add_one]; exact hV
      · intro V _; exact togTog a0 V
      · intro V _; exact togTog a0 V
      · intro V _; rfl
    have : ∀ (x y z : ℤ), (z + x) - (z + y) = x - y := by intros; ring
    rw [this, mainF, mainG, odd]
    unfold Dd
    rw [sumSplitSign]
  refine ⟨F, G, hFb, hGb, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, h1, h0⟩ := untouched e T hT
    rw [hsh]
    exact ddZero e Z T i h1 h0
  · intro H hH hne
    rw [hsh] at hne
    exact ddBox e Z hZ H hH hne
  · rw [hsh, ddH0 e Z hZ]
    norm_num

end Build

section Exact
variable {P K : ℕ}

theorem affine {α : Type} [DecidableEq α] (H : Finset α) (b : Finset α → ℤ)
    (hq : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ∀ U ⊆ H, i ∉ U → j ∉ U →
      b (insert i (insert j U)) + b U = b (insert i U) + b (insert j U)) :
    ∀ U ⊆ H, b U = b ∅ + ∑ i ∈ U, (b {i} - b ∅) := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hU
    rcases Finset.eq_empty_or_nonempty U with h0 | ⟨i, hi⟩
    · subst h0; simp
    rcases Finset.eq_empty_or_nonempty (U.erase i) with h1 | ⟨j, hj⟩
    · have : U = {i} := by rw [← Finset.insert_erase hi, h1]; rfl
      rw [this, Finset.sum_singleton]; ring
    have hji := (Finset.mem_erase.mp hj).1
    have hjU := (Finset.mem_erase.mp hj).2
    set V := (U.erase i).erase j with hV
    have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hjV : j ∉ V := Finset.notMem_erase _ _
    have e1 : insert j V = U.erase i := Finset.insert_erase hj
    have e2 : insert i (insert j V) = U := by rw [e1, Finset.insert_erase hi]
    have hVU : V ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have s2 : insert i V ⊂ U := by
      refine ⟨Finset.insert_subset hi hVU, fun h => ?_⟩
      rcases Finset.mem_insert.mp (h hjU) with h | h
      · exact hji h
      · exact hjV h
    have s1 : insert j V ⊂ U := e1 ▸ Finset.erase_ssubset hi
    have s0 : V ⊂ U := Finset.ssubset_of_subset_of_ssubset (Finset.subset_insert j V) s1
    have q := hq i (hU hi) j (hU hjU) (Ne.symm hji) V (hVU.trans hU) hiV hjV
    rw [e2] at q
    have a0 := ih V s0 (hVU.trans hU)
    have a1 := ih _ s1 (s1.subset.trans hU)
    have a2 := ih _ s2 (s2.subset.trans hU)
    have hi' : i ∉ insert j V := by
      rw [e1]; exact Finset.notMem_erase _ _
    have f1 : ∑ x ∈ insert j V, (b {x} - b ∅) = (b {j} - b ∅) + ∑ x ∈ V, (b {x} - b ∅) :=
      Finset.sum_insert hjV
    have f2 : ∑ x ∈ insert i V, (b {x} - b ∅) = (b {i} - b ∅) + ∑ x ∈ V, (b {x} - b ∅) :=
      Finset.sum_insert hiV
    have f3 : ∑ x ∈ U, (b {x} - b ∅) = (b {i} - b ∅) + ∑ x ∈ insert j V, (b {x} - b ∅) := by
      conv_lhs => rw [← e2]
      exact Finset.sum_insert hi'
    linarith

theorem columns (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) (H : Finset (Fin K))
    (ε : Finset (Fin K) → ℤ) (hg : ∀ U ⊆ H, gcl (nu A F G) H U = ε U) (hne : ∀ U ⊆ H, ε U ≠ 0)
    (hA : 2 * A.card ≤ 2^H.card) (k : ℕ) (hF : isBank k A F) (hG : isBank k A G) :
    ∃ col : Finset (Fin K) → Finset (Fin K), (∀ U ⊆ H, col U ∩ H = U ∧ (col U).card = k) ∧
      ∀ T, sh (nu A F G) T = ∑ U ∈ H.powerset, ε U * ind T (col U) := by
  let fF := fun U => A.filter (fun j => F j ∩ H = U)
  let fG := fun U => A.filter (fun j => G j ∩ H = U)
  have sums : ∀ (E : Fin P → Finset (Fin K)) (f : Fin P → ℤ),
      ∑ U ∈ H.powerset, ∑ j ∈ A.filter (fun j => E j ∩ H = U), f j = ∑ j ∈ A, f j := by
    intro E f
    exact Finset.sum_fiberwise_of_maps_to
      (fun j _ => Finset.mem_powerset.mpr Finset.inter_subset_right) f
  have diff : ∀ U ⊆ H, ((fF U).card : ℤ) - (fG U).card = ε U := by
    intro U hU
    rw [← hg U hU]
    have h := fiberDiff A F G (fun S => if S ∩ H = U then (1:ℤ) else 0)
    rw [Finset.sum_boole, Finset.sum_boole] at h
    unfold gcl
    rw [Finset.sum_filter]
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> simp
  have one : ∀ U ⊆ H, (fF U).card + (fG U).card = 1 := by
    have low : ∀ U ∈ H.powerset, 1 ≤ (fF U).card + (fG U).card := by
      intro U hU
      have h1 := diff U (Finset.mem_powerset.mp hU)
      have h2 := hne U (Finset.mem_powerset.mp hU)
      omega
    have tot : ∑ U ∈ H.powerset, ((fF U).card + (fG U).card) = 2 * A.card := by
      have a : ∀ E : Fin P → Finset (Fin K),
          ∑ U ∈ H.powerset, (A.filter (fun j => E j ∩ H = U)).card = A.card := by
        intro E
        exact (Finset.card_eq_sum_card_fiberwise
          (fun j _ => Finset.mem_powerset.mpr Finset.inter_subset_right)).symm
      rw [Finset.sum_add_distrib]
      simp only [fF, fG]
      rw [a F, a G]
      omega
    intro U hU
    by_contra hc
    have hU' := Finset.mem_powerset.mpr hU
    have : ∑ U ∈ H.powerset, 1 < ∑ U ∈ H.powerset, ((fF U).card + (fG U).card) := by
      refine Finset.sum_lt_sum low ⟨U, hU', ?_⟩
      have := low U hU'
      omega
    rw [tot, Finset.sum_const, Finset.card_powerset, smul_eq_mul, mul_one] at this
    omega
  have ex : ∀ U, ∃ S : Finset (Fin K), U ⊆ H → (S ∩ H = U ∧ S.card = k) ∧ ∀ f : Finset (Fin K) → ℤ,
      ∑ j ∈ fF U, f (F j) - ∑ j ∈ fG U, f (G j) = ε U * f S := by
    intro U
    by_cases hU : U ⊆ H
    swap
    · exact ⟨∅, fun h => absurd h hU⟩
    have h1 := one U hU
    have h2 := diff U hU
    rcases Nat.eq_zero_or_pos (fF U).card with h0 | hp
    · have g1 : (fG U).card = 1 := by omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp g1
      have hjm : j ∈ fG U := by rw [hj]; exact Finset.mem_singleton_self j
      have hjm' := Finset.mem_filter.mp hjm
      refine ⟨G j, fun _ => ⟨⟨hjm'.2, hG.1 j hjm'.1⟩, fun f => ?_⟩⟩
      have he : ε U = -1 := by omega
      rw [Finset.card_eq_zero.mp h0, hj, Finset.sum_empty, Finset.sum_singleton, he]
      ring
    · have g1 : (fF U).card = 1 := by omega
      have g0 : (fG U).card = 0 := by omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp g1
      have hjm : j ∈ fF U := by rw [hj]; exact Finset.mem_singleton_self j
      have hjm' := Finset.mem_filter.mp hjm
      refine ⟨F j, fun _ => ⟨⟨hjm'.2, hF.1 j hjm'.1⟩, fun f => ?_⟩⟩
      have he : ε U = 1 := by omega
      rw [Finset.card_eq_zero.mp g0, hj, Finset.sum_empty, Finset.sum_singleton, he]
      ring
  choose col hcol using ex
  refine ⟨col, fun U hU => (hcol U hU).1, fun T => ?_⟩
  have e : sh (nu A F G) T = ∑ j ∈ A, ind T (F j) - ∑ j ∈ A, ind T (G j) := by
    rw [fiberDiff A F G (fun S => ind T S)]
    unfold sh ind
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> simp
  rw [e, ← sums F (fun j => ind T (F j)), ← sums G (fun j => ind T (G j)), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro U hU
  exact (hcol U (Finset.mem_powerset.mp hU)).2 (fun S => ind T S)

theorem exactBox (k : ℕ) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ) (hr : 1 ≤ r)
    (hz : ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0)
    (H : Finset (Fin K)) (hH : H.card = r) (hne : sh (nu A F G) H ≠ 0) (hA : A.card ≤ 2^(r-1)) :
    ∃ e : (Fin r × Bool) ↪ Fin K, ∀ T ∈ boxE e, T.card = r ∧ sh (nu A F G) T ≠ 0 := by
  set d := sh (nu A F G) H with hd
  let ε := fun U : Finset (Fin K) => (-1:ℤ)^(H.card - U.card) * d
  have hε : ∀ U, ε U ≠ 0 := fun U => mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
  have hg : ∀ U ⊆ H, gcl (nu A F G) H U = ε U := fun U hU =>
    cls (nu A F G) H (fun T hT => hz T (hH ▸ Finset.card_lt_card hT)) (H.card - U.card) U
      (Finset.card_sdiff_of_subset hU) hU
  have h2A : 2 * A.card ≤ 2^H.card := by
    have : 2^r = 2 * 2^(r-1) := by rw [← pow_succ']; congr 1; omega
    rw [hH]; omega
  obtain ⟨col, hcol, hsh⟩ := columns A F G H ε hg (fun U _ => hε U) h2A k hF hG
  have mem : ∀ U ⊆ H, ∀ i ∈ H, (i ∈ col U ↔ i ∈ U) := by
    intro U hU i hi
    constructor
    · intro h
      rw [← (hcol U hU).1]
      exact Finset.mem_inter.mpr ⟨h, hi⟩
    · intro h
      rw [← (hcol U hU).1] at h
      exact (Finset.mem_inter.mp h).1
  let b := fun (x : Fin K) (U : Finset (Fin K)) => ind {x} (col U)
  have b01 : ∀ x U, b x U = 0 ∨ b x U = 1 := by
    intro x U
    simp only [b, ind]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have quad : ∀ x, x ∉ H → ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ∀ U ⊆ H, i ∉ U → j ∉ U →
      b x (insert i (insert j U)) + b x U = b x (insert i U) + b x (insert j U) := by
    intro x hx i hi j hj hij U hU hiU hjU
    let μ := fun S : Finset (Fin K) => if S ⊆ H then ε S * b x S else 0
    set R := (H.erase i).erase j with hR
    have hRH : R ⊆ H := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hjH : j ∈ H.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
    have hRc : R.card + 2 = r := by
      have a1 := Finset.card_erase_add_one hi
      have a2 := Finset.card_erase_add_one hjH
      rw [← hR] at a2
      omega
    have hμ : ∀ T ⊆ R, sh μ T = 0 := by
      intro T hT
      have hTH : T ⊆ H := hT.trans hRH
      have hc : (insert x T).card < r := by
        have := Finset.card_insert_le x T
        have := Finset.card_le_card hT
        omega
      have h0 := hz _ hc
      rw [hsh] at h0
      have : sh μ T = ∑ U ∈ H.powerset, ε U * ind (insert x T) (col U) := by
        unfold sh
        rw [Finset.sum_filter]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ H.powerset)]
        · apply Finset.sum_congr rfl
          intro S hS
          have hSH := Finset.mem_powerset.mp hS
          have iff1 : insert x T ⊆ col S ↔ x ∈ col S ∧ T ⊆ S := by
            rw [Finset.insert_subset_iff]
            apply and_congr_right'
            constructor
            · intro h y hy
              exact (mem S hSH y (hTH hy)).mp (h hy)
            · intro h y hy
              exact (mem S hSH y (hTH hy)).mpr (h hy)
          simp only [μ, b, ind, if_pos hSH, Finset.singleton_subset_iff, iff1]
          by_cases h1 : T ⊆ S <;> by_cases h2 : x ∈ col S <;> simp [h1, h2]
        · intro S _ hS
          have : ¬ S ⊆ H := fun h => hS (Finset.mem_powerset.mpr h)
          simp only [μ, if_neg this, ite_self]
      rw [this, h0]
    have hUR : U ⊆ R := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h => hjU (h ▸ hy),
        Finset.mem_erase.mpr ⟨fun h => hiU (h ▸ hy), hU hy⟩⟩
    have g0 := gclZero μ _ R U rfl hμ hUR
    have e1 : gcl μ R U = ∑ S ∈ ({U, insert i U, insert j U, insert i (insert j U)} : Finset (Finset (Fin K))), μ S := by
      unfold gcl
      symm
      apply Finset.sum_subset
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have iR : i ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have jR : j ∉ R := Finset.notMem_erase _ _
        have uu : U ∩ R = U := Finset.inter_eq_left.mpr hUR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with h | h | h | h <;> rw [h]
        · exact uu
        · rw [Finset.insert_inter_of_notMem iR, uu]
        · rw [Finset.insert_inter_of_notMem jR, uu]
        · rw [Finset.insert_inter_of_notMem iR, Finset.insert_inter_of_notMem jR, uu]
      · intro S hS hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        by_cases hSH : S ⊆ H
        swap
        · simp only [μ, if_neg hSH]
        exfalso
        apply hnot
        have key : ∀ y, y ≠ i → y ≠ j → (y ∈ S ↔ y ∈ U) := by
          intro y h1 h2
          rw [← hS]
          constructor
          · intro h
            exact Finset.mem_inter.mpr ⟨h, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hSH h⟩⟩⟩
          · intro h
            exact (Finset.mem_inter.mp h).1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases si : i ∈ S <;> by_cases sj : j ∈ S
        · refine Or.inr (Or.inr (Or.inr ?_))
          ext y
          rw [Finset.mem_insert, Finset.mem_insert]
          by_cases h1 : y = i
          · simp [h1, si]
          by_cases h2 : y = j
          · simp [h2, sj]
          simp [h1, h2, key y h1 h2]
        · refine Or.inr (Or.inl ?_)
          ext y
          rw [Finset.mem_insert]
          by_cases h1 : y = i
          · simp [h1, si]
          by_cases h2 : y = j
          · subst h2; simp [h1, sj, hjU]
          simp [h1, key y h1 h2]
        · refine Or.inr (Or.inr (Or.inl ?_))
          ext y
          rw [Finset.mem_insert]
          by_cases h2 : y = j
          · simp [h2, sj]
          by_cases h1 : y = i
          · subst h1; simp [h2, si, hiU]
          simp [h2, key y h1 h2]
        · refine Or.inl ?_
          ext y
          by_cases h1 : y = i
          · subst h1; simp [si, hiU]
          by_cases h2 : y = j
          · subst h2; simp [sj, hjU]
          exact key y h1 h2
    have hij' : i ∉ insert j U := by
      rw [Finset.mem_insert]; push_neg; exact ⟨hij, hiU⟩
    have n1 : U ∉ ({insert i U, insert j U, insert i (insert j U)} : Finset (Finset (Fin K))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact hiU (by rw [h]; exact Finset.mem_insert_self _ _)
      · exact hjU (by rw [h]; exact Finset.mem_insert_self _ _)
      · exact hiU (by rw [h]; exact Finset.mem_insert_self _ _)
    have n2 : insert i U ∉ ({insert j U, insert i (insert j U)} : Finset (Finset (Fin K))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hij' (by rw [← h]; exact Finset.mem_insert_self _ _)
      · have : j ∈ insert i U := by
          rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.mp this with h | h
        · exact hij h.symm
        · exact hjU h
    have n3 : insert j U ∉ ({insert i (insert j U)} : Finset (Finset (Fin K))) := by
      rw [Finset.mem_singleton]
      intro h
      exact hij' (by rw [h]; exact Finset.mem_insert_self _ _)
    rw [e1, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_singleton] at g0
    have s1 : insert i U ⊆ H := Finset.insert_subset hi hU
    have s2 : insert j U ⊆ H := Finset.insert_subset hj hU
    have s3 : insert i (insert j U) ⊆ H := Finset.insert_subset hi s2
    simp only [μ, if_pos hU, if_pos s1, if_pos s2, if_pos s3] at g0
    have c1 : (insert i U).card = U.card + 1 := Finset.card_insert_of_notMem hiU
    have c2 : (insert j U).card = U.card + 1 := Finset.card_insert_of_notMem hjU
    have c3 : (insert i (insert j U)).card = U.card + 2 := by
      rw [Finset.card_insert_of_notMem hij', c2]
    have c4 : U.card + 2 ≤ H.card := c3 ▸ Finset.card_le_card s3
    obtain ⟨m, hm⟩ : ∃ m, H.card = U.card + 2 + m := ⟨H.card - (U.card + 2), by omega⟩
    have p0 : ε U = (-1:ℤ)^m * d := by
      simp only [ε]
      rw [show H.card - U.card = m + 2 by omega, pow_add]; ring
    have p1 : ε (insert i U) = -((-1:ℤ)^m * d) := by
      simp only [ε]
      rw [c1, show H.card - (U.card + 1) = m + 1 by omega, pow_succ]; ring
    have p2 : ε (insert j U) = -((-1:ℤ)^m * d) := by
      simp only [ε]
      rw [c2, show H.card - (U.card + 1) = m + 1 by omega, pow_succ]; ring
    have p3 : ε (insert i (insert j U)) = (-1:ℤ)^m * d := by
      simp only [ε]
      rw [c3, show H.card - (U.card + 2) = m by omega]
    rw [p0, p1, p2, p3] at g0
    have fin : ((-1:ℤ)^m * d) * (b x (insert i (insert j U)) + b x U - b x (insert i U) - b x (insert j U)) = 0 := by
      linear_combination g0
    have nz : (-1:ℤ)^m * d ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
    have := (mul_eq_zero.mp fin).resolve_left nz
    omega
  have aff : ∀ x, x ∉ H → ∀ U ⊆ H, b x U = b x ∅ + ∑ i ∈ U, (b x {i} - b x ∅) :=
    fun x hx => affine H (b x) (quad x hx)
  have size : ∀ U ⊆ H, (k : ℤ) = U.card + ∑ x ∈ Finset.univ \ H, b x U := by
    intro U hU
    have s : ∑ x ∈ Finset.univ \ H, b x U = ((col U \ H).card : ℤ) := by
      simp only [b, ind, Finset.singleton_subset_iff]
      rw [Finset.sum_boole]
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact and_comm
    have c := Finset.card_sdiff_add_card_inter (col U) H
    rw [(hcol U hU).1, (hcol U hU).2] at c
    rw [s]
    omega
  have mate : ∀ i, ∃ y, i ∈ H → y ∉ H ∧ ∀ U ⊆ H, (y ∈ col U ↔ i ∉ U) := by
    intro i
    by_cases hi : i ∈ H
    swap
    · exact ⟨i, fun h => absurd h hi⟩
    have hs : {i} ⊆ H := Finset.singleton_subset_iff.mpr hi
    have a0 := size ∅ (Finset.empty_subset _)
    have a1 := size {i} hs
    rw [Finset.card_empty] at a0
    rw [Finset.card_singleton] at a1
    obtain ⟨y, hy, hlt⟩ : ∃ y ∈ Finset.univ \ H, b y {i} < b y ∅ := by
      by_contra hc
      push_neg at hc
      have := Finset.sum_le_sum hc
      push_cast at a0 a1
      omega
    have hyH : y ∉ H := (Finset.mem_sdiff.mp hy).2
    have v0 : b y ∅ = 1 := by
      rcases b01 y ∅ with h | h <;> rcases b01 y {i} with h' | h' <;> omega
    have v1 : b y {i} = 0 := by
      rcases b01 y {i} with h' | h' <;> omega
    have others : ∀ j ∈ H, j ≠ i → b y {j} - b y ∅ = 0 := by
      intro j hj hji
      have hsub : {i, j} ⊆ H := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
      have h2 := aff y hyH {i, j} hsub
      rw [Finset.sum_pair (Ne.symm hji), v0, v1] at h2
      rcases b01 y {i, j} with h | h <;> rcases b01 y {j} with h' | h' <;> omega
    refine ⟨y, fun _ => ⟨hyH, fun U hU => ?_⟩⟩
    have h := aff y hyH U hU
    have key : b y U = if i ∈ U then 0 else 1 := by
      split_ifs with hiU
      · rw [h, Finset.sum_eq_single_of_mem i hiU (fun j hj hji => others j (hU hj) hji), v0, v1]
        norm_num
      · rw [h, Finset.sum_eq_zero (fun j hj => others j (hU hj) (fun e => hiU (e ▸ hj))), v0, add_zero]
    simp only [b, ind, Finset.singleton_subset_iff] at key
    by_cases h1 : y ∈ col U <;> by_cases h2 : i ∈ U <;> simp [h1, h2] at key ⊢
  choose y hy using mate
  set f := H.orderEmbOfFin hH with hf
  have fmem : ∀ i, f i ∈ H := fun i => Finset.orderEmbOfFin_mem H hH i
  let e : Fin r × Bool → Fin K := fun p => cond p.2 (f p.1) (y (f p.1))
  have yinj : ∀ i ∈ H, ∀ j ∈ H, y i = y j → i = j := by
    intro i hi j hj h
    by_contra hne'
    have hs : {i} ⊆ H := Finset.singleton_subset_iff.mpr hi
    have h1 := (hy i hi).2 {i} hs
    have h2 := (hy j hj).2 {i} hs
    rw [h] at h1
    have : j ∉ ({i} : Finset (Fin K)) := by
      rw [Finset.mem_singleton]; exact Ne.symm hne'
    exact (h1.mp (h2.mpr this)) (Finset.mem_singleton_self i)
  have einj : Function.Injective e := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    cases s <;> cases t <;> simp only [e, Bool.cond_true, Bool.cond_false] at h
    · rw [f.injective (yinj _ (fmem i) _ (fmem j) h)]
    · exact absurd (by rw [h]; exact fmem j) (hy _ (fmem i)).1
    · exact absurd (by rw [← h]; exact fmem i) (hy _ (fmem j)).1
    · rw [f.injective h]
  refine ⟨⟨e, einj⟩, fun T hT => ?_⟩
  unfold boxE at hT
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hT
  refine ⟨tvCard _ s, ?_⟩
  set V := (Finset.univ.filter (fun i => s i = true)).image f with hVdef
  have hVH : V ⊆ H := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact fmem i
  have memV : ∀ i, f i ∈ V ↔ s i = true := by
    intro i
    constructor
    · intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
      rw [← f.injective hji]
      exact (Finset.mem_filter.mp hj).2
    · intro h
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have each : ∀ U ⊆ H, ∀ i, (e (i, s i) ∈ col U ↔ (f i ∈ U ↔ s i = true)) := by
    intro U hU i
    cases hs : s i
    · simp only [e, Bool.cond_false]
      rw [(hy _ (fmem i)).2 U hU]
      simp
    · simp only [e, Bool.cond_true]
      rw [mem U hU _ (fmem i)]
      simp
  have char : ∀ U ⊆ H, (Finset.univ.image (fun i : Fin r => e (i, s i)) ⊆ col U ↔ U = V) := by
    intro U hU
    constructor
    · intro h
      have all : ∀ i, (f i ∈ U ↔ f i ∈ V) := by
        intro i
        rw [memV]
        exact (each U hU i).mp (h (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have rng : ∀ x ∈ H, ∃ i, f i = x := by
        intro x hx
        have : x ∈ Set.range f := by
          rw [hf, Finset.range_orderEmbOfFin]
          exact hx
        exact this
      ext x
      constructor
      · intro hx
        obtain ⟨i, rfl⟩ := rng x (hU hx)
        exact (all i).mp hx
      · intro hx
        obtain ⟨i, rfl⟩ := rng x (hVH hx)
        exact (all i).mpr hx
    · intro h x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [each U hU i, h]
      exact memV i
  show sh (nu A F G) (Finset.univ.image (fun i : Fin r => e (i, s i))) ≠ 0
  rw [hsh, Finset.sum_eq_single_of_mem V (Finset.mem_powerset.mpr hVH)]
  · unfold ind
    rw [if_pos ((char V hVH).mpr rfl), mul_one]
    exact hε V
  · intro U hU hUV
    unfold ind
    rw [if_neg (fun h => hUV ((char U (Finset.mem_powerset.mp hU)).mp h)), mul_zero]

end Exact

section Final
variable {P K : ℕ}

def hitsC (Q : List (Finset (Fin K))) (V : Finset (Finset (Fin K))) : ℕ :=
  (Finset.univ.filter (fun j : Fin Q.length => Q.get j ∈ V)).card

def errC (F : Fin P → Finset (Fin K)) (Q : List (Finset (Fin K))) (y : Fin Q.length → ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin Q.length => sc F (Q.get j) ≠ y j)).card

def befC (r : ℕ) (F G : Fin P → Finset (Fin K)) : Prop := ∀ H : Finset (Fin K), H.card < r → sc F H = sc G H

def recC (k r : ℕ) (A : Finset (Fin P)) (Q : List (Finset (Fin K))) (t : ℕ) : Prop :=
  ∀ F G : Fin P → Finset (Fin K), isBank k A F → isBank k A G → befC r F G → ∀ y : Fin Q.length → ℕ,
    errC F Q y ≤ t → errC G Q y ≤ t → ∀ H ∈ (Finset.univ : Finset (Fin K)).powersetCard r, sc F H = sc G H

theorem arF2 (t c c1 : ℕ) (hc : c ≤ 2*t) (h1 : c1 = min t c) : c - c1 ≤ t ∧ c1 ≤ t ∧ c1 ≤ c := by omega

theorem coreMain (k r : ℕ) (hK : K = 2*k+1) (hr : 1 ≤ r) (hrk : r ≤ k)
    (A : Finset (Fin P)) (hAle : A.card ≤ 2^(r-1)) (Q : List (Finset (Fin K))) (t : ℕ)
    (hQ : ∀ H ∈ Q, H ∈ (Finset.univ : Finset (Fin K)).powersetCard r) :
    recC k r A Q t ↔ A.card < 2^(r-1) ∨ ∀ e : (Fin r × Bool) ↪ Fin K, 2*t < hitsC Q (boxE e) := by
  have hQc : ∀ j : Fin Q.length, (Q.get j).card = r := by
    intro j
    have := hQ (Q.get j) (List.get_mem Q j)
    exact (Finset.mem_powersetCard.mp this).2
  constructor
  · intro hrec
    by_contra hcon
    push_neg at hcon
    obtain ⟨hA, e, he⟩ := hcon
    obtain ⟨F, G, hF, hG, hz, hin, hne0⟩ := build k r hK hr hrk e A hA
    have hbef : befC r F G := beforeOf k hK A F G hF hG r hz
    set J := Finset.univ.filter (fun j : Fin Q.length => sc F (Q.get j) ≠ sc G (Q.get j)) with hJ
    have hJb : J.card ≤ 2*t := by
      refine le_trans (Finset.card_le_card ?_) he
      intro j hj
      simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply hin _ (hQc j)
      intro h0
      exact hj ((topIff k hK A F G hF hG r hr hz _ (hQc j)).mpr h0)
    obtain ⟨J1, hJ1s, hJ1c⟩ := Finset.exists_subset_card_eq (show min t J.card ≤ J.card from min_le_right _ _)
    have ar := arF2 t J.card J1.card hJb hJ1c
    let y := fun j : Fin Q.length => if j ∈ J1 then sc G (Q.get j) else sc F (Q.get j)
    have hyF : errC F Q y ≤ t := by
      refine le_trans (Finset.card_le_card ?_) ar.2.1
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hj
      by_contra hc
      rw [if_neg hc] at hj
      exact hj rfl
    have hyG : errC G Q y ≤ t := by
      refine le_trans (Finset.card_le_card (t := J \ J1) ?_) ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hj
        by_cases hc : j ∈ J1
        · rw [if_pos hc] at hj; exact absurd rfl hj
        · rw [if_neg hc] at hj
          refine Finset.mem_sdiff.mpr ⟨?_, hc⟩
          simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h => hj h.symm
      · rw [Finset.card_sdiff_of_subset hJ1s]; exact ar.1
    have hH0 : Tv e ∅ ∈ (Finset.univ : Finset (Fin K)).powersetCard r := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by unfold Tv; exact tvCard e _⟩
    have := hrec F G hF hG hbef y hyF hyG _ hH0
    exact hne0 ((topIff k hK A F G hF hG r hr hz _ (Finset.mem_powersetCard.mp hH0).2).mp this)
  · intro hdisj F G hF hG hbef y hyF hyG H hH
    by_contra hne
    have hz := strength k hK A F G hF hG r hbef
    have hHc := (Finset.mem_powersetCard.mp hH).2
    have hsh : sh (nu A F G) H ≠ 0 := fun h0 => hne ((topIff k hK A F G hF hG r hr hz H hHc).mpr h0)
    rcases hdisj with hA | hbox
    · have := bigA k hK A F G hF hG r hr hz H hHc hsh
      omega
    · obtain ⟨e, he⟩ := exactBox k A F G hF hG r hr hz H hHc hsh hAle
      have hhs : hitsC Q (boxE e) ≤ t + t := by
        unfold hitsC
        refine le_trans (Finset.card_le_card (t := (Finset.univ.filter (fun j : Fin Q.length => sc F (Q.get j) ≠ y j)) ∪
          (Finset.univ.filter (fun j : Fin Q.length => sc G (Q.get j) ≠ y j))) ?_) ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨hc, h1⟩ := he _ hj
          have h2 : sc F (Q.get j) ≠ sc G (Q.get j) := fun h => h1 ((topIff k hK A F G hF hG r hr hz _ hc).mp h)
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hcc
          push_neg at hcc
          exact h2 (hcc.1.trans hcc.2.symm)
        · exact (Finset.card_union_le _ _).trans (Nat.add_le_add hyF hyG)
      have := hbox e
      omega

end Final
end PEqualNP.Outside.L_meta_60490

theorem PEqualNP.Outside.L_meta_60490 : ∀ n : Nat,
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
      ∀ k r : Nat, 1 ≤ r → r ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard r
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < r → score F H = score G H
        let box := fun e : (Fin r × Bool) ↪ Fin K =>
          Finset.univ.image (fun s : Fin r → Bool =>
            Finset.univ.image (fun i : Fin r => e (i, s i)))
        let hits := fun (Q : List (Finset (Fin K))) (V : Finset (Finset (Fin K))) =>
          (Finset.univ.filter (fun j : Fin Q.length => Q.get j ∈ V)).card
        let errors := fun (F : Fin P → Finset (Fin K)) (Q : List (Finset (Fin K)))
            (y : Fin Q.length → Nat) =>
          (Finset.univ.filter (fun j : Fin Q.length => score F (Q.get j) ≠ y j)).card
        let recovers := fun (A : Finset (Fin P)) (Q : List (Finset (Fin K))) (t : Nat) =>
          ∀ F G, bank A F → bank A G → before F G → ∀ y : Fin Q.length → Nat,
            errors F Q y ≤ t → errors G Q y ≤ t → ∀ H ∈ E, score F H = score G H
        ∀ A : Finset (Fin P), A.card ≤ 2^(r-1) →
          ∀ (Q : List (Finset (Fin K))) (t : Nat), (∀ H ∈ Q, H ∈ E) →
            (recovers A Q t ↔ A.card < 2^(r-1) ∨
              ∀ e : (Fin r × Bool) ↪ Fin K, 2*t < hits Q (box e)) := by
  intro n W bit neg raw need keeps valid b P row lo hi block k r hr hrk K E bank score before box hits errors recovers A hAle Q t hQ
  have hvalid : ∀ D w, valid D w ↔ ∀ j, D ≤ PEqualNP.Outside.L_meta_60490.pm w j := fun D w => PEqualNP.Outside.L_meta_60490.validIff n w D
  have hscore : ∀ F H, score F H = PEqualNP.Outside.L_meta_60490.sc F H := by
    intro F H
    have h1 := @PEqualNP.Outside.L_meta_60490.scoreCore Classical.propDecidable n b row K F H valid hvalid
    refine h1.trans ?_
    unfold PEqualNP.Outside.L_meta_60490.sc PEqualNP.Outside.L_meta_60490.val
    congr!
  have hhits : ∀ V, hits Q V = PEqualNP.Outside.L_meta_60490.hitsC Q V := by
    intro V
    unfold PEqualNP.Outside.L_meta_60490.hitsC
    congr!
  have herr : ∀ F y, errors F Q y = PEqualNP.Outside.L_meta_60490.errC F Q y := by
    intro F y
    unfold PEqualNP.Outside.L_meta_60490.errC
    simp only [errors, hscore]
  have hbox : ∀ e, box e = PEqualNP.Outside.L_meta_60490.boxE e := by
    intro e
    unfold PEqualNP.Outside.L_meta_60490.boxE
    congr!
  have hrec : recovers A Q t ↔ PEqualNP.Outside.L_meta_60490.recC k r A Q t := by
    unfold PEqualNP.Outside.L_meta_60490.recC PEqualNP.Outside.L_meta_60490.befC PEqualNP.Outside.L_meta_60490.isBank
    simp only [recovers, bank, before, hscore, herr, E]
  rw [hrec]
  simp only [hbox, hhits]
  exact PEqualNP.Outside.L_meta_60490.coreMain k r rfl hr hrk A hAle Q t hQ
