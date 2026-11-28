import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57321

open scoped BigOperators
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def flips {s : Nat} (w : Finset (Fin s) → Nat) (i : Fin s) : Nat :=
  ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => i ∉ x), min (w x) (w (insert i x))

def Valid (t s b : Nat) (w : Finset (Fin s) → Nat) : Prop :=
  (∑ x : Finset (Fin s), w x) ≤ b ∧ ∀ i : Fin s, 2 ^ (t - 1) ≤ flips w i

def DownClosed {s : Nat} (w : Finset (Fin s) → Nat) : Prop :=
  ∀ x y : Finset (Fin s), x ⊆ y → w y ≤ w x

def weightOf {s m : Nat} (row : Fin m → Finset (Fin s)) (x : Finset (Fin s)) : Nat :=
  (Finset.univ.filter (fun k : Fin m => row k = x)).card

lemma sum_weightOf {s m : Nat} (row : Fin m → Finset (Fin s)) :
    ∑ x : Finset (Fin s), weightOf row x = m := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Finset (Fin s)))) (f := row) (fun _ _ => Finset.mem_univ _)
  simpa [weightOf] using h.symm

lemma exists_row_of_weight {s : Nat} (w : Finset (Fin s) → Nat) :
    ∃ (row : Fin (∑ x : Finset (Fin s), w x) → Finset (Fin s)),
      ∀ x : Finset (Fin s), weightOf row x = w x := by
  classical
  let RowIdx := Σ x : Finset (Fin s), Fin (w x)
  have hcard : Fintype.card RowIdx = ∑ x : Finset (Fin s), w x := by
    simp [RowIdx, Fintype.card_sigma]
  let e : Fin (∑ x : Finset (Fin s), w x) ≃ RowIdx := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun k => (e k).1, fun x => ?_⟩
  unfold weightOf
  have hbij : (Finset.univ.filter (fun k : Fin (∑ y, w y) => (e k).1 = x)).card =
      (Finset.univ : Finset (Fin (w x))).card := by
    refine Finset.card_bij (fun k hk => ?_) ?_ ?_ ?_
    · exact cast (congrArg (fun z => Fin (w z)) (Finset.mem_filter.mp hk).2) (e k).2
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha1 : (e a).1 = x := (Finset.mem_filter.mp ha).2
      have hb1 : (e b).1 = x := (Finset.mem_filter.mp hb).2
      apply e.injective
      apply Sigma.ext (ha1.trans hb1.symm)
      have h1 : HEq (cast (congrArg (fun z => Fin (w z)) ha1) (e a).2) (e a).2 := cast_heq _ _
      have h2 : HEq (cast (congrArg (fun z => Fin (w z)) hb1) (e b).2) (e b).2 := cast_heq _ _
      exact h1.symm.trans ((heq_of_eq hab).trans h2)
    · intro j _
      refine ⟨e.symm ⟨x, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      apply eq_of_heq
      refine (cast_heq _ _).trans ?_
      have he : e (e.symm ⟨x, j⟩) = ⟨x, j⟩ := e.apply_symm_apply ⟨x, j⟩
      rw [he]
  simpa using hbij

lemma pairLoss_single {s : Nat} (w : Finset (Fin s) → Nat) (i : Fin s) (d : Nat) :
    (∀ Z : Finset (Finset (Fin s)), Z.sum w ≤ d →
      ∃ x : Finset (Fin s), x ∉ Z ∧ i ∉ x ∧ insert i x ∉ Z ∧ 0 < w x ∧ 0 < w (insert i x)) ↔
    d < flips w i := by
  classical
  let L := Finset.univ.filter (fun x : Finset (Fin s) => i ∉ x)
  let pick (sel : Finset (Fin s) → Bool) (x : Finset (Fin s)) : Finset (Fin s) :=
    if sel x then x else insert i x
  have hrec : ∀ sel x, x ∈ L → (pick sel x).erase i = x := by
    intro sel x hx
    have hni : i ∉ x := (Finset.mem_filter.mp hx).2
    dsimp only [pick]
    split
    · exact Finset.erase_eq_of_notMem hni
    · exact Finset.erase_insert hni
  have hinj : ∀ sel, Set.InjOn (pick sel) L := by
    intro sel x hx y hy heq
    exact (hrec sel x hx).symm.trans ((congrArg (fun z => z.erase i) heq).trans (hrec sel y hy))
  constructor
  · intro hrob
    by_contra hle
    push Not at hle
    let sel (x : Finset (Fin s)) : Bool := decide (w x ≤ w (insert i x))
    let Z := L.image (pick sel)
    have hZ : Z.sum w = flips w i := by
      unfold flips
      rw [Finset.sum_image (hinj sel)]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : w x ≤ w (insert i x)
      · simp [pick, sel, h, min_eq_left h]
      · simp [pick, sel, h, min_eq_right (Nat.le_of_not_ge h)]
    obtain ⟨x, hxZ, hni, hixZ, _, _⟩ := hrob Z (hZ.trans_le hle)
    have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hni⟩
    have hmem : pick sel x ∈ Z := Finset.mem_image_of_mem (pick sel) hxL
    dsimp only [pick] at hmem
    split at hmem
    · exact hxZ hmem
    · exact hixZ hmem
  · intro hgt Z hZ
    by_contra hfail
    push Not at hfail
    let A := Finset.univ.filter (fun x : Finset (Fin s) => 0 < w x)
    let L0 := L.filter (fun x => 0 < w x ∧ 0 < w (insert i x))
    let sel (x : Finset (Fin s)) : Bool := decide (x ∈ Z)
    have hsub : L0.image (pick sel) ⊆ Z := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have hx1 := Finset.mem_filter.mp hx
      have hni : i ∉ x := (Finset.mem_filter.mp hx1.1).2
      by_cases hxZ : x ∈ Z
      · simpa [pick, sel, hxZ] using hxZ
      · have hixZ : insert i x ∈ Z := by
          by_contra hno
          have hle0 := hfail x hxZ hni hno hx1.2.1
          have hpos2 := hx1.2.2
          omega
        simpa [pick, sel, hxZ] using hixZ
    have hflips_eq : flips w i = L0.sum (fun x => min (w x) (w (insert i x))) := by
      unfold flips
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hx0
      simp only [L0, Finset.mem_filter, not_and] at hx0
      by_cases h1 : 0 < w x
      · have h2 : w (insert i x) = 0 := Nat.eq_zero_of_not_pos (hx0 hx h1)
        simp [h2]
      · have h1' : w x = 0 := Nat.eq_zero_of_not_pos h1
        simp [h1']
    have hsum_le : L0.sum (fun x => min (w x) (w (insert i x))) ≤ (L0.image (pick sel)).sum w := by
      rw [Finset.sum_image (hinj sel |>.mono (Finset.filter_subset _ _))]
      apply Finset.sum_le_sum
      intro x _
      dsimp only [pick]
      split
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hle := hflips_eq.le.trans (hsum_le.trans ((Finset.sum_le_sum_of_subset hsub).trans hZ))
    omega

lemma keeps_iff_flips (t s m : Nat) (ht : 0 < t) (row : Fin m → Finset (Fin s)) :
    (∀ (lost : Finset (Fin m)), lost.card < 2 ^ (t - 1) → ∀ (S : Finset (Fin s)) (p : Nat),
      let bit := fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)
      let neg := fun (i : Fin s) (x : Finset (Fin s)) => !(bit i x)
      let raw : Finset (Finset (Fin s) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : Circuit,
        Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < L.length + C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ) ↔
    (∀ i : Fin s, 2 ^ (t - 1) ≤ flips (weightOf row) i) := by
  classical
  have hd_pos : 0 < 2 ^ (t - 1) := Nat.two_pow_pos (t - 1)
  set d := 2 ^ (t - 1) - 1
  have hlt_iff : ∀ k : Nat, k < 2 ^ (t - 1) ↔ k ≤ d := fun k => by omega
  have hbank_eq : ∀ (S : Finset (Fin s)),
      (({fun _ => false, fun _ => true} : Finset (Finset (Fin s) → Bool)) ∪
        Finset.univ.image (fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x))) ∪
        S.image (fun (i : Fin s) (x : Finset (Fin s)) => !(decide (i ∈ x))) =
      PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S := by
    intro S
    have hneg_eq : (fun (i : Fin s) (x : Finset (Fin s)) => !(decide (i ∈ x))) =
        PEqualNP.GraphSeedSamples.inv := by
      funext i x; by_cases h : i ∈ x <;> simp [PEqualNP.GraphSeedSamples.inv, h]
    have hbit_eq : (fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)) =
        PEqualNP.GraphSeedSamples.bit := rfl
    rw [hneg_eq, hbit_eq]
    simp [PEqualNP.GraphSeedSamples.bank]
  have hcrit := (PEqualNP.GraphSeedSamples.criterion s s ∅ id Function.surjective_id
    (by intro V; simp) (Finset.univ.image (PEqualNP.GraphSeedSamples.inv (n := s)))
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))).1
  have hsurv_iff : ∀ (lost : Finset (Fin m)),
      (∀ (S : Finset (Fin s)) (p : Nat),
        let bit := fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)
        let neg := fun (i : Fin s) (x : Finset (Fin s)) => !(bit i x)
        let raw : Finset (Finset (Fin s) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let L := (raw ∪ S.image neg).toList
        (∃ C : Circuit,
          Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < L.length + C.size,
            ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
          S = Finset.univ) ↔
      (∀ i : Fin s, ∃ x ∈ (Finset.univ \ lost).image row,
        i ∉ x ∧ insert i x ∈ (Finset.univ \ lost).image row) := by
    intro lost
    let A := (Finset.univ \ lost).image row
    have hA_mem : ∀ (P : Finset (Fin s) → Prop),
        (∀ k : Fin m, k ∉ lost → P (row k)) ↔ (∀ x ∈ A, P x) := by
      intro P
      constructor
      · intro h x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact h k (Finset.mem_sdiff.mp hk).2
      · intro h k hk
        exact h (row k) (Finset.mem_image_of_mem row (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩))
    have hstep1 : (∀ (S : Finset (Fin s)) (p : Nat),
        let bit := fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)
        let neg := fun (i : Fin s) (x : Finset (Fin s)) => !(bit i x)
        let raw : Finset (Finset (Fin s) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
        let L := (raw ∪ S.image neg).toList
        (∃ C : Circuit,
          Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < L.length + C.size,
            ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
          S = Finset.univ) ↔
        (∀ S : Finset (Fin s),
          (∃ D : Circuit,
            Monotone2 D ∧ NestedCover.ReadsBack (PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S).toList.length D ∧
            D.output < (PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S).toList.length + D.size ∧
            ∀ f ∈ Finset.univ.image (PEqualNP.GraphSeedSamples.inv (n := s)),
              ∃ j < (PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S).toList.length + D.size,
                ∀ x ∈ A, (D.wires ((PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S).toList.map (fun g => g x))).getD j false = f x) ↔
          ∀ j : Fin s, ∃ i ∈ S, id i = j) := by
      have hcov : ∀ S : Finset (Fin s), (∀ j : Fin s, ∃ i ∈ S, id i = j) ↔ S = Finset.univ := by
        intro S
        constructor
        · intro h; ext j; simp only [Finset.mem_univ, iff_true]; obtain ⟨i, hi, rfl⟩ := h j; exact hi
        · rintro rfl j; exact ⟨j, Finset.mem_univ j, rfl⟩
      have hneg_eq : ∀ i : Fin s, ∀ x : Finset (Fin s),
          (!decide (i ∈ x)) = PEqualNP.GraphSeedSamples.inv i x := by
        intro i x; by_cases h : i ∈ x <;> simp [PEqualNP.GraphSeedSamples.inv, h]
      constructor
      · intro h S
        rw [hcov S]
        constructor
        · rintro ⟨D, hM, hRB, hOut, hW⟩
          have hS := (h S D.size).mp
          dsimp only at hS
          rw [hbank_eq S] at hS
          apply hS
          refine ⟨D, hM, hRB, hOut, le_rfl, ?_⟩
          intro i
          obtain ⟨j, hj, hji⟩ := hW (PEqualNP.GraphSeedSamples.inv i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          refine ⟨j, hj, ?_⟩
          intro k hk
          have hval := hji (row k) (Finset.mem_image_of_mem row (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩))
          exact hval.trans (hneg_eq i (row k)).symm
        · intro hSu
          have hS := (h S 0).mpr hSu
          dsimp only at hS
          rw [hbank_eq S] at hS
          obtain ⟨D, hM, hRB, hOut, _, hW⟩ := hS
          refine ⟨D, hM, hRB, hOut, ?_⟩
          intro f hf
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨j, hj, hji⟩ := hW i
          refine ⟨j, hj, ?_⟩
          rw [← hA_mem]
          intro k hk
          have hval := hji k hk
          exact hval.trans (hneg_eq i (row k))
      · intro h S p
        dsimp only
        rw [hbank_eq S]
        constructor
        · rintro ⟨C, hM, hRB, hOut, _, hW⟩
          rw [← hcov S]
          apply (h S).mp
          refine ⟨C, hM, hRB, hOut, ?_⟩
          intro f hf
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨j, hj, hji⟩ := hW i
          refine ⟨j, hj, ?_⟩
          rw [← hA_mem]
          intro k hk
          have hval := hji k hk
          exact hval.trans (hneg_eq i (row k))
        · rintro rfl
          let L := (PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) Finset.univ).toList
          have h0mem : (fun _ : Finset (Fin s) => false) ∈ L := by simp [L, PEqualNP.GraphSeedSamples.bank]
          have hLpos : 0 < L.length := List.length_pos_of_mem h0mem
          refine ⟨⟨[], 0⟩, ?_, ?_, ?_, Nat.zero_le p, ?_⟩
          · intro g hg; cases hg
          · intro j hj; simp at hj
          · change 0 < L.length + 0; omega
          · intro i
            have hmem : PEqualNP.GraphSeedSamples.inv i ∈ L := by
              simp only [L, PEqualNP.GraphSeedSamples.bank, Finset.mem_toList, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
              exact Or.inr ⟨i, rfl⟩
            obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp hmem
            refine ⟨j, by change j < L.length + 0; omega, ?_⟩
            intro k _
            change (L.map (fun g => g (row k))).getD j false = !decide (i ∈ row k)
            rw [List.getD_eq_getElem _ _ (by simp; exact hj)]
            simp only [List.getElem_map, hLj]
            exact (hneg_eq i (row k)).symm
    rw [hstep1]
    have hcr := hcrit A
    dsimp only at hcr
    change (∀ S : Finset (Fin s),
        (∃ D : Circuit,
          Monotone2 D ∧ NestedCover.ReadsBack (PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S).toList.length D ∧
          D.output < (PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S).toList.length + D.size ∧
          ∀ f ∈ Finset.univ.image (PEqualNP.GraphSeedSamples.inv (n := s)),
            ∃ j < (PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S).toList.length + D.size,
              ∀ x ∈ A, (D.wires ((PEqualNP.GraphSeedSamples.bank (∅ : Finset (Fin s × Fin s)) S).toList.map (fun g => g x))).getD j false = f x) ↔
        ∀ j : Fin s, ∃ i ∈ S, id i = j) ↔
      (∀ j : Fin s, ∃ x ∈ A, Disjoint x (Finset.univ.filter (fun i : Fin s => id i = j)) ∧
        x ∪ Finset.univ.filter (fun i : Fin s => id i = j) ∈ A) at hcr
    rw [hcr]
    constructor
    · intro h i
      obtain ⟨x, hxA, hdisj, hux⟩ := h i
      have hBi : Finset.univ.filter (fun k : Fin s => id k = i) = {i} := by ext k; simp
      rw [hBi] at hdisj hux
      refine ⟨x, hxA, ?_, ?_⟩
      · exact fun hi => Finset.disjoint_left.mp hdisj hi (Finset.mem_singleton_self i)
      · rwa [Finset.union_comm, Finset.singleton_union] at hux
    · intro h i
      obtain ⟨x, hxA, hni, hix⟩ := h i
      have hBi : Finset.univ.filter (fun k : Fin s => id k = i) = {i} := by ext k; simp
      rw [hBi]
      refine ⟨x, hxA, Finset.disjoint_singleton_right.mpr hni, ?_⟩
      rwa [Finset.union_comm, Finset.singleton_union]
  have hmain : (∀ lost : Finset (Fin m), lost.card < 2 ^ (t - 1) →
      ∀ i : Fin s, ∃ x ∈ (Finset.univ \ lost).image row,
        i ∉ x ∧ insert i x ∈ (Finset.univ \ lost).image row) ↔
      (∀ i : Fin s, 2 ^ (t - 1) ≤ flips (weightOf row) i) := by
    have h1 : (∀ lost : Finset (Fin m), lost.card < 2 ^ (t - 1) →
        ∀ i : Fin s, ∃ x ∈ (Finset.univ \ lost).image row,
          i ∉ x ∧ insert i x ∈ (Finset.univ \ lost).image row) ↔
        (∀ i : Fin s, ∀ Z : Finset (Finset (Fin s)), Z.sum (weightOf row) ≤ d →
          ∃ x : Finset (Fin s), x ∉ Z ∧ i ∉ x ∧ insert i x ∉ Z ∧
            0 < weightOf row x ∧ 0 < weightOf row (insert i x)) := by
      constructor
      · intro h i Z hZ
        let lost : Finset (Fin m) := Finset.univ.filter (fun k => row k ∈ Z)
        have hcard : lost.card = Z.sum (weightOf row) := by
          unfold weightOf
          have := Finset.card_eq_sum_card_fiberwise (s := lost) (t := Z) (f := row)
            (fun k hk => (Finset.mem_filter.mp hk).2)
          rw [this]
          apply Finset.sum_congr rfl
          intro x hx
          congr 1
          ext k
          simp only [lost, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
        have hlt : lost.card < 2 ^ (t - 1) := by omega
        obtain ⟨x, hx, hni, hix⟩ := h lost hlt i
        obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k2, hk2, hk2eq⟩ := Finset.mem_image.mp hix
        have hk1_out : row k1 ∉ Z := by
          intro hm
          exact (Finset.mem_sdiff.mp hk1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k1, hm⟩)
        have hk2_out : insert i (row k1) ∉ Z := by
          intro hm
          exact (Finset.mem_sdiff.mp hk2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k2, hk2eq.symm ▸ hm⟩)
        have hw1 : 0 < weightOf row (row k1) :=
          Finset.card_pos.mpr ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_univ k1, rfl⟩⟩
        have hw2 : 0 < weightOf row (insert i (row k1)) :=
          Finset.card_pos.mpr ⟨k2, Finset.mem_filter.mpr ⟨Finset.mem_univ k2, hk2eq⟩⟩
        exact ⟨row k1, hk1_out, hni, hk2_out, hw1, hw2⟩
      · intro h lost hlt i
        let Z : Finset (Finset (Fin s)) := Finset.univ.filter (fun x => ∀ k : Fin m, row k = x → k ∈ lost)
        have hZ : Z.sum (weightOf row) ≤ lost.card := by
          let lost' := Finset.univ.filter (fun k : Fin m => row k ∈ Z)
          have hsub : lost' ⊆ lost := by
            intro k hk
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).2 k rfl
          have hcard : lost'.card = Z.sum (weightOf row) := by
            unfold weightOf
            have := Finset.card_eq_sum_card_fiberwise (s := lost') (t := Z) (f := row)
              (fun k hk => (Finset.mem_filter.mp hk).2)
            rw [this]
            apply Finset.sum_congr rfl
            intro x hx
            congr 1
            ext k
            simp only [lost', Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
          exact hcard ▸ Finset.card_le_card hsub
        obtain ⟨x, hxZ, hni, hixZ, _, _⟩ := h i Z (by omega)
        have hx_ex : ∃ k : Fin m, row k = x ∧ k ∉ lost := by
          by_contra hno
          push Not at hno
          exact hxZ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hno⟩)
        have hix_ex : ∃ k : Fin m, row k = insert i x ∧ k ∉ lost := by
          by_contra hno
          push Not at hno
          exact hixZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
        obtain ⟨k1, hk1, hk1_out⟩ := hx_ex
        obtain ⟨k2, hk2, hk2_out⟩ := hix_ex
        refine ⟨x, Finset.mem_image.mpr ⟨k1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k1, hk1_out⟩, hk1⟩,
          hni, Finset.mem_image.mpr ⟨k2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k2, hk2_out⟩, hk2⟩⟩
    rw [h1]
    constructor
    · intro h i
      have hgt := (pairLoss_single (weightOf row) i d).mp (h i)
      omega
    · intro h i
      exact (pairLoss_single (weightOf row) i d).mpr (by have := h i; omega)
  constructor
  · intro h
    exact hmain.mp (fun lost hlt => (hsurv_iff lost).mp (h lost hlt))
  · intro h lost hlt
    exact (hsurv_iff lost).mpr (hmain.mpr h lost hlt)

lemma keeps_iff_flips_of_dec (t s m : Nat) (ht : 0 < t) (row : Fin m → Finset (Fin s))
    (inst : ∀ Q : Prop, Decidable Q) :
    (letI : ∀ Q : Prop, Decidable Q := inst
    ∀ (lost : Finset (Fin m)), lost.card < 2 ^ (t - 1) → ∀ (S : Finset (Fin s)) (p : Nat),
      let bit := fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)
      let neg := fun (i : Fin s) (x : Finset (Fin s)) => !(bit i x)
      let raw : Finset (Finset (Fin s) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : Circuit,
        Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < L.length + C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ) ↔
    (∀ i : Fin s, 2 ^ (t - 1) ≤ flips (weightOf row) i) := by
  rw [← keeps_iff_flips t s m ht row]
  refine forall_congr' (fun lost => imp_congr_right (fun _ => forall_congr' (fun S => forall_congr' (fun p => ?_))))
  dsimp only
  have hL : ∀ (s1 s2 : Finset (Finset (Fin s) → Bool)), s1 = s2 →
      ∀ (f1 f2 : Fin s → Fin m → Bool), f1 = f2 →
      ((∃ C : Circuit,
        Monotone2 C ∧ NestedCover.ReadsBack s1.toList.length C ∧
        C.output < s1.toList.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < s1.toList.length + C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (s1.toList.map (fun g => g (row k)))).getD j false = f1 i k) ↔
      (∃ C : Circuit,
        Monotone2 C ∧ NestedCover.ReadsBack s2.toList.length C ∧
        C.output < s2.toList.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < s2.toList.length + C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (s2.toList.map (fun g => g (row k)))).getD j false = f2 i k)) := by
    rintro s1 s2 rfl f1 f2 rfl; exact Iff.rfl
  apply iff_congr (hL _ _ ?_ _ _ ?_) Iff.rfl
  · ext f
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr ⟨i, funext (fun x => by by_cases h : i ∈ x <;> simp [h])⟩)
      · exact Or.inr ⟨i, hi, funext (fun x => by by_cases h : i ∈ x <;> simp [h])⟩
    · rintro (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr ⟨i, funext (fun x => by by_cases h : i ∈ x <;> simp [h])⟩)
      · exact Or.inr ⟨i, hi, funext (fun x => by by_cases h : i ∈ x <;> simp [h])⟩
  · funext i k; by_cases h : i ∈ row k <;> simp [h]

lemma flips_symmDiff {s : Nat} (w : Finset (Fin s) → Nat) (x0 : Finset (Fin s)) (i : Fin s) :
    flips (fun x => w (symmDiff x x0)) i = flips w i := by
  classical
  unfold flips
  let L := Finset.univ.filter (fun x : Finset (Fin s) => i ∉ x)
  let f : Finset (Fin s) → Finset (Fin s) := fun x => (symmDiff x x0).erase i
  have hf_mem : ∀ x ∈ L, f x ∈ L := fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i _⟩
  have hf_pair : ∀ x ∈ L,
      min (w (symmDiff x x0)) (w (symmDiff (insert i x) x0)) = min (w (f x)) (w (insert i (f x))) := by
    intro x hx
    have hni : i ∉ x := (Finset.mem_filter.mp hx).2
    by_cases hi0 : i ∈ x0
    · have h1 : symmDiff x x0 = insert i (f x) := by
        ext k
        simp only [f, Finset.mem_insert, Finset.mem_erase, Finset.mem_symmDiff]
        by_cases hki : k = i
        · subst hki; simp [hni, hi0]
        · simp [hki]
      have h2 : symmDiff (insert i x) x0 = f x := by
        ext k
        simp only [f, Finset.mem_erase, Finset.mem_symmDiff, Finset.mem_insert]
        by_cases hki : k = i
        · subst hki; simp [hni, hi0]
        · simp [hki]
      rw [h1, h2, min_comm]
    · have h1 : symmDiff x x0 = f x := by
        ext k
        simp only [f, Finset.mem_erase, Finset.mem_symmDiff]
        by_cases hki : k = i
        · subst hki; simp [hni, hi0]
        · simp [hki]
      have h2 : symmDiff (insert i x) x0 = insert i (f x) := by
        ext k
        simp only [f, Finset.mem_insert, Finset.mem_erase, Finset.mem_symmDiff]
        by_cases hki : k = i
        · subst hki; simp [hni, hi0]
        · simp [hki]
      rw [h1, h2]
  have hf_inv : ∀ x ∈ L, f (f x) = x := by
    intro x hx
    have hni : i ∉ x := (Finset.mem_filter.mp hx).2
    ext k
    simp only [f, Finset.mem_erase, Finset.mem_symmDiff]
    by_cases hki : k = i
    · subst hki; simp [hni]
    · by_cases hkx : k ∈ x <;> by_cases hk0 : k ∈ x0 <;> simp [hki, hkx, hk0]
  refine Finset.sum_bij (fun x _ => f x) hf_mem ?_ ?_ ?_
  · intro a ha b hb hab
    exact (hf_inv a ha).symm.trans ((congrArg f hab).trans (hf_inv b hb))
  · intro y hy
    exact ⟨f y, hf_mem y hy, hf_inv y hy⟩
  · intro x hx
    exact hf_pair x hx

lemma sum_symmDiff {s : Nat} (w : Finset (Fin s) → Nat) (x0 : Finset (Fin s)) :
    ∑ x : Finset (Fin s), w (symmDiff x x0) = ∑ x : Finset (Fin s), w x := by
  refine Finset.sum_bij (fun x _ => symmDiff x x0) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ hab
    have := congrArg (fun z => symmDiff z x0) hab
    simpa [symmDiff_symmDiff_cancel_right] using this
  · intro y _
    exact ⟨symmDiff y x0, Finset.mem_univ _, symmDiff_symmDiff_cancel_right x0 y⟩

lemma attach_cube {t s b : Nat} (ht : 0 < t) (hs : 0 < s) (w : Finset (Fin s) → Nat)
    (hw : Valid t s b w) :
    ∃ w' : Finset (Fin (s + t)) → Nat, Valid t (s + t) (b + (2 ^ t - 1)) w' := by
  classical
  have h0flip : 2 ^ (t - 1) ≤ flips w ⟨0, hs⟩ := hw.2 ⟨0, hs⟩
  have hpos_flips : 0 < flips w ⟨0, hs⟩ := lt_of_lt_of_le (Nat.two_pow_pos (t - 1)) h0flip
  have hex0 : ∃ x0 : Finset (Fin s), 0 < w x0 := by
    by_contra hno
    push Not at hno
    have hzero : flips w ⟨0, hs⟩ = 0 := by
      unfold flips
      apply Finset.sum_eq_zero
      intro x _
      have hx0 : w x = 0 := Nat.eq_zero_of_le_zero (hno x)
      simp [hx0]
    omega
  obtain ⟨x0, hx0⟩ := hex0
  let w0 : Finset (Fin s) → Nat := fun x => w (symmDiff x x0)
  have hw0_valid : Valid t s b w0 :=
    ⟨by simpa [w0, sum_symmDiff] using hw.1, fun i => by simpa [w0, flips_symmDiff] using hw.2 i⟩
  have hw0_empty : 1 ≤ w0 ∅ := by
    have : w0 ∅ = w x0 := by simp [w0, symmDiff]
    omega
  let embL : Fin s ↪ Fin (s + t) := Fin.castAddEmb t
  let embR : Fin t ↪ Fin (s + t) := Fin.natAddEmb s
  let wL : Finset (Fin (s + t)) → Nat := fun x =>
    if ∀ j ∈ x, j.val < s then w0 (Finset.univ.filter (fun i : Fin s => embL i ∈ x)) else 0
  let wR : Finset (Fin (s + t)) → Nat := fun x =>
    if x ≠ ∅ ∧ ∀ j ∈ x, s ≤ j.val then 1 else 0
  let w' : Finset (Fin (s + t)) → Nat := fun x => wL x + wR x
  have hsumL : ∑ x : Finset (Fin (s + t)), wL x = ∑ y : Finset (Fin s), w0 y := by
    have h1 : ∑ x : Finset (Fin (s + t)), wL x =
        ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin (s + t)) => ∀ j ∈ x, j.val < s),
          w0 (Finset.univ.filter (fun i : Fin s => embL i ∈ x)) :=
      (Finset.sum_filter _ _).symm
    rw [h1]
    refine Finset.sum_bij (fun x _ => Finset.univ.filter (fun i : Fin s => embL i ∈ x))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      ext j
      constructor
      · intro hj
        have hlt := ha' j hj
        have hmem : (⟨j.val, hlt⟩ : Fin s) ∈ Finset.univ.filter (fun i : Fin s => embL i ∈ a) := by
          simp [embL, Fin.castAddEmb, hj]
        rw [hab] at hmem
        simpa [embL, Fin.castAddEmb] using hmem
      · intro hj
        have hlt := hb' j hj
        have hmem : (⟨j.val, hlt⟩ : Fin s) ∈ Finset.univ.filter (fun i : Fin s => embL i ∈ b) := by
          simp [embL, Fin.castAddEmb, hj]
        rw [← hab] at hmem
        simpa [embL, Fin.castAddEmb] using hmem
    · intro y _
      refine ⟨y.map embL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        exact i.isLt
      · ext i
        simp [embL]
  have hsumR : ∑ x : Finset (Fin (s + t)), wR x = 2 ^ t - 1 := by
    have h1 : ∑ x : Finset (Fin (s + t)), wR x =
        (Finset.univ.filter (fun x : Finset (Fin (s + t)) => x ≠ ∅ ∧ ∀ j ∈ x, s ≤ j.val)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [h1]
    have hbij : (Finset.univ.filter (fun x : Finset (Fin (s + t)) => x ≠ ∅ ∧ ∀ j ∈ x, s ≤ j.val)).card =
        ((Finset.univ : Finset (Finset (Fin t))).erase ∅).card := by
      refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i : Fin t => embR i ∈ x)) ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hemp
        apply hx'.1
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hge := hx'.2 j hj
        have hlt : j.val - s < t := by omega
        have hmem : (⟨j.val - s, hlt⟩ : Fin t) ∈ Finset.univ.filter (fun i : Fin t => embR i ∈ x) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq : embR ⟨j.val - s, hlt⟩ = j := Fin.ext (by change s + (j.val - s) = j.val; omega)
          rwa [heq]
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2.2
        have hb' := (Finset.mem_filter.mp hb).2.2
        ext j
        constructor
        · intro hj
          have hge := ha' j hj
          have hlt : j.val - s < t := by omega
          have heq : embR ⟨j.val - s, hlt⟩ = j := Fin.ext (by change s + (j.val - s) = j.val; omega)
          have hmem : (⟨j.val - s, hlt⟩ : Fin t) ∈ Finset.univ.filter (fun i : Fin t => embR i ∈ a) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hj⟩
          rw [hab] at hmem
          exact heq ▸ (Finset.mem_filter.mp hmem).2
        · intro hj
          have hge := hb' j hj
          have hlt : j.val - s < t := by omega
          have heq : embR ⟨j.val - s, hlt⟩ = j := Fin.ext (by change s + (j.val - s) = j.val; omega)
          have hmem : (⟨j.val - s, hlt⟩ : Fin t) ∈ Finset.univ.filter (fun i : Fin t => embR i ∈ b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hj⟩
          rw [← hab] at hmem
          exact heq ▸ (Finset.mem_filter.mp hmem).2
      · intro y hy
        have hyne : y ≠ ∅ := (Finset.mem_erase.mp hy).1
        refine ⟨y.map embR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro hemp
          apply hyne
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have : embR i ∈ y.map embR := Finset.mem_map_of_mem embR hi
          rw [hemp] at this
          exact Finset.notMem_empty _ this
        · intro j hj
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
          change s ≤ s + i.val; omega
        · ext i
          simp [embR]
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  refine ⟨w', ?_, ?_⟩
  · have hsum : ∑ x : Finset (Fin (s + t)), w' x =
        (∑ x : Finset (Fin (s + t)), wL x) + (∑ x : Finset (Fin (s + t)), wR x) := by
      simp [w', Finset.sum_add_distrib]
    rw [hsum, hsumL, hsumR]
    exact Nat.add_le_add_right hw0_valid.1 _
  · intro i
    by_cases his : i.val < s
    · let i0 : Fin s := ⟨i.val, his⟩
      have hi_eq : embL i0 = i := Fin.ext rfl
      have hge : flips w0 i0 ≤ flips w' i := by
        unfold flips
        let img := (Finset.univ.filter (fun y : Finset (Fin s) => i0 ∉ y)).image (fun y => y.map embL)
        have hsub : img ⊆ Finset.univ.filter (fun x : Finset (Fin (s + t)) => i ∉ x) := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro hm
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp hm
          have : k = i0 := embL.injective (hkeq.trans hi_eq.symm)
          exact (Finset.mem_filter.mp hy).2 (this ▸ hk)
        calc
          ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin s) => i0 ∉ y), min (w0 y) (w0 (insert i0 y))
              ≤ ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin s) => i0 ∉ y),
                  min (w' (y.map embL)) (w' (insert i (y.map embL))) := by
                apply Finset.sum_le_sum
                intro y _
                have h1 : w0 y ≤ w' (y.map embL) := by
                  have hlt_all : ∀ j ∈ y.map embL, j.val < s := by
                    intro j hj; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj; exact k.isLt
                  have hfil : Finset.univ.filter (fun k : Fin s => embL k ∈ y.map embL) = y := by ext k; simp [embL]
                  have : wL (y.map embL) = w0 y := by dsimp only [wL]; rw [if_pos hlt_all, hfil]
                  dsimp only [w']; omega
                have h2 : w0 (insert i0 y) ≤ w' (insert i (y.map embL)) := by
                  have hins : insert i (y.map embL) = (insert i0 y).map embL := by
                    rw [← hi_eq, Finset.map_insert]
                  rw [hins]
                  have hlt_all : ∀ j ∈ (insert i0 y).map embL, j.val < s := by
                    intro j hj; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj; exact k.isLt
                  have hfil : Finset.univ.filter (fun k : Fin s => embL k ∈ (insert i0 y).map embL) = insert i0 y := by
                    ext k; simp [embL]
                  have : wL ((insert i0 y).map embL) = w0 (insert i0 y) := by dsimp only [wL]; rw [if_pos hlt_all, hfil]
                  dsimp only [w']; omega
                exact min_le_min h1 h2
          _ = ∑ x ∈ img, min (w' x) (w' (insert i x)) := by
                symm
                rw [Finset.sum_image]
                intro a _ b _ hab
                exact Finset.map_injective embL hab
          _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin (s + t)) => i ∉ x),
                min (w' x) (w' (insert i x)) := Finset.sum_le_sum_of_subset hsub
      exact (hw0_valid.2 i0).trans hge
    · let j0 : Fin t := ⟨i.val - s, by omega⟩
      have hi_eq : embR j0 = i := Fin.ext (by change s + (i.val - s) = i.val; omega)
      let T : Finset (Finset (Fin t)) := Finset.univ.filter (fun y : Finset (Fin t) => j0 ∉ y)
      have hTcard : T.card = 2 ^ (t - 1) := by
        have hbij : T.card = (Finset.univ : Finset (Finset (Fin (t - 1)))).card := by
          let e : {k : Fin t // k ≠ j0} ≃ Fin (t - 1) :=
            Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl, Fintype.card_fin])
          refine Finset.card_bij (fun y hy => Finset.univ.filter (fun a : Fin (t - 1) => (e.symm a).val ∈ y))
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a ha b hb hab
            have hna : j0 ∉ a := (Finset.mem_filter.mp ha).2
            have hnb : j0 ∉ b := (Finset.mem_filter.mp hb).2
            ext k
            by_cases hkj : k = j0
            · subst hkj; simp [hna, hnb]
            · have hk_iff : ∀ u : Finset (Fin t),
                  k ∈ u ↔ e ⟨k, hkj⟩ ∈ Finset.univ.filter (fun z : Fin (t - 1) => (e.symm z).val ∈ u) := by
                intro u; simp
              rw [hk_iff a, hk_iff b, hab]
          · intro z _
            refine ⟨z.image (fun a => (e.symm a).val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp only [Finset.mem_image, not_exists, not_and]
              intro a _ h; exact (e.symm a).property h
            · ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨a', ha', heq⟩
                have : a' = a := e.symm.injective (Subtype.ext heq)
                exact this ▸ ha'
              · intro ha; exact ⟨a, ha, rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      let img := T.image (fun y => y.map embR)
      have hsub : img ⊆ Finset.univ.filter (fun x : Finset (Fin (s + t)) => i ∉ x) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hm
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp hm
        have : k = j0 := embR.injective (hkeq.trans hi_eq.symm)
        exact (Finset.mem_filter.mp hy).2 (this ▸ hk)
      have hw'_ge1 : ∀ y ∈ T, 1 ≤ min (w' (y.map embR)) (w' (insert i (y.map embR))) := by
        intro y _
        apply le_min
        · by_cases hy0 : y = ∅
          · subst hy0
            have hfil : Finset.univ.filter (fun k : Fin s => embL k ∈ (∅ : Finset (Fin (s + t)))) = ∅ := by simp
            have hL0 : wL ∅ = w0 ∅ := by simp [wL, hfil]
            simp only [Finset.map_empty, w', hL0]
            omega
          · have hne : y.map embR ≠ ∅ := by
              intro hemp
              apply hy0
              rw [Finset.eq_empty_iff_forall_notMem]
              intro k hk
              have : embR k ∈ y.map embR := Finset.mem_map_of_mem embR hk
              rw [hemp] at this
              exact Finset.notMem_empty _ this
            have hge : ∀ j ∈ y.map embR, s ≤ j.val := by
              intro j hj; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj; change s ≤ s + k.val; omega
            have hR1 : wR (y.map embR) = 1 := by dsimp only [wR]; rw [if_pos ⟨hne, hge⟩]
            dsimp only [w']; omega
        · have hne : insert i (y.map embR) ≠ ∅ := Finset.insert_ne_empty _ _
          have hge : ∀ j ∈ insert i (y.map embR), s ≤ j.val := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · omega
            · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj'; change s ≤ s + k.val; omega
          have hR1 : wR (insert i (y.map embR)) = 1 := by dsimp only [wR]; rw [if_pos ⟨hne, hge⟩]
          dsimp only [w']; omega
      unfold flips
      calc
        2 ^ (t - 1) = T.card := hTcard.symm
        _ = ∑ _y ∈ T, 1 := by simp
        _ ≤ ∑ y ∈ T, min (w' (y.map embR)) (w' (insert i (y.map embR))) := Finset.sum_le_sum hw'_ge1
        _ = ∑ x ∈ img, min (w' x) (w' (insert i x)) := by
              symm
              rw [Finset.sum_image]
              intro a _ b _ hab
              exact Finset.map_injective embR hab
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin (s + t)) => i ∉ x),
              min (w' x) (w' (insert i x)) := Finset.sum_le_sum_of_subset hsub

lemma valid_cube (t : Nat) (ht : 0 < t) :
    Valid t t (1 + (2 ^ t - 1)) (fun _ => 1) := by
  have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  · intro i
    unfold flips
    simp only [min_self, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter (fun x : Finset (Fin t) => i ∉ x)).card =
        (Finset.univ : Finset (Finset (Fin (t - 1)))).card := by
      let e : {k : Fin t // k ≠ i} ≃ Fin (t - 1) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl, Fintype.card_fin])
      refine Finset.card_bij (fun y _ => Finset.univ.filter (fun a : Fin (t - 1) => (e.symm a).val ∈ y))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        have hna : i ∉ a := (Finset.mem_filter.mp ha).2
        have hnb : i ∉ b := (Finset.mem_filter.mp hb).2
        ext k
        by_cases hki : k = i
        · subst hki; simp [hna, hnb]
        · have hk_iff : ∀ u : Finset (Fin t),
              k ∈ u ↔ e ⟨k, hki⟩ ∈ Finset.univ.filter (fun z : Fin (t - 1) => (e.symm z).val ∈ u) := by
            intro u; simp
          rw [hk_iff a, hk_iff b, hab]
      · intro z _
        refine ⟨z.image (fun a => (e.symm a).val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [Finset.mem_image, not_exists, not_and]
          intro a _ h; exact (e.symm a).property h
        · ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨a', ha', heq⟩
            have : a' = a := e.symm.injective (Subtype.ext heq)
            exact this ▸ ha'
          · intro ha; exact ⟨a, ha, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

lemma valid_cast {t s1 s2 b : Nat} (h : s1 = s2) (w : Finset (Fin s1) → Nat) (hw : Valid t s1 b w) :
    ∃ w' : Finset (Fin s2) → Nat, Valid t s2 b w' := by
  subst h; exact ⟨w, hw⟩

lemma attach_cubes {t s q b : Nat} (ht : 0 < t) (hs : 0 < s) (w : Finset (Fin s) → Nat)
    (hw : Valid t s b w) :
    ∃ w' : Finset (Fin (s + q * t)) → Nat, Valid t (s + q * t) (b + q * (2 ^ t - 1)) w' := by
  induction q with
  | zero => exact valid_cast (by ring) w (by simpa using hw)
  | succ q ih =>
    obtain ⟨w1, hw1⟩ := ih
    obtain ⟨w2, hw2⟩ := attach_cube ht (by omega) w1 hw1
    have h1 : s + q * t + t = s + (q + 1) * t := by ring
    have h2 : b + q * (2 ^ t - 1) + (2 ^ t - 1) = b + (q + 1) * (2 ^ t - 1) := by ring
    rw [h2] at hw2
    exact valid_cast h1 w2 hw2

lemma tiling_upper_bound {t n : Nat} (ht : 0 < t) (hn : t ≤ n) :
    ∃ w : Finset (Fin n) → Nat,
      Valid t n (1 + (n / t) * (2 ^ t - 1) + (2 ^ t - 2 ^ (t - n % t))) w := by
  classical
  set q := n / t
  set r := n % t
  have hq_pos : 1 ≤ q := Nat.div_pos hn ht
  have hr_lt : r < t := Nat.mod_lt n ht
  have hnq : t + (q - 1) * t = q * t := by
    have : 1 + (q - 1) = q := by omega
    calc t + (q - 1) * t = (1 + (q - 1)) * t := by ring
    _ = q * t := by rw [this]
  have hn_eq : q * t + r = n := by
    have := Nat.div_add_mod n t
    rw [mul_comm] at this
    exact this
  obtain ⟨w_base, hw_base⟩ := attach_cubes ht ht (fun _ => 1) (valid_cube t ht) (q := q - 1)
  have hwb_cast : ∃ w0 : Finset (Fin (q * t)) → Nat, Valid t (q * t) (1 + q * (2 ^ t - 1)) w0 := by
    have hb_eq : 1 + (2 ^ t - 1) + (q - 1) * (2 ^ t - 1) = 1 + q * (2 ^ t - 1) := by
      have : 1 + (q - 1) = q := by omega
      calc 1 + (2 ^ t - 1) + (q - 1) * (2 ^ t - 1) = 1 + (1 + (q - 1)) * (2 ^ t - 1) := by ring
      _ = 1 + q * (2 ^ t - 1) := by rw [this]
    rw [hb_eq] at hw_base
    exact valid_cast hnq w_base hw_base
  by_cases hr0 : r = 0
  · obtain ⟨w0, hw0⟩ := hwb_cast
    have hsub : 2 ^ t - 2 ^ (t - r) = 0 := by simp [hr0]
    rw [hsub, Nat.add_zero]
    exact valid_cast (by omega) w0 hw0
  · let B0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < t)
    let blocks : Fin q → Finset (Fin n) := fun c =>
      Finset.univ.filter (fun i : Fin n => c.val * t ≤ i.val ∧ i.val < (c.val + 1) * t)
    let tailBlock : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n => i.val < t - r ∨ q * t ≤ i.val)
    let fam : Finset (Finset (Fin n)) :=
      (Finset.univ.biUnion (fun c : Fin q => (blocks c).powerset)) ∪ tailBlock.powerset
    let w : Finset (Fin n) → Nat := fun x => if x ∈ fam then 1 else 0
    have hcard_block : ∀ c : Fin q, (blocks c).card = t := by
      intro c
      have hbij : (blocks c).card = (Finset.univ : Finset (Fin t)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val - c.val * t, by
          have := (Finset.mem_filter.mp hi).2
          have hmul : (c.val + 1) * t = c.val * t + t := by ring
          omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val hab
          dsimp at this
          exact Fin.ext (by omega)
        · intro j _
          have hlt : c.val * t + j.val < n := by
            have h1 : (c.val + 1) * t ≤ q * t := Nat.mul_le_mul_right t c.isLt
            have : c.val * t + j.val < (c.val + 1) * t := by nlinarith [j.isLt]
            omega
          refine ⟨⟨c.val * t + j.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · dsimp; omega
          · dsimp; nlinarith [j.isLt]
          · exact Fin.ext (by dsimp; omega)
      simpa using hbij
    have hcard_tail : tailBlock.card = t := by
      let A1 := Finset.univ.filter (fun i : Fin n => i.val < t - r)
      let A2 := Finset.univ.filter (fun i : Fin n => q * t ≤ i.val)
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        have : t ≤ q * t := by nlinarith
        omega
      have hunion : tailBlock = A1 ∪ A2 := by
        ext i; simp [tailBlock, A1, A2]
      have hA1 : A1.card = t - r := by
        have hbij : A1.card = (Finset.univ : Finset (Fin (t - r))).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          · intro j _
            exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
        simpa using hbij
      have hA2 : A2.card = r := by
        have hbij : A2.card = (Finset.univ : Finset (Fin r)).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val - q * t, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a ha b hb hab
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have := congrArg Fin.val hab; dsimp at this
            exact Fin.ext (by omega)
          · intro j _
            exact ⟨⟨q * t + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
        simpa using hbij
      rw [hunion, Finset.card_union_of_disjoint hdisj, hA1, hA2]
      omega
    have hcube_flips : ∀ (Q : Finset (Fin n)), Q.card = t → Q.powerset ⊆ fam →
        ∀ i ∈ Q, 2 ^ (t - 1) ≤ flips w i := by
      intro Q hQcard hQsub i hiQ
      let T := (Q.erase i).powerset
      have hTcard : T.card = 2 ^ (t - 1) := by
        rw [Finset.card_powerset, Finset.card_erase_of_mem hiQ, hQcard]
      have hsub : T ⊆ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x) := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hi => ?_⟩
        exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hx hi)).1 rfl
      unfold flips
      calc
        2 ^ (t - 1) = T.card := hTcard.symm
        _ = ∑ _x ∈ T, 1 := by simp
        _ ≤ ∑ x ∈ T, min (w x) (w (insert i x)) := by
              apply Finset.sum_le_sum
              intro x hx
              have hxQ : x ⊆ Q := (Finset.mem_powerset.mp hx).trans (Finset.erase_subset i Q)
              have hixQ : insert i x ⊆ Q := Finset.insert_subset hiQ hxQ
              have h1 : x ∈ fam := hQsub (Finset.mem_powerset.mpr hxQ)
              have h2 : insert i x ∈ fam := hQsub (Finset.mem_powerset.mpr hixQ)
              simp [w, h1, h2]
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x), min (w x) (w (insert i x)) :=
              Finset.sum_le_sum_of_subset hsub
    refine ⟨w, ?_, ?_⟩
    · have hsum_eq2 : ∑ x : Finset (Fin n), w x = fam.card := by
        calc ∑ x : Finset (Fin n), w x = ∑ x ∈ fam, 1 := by
              rw [← Finset.sum_filter]
              have hfeq : Finset.univ.filter (fun x => x ∈ fam) = fam := by ext x; simp
              rw [hfeq]
        _ = fam.card := by simp
      rw [hsum_eq2]
      let U := Finset.univ.biUnion (fun c : Fin q => (blocks c).powerset)
      have hU_card : U.card ≤ 1 + q * (2 ^ t - 1) := by
        have hU_eq : U ⊆ insert ∅ (Finset.univ.biUnion (fun c : Fin q => (blocks c).powerset.erase ∅)) := by
          intro x hx
          by_cases hx0 : x = ∅
          · subst hx0; exact Finset.mem_insert_self _ _
          · obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hx
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_erase.mpr ⟨hx0, hxc⟩⟩)
        calc
          U.card ≤ (insert ∅ (Finset.univ.biUnion (fun c : Fin q => (blocks c).powerset.erase ∅))).card :=
            Finset.card_le_card hU_eq
          _ ≤ 1 + (Finset.univ.biUnion (fun c : Fin q => (blocks c).powerset.erase ∅)).card := by
            have := Finset.card_insert_le (∅ : Finset (Fin n)) (Finset.univ.biUnion (fun c : Fin q => (blocks c).powerset.erase ∅))
            omega
          _ ≤ 1 + ∑ c : Fin q, ((blocks c).powerset.erase ∅).card :=
            Nat.add_le_add_left Finset.card_biUnion_le 1
          _ = 1 + q * (2 ^ t - 1) := by
            congr 1
            have hterm : ∀ c : Fin q, ((blocks c).powerset.erase ∅).card = 2 ^ t - 1 := by
              intro c
              rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset, hcard_block c]
            simp [hterm]
      let shared := (Finset.univ.filter (fun i : Fin n => i.val < t - r)).powerset
      have hsh_sub1 : shared ⊆ U := by
        intro x hx
        refine Finset.mem_biUnion.mpr ⟨⟨0, hq_pos⟩, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_powerset]
        intro i hi
        have := (Finset.mem_filter.mp (Finset.mem_powerset.mp hx hi)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      have hsh_sub2 : shared ⊆ tailBlock.powerset := by
        intro x hx
        rw [Finset.mem_powerset]
        intro i hi
        have := (Finset.mem_filter.mp (Finset.mem_powerset.mp hx hi)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl this⟩
      have hsh_card : shared.card = 2 ^ (t - r) := by
        rw [Finset.card_powerset]
        congr 1
        have hbij : (Finset.univ.filter (fun i : Fin n => i.val < t - r)).card =
            (Finset.univ : Finset (Fin (t - r))).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          · intro j _
            exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
        simpa using hbij
      have hinter_ge : 2 ^ (t - r) ≤ (U ∩ tailBlock.powerset).card := by
        rw [← hsh_card]
        exact Finset.card_le_card (Finset.subset_inter hsh_sub1 hsh_sub2)
      have htail_card : tailBlock.powerset.card = 2 ^ t := by rw [Finset.card_powerset, hcard_tail]
      have hadd := Finset.card_union_add_card_inter U tailBlock.powerset
      change (U ∪ tailBlock.powerset).card ≤ _
      have hpow_le : 2 ^ (t - r) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (Nat.sub_le t r)
      omega
    · intro i
      by_cases hiq : i.val < q * t
      · let c : Fin q := ⟨i.val / t, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hiq)⟩
        have hic : i ∈ blocks c := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact Nat.div_mul_le_self i.val t
          · have h1 := Nat.div_add_mod i.val t
            have h2 := Nat.mod_lt i.val ht
            have h3 : (c.val + 1) * t = c.val * t + t := by ring
            have h4 : c.val * t = t * (i.val / t) := by dsimp [c]; ring
            omega
        have hsub : (blocks c).powerset ⊆ fam := by
          intro x hx
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hx⟩)
        exact hcube_flips (blocks c) (hcard_block c) hsub i hic
      · have hit : i ∈ tailBlock := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by omega)⟩
        exact hcube_flips tailBlock hcard_tail Finset.subset_union_right i hit

def shiftAxis {s : Nat} (j : Fin s) (w : Finset (Fin s) → Nat) (x : Finset (Fin s)) : Nat :=
  if j ∈ x then min (w (x.erase j)) (w x) else max (w x) (w (insert j x))

lemma four_num_min (a b c d : Nat) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by
  omega

lemma shiftAxis_sum {s : Nat} (j : Fin s) (w : Finset (Fin s) → Nat) :
    ∑ x : Finset (Fin s), shiftAxis j w x = ∑ x : Finset (Fin s), w x := by
  classical
  let L := Finset.univ.filter (fun x : Finset (Fin s) => j ∉ x)
  let R := Finset.univ.filter (fun x : Finset (Fin s) => j ∈ x)
  have hpart : ∀ f : Finset (Fin s) → Nat,
      ∑ x : Finset (Fin s), f x = ∑ x ∈ L, (f x + f (insert j x)) := by
    intro f
    have hu : (Finset.univ : Finset (Finset (Fin s))) = L ∪ R := by ext x; simp [L, R]; tauto
    have hdisj : Disjoint L R := by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hR : ∑ x ∈ R, f x = ∑ x ∈ L, f (insert j x) := by
      symm
      refine Finset.sum_bij (fun x _ => insert j x) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j x⟩
      · intro a ha b hb hab
        have hna := (Finset.mem_filter.mp ha).2
        have hnb := (Finset.mem_filter.mp hb).2
        have := congrArg (fun z => z.erase j) hab
        rwa [Finset.erase_insert hna, Finset.erase_insert hnb] at this
      · intro y hy
        have hjy := (Finset.mem_filter.mp hy).2
        exact ⟨y.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j y⟩,
          Finset.insert_erase hjy⟩
    rw [hu, Finset.sum_union hdisj, hR, ← Finset.sum_add_distrib]
  rw [hpart (shiftAxis j w), hpart w]
  apply Finset.sum_congr rfl
  intro x hx
  have hnj : j ∉ x := (Finset.mem_filter.mp hx).2
  have hin : j ∈ insert j x := Finset.mem_insert_self j x
  simp only [shiftAxis, hnj, ↓reduceIte, hin, Finset.erase_insert hnj]
  omega

lemma shiftAxis_flips_ge {s : Nat} (j i : Fin s) (w : Finset (Fin s) → Nat) :
    flips w i ≤ flips (shiftAxis j w) i := by
  classical
  by_cases hji : j = i
  · subst hji
    unfold flips
    apply Finset.sum_le_sum
    intro x hx
    have hnj : j ∉ x := (Finset.mem_filter.mp hx).2
    have hin : j ∈ insert j x := Finset.mem_insert_self j x
    simp only [shiftAxis, hnj, ↓reduceIte, hin, Finset.erase_insert hnj]
    omega
  · unfold flips
    let Li := Finset.univ.filter (fun x : Finset (Fin s) => i ∉ x)
    let L0 := Li.filter (fun x => j ∉ x)
    let L1 := Li.filter (fun x => j ∈ x)
    have hpart : ∀ f : Finset (Fin s) → Nat,
        ∑ x ∈ Li, f x = ∑ x ∈ L0, (f x + f (insert j x)) := by
      intro f
      have hu : Li = L0 ∪ L1 := by ext x; simp [L0, L1, em]; tauto
      have hdisj : Disjoint L0 L1 := by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      have hL1 : ∑ x ∈ L1, f x = ∑ x ∈ L0, f (insert j x) := by
        symm
        refine Finset.sum_bij (fun x _ => insert j x) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro x hx
          have hx1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self j x⟩
          simp [Ne.symm hji, hx1]
        · intro a ha b hb hab
          have hna := (Finset.mem_filter.mp ha).2
          have hnb := (Finset.mem_filter.mp hb).2
          have := congrArg (fun z => z.erase j) hab
          rwa [Finset.erase_insert hna, Finset.erase_insert hnb] at this
        · intro y hy
          have hyi := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
          have hjy := (Finset.mem_filter.mp hy).2
          refine ⟨y.erase j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.notMem_erase j y⟩, Finset.insert_erase hjy⟩
          intro hm; exact hyi (Finset.mem_of_mem_erase hm)
      rw [hu, Finset.sum_union hdisj, hL1, ← Finset.sum_add_distrib]
    rw [hpart (fun x => min (w x) (w (insert i x))),
      hpart (fun x => min (shiftAxis j w x) (shiftAxis j w (insert i x)))]
    apply Finset.sum_le_sum
    intro x hx
    have hnj : j ∉ x := (Finset.mem_filter.mp hx).2
    have hnj_ix : j ∉ insert i x := by simp [hji, hnj]
    have hj_jx : j ∈ insert j x := Finset.mem_insert_self j x
    have hj_ijx : j ∈ insert i (insert j x) := Finset.mem_insert_of_mem hj_jx
    have her1 : (insert j x).erase j = x := Finset.erase_insert hnj
    have her2 : (insert i (insert j x)).erase j = insert i x := by
      rw [Finset.insert_comm, Finset.erase_insert hnj_ix]
    have hins2 : insert j (insert i x) = insert i (insert j x) := Finset.insert_comm j i x
    simp only [shiftAxis, hnj, hnj_ix, hj_jx, hj_ijx, ↓reduceIte, her1, her2, hins2]
    exact four_num_min (w x) (w (insert j x)) (w (insert i x)) (w (insert i (insert j x)))

lemma shiftAxis_pot_lt {s : Nat} (j : Fin s) (w : Finset (Fin s) → Nat)
    (x0 : Finset (Fin s)) (hnj0 : j ∉ x0) (hlt : w x0 < w (insert j x0)) :
    ∑ x : Finset (Fin s), shiftAxis j w x * x.card < ∑ x : Finset (Fin s), w x * x.card := by
  classical
  let L := Finset.univ.filter (fun x : Finset (Fin s) => j ∉ x)
  let R := Finset.univ.filter (fun x : Finset (Fin s) => j ∈ x)
  have hpart : ∀ f : Finset (Fin s) → Nat,
      ∑ x : Finset (Fin s), f x * x.card =
        ∑ x ∈ L, (f x * x.card + f (insert j x) * (x.card + 1)) := by
    intro f
    have hu : (Finset.univ : Finset (Finset (Fin s))) = L ∪ R := by ext x; simp [L, R]; tauto
    have hdisj : Disjoint L R := by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hR : ∑ x ∈ R, f x * x.card = ∑ x ∈ L, f (insert j x) * (x.card + 1) := by
      symm
      refine Finset.sum_bij (fun x _ => insert j x) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j x⟩
      · intro a ha b hb hab
        have hna := (Finset.mem_filter.mp ha).2
        have hnb := (Finset.mem_filter.mp hb).2
        have := congrArg (fun z => z.erase j) hab
        rwa [Finset.erase_insert hna, Finset.erase_insert hnb] at this
      · intro y hy
        have hjy := (Finset.mem_filter.mp hy).2
        exact ⟨y.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j y⟩,
          Finset.insert_erase hjy⟩
      · intro x hx
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hx).2]
    rw [hu, Finset.sum_union hdisj, hR, ← Finset.sum_add_distrib]
  rw [hpart (shiftAxis j w), hpart w]
  apply Finset.sum_lt_sum
  · intro x hx
    have hnj := (Finset.mem_filter.mp hx).2
    have hin : j ∈ insert j x := Finset.mem_insert_self j x
    simp only [shiftAxis, hnj, ↓reduceIte, hin, Finset.erase_insert hnj]
    by_cases h : w x ≤ w (insert j x)
    · rw [max_eq_right h, min_eq_left h]; nlinarith
    · rw [max_eq_left (Nat.le_of_not_ge h), min_eq_right (Nat.le_of_not_ge h)]
  · refine ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hnj0⟩, ?_⟩
    have hin : j ∈ insert j x0 := Finset.mem_insert_self j x0
    simp only [shiftAxis, hnj0, ↓reduceIte, hin, Finset.erase_insert hnj0]
    rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]
    nlinarith

lemma exists_downClosed {t s b : Nat} (w : Finset (Fin s) → Nat) (hw : Valid t s b w) :
    ∃ w' : Finset (Fin s) → Nat, Valid t s b w' ∧ DownClosed w' := by
  classical
  have haux : ∀ P : Nat, ∀ w : Finset (Fin s) → Nat,
      (∑ x : Finset (Fin s), w x * x.card) = P → Valid t s b w →
      ∃ w' : Finset (Fin s) → Nat, Valid t s b w' ∧ DownClosed w' := by
    intro P
    induction P using Nat.strong_induction_on with
    | ind P ih =>
      intro w hP hw
      by_cases hstep : ∃ (j : Fin s) (x0 : Finset (Fin s)), j ∉ x0 ∧ w x0 < w (insert j x0)
      · obtain ⟨j, x0, hnj0, hlt⟩ := hstep
        let w1 := shiftAxis j w
        have hw1 : Valid t s b w1 :=
          ⟨by rw [shiftAxis_sum]; exact hw.1, fun i => (hw.2 i).trans (shiftAxis_flips_ge j i w)⟩
        have hP1 : ∑ x : Finset (Fin s), w1 x * x.card < P := hP ▸ shiftAxis_pot_lt j w x0 hnj0 hlt
        exact ih _ hP1 w1 rfl hw1
      · push Not at hstep
        refine ⟨w, hw, ?_⟩
        intro x y hxy
        have hdiff : ∀ k : Nat, ∀ x y : Finset (Fin s), x ⊆ y → (y \ x).card = k → w y ≤ w x := by
          intro k
          induction k with
          | zero =>
            intro x y hxy hk
            have hemp : y \ x = ∅ := Finset.card_eq_zero.mp hk
            have heq : y = x := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hxy
            rw [heq]
          | succ k ihk =>
            intro x y hxy hk
            have hne : (y \ x).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨j, hj⟩ := hne
            have hjy : j ∈ y := (Finset.mem_sdiff.mp hj).1
            have hnjx : j ∉ x := (Finset.mem_sdiff.mp hj).2
            have hsub1 : insert j x ⊆ y := Finset.insert_subset hjy hxy
            have hcard1 : (y \ insert j x).card = k := by
              have heq : y \ insert j x = (y \ x).erase j := by ext z; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
              rw [heq, Finset.card_erase_of_mem hj, hk]
              omega
            exact (ihk (insert j x) y hsub1 hcard1).trans (hstep j x hnjx)
        exact hdiff (y \ x).card x y hxy rfl
  exact haux _ w rfl hw

lemma flips_downClosed {s : Nat} (w : Finset (Fin s) → Nat) (hd : DownClosed w) (i : Fin s) :
    flips w i = ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => i ∈ x), w x := by
  classical
  unfold flips
  refine Finset.sum_bij (fun x _ => insert i x) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i x⟩
  · intro a ha b hb hab
    have hna := (Finset.mem_filter.mp ha).2
    have hnb := (Finset.mem_filter.mp hb).2
    have := congrArg (fun z => z.erase i) hab
    rwa [Finset.erase_insert hna, Finset.erase_insert hnb] at this
  · intro y hy
    have hiy := (Finset.mem_filter.mp hy).2
    exact ⟨y.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i y⟩,
      Finset.insert_erase hiy⟩
  · intro x _
    exact min_eq_right (hd x (insert i x) (Finset.subset_insert i x))

def DownClosedSet {n : Nat} (B : Finset (Finset (Fin n))) : Prop :=
  ∀ x y : Finset (Fin n), x ⊆ y → y ∈ B → x ∈ B

noncomputable def phi {n : Nat} (B : Finset (Finset (Fin n))) : ℝ :=
  ∑ y ∈ B, (1 : ℝ) / ((y.card : ℝ) + 1)

noncomputable def psi (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else (2 * u - 1) / (Real.logb 2 u + 1)

lemma psi_one : psi 1 = 1 := by
  unfold psi
  norm_num

lemma continuous_poly_sum {n : Nat} (B : Finset (Finset (Fin n))) :
    Continuous (fun x : ℝ => ∑ y ∈ B, x ^ y.card) := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x : ℝ => ∑ y ∈ insert a s, x ^ y.card) =
        fun x : ℝ => x ^ a.card + ∑ y ∈ s, x ^ y.card := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (continuous_pow a.card).add ih

lemma logb_two_one_add_mem (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.logb 2 (1 + x) ∧ Real.logb 2 (1 + x) ≤ 1 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  constructor
  · exact Real.logb_nonneg h2 (by linarith)
  · rw [Real.logb_le_iff_le_rpow h2 (by linarith), Real.rpow_one]
    linarith

lemma rpow_logb_comm (u x : ℝ) (hu : 0 < u) (hx : 0 ≤ x) :
    u ^ Real.logb 2 (1 + x) = (1 + x) ^ Real.logb 2 u := by
  have h1x : 0 < 1 + x := by linarith
  rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos h1x, Real.logb, Real.logb]
  congr 1
  ring

lemma rpow_step_ineq (α a b : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    (a + b) ^ α ≤ a ^ α + ((2 : ℝ) ^ α - 1) * b ^ α := by
  by_cases hab0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    by_cases hαz : α = 0
    · subst hαz; simp
    · simp [Real.zero_rpow hαz]
  · have hab_pos : 0 < a + b := by positivity
    set u := b / (a + b)
    have hu0 : 0 ≤ u := div_nonneg hb (le_of_lt hab_pos)
    have hu_half : u ≤ 1 / 2 := by rw [div_le_iff₀ hab_pos]; linarith
    have h1mu : 1 - u = a / (a + b) := by dsimp [u]; field_simp [ne_of_gt hab_pos]; ring
    have hconc := Real.concaveOn_rpow hα0 hα1
    have h2_ge : (0 : ℝ) ≤ (2 : ℝ) ^ α - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα0
      linarith
    have hc1 : (1 - 2 * u) * (1 : ℝ) ^ α + (2 * u) * ((1 / 2 : ℝ)) ^ α ≤ (1 - u) ^ α := by
      have hcomb : (1 - 2 * u) * (1 : ℝ) + (2 * u) * (1 / 2 : ℝ) = 1 - u := by ring
      have h := hconc.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith : (0 : ℝ) ≤ 1 - 2 * u) (by linarith : (0 : ℝ) ≤ 2 * u)
        (by ring : (1 - 2 * u) + 2 * u = 1)
      simp only [smul_eq_mul, hcomb] at h
      exact h
    have hc2 : (1 - 2 * u) * (0 : ℝ) ^ α + (2 * u) * ((1 / 2 : ℝ)) ^ α ≤ u ^ α := by
      have hcomb : (1 - 2 * u) * (0 : ℝ) + (2 * u) * (1 / 2 : ℝ) = u := by ring
      have h := hconc.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith : (0 : ℝ) ≤ 1 - 2 * u) (by linarith : (0 : ℝ) ≤ 2 * u)
        (by ring : (1 - 2 * u) + 2 * u = 1)
      simp only [smul_eq_mul, hcomb] at h
      exact h
    have hhalf : (2 : ℝ) ^ α * ((1 / 2 : ℝ)) ^ α = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have hzero_nn : (0 : ℝ) ≤ (1 - 2 * u) * ((2 : ℝ) ^ α - 1) * (0 : ℝ) ^ α := by
      have : (0 : ℝ) ≤ (0 : ℝ) ^ α := Real.rpow_nonneg (le_refl 0) α
      have h1 : 0 ≤ (1 - 2 * u) := by linarith
      positivity
    have hunit : 1 ≤ (1 - u) ^ α + ((2 : ℝ) ^ α - 1) * u ^ α := by
      have hmul := mul_le_mul_of_nonneg_left hc2 h2_ge
      have h1a : (1 : ℝ) ^ α = 1 := Real.one_rpow α
      rw [h1a, mul_one] at hc1
      nlinarith [hhalf, hzero_nn]
    have hscale := mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg (le_of_lt hab_pos) α)
    rw [mul_one, mul_add] at hscale
    have hL : (a + b) ^ α * (1 - u) ^ α = a ^ α := by
      rw [h1mu, ← Real.mul_rpow (le_of_lt hab_pos) (div_nonneg ha (le_of_lt hab_pos))]
      congr 1; field_simp [ne_of_gt hab_pos]
    have hR : (a + b) ^ α * (((2 : ℝ) ^ α - 1) * u ^ α) = ((2 : ℝ) ^ α - 1) * b ^ α := by
      rw [mul_left_comm, ← Real.mul_rpow (le_of_lt hab_pos) hu0]
      congr 2; dsimp [u]; field_simp [ne_of_gt hab_pos]
    linarith

lemma card_filter_split {α : Type*} [DecidableEq α] (B : Finset α) (P : α → Prop) [DecidablePred P] :
    (B.filter (fun y => ¬ P y)).card + (B.filter P).card = B.card := by
  have hu : B.filter (fun y => ¬ P y) ∪ B.filter P = B := by ext y; simp [em]; tauto
  have hd : Disjoint (B.filter (fun y => ¬ P y)) (B.filter P) := by
    rw [Finset.disjoint_left]; intro y h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma poly_ge_rpow : ∀ (n : Nat) (B : Finset (Finset (Fin n))),
    DownClosedSet B → B.Nonempty → ∀ x : ℝ, 0 < x → x ≤ 1 →
    (B.card : ℝ) ^ Real.logb 2 (1 + x) ≤ ∑ y ∈ B, x ^ y.card := by
  intro n
  induction n with
  | zero =>
    intro B _ hne x _ _
    have hsub : B = {∅} := by
      ext y
      constructor
      · intro _; rw [Finset.mem_singleton]; ext i; exact Fin.elim0 i
      · intro hy
        rw [Finset.mem_singleton] at hy; subst hy
        obtain ⟨z, hz⟩ := hne
        have hz0 : z = ∅ := by ext i; exact Fin.elim0 i
        exact hz0 ▸ hz
    subst hsub
    simp
  | succ n ih =>
    intro B hdc hne x hx0 hx1
    classical
    let last : Fin (n + 1) := Fin.last n
    let emb : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
    let proj : Finset (Fin (n + 1)) → Finset (Fin n) := fun y => Finset.univ.filter (fun i : Fin n => emb i ∈ y)
    let B0 : Finset (Finset (Fin n)) := (B.filter (fun y => last ∉ y)).image proj
    let B1 : Finset (Finset (Fin n)) := (B.filter (fun y => last ∈ y)).image proj
    have hproj_inj0 : Set.InjOn proj (B.filter (fun y => last ∉ y)) := by
      intro a ha b hb hab
      have hna := (Finset.mem_filter.mp ha).2
      have hnb := (Finset.mem_filter.mp hb).2
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [last, hna, hnb]
      · intro i
        have h1 : emb i ∈ a ↔ i ∈ proj a := by simp [proj]
        have h2 : emb i ∈ b ↔ i ∈ proj b := by simp [proj]
        change emb i ∈ a ↔ emb i ∈ b
        rw [h1, h2, hab]
    have hproj_inj1 : Set.InjOn proj (B.filter (fun y => last ∈ y)) := by
      intro a ha b hb hab
      have hna := (Finset.mem_filter.mp ha).2
      have hnb := (Finset.mem_filter.mp hb).2
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [last, hna, hnb]
      · intro i
        have h1 : emb i ∈ a ↔ i ∈ proj a := by simp [proj]
        have h2 : emb i ∈ b ↔ i ∈ proj b := by simp [proj]
        change emb i ∈ a ↔ emb i ∈ b
        rw [h1, h2, hab]
    have hrec0 : ∀ y : Finset (Fin (n + 1)), last ∉ y → (proj y).map emb = y := by
      intro y hny
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Finset.mem_map, proj, Finset.mem_filter, Finset.mem_univ, true_and, last, hny, iff_false, not_exists]
        intro i ⟨_, hi⟩; exact (Fin.castSucc_ne_last i) hi
      · intro i
        simp only [Finset.mem_map, proj, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, hkeq⟩; exact (emb.injective hkeq) ▸ hk
        · intro hi; exact ⟨i, hi, rfl⟩
    have hrec1 : ∀ y : Finset (Fin (n + 1)), last ∈ y → insert last ((proj y).map emb) = y := by
      intro y hly
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [last, hly]
      · intro i
        simp only [Finset.mem_insert, Finset.mem_map, proj, Finset.mem_filter, Finset.mem_univ, true_and,
          last, (Fin.castSucc_ne_last i), false_or]
        constructor
        · rintro ⟨k, hk, hkeq⟩; exact (emb.injective hkeq) ▸ hk
        · intro hi; exact ⟨i, hi, rfl⟩
    have hB0_mem : ∀ z : Finset (Fin n), z ∈ B0 ↔ z.map emb ∈ B := by
      intro z
      constructor
      · intro hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [hrec0 y (Finset.mem_filter.mp hy).2]
        exact (Finset.mem_filter.mp hy).1
      · intro hz
        refine Finset.mem_image.mpr ⟨z.map emb, Finset.mem_filter.mpr ⟨hz, ?_⟩, ?_⟩
        · simp only [Finset.mem_map, not_exists, not_and]
          intro i _ hi; exact (Fin.castSucc_ne_last i) hi
        · ext i; simp [proj, emb]
    have hB1_mem : ∀ z : Finset (Fin n), z ∈ B1 ↔ insert last (z.map emb) ∈ B := by
      intro z
      constructor
      · intro hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [hrec1 y (Finset.mem_filter.mp hy).2]
        exact (Finset.mem_filter.mp hy).1
      · intro hz
        refine Finset.mem_image.mpr ⟨insert last (z.map emb), Finset.mem_filter.mpr ⟨hz, Finset.mem_insert_self _ _⟩, ?_⟩
        ext i
        simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map, emb, last]
        have hne : Fin.castSuccEmb i ≠ Fin.last n := Fin.castSucc_ne_last i
        simp [hne]
    have hB1_sub_B0 : B1 ⊆ B0 := by
      intro z hz
      rw [hB0_mem]
      exact hdc (z.map emb) (insert last (z.map emb)) (Finset.subset_insert _ _) ((hB1_mem z).mp hz)
    have hdc0 : DownClosedSet B0 := by
      intro u v huv hv; rw [hB0_mem] at hv ⊢
      exact hdc (u.map emb) (v.map emb) (Finset.map_subset_map.mpr huv) hv
    have hdc1 : DownClosedSet B1 := by
      intro u v huv hv; rw [hB1_mem] at hv ⊢
      exact hdc (insert last (u.map emb)) (insert last (v.map emb))
        (Finset.insert_subset_insert last (Finset.map_subset_map.mpr huv)) hv
    have hcard_eq : B.card = B0.card + B1.card := by
      rw [Finset.card_image_of_injOn hproj_inj0, Finset.card_image_of_injOn hproj_inj1]
      exact (card_filter_split B (fun y => last ∈ y)).symm
    have hsum_eq : ∑ y ∈ B, x ^ y.card = (∑ z ∈ B0, x ^ z.card) + x * (∑ z ∈ B1, x ^ z.card) := by
      have hpart : B = B.filter (fun y => last ∉ y) ∪ B.filter (fun y => last ∈ y) := by
        ext y; simp [em]; tauto
      have hdisj : Disjoint (B.filter (fun y => last ∉ y)) (B.filter (fun y => last ∈ y)) := by
        rw [Finset.disjoint_left]; intro y h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hpart, Finset.sum_union hdisj]
      congr 1
      · rw [Finset.sum_image hproj_inj0]
        apply Finset.sum_congr rfl
        intro y hy
        have hcardy : (proj y).card = y.card := by rw [← Finset.card_map emb, hrec0 y (Finset.mem_filter.mp hy).2]
        rw [hcardy]
      · rw [Finset.mul_sum, Finset.sum_image hproj_inj1]
        apply Finset.sum_congr rfl
        intro y hy
        have hnlast : last ∉ (proj y).map emb := by
          simp only [Finset.mem_map, not_exists, not_and]
          intro i _ hi; exact (Fin.castSucc_ne_last i) hi
        have hcardy : y.card = (proj y).card + 1 := by
          conv_lhs => rw [← hrec1 y (Finset.mem_filter.mp hy).2]
          rw [Finset.card_insert_of_notMem hnlast, Finset.card_map]
        rw [hcardy, pow_succ']
    have hB0_ne : B0.Nonempty := by
      obtain ⟨y, hy⟩ := hne
      have hemp : ∅ ∈ B := hdc ∅ y (Finset.empty_subset y) hy
      exact ⟨∅, (hB0_mem ∅).mpr (by simpa using hemp)⟩
    have hih0 := ih B0 hdc0 hB0_ne x hx0 hx1
    have hle_card : B1.card ≤ B0.card := Finset.card_le_card hB1_sub_B0
    set α := Real.logb 2 (1 + x)
    have hα := logb_two_one_add_mem x (le_of_lt hx0) hx1
    have h2α : (2 : ℝ) ^ α - 1 = x := by
      have : (2 : ℝ) ^ α = 1 + x := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      linarith
    rw [hsum_eq]
    by_cases hB1_emp : B1 = ∅
    · have hcardB : B.card = B0.card := by rw [hcard_eq, hB1_emp, Finset.card_empty, Nat.add_zero]
      rw [hcardB, hB1_emp, Finset.sum_empty, mul_zero, add_zero]
      exact hih0
    · have hB1_ne : B1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB1_emp
      have hih1 := ih B1 hdc1 hB1_ne x hx0 hx1
      have hstep := rpow_step_ineq α (B0.card : ℝ) (B1.card : ℝ) hα.1 hα.2
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.mpr hle_card)
      rw [h2α] at hstep
      have hcast : (B.card : ℝ) = (B0.card : ℝ) + (B1.card : ℝ) := by exact_mod_cast hcard_eq
      rw [hcast]
      have hmul : x * (B1.card : ℝ) ^ α ≤ x * ∑ z ∈ B1, x ^ z.card :=
        mul_le_mul_of_nonneg_left hih1 (le_of_lt hx0)
      linarith

lemma integral_rpow_logb (u : ℝ) (hu : 1 ≤ u) :
    ∫ x in (0 : ℝ)..1, u ^ Real.logb 2 (1 + x) = psi u := by
  have hu_pos : 0 < u := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 u := Real.logb_nonneg (by norm_num) hu
  have heq : Set.EqOn (fun x : ℝ => u ^ Real.logb 2 (1 + x))
      (fun x : ℝ => (1 + x) ^ Real.logb 2 u) (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact rpow_logb_comm u x hu_pos hx.1
  rw [intervalIntegral.integral_congr heq]
  have hcomp : ∫ x in (0 : ℝ)..1, (1 + x) ^ Real.logb 2 u =
      ∫ y in (1 : ℝ)..2, y ^ Real.logb 2 u := by
    have h := intervalIntegral.integral_comp_add_left (f := fun y : ℝ => y ^ Real.logb 2 u) (a := (0 : ℝ)) (b := 1) 1
    norm_num at h
    exact h
  rw [hcomp, integral_rpow (Or.inl (by linarith))]
  have h2pow : (2 : ℝ) ^ (Real.logb 2 u + 1) = 2 * u := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hu_pos]
    ring
  rw [h2pow, Real.one_rpow]
  unfold psi
  have hnot : ¬ u ≤ 0 := by linarith
  simp [hnot]

lemma phi_eq_integral {n : Nat} (B : Finset (Finset (Fin n))) :
    phi B = ∫ x in (0 : ℝ)..1, ∑ y ∈ B, x ^ y.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [phi]
  | @insert a s ha ih =>
    have hphi : phi (insert a s) = (1 : ℝ) / ((a.card : ℝ) + 1) + phi s := Finset.sum_insert ha
    have hfun : (fun x : ℝ => ∑ y ∈ insert a s, x ^ y.card) =
        fun x : ℝ => x ^ a.card + ∑ y ∈ s, x ^ y.card := by
      funext x; exact Finset.sum_insert ha
    rw [hphi, hfun, intervalIntegral.integral_add ((continuous_pow a.card).intervalIntegrable 0 1)
      ((continuous_poly_sum s).intervalIntegrable 0 1), integral_pow, ih]
    simp

lemma continuousOn_rpow_logb (u : ℝ) (hu : 1 ≤ u) :
    ContinuousOn (fun x : ℝ => u ^ Real.logb 2 (1 + x)) (Set.Icc 0 1) := by
  have hu_pos : 0 < u := by linarith
  have hcon : ContinuousOn (fun x : ℝ => (1 + x) ^ Real.logb 2 u) (Set.Icc 0 1) := by
    apply ContinuousOn.rpow_const
    · exact (continuous_const.add continuous_id).continuousOn
    · intro x hx; left; linarith [hx.1]
  refine hcon.congr (fun x hx => rpow_logb_comm u x hu_pos hx.1)

lemma phi_ge_psi {n : Nat} (B : Finset (Finset (Fin n))) (hdc : DownClosedSet B) :
    psi (B.card : ℝ) ≤ phi B := by
  by_cases hemp : B = ∅
  · subst hemp; simp [psi, phi]
  · have hne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hcard_ge : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    rw [phi_eq_integral B, ← integral_rpow_logb (B.card : ℝ) hcard_ge]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    · exact (continuousOn_rpow_logb _ hcard_ge).intervalIntegrable_of_Icc (by norm_num)
    · exact (continuous_poly_sum B).intervalIntegrable 0 1
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        have h0in : (∅ : Finset (Fin n)) ∈ B := by
          obtain ⟨y, hy⟩ := hne; exact hdc ∅ y (Finset.empty_subset y) hy
        simp only [add_zero, Real.logb_one, Real.rpow_zero]
        have h1 : (1 : ℝ) = (0 : ℝ) ^ (∅ : Finset (Fin n)).card := by simp
        rw [h1]
        exact Finset.single_le_sum (fun y _ => pow_nonneg (le_refl (0 : ℝ)) y.card) h0in
      · exact poly_ge_rpow n B hdc hne x (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hx.2

lemma mul_log_step_ineq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    a * Real.log a + b * Real.log b + 2 * b * Real.log 2 ≤ (a + b) * Real.log (a + b) := by
  have hab : 0 < a + b := by linarith
  set u := b / (a + b)
  have hu0 : 0 < u := div_pos hb hab
  have hu_half : u ≤ 1 / 2 := by rw [div_le_iff₀ hab]; linarith
  have h1mu : 1 - u = a / (a + b) := by dsimp [u]; field_simp [ne_of_gt hab]; ring
  have hconv := Real.convexOn_mul_log
  have h1 : (1 - u) * Real.log (1 - u) ≤
      (1 - 2 * u) * ((1 : ℝ) * Real.log 1) + (2 * u) * ((1 / 2 : ℝ) * Real.log (1 / 2)) := by
    have hcomb : (1 - 2 * u) * (1 : ℝ) + (2 * u) * (1 / 2 : ℝ) = 1 - u := by ring
    have h := hconv.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (by linarith : (0 : ℝ) ≤ 1 - 2 * u) (by linarith : (0 : ℝ) ≤ 2 * u)
      (by ring : (1 - 2 * u) + 2 * u = 1)
    simp only [smul_eq_mul, hcomb] at h
    exact h
  have h2 : u * Real.log u ≤
      (1 - 2 * u) * ((0 : ℝ) * Real.log 0) + (2 * u) * ((1 / 2 : ℝ) * Real.log (1 / 2)) := by
    have hcomb : (1 - 2 * u) * (0 : ℝ) + (2 * u) * (1 / 2 : ℝ) = u := by ring
    have h := hconv.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (by linarith : (0 : ℝ) ≤ 1 - 2 * u) (by linarith : (0 : ℝ) ≤ 2 * u)
      (by ring : (1 - 2 * u) + 2 * u = 1)
    simp only [smul_eq_mul, hcomb] at h
    exact h
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hunit : (1 - u) * Real.log (1 - u) + u * Real.log u + 2 * u * Real.log 2 ≤ 0 := by
    simp only [Real.log_one, mul_zero, zero_mul, zero_add, hlog_half] at h1 h2
    linarith
  have hmul := mul_le_mul_of_nonneg_left hunit (le_of_lt hab)
  rw [mul_zero] at hmul
  have hL1 : (a + b) * ((1 - u) * Real.log (1 - u)) = a * Real.log a - a * Real.log (a + b) := by
    rw [h1mu, Real.log_div (ne_of_gt ha) (ne_of_gt hab)]
    field_simp [ne_of_gt hab]
  have hL2 : (a + b) * (u * Real.log u) = b * Real.log b - b * Real.log (a + b) := by
    dsimp [u]
    rw [Real.log_div (ne_of_gt hb) (ne_of_gt hab)]
    field_simp [ne_of_gt hab]
  have hL3 : (a + b) * (2 * u * Real.log 2) = 2 * b * Real.log 2 := by
    dsimp [u]; field_simp [ne_of_gt hab]
  linarith

lemma sum_card_le_half_logb : ∀ (n : Nat) (B : Finset (Finset (Fin n))),
    DownClosedSet B → B.Nonempty →
    (∑ y ∈ B, (y.card : ℝ)) ≤ (B.card : ℝ) * Real.logb 2 (B.card : ℝ) / 2 := by
  intro n
  induction n with
  | zero =>
    intro B _ hne
    have hsub : B = {∅} := by
      ext y
      constructor
      · intro _; rw [Finset.mem_singleton]; ext i; exact Fin.elim0 i
      · intro hy; rw [Finset.mem_singleton] at hy; subst hy
        obtain ⟨z, hz⟩ := hne
        have hz0 : z = ∅ := by ext i; exact Fin.elim0 i
        exact hz0 ▸ hz
    subst hsub
    simp
  | succ n ih =>
    intro B hdc hne
    classical
    let last : Fin (n + 1) := Fin.last n
    let emb : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
    let proj : Finset (Fin (n + 1)) → Finset (Fin n) := fun y => Finset.univ.filter (fun i : Fin n => emb i ∈ y)
    let B0 : Finset (Finset (Fin n)) := (B.filter (fun y => last ∉ y)).image proj
    let B1 : Finset (Finset (Fin n)) := (B.filter (fun y => last ∈ y)).image proj
    have hproj_inj0 : Set.InjOn proj (B.filter (fun y => last ∉ y)) := by
      intro a ha b hb hab
      have hna := (Finset.mem_filter.mp ha).2
      have hnb := (Finset.mem_filter.mp hb).2
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [last, hna, hnb]
      · intro i
        have h1 : emb i ∈ a ↔ i ∈ proj a := by simp [proj]
        have h2 : emb i ∈ b ↔ i ∈ proj b := by simp [proj]
        change emb i ∈ a ↔ emb i ∈ b
        rw [h1, h2, hab]
    have hproj_inj1 : Set.InjOn proj (B.filter (fun y => last ∈ y)) := by
      intro a ha b hb hab
      have hna := (Finset.mem_filter.mp ha).2
      have hnb := (Finset.mem_filter.mp hb).2
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [last, hna, hnb]
      · intro i
        have h1 : emb i ∈ a ↔ i ∈ proj a := by simp [proj]
        have h2 : emb i ∈ b ↔ i ∈ proj b := by simp [proj]
        change emb i ∈ a ↔ emb i ∈ b
        rw [h1, h2, hab]
    have hrec0 : ∀ y : Finset (Fin (n + 1)), last ∉ y → (proj y).map emb = y := by
      intro y hny
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Finset.mem_map, proj, Finset.mem_filter, Finset.mem_univ, true_and, last, hny, iff_false, not_exists]
        intro i ⟨_, hi⟩; exact (Fin.castSucc_ne_last i) hi
      · intro i
        simp only [Finset.mem_map, proj, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, hkeq⟩; exact (emb.injective hkeq) ▸ hk
        · intro hi; exact ⟨i, hi, rfl⟩
    have hrec1 : ∀ y : Finset (Fin (n + 1)), last ∈ y → insert last ((proj y).map emb) = y := by
      intro y hly
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [last, hly]
      · intro i
        simp only [Finset.mem_insert, Finset.mem_map, proj, Finset.mem_filter, Finset.mem_univ, true_and,
          last, (Fin.castSucc_ne_last i), false_or]
        constructor
        · rintro ⟨k, hk, hkeq⟩; exact (emb.injective hkeq) ▸ hk
        · intro hi; exact ⟨i, hi, rfl⟩
    have hB0_mem : ∀ z : Finset (Fin n), z ∈ B0 ↔ z.map emb ∈ B := by
      intro z
      constructor
      · intro hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [hrec0 y (Finset.mem_filter.mp hy).2]
        exact (Finset.mem_filter.mp hy).1
      · intro hz
        refine Finset.mem_image.mpr ⟨z.map emb, Finset.mem_filter.mpr ⟨hz, ?_⟩, ?_⟩
        · simp only [Finset.mem_map, not_exists, not_and]
          intro i _ hi; exact (Fin.castSucc_ne_last i) hi
        · ext i; simp [proj, emb]
    have hB1_mem : ∀ z : Finset (Fin n), z ∈ B1 ↔ insert last (z.map emb) ∈ B := by
      intro z
      constructor
      · intro hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [hrec1 y (Finset.mem_filter.mp hy).2]
        exact (Finset.mem_filter.mp hy).1
      · intro hz
        refine Finset.mem_image.mpr ⟨insert last (z.map emb), Finset.mem_filter.mpr ⟨hz, Finset.mem_insert_self _ _⟩, ?_⟩
        ext i
        simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map, emb, last]
        have hne : Fin.castSuccEmb i ≠ Fin.last n := Fin.castSucc_ne_last i
        simp [hne]
    have hB1_sub_B0 : B1 ⊆ B0 := by
      intro z hz
      rw [hB0_mem]
      exact hdc (z.map emb) (insert last (z.map emb)) (Finset.subset_insert _ _) ((hB1_mem z).mp hz)
    have hdc0 : DownClosedSet B0 := by
      intro u v huv hv; rw [hB0_mem] at hv ⊢
      exact hdc (u.map emb) (v.map emb) (Finset.map_subset_map.mpr huv) hv
    have hdc1 : DownClosedSet B1 := by
      intro u v huv hv; rw [hB1_mem] at hv ⊢
      exact hdc (insert last (u.map emb)) (insert last (v.map emb))
        (Finset.insert_subset_insert last (Finset.map_subset_map.mpr huv)) hv
    have hcard_eq : B.card = B0.card + B1.card := by
      rw [Finset.card_image_of_injOn hproj_inj0, Finset.card_image_of_injOn hproj_inj1]
      exact (card_filter_split B (fun y => last ∈ y)).symm
    have hsum_eq : (∑ y ∈ B, (y.card : ℝ)) =
        (∑ z ∈ B0, (z.card : ℝ)) + (∑ z ∈ B1, (z.card : ℝ)) + (B1.card : ℝ) := by
      have hpart : B = B.filter (fun y => last ∉ y) ∪ B.filter (fun y => last ∈ y) := by
        ext y; simp [em]; tauto
      have hdisj : Disjoint (B.filter (fun y => last ∉ y)) (B.filter (fun y => last ∈ y)) := by
        rw [Finset.disjoint_left]; intro y h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hpart, Finset.sum_union hdisj]
      have h0 : ∑ y ∈ B.filter (fun y => last ∉ y), (y.card : ℝ) = ∑ z ∈ B0, (z.card : ℝ) := by
        rw [Finset.sum_image hproj_inj0]
        apply Finset.sum_congr rfl
        intro y hy
        have hcardy : (proj y).card = y.card := by rw [← Finset.card_map emb, hrec0 y (Finset.mem_filter.mp hy).2]
        exact_mod_cast hcardy.symm
      have h1 : ∑ y ∈ B.filter (fun y => last ∈ y), (y.card : ℝ) =
          (∑ z ∈ B1, (z.card : ℝ)) + (B1.card : ℝ) := by
        have h1' : ∑ z ∈ B1, ((z.card : ℝ) + 1) = (∑ z ∈ B1, (z.card : ℝ)) + (B1.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← h1', Finset.sum_image hproj_inj1]
        apply Finset.sum_congr rfl
        intro y hy
        have hnlast : last ∉ (proj y).map emb := by
          simp only [Finset.mem_map, not_exists, not_and]
          intro i _ hi; exact (Fin.castSucc_ne_last i) hi
        have hcardy : y.card = (proj y).card + 1 := by
          conv_lhs => rw [← hrec1 y (Finset.mem_filter.mp hy).2]
          rw [Finset.card_insert_of_notMem hnlast, Finset.card_map]
        exact_mod_cast hcardy
      rw [h0, h1, add_assoc]
    have hB0_ne : B0.Nonempty := by
      obtain ⟨y, hy⟩ := hne
      have hemp : ∅ ∈ B := hdc ∅ y (Finset.empty_subset y) hy
      exact ⟨∅, (hB0_mem ∅).mpr (by simpa using hemp)⟩
    have hih0 := ih B0 hdc0 hB0_ne
    have hle_card : B1.card ≤ B0.card := Finset.card_le_card hB1_sub_B0
    rw [hsum_eq]
    by_cases hB1_emp : B1 = ∅
    · have hcardB : B.card = B0.card := by rw [hcard_eq, hB1_emp, Finset.card_empty, Nat.add_zero]
      rw [hcardB, hB1_emp, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, add_zero, add_zero]
      exact hih0
    · have hB1_ne : B1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB1_emp
      have hih1 := ih B1 hdc1 hB1_ne
      have ha_pos : (0 : ℝ) < B0.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB0_ne)
      have hb_pos : (0 : ℝ) < B1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB1_ne)
      have hstep := mul_log_step_ineq (B0.card : ℝ) (B1.card : ℝ) ha_pos hb_pos (Nat.cast_le.mpr hle_card)
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hcast : (B.card : ℝ) = (B0.card : ℝ) + (B1.card : ℝ) := by exact_mod_cast hcard_eq
      rw [hcast]
      have hdiv : ((B0.card : ℝ) * Real.logb 2 B0.card + (B1.card : ℝ) * Real.logb 2 B1.card) / 2 + B1.card ≤
          ((B0.card : ℝ) + B1.card) * Real.logb 2 ((B0.card : ℝ) + B1.card) / 2 := by
        simp only [Real.logb]
        rw [← sub_nonneg]
        have hnum : (((B0.card : ℝ) + B1.card) * (Real.log ((B0.card : ℝ) + B1.card) / Real.log 2) / 2 -
            (((B0.card : ℝ) * (Real.log B0.card / Real.log 2) +
              (B1.card : ℝ) * (Real.log B1.card / Real.log 2)) / 2 + B1.card)) =
            (((B0.card : ℝ) + B1.card) * Real.log ((B0.card : ℝ) + B1.card) -
              ((B0.card : ℝ) * Real.log B0.card + (B1.card : ℝ) * Real.log B1.card + 2 * B1.card * Real.log 2)) /
              (2 * Real.log 2) := by
          field_simp [ne_of_gt hlog2_pos]
        rw [hnum]
        exact div_nonneg (by linarith) (by positivity)
      linarith

lemma psi_pow_two (t : Nat) (ht : 0 < t) :
    psi ((2 ^ (t - 1) : Nat) : ℝ) = ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ) := by
  have hd_pos : (0 : ℝ) < (2 ^ (t - 1) : Nat) := by positivity
  have hnot : ¬ ((2 ^ (t - 1) : Nat) : ℝ) ≤ 0 := by linarith
  unfold psi
  simp only [hnot, ↓reduceIte]
  have hcast : ((2 ^ (t - 1) : Nat) : ℝ) = (2 : ℝ) ^ (t - 1) := by norm_cast
  have hlog : Real.logb 2 ((2 ^ (t - 1) : Nat) : ℝ) = ((t - 1 : Nat) : ℝ) := by
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog]
  have hden : ((t - 1 : Nat) : ℝ) + 1 = (t : ℝ) := by
    have : t - 1 + 1 = t := by omega
    exact_mod_cast this
  have hnum : 2 * ((2 ^ (t - 1) : Nat) : ℝ) - 1 = ((2 ^ t - 1 : Nat) : ℝ) := by
    have hpow1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hpow2 : 2 * 2 ^ (t - 1) = 2 ^ t := by
      have : t = (t - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    rw [Nat.cast_sub hpow1, Nat.cast_one, ← hpow2]
    push_cast
    ring
  rw [hden, hnum]

lemma psi_mono (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) : psi a ≤ psi b := by
  have hb : 1 ≤ b := le_trans ha hab
  rw [← integral_rpow_logb a ha, ← integral_rpow_logb b hb]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
  · exact (continuousOn_rpow_logb a ha).intervalIntegrable_of_Icc (by norm_num)
  · exact (continuousOn_rpow_logb b hb).intervalIntegrable_of_Icc (by norm_num)
  · intro x hx
    exact Real.rpow_le_rpow (by linarith) hab (logb_two_one_add_mem x hx.1 hx.2).1

lemma psi_subadd (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : psi (a + b) ≤ psi a + psi b := by
  have hab : 1 ≤ a + b := by linarith
  rw [← integral_rpow_logb (a + b) hab, ← integral_rpow_logb a ha, ← integral_rpow_logb b hb,
    ← intervalIntegral.integral_add ((continuousOn_rpow_logb a ha).intervalIntegrable_of_Icc (by norm_num))
      ((continuousOn_rpow_logb b hb).intervalIntegrable_of_Icc (by norm_num))]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
  · exact (continuousOn_rpow_logb (a + b) hab).intervalIntegrable_of_Icc (by norm_num)
  · exact ((continuousOn_rpow_logb a ha).add (continuousOn_rpow_logb b hb)).intervalIntegrable_of_Icc (by norm_num)
  · intro x hx
    set α := Real.logb 2 (1 + x)
    have hα := logb_two_one_add_mem x hx.1 hx.2
    have hconc := Real.concaveOn_rpow hα.1 hα.2
    have hab_pos : 0 < a + b := by linarith
    have hc1 : (a / (a + b)) * (a + b) ^ α + (b / (a + b)) * (0 : ℝ) ^ α ≤ a ^ α := by
      have hcomb : (a / (a + b)) * (a + b) + (b / (a + b)) * (0 : ℝ) = a := by field_simp [ne_of_gt hab_pos]; ring
      have h := hconc.2 (Set.mem_Ici.mpr (le_of_lt hab_pos)) (Set.mem_Ici.mpr (le_refl 0))
        (div_nonneg (by linarith) (le_of_lt hab_pos) : (0 : ℝ) ≤ a / (a + b))
        (div_nonneg (by linarith) (le_of_lt hab_pos) : (0 : ℝ) ≤ b / (a + b))
        (by field_simp [ne_of_gt hab_pos] : a / (a + b) + b / (a + b) = 1)
      simp only [smul_eq_mul, hcomb] at h
      exact h
    have hc2 : (b / (a + b)) * (a + b) ^ α + (a / (a + b)) * (0 : ℝ) ^ α ≤ b ^ α := by
      have hcomb : (b / (a + b)) * (a + b) + (a / (a + b)) * (0 : ℝ) = b := by field_simp [ne_of_gt hab_pos]; ring
      have h := hconc.2 (Set.mem_Ici.mpr (le_of_lt hab_pos)) (Set.mem_Ici.mpr (le_refl 0))
        (div_nonneg (by linarith) (le_of_lt hab_pos) : (0 : ℝ) ≤ b / (a + b))
        (div_nonneg (by linarith) (le_of_lt hab_pos) : (0 : ℝ) ≤ a / (a + b))
        (by field_simp [ne_of_gt hab_pos]; ring : b / (a + b) + a / (a + b) = 1)
      simp only [smul_eq_mul, hcomb] at h
      exact h
    have h0nn : (0 : ℝ) ≤ (0 : ℝ) ^ α := Real.rpow_nonneg (le_refl 0) α
    have h0a : 0 ≤ (b / (a + b)) * (0 : ℝ) ^ α := mul_nonneg (div_nonneg (by linarith) (le_of_lt hab_pos)) h0nn
    have h0b : 0 ≤ (a / (a + b)) * (0 : ℝ) ^ α := mul_nonneg (div_nonneg (by linarith) (le_of_lt hab_pos)) h0nn
    have hsum : (a / (a + b)) * (a + b) ^ α + (b / (a + b)) * (a + b) ^ α = (a + b) ^ α := by
      rw [← add_mul]; field_simp [ne_of_gt hab_pos]
    linarith

lemma psi_two_layers (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    psi (a + b - 1) + 1 ≤ psi a + psi b := by
  have hab1 : 1 ≤ a + b - 1 := by linarith
  have hL : psi (a + b - 1) + 1 =
      ∫ x in (0 : ℝ)..1, ((a + b - 1) ^ Real.logb 2 (1 + x) + (1 : ℝ) ^ Real.logb 2 (1 + x)) := by
    rw [intervalIntegral.integral_add ((continuousOn_rpow_logb (a + b - 1) hab1).intervalIntegrable_of_Icc (by norm_num))
      ((continuousOn_rpow_logb 1 le_rfl).intervalIntegrable_of_Icc (by norm_num)),
      integral_rpow_logb (a + b - 1) hab1, integral_rpow_logb 1 le_rfl, psi_one]
  have hR : psi a + psi b =
      ∫ x in (0 : ℝ)..1, (a ^ Real.logb 2 (1 + x) + b ^ Real.logb 2 (1 + x)) := by
    rw [intervalIntegral.integral_add ((continuousOn_rpow_logb a ha).intervalIntegrable_of_Icc (by norm_num))
      ((continuousOn_rpow_logb b hb).intervalIntegrable_of_Icc (by norm_num)),
      integral_rpow_logb a ha, integral_rpow_logb b hb]
  rw [hL, hR]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
  · exact ((continuousOn_rpow_logb (a + b - 1) hab1).add (continuousOn_rpow_logb 1 le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  · exact ((continuousOn_rpow_logb a ha).add (continuousOn_rpow_logb b hb)).intervalIntegrable_of_Icc (by norm_num)
  · intro x hx
    set α := Real.logb 2 (1 + x)
    have hα := logb_two_one_add_mem x hx.1 hx.2
    by_cases hsum2 : a + b = 2
    · have ha1 : a = 1 := by linarith
      have hb1 : b = 1 := by linarith
      subst ha1; subst hb1; norm_num
    · have hd_pos : 0 < a + b - 2 := lt_of_le_of_ne (by linarith) (fun h => hsum2 (by linarith))
      have hconc := Real.concaveOn_rpow hα.1 hα.2
      have hc1 : ((a - 1) / (a + b - 2)) * (a + b - 1) ^ α + ((b - 1) / (a + b - 2)) * (1 : ℝ) ^ α ≤ a ^ α := by
        have hcomb : ((a - 1) / (a + b - 2)) * (a + b - 1) + ((b - 1) / (a + b - 2)) * (1 : ℝ) = a := by
          field_simp [ne_of_gt hd_pos]; ring
        have h := hconc.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ a + b - 1))
          (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ (1 : ℝ)))
          (div_nonneg (by linarith) (le_of_lt hd_pos) : (0 : ℝ) ≤ (a - 1) / (a + b - 2))
          (div_nonneg (by linarith) (le_of_lt hd_pos) : (0 : ℝ) ≤ (b - 1) / (a + b - 2))
          (by field_simp [ne_of_gt hd_pos]; ring : (a - 1) / (a + b - 2) + (b - 1) / (a + b - 2) = 1)
        simp only [smul_eq_mul, hcomb] at h
        exact h
      have hc2 : ((b - 1) / (a + b - 2)) * (a + b - 1) ^ α + ((a - 1) / (a + b - 2)) * (1 : ℝ) ^ α ≤ b ^ α := by
        have hcomb : ((b - 1) / (a + b - 2)) * (a + b - 1) + ((a - 1) / (a + b - 2)) * (1 : ℝ) = b := by
          field_simp [ne_of_gt hd_pos]; ring
        have h := hconc.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ a + b - 1))
          (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ (1 : ℝ)))
          (div_nonneg (by linarith) (le_of_lt hd_pos) : (0 : ℝ) ≤ (b - 1) / (a + b - 2))
          (div_nonneg (by linarith) (le_of_lt hd_pos) : (0 : ℝ) ≤ (a - 1) / (a + b - 2))
          (by field_simp [ne_of_gt hd_pos]; ring : (b - 1) / (a + b - 2) + (a - 1) / (a + b - 2) = 1)
        simp only [smul_eq_mul, hcomb] at h
        exact h
      have hs1 : ((a - 1) / (a + b - 2)) * (a + b - 1) ^ α + ((b - 1) / (a + b - 2)) * (a + b - 1) ^ α = (a + b - 1) ^ α := by
        rw [← add_mul]; field_simp [ne_of_gt hd_pos]; ring
      have hs2 : ((b - 1) / (a + b - 2)) * (1 : ℝ) ^ α + ((a - 1) / (a + b - 2)) * (1 : ℝ) ^ α = (1 : ℝ) ^ α := by
        rw [← add_mul]; field_simp [ne_of_gt hd_pos]; ring
      linarith

lemma logb_two_three_lt : Real.logb 2 3 < 8 / 5 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [Real.logb_lt_iff_lt_rpow h2 (by norm_num)]
  have h5 : (3 : ℝ) ^ (5 : Nat) < ((2 : ℝ) ^ (8 / 5 : ℝ)) ^ (5 : Nat) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (8 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hle
  push Not at hle
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 5
  linarith

lemma base_gap_four : (7 : ℝ) / 78 < psi 3 + 1 / 2 - psi 4 := by
  have hpsi4 : psi 4 = 7 / 3 := by
    have := psi_pow_two 3 (by omega)
    norm_num at this
    exact this
  have hpsi3 : psi 3 = 5 / (Real.logb 2 3 + 1) := by
    unfold psi; norm_num
  rw [hpsi4, hpsi3]
  have hlog_pos : 0 < Real.logb 2 3 + 1 := by
    have : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
    linarith
  have hlt := logb_two_three_lt
  have hdiv : (25 : ℝ) / 13 < 5 / (Real.logb 2 3 + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) hlog_pos]
    linarith
  linarith

lemma gap_at_one_ge (N : ℝ) (hN : 4 ≤ N) :
    (7 : ℝ) / 78 < psi (N - 1) + 1 / 2 - psi N := by
  have hN1 : 1 ≤ N - 1 := by linarith
  have hN0 : 1 ≤ N := by linarith
  have hdiff_ge : psi 3 + 1 / 2 - psi 4 ≤ psi (N - 1) + 1 / 2 - psi N := by
    have h4 : (1 : ℝ) ≤ 4 := by norm_num
    have h3 : (1 : ℝ) ≤ 3 := by norm_num
    rw [← integral_rpow_logb 3 h3, ← integral_rpow_logb 4 h4,
      ← integral_rpow_logb (N - 1) hN1, ← integral_rpow_logb N hN0]
    have hsub1 : (∫ x in (0 : ℝ)..1, (3 : ℝ) ^ Real.logb 2 (1 + x)) -
        (∫ x in (0 : ℝ)..1, (4 : ℝ) ^ Real.logb 2 (1 + x)) =
        ∫ x in (0 : ℝ)..1, ((3 : ℝ) ^ Real.logb 2 (1 + x) - (4 : ℝ) ^ Real.logb 2 (1 + x)) :=
      (intervalIntegral.integral_sub ((continuousOn_rpow_logb 3 h3).intervalIntegrable_of_Icc (by norm_num))
        ((continuousOn_rpow_logb 4 h4).intervalIntegrable_of_Icc (by norm_num))).symm
    have hsub2 : (∫ x in (0 : ℝ)..1, (N - 1) ^ Real.logb 2 (1 + x)) -
        (∫ x in (0 : ℝ)..1, N ^ Real.logb 2 (1 + x)) =
        ∫ x in (0 : ℝ)..1, ((N - 1) ^ Real.logb 2 (1 + x) - N ^ Real.logb 2 (1 + x)) :=
      (intervalIntegral.integral_sub ((continuousOn_rpow_logb (N - 1) hN1).intervalIntegrable_of_Icc (by norm_num))
        ((continuousOn_rpow_logb N hN0).intervalIntegrable_of_Icc (by norm_num))).symm
    suffices hle : (∫ x in (0 : ℝ)..1, ((3 : ℝ) ^ Real.logb 2 (1 + x) - (4 : ℝ) ^ Real.logb 2 (1 + x))) ≤
        ∫ x in (0 : ℝ)..1, ((N - 1) ^ Real.logb 2 (1 + x) - N ^ Real.logb 2 (1 + x)) by
      linarith [hsub1, hsub2]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    · exact ((continuousOn_rpow_logb 3 h3).sub (continuousOn_rpow_logb 4 h4)).intervalIntegrable_of_Icc (by norm_num)
    · exact ((continuousOn_rpow_logb (N - 1) hN1).sub (continuousOn_rpow_logb N hN0)).intervalIntegrable_of_Icc (by norm_num)
    · intro x hx
      set α := Real.logb 2 (1 + x)
      have hα := logb_two_one_add_mem x hx.1 hx.2
      by_cases hN4 : N = 4
      · subst hN4; norm_num
      · have hd : 0 < N - 3 := by linarith
        have hconc := Real.concaveOn_rpow hα.1 hα.2
        have hc1 : ((1 : ℝ) / (N - 3)) * N ^ α + ((N - 4) / (N - 3)) * (3 : ℝ) ^ α ≤ (4 : ℝ) ^ α := by
          have hcomb : ((1 : ℝ) / (N - 3)) * N + ((N - 4) / (N - 3)) * 3 = 4 := by field_simp [ne_of_gt hd]; ring
          have h := hconc.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ N)) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3))
            (div_nonneg (by norm_num) (le_of_lt hd) : (0 : ℝ) ≤ (1 : ℝ) / (N - 3))
            (div_nonneg (by linarith) (le_of_lt hd) : (0 : ℝ) ≤ (N - 4) / (N - 3))
            (by field_simp [ne_of_gt hd]; ring : (1 : ℝ) / (N - 3) + (N - 4) / (N - 3) = 1)
          simp only [smul_eq_mul, hcomb] at h
          exact h
        have hc2 : ((N - 4) / (N - 3)) * N ^ α + ((1 : ℝ) / (N - 3)) * (3 : ℝ) ^ α ≤ (N - 1) ^ α := by
          have hcomb : ((N - 4) / (N - 3)) * N + ((1 : ℝ) / (N - 3)) * 3 = N - 1 := by field_simp [ne_of_gt hd]; ring
          have h := hconc.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ N)) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3))
            (div_nonneg (by linarith) (le_of_lt hd) : (0 : ℝ) ≤ (N - 4) / (N - 3))
            (div_nonneg (by norm_num) (le_of_lt hd) : (0 : ℝ) ≤ (1 : ℝ) / (N - 3))
            (by field_simp [ne_of_gt hd]; ring : (N - 4) / (N - 3) + (1 : ℝ) / (N - 3) = 1)
          simp only [smul_eq_mul, hcomb] at h
          exact h
        have hs1 : ((1 : ℝ) / (N - 3)) * N ^ α + ((N - 4) / (N - 3)) * N ^ α = N ^ α := by
          rw [← add_mul]; field_simp [ne_of_gt hd]; ring
        have hs2 : ((N - 4) / (N - 3)) * (3 : ℝ) ^ α + ((1 : ℝ) / (N - 3)) * (3 : ℝ) ^ α = (3 : ℝ) ^ α := by
          rw [← add_mul]; field_simp [ne_of_gt hd]; ring
        linarith
  linarith [base_gap_four]

lemma gap_case1_bound (t : Nat) (ht : 0 < t) (d : Nat) (hd : d = 2 ^ (t - 1)) :
    (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤
      (if d = 1 then 1 else psi ((d - 1 : Nat) : ℝ) + 1 - psi (d : ℝ)) := by
  by_cases ht1 : t = 1
  · subst ht1; subst hd; norm_num
  · by_cases ht2 : t = 2
    · subst ht2; subst hd
      have h2 : psi 2 = 3 / 2 := by
        have := psi_pow_two 2 (by omega); norm_num at this; exact this
      norm_num [psi_one, h2]
    · have ht3 : 3 ≤ t := by omega
      have hd4 : 4 ≤ d := by
        subst hd
        have : 2 ^ 2 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdne : d ≠ 1 := by omega
      simp only [hdne, ↓reduceIte]
      have hcast : ((d - 1 : Nat) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hg := gap_at_one_ge (d : ℝ) (by exact_mod_cast hd4)
      have hpos : (0 : ℝ) < 6 * ((t : ℝ) + 1) := by positivity
      have hsmall : (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]
        have : (3 : ℝ) ≤ t := by exact_mod_cast ht3
        linarith
      linarith

lemma log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have h1 : (2 : ℝ) < 3 * Real.log 2 := by
    have h8 : Real.exp 2 < (2 : ℝ) ^ (3 : Nat) := by
      have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (Real.exp_pos 2) h8
    rw [Real.log_exp, Real.log_pow] at hlog
    simpa using hlog
  linarith

lemma gap_case2_bound (t : Nat) (ht : 0 < t) :
    (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤ psi ((2 ^ (t - 1) + 1 : Nat) : ℝ) - psi ((2 ^ (t - 1) : Nat) : ℝ) := by
  by_cases ht1 : t = 1
  · subst ht1
    have h2 : psi 2 = 3 / 2 := by have := psi_pow_two 2 (by omega); norm_num at this; exact this
    norm_num [psi_one, h2]
  · by_cases ht2 : t = 2
    · subst ht2
      have h2 : psi 2 = 3 / 2 := by have := psi_pow_two 2 (by omega); norm_num at this; exact this
      have h3 : psi 3 = 5 / (Real.logb 2 3 + 1) := by unfold psi; norm_num
      have hlog_pos : 0 < Real.logb 2 3 + 1 := by
        have : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num); linarith
      have hlt := logb_two_three_lt
      have hdiv : (25 : ℝ) / 13 < 5 / (Real.logb 2 3 + 1) := by
        rw [div_lt_div_iff₀ (by norm_num) hlog_pos]; linarith
      norm_num [h2, h3]; linarith
    · have ht3 : 3 ≤ t := by omega
      set d : Nat := 2 ^ (t - 1)
      have hd4 : 4 ≤ d := by
        have : 2 ^ 2 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hpsi_d : psi (d : ℝ) = (2 * (d : ℝ) - 1) / (t : ℝ) := by
        rw [psi_pow_two t ht]
        have hpow1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        have hpow2 : 2 * d = 2 ^ t := by
          have : t = (t - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        rw [Nat.cast_sub hpow1, Nat.cast_one, ← hpow2]
        push_cast; ring
      have hpsi_d1 : psi ((d + 1 : Nat) : ℝ) = (2 * (d : ℝ) + 1) / (Real.logb 2 ((d : ℝ) + 1) + 1) := by
        unfold psi
        have hpos1 : (0 : ℝ) < ((d + 1 : Nat) : ℝ) := by positivity
        rw [if_neg (not_le.mpr hpos1)]
        push_cast
        ring
      have hlog_d : Real.logb 2 (d : ℝ) = (t : ℝ) - 1 := by
        have hcast : (d : ℝ) = (2 : ℝ) ^ (t - 1) := by dsimp [d]; norm_cast
        rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hlog_bound : Real.logb 2 ((d : ℝ) + 1) + 1 ≤ (t : ℝ) + 3 / (2 * (d : ℝ)) := by
        have hsplit : (d : ℝ) + 1 = (d : ℝ) * (1 + 1 / (d : ℝ)) := by field_simp [ne_of_gt hd_pos]
        rw [hsplit, Real.logb_mul (ne_of_gt hd_pos) (by positivity), hlog_d]
        have hln : Real.log (1 + 1 / (d : ℝ)) ≤ 1 / (d : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (d : ℝ))
          linarith
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h23 := log_two_gt_two_thirds
        have hdiv : Real.logb 2 (1 + 1 / (d : ℝ)) ≤ 3 / (2 * (d : ℝ)) := by
          rw [Real.logb, div_le_iff₀ hlog2_pos]
          have h1 : 3 / (2 * (d : ℝ)) * (2 / 3) = 1 / (d : ℝ) := by field_simp [ne_of_gt hd_pos]
          have h2 : 3 / (2 * (d : ℝ)) * (2 / 3) ≤ 3 / (2 * (d : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt h23) (by positivity)
          linarith
        linarith
      have hden_pos : 0 < Real.logb 2 ((d : ℝ) + 1) + 1 := by
        have : 0 ≤ Real.logb 2 ((d : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
        linarith
      have hlow : (2 * (d : ℝ) + 1) / ((t : ℝ) + 3 / (2 * (d : ℝ))) ≤ psi ((d + 1 : Nat) : ℝ) := by
        rw [hpsi_d1]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hlog_bound
      have hdiff : (1 : ℝ) / ((t : ℝ) + 1) ≤
          (2 * (d : ℝ) + 1) / ((t : ℝ) + 3 / (2 * (d : ℝ))) - (2 * (d : ℝ) - 1) / (t : ℝ) := by
        have hden1 : 0 < (t : ℝ) + 3 / (2 * (d : ℝ)) := by positivity
        have hden2 : 0 < (t : ℝ) + 1 := by positivity
        have hnum_eq : (2 * (d : ℝ) + 1) / ((t : ℝ) + 3 / (2 * (d : ℝ))) - (2 * (d : ℝ) - 1) / (t : ℝ) =
            (2 * (t : ℝ) - 3 + 3 / (2 * (d : ℝ))) / (((t : ℝ) + 3 / (2 * (d : ℝ))) * (t : ℝ)) := by
          field_simp [ne_of_gt hden1, ne_of_gt ht_pos, ne_of_gt hd_pos]; ring
        rw [hnum_eq, div_le_div_iff₀ hden2 (by positivity)]
        have ht_r : (3 : ℝ) ≤ t := by exact_mod_cast ht3
        have hd_r : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        have h32d : 3 / (2 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
      have h6 : (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤ 1 / ((t : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith
      linarith [hpsi_d]

lemma split_integral_eq (N b : ℝ) (hN : 4 ≤ N) (hb1 : 1 ≤ b) (hb2 : b ≤ N / 2) :
    ∫ x in (0 : ℝ)..1, ((N - b) ^ Real.logb 2 (1 + x) + x * b ^ Real.logb 2 (1 + x) - N ^ Real.logb 2 (1 + x)) =
      psi (N - b) + (psi (2 * b) - psi b) - psi N := by
  have hNb : 1 ≤ N - b := by linarith
  have h2b : 1 ≤ 2 * b := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hxb : Set.EqOn (fun x : ℝ => x * b ^ Real.logb 2 (1 + x))
      (fun x : ℝ => (2 * b) ^ Real.logb 2 (1 + x) - b ^ Real.logb 2 (1 + x)) (Set.uIcc 0 1) := by
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have h2pow : (2 : ℝ) ^ Real.logb 2 (1 + x) = 1 + x := Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hx.1])
    rw [h2pow]; ring
  have hc1 : IntervalIntegrable (fun x : ℝ => (N - b) ^ Real.logb 2 (1 + x)) MeasureTheory.volume 0 1 :=
    (continuousOn_rpow_logb (N - b) hNb).intervalIntegrable_of_Icc (by norm_num)
  have hc2 : IntervalIntegrable (fun x : ℝ => x * b ^ Real.logb 2 (1 + x)) MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (fun x : ℝ => x * b ^ Real.logb 2 (1 + x)) (Set.Icc 0 1) :=
      continuous_id.continuousOn.mul (continuousOn_rpow_logb b hb1)
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hc3 : IntervalIntegrable (fun x : ℝ => N ^ Real.logb 2 (1 + x)) MeasureTheory.volume 0 1 :=
    (continuousOn_rpow_logb N hN1).intervalIntegrable_of_Icc (by norm_num)
  have hc2b : IntervalIntegrable (fun x : ℝ => (2 * b) ^ Real.logb 2 (1 + x)) MeasureTheory.volume 0 1 :=
    (continuousOn_rpow_logb (2 * b) h2b).intervalIntegrable_of_Icc (by norm_num)
  have hcb : IntervalIntegrable (fun x : ℝ => b ^ Real.logb 2 (1 + x)) MeasureTheory.volume 0 1 :=
    (continuousOn_rpow_logb b hb1).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_sub (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
    intervalIntegral.integral_congr hxb, intervalIntegral.integral_sub hc2b hcb,
    integral_rpow_logb (N - b) hNb, integral_rpow_logb (2 * b) h2b,
    integral_rpow_logb b hb1, integral_rpow_logb N hN1]

lemma split_gap_concave_bound (t : Nat) (ht3 : 3 ≤ t) (b : ℝ)
    (hb1 : 1 ≤ b) (hb_hi : b ≤ ((t : ℝ) - 1) / (2 * (t : ℝ)) * ((2 ^ (t - 1) : Nat) : ℝ)) :
    (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤
      psi (((2 ^ (t - 1) : Nat) : ℝ) - b) + (psi (2 * b) - psi b) - psi ((2 ^ (t - 1) : Nat) : ℝ) := by
  set N : ℝ := ((2 ^ (t - 1) : Nat) : ℝ)
  have hN4 : 4 ≤ N := by
    have h4 : 4 ≤ 2 ^ (t - 1) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ t - 1)
      omega
    have h4r : (4 : ℝ) ≤ ((2 ^ (t - 1) : Nat) : ℝ) := by exact_mod_cast h4
    exact h4r
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_r : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
  set u_hi : ℝ := ((t : ℝ) - 1) / (2 * (t : ℝ)) * N
  have hu_hi_le : u_hi ≤ N / 2 := by
    dsimp [u_hi]
    have : ((t : ℝ) - 1) / (2 * (t : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hb_half : b ≤ N / 2 := le_trans hb_hi hu_hi_le
  let g (z x : ℝ) : ℝ := (N - z) ^ Real.logb 2 (1 + x) + x * z ^ Real.logb 2 (1 + x) - N ^ Real.logb 2 (1 + x)
  let h (z : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, g z x
  have hh_eq : ∀ z, 1 ≤ z → z ≤ N / 2 → h z = psi (N - z) + (psi (2 * z) - psi z) - psi N :=
    fun z hz1 hz2 => split_integral_eq N z hN4 hz1 hz2
  have hg_cont : ∀ z, 1 ≤ z → z ≤ N / 2 → ContinuousOn (g z) (Set.Icc 0 1) := by
    intro z hz1 hz2
    exact ((continuousOn_rpow_logb (N - z) (by linarith)).add
      (continuous_id.continuousOn.mul (continuousOn_rpow_logb z hz1))).sub (continuousOn_rpow_logb N (by linarith))
  have hg_conc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ z1 z2 lam : ℝ,
      1 ≤ z1 → z1 ≤ N / 2 → 1 ≤ z2 → z2 ≤ N / 2 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * g z1 x + lam * g z2 x ≤ g ((1 - lam) * z1 + lam * z2) x := by
    intro x hx z1 z2 lam hz1a hz1b hz2a hz2b hl0 hl1
    set α := Real.logb 2 (1 + x)
    have hα := logb_two_one_add_mem x hx.1 hx.2
    have hconc := Real.concaveOn_rpow hα.1 hα.2
    have h1 := hconc.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ N - z1))
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ N - z2))
      (by linarith : (0 : ℝ) ≤ 1 - lam) (hl0 : (0 : ℝ) ≤ lam) (by ring : (1 - lam) + lam = 1)
    have h2 := hconc.2 (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ z1))
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ z2))
      (by linarith : (0 : ℝ) ≤ 1 - lam) (hl0 : (0 : ℝ) ≤ lam) (by ring : (1 - lam) + lam = 1)
    have hcomb1 : (1 - lam) * (N - z1) + lam * (N - z2) = N - ((1 - lam) * z1 + lam * z2) := by ring
    simp only [smul_eq_mul, hcomb1] at h1
    simp only [smul_eq_mul] at h2
    have h2m := mul_le_mul_of_nonneg_left h2 hx.1
    dsimp [g]
    linarith
  have hh_conc : ∀ z1 z2 lam : ℝ, 1 ≤ z1 → z1 ≤ N / 2 → 1 ≤ z2 → z2 ≤ N / 2 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * h z1 + lam * h z2 ≤ h ((1 - lam) * z1 + lam * z2) := by
    intro z1 z2 lam hz1a hz1b hz2a hz2b hl0 hl1
    have hzm1 : 1 ≤ (1 - lam) * z1 + lam * z2 := by nlinarith
    have hzm2 : (1 - lam) * z1 + lam * z2 ≤ N / 2 := by nlinarith
    have hi1 : IntervalIntegrable (g z1) MeasureTheory.volume 0 1 :=
      (hg_cont z1 hz1a hz1b).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (g z2) MeasureTheory.volume 0 1 :=
      (hg_cont z2 hz2a hz2b).intervalIntegrable_of_Icc (by norm_num)
    have him : IntervalIntegrable (g ((1 - lam) * z1 + lam * z2)) MeasureTheory.volume 0 1 :=
      (hg_cont _ hzm1 hzm2).intervalIntegrable_of_Icc (by norm_num)
    dsimp [h]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    · exact (hi1.const_mul _).add (hi2.const_mul _)
    · exact him
    · intro x hx
      exact hg_conc x hx z1 z2 lam hz1a hz1b hz2a hz2b hl0 hl1
  have hh_half : h (N / 2) = 0 := by
    rw [hh_eq (N / 2) (by linarith) le_rfl]
    have h1 : N - N / 2 = N / 2 := by ring
    have h2 : 2 * (N / 2) = N := by ring
    rw [h1, h2]; ring
  have hh_quarter : (7 : ℝ) / 78 < h (N / 4) := by
    have hq1 : 1 ≤ N / 4 := by linarith
    have hq2 : N / 4 ≤ N / 2 := by linarith
    have h4eq : psi 3 + 1 / 2 - psi 4 =
        ∫ x in (0 : ℝ)..1, ((3 : ℝ) ^ Real.logb 2 (1 + x) + x * (1 : ℝ) ^ Real.logb 2 (1 + x) - (4 : ℝ) ^ Real.logb 2 (1 + x)) := by
      have h := split_integral_eq 4 1 le_rfl le_rfl (by norm_num)
      have hpsi2 : psi 2 = 3 / 2 := by have := psi_pow_two 2 (by omega); norm_num at this; exact this
      have h1r : ∀ x : ℝ, (1 : ℝ) ^ Real.logb 2 (1 + x) = 1 := fun _ => Real.one_rpow _
      simp_rw [h1r, mul_one]
      norm_num [psi_one, hpsi2] at h
      linarith
    have hle : (∫ x in (0 : ℝ)..1, ((3 : ℝ) ^ Real.logb 2 (1 + x) + x * (1 : ℝ) ^ Real.logb 2 (1 + x) - (4 : ℝ) ^ Real.logb 2 (1 + x))) ≤
        h (N / 4) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      · exact (((continuousOn_rpow_logb 3 (by norm_num)).add
          (continuous_id.continuousOn.mul (continuousOn_rpow_logb 1 le_rfl))).sub
          (continuousOn_rpow_logb 4 (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
      · exact (hg_cont (N / 4) hq1 hq2).intervalIntegrable_of_Icc (by norm_num)
      · intro x hx
        set α := Real.logb 2 (1 + x)
        have hα := logb_two_one_add_mem x hx.1 hx.2
        have hscale : g (N / 4) x = (N / 4) ^ α * ((3 : ℝ) ^ α + x * (1 : ℝ) ^ α - (4 : ℝ) ^ α) := by
          change (N - N / 4) ^ α + x * (N / 4) ^ α - N ^ α = _
          have h1 : N - N / 4 = (N / 4) * 3 := by ring
          have h2 : N = (N / 4) * 4 := by ring
          rw [h1, h2, Real.mul_rpow (by linarith) (by norm_num), Real.mul_rpow (by linarith) (by norm_num),
            Real.one_rpow, mul_one]
          ring
        have hinner_nn : 0 ≤ (3 : ℝ) ^ α + x * (1 : ℝ) ^ α - (4 : ℝ) ^ α := by
          have h2α : (2 : ℝ) ^ α - 1 = x := by
            have : (2 : ℝ) ^ α = 1 + x := Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hx.1])
            linarith
          have hs := rpow_step_ineq α 3 1 hα.1 hα.2 (by norm_num) (by norm_num) (by norm_num)
          rw [h2α] at hs
          rw [Real.one_rpow, mul_one] at hs ⊢
          norm_num at hs
          linarith
        have hpow_ge : (1 : ℝ) ≤ (N / 4) ^ α := Real.one_le_rpow (by linarith) hα.1
        rw [hscale]
        nlinarith
    linarith [base_gap_four]
  have hh_uhi : (7 : ℝ) / (39 * (t : ℝ)) < h u_hi := by
    have hlam_eq : (1 - 2 / (t : ℝ)) * (N / 2) + (2 / (t : ℝ)) * (N / 4) = u_hi := by
      dsimp [u_hi]; field_simp [ne_of_gt ht_pos]; ring
    have hlam0 : 0 ≤ 2 / (t : ℝ) := by positivity
    have hlam1 : 2 / (t : ℝ) ≤ 1 := by rw [div_le_one ht_pos]; linarith
    have hc := hh_conc (N / 2) (N / 4) (2 / (t : ℝ)) (by linarith) le_rfl (by linarith) (by linarith) hlam0 hlam1
    rw [hlam_eq, hh_half, mul_zero, zero_add] at hc
    have hmul : (2 / (t : ℝ)) * (7 / 78) < (2 / (t : ℝ)) * h (N / 4) :=
      mul_lt_mul_of_pos_left hh_quarter (by positivity)
    have harith : (2 / (t : ℝ)) * (7 / 78) = 7 / (39 * (t : ℝ)) := by field_simp [ne_of_gt ht_pos]; ring
    linarith
  have hh_one : (7 : ℝ) / 78 < h 1 := by
    rw [hh_eq 1 le_rfl (by linarith)]
    have hpsi2 : psi 2 = 3 / 2 := by have := psi_pow_two 2 (by omega); norm_num at this; exact this
    have h2 : (2 : ℝ) * 1 = 2 := by norm_num
    rw [h2, hpsi2, psi_one]
    have := gap_at_one_ge N hN4
    linarith
  have htarget : (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤ 7 / (39 * (t : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htarget2 : (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤ 7 / 78 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [← hh_eq b hb1 hb_half]
  by_cases hu1 : u_hi ≤ 1
  · have hb_eq : b = 1 := by linarith
    subst hb_eq; linarith
  · push Not at hu1
    have hd_pos : 0 < u_hi - 1 := by linarith
    set lam := (b - 1) / (u_hi - 1)
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hd_pos)
    have hl1 : lam ≤ 1 := by rw [div_le_one hd_pos]; linarith
    have hcomb : (1 - lam) * 1 + lam * u_hi = b := by dsimp [lam]; field_simp [ne_of_gt hd_pos]; ring
    have hc := hh_conc 1 u_hi lam le_rfl (by linarith) (le_of_lt hu1) hu_hi_le hl0 hl1
    rw [hcomb] at hc
    nlinarith

lemma phi_split_ge {n : Nat} (B : Finset (Finset (Fin n))) (hdc : DownClosedSet B)
    (j : Fin n) (hB0 : (B.filter (fun y => j ∉ y)).Nonempty)
    (hB1 : (B.filter (fun y => j ∈ y)).Nonempty) :
    psi ((B.filter (fun y => j ∉ y)).card : ℝ) +
      (psi (2 * ((B.filter (fun y => j ∈ y)).card : ℝ)) - psi ((B.filter (fun y => j ∈ y)).card : ℝ)) ≤
    phi B := by
  classical
  let B0 := B.filter (fun y => j ∉ y)
  let B1 := (B.filter (fun y => j ∈ y)).image (fun y => y.erase j)
  have her_inj : Set.InjOn (fun y : Finset (Fin n) => y.erase j) (B.filter (fun y => j ∈ y)) := by
    intro a ha b hb hab
    dsimp only at hab
    have hja := (Finset.mem_filter.mp ha).2
    have hjb := (Finset.mem_filter.mp hb).2
    rw [← Finset.insert_erase hja, ← Finset.insert_erase hjb, hab]
  have hB1_card : B1.card = (B.filter (fun y => j ∈ y)).card := Finset.card_image_of_injOn her_inj
  have hB1_ne : B1.Nonempty := hB1.image _
  have hdc0 : DownClosedSet B0 := by
    intro u v huv hv
    have hv' := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hdc u v huv hv'.1, fun hju => hv'.2 (huv hju)⟩
  have hdc1 : DownClosedSet B1 := by
    intro u v huv hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hy' := Finset.mem_filter.mp hy
    have hnj : j ∉ u := fun hju => Finset.notMem_erase j y (huv hju)
    have hins_sub : insert j u ⊆ y := Finset.insert_subset hy'.2 (huv.trans (Finset.erase_subset j y))
    refine Finset.mem_image.mpr ⟨insert j u, Finset.mem_filter.mpr ⟨hdc _ _ hins_sub hy'.1, Finset.mem_insert_self j u⟩,
      Finset.erase_insert hnj⟩
  have hphi_split : phi B = phi B0 + ∫ x in (0 : ℝ)..1, x * ∑ z ∈ B1, x ^ z.card := by
    have hcont1 : Continuous (fun x : ℝ => x * ∑ z ∈ B1, x ^ z.card) :=
      continuous_id.mul (continuous_poly_sum B1)
    rw [phi_eq_integral B, phi_eq_integral B0,
      ← intervalIntegral.integral_add
        ((continuous_poly_sum B0).intervalIntegrable 0 1)
        (hcont1.intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    have hpart : B = B0 ∪ B.filter (fun y => j ∈ y) := by ext y; simp [B0]; tauto
    have hdisj : Disjoint B0 (B.filter (fun y => j ∈ y)) := by
      rw [Finset.disjoint_left]; intro y h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    rw [Finset.mul_sum, Finset.sum_image her_inj]
    apply Finset.sum_congr rfl
    intro y hy
    have hjy := (Finset.mem_filter.mp hy).2
    have hc : y.card = (y.erase j).card + 1 := (Finset.card_erase_add_one hjy).symm
    rw [hc, pow_succ']
  rw [hphi_split, ← hB1_card]
  have h0 := phi_ge_psi B0 hdc0
  have hB1_ge1 : (1 : ℝ) ≤ (B1.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB1_ne
  have h1_int : psi (2 * (B1.card : ℝ)) - psi (B1.card : ℝ) ≤
      ∫ x in (0 : ℝ)..1, x * ∑ z ∈ B1, x ^ z.card := by
    have heq : psi (2 * (B1.card : ℝ)) - psi (B1.card : ℝ) =
        ∫ x in (0 : ℝ)..1, x * (B1.card : ℝ) ^ Real.logb 2 (1 + x) := by
      rw [← integral_rpow_logb (2 * (B1.card : ℝ)) (by linarith), ← integral_rpow_logb (B1.card : ℝ) hB1_ge1,
        ← intervalIntegral.integral_sub
          ((continuousOn_rpow_logb (2 * (B1.card : ℝ)) (by linarith)).intervalIntegrable_of_Icc (by norm_num))
          ((continuousOn_rpow_logb (B1.card : ℝ) hB1_ge1).intervalIntegrable_of_Icc (by norm_num))]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      have h2pow : (2 : ℝ) ^ Real.logb 2 (1 + x) = 1 + x := Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hx.1])
      rw [h2pow]; ring
    rw [heq]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    · exact (continuous_id.continuousOn.mul (continuousOn_rpow_logb (B1.card : ℝ) hB1_ge1)).intervalIntegrable_of_Icc (by norm_num)
    · exact (continuous_id.mul (continuous_poly_sum B1)).intervalIntegrable 0 1
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0; simp
      · exact mul_le_mul_of_nonneg_left (poly_ge_rpow n B1 hdc1 hB1_ne x (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hx.2) hx.1
  linarith

lemma gap_case3_noncube {n t : Nat} (ht : 0 < t) (B : Finset (Finset (Fin n)))
    (hdc : DownClosedSet B) (hcard : B.card = 2 ^ (t - 1))
    (hnoncube : ¬ ∃ D : Finset (Fin n), D.card = t - 1 ∧ B = D.powerset) :
    psi ((2 ^ (t - 1) : Nat) : ℝ) + (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤ phi B := by
  classical
  have hBne : B.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.two_pow_pos (t - 1))
  let supp : Finset (Fin n) := B.biUnion id
  have hsub_pow : B ⊆ supp.powerset := by
    intro y hy
    rw [Finset.mem_powerset]
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨y, hy, hi⟩
  have hsupp_ge : t ≤ supp.card := by
    by_contra hlt
    push Not at hlt
    have hle1 : supp.card ≤ t - 1 := by omega
    have hpow_le : B.card ≤ 2 ^ supp.card := by
      calc B.card ≤ supp.powerset.card := Finset.card_le_card hsub_pow
      _ = 2 ^ supp.card := Finset.card_powerset supp
    have hpow2 : 2 ^ supp.card ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) hle1
    have hsupp_eq : supp.card = t - 1 := by
      by_contra hne
      have hlt2 : supp.card < t - 1 := by omega
      have : 2 ^ supp.card < 2 ^ (t - 1) := Nat.pow_lt_pow_right (by omega) hlt2
      omega
    have hBeq : B = supp.powerset := Finset.eq_of_subset_of_card_le hsub_pow (by rw [Finset.card_powerset, hsupp_eq, hcard])
    exact hnoncube ⟨supp, hsupp_eq, hBeq⟩
  have ht3 : 3 ≤ t := by
    by_contra hlt
    push Not at hlt
    by_cases ht1 : t = 1
    · subst ht1
      have h0in : (∅ : Finset (Fin n)) ∈ B := by
        obtain ⟨y, hy⟩ := hBne; exact hdc ∅ y (Finset.empty_subset y) hy
      have hsub0 : (∅ : Finset (Fin n)).powerset ⊆ B := by
        intro z hz; simp only [Finset.powerset_empty, Finset.mem_singleton] at hz; exact hz ▸ h0in
      have hBeq : B = (∅ : Finset (Fin n)).powerset :=
        (Finset.eq_of_subset_of_card_le hsub0 (by simp [hcard])).symm
      exact hnoncube ⟨∅, by simp, hBeq⟩
    · have ht2 : t = 2 := by omega
      subst ht2
      have h0in : (∅ : Finset (Fin n)) ∈ B := by
        obtain ⟨y, hy⟩ := hBne; exact hdc ∅ y (Finset.empty_subset y) hy
      have hex : ∃ y ∈ B, y ≠ ∅ := by
        by_contra hno
        push Not at hno
        have hsub : B ⊆ {∅} := fun y hy => Finset.mem_singleton.mpr (hno y hy)
        have := Finset.card_le_card hsub
        simp [hcard] at this
      obtain ⟨y0, hy0B, hy0ne⟩ := hex
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hy0ne
      have hvin : {v} ∈ B := hdc {v} y0 (Finset.singleton_subset_iff.mpr hv) hy0B
      have hsub : ({v} : Finset (Fin n)).powerset ⊆ B := by
        intro z hz
        rw [Finset.mem_powerset] at hz
        by_cases hzv : v ∈ z
        · have : z = {v} := Finset.Subset.antisymm hz (Finset.singleton_subset_iff.mpr hzv)
          exact this ▸ hvin
        · have : z = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro a ha
            have : a = v := Finset.mem_singleton.mp (hz ha)
            exact hzv (this ▸ ha)
          exact this ▸ h0in
      have hBeq : B = ({v} : Finset (Fin n)).powerset :=
        (Finset.eq_of_subset_of_card_le hsub (by simp [hcard])).symm
      exact hnoncube ⟨{v}, by simp, hBeq⟩
  have hsum_deg : ∑ j ∈ supp, (B.filter (fun y => j ∈ y)).card = ∑ y ∈ B, y.card := by
    have h1 : ∀ y ∈ B, y.card = ∑ j ∈ supp, if j ∈ y then 1 else 0 := by
      intro y hy
      rw [← Finset.sum_filter]
      have heq : supp.filter (fun j => j ∈ y) = y := by
        ext j
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hj; exact Finset.mem_biUnion.mpr ⟨y, hy, hj⟩
      rw [heq, Finset.sum_const, smul_eq_mul, mul_one]
    calc
      ∑ j ∈ supp, (B.filter (fun y => j ∈ y)).card
          = ∑ j ∈ supp, ∑ y ∈ B, if j ∈ y then 1 else 0 := by
              apply Finset.sum_congr rfl; intro j _; rw [Finset.card_filter]
      _ = ∑ y ∈ B, ∑ j ∈ supp, if j ∈ y then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ B, y.card := Finset.sum_congr rfl (fun y hy => (h1 y hy).symm)
  have hsum_le : (∑ y ∈ B, (y.card : ℝ)) ≤ (((2 ^ (t - 1) : Nat) : ℝ) * ((t : ℝ) - 1)) / 2 := by
    have h := sum_card_le_half_logb n B hdc hBne
    have hlog : Real.logb 2 (B.card : ℝ) = (t : ℝ) - 1 := by
      rw [hcard]
      have hcast : ((2 ^ (t - 1) : Nat) : ℝ) = (2 : ℝ) ^ (t - 1) := by norm_cast
      rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hlog, hcard] at h
    exact h
  have hsupp_ne : supp.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj_supp, hj_min⟩ := Finset.exists_min_image supp (fun j => (B.filter (fun y => j ∈ y)).card) hsupp_ne
  set b := (B.filter (fun y => j ∈ y)).card
  have hb_pos : 1 ≤ b := by
    obtain ⟨y, hyB, hjy⟩ := Finset.mem_biUnion.mp hj_supp
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, hjy⟩⟩
  have hb_le_avg : (b : ℝ) ≤ ((t : ℝ) - 1) / (2 * (t : ℝ)) * ((2 ^ (t - 1) : Nat) : ℝ) := by
    have h1 : (supp.card : ℝ) * (b : ℝ) ≤ ∑ k ∈ supp, ((B.filter (fun y => k ∈ y)).card : ℝ) := by
      calc (supp.card : ℝ) * (b : ℝ) = ∑ _k ∈ supp, (b : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ supp, ((B.filter (fun y => k ∈ y)).card : ℝ) :=
            Finset.sum_le_sum (fun k hk => Nat.cast_le.mpr (hj_min k hk))
    have h2 : ∑ k ∈ supp, ((B.filter (fun y => k ∈ y)).card : ℝ) = ∑ y ∈ B, (y.card : ℝ) := by
      exact_mod_cast hsum_deg
    have ht_le : (t : ℝ) ≤ supp.card := Nat.cast_le.mpr hsupp_ge
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have htb : (t : ℝ) * (b : ℝ) ≤ (((2 ^ (t - 1) : Nat) : ℝ) * ((t : ℝ) - 1)) / 2 := by
      have : (t : ℝ) * (b : ℝ) ≤ (supp.card : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_right ht_le (Nat.cast_nonneg b)
      linarith
    have hdiv := (le_div_iff₀' ht_pos).mpr htb
    convert hdiv using 1
    ring
  have hB0_card : (B.filter (fun y => j ∉ y)).card + b = 2 ^ (t - 1) := by
    have := card_filter_split B (fun y => j ∈ y)
    rw [hcard] at this
    exact this
  have hb_lt : b < 2 ^ (t - 1) := by
    have hhalf : ((t : ℝ) - 1) / (2 * (t : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hbr : (b : ℝ) < ((2 ^ (t - 1) : Nat) : ℝ) := by
      have hpos : (0 : ℝ) < ((2 ^ (t - 1) : Nat) : ℝ) := by positivity
      nlinarith
    exact_mod_cast hbr
  have hB0_ne : (B.filter (fun y => j ∉ y)).Nonempty := Finset.card_pos.mp (by omega)
  have hB1_ne : (B.filter (fun y => j ∈ y)).Nonempty := Finset.card_pos.mp (by omega)
  have hsplit := phi_split_ge B hdc j hB0_ne hB1_ne
  have hB0_real : ((B.filter (fun y => j ∉ y)).card : ℝ) = ((2 ^ (t - 1) : Nat) : ℝ) - (b : ℝ) := by
    have : ((B.filter (fun y => j ∉ y)).card : ℝ) + (b : ℝ) = ((2 ^ (t - 1) : Nat) : ℝ) := by exact_mod_cast hB0_card
    linarith
  rw [hB0_real] at hsplit
  have hgap := split_gap_concave_bound t ht3 (b : ℝ) (by exact_mod_cast hb_pos) hb_le_avg
  linarith

lemma pow_two_ge_succ (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

lemma pow_two_ge_two_mul (k : Nat) (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k < 2
    · have : k = 1 := by omega
      subst this; norm_num
    · have := ih (by omega)
      rw [pow_succ]; omega

lemma pow_two_succ_ge_three_mul (k : Nat) (hk : 2 ≤ k) : 3 * k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k < 2
    · have : k = 1 := by omega
      subst this; norm_num
    · have := ih (by omega)
      rw [pow_succ]; omega

lemma excess_ge_half_t {t r : Nat} (ht : 0 < t) (hr0 : 0 < r) (hrt : r < t) :
    t ≤ 2 * (t * (2 ^ t - 2 ^ (t - r)) - r * (2 ^ t - 1)) := by
  set s := t - r
  have hs1 : 1 ≤ s := by omega
  have hts : t = s + r := by omega
  have hpow_le : 2 ^ s ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hpow_mul : 2 ^ t = 2 ^ s * 2 ^ r := by rw [hts, pow_add]
  have h2r_ge : r + 1 ≤ 2 ^ r := pow_two_ge_succ r
  have hst : t ≤ s * 2 ^ r := by nlinarith
  have hex_eq : t * (2 ^ t - 2 ^ s) - r * (2 ^ t - 1) = 2 ^ s * (s * 2 ^ r - t) + r := by
    have h1 : t * (2 ^ t - 2 ^ s) = t * 2 ^ t - t * 2 ^ s := Nat.mul_sub_left_distrib t (2 ^ t) (2 ^ s)
    have h2 : r * (2 ^ t - 1) = r * 2 ^ t - r := by rw [Nat.mul_sub_left_distrib, mul_one]
    have h4 : t * 2 ^ s ≤ s * 2 ^ t := by
      rw [hpow_mul]
      calc t * 2 ^ s = 2 ^ s * t := mul_comm _ _
      _ ≤ 2 ^ s * (s * 2 ^ r) := Nat.mul_le_mul_left _ hst
      _ = s * (2 ^ s * 2 ^ r) := by ring
    have hmul : 2 ^ s * (s * 2 ^ r - t) = s * 2 ^ t - t * 2 ^ s := by
      rw [Nat.mul_sub_left_distrib, hpow_mul]
      have : 2 ^ s * (s * 2 ^ r) = s * (2 ^ s * 2 ^ r) := by ring
      rw [this, mul_comm (2 ^ s) t]
    have hts2 : s * 2 ^ t + r * 2 ^ t = t * 2 ^ t := by rw [← add_mul, hts]
    have hrle : r ≤ r * 2 ^ t := Nat.le_mul_of_pos_right r (Nat.two_pow_pos t)
    omega
  rw [hex_eq]
  by_cases hs_eq : s = 1
  · have ht2 : 2 ≤ t := by omega
    have hr_eq : r = t - 1 := by omega
    have h2t_ge : 3 * t + 2 ≤ 2 ^ (t + 1) := pow_two_succ_ge_three_mul t ht2
    have hpow_sr : 2 ^ s * (s * 2 ^ r - t) = 2 ^ t - 2 * t := by
      rw [hs_eq, pow_one, one_mul, Nat.mul_sub_left_distrib]
      have : 2 * 2 ^ r = 2 ^ t := by rw [hr_eq]; conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      rw [this]
    have h2tp : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    rw [hpow_sr]
    omega
  · have hs2 : 2 ≤ s := by omega
    have h2s_ge : 2 * s ≤ 2 ^ s := pow_two_ge_two_mul s hs2
    have hdiff : (s - 1) * r ≤ s * 2 ^ r - t := by
      have hsr_ge : r ≤ s * r := Nat.le_mul_of_pos_left r (by omega)
      have h1 : (s - 1) * r = s * r - r := by rw [Nat.sub_mul, one_mul]
      have h2 : s * (r + 1) = s * r + s := by ring
      have hsr : s * (r + 1) ≤ s * 2 ^ r := Nat.mul_le_mul_left s h2r_ge
      omega
    have hprod : 2 * s * ((s - 1) * r) ≤ 2 ^ s * (s * 2 ^ r - t) :=
      Nat.mul_le_mul h2s_ge hdiff
    have hs1r : r ≤ (s - 1) * r := Nat.le_mul_of_pos_left r (by omega)
    nlinarith

noncomputable def pay {s : Nat} (w : Finset (Fin s) → Nat) (i : Fin s) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => i ∈ x), (w x : ℝ) / (x.card : ℝ)

def layerSet {s : Nat} (w : Finset (Fin s) → Nat) (i : Fin s) (k : Nat) : Finset (Finset (Fin s)) :=
  Finset.univ.filter (fun y : Finset (Fin s) => i ∉ y ∧ k + 1 ≤ w (insert i y))

lemma layerSet_downClosed {s : Nat} (w : Finset (Fin s) → Nat) (hd : DownClosed w) (i : Fin s) (k : Nat) :
    DownClosedSet (layerSet w i k) := by
  intro u v huv hv
  have hv' := Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun hiu => hv'.2.1 (huv hiu), ?_⟩
  exact hv'.2.2.trans (hd (insert i u) (insert i v) (Finset.insert_subset_insert i huv))

lemma sum_pay_eq {s : Nat} (w : Finset (Fin s) → Nat) :
    ∑ i : Fin s, pay w i = ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => x ≠ ∅), (w x : ℝ) := by
  classical
  have h1 : ∀ i : Fin s, pay w i =
      ∑ x : Finset (Fin s), if i ∈ x then (w x : ℝ) / (x.card : ℝ) else 0 := by
    intro i; unfold pay; rw [Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx0 : x = ∅
  · subst hx0; simp
  · have hpos : (0 : ℝ) < (x.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hx0))
    have hsum : (∑ i : Fin s, if i ∈ x then (w x : ℝ) / (x.card : ℝ) else 0) =
        ∑ _i ∈ x, (w x : ℝ) / (x.card : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hpos)]
    simp [hx0]

lemma sum_pay_le_sub_one {t s b : Nat} (ht : 0 < t) (hs : 0 < s) (w : Finset (Fin s) → Nat)
    (hv : Valid t s b w) (hd : DownClosed w) :
    ∑ i : Fin s, pay w i ≤ (∑ x : Finset (Fin s), (w x : ℝ)) - 1 := by
  classical
  rw [sum_pay_eq]
  have hpart : (∑ x : Finset (Fin s), (w x : ℝ)) =
      (w ∅ : ℝ) + ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => x ≠ ∅), (w x : ℝ) := by
    have hu : (Finset.univ : Finset (Finset (Fin s))) =
        insert ∅ (Finset.univ.filter (fun x : Finset (Fin s) => x ≠ ∅)) := by
      ext x; simp [em]
    have hnot : (∅ : Finset (Fin s)) ∉ Finset.univ.filter (fun x : Finset (Fin s) => x ≠ ∅) := by simp
    conv_lhs => rw [hu]
    rw [Finset.sum_insert hnot]
  have h0pos : 1 ≤ w ∅ := by
    have hfl := hv.2 ⟨0, hs⟩
    rw [flips_downClosed w hd] at hfl
    have hpos : 0 < ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => (⟨0, hs⟩ : Fin s) ∈ x), w x :=
      lt_of_lt_of_le (Nat.two_pow_pos (t - 1)) hfl
    by_contra hlt
    have hw0 : w ∅ = 0 := by omega
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => (⟨0, hs⟩ : Fin s) ∈ x), w x = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have := hd ∅ x (Finset.empty_subset x)
      omega
    omega
  have h0r : (1 : ℝ) ≤ (w ∅ : ℝ) := by exact_mod_cast h0pos
  linarith

lemma flips_eq_sum_layers {s : Nat} (w : Finset (Fin s) → Nat) (hd : DownClosed w) (i : Fin s) :
    flips w i = ∑ k ∈ Finset.range (w {i}), (layerSet w i k).card := by
  classical
  rw [flips_downClosed w hd]
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => i ∈ x), w x =
      ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin s) => i ∉ y), w (insert i y) := by
    symm
    refine Finset.sum_bij (fun y _ => insert i y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i y⟩
    · intro a ha b hb hab
      have hna := (Finset.mem_filter.mp ha).2
      have hnb := (Finset.mem_filter.mp hb).2
      have := congrArg (fun z => z.erase i) hab
      rwa [Finset.erase_insert hna, Finset.erase_insert hnb] at this
    · intro x hx
      exact ⟨x.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i x⟩,
        Finset.insert_erase (Finset.mem_filter.mp hx).2⟩
  rw [hbij]
  have hterm : ∀ y ∈ Finset.univ.filter (fun y : Finset (Fin s) => i ∉ y),
      w (insert i y) = ∑ k ∈ Finset.range (w {i}), if k + 1 ≤ w (insert i y) then 1 else 0 := by
    intro y _
    have hle : w (insert i y) ≤ w {i} := hd {i} (insert i y) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i y))
    rw [← Finset.sum_filter]
    have hfil : (Finset.range (w {i})).filter (fun k => k + 1 ≤ w (insert i y)) = Finset.range (w (insert i y)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfil, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold layerSet
  rw [Finset.card_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hni : i ∉ y <;> by_cases hk : k + 1 ≤ w (insert i y) <;> simp [hni, hk]

lemma pay_eq_sum_layers {s : Nat} (w : Finset (Fin s) → Nat) (hd : DownClosed w) (i : Fin s) :
    pay w i = ∑ k ∈ Finset.range (w {i}), phi (layerSet w i k) := by
  classical
  unfold pay
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => i ∈ x), (w x : ℝ) / (x.card : ℝ) =
      ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin s) => i ∉ y),
        (w (insert i y) : ℝ) / ((y.card : ℝ) + 1) := by
    symm
    refine Finset.sum_bij (fun y _ => insert i y) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i y⟩
    · intro a ha b hb hab
      have hna := (Finset.mem_filter.mp ha).2
      have hnb := (Finset.mem_filter.mp hb).2
      have := congrArg (fun z => z.erase i) hab
      rwa [Finset.erase_insert hna, Finset.erase_insert hnb] at this
    · intro x hx
      exact ⟨x.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i x⟩,
        Finset.insert_erase (Finset.mem_filter.mp hx).2⟩
    · intro y hy
      rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hy).2, Nat.cast_add, Nat.cast_one]
  rw [hbij]
  have hterm : ∀ y ∈ Finset.univ.filter (fun y : Finset (Fin s) => i ∉ y),
      (w (insert i y) : ℝ) / ((y.card : ℝ) + 1) =
        ∑ k ∈ Finset.range (w {i}), if k + 1 ≤ w (insert i y) then (1 : ℝ) / ((y.card : ℝ) + 1) else 0 := by
    intro y _
    have hle : w (insert i y) ≤ w {i} := hd {i} (insert i y) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i y))
    rw [← Finset.sum_filter]
    have hfil : (Finset.range (w {i})).filter (fun k => k + 1 ≤ w (insert i y)) = Finset.range (w (insert i y)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfil, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  unfold phi layerSet
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hni : i ∉ y <;> by_cases hk : k + 1 ≤ w (insert i y) <;> simp [hni, hk]

lemma sum_psi_ge_psi_sum (L : Nat) (hL : 1 ≤ L) (c : Nat → ℝ) (hc : ∀ k < L, 1 ≤ c k) :
    psi (∑ k ∈ Finset.range L, c k) ≤ ∑ k ∈ Finset.range L, psi (c k) := by
  induction L with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1 (fun k hk => hc k (by omega))
      have hsum_ge : 1 ≤ ∑ k ∈ Finset.range m, c k := by
        have h1 : (m : ℝ) ≤ ∑ k ∈ Finset.range m, c k := by
          calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
          _ ≤ ∑ k ∈ Finset.range m, c k := Finset.sum_le_sum (fun k hk => hc k (by simp at hk; omega))
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsub := psi_subadd (∑ k ∈ Finset.range m, c k) (c m) hsum_ge (hc m (by omega))
      linarith

lemma sum_psi_ge_two_layers (L : Nat) (hL : 2 ≤ L) (c : Nat → ℝ) (hc : ∀ k < L, 1 ≤ c k) :
    psi ((∑ k ∈ Finset.range L, c k) - 1) + 1 ≤ ∑ k ∈ Finset.range L, psi (c k) := by
  have h1 : 1 ≤ L - 1 := by omega
  have hL_eq : L = (L - 1) + 1 := by omega
  rw [hL_eq, Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum_ge : 1 ≤ ∑ k ∈ Finset.range (L - 1), c k := by
    have hge : ((L - 1 : Nat) : ℝ) ≤ ∑ k ∈ Finset.range (L - 1), c k := by
      calc ((L - 1 : Nat) : ℝ) = ∑ _k ∈ Finset.range (L - 1), (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range (L - 1), c k := Finset.sum_le_sum (fun k hk => hc k (by simp at hk; omega))
    have : (1 : ℝ) ≤ ((L - 1 : Nat) : ℝ) := by exact_mod_cast h1
    linarith
  have hfirst := sum_psi_ge_psi_sum (L - 1) h1 c (fun k hk => hc k (by omega))
  have htwo := psi_two_layers (∑ k ∈ Finset.range (L - 1), c k) (c (L - 1)) hsum_ge (hc (L - 1) (by omega))
  linarith

lemma pay_ge_h_div_t {t s : Nat} (ht : 0 < t) (w : Finset (Fin s) → Nat) (hd : DownClosed w)
    (i : Fin s) (hfl : 2 ^ (t - 1) ≤ flips w i) :
    ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ) ≤ pay w i := by
  rw [← psi_pow_two t ht, pay_eq_sum_layers w hd i]
  have hfl_sum := flips_eq_sum_layers w hd i
  have hL_pos : 1 ≤ w {i} := by
    by_contra h0
    have hw0 : w {i} = 0 := by omega
    rw [hw0, Finset.range_zero, Finset.sum_empty] at hfl_sum
    have := Nat.two_pow_pos (t - 1)
    omega
  have hc_ge1 : ∀ k < w {i}, (1 : ℝ) ≤ ((layerSet w i k).card : ℝ) := by
    intro k hk
    have h0in : (∅ : Finset (Fin s)) ∈ layerSet w i k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty i, ?_⟩
      change k + 1 ≤ w {i}; omega
    exact_mod_cast Finset.card_pos.mpr ⟨∅, h0in⟩
  have h1 : ∑ k ∈ Finset.range (w {i}), psi ((layerSet w i k).card : ℝ) ≤
      ∑ k ∈ Finset.range (w {i}), phi (layerSet w i k) :=
    Finset.sum_le_sum (fun k _ => phi_ge_psi _ (layerSet_downClosed w hd i k))
  have h2 := sum_psi_ge_psi_sum (w {i}) hL_pos (fun k => ((layerSet w i k).card : ℝ)) hc_ge1
  have hsum_cast : ∑ k ∈ Finset.range (w {i}), ((layerSet w i k).card : ℝ) = (flips w i : ℝ) := by
    rw [hfl_sum]; push_cast; rfl
  rw [hsum_cast] at h2
  have hmono := psi_mono ((2 ^ (t - 1) : Nat) : ℝ) (flips w i : ℝ)
    (by exact_mod_cast Nat.two_pow_pos (t - 1)) (Nat.cast_le.mpr hfl)
  linarith

lemma phi_powerset {s : Nat} (D : Finset (Fin s)) :
    phi D.powerset = ((2 ^ (D.card + 1) - 1 : Nat) : ℝ) / ((D.card : ℝ) + 1) := by
  rw [phi_eq_integral]
  have hpoly : ∀ x : ℝ, ∑ y ∈ D.powerset, x ^ y.card = (1 + x) ^ D.card := by
    intro x
    classical
    induction D using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ih, Finset.card_insert_of_notMem ha, pow_succ]
      · have hmul : ∑ y ∈ s.powerset, x ^ (insert a y).card = x * ∑ y ∈ s.powerset, x ^ y.card := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          have hna : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
          rw [Finset.card_insert_of_notMem hna, pow_succ']
        rw [hmul, ih]; ring
      · intro u hu v hv huv
        have hnu : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
        have hnv : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
        have := congrArg (fun z => z.erase a) huv
        rwa [Finset.erase_insert hnu, Finset.erase_insert hnv] at this
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu2
        exact ha (Finset.mem_powerset.mp hu1 (Finset.mem_insert_self a v))
  simp_rw [hpoly]
  have h := intervalIntegral.integral_comp_add_left (f := fun y : ℝ => y ^ D.card) (a := (0 : ℝ)) (b := 1) 1
  norm_num at h
  rw [h]
  have hpow1 : 1 ≤ 2 ^ (D.card + 1) := Nat.one_le_two_pow
  rw [Nat.cast_sub hpow1, Nat.cast_one]
  push_cast
  ring

def Tight (t : Nat) {s : Nat} (w : Finset (Fin s) → Nat) (i : Fin s) : Prop :=
  w {i} = 1 ∧ ∃ D : Finset (Fin s), i ∉ D ∧ D.card = t - 1 ∧ layerSet w i 0 = D.powerset

def IsUnitBlock (t : Nat) {s : Nat} (w : Finset (Fin s) → Nat) (Q : Finset (Fin s)) : Prop :=
  Q.card = t ∧
  (∀ x ⊆ Q, x ≠ ∅ → w x = 1) ∧
  (∀ x : Finset (Fin s), 0 < w x → (∃ i ∈ Q, i ∈ x) → x ⊆ Q)

lemma bad_gap_r0 {t s : Nat} (ht : 0 < t) (w : Finset (Fin s) → Nat) (hd : DownClosed w)
    (j : Fin s) (hfl : 2 ^ (t - 1) ≤ flips w j) (hbad : ¬ Tight t w j) :
    ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ) + (1 : ℝ) / (6 * ((t : ℝ) + 1)) ≤ pay w j := by
  classical
  rw [← psi_pow_two t ht]
  have hfl_sum := flips_eq_sum_layers w hd j
  have hL_pos : 1 ≤ w {j} := by
    by_contra h0
    have hw0 : w {j} = 0 := by omega
    rw [hw0, Finset.range_zero, Finset.sum_empty] at hfl_sum
    have := Nat.two_pow_pos (t - 1); omega
  by_cases hL2 : 2 ≤ w {j}
  · rw [pay_eq_sum_layers w hd j]
    have hc_ge1 : ∀ k < w {j}, (1 : ℝ) ≤ ((layerSet w j k).card : ℝ) := by
      intro k hk
      have h0in : (∅ : Finset (Fin s)) ∈ layerSet w j k := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty j, ?_⟩
        change k + 1 ≤ w {j}; omega
      exact_mod_cast Finset.card_pos.mpr ⟨∅, h0in⟩
    have h1 : ∑ k ∈ Finset.range (w {j}), psi ((layerSet w j k).card : ℝ) ≤
        ∑ k ∈ Finset.range (w {j}), phi (layerSet w j k) :=
      Finset.sum_le_sum (fun k _ => phi_ge_psi _ (layerSet_downClosed w hd j k))
    by_cases ht1 : t = 1
    · subst ht1
      have hge2 : (2 : ℝ) ≤ ∑ k ∈ Finset.range (w {j}), psi ((layerSet w j k).card : ℝ) := by
        have hsub : Finset.range 2 ⊆ Finset.range (w {j}) := Finset.range_mono hL2
        have hnn : ∀ k ∈ Finset.range (w {j}), (0 : ℝ) ≤ psi ((layerSet w j k).card : ℝ) := by
          intro k hk
          have hck := hc_ge1 k (Finset.mem_range.mp hk)
          have h1le := psi_mono 1 _ le_rfl hck
          rw [psi_one] at h1le; linarith
        have h2 : ∑ k ∈ Finset.range 2, (1 : ℝ) ≤ ∑ k ∈ Finset.range 2, psi ((layerSet w j k).card : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [← psi_one]
          exact psi_mono 1 _ le_rfl (hc_ge1 k (by simp at hk; omega))
        have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)
        norm_num at h2
        linarith
      norm_num [psi_one]
      linarith
    · have hd2 : 2 ≤ 2 ^ (t - 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ t - 1)
        omega
      have h2 := sum_psi_ge_two_layers (w {j}) hL2 (fun k => ((layerSet w j k).card : ℝ)) hc_ge1
      have hsum_cast : ∑ k ∈ Finset.range (w {j}), ((layerSet w j k).card : ℝ) = (flips w j : ℝ) := by
        rw [hfl_sum]; push_cast; rfl
      rw [hsum_cast] at h2
      have hmono : psi (((2 ^ (t - 1) - 1 : Nat) : ℝ)) ≤ psi ((flips w j : ℝ) - 1) := by
        have hcast : ((2 ^ (t - 1) - 1 : Nat) : ℝ) = ((2 ^ (t - 1) : Nat) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        have hd2r : (2 : ℝ) ≤ ((2 ^ (t - 1) : Nat) : ℝ) := by exact_mod_cast hd2
        have hflr : ((2 ^ (t - 1) : Nat) : ℝ) ≤ (flips w j : ℝ) := Nat.cast_le.mpr hfl
        exact psi_mono _ _ (by linarith) (by linarith)
      have hgap := gap_case1_bound t ht (2 ^ (t - 1)) rfl
      have hne1 : 2 ^ (t - 1) ≠ 1 := by omega
      simp only [hne1, ↓reduceIte] at hgap
      linarith
  · have hL1 : w {j} = 1 := by omega
    rw [pay_eq_sum_layers w hd j, hL1, Finset.range_one, Finset.sum_singleton]
    rw [hL1, Finset.range_one, Finset.sum_singleton] at hfl_sum
    set B := layerSet w j 0
    have hBcard_ge : 2 ^ (t - 1) ≤ B.card := by omega
    by_cases hgt : 2 ^ (t - 1) + 1 ≤ B.card
    · have h1 := phi_ge_psi B (layerSet_downClosed w hd j 0)
      have h2 := psi_mono ((2 ^ (t - 1) + 1 : Nat) : ℝ) (B.card : ℝ)
        (by exact_mod_cast Nat.le_add_left 1 (2 ^ (t - 1))) (Nat.cast_le.mpr hgt)
      have h3 := gap_case2_bound t ht
      linarith
    · have hBeq : B.card = 2 ^ (t - 1) := by omega
      have hnoncube : ¬ ∃ D : Finset (Fin s), D.card = t - 1 ∧ B = D.powerset := by
        rintro ⟨D, hDcard, hDB⟩
        apply hbad
        refine ⟨hL1, D, ?_, hDcard, hDB⟩
        have hDin : D ∈ layerSet w j 0 := by
          change D ∈ B; rw [hDB]; exact Finset.mem_powerset_self D
        exact (Finset.mem_filter.mp hDin).2.1
      exact gap_case3_noncube ht B (layerSet_downClosed w hd j 0) hBeq hnoncube

lemma card_core_le {t s : Nat} (ht : 0 < t) (hs : 0 < s) (w : Finset (Fin s) → Nat)
    (hv : Valid t s (∑ x, w x) w) (hd : DownClosed w)
    (Core : Finset (Fin s)) (hCore_spec : ∀ i : Fin s, i ∈ Core ↔ ¬ ∃ Q, i ∈ Q ∧ IsUnitBlock t w Q) :
    (Core.card : ℝ) ≤
      6 * ((t : ℝ) + 1) * ((∑ x : Finset (Fin s), (w x : ℝ)) - 1 - (s : ℝ) * (((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ))) := by
  classical
  let Bad : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => ¬ Tight t w i)
  let TightCore : Finset (Fin s) := Core.filter (fun i => Tight t w i)
  have hQ_of_tight : ∀ i : Fin s, Tight t w i →
      ∃ Q : Finset (Fin s), i ∈ Q ∧ Q.card = t ∧ layerSet w i 0 = (Q.erase i).powerset ∧
        ∀ x ⊆ Q, 1 ≤ w x := by
    intro i ⟨_, D, hni, hDc, hB⟩
    refine ⟨insert i D, Finset.mem_insert_self i D, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hni, hDc]; omega
    · rw [Finset.erase_insert hni]; exact hB
    · intro x hx
      have hDin : D ∈ layerSet w i 0 := by rw [hB]; exact Finset.mem_powerset_self D
      have hwQ : 1 ≤ w (insert i D) := (Finset.mem_filter.mp hDin).2.2
      exact hwQ.trans (hd x (insert i D) hx)
  have hQ_uniq : ∀ i : Fin s, Tight t w i → ∀ Q : Finset (Fin s),
      i ∈ Q → Q.card = t → (∀ x ⊆ Q, 1 ≤ w x) → layerSet w i 0 = (Q.erase i).powerset := by
    intro i ⟨_, D, hni, hDc, hB⟩ Q hiQ hQc hwQ
    have hsub : (Q.erase i).powerset ⊆ layerSet w i 0 := by
      intro y hy
      have hyQ : y ⊆ Q.erase i := Finset.mem_powerset.mp hy
      have hniy : i ∉ y := fun h => (Finset.mem_erase.mp (hyQ h)).1 rfl
      have hins : insert i y ⊆ Q := Finset.insert_subset hiQ (hyQ.trans (Finset.erase_subset i Q))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hniy, hwQ _ hins⟩
    have hcard_eq : (layerSet w i 0).card = (Q.erase i).powerset.card := by
      rw [hB, Finset.card_powerset, Finset.card_powerset, Finset.card_erase_of_mem hiQ, hDc, hQc]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)).symm
  have hall_tight_is_unit : ∀ Q : Finset (Fin s), Q.card = t → (∀ x ⊆ Q, 1 ≤ w x) →
      (∀ j ∈ Q, Tight t w j) → IsUnitBlock t w Q := by
    intro Q hQc hwQ hall
    refine ⟨hQc, ?_, ?_⟩
    · intro x hxQ hxne
      obtain ⟨j, hjx⟩ := Finset.nonempty_iff_ne_empty.mpr hxne
      have hjQ : j ∈ Q := hxQ hjx
      have hw1 : w {j} = 1 := (hall j hjQ).1
      have hle : w x ≤ w {j} := hd {j} x (Finset.singleton_subset_iff.mpr hjx)
      have hge : 1 ≤ w x := hwQ x hxQ
      omega
    · intro x hwx ⟨j, hjQ, hjx⟩
      have hBj := hQ_uniq j (hall j hjQ) Q hjQ hQc hwQ
      have her_in : x.erase j ∈ layerSet w j 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j x, ?_⟩
        rw [Finset.insert_erase hjx]; omega
      rw [hBj, Finset.mem_powerset] at her_in
      intro z hz
      by_cases hzj : z = j
      · exact hzj ▸ hjQ
      · exact Finset.mem_of_mem_erase (her_in (Finset.mem_erase.mpr ⟨hzj, hz⟩))
  have htight_core_has_bad : ∀ i ∈ TightCore,
      ∃ Q : Finset (Fin s), i ∈ Q ∧ Q.card = t ∧ layerSet w i 0 = (Q.erase i).powerset ∧
        (∀ x ⊆ Q, 1 ≤ w x) ∧ ∃ j ∈ Q, j ∈ Bad := by
    intro i hi
    have hiCore := (Finset.mem_filter.mp hi).1
    have hiTight := (Finset.mem_filter.mp hi).2
    obtain ⟨Q, hiQ, hQc, hB, hwQ⟩ := hQ_of_tight i hiTight
    refine ⟨Q, hiQ, hQc, hB, hwQ, ?_⟩
    by_contra hno
    push Not at hno
    have hall : ∀ j ∈ Q, Tight t w j := by
      intro j hjQ
      by_contra hnt
      exact hno j hjQ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnt⟩)
    exact (hCore_spec i).mp hiCore ⟨Q, hiQ, hall_tight_is_unit Q hQc hwQ hall⟩
  choose Qof hQof using htight_core_has_bad
  have hass_ex : ∀ i (hi : i ∈ TightCore), ∃ j ∈ Qof i hi, j ∈ Bad := fun i hi => (hQof i hi).2.2.2.2
  choose assign hassign using hass_ex
  let cubes (j : Fin s) : Finset (Finset (Fin s)) :=
    (TightCore.attach.filter (fun p => assign p.val p.property = j)).image (fun p => Qof p.val p.property)
  have hQ_same_of_mem : ∀ (p1 p2 : {i : Fin s // i ∈ TightCore}),
      p1.val ∈ Qof p2.val p2.property → Qof p1.val p1.property = Qof p2.val p2.property := by
    intro p1 p2 hmem
    have h1 := hQof p1.val p1.property
    have h2 := hQof p2.val p2.property
    have ht1 : Tight t w p1.val := (Finset.mem_filter.mp p1.property).2
    have hB1 := hQ_uniq p1.val ht1 (Qof p2.val p2.property) hmem h2.2.1 h2.2.2.2.1
    have hpow_eq : ((Qof p1.val p1.property).erase p1.val).powerset = ((Qof p2.val p2.property).erase p1.val).powerset :=
      h1.2.2.1.symm.trans hB1
    have her_eq : (Qof p1.val p1.property).erase p1.val = (Qof p2.val p2.property).erase p1.val := by
      ext z
      constructor
      · intro hz
        have hmem1 : {z} ∈ ((Qof p1.val p1.property).erase p1.val).powerset := by
          rw [Finset.mem_powerset]; exact Finset.singleton_subset_iff.mpr hz
        rw [hpow_eq, Finset.mem_powerset] at hmem1
        exact Finset.singleton_subset_iff.mp hmem1
      · intro hz
        have hmem2 : {z} ∈ ((Qof p2.val p2.property).erase p1.val).powerset := by
          rw [Finset.mem_powerset]; exact Finset.singleton_subset_iff.mpr hz
        rw [← hpow_eq, Finset.mem_powerset] at hmem2
        exact Finset.singleton_subset_iff.mp hmem2
    rw [← Finset.insert_erase h1.1, ← Finset.insert_erase hmem, her_eq]
  have hcore_card_le : Core.card ≤ ∑ j ∈ Bad, (1 + (cubes j).card * (t - 1)) := by
    have hCore_sub : Core ⊆ Bad ∪ TightCore := by
      intro i hi
      by_cases ht_i : Tight t w i
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, ht_i⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht_i⟩)
    have hTC_sub : TightCore ⊆ Bad.biUnion (fun j => (cubes j).biUnion (fun Q => Q.erase j)) := by
      intro i hi
      set j := assign i hi
      have hjBad : j ∈ Bad := (hassign i hi).2
      have hQmem : Qof i hi ∈ cubes j :=
        Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩
      have hne : i ≠ j := by
        intro heq
        exact (Finset.mem_filter.mp hjBad).2 (heq ▸ (Finset.mem_filter.mp hi).2)
      refine Finset.mem_biUnion.mpr ⟨j, hjBad, Finset.mem_biUnion.mpr ⟨Qof i hi, hQmem,
        Finset.mem_erase.mpr ⟨hne, (hQof i hi).1⟩⟩⟩
    have hTC_le : TightCore.card ≤ ∑ j ∈ Bad, (cubes j).card * (t - 1) := by
      calc
        TightCore.card ≤ (Bad.biUnion (fun j => (cubes j).biUnion (fun Q => Q.erase j))).card :=
          Finset.card_le_card hTC_sub
        _ ≤ ∑ j ∈ Bad, ((cubes j).biUnion (fun Q => Q.erase j)).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Bad, ∑ Q ∈ cubes j, (Q.erase j).card :=
          Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le)
        _ = ∑ j ∈ Bad, (cubes j).card * (t - 1) := by
          apply Finset.sum_congr rfl
          intro j _
          have hterm : ∀ Q ∈ cubes j, (Q.erase j).card = t - 1 := by
            intro Q hQ
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hQ
            have hpj : assign p.val p.property = j := (Finset.mem_filter.mp hp).2
            have hjQ : j ∈ Qof p.val p.property := hpj ▸ (hassign p.val p.property).1
            rw [Finset.card_erase_of_mem hjQ, (hQof p.val p.property).2.1]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    calc
      Core.card ≤ (Bad ∪ TightCore).card := Finset.card_le_card hCore_sub
      _ ≤ Bad.card + TightCore.card := Finset.card_union_le Bad TightCore
      _ ≤ Bad.card + ∑ j ∈ Bad, (cubes j).card * (t - 1) := Nat.add_le_add_left hTC_le _
      _ = ∑ j ∈ Bad, (1 + (cubes j).card * (t - 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hbad_charge : ∀ j ∈ Bad,
      ((1 + (cubes j).card * (t - 1) : Nat) : ℝ) / (6 * ((t : ℝ) + 1)) ≤
        pay w j - ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ) := by
    intro j hjBad
    have hj_nt : ¬ Tight t w j := (Finset.mem_filter.mp hjBad).2
    by_cases hr0 : (cubes j).card = 0
    · rw [hr0, zero_mul, add_zero, Nat.cast_one]
      have h := bad_gap_r0 ht w hd j (hv.2 j) hj_nt
      linarith
    · have hne_c : (cubes j).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨Q1, hQ1_mem⟩ := hne_c
      obtain ⟨p1, hp1_fil, hQ1_eq⟩ := Finset.mem_image.mp hQ1_mem
      have hp1_j : assign p1.val p1.property = j := (Finset.mem_filter.mp hp1_fil).2
      have hjQ1 : j ∈ Q1 := hQ1_eq ▸ hp1_j ▸ (hassign p1.val p1.property).1
      have hQ1_card : Q1.card = t := hQ1_eq ▸ (hQof p1.val p1.property).2.1
      have hQ1_w : ∀ x ⊆ Q1, 1 ≤ w x := hQ1_eq ▸ (hQof p1.val p1.property).2.2.2.1
      have hP1_sub : (Q1.erase j).powerset ⊆ layerSet w j 0 := by
        intro y hy
        have hyQ : y ⊆ Q1.erase j := Finset.mem_powerset.mp hy
        have hnj : j ∉ y := fun h => (Finset.mem_erase.mp (hyQ h)).1 rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hnj, hQ1_w _ (Finset.insert_subset hjQ1 (hyQ.trans (Finset.erase_subset j Q1)))⟩
      have hphi_P1 : phi (Q1.erase j).powerset = ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ) := by
        rw [phi_powerset]
        have hc : (Q1.erase j).card + 1 = t := by rw [Finset.card_erase_of_mem hjQ1, hQ1_card]; omega
        have hc_r : ((Q1.erase j).card : ℝ) + 1 = (t : ℝ) := by exact_mod_cast hc
        rw [hc, hc_r]
      have hwj_pos : 1 ≤ w {j} := hQ1_w {j} (Finset.singleton_subset_iff.mpr hjQ1)
      have hpay_ge_phi0 : phi (layerSet w j 0) ≤ pay w j := by
        rw [pay_eq_sum_layers w hd j]
        have h0in : 0 ∈ Finset.range (w {j}) := Finset.mem_range.mpr (by omega)
        exact Finset.single_le_sum (f := fun k => phi (layerSet w j k))
          (fun k _ => Finset.sum_nonneg (fun y _ => by positivity)) h0in
      by_cases hr1 : (cubes j).card = 1
      · have hhalf_gap : (1 : ℝ) / 2 ≤ pay w j - ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ) := by
          by_cases hwj2 : 2 ≤ w {j}
          · rw [pay_eq_sum_layers w hd j]
            have h01_sub : ({0, 1} : Finset Nat) ⊆ Finset.range (w {j}) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
            have hsum2 : phi (layerSet w j 0) + phi (layerSet w j 1) ≤
                ∑ k ∈ Finset.range (w {j}), phi (layerSet w j k) := by
              have h := Finset.sum_le_sum_of_subset_of_nonneg h01_sub
                (f := fun k => phi (layerSet w j k))
                (fun k _ _ => Finset.sum_nonneg (fun y _ => by positivity))
              simpa [Finset.sum_pair (by omega : (0 : Nat) ≠ 1)] using h
            have hphi0_ge : phi (Q1.erase j).powerset ≤ phi (layerSet w j 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hP1_sub (fun y _ _ => by positivity)
            have h0in1 : (∅ : Finset (Fin s)) ∈ layerSet w j 1 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty j, ?_⟩
              change 1 + 1 ≤ w {j}; omega
            have hphi1_ge : (1 : ℝ) ≤ phi (layerSet w j 1) := by
              have := Finset.single_le_sum (f := fun y : Finset (Fin s) => (1 : ℝ) / ((y.card : ℝ) + 1))
                (fun y _ => by positivity) h0in1
              simpa [phi] using this
            linarith
          · have hwj1 : w {j} = 1 := by omega
            have hne_set : layerSet w j 0 ≠ (Q1.erase j).powerset := by
              intro heq
              apply hj_nt
              exact ⟨hwj1, Q1.erase j, Finset.notMem_erase j Q1, by rw [Finset.card_erase_of_mem hjQ1, hQ1_card], heq⟩
            have hex : ∃ y ∈ layerSet w j 0, y ∉ (Q1.erase j).powerset := by
              by_contra hno
              push Not at hno
              exact hne_set (Finset.Subset.antisymm hno hP1_sub)
            obtain ⟨y0, hy0B, hy0out⟩ := hex
            rw [Finset.mem_powerset] at hy0out
            have hexz : ∃ z ∈ y0, z ∉ Q1.erase j := by
              by_contra hno; push Not at hno; exact hy0out hno
            obtain ⟨z, hzy0, hzout⟩ := hexz
            have hz_in : ({z} : Finset (Fin s)) ∈ layerSet w j 0 :=
              layerSet_downClosed w hd j 0 {z} y0 (Finset.singleton_subset_iff.mpr hzy0) hy0B
            have hz_out : ({z} : Finset (Fin s)) ∉ (Q1.erase j).powerset := by
              rw [Finset.mem_powerset]; intro h; exact hzout (h (Finset.mem_singleton_self z))
            have hsub2 : insert ({z} : Finset (Fin s)) (Q1.erase j).powerset ⊆ layerSet w j 0 :=
              Finset.insert_subset hz_in hP1_sub
            have hphi_le := Finset.sum_le_sum_of_subset_of_nonneg hsub2
              (f := fun y : Finset (Fin s) => (1 : ℝ) / ((y.card : ℝ) + 1)) (fun y _ _ => by positivity)
            rw [Finset.sum_insert hz_out] at hphi_le
            have hz_val : (1 : ℝ) / ((({z} : Finset (Fin s)).card : ℝ) + 1) = 1 / 2 := by norm_num
            change (1 : ℝ) / ((({z} : Finset (Fin s)).card : ℝ) + 1) + phi (Q1.erase j).powerset ≤ phi (layerSet w j 0) at hphi_le
            rw [hz_val, hphi_P1] at hphi_le
            linarith
        rw [hr1, one_mul]
        have hle_t : ((1 + (t - 1) : Nat) : ℝ) = (t : ℝ) := by
          have : 1 + (t - 1) = t := by omega
          exact_mod_cast this
        rw [hle_t]
        have hdom : (t : ℝ) / (6 * ((t : ℝ) + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      · have hr2 : 2 ≤ (cubes j).card := by omega
        have hex_p : ∀ Q ∈ (cubes j).erase Q1, ∃ p : {i : Fin s // i ∈ TightCore},
            assign p.val p.property = j ∧ Qof p.val p.property = Q := by
          intro Q hQ
          obtain ⟨p, hp_fil, hp_eq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hQ)
          exact ⟨p, (Finset.mem_filter.mp hp_fil).2, hp_eq⟩
        choose pick hpick using hex_p
        let extra : Finset (Finset (Fin s)) :=
          ((cubes j).erase Q1).attach.image (fun q => {(pick q.val q.property).val})
        have hextra_sub : extra ⊆ layerSet w j 0 := by
          intro y hy
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
          set p := pick q.val q.property
          have hp_spec := hpick q.val q.property
          have hQp := hQof p.val p.property
          have hjQp : j ∈ Qof p.val p.property := hp_spec.1 ▸ (hassign p.val p.property).1
          have hne : p.val ≠ j := by
            intro heq; exact hj_nt (heq ▸ (Finset.mem_filter.mp p.property).2)
          have hpair : ({j, p.val} : Finset (Fin s)) ⊆ Qof p.val p.property := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl; exact hjQp; exact hQp.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Ne.symm hne], hQp.2.2.2.1 _ hpair⟩
        have hextra_disj : Disjoint extra (Q1.erase j).powerset := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy1
          set p := pick q.val q.property
          have hp_spec := hpick q.val q.property
          have hp_in_Q1 : p.val ∈ Q1 := Finset.mem_of_mem_erase (Finset.mem_powerset.mp hy2 (Finset.mem_singleton_self _))
          have hsame : Qof p.val p.property = Qof p1.val p1.property := hQ_same_of_mem p p1 (hQ1_eq ▸ hp_in_Q1)
          have hq_eq : q.val = Q1 := hp_spec.2.symm.trans (hsame.trans hQ1_eq)
          exact (Finset.mem_erase.mp q.property).1 hq_eq
        have hextra_card : extra.card = (cubes j).card - 1 := by
          have hinj : Set.InjOn (fun q : {Q // Q ∈ (cubes j).erase Q1} => ({(pick q.val q.property).val} : Finset (Fin s)))
              ((cubes j).erase Q1).attach := by
            intro a _ b _ hab
            dsimp only at hab
            have hval : (pick a.val a.property).val = (pick b.val b.property).val :=
              Finset.singleton_injective hab
            have hpeq : pick a.val a.property = pick b.val b.property := Subtype.ext hval
            have ha := (hpick a.val a.property).2
            have hb := (hpick b.val b.property).2
            have hqeq : a.val = b.val := by rw [← ha, ← hb, hpeq]
            exact Subtype.ext hqeq
          rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_erase_of_mem hQ1_mem]
        have hphi_extra : phi extra = (((cubes j).card - 1 : Nat) : ℝ) / 2 := by
          unfold phi
          have hterm : ∀ y ∈ extra, (1 : ℝ) / ((y.card : ℝ) + 1) = 1 / 2 := by
            intro y hy; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy; norm_num
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hextra_card, nsmul_eq_mul]
          ring
        have hsub_u : extra ∪ (Q1.erase j).powerset ⊆ layerSet w j 0 := Finset.union_subset hextra_sub hP1_sub
        have hphi_u := Finset.sum_le_sum_of_subset_of_nonneg hsub_u
          (f := fun y : Finset (Fin s) => (1 : ℝ) / ((y.card : ℝ) + 1)) (fun y _ _ => by positivity)
        rw [Finset.sum_union hextra_disj] at hphi_u
        change phi extra + phi (Q1.erase j).powerset ≤ phi (layerSet w j 0) at hphi_u
        rw [hphi_extra, hphi_P1] at hphi_u
        have hdom : ((1 + (cubes j).card * (t - 1) : Nat) : ℝ) / (6 * ((t : ℝ) + 1)) ≤
            (((cubes j).card - 1 : Nat) : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hr_r : (2 : ℝ) ≤ ((cubes j).card : ℝ) := by exact_mod_cast hr2
          have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          have h1 : (((cubes j).card - 1 : Nat) : ℝ) = ((cubes j).card : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have h2 : ((1 + (cubes j).card * (t - 1) : Nat) : ℝ) = 1 + ((cubes j).card : ℝ) * ((t : ℝ) - 1) := by
            rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          rw [h1, h2]
          nlinarith
        linarith
  have hsum_bad_le : ∑ j ∈ Bad, (pay w j - ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) ≤
      ∑ i : Fin s, (pay w i - ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad)
    intro i _ _
    have := pay_ge_h_div_t ht w hd i (hv.2 i)
    linarith
  have hsum_all : ∑ i : Fin s, (pay w i - ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) ≤
      (∑ x : Finset (Fin s), (w x : ℝ)) - 1 - (s : ℝ) * (((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := sum_pay_le_sub_one ht hs w hv hd
    linarith
  have hcharge_sum : (Core.card : ℝ) / (6 * ((t : ℝ) + 1)) ≤
      ∑ j ∈ Bad, (pay w j - ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) := by
    calc
      (Core.card : ℝ) / (6 * ((t : ℝ) + 1))
          ≤ ((∑ j ∈ Bad, (1 + (cubes j).card * (t - 1)) : Nat) : ℝ) / (6 * ((t : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcore_card_le) (by positivity)
      _ = ∑ j ∈ Bad, ((1 + (cubes j).card * (t - 1) : Nat) : ℝ) / (6 * ((t : ℝ) + 1)) := by
            rw [Nat.cast_sum, Finset.sum_div]
      _ ≤ ∑ j ∈ Bad, (pay w j - ((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) :=
            Finset.sum_le_sum hbad_charge
  have hpos : (0 : ℝ) < 6 * ((t : ℝ) + 1) := by positivity
  have htot : (Core.card : ℝ) / (6 * ((t : ℝ) + 1)) ≤
      (∑ x : Finset (Fin s), (w x : ℝ)) - 1 - (s : ℝ) * (((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) :=
    hcharge_sum.trans (hsum_bad_le.trans hsum_all)
  rw [div_le_iff₀' hpos] at htot
  exact htot

lemma peel_unit_block {t s b : Nat} (ht : 0 < t) (hts : t < s) (w : Finset (Fin s) → Nat)
    (hv : Valid t s b w) (hd : DownClosed w) (Q : Finset (Fin s)) (hQ : IsUnitBlock t w Q) :
    ∃ w' : Finset (Fin (s - t)) → Nat, Valid t (s - t) (b - (2 ^ t - 1)) w' ∧ 2 ^ t - 1 ≤ b := by
  classical
  have hcompl_card : Fintype.card {i : Fin s // i ∉ Q} = s - t := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hQ.1]
  let e : Fin (s - t) ≃ {i : Fin s // i ∉ Q} := (Fintype.equivFinOfCardEq hcompl_card).symm
  let emb : Fin (s - t) ↪ Fin s := ⟨fun a => (e a).val, fun a b hab => e.injective (Subtype.ext hab)⟩
  let w' : Finset (Fin (s - t)) → Nat := fun y => w (y.map emb)
  let DisjQ : Finset (Finset (Fin s)) := Finset.univ.filter (fun x : Finset (Fin s) => Disjoint x Q)
  let NonEmptyQ : Finset (Finset (Fin s)) := Q.powerset.erase ∅
  have hdisj_parts : Disjoint DisjQ NonEmptyQ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hdx := (Finset.mem_filter.mp hx1).2
    have hxne : x ≠ ∅ := (Finset.mem_erase.mp hx2).1
    have hxQ : x ⊆ Q := Finset.mem_powerset.mp (Finset.mem_erase.mp hx2).2
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hxne
    exact Finset.disjoint_left.mp hdx hi (hxQ hi)
  have hsum_w' : ∑ y : Finset (Fin (s - t)), w' y = ∑ x ∈ DisjQ, w x := by
    refine Finset.sum_bij (fun y _ => y.map emb) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.disjoint_left]
      intro i hi hiQ
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
      exact (e a).property hiQ
    · intro a _ b _ hab; exact Finset.map_injective emb hab
    · intro x hx
      have hdx := (Finset.mem_filter.mp hx).2
      refine ⟨Finset.univ.filter (fun a : Fin (s - t) => emb a ∈ x), Finset.mem_univ _, ?_⟩
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hi
        have hniQ : i ∉ Q := fun h => Finset.disjoint_left.mp hdx hi h
        refine ⟨e.symm ⟨i, hniQ⟩, ?_, ?_⟩
        · change (e (e.symm ⟨i, hniQ⟩)).val ∈ x; simpa using hi
        · change (e (e.symm ⟨i, hniQ⟩)).val = i; simp
  have hsum_Q : ∑ x ∈ NonEmptyQ, w x = 2 ^ t - 1 := by
    have h1 : ∀ x ∈ NonEmptyQ, w x = 1 := fun x hx =>
      hQ.2.1 x (Finset.mem_powerset.mp (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.empty_mem_powerset Q), Finset.card_powerset, hQ.1]
  have hsum_total : (∑ y : Finset (Fin (s - t)), w' y) + (2 ^ t - 1) ≤ ∑ x : Finset (Fin s), w x := by
    rw [hsum_w', ← hsum_Q, ← Finset.sum_union hdisj_parts]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum_le : ∑ y : Finset (Fin (s - t)), w' y ≤ b - (2 ^ t - 1) := by
    have := hv.1; omega
  have hb_ge : 2 ^ t - 1 ≤ b := by have := hv.1; omega
  have hdw' : DownClosed w' := fun u v huv => hd (u.map emb) (v.map emb) (Finset.map_subset_map.mpr huv)
  refine ⟨w', ⟨hsum_le, ?_⟩, hb_ge⟩
  intro a
  rw [flips_downClosed w' hdw' a]
  have hfl_a := hv.2 (emb a)
  rw [flips_downClosed w hd (emb a)] at hfl_a
  have hfl_eq : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => emb a ∈ x), w x =
      ∑ y ∈ Finset.univ.filter (fun y : Finset (Fin (s - t)) => a ∈ y), w' y := by
    have hzero_out : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => emb a ∈ x), w x =
        ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin s) => emb a ∈ x ∧ Disjoint x Q), w x := by
      symm
      apply Finset.sum_subset (by intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩)
      intro x hx1 hx2
      have ha_in := (Finset.mem_filter.mp hx1).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx2
      have hnd := hx2 ha_in
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨q, hqx, hqQ⟩ := hnd
      by_contra hnz
      have hpos : 0 < w x := Nat.pos_of_ne_zero hnz
      have hxQ : x ⊆ Q := hQ.2.2 x hpos ⟨q, hqQ, hqx⟩
      exact (e a).property (hxQ ha_in)
    rw [hzero_out]
    symm
    refine Finset.sum_bij (fun y _ => y.map emb) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_map_of_mem emb (Finset.mem_filter.mp hy).2, ?_⟩
      rw [Finset.disjoint_left]
      intro i hi hiQ; obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hi; exact (e c).property hiQ
    · intro u _ v _ huv; exact Finset.map_injective emb huv
    · intro x hx
      have h1 := (Finset.mem_filter.mp hx).2
      refine ⟨Finset.univ.filter (fun c : Fin (s - t) => emb c ∈ x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩⟩, ?_⟩
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc
      · intro hi
        have hniQ : i ∉ Q := fun h => Finset.disjoint_left.mp h1.2 hi h
        refine ⟨e.symm ⟨i, hniQ⟩, ?_, ?_⟩
        · change (e (e.symm ⟨i, hniQ⟩)).val ∈ x; simpa using hi
        · change (e (e.symm ⟨i, hniQ⟩)).val = i; simp
  omega

lemma peel_step {t n b : Nat} (ht : 0 < t)
    (hcap : max t (6 * (t + 1) * (t * (2 ^ t - 2 ^ (t - n % t)) - (n % t) * (2 ^ t - 1)) / t) < n)
    (w : Finset (Fin n) → Nat) (hv : Valid t n b w) :
    2 * t ≤ n ∧ ∃ b' : Nat, b' + (2 ^ t - 1) ≤ b ∧ ∃ w' : Finset (Fin (n - t)) → Nat, Valid t (n - t) b' w' := by
  classical
  set h := 2 ^ t - 1
  set r := n % t
  set excess := t * (2 ^ t - 2 ^ (t - r)) - r * h
  set cap := max t (6 * (t + 1) * excess / t)
  have h2t : 2 * t ≤ n := by
    by_cases hr0 : r = 0
    · have ht_lt : t < n := lt_of_le_of_lt (le_max_left _ _) hcap
      have hdvd : t ∣ n := Nat.dvd_of_mod_eq_zero hr0
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by nlinarith
      nlinarith
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr_lt : r < t := Nat.mod_lt n ht
      have hex_ge := excess_ge_half_t ht hr_pos hr_lt
      have hmul : 3 * (t + 1) * t ≤ 6 * (t + 1) * excess := by nlinarith
      have hdiv : 3 * (t + 1) ≤ 6 * (t + 1) * excess / t := by
        rw [Nat.le_div_iff_mul_le ht]; exact hmul
      have hcap_ge : 3 * (t + 1) ≤ cap := le_trans hdiv (le_max_right _ _)
      omega
  refine ⟨h2t, ?_⟩
  set W := 1 + (n / t) * h + (2 ^ t - 2 ^ (t - r))
  have hW_rel : t * (W - 1) = n * h + excess := by
    have hpow_le : 2 ^ (t - r) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (Nat.sub_le t r)
    have h1 : W - 1 = (n / t) * h + (2 ^ t - 2 ^ (t - r)) := by dsimp [W]; omega
    have hdm : t * (n / t) + r = n := Nat.div_add_mod n t
    have hrh : r * h ≤ t * (2 ^ t - 2 ^ (t - r)) := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have h1 := excess_ge_half_t ht (Nat.pos_of_ne_zero hr0) (Nat.mod_lt n ht)
        by_contra hlt; push Not at hlt
        have hsub0 : t * (2 ^ t - 2 ^ (t - r)) - r * h = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
        dsimp [h] at hsub0
        omega
    rw [h1, mul_add]
    have hmul : t * ((n / t) * h) = (t * (n / t)) * h := by ring
    have hnh : n * h = (t * (n / t)) * h + r * h := by rw [← add_mul, hdm]
    dsimp [excess]
    omega
  by_cases hbW : W ≤ b
  · have hnt : t ≤ n - t := by omega
    obtain ⟨w_tile, hw_tile⟩ := tiling_upper_bound ht hnt
    have hmod : (n - t) % t = r := by
      have : n = (n - t) + t := by omega
      conv_rhs => dsimp [r]; rw [this, Nat.add_mod_right]
    have hdiv : (n - t) / t + 1 = n / t := by
      have : n = (n - t) + t := by omega
      conv_rhs => rw [this, Nat.add_div_right _ ht]
    set W' := 1 + ((n - t) / t) * h + (2 ^ t - 2 ^ (t - (n - t) % t))
    have hW'_eq : W' + h = W := by
      dsimp [W', W]
      rw [hmod, ← hdiv]
      ring
    refine ⟨W', by omega, w_tile, hw_tile⟩
  · push Not at hbW
    obtain ⟨w1, hw1_v, hw1_dc⟩ := exists_downClosed w hv
    have hm_le : ∑ x : Finset (Fin n), w1 x ≤ W := le_trans hw1_v.1 (le_of_lt hbW)
    let Core : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ¬ ∃ Q, i ∈ Q ∧ IsUnitBlock t w1 Q)
    have hcore := card_core_le ht (by omega) w1 ⟨le_rfl, hw1_v.2⟩ hw1_dc Core (fun i => by simp [Core])
    have hm_sub : (∑ x : Finset (Fin n), (w1 x : ℝ)) - 1 - (n : ℝ) * (((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) ≤
        (excess : ℝ) / (t : ℝ) := by
      have h1 : (∑ x : Finset (Fin n), (w1 x : ℝ)) ≤ (W : ℝ) := by exact_mod_cast hm_le
      have hW_r : (t : ℝ) * ((W : ℝ) - 1) = (n : ℝ) * ((2 ^ t - 1 : Nat) : ℝ) + (excess : ℝ) := by
        have hW1 : 1 ≤ W := by dsimp [W]; omega
        have hL : ((t * (W - 1) : Nat) : ℝ) = (t : ℝ) * ((W : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hW1, Nat.cast_one]
        have hR : ((n * h + excess : Nat) : ℝ) = (n : ℝ) * ((2 ^ t - 1 : Nat) : ℝ) + (excess : ℝ) := by
          rw [Nat.cast_add, Nat.cast_mul]
        rw [← hL, ← hR]
        exact_mod_cast hW_rel
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hW_div : (W : ℝ) - 1 - (n : ℝ) * (((2 ^ t - 1 : Nat) : ℝ) / (t : ℝ)) = (excess : ℝ) / (t : ℝ) := by
        field_simp [ne_of_gt ht_pos]; linarith
      linarith
    have hcore_le_cap : Core.card ≤ cap := by
      have hmul : (Core.card : ℝ) ≤
          ((6 * (t + 1) * excess : Nat) : ℝ) / (t : ℝ) := by
        have hpos : (0 : ℝ) ≤ 6 * ((t : ℝ) + 1) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hm_sub hpos
        have h2 : 6 * ((t : ℝ) + 1) * ((excess : ℝ) / (t : ℝ)) =
            ((6 * (t + 1) * excess : Nat) : ℝ) / (t : ℝ) := by push_cast; ring
        linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      rw [le_div_iff₀ ht_pos] at hmul
      have hnat : Core.card * t ≤ 6 * (t + 1) * excess := by exact_mod_cast hmul
      have hdiv : Core.card ≤ 6 * (t + 1) * excess / t := (Nat.le_div_iff_mul_le ht).mpr hnat
      exact le_trans hdiv (le_max_right _ _)
    have hex_outside : ∃ i : Fin n, ∃ Q, i ∈ Q ∧ IsUnitBlock t w1 Q := by
      by_contra hno
      push Not at hno
      have hall : Core = Finset.univ := by
        ext i; simp only [Core, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rintro ⟨Q, hiQ, hQ⟩; exact hno i Q hiQ hQ
      rw [hall, Finset.card_univ, Fintype.card_fin] at hcore_le_cap
      omega
    obtain ⟨_, Q, _, hQ⟩ := hex_outside
    obtain ⟨w', hw', hb_ge⟩ := peel_unit_block ht (by omega) w1 hw1_v hw1_dc Q hQ
    refine ⟨b - h, by omega, w', hw'⟩

lemma main_proof_comb (t : Nat) (ht : 0 < t) :
    let fits := fun s b => ∃ w : Finset (Fin s) → Nat, Valid t s b w
    let h := 2 ^ t - 1
    ∀ n : Nat, 0 < n →
      let r := n % t
      let excess := t * (2 ^ t - 2 ^ (t - r)) - r * h
      let cap := max t (6 * (t + 1) * excess / t)
      (∀ b, fits n b ↔ ∃ u q a : Nat,
        0 < u ∧ u ≤ cap ∧ n = u + q * t ∧ fits u a ∧ a + q * h ≤ b) ∧
      (cap < n + t → ∀ b, fits (n + t) (b + h) ↔ fits n b) := by
  dsimp only
  set h := 2 ^ t - 1
  have hpart1 : ∀ n : Nat, 0 < n →
      ∀ b, (∃ w : Finset (Fin n) → Nat, Valid t n b w) ↔
        ∃ u q a : Nat, 0 < u ∧ u ≤ max t (6 * (t + 1) * (t * (2 ^ t - 2 ^ (t - n % t)) - (n % t) * h) / t) ∧
          n = u + q * t ∧ (∃ w : Finset (Fin u) → Nat, Valid t u a w) ∧ a + q * h ≤ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn b
      set r := n % t
      set excess := t * (2 ^ t - 2 ^ (t - r)) - r * h
      set cap := max t (6 * (t + 1) * excess / t)
      constructor
      · intro ⟨w, hw⟩
        by_cases hle : n ≤ cap
        · exact ⟨n, 0, b, hn, hle, by ring, ⟨w, hw⟩, by ring_nf; exact le_rfl⟩
        · push Not at hle
          obtain ⟨h2t, b', hb', w', hw'⟩ := peel_step ht hle w hw
          have hlt : n - t < n := by omega
          have hpos : 0 < n - t := by omega
          have hmod : (n - t) % t = r := by
            have : n = (n - t) + t := by omega
            conv_rhs => dsimp [r]; rw [this, Nat.add_mod_right]
          have hih := (ih (n - t) hlt hpos b').mp ⟨w', hw'⟩
          rw [hmod] at hih
          obtain ⟨u, q, a, hu0, hucap, hneq, hfits_u, haq⟩ := hih
          refine ⟨u, q + 1, a, hu0, hucap, ?_, hfits_u, ?_⟩
          · have : u + (q + 1) * t = (u + q * t) + t := by ring
            omega
          · have : a + (q + 1) * h = (a + q * h) + h := by ring
            omega
      · rintro ⟨u, q, a, hu0, _, hneq, ⟨wu, hwu⟩, haq⟩
        obtain ⟨w', hw'⟩ := attach_cubes ht hu0 wu hwu (q := q)
        have hw'_b : Valid t (u + q * t) b w' := ⟨hw'.1.trans haq, hw'.2⟩
        exact valid_cast hneq.symm w' hw'_b
  intro n hn
  refine ⟨hpart1 n hn, ?_⟩
  intro hcap b
  constructor
  · rintro ⟨w, hw⟩
    have hmod : (n + t) % t = n % t := Nat.add_mod_right n t
    have hcap' : max t (6 * (t + 1) * (t * (2 ^ t - 2 ^ (t - (n + t) % t)) - ((n + t) % t) * h) / t) < n + t := by
      rw [hmod]; exact hcap
    obtain ⟨_, b', hb', w', hw'⟩ := peel_step ht hcap' w hw
    have hw'_b : Valid t (n + t - t) b w' := ⟨by have := hw'.1; omega, hw'.2⟩
    exact valid_cast (by omega) w' hw'_b
  · rintro ⟨w, hw⟩
    exact attach_cube ht hn w hw

end PEqualNP.Outside.L_meta_57321

theorem PEqualNP.Outside.L_meta_57321 : (∀ (t : Nat), 0 < t →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let keeps := fun (s m : Nat) (row : Fin m → Finset (Fin s)) =>
    ∀ (lost : Finset (Fin m)), lost.card < 2^(t-1) → ∀ (S : Finset (Fin s)) (p : Nat),
      let bit := fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)
      let neg := fun (i : Fin s) (x : Finset (Fin s)) => !(bit i x)
      let raw : Finset (Finset (Fin s) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let fits := fun (s b : Nat) =>
    ∃ m ≤ b, ∃ row : Fin m → Finset (Fin s), keeps s m row
  let h := 2^t-1
  ∀ n : Nat, 0 < n →
    let r := n % t
    let excess := t*(2^t-2^(t-r))-r*h
    let cap := max t (6*(t+1)*excess/t)
    (∀ b, fits n b ↔ ∃ u q a : Nat,
      0 < u ∧ u ≤ cap ∧ n = u+q*t ∧ fits u a ∧ a+q*h ≤ b) ∧
    (cap < n+t → ∀ b, fits (n+t) (b+h) ↔ fits n b)) := by
  intro t ht
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  dsimp only
  have hfits_iff : ∀ s b : Nat,
      (∃ m ≤ b, ∃ row : Fin m → Finset (Fin s),
        ∀ (lost : Finset (Fin m)), lost.card < 2 ^ (t - 1) → ∀ (S : Finset (Fin s)) (p : Nat),
          let bit := fun (i : Fin s) (x : Finset (Fin s)) => decide (i ∈ x)
          let neg := fun (i : Fin s) (x : Finset (Fin s)) => !(bit i x)
          let raw : Finset (Finset (Fin s) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
          let L := (raw ∪ S.image neg).toList
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin s, ∃ j < L.length + C.size,
              ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
            S = Finset.univ) ↔
      (∃ w : Finset (Fin s) → Nat, PEqualNP.Outside.L_meta_57321.Valid t s b w) := by
    intro s b
    constructor
    · rintro ⟨m, hmb, row, hk⟩
      refine ⟨PEqualNP.Outside.L_meta_57321.weightOf row, ?_, ?_⟩
      · rw [PEqualNP.Outside.L_meta_57321.sum_weightOf]; exact hmb
      · exact (PEqualNP.Outside.L_meta_57321.keeps_iff_flips_of_dec t s m ht row Classical.propDecidable).mp hk
    · rintro ⟨w, hwb, hfl⟩
      obtain ⟨row, hrow⟩ := PEqualNP.Outside.L_meta_57321.exists_row_of_weight w
      refine ⟨∑ x : Finset (Fin s), w x, hwb, row, ?_⟩
      exact (PEqualNP.Outside.L_meta_57321.keeps_iff_flips_of_dec t s (∑ x, w x) ht row Classical.propDecidable).mpr
        (fun i => by
          have : PEqualNP.Outside.L_meta_57321.weightOf row = w := funext hrow
          rw [this]; exact hfl i)
  intro n hn
  have hcomb := PEqualNP.Outside.L_meta_57321.main_proof_comb t ht n hn
  dsimp only at hcomb ⊢
  refine ⟨fun b => ?_, fun hcap b => ?_⟩
  · rw [hfits_iff n b, hcomb.1 b]
    constructor
    · rintro ⟨u, q, a, h1, h2, h3, h4, h5⟩
      exact ⟨u, q, a, h1, h2, h3, (hfits_iff u a).mpr h4, h5⟩
    · rintro ⟨u, q, a, h1, h2, h3, h4, h5⟩
      exact ⟨u, q, a, h1, h2, h3, (hfits_iff u a).mp h4, h5⟩
  · rw [hfits_iff (n + t) (b + (2 ^ t - 1)), hfits_iff n b]
    exact hcomb.2 hcap b
