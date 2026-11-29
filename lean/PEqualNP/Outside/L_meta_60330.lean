import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60330_aux

open scoped Classical

private abbrev W (n : Nat) := Finset (Fin n)

private def validAux (n : Nat) (D : Nat) (w : W n → Nat) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let bit := fun (i : Fin n) (x : W n) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W n) => !(bit i x)
  let raw : Finset (W n → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset (W n) => ∀ (S : W n) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p
  ∀ lost : W n → Nat, (∑ x, lost x) < D →
    keeps (Finset.univ.filter (fun x => lost x < w x))

private lemma validAux_iff (n : Nat) (D : Nat) (w : W n → Nat) :
    validAux n D w ↔
      (∀ j : Fin n, D ≤ (Finset.univ.filter (fun u : W n => j ∉ u)).sum
        (fun u => min (w u) (w (insert j u)))) ∧
      (∀ i k : Fin n, i ≠ k → D ≤ (Finset.univ.filter (fun u : W n => (i ∈ u) ≠ (k ∈ u))).sum w) ∧
      (∀ i : Fin n, D ≤ (Finset.univ.filter (fun u : W n => i ∉ u)).sum w) ∧
      (∀ i : Fin n, D ≤ (Finset.univ.filter (fun u : W n => i ∈ u)).sum w) ∧
      (∀ i k : Fin n, D ≤ (Finset.univ.filter (fun u : W n => (i ∉ u) ≠ (k ∈ u))).sum w) := by
  cases D with
  | zero =>
    constructor
    · intro _; exact ⟨fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _,
        fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
    · intro _ lost hl
      exact absurd hl (Nat.not_lt_zero _)
  | succ d =>
    let A : Finset (W n) := Finset.univ.filter (fun u => 0 < w u)
    have hpos : ∀ u ∈ A, 0 < w u := fun u hu => (Finset.mem_filter.mp hu).2
    have hcrit := PEqualNP.GraphSampleDistance.criterion n n (∅ : Finset (Fin n × Fin n)) id
      Function.surjective_id (by simp) (by intro V; simp) A w d hpos
    dsimp only at hcrit
    have hdec_eq (P : Prop) (d1 d2 : Decidable P) : @decide P d1 = @decide P d2 := by
      congr 1
    have hbank_eq (S : W n) :
        (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
          Finset.univ.image (fun i u => decide (i ∈ u)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
          S.image (fun i u => decide (i ∉ u))) =
        (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
         ({fun _ : W n => false, fun _ : W n => true} ∪
          Finset.univ.image (fun (i : Fin n) (x : W n) => decide (i ∈ x)) ∪
          S.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x))))) := by
      ext f
      simp only [Finset.image_empty, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      have hpos_eq (i : Fin n) :
          (fun u : W n => decide (i ∈ u)) =
          (fun x : W n => @decide (i ∈ x) (Classical.propDecidable _)) := by
        funext u; exact hdec_eq _ _ _
      have hneg_eq (i : Fin n) :
          (fun u : W n => decide (i ∉ u)) =
          (fun x : W n => !(@decide (i ∈ x) (Classical.propDecidable _))) := by
        funext u
        by_cases h : i ∈ u <;> simp [h]
      simp only [hpos_eq, hneg_eq]
    have htarget_eq :
        ((Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && !(x e.2)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e x => x e.1 && !(x e.2)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && x e.2)).image
          (fun f (u : W n) => f (fun i => decide (i ∈ u)))) =
        (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
         Finset.univ.image (fun (i : Fin n) (x : W n) => !(decide (i ∈ x)))) := by
      ext f
      simp only [Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ, true_and]
      have hneg_eq (i : Fin n) :
          (fun u : W n => !(decide (i ∈ u))) =
          (fun x : W n => !(@decide (i ∈ x) (Classical.propDecidable _))) := by
        funext u; congr 1; exact hdec_eq _ _ _
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hneg_eq i).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨fun x => !(x i), ⟨i, rfl⟩, hneg_eq i⟩
    have hlhs : validAux n (d + 1) w ↔
        (∀ lost : W n → Nat, A.sum lost ≤ d → ∀ (S : W n) (p : Nat),
          let bank := (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
            Finset.univ.image (fun i u => decide (i ∈ u)) ∪
            (∅ : Finset (Fin n × Fin n)).image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
            (∅ : Finset (Fin n × Fin n)).image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
            S.image (fun i u => decide (i ∉ u))).toList
          (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
            PEqualNP.MetaComplexity.NestedCover.ReadsBack bank.length C ∧
            C.output < bank.length + C.size ∧ C.size ≤ p ∧
            ∀ f ∈ (Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i)) ∪
              (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && !(x e.2)) ∪
              (∅ : Finset (Fin n × Fin n)).image (fun e x => x e.1 && !(x e.2)) ∪
              (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && x e.2)).image
              (fun f (u : W n) => f (fun i => decide (i ∈ u))),
              ∃ j < bank.length + C.size, ∀ u ∈ A.filter (fun u => lost u < w u),
                (C.wires (bank.map (fun g => g u))).getD j false = f u) ↔
          (∀ j : Fin n, ∃ i ∈ S, id i = j) ∧ n + 3 * (∅ : Finset (Fin n × Fin n)).card - S.card ≤ p) := by
      have hcov (S : W n) : (∀ j : Fin n, ∃ i ∈ S, id i = j) ↔ (∀ i : Fin n, i ∈ S) := by
        constructor
        · intro h j; obtain ⟨i, hi, rfl⟩ := h j; exact hi
        · intro h j; exact ⟨j, h j, rfl⟩
      constructor
      · intro h lost hl S p
        let lost' : W n → Nat := fun u => if u ∈ A then lost u else 0
        have hsum' : (∑ x : W n, lost' x) < d + 1 := by
          have : (∑ x : W n, lost' x) = A.sum lost := by
            simp only [lost', ← Finset.sum_filter]
            congr 1; ext u; simp
          omega
        have hf' : (@Finset.filter (W n) (fun x => lost' x < w x) (fun x => Classical.propDecidable _) Finset.univ) =
            A.filter (fun u => lost u < w u) := by
          ext u; simp only [A, lost', Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hw : 0 < w u
          · simp [hw]
          · have hw0 : w u = 0 := by omega
            simp [hw0]
        have hthis := h lost' hsum' S p
        dsimp only at hthis ⊢
        rw [hbank_eq S, htarget_eq, hcov S]
        simp only [Finset.card_empty, Nat.mul_zero, Nat.add_zero]
        rw [← hf']
        exact hthis
      · intro h lost hl S p
        have hsumA : A.sum lost ≤ d := by
          have hle : A.sum lost ≤ ∑ x : W n, lost x :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ A)
          omega
        have hfilt : A.filter (fun u => lost u < w u) =
            (@Finset.filter (W n) (fun x => lost x < w x) (fun x => Classical.propDecidable _) Finset.univ) := by
          ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h, h⟩⟩
        have hthis := h lost hsumA S p
        dsimp only at hthis ⊢
        rw [hbank_eq S, htarget_eq, hcov S, hfilt] at hthis
        simp only [Finset.card_empty, Nat.mul_zero, Nat.add_zero] at hthis
        exact hthis
    rw [hlhs, hcrit]
    have hov (j : Fin n) :
        (A.filter (fun u => Disjoint u (Finset.univ.filter (fun i => id i = j)) ∧
          u ∪ Finset.univ.filter (fun i => id i = j) ∈ A)).sum
          (fun u => min (w u) (w (u ∪ Finset.univ.filter (fun i => id i = j)))) =
        (Finset.univ.filter (fun u : W n => j ∉ u)).sum (fun u => min (w u) (w (insert j u))) := by
      have hblk : Finset.univ.filter (fun i : Fin n => id i = j) = {j} := by
        ext i; simp
      rw [hblk]
      have hsub : A.filter (fun u => Disjoint u {j} ∧ u ∪ {j} ∈ A) ⊆
          Finset.univ.filter (fun u : W n => j ∉ u) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hu ⊢
        exact hu.2.1
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro u _
        rw [Finset.union_comm, Finset.singleton_union]
      · intro u hu hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right,
          Finset.union_comm _ {j}, Finset.singleton_union] at hnot
        by_cases h1 : 0 < w u
        · have h2 : ¬ 0 < w (insert j u) := fun h2 => hnot ⟨h1, hu, h2⟩
          have h20 : w (insert j u) = 0 := by omega
          rw [h20]; simp
        · have h10 : w u = 0 := by omega
          rw [h10]; simp
    have hgap (P : W n → Prop) [DecidablePred P] :
        (A.filter P).sum w = (Finset.univ.filter P).sum w := by
      have hsub : A.filter P ⊆ Finset.univ.filter P := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
      rw [← Finset.sum_subset hsub]
      intro u hu hnot
      have hPu : P u := (Finset.mem_filter.mp hu).2
      have hnw : ¬ 0 < w u := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩, hPu⟩)
      omega
    have htarg_eq :
        (Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && !(x e.2)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e x => x e.1 && !(x e.2)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && x e.2)) =
        Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => !(x i)) := by
      simp
    have hraw_eq :
        (({fun _ : Fin n → Bool => false, fun _ : Fin n → Bool => true} : Finset ((Fin n → Bool) → Bool)) ∪
          Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => x i) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e x => x e.1 == x e.2) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e x => xor (x e.1) (x e.2))) =
        {fun _ => false, fun _ => true} ∪ Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => x i) := by
      simp
    have hneg_inj (i k : Fin n) :
        ((fun x : Fin n → Bool => !(x i)) ≠ (fun x : Fin n → Bool => !(x k))) ↔ i ≠ k := by
      constructor
      · intro h heq; subst heq; exact h rfl
      · intro h heq
        have := congrFun heq (fun m => decide (m = i))
        simp at this
        exact h this.symm
    rw [htarg_eq, hraw_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j; have := h1 j; rw [hov j] at this; omega
      · intro i k hik
        have := h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) ((hneg_inj i k).mpr hik)
        rw [hgap] at this
        have hf : Finset.univ.filter (fun u : W n => (!decide (i ∈ u)) ≠ (!decide (k ∈ u))) =
            Finset.univ.filter (fun u : W n => (i ∈ u) ≠ (k ∈ u)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ u <;> by_cases hk : k ∈ u <;> simp [hi, hk]
        rw [hf] at this; omega
      · intro i
        have := h3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (fun _ => false) (by simp)
        rw [hgap] at this
        have hf : Finset.univ.filter (fun u : W n => (!decide (i ∈ u)) ≠ false) =
            Finset.univ.filter (fun u : W n => i ∉ u) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ u <;> simp [hi]
        rw [hf] at this; omega
      · intro i
        have := h3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (fun _ => true) (by simp)
        rw [hgap] at this
        have hf : Finset.univ.filter (fun u : W n => (!decide (i ∈ u)) ≠ true) =
            Finset.univ.filter (fun u : W n => i ∈ u) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ u <;> simp [hi]
        rw [hf] at this; omega
      · intro i k
        have := h3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (fun x => x k) (by simp)
        rw [hgap] at this
        have hf : Finset.univ.filter (fun u : W n => (!decide (i ∈ u)) ≠ decide (k ∈ u)) =
            Finset.univ.filter (fun u : W n => (i ∉ u) ≠ (k ∈ u)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ u <;> by_cases hk : k ∈ u <;> simp [hi, hk]
        rw [hf] at this; omega
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j; rw [hov j]; have := h1 j; omega
      · intro f hf g hg hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg
        have hik : i ≠ k := (hneg_inj i k).mp hne
        rw [hgap]
        have hf' : Finset.univ.filter (fun u : W n => (!decide (i ∈ u)) ≠ (!decide (k ∈ u))) =
            Finset.univ.filter (fun u : W n => (i ∈ u) ≠ (k ∈ u)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ u <;> by_cases hk : k ∈ u <;> simp [hi, hk]
        rw [hf']; have := h2 i k hik; omega
      · intro f hf g hg
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
        rw [hgap]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at hg
        rcases hg with (rfl | rfl) | ⟨k, rfl⟩
        · have hf' : Finset.univ.filter (fun u : W n => (!decide (i ∈ u)) ≠ false) =
              Finset.univ.filter (fun u : W n => i ∉ u) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ u <;> simp [hi]
          rw [hf']; have := h3 i; omega
        · have hf' : Finset.univ.filter (fun u : W n => (!decide (i ∈ u)) ≠ true) =
              Finset.univ.filter (fun u : W n => i ∈ u) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ u <;> simp [hi]
          rw [hf']; have := h4 i; omega
        · have hf' : Finset.univ.filter (fun u : W n => (!decide (i ∈ u)) ≠ decide (k ∈ u)) =
              Finset.univ.filter (fun u : W n => (i ∉ u) ≠ (k ∈ u)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ u <;> by_cases hk : k ∈ u <;> simp [hi, hk]
          rw [hf']; have := h5 i k; omega

private lemma min_pair_le {x y M : Nat} (hx : x ≤ M) (hy : y ≤ M) :
    min x (M - x) + min y (M - y) ≤ min x y + min (M - x) (M - y) := by
  omega

private lemma validAux_of_pair_complement {n P M : Nat} (b : Fin n)
    (row : Fin P ≃ {x : W n // b ∉ x}) (w : W n → Nat)
    (hcomp : ∀ p : Fin P, w (row p).val + w (insert b (row p).val) = M) (D : Nat) :
    validAux n D w ↔ D ≤ ∑ p : Fin P, min (w (row p).val) (w (insert b (row p).val)) := by
  let lo : Fin P → W n := fun p => (row p).val
  let hi : Fin P → W n := fun p => insert b (lo p)
  have hlo_nb (p : Fin P) : b ∉ lo p := (row p).property
  have hhi_b (p : Fin P) : b ∈ hi p := Finset.mem_insert_self b (lo p)
  have hlo_inj : Function.Injective lo := fun p₁ p₂ h => row.injective (Subtype.ext h)
  have hhi_inj : Function.Injective hi := fun p₁ p₂ h => by
    apply hlo_inj
    have h1 := congrArg (fun x => x.erase b) h
    simpa [hi, Finset.erase_insert (hlo_nb p₁), Finset.erase_insert (hlo_nb p₂)] using h1
  have hcomp' (p : Fin P) : w (lo p) + w (hi p) = M := hcomp p
  have hsum_split (f : W n → Nat) :
      (∑ u : W n, f u) = ∑ p : Fin P, (f (lo p) + f (hi p)) := by
    have hpart : (Finset.univ : Finset (W n)) =
        Finset.univ.image lo ∪ Finset.univ.image hi := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases hb : b ∈ u
      · right
        have hnb : b ∉ u.erase b := Finset.notMem_erase b u
        refine ⟨row.symm ⟨u.erase b, hnb⟩, ?_⟩
        simp [hi, lo, Finset.insert_erase hb]
      · left
        refine ⟨row.symm ⟨u, hb⟩, ?_⟩
        simp [lo]
    have hdisj : Disjoint (Finset.univ.image lo) (Finset.univ.image hi) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp hu2
      exact hlo_nb p₁ (heq ▸ hhi_b p₂)
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => hlo_inj h),
      Finset.sum_image (fun x _ y _ h => hhi_inj h), Finset.sum_add_distrib]
  have hov_b :
      (Finset.univ.filter (fun u : W n => b ∉ u)).sum (fun u => min (w u) (w (insert b u))) =
      ∑ p : Fin P, min (w (row p).val) (w (insert b (row p).val)) := by
    have hset : Finset.univ.filter (fun u : W n => b ∉ u) = Finset.univ.image lo := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hb; exact ⟨row.symm ⟨u, hb⟩, by simp [lo]⟩
      · rintro ⟨p, rfl⟩; exact hlo_nb p
    rw [hset, Finset.sum_image (fun x _ y _ h => hlo_inj h)]
  have hflip_exists (j : Fin n) (hjb : j ≠ b) :
      ∃ τ : Fin P → Fin P, Function.Involutive τ ∧
        (∀ p, j ∈ lo (τ p) ↔ j ∉ lo p) ∧
        (∀ p, j ∉ lo p → lo (τ p) = insert j (lo p) ∧ hi (τ p) = insert j (hi p)) ∧
        (∀ k : Fin n, k ≠ j → ∀ p, k ∈ lo (τ p) ↔ k ∈ lo p) := by
    let τ : Fin P → Fin P := fun p =>
      if j ∈ lo p then
        row.symm ⟨(lo p).erase j, fun h => hlo_nb p (Finset.mem_of_mem_erase h)⟩
      else
        row.symm ⟨insert j (lo p), fun h => by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact hjb rfl
          · exact hlo_nb p h'⟩
    have hlo_τ (p : Fin P) : lo (τ p) = if j ∈ lo p then (lo p).erase j else insert j (lo p) := by
      dsimp only [τ, lo]
      split_ifs <;> simp
    refine ⟨τ, ?_, ?_, ?_, ?_⟩
    · intro p
      apply hlo_inj
      rw [hlo_τ (τ p), hlo_τ p]
      by_cases hj : j ∈ lo p
      · simp [hj, Finset.insert_erase hj]
      · simp [hj, Finset.erase_insert hj]
    · intro p
      rw [hlo_τ p]
      by_cases hj : j ∈ lo p <;> simp [hj]
    · intro p hj
      have h1 : lo (τ p) = insert j (lo p) := by rw [hlo_τ p]; simp [hj]
      refine ⟨h1, ?_⟩
      dsimp only [hi]
      rw [h1, Finset.insert_comm]
    · intro k hkj p
      rw [hlo_τ p]
      by_cases hj : j ∈ lo p <;> simp [hj, hkj]
  have hQ_either (Q : W n → Prop) [DecidablePred Q] (he : ∀ p, Q (lo p) ∨ Q (hi p)) :
      (∑ p : Fin P, min (w (row p).val) (w (insert b (row p).val))) ≤
      (Finset.univ.filter Q).sum w := by
    rw [Finset.sum_filter, hsum_split]
    apply Finset.sum_le_sum
    intro p _
    rcases he p with h1 | h2
    · simp only [h1, ↓reduceIte]; dsimp only [lo, hi]; omega
    · simp only [h2, ↓reduceIte]; dsimp only [lo, hi]; omega
  have hQ_balanced (Q : W n → Prop) [DecidablePred Q] (hsame : ∀ p, Q (lo p) ↔ Q (hi p))
      (τ : Fin P → Fin P) (hinv : Function.Involutive τ)
      (hswap : ∀ p, Q (lo (τ p)) ↔ ¬ Q (lo p)) :
      (∑ p : Fin P, min (w (row p).val) (w (insert b (row p).val))) ≤
      (Finset.univ.filter Q).sum w := by
    rw [Finset.sum_filter, hsum_split]
    let A := Finset.univ.filter (fun p : Fin P => Q (lo p))
    let B := Finset.univ.filter (fun p : Fin P => ¬ Q (lo p))
    have hterm : ∑ p : Fin P, ((if Q (lo p) then w (lo p) else 0) + (if Q (hi p) then w (hi p) else 0)) =
        M * A.card := by
      calc
        ∑ p : Fin P, ((if Q (lo p) then w (lo p) else 0) + (if Q (hi p) then w (hi p) else 0))
          = ∑ p : Fin P, if Q (lo p) then M else 0 := by
            apply Finset.sum_congr rfl; intro p _
            by_cases hq : Q (lo p)
            · have hq' : Q (hi p) := (hsame p).mp hq
              simp [hq, hq', hcomp' p]
            · have hq' : ¬ Q (hi p) := fun h => hq ((hsame p).mpr h)
              simp [hq, hq']
        _ = A.sum (fun _ => M) := by
            rw [Finset.sum_filter]
        _ = M * A.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hterm]
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro p ha hb
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
    have hAB_union : A ∪ B = Finset.univ := by
      ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (Q (lo p))
    have hAB : A.card + B.card = P := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ, Fintype.card_fin]
    have hBeq : B = A.image τ := by
      ext p
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hp
        exact ⟨τ p, (hswap p).mpr hp, hinv p⟩
      · rintro ⟨q, hq, rfl⟩
        exact fun h => ((hswap q).mp h) hq
    have hcard_eq : B.card = A.card := by
      rw [hBeq, Finset.card_image_of_injective _ hinv.injective]
    have h2ov : 2 * (∑ p : Fin P, min (w (row p).val) (w (insert b (row p).val))) ≤ M * P := by
      have hle : ∀ p : Fin P, 2 * min (w (lo p)) (w (hi p)) ≤ M := fun p => by
        have := hcomp' p; omega
      calc
        2 * (∑ p : Fin P, min (w (lo p)) (w (hi p)))
          = ∑ p : Fin P, 2 * min (w (lo p)) (w (hi p)) := by rw [Finset.mul_sum]
        _ ≤ ∑ _p : Fin P, M := Finset.sum_le_sum (fun p _ => hle p)
        _ = M * P := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have h2A : P = 2 * A.card := by omega
    have hMP : M * P = 2 * (M * A.card) := by
      calc
        M * P = M * (2 * A.card) := congrArg (M * ·) h2A
        _ = 2 * (M * A.card) := by ring
    omega
  rw [validAux_iff]
  constructor
  · intro ⟨h1, _⟩
    have := h1 b
    rwa [hov_b] at this
  · intro hD
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hjb : j = b
      · subst hjb; rwa [hov_b]
      · obtain ⟨τ, hinv, hswap, hact, _⟩ := hflip_exists j hjb
        let I0 := Finset.univ.filter (fun p : Fin P => j ∉ lo p)
        let I1 := Finset.univ.filter (fun p : Fin P => j ∈ lo p)
        have hI1 : I1 = I0.image τ := by
          ext p
          simp only [I0, I1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hp
            refine ⟨τ p, ?_, hinv p⟩
            exact (hswap (τ p)).mp (by simpa [hinv p] using hp)
          · rintro ⟨q, hq, rfl⟩
            exact (hswap q).mpr hq
        have hdisj : Disjoint I0 I1 := by
          rw [Finset.disjoint_left]; intro p h0 h1
          exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
        have hunion : I0 ∪ I1 = Finset.univ := by
          ext p; simp [I0, I1]; tauto
        have hov_split : (∑ p : Fin P, min (w (row p).val) (w (insert b (row p).val))) =
            I0.sum (fun p =>
              min (w (lo p)) (w (hi p)) + min (w (lo (τ p))) (w (hi (τ p)))) := by
          change (Finset.univ : Finset (Fin P)).sum (fun p => min (w (lo p)) (w (hi p))) = _
          rw [← hunion, Finset.sum_union hdisj, hI1,
            Finset.sum_image (fun x _ y _ h => hinv.injective h), Finset.sum_add_distrib]
        have hj_eq : (Finset.univ.filter (fun u : W n => j ∉ u)).sum
            (fun u => min (w u) (w (insert j u))) =
            I0.sum (fun p => min (w (lo p)) (w (lo (τ p))) + min (w (hi p)) (w (hi (τ p)))) := by
          rw [Finset.sum_filter, hsum_split]
          have hhi_mem (p : Fin P) : (j ∉ hi p) ↔ (j ∉ lo p) := by
            simp [hi, hjb]
          calc
            ∑ p : Fin P, ((if j ∉ lo p then min (w (lo p)) (w (insert j (lo p))) else 0) +
                (if j ∉ hi p then min (w (hi p)) (w (insert j (hi p))) else 0))
              = ∑ p : Fin P, if j ∉ lo p then
                  min (w (lo p)) (w (insert j (lo p))) + min (w (hi p)) (w (insert j (hi p)))
                else 0 := by
                apply Finset.sum_congr rfl; intro p _
                by_cases hj : j ∉ lo p
                · have hj' : j ∉ hi p := (hhi_mem p).mpr hj
                  simp [hj, hj']
                · have hj' : ¬ j ∉ hi p := fun h => hj ((hhi_mem p).mp h)
                  simp [hj, hj']
            _ = I0.sum (fun p =>
                  min (w (lo p)) (w (insert j (lo p))) + min (w (hi p)) (w (insert j (hi p)))) := by
                rw [Finset.sum_filter]
            _ = I0.sum (fun p =>
                  min (w (lo p)) (w (lo (τ p))) + min (w (hi p)) (w (hi (τ p)))) := by
                apply Finset.sum_congr rfl; intro p hp
                have hj : j ∉ lo p := (Finset.mem_filter.mp hp).2
                rw [(hact p hj).1, (hact p hj).2]
        rw [hj_eq]
        apply le_trans hD
        rw [hov_split]
        apply Finset.sum_le_sum
        intro p _
        have hc1 := hcomp' p
        have hc2 := hcomp' (τ p)
        have h1 : w (hi p) = M - w (lo p) := by omega
        have h2 : w (hi (τ p)) = M - w (lo (τ p)) := by omega
        rw [h1, h2]
        exact min_pair_le (by omega) (by omega)
    · intro i k hik
      apply le_trans hD
      by_cases hib : i = b
      · subst hib
        apply hQ_either (fun u : W n => (i ∈ u) ≠ (k ∈ u))
        intro p
        have hk : k ∈ hi p ↔ k ∈ lo p := by simp [hi, Ne.symm hik]
        by_cases h : k ∈ lo p
        · left; simp [hlo_nb p, h]
        · right; simp [hhi_b p, hk, h]
      · by_cases hkb : k = b
        · subst hkb
          apply hQ_either (fun u : W n => (i ∈ u) ≠ (k ∈ u))
          intro p
          have hi' : i ∈ hi p ↔ i ∈ lo p := by simp [hi, hik]
          by_cases h : i ∈ lo p
          · left; simp [hlo_nb p, h]
          · right; simp [hhi_b p, hi', h]
        · obtain ⟨τ, hinv, hswap, _, hkeep⟩ := hflip_exists i hib
          apply hQ_balanced (fun u : W n => (i ∈ u) ≠ (k ∈ u))
            (fun p => by simp [hi, hib, hkb]) τ hinv
          intro p
          have h1 := hswap p
          have h2 := hkeep k (Ne.symm hik) p
          by_cases hi1 : i ∈ lo p <;> by_cases hk1 : k ∈ lo p <;> simp_all
    · intro i
      apply le_trans hD
      by_cases hib : i = b
      · subst hib
        exact hQ_either (fun u : W n => i ∉ u) (fun p => Or.inl (hlo_nb p))
      · obtain ⟨τ, hinv, hswap, _, _⟩ := hflip_exists i hib
        exact hQ_balanced (fun u : W n => i ∉ u) (fun p => by simp [hi, hib]) τ hinv (fun p => by
          have := hswap p; tauto)
    · intro i
      apply le_trans hD
      by_cases hib : i = b
      · subst hib
        exact hQ_either (fun u : W n => i ∈ u) (fun p => Or.inr (hhi_b p))
      · obtain ⟨τ, hinv, hswap, _, _⟩ := hflip_exists i hib
        exact hQ_balanced (fun u : W n => i ∈ u) (fun p => by simp [hi, hib]) τ hinv hswap
    · intro i k
      apply le_trans hD
      by_cases hik : i = k
      · subst hik
        apply hQ_either (fun u : W n => (i ∉ u) ≠ (i ∈ u))
        intro p
        left
        by_cases h : i ∈ lo p <;> simp [h]
      · by_cases hib : i = b
        · subst hib
          apply hQ_either (fun u : W n => (i ∉ u) ≠ (k ∈ u))
          intro p
          have hk : k ∈ hi p ↔ k ∈ lo p := by simp [hi, Ne.symm hik]
          by_cases h : k ∈ lo p
          · right; simp [hhi_b p, hk, h]
          · left; simp [hlo_nb p, h]
        · by_cases hkb : k = b
          · subst hkb
            apply hQ_either (fun u : W n => (i ∉ u) ≠ (k ∈ u))
            intro p
            have hi' : i ∈ hi p ↔ i ∈ lo p := by simp [hi, hik]
            by_cases h : i ∈ lo p
            · right; simp [hhi_b p, hi', h]
            · left; simp [hlo_nb p, h]
          · obtain ⟨τ, hinv, hswap, _, hkeep⟩ := hflip_exists i hib
            apply hQ_balanced (fun u : W n => (i ∉ u) ≠ (k ∈ u))
              (fun p => by simp [hi, hib, hkb]) τ hinv
            intro p
            have h1 := hswap p
            have h2 := hkeep k (Ne.symm hik) p
            by_cases hi1 : i ∈ lo p <;> by_cases hk1 : k ∈ lo p <;> simp_all

private def distNat (x y : Nat) : Nat := if x ≤ y then y - x else x - y

private lemma min_add_dist {c q : Nat} (hc : c ≤ 4 * q) :
    min c (4 * q - c) + distNat c (2 * q) = 2 * q := by
  unfold distNat
  split_ifs <;> omega

private lemma dist_one_identity {α : Type} (s : Finset α) (h : α → Nat) :
    s.sum (fun i => distNat (h i) 1) + s.card =
      s.sum h + 2 * (s.filter (fun i => h i = 0)).card := by
  have hterm (i : α) : distNat (h i) 1 + 1 = h i + if h i = 0 then 2 else 0 := by
    unfold distNat
    split_ifs <;> omega
  calc
    s.sum (fun i => distNat (h i) 1) + s.card
      = s.sum (fun i => distNat (h i) 1 + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ = s.sum (fun i => h i + if h i = 0 then 2 else 0) := by
          apply Finset.sum_congr rfl; intro i _; exact hterm i
    _ = s.sum h + s.sum (fun i => if h i = 0 then 2 else 0) := Finset.sum_add_distrib
    _ = s.sum h + 2 * (s.filter (fun i => h i = 0)).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma dist_ge_sub (x g : Nat) : g ≤ distNat x g + x := by
  unfold distNat
  split_ifs <;> omega

private theorem main_aux (n q : Nat) (b : Fin n) (hq : 0 < q) (P : Nat) (hP : 12 * q ≤ P)
    (row : Fin P ≃ {x : W n // b ∉ x})
    (F : Finset (Finset (Fin (3 * q)))) (hF : ∀ s ∈ F, s.card = 3) :
    let lo := fun i : Fin P => (row i).val
    let hi := fun i : Fin P => insert b (lo i)
    let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
    let real := fun s : Finset (Fin (3 * q)) =>
      Finset.univ.filter (fun i : Fin P => ∃ v ∈ s, v.val = i.val)
    let extra := fun t : Fin q => Finset.univ.filter (fun i : Fin P =>
      3 * q + 3 * t.val ≤ i.val ∧ i.val < 3 * q + 3 * t.val + 3)
    let guard := Finset.univ.filter (fun i : Fin P => 6 * q ≤ i.val)
    let types : Finset (Finset (Fin P)) := F.image real ∪ Finset.univ.image extra ∪ {Finset.univ, guard}
    let missed := fun S : Finset (Finset (Fin (3 * q))) =>
      (Finset.univ.filter (fun v : Fin (3 * q) => ∀ s ∈ S, v ∉ s)).card
    types.card = F.card + q + 2 ∧ Function.Injective block ∧
    (∀ s ∈ types, (block s).card = P) ∧
    ∀ D : Nat,
      (∃ a : Finset (Fin P) → Nat, types.sum a = 4 * q ∧
        validAux n D (fun x => types.sum (fun s => if x ∈ block s then a s else 0))) ↔
      ∃ S ⊆ F, S.card ≤ q ∧ D + 2 * missed S ≤ 2 * q * P := by
  intro lo hi block real extra guard types missed
  have hlo_nb (p : Fin P) : b ∉ lo p := (row p).property
  have hhi_b (p : Fin P) : b ∈ hi p := Finset.mem_insert_self b (lo p)
  have hlo_inj : Function.Injective lo := fun p₁ p₂ h => row.injective (Subtype.ext h)
  have hhi_inj : Function.Injective hi := fun p₁ p₂ h => by
    apply hlo_inj
    have h1 := congrArg (fun x => x.erase b) h
    simpa [hi, Finset.erase_insert (hlo_nb p₁), Finset.erase_insert (hlo_nb p₂)] using h1
  have hlo_mem_block (s : Finset (Fin P)) (p : Fin P) : lo p ∈ block s ↔ p ∈ s := by
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨p', hp', heq⟩ | ⟨p', _, heq⟩)
      · exact hlo_inj heq ▸ hp'
      · exact False.elim (hlo_nb p (heq ▸ hhi_b p'))
    · intro hp; exact Or.inl ⟨p, hp, rfl⟩
  have hhi_mem_block (s : Finset (Fin P)) (p : Fin P) : hi p ∈ block s ↔ p ∉ s := by
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨p', _, heq⟩ | ⟨p', hp', heq⟩)
      · exact False.elim (hlo_nb p' (heq.symm ▸ hhi_b p))
      · exact hhi_inj heq ▸ hp'
    · intro hp; exact Or.inr ⟨p, hp, rfl⟩
  have hblock_inj : Function.Injective block := by
    intro s₁ s₂ h
    ext p
    rw [← hlo_mem_block s₁ p, ← hlo_mem_block s₂ p, h]
  have hblock_card (s : Finset (Fin P)) : (block s).card = P := by
    have hdisj : Disjoint (s.image lo) ((Finset.univ \ s).image hi) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp hu2
      exact hlo_nb p₁ (heq ▸ hhi_b p₂)
    dsimp only [block]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hlo_inj,
      Finset.card_image_of_injective _ hhi_inj,
      Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
    have hle : s.card ≤ P := (Finset.card_le_univ s).trans (by simp)
    omega
  have hreal_card (s : Finset (Fin (3 * q))) (hs : s ∈ F) : (real s).card = 3 := by
    let emb : Fin (3 * q) → Fin P := fun v => ⟨v.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun v₁ v₂ h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have hreal_eq : real s = s.image emb := by
      ext i
      simp only [real, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, hval⟩
        exact ⟨v, hv, Fin.ext hval⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
    rw [hreal_eq, Finset.card_image_of_injective _ hemb_inj, hF s hs]
  have hreal_inj : Function.Injective real := by
    intro s₁ s₂ h
    ext v
    have hlt : v.val < P := by omega
    have hm1 : (⟨v.val, hlt⟩ : Fin P) ∈ real s₁ ↔ v ∈ s₁ := by
      simp only [real, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, hval⟩; exact (Fin.ext hval : w = v) ▸ hw
      · intro hv; exact ⟨v, hv, rfl⟩
    have hm2 : (⟨v.val, hlt⟩ : Fin P) ∈ real s₂ ↔ v ∈ s₂ := by
      simp only [real, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, hval⟩; exact (Fin.ext hval : w = v) ▸ hw
      · intro hv; exact ⟨v, hv, rfl⟩
    rw [← hm1, ← hm2, h]
  have hextra_card (t : Fin q) : (extra t).card = 3 := by
    let f : Fin 3 → Fin P := fun k => ⟨3 * q + 3 * t.val + k.val, by omega⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ h => by
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp only [f] at this
      omega
    have heq : extra t = Finset.univ.image f := by
      ext i
      simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨i.val - (3 * q + 3 * t.val), by omega⟩, Fin.ext (by dsimp only [f]; omega)⟩
      · rintro ⟨k, rfl⟩
        dsimp only [f]; omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hextra_inj : Function.Injective extra := by
    intro t₁ t₂ h
    have hm : (⟨3 * q + 3 * t₁.val, by omega⟩ : Fin P) ∈ extra t₁ := by
      simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [h] at hm
    simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    apply Fin.ext; omega
  have hguard_card : guard.card = P - 6 * q := by
    let f : Fin (P - 6 * q) → Fin P := fun k => ⟨6 * q + k.val, by omega⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ h => by
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp only [f] at this
      omega
    have heq : guard = Finset.univ.image f := by
      ext i
      simp only [guard, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1
        exact ⟨⟨i.val - 6 * q, by omega⟩, Fin.ext (by dsimp only [f]; omega)⟩
      · rintro ⟨k, rfl⟩
        dsimp only [f]; omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hreal_ne_extra (s : Finset (Fin (3 * q))) (hs : s ∈ F) (t : Fin q) : real s ≠ extra t := by
    intro h
    have hm : (⟨3 * q + 3 * t.val, by omega⟩ : Fin P) ∈ extra t := by
      simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← h] at hm
    simp only [real, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨v, _, hv⟩ := hm
    omega
  have hreal_ne_univ (s : Finset (Fin (3 * q))) (hs : s ∈ F) : real s ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [hreal_card s hs, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hreal_ne_guard (s : Finset (Fin (3 * q))) (hs : s ∈ F) : real s ≠ guard := by
    intro h
    have := congrArg Finset.card h
    rw [hreal_card s hs, hguard_card] at this
    omega
  have hextra_ne_univ (t : Fin q) : extra t ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [hextra_card t, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hextra_ne_guard (t : Fin q) : extra t ≠ guard := by
    intro h
    have := congrArg Finset.card h
    rw [hextra_card t, hguard_card] at this
    omega
  have huniv_ne_guard : (Finset.univ : Finset (Fin P)) ≠ guard := by
    intro h
    have := congrArg Finset.card h
    rw [Finset.card_univ, Fintype.card_fin, hguard_card] at this
    omega
  have hdisj_re : Disjoint (F.image real) (Finset.univ.image extra) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hx2
    exact hreal_ne_extra s hs t heq.symm
  have hdisj_anc : Disjoint (F.image real ∪ Finset.univ.image extra) ({Finset.univ, guard} : Finset (Finset (Fin P))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases Finset.mem_union.mp hx1 with h1 | h2
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
      rcases hx2 with h | h
      · exact hreal_ne_univ s hs h
      · exact hreal_ne_guard s hs h
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
      rcases hx2 with h | h
      · exact hextra_ne_univ t h
      · exact hextra_ne_guard t h
  have htypes_card : types.card = F.card + q + 2 := by
    dsimp only [types]
    rw [Finset.card_union_of_disjoint hdisj_anc,
      Finset.card_union_of_disjoint hdisj_re,
      Finset.card_image_of_injective _ hreal_inj,
      Finset.card_image_of_injective _ hextra_inj,
      Finset.card_univ, Fintype.card_fin,
      Finset.card_pair huniv_ne_guard]
  refine ⟨htypes_card, hblock_inj, fun s _ => hblock_card s, ?_⟩
  intro D
  have hsum_types (f : Finset (Fin P) → Nat) :
      types.sum f = F.sum (fun s => f (real s)) + (Finset.univ : Finset (Fin q)).sum (fun t => f (extra t)) +
        f Finset.univ + f guard := by
    dsimp only [types]
    rw [Finset.sum_union hdisj_anc, Finset.sum_union hdisj_re,
      Finset.sum_image (fun x _ y _ h => hreal_inj h),
      Finset.sum_image (fun x _ y _ h => hextra_inj h),
      Finset.sum_pair huniv_ne_guard]
    omega
  let R1 : Finset (Fin P) := Finset.univ.filter (fun i : Fin P => i.val < 3 * q)
  let R2 : Finset (Fin P) := Finset.univ.filter (fun i : Fin P => 3 * q ≤ i.val ∧ i.val < 6 * q)
  let R12 : Finset (Fin P) := Finset.univ.filter (fun i : Fin P => i.val < 6 * q)
  have hR12_disj : Disjoint R12 guard := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [R12, guard, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hR12_union : R12 ∪ guard = Finset.univ := by
    ext i; simp only [R12, guard, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hR1_R2_disj : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [R1, R2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hR1_R2_union : R1 ∪ R2 = R12 := by
    ext i; simp only [R1, R2, R12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hR12_card : R12.card = 6 * q := by
    have htot : R12.card + guard.card = P := by
      rw [← Finset.card_union_of_disjoint hR12_disj, hR12_union, Finset.card_univ, Fintype.card_fin]
    rw [hguard_card] at htot
    omega
  have hvalid_loss (a : Finset (Fin P) → Nat) (ha : types.sum a = 4 * q) :
      validAux n D (fun x => types.sum (fun s => if x ∈ block s then a s else 0)) ↔
        D + (∑ p : Fin P, distNat (types.sum (fun s => if p ∈ s then a s else 0)) (2 * q)) ≤ 2 * q * P := by
    let w := fun x => types.sum (fun s => if x ∈ block s then a s else 0)
    let c := fun p : Fin P => types.sum (fun s => if p ∈ s then a s else 0)
    have hw_lo (p : Fin P) : w (lo p) = c p := by
      dsimp only [w, c]
      apply Finset.sum_congr rfl; intro s _
      simp only [hlo_mem_block]
    have hw_hi (p : Fin P) : w (hi p) = 4 * q - c p := by
      have hadd : w (lo p) + w (hi p) = types.sum a := by
        dsimp only [w]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        simp only [hlo_mem_block, hhi_mem_block]
        by_cases h : p ∈ s <;> simp [h]
      rw [hw_lo p, ha] at hadd
      omega
    have hcomp (p : Fin P) : w (row p).val + w (insert b (row p).val) = 4 * q := by
      have hle : c p ≤ 4 * q := by
        rw [← ha]
        apply Finset.sum_le_sum; intro s _; split_ifs <;> omega
      change w (lo p) + w (hi p) = 4 * q
      rw [hw_lo p, hw_hi p]; omega
    change validAux n D w ↔ D + (∑ p : Fin P, distNat (c p) (2 * q)) ≤ 2 * q * P
    rw [validAux_of_pair_complement b row w hcomp D]
    have hsum_eq :
        (∑ p : Fin P, min (w (lo p)) (w (hi p))) +
          (∑ p : Fin P, distNat (c p) (2 * q)) = 2 * q * P := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ p : Fin P, (min (w (lo p)) (w (hi p)) + distNat (c p) (2 * q))
          = ∑ _p : Fin P, (2 * q) := by
              apply Finset.sum_congr rfl; intro p _
              have hle : c p ≤ 4 * q := by
                rw [← ha]; apply Finset.sum_le_sum; intro s _; split_ifs <;> omega
              rw [hw_lo p, hw_hi p]
              exact min_add_dist hle
        _ = 2 * q * P := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    dsimp only [lo, hi] at hsum_eq
    omega
  have hhit_sum (a : Finset (Fin P) → Nat) :
      R12.sum (fun i =>
        F.sum (fun s => if i ∈ real s then a (real s) else 0) +
        (Finset.univ : Finset (Fin q)).sum (fun t => if i ∈ extra t then a (extra t) else 0)) =
      3 * (F.sum (fun s => a (real s)) + (Finset.univ : Finset (Fin q)).sum (fun t => a (extra t))) := by
    rw [Finset.sum_add_distrib]
    have h1 : R12.sum (fun i => F.sum (fun s => if i ∈ real s then a (real s) else 0)) =
        3 * F.sum (fun s => a (real s)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s hs
      rw [← Finset.sum_filter]
      have hf : R12.filter (fun i => i ∈ real s) = real s := by
        ext i; simp only [R12, real, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro ⟨v, _, hval⟩; omega
      rw [hf, Finset.sum_const, hreal_card s hs, smul_eq_mul]
    have h2 : R12.sum (fun i => (Finset.univ : Finset (Fin q)).sum (fun t => if i ∈ extra t then a (extra t) else 0)) =
        3 * (Finset.univ : Finset (Fin q)).sum (fun t => a (extra t)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [← Finset.sum_filter]
      have hf : R12.filter (fun i => i ∈ extra t) = extra t := by
        ext i; simp only [R12, extra, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        omega
      rw [hf, Finset.sum_const, hextra_card t, smul_eq_mul]
    rw [h1, h2, Nat.mul_add]
  have hc_guard (a : Finset (Fin P) → Nat) (p : Fin P) (hp : p ∈ guard) :
      types.sum (fun s => if p ∈ s then a s else 0) = a Finset.univ + a guard := by
    rw [hsum_types]
    simp only [guard, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 : F.sum (fun s => if p ∈ real s then a (real s) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro s _
      have : p ∉ real s := by
        simp only [real, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro v _; omega
      simp [this]
    have h2 : (Finset.univ : Finset (Fin q)).sum (fun t => if p ∈ extra t then a (extra t) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro t _
      have : p ∉ extra t := by
        simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp [this]
    have hg : p ∈ guard := by simp only [guard, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
    simp [h1, h2, hg]
  have hc_R12 (a : Finset (Fin P) → Nat) (p : Fin P) (hp : p ∈ R12) :
      types.sum (fun s => if p ∈ s then a s else 0) =
        F.sum (fun s => if p ∈ real s then a (real s) else 0) +
        (Finset.univ : Finset (Fin q)).sum (fun t => if p ∈ extra t then a (extra t) else 0) +
        a Finset.univ := by
    rw [hsum_types]
    simp only [R12, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hg : p ∉ guard := by
      simp only [guard, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    simp [hg]
  constructor
  · rintro ⟨a, ha, hval⟩
    rw [hvalid_loss a ha] at hval
    let c := fun p : Fin P => types.sum (fun s => if p ∈ s then a s else 0)
    let loss := ∑ p : Fin P, distNat (c p) (2 * q)
    change D + loss ≤ 2 * q * P at hval
    have hloss_split : loss = R12.sum (fun p => distNat (c p) (2 * q)) +
        guard.sum (fun p => distNat (c p) (2 * q)) := by
      dsimp only [loss]
      rw [← hR12_union, Finset.sum_union hR12_disj]
    have hguard_loss : guard.sum (fun p => distNat (c p) (2 * q)) =
        (P - 6 * q) * distNat (a Finset.univ + a guard) (2 * q) := by
      calc
        guard.sum (fun p => distNat (c p) (2 * q))
          = guard.sum (fun _ => distNat (a Finset.univ + a guard) (2 * q)) := by
              apply Finset.sum_congr rfl; intro p hp; dsimp only [c]; rw [hc_guard a p hp]
        _ = (P - 6 * q) * distNat (a Finset.univ + a guard) (2 * q) := by
              rw [Finset.sum_const, hguard_card, smul_eq_mul]
    have hfallback (h6q : 6 * q ≤ loss) : ∃ S ⊆ F, S.card ≤ q ∧ D + 2 * missed S ≤ 2 * q * P := by
      refine ⟨∅, Finset.empty_subset F, by simp, ?_⟩
      have hmiss0 : missed ∅ = 3 * q := by
        simp [missed]
      rw [hmiss0]; omega
    by_cases hanc : a Finset.univ + a guard ≠ 2 * q
    · apply hfallback
      have hdist_pos : 1 ≤ distNat (a Finset.univ + a guard) (2 * q) := by
        unfold distNat
        split_ifs <;> omega
      have h6le : 6 * q ≤ P - 6 * q := Nat.le_sub_of_add_le (by linarith)
      have hmul : 6 * q ≤ (P - 6 * q) * distNat (a Finset.univ + a guard) (2 * q) := by
        calc
          6 * q = 6 * q * 1 := (Nat.mul_one _).symm
          _ ≤ (P - 6 * q) * distNat (a Finset.univ + a guard) (2 * q) :=
              Nat.mul_le_mul h6le hdist_pos
      omega
    · push_neg at hanc
      let hit : Fin P → Nat := fun i =>
        F.sum (fun s => if i ∈ real s then a (real s) else 0) +
        (Finset.univ : Finset (Fin q)).sum (fun t => if i ∈ extra t then a (extra t) else 0)
      have hsum_re : F.sum (fun s => a (real s)) + (Finset.univ : Finset (Fin q)).sum (fun t => a (extra t)) = 2 * q := by
        rw [hsum_types] at ha; omega
      have hhit_tot : R12.sum hit = 6 * q := by
        rw [hhit_sum a, hsum_re]; ring
      have hloss_R12 : loss = R12.sum (fun p => distNat (hit p) (a guard)) := by
        rw [hloss_split, hguard_loss, hanc]
        have hz : distNat (2 * q) (2 * q) = 0 := by
          simp [distNat]
        rw [hz, Nat.mul_zero, Nat.add_zero]
        apply Finset.sum_congr rfl; intro p hp
        dsimp only [c, hit]
        rw [hc_R12 a p hp]
        unfold distNat
        split_ifs <;> omega
      by_cases hg1 : a guard ≠ 1
      · apply hfallback
        by_cases hg0 : a guard = 0
        · rw [hloss_R12, hg0]
          have : R12.sum (fun p => distNat (hit p) 0) = R12.sum hit := by
            apply Finset.sum_congr rfl; intro p _
            unfold distNat; split_ifs <;> omega
          rw [this, hhit_tot]
        · have hg2 : 2 ≤ a guard := by omega
          have hge : R12.card * a guard ≤ loss + R12.sum hit := by
            rw [hloss_R12, ← Finset.sum_add_distrib]
            calc
              R12.card * a guard = R12.sum (fun _ => a guard) := by
                rw [Finset.sum_const, smul_eq_mul]
              _ ≤ R12.sum (fun p => distNat (hit p) (a guard) + hit p) :=
                Finset.sum_le_sum (fun p _ => dist_ge_sub (hit p) (a guard))
          rw [hR12_card, hhit_tot] at hge
          have : 6 * q * 2 ≤ 6 * q * a guard := Nat.mul_le_mul_left _ hg2
          omega
      · push_neg at hg1
        have hloss_2Z : loss = 2 * (R12.filter (fun p => hit p = 0)).card := by
          have hid := dist_one_identity R12 hit
          rw [hloss_R12, hg1]
          rw [hR12_card, hhit_tot] at hid
          omega
        let S0 := F.filter (fun s => 0 < a (real s))
        let T0 := (Finset.univ : Finset (Fin q)).filter (fun t => 0 < a (extra t))
        have hS0_le : S0.card ≤ F.sum (fun s => a (real s)) := by
          calc
            S0.card = S0.sum (fun _ => 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ S0.sum (fun s => a (real s)) := Finset.sum_le_sum (fun s hs => (Finset.mem_filter.mp hs).2)
            _ ≤ F.sum (fun s => a (real s)) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hT0_le : T0.card ≤ (Finset.univ : Finset (Fin q)).sum (fun t => a (extra t)) := by
          calc
            T0.card = T0.sum (fun _ => 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ T0.sum (fun t => a (extra t)) := Finset.sum_le_sum (fun t ht => (Finset.mem_filter.mp ht).2)
            _ ≤ (Finset.univ : Finset (Fin q)).sum (fun t => a (extra t)) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hZ_split : (R12.filter (fun p => hit p = 0)).card =
            (R1.filter (fun p => hit p = 0)).card + (R2.filter (fun p => hit p = 0)).card := by
          rw [← hR1_R2_union, Finset.filter_union, Finset.card_union_of_disjoint
            (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hR1_R2_disj)]
        have hZ1 : (R1.filter (fun p => hit p = 0)).card = missed S0 := by
          let emb : Fin (3 * q) → Fin P := fun v => ⟨v.val, by omega⟩
          have hemb_inj : Function.Injective emb := fun v₁ v₂ h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
          have heq : R1.filter (fun p => hit p = 0) =
              (Finset.univ.filter (fun v : Fin (3 * q) => ∀ s ∈ S0, v ∉ s)).image emb := by
            ext p
            simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hp, hhit0⟩
              refine ⟨⟨p.val, hp⟩, ?_, Fin.ext rfl⟩
              intro s hs hv
              have hsF : s ∈ F := (Finset.mem_filter.mp hs).1
              have hsa : 0 < a (real s) := (Finset.mem_filter.mp hs).2
              have hmem : p ∈ real s := by
                simp only [real, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨⟨p.val, hp⟩, hv, rfl⟩
              have hle : a (real s) ≤ hit p := by
                have hle1 : a (real s) ≤ F.sum (fun s' => if p ∈ real s' then a (real s') else 0) := by
                  have := Finset.single_le_sum (f := fun s' => if p ∈ real s' then a (real s') else 0)
                    (fun _ _ => Nat.zero_le _) hsF
                  simpa [hmem] using this
                dsimp only [hit]; omega
              omega
            · rintro ⟨v, hv, rfl⟩
              refine ⟨v.isLt, ?_⟩
              dsimp only [hit]
              have h1 : F.sum (fun s => if emb v ∈ real s then a (real s) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro s hs
                by_cases hmem : emb v ∈ real s
                · simp only [real, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                  obtain ⟨w, hw, hval⟩ := hmem
                  have hwv : w = v := Fin.ext hval
                  subst hwv
                  by_cases hsa : 0 < a (real s)
                  · exact False.elim (hv s (Finset.mem_filter.mpr ⟨hs, hsa⟩) hw)
                  · simp [show a (real s) = 0 by omega]
                · simp [hmem]
              have h2 : (Finset.univ : Finset (Fin q)).sum (fun t => if emb v ∈ extra t then a (extra t) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro t _
                have : emb v ∉ extra t := by
                  simp only [extra, emb, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                simp [this]
              rw [h1, h2]
          rw [heq, Finset.card_image_of_injective _ hemb_inj]
        have hZ2 : (R2.filter (fun p => hit p = 0)).card = 3 * (q - T0.card) := by
          let T1 := (Finset.univ : Finset (Fin q)) \ T0
          have hT1_card : T1.card = q - T0.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ T0), Finset.card_univ, Fintype.card_fin]
          have heq : R2.filter (fun p => hit p = 0) = T1.biUnion extra := by
            ext p
            simp only [R2, T1, T0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_sdiff, not_lt, Nat.le_zero]
            constructor
            · rintro ⟨⟨hp1, hp2⟩, hhit0⟩
              let t : Fin q := ⟨(p.val - 3 * q) / 3, by omega⟩
              have hmem : p ∈ extra t := by
                simp only [extra, t, Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have hle : a (extra t) ≤ hit p := by
                have hle2 : a (extra t) ≤ (Finset.univ : Finset (Fin q)).sum
                    (fun t' => if p ∈ extra t' then a (extra t') else 0) := by
                  have := Finset.single_le_sum (f := fun t' => if p ∈ extra t' then a (extra t') else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
                  simpa [hmem] using this
                dsimp only [hit]; omega
              exact ⟨t, by omega, hmem⟩
            · rintro ⟨t, ht0, hmem⟩
              simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              dsimp only [hit]
              have h1 : F.sum (fun s => if p ∈ real s then a (real s) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro s _
                have : p ∉ real s := by
                  simp only [real, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
                  intro v _; omega
                simp [this]
              have h2 : (Finset.univ : Finset (Fin q)).sum (fun t' => if p ∈ extra t' then a (extra t') else 0) = 0 := by
                apply Finset.sum_eq_zero; intro t' _
                by_cases htt : t' = t
                · subst htt; simp [ht0]
                · have : p ∉ extra t' := by
                    simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and]
                    intro h; apply htt; apply Fin.ext; omega
                  simp [this]
              rw [h1, h2]
          have hpw : Set.PairwiseDisjoint (T1 : Set (Fin q)) extra := by
            intro t₁ _ t₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [extra, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            apply hne; apply Fin.ext; omega
          rw [heq, Finset.card_biUnion hpw]
          calc
            T1.sum (fun t => (extra t).card) = T1.sum (fun _ => 3) :=
              Finset.sum_congr rfl (fun t _ => hextra_card t)
            _ = 3 * (q - T0.card) := by rw [Finset.sum_const, hT1_card, smul_eq_mul, mul_comm]
        by_cases hS0_small : S0.card ≤ q
        · refine ⟨S0, Finset.filter_subset _ _, hS0_small, ?_⟩
          omega
        · have hq_le : q ≤ S0.card := by omega
          obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hq_le
          refine ⟨S, hS_sub.trans (Finset.filter_subset _ _), le_of_eq hS_card, ?_⟩
          have hmiss_diff : missed S ≤ missed S0 + 3 * (S0.card - q) := by
            let M_S := Finset.univ.filter (fun v : Fin (3 * q) => ∀ s ∈ S, v ∉ s)
            let M_S0 := Finset.univ.filter (fun v : Fin (3 * q) => ∀ s ∈ S0, v ∉ s)
            have hsub : M_S ⊆ M_S0 ∪ (S0 \ S).biUnion id := by
              intro v hv
              simp only [M_S, M_S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_biUnion, Finset.mem_sdiff, id_eq] at hv ⊢
              by_cases h : ∀ s ∈ S0, v ∉ s
              · exact Or.inl h
              · push_neg at h
                obtain ⟨s, hs0, hvs⟩ := h
                have hns : s ∉ S := fun hs => hv s hs hvs
                exact Or.inr ⟨s, ⟨hs0, hns⟩, hvs⟩
            have hcard_le : M_S.card ≤ M_S0.card + ((S0 \ S).biUnion id).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hbi : ((S0 \ S).biUnion id).card ≤ 3 * (S0.card - q) := by
              calc
                ((S0 \ S).biUnion id).card ≤ (S0 \ S).sum (fun s => s.card) := Finset.card_biUnion_le
                _ = (S0 \ S).sum (fun _ => 3) := Finset.sum_congr rfl (fun s hs =>
                      hF s (Finset.filter_subset _ _ (Finset.mem_sdiff.mp hs).1))
                _ = 3 * (S0.card - q) := by
                      rw [Finset.sum_const, Finset.card_sdiff_of_subset hS_sub, hS_card, smul_eq_mul, mul_comm]
            dsimp only [M_S, M_S0] at hcard_le
            dsimp only [missed]
            omega
          omega
  · rintro ⟨S, hSF, hScard, hD⟩
    let t0 : Fin q := ⟨0, hq⟩
    let a : Finset (Fin P) → Nat := fun x =>
      if x = Finset.univ then 2 * q - 1
      else if x = guard then 1
      else if x = extra t0 then 1 + (q - S.card)
      else if x ∈ S.image real ∪ Finset.univ.image extra then 1
      else 0
    have ha_univ : a Finset.univ = 2 * q - 1 := by simp [a]
    have ha_guard : a guard = 1 := by simp [a, huniv_ne_guard.symm]
    have ha_extra0 : a (extra t0) = 1 + (q - S.card) := by
      simp [a, hextra_ne_univ t0, hextra_ne_guard t0]
    have ha_extra_ne (t : Fin q) (ht : t ≠ t0) : a (extra t) = 1 := by
      have hne : extra t ≠ extra t0 := fun h => ht (hextra_inj h)
      simp [a, hextra_ne_univ t, hextra_ne_guard t, hne]
    have ha_real (s : Finset (Fin (3 * q))) (hs : s ∈ F) : a (real s) = if s ∈ S then 1 else 0 := by
      have hne1 := hreal_ne_univ s hs
      have hne2 := hreal_ne_guard s hs
      have hne3 := hreal_ne_extra s hs t0
      have hmem : real s ∈ S.image real ∪ Finset.univ.image extra ↔ s ∈ S := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨s', hs', heq⟩ | ⟨t, heq⟩)
          · exact hreal_inj heq ▸ hs'
          · exact False.elim (hreal_ne_extra s hs t heq.symm)
        · intro h; exact Or.inl ⟨s, h, rfl⟩
      simp only [a, hne1, hne2, hne3, ↓reduceIte, hmem]
    have hsum_real : F.sum (fun s => a (real s)) = S.card := by
      calc
        F.sum (fun s => a (real s)) = F.sum (fun s => if s ∈ S then 1 else 0) :=
          Finset.sum_congr rfl (fun s hs => ha_real s hs)
        _ = (F.filter (fun s => s ∈ S)).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ = S.card := by
          congr 1; ext s; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hSF h, h⟩⟩
    have hsum_extra : (Finset.univ : Finset (Fin q)).sum (fun t => a (extra t)) = 2 * q - S.card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0), ha_extra0]
      have hrest : ((Finset.univ : Finset (Fin q)).erase t0).sum (fun t => a (extra t)) = q - 1 := by
        calc
          ((Finset.univ : Finset (Fin q)).erase t0).sum (fun t => a (extra t))
            = ((Finset.univ : Finset (Fin q)).erase t0).sum (fun _ => 1) :=
                Finset.sum_congr rfl (fun t ht => ha_extra_ne t (Finset.mem_erase.mp ht).1)
          _ = q - 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t0),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hrest]; omega
    have ha_tot : types.sum a = 4 * q := by
      rw [hsum_types, hsum_real, hsum_extra, ha_univ, ha_guard]
      omega
    refine ⟨a, ha_tot, ?_⟩
    rw [hvalid_loss a ha_tot]
    let c := fun p : Fin P => types.sum (fun s => if p ∈ s then a s else 0)
    let hit : Fin P → Nat := fun i =>
      F.sum (fun s => if i ∈ real s then a (real s) else 0) +
      (Finset.univ : Finset (Fin q)).sum (fun t => if i ∈ extra t then a (extra t) else 0)
    have hhit_tot : R12.sum hit = 6 * q := by
      rw [hhit_sum a, hsum_real, hsum_extra]
      omega
    have hloss_split : (∑ p : Fin P, distNat (c p) (2 * q)) =
        R12.sum (fun p => distNat (hit p) 1) := by
      rw [← hR12_union, Finset.sum_union hR12_disj]
      have hg0 : guard.sum (fun p => distNat (c p) (2 * q)) = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        dsimp only [c]
        rw [hc_guard a p hp, ha_univ, ha_guard]
        unfold distNat
        split_ifs <;> omega
      rw [hg0, Nat.add_zero]
      apply Finset.sum_congr rfl; intro p hp
      dsimp only [c, hit]
      rw [hc_R12 a p hp, ha_univ]
      unfold distNat
      split_ifs <;> omega
    have hloss_2Z : R12.sum (fun p => distNat (hit p) 1) =
        2 * (R12.filter (fun p => hit p = 0)).card := by
      have hid := dist_one_identity R12 hit
      rw [hR12_card, hhit_tot] at hid
      omega
    have hZ_eq : (R12.filter (fun p => hit p = 0)).card = missed S := by
      rw [← hR1_R2_union, Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hR1_R2_disj)]
      have hZ2_0 : (R2.filter (fun p => hit p = 0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp
        simp only [R2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let t : Fin q := ⟨(p.val - 3 * q) / 3, by omega⟩
        have hmem : p ∈ extra t := by
          simp only [extra, t, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have ha_pos : 0 < a (extra t) := by
          by_cases ht : t = t0
          · rw [ht, ha_extra0]; omega
          · rw [ha_extra_ne t ht]; omega
        have hle : a (extra t) ≤ hit p := by
          have hle2 : a (extra t) ≤ (Finset.univ : Finset (Fin q)).sum
              (fun t' => if p ∈ extra t' then a (extra t') else 0) := by
            have := Finset.single_le_sum (f := fun t' => if p ∈ extra t' then a (extra t') else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
            simpa [hmem] using this
          dsimp only [hit]; omega
        omega
      rw [hZ2_0, Nat.add_zero]
      let emb : Fin (3 * q) → Fin P := fun v => ⟨v.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun v₁ v₂ h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
      have heq : R1.filter (fun p => hit p = 0) =
          (Finset.univ.filter (fun v : Fin (3 * q) => ∀ s ∈ S, v ∉ s)).image emb := by
        ext p
        simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hp, hhit0⟩
          refine ⟨⟨p.val, hp⟩, ?_, Fin.ext rfl⟩
          intro s hs hv
          have hmem : p ∈ real s := by
            simp only [real, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨p.val, hp⟩, hv, rfl⟩
          have ha1 : a (real s) = 1 := by rw [ha_real s (hSF hs)]; simp [hs]
          have hle : 1 ≤ hit p := by
            have hle1 : a (real s) ≤ F.sum (fun s' => if p ∈ real s' then a (real s') else 0) := by
              have := Finset.single_le_sum (f := fun s' => if p ∈ real s' then a (real s') else 0)
                (fun _ _ => Nat.zero_le _) (hSF hs)
              simpa [hmem] using this
            dsimp only [hit]; omega
          omega
        · rintro ⟨v, hv, rfl⟩
          refine ⟨v.isLt, ?_⟩
          dsimp only [hit]
          have h1 : F.sum (fun s => if emb v ∈ real s then a (real s) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro s hs
            by_cases hmem : emb v ∈ real s
            · simp only [real, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              obtain ⟨w, hw, hval⟩ := hmem
              have hwv : w = v := Fin.ext hval
              subst hwv
              have hns : s ∉ S := fun hsS => hv s hsS hw
              rw [ha_real s hs]; simp [hns]
            · simp [hmem]
          have h2 : (Finset.univ : Finset (Fin q)).sum (fun t => if emb v ∈ extra t then a (extra t) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro t _
            have : emb v ∉ extra t := by
              simp only [extra, emb, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            simp [this]
          rw [h1, h2]
      rw [heq, Finset.card_image_of_injective _ hemb_inj]
    rw [hloss_split, hloss_2Z, hZ_eq]
    exact hD

private def blockAux {n P : Nat} (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x})
    (s : Finset (Fin P)) : Finset (W n) :=
  s.image (fun i => (row i).val) ∪ (Finset.univ \ s).image (fun i => insert b (row i).val)

private def typesAux {q P : Nat} (F : Finset (Finset (Fin (3 * q)))) : Finset (Finset (Fin P)) :=
  F.image (fun s => Finset.univ.filter (fun i : Fin P => ∃ v ∈ s, v.val = i.val)) ∪
  Finset.univ.image (fun t : Fin q => Finset.univ.filter (fun i : Fin P =>
    3 * q + 3 * t.val ≤ i.val ∧ i.val < 3 * q + 3 * t.val + 3)) ∪
  {Finset.univ, Finset.univ.filter (fun i : Fin P => 6 * q ≤ i.val)}

private def missedAux {q : Nat} (S : Finset (Finset (Fin (3 * q)))) : Nat :=
  (Finset.univ.filter (fun v : Fin (3 * q) => ∀ s ∈ S, v ∉ s)).card

private theorem main_aux_wrapped (n q : Nat) (b : Fin n) (hq : 0 < q) (P : Nat) (hP : 12 * q ≤ P)
    (row : Fin P ≃ {x : W n // b ∉ x})
    (F : Finset (Finset (Fin (3 * q)))) (hF : ∀ s ∈ F, s.card = 3) :
    (typesAux (P := P) F).card = F.card + q + 2 ∧
    Function.Injective (blockAux b row) ∧
    (∀ s ∈ typesAux (P := P) F, (blockAux b row s).card = P) ∧
    ∀ D : Nat,
      (∃ a : Finset (Fin P) → Nat, (typesAux (P := P) F).sum a = 4 * q ∧
        validAux n D (fun x => (typesAux (P := P) F).sum (fun s => if x ∈ blockAux b row s then a s else 0))) ↔
      ∃ S ⊆ F, S.card ≤ q ∧ D + 2 * missedAux S ≤ 2 * q * P :=
  main_aux n q b hq P hP row F hF

private lemma mem_insert_iff {α : Type} (d : DecidableEq α) (a b : α) (s : Finset α) :
    letI := d; a ∈ insert b s ↔ a = b ∨ a ∈ s := by
  letI := d; exact Finset.mem_insert

private lemma mem_union_iff {α : Type} (d : DecidableEq α) (a : α) (s t : Finset α) :
    letI := d; a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := by
  letI := d; exact Finset.mem_union

private lemma mem_image_iff {α β : Type} (d : DecidableEq β) (f : α → β) (s : Finset α) (b : β) :
    letI := d; b ∈ s.image f ↔ ∃ a ∈ s, f a = b := by
  letI := d; exact Finset.mem_image

private lemma mem_filter_iff {α : Type} (s : Finset α) (P : α → Prop) (d : DecidablePred P) (a : α) :
    letI := d; a ∈ s.filter P ↔ a ∈ s ∧ P a := by
  letI := d; exact Finset.mem_filter

private lemma mem_sdiff_iff {α : Type} (d : DecidableEq α) (a : α) (s t : Finset α) :
    letI := d; a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := by
  letI := d; exact Finset.mem_sdiff

end PEqualNP.Outside.L_meta_60330_aux

theorem PEqualNP.Outside.L_meta_60330 : (∀ n : Nat,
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

  ∀ (q : Nat) (b : Fin n), 0 < q →
    let P := 2^(n-1)
    12*q ≤ P →
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun i : Fin P => (row i).val
      let hi := fun i : Fin P => insert b (lo i)
      let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
      ∀ F : Finset (Finset (Fin (3*q))), (∀ s ∈ F, s.card = 3) →
        let real := fun s : Finset (Fin (3*q)) =>
          Finset.univ.filter (fun i : Fin P => ∃ v ∈ s, v.val = i.val)
        let extra := fun t : Fin q => Finset.univ.filter (fun i : Fin P =>
          3*q+3*t.val ≤ i.val ∧ i.val < 3*q+3*t.val+3)
        let guard := Finset.univ.filter (fun i : Fin P => 6*q ≤ i.val)
        let types : Finset (Finset (Fin P)) := F.image real ∪ Finset.univ.image extra ∪ {Finset.univ, guard}
        let missed := fun S : Finset (Finset (Fin (3*q))) =>
          (Finset.univ.filter (fun v : Fin (3*q) => ∀ s ∈ S, v ∉ s)).card
        types.card = F.card + q + 2 ∧ Function.Injective block ∧
        (∀ s ∈ types, (block s).card = P) ∧
        ∀ D : Nat,
          (∃ a : Finset (Fin P) → Nat, types.sum a = 4*q ∧
            valid D (fun x => types.sum (fun s => if x ∈ block s then a s else 0))) ↔
          ∃ S ⊆ F, S.card ≤ q ∧ D + 2*missed S ≤ 2*q*P) := by
  intro n W bit neg raw need keeps valid q b hq P hP row lo hi block F hF real extra guard types missed
  obtain ⟨h1, h2, h3, h4⟩ := PEqualNP.Outside.L_meta_60330_aux.main_aux_wrapped n q b hq P hP row F hF
  have hhi_eq (i : Fin P) : hi i = insert b (row i).val := by
    ext x; dsimp only [hi, lo]
    rw [PEqualNP.Outside.L_meta_60330_aux.mem_insert_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_insert_iff _]
  have hblock_eq : block = PEqualNP.Outside.L_meta_60330_aux.blockAux b row := by
    funext s; ext x
    dsimp only [block, lo, PEqualNP.Outside.L_meta_60330_aux.blockAux]
    rw [PEqualNP.Outside.L_meta_60330_aux.mem_union_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_union_iff _,
      PEqualNP.Outside.L_meta_60330_aux.mem_image_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_image_iff _,
      PEqualNP.Outside.L_meta_60330_aux.mem_image_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_image_iff _]
    simp only [hhi_eq, PEqualNP.Outside.L_meta_60330_aux.mem_sdiff_iff _, Finset.mem_univ, true_and]
  have htypes_eq : types = PEqualNP.Outside.L_meta_60330_aux.typesAux (P := P) F := by
    ext s
    dsimp only [types, PEqualNP.Outside.L_meta_60330_aux.typesAux]
    rw [PEqualNP.Outside.L_meta_60330_aux.mem_union_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_union_iff _,
      PEqualNP.Outside.L_meta_60330_aux.mem_union_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_union_iff _,
      PEqualNP.Outside.L_meta_60330_aux.mem_image_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_image_iff _,
      PEqualNP.Outside.L_meta_60330_aux.mem_image_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_image_iff _,
      PEqualNP.Outside.L_meta_60330_aux.mem_insert_iff _, PEqualNP.Outside.L_meta_60330_aux.mem_insert_iff _,
      Finset.mem_singleton, Finset.mem_singleton]
    have hre (a : Finset (Fin (3 * q))) :
        real a = @Finset.filter (Fin P) (fun i => ∃ v ∈ a, v.val = i.val) _ Finset.univ := by
      ext i; dsimp only [real]
      rw [PEqualNP.Outside.L_meta_60330_aux.mem_filter_iff _ _ _, PEqualNP.Outside.L_meta_60330_aux.mem_filter_iff _ _ _]
    have hex (t : Fin q) :
        extra t = @Finset.filter (Fin P) (fun i => 3 * q + 3 * t.val ≤ i.val ∧ i.val < 3 * q + 3 * t.val + 3) _ Finset.univ := by
      ext i; dsimp only [extra]
      rw [PEqualNP.Outside.L_meta_60330_aux.mem_filter_iff _ _ _, PEqualNP.Outside.L_meta_60330_aux.mem_filter_iff _ _ _]
    have hgu : guard = @Finset.filter (Fin P) (fun i => 6 * q ≤ i.val) _ Finset.univ := by
      ext i; dsimp only [guard]
      rw [PEqualNP.Outside.L_meta_60330_aux.mem_filter_iff _ _ _, PEqualNP.Outside.L_meta_60330_aux.mem_filter_iff _ _ _]
    simp only [hre, hex, hgu]
  have hmissed_eq : missed = PEqualNP.Outside.L_meta_60330_aux.missedAux := by
    funext S
    dsimp only [missed, PEqualNP.Outside.L_meta_60330_aux.missedAux]
    congr 1; ext v
    rw [PEqualNP.Outside.L_meta_60330_aux.mem_filter_iff _ _ _, PEqualNP.Outside.L_meta_60330_aux.mem_filter_iff _ _ _]
  rw [htypes_eq, hblock_eq, hmissed_eq]
  refine ⟨h1, h2, h3, fun D => ?_⟩
  have h4D := h4 D
  refine Iff.trans ?_ h4D
  constructor
  · rintro ⟨a, ha, hv⟩
    refine ⟨a, ha, ?_⟩
    change PEqualNP.Outside.L_meta_60330_aux.validAux n D _ at hv
    convert hv using 1
    funext x
    apply Finset.sum_congr rfl; intro s _
    congr 1
  · rintro ⟨a, ha, hv⟩
    refine ⟨a, ha, ?_⟩
    change PEqualNP.Outside.L_meta_60330_aux.validAux n D _
    convert hv using 1
    funext x
    apply Finset.sum_congr rfl; intro s _
    congr 1
