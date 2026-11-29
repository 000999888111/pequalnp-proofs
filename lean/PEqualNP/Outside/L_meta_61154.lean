import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61154_aux

def ld {m h : Nat} (w : Fin m → Fin h → Nat) (S : Finset (Fin m)) : Fin h → Nat :=
  fun j => ∑ i ∈ S, w i j

theorem ld_split {m h : Nat} (w : Fin m → Fin h → Nat) [DecidableEq (Fin m)]
    (S A : Finset (Fin m)) : ld w (S ∩ A) + ld w (S \ A) = ld w S := by
  funext j
  simp only [ld, Pi.add_apply]
  exact Finset.sum_inter_add_sum_sdiff S A _

theorem ld_mono {m h : Nat} (w : Fin m → Fin h → Nat) {T S : Finset (Fin m)} (hTS : T ⊆ S) :
    ∀ j, ld w T j ≤ ld w S j := fun _ => Finset.sum_le_sum_of_subset hTS

theorem ld_drop {m h : Nat} (w : Fin m → Fin h → Nat) {T S : Finset (Fin m)} (hTS : T ⊆ S)
    (hz : ∀ i ∈ S, i ∉ T → w i = 0) : ld w T = ld w S := by
  funext k
  exact Finset.sum_subset hTS (fun i hi hn => by rw [hz i hi hn]; rfl)

theorem ld_eq_of_sub {m h : Nat} (w : Fin m → Fin h → Nat) {T S : Finset (Fin m)} (hTS : T ⊆ S)
    (hpos : ∀ i ∈ S, w i ≠ 0) (he : ld w T = ld w S) : T = S := by
  by_contra hne
  obtain ⟨i, hiS, hiT⟩ : ∃ i ∈ S, i ∉ T := by
    by_contra hc
    push_neg at hc
    exact hne (Finset.Subset.antisymm hTS (fun i hi => hc i hi))
  obtain ⟨k, hk⟩ : ∃ k, w i k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hpos i hiS (funext hc)
  have h1 := Finset.sum_lt_sum_of_subset (f := fun i => w i k) hTS hiS hiT (Nat.pos_of_ne_zero hk)
    (fun _ _ _ => Nat.zero_le _)
  have h2 := congrFun he k
  simp only [ld] at h2
  omega

theorem subL {α : Type} [DecidableEq α] {T X Y A : Finset α} (hT : T ⊆ X ∩ A ∪ Y \ A) :
    T ∩ A ⊆ X ∩ A := by
  intro a ha
  rw [Finset.mem_inter] at ha
  have := hT ha.1
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at this ⊢
  tauto

theorem subR {α : Type} [DecidableEq α] {T X Y A : Finset α} (hT : T ⊆ X ∩ A ∪ Y \ A) :
    T \ A ⊆ Y \ A := by
  intro a ha
  rw [Finset.mem_sdiff] at ha
  have := hT ha.1
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at this ⊢
  tauto

theorem split_eq {α : Type} [DecidableEq α] (T A : Finset α) : T ∩ A ∪ T \ A = T := by
  ext a
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem self_sub {α : Type} [DecidableEq α] (T A : Finset α) : T ⊆ T ∩ A ∩ A ∪ (T \ A) \ A := by
  intro a ha
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

theorem nat1{a1 a2 vi r vj b : Nat} (h1 : a1 ≤ vi) (h2 : a2 ≤ r) (h3 : a1 + a2 = b)
    (h4 : vj + r = b) : vj ≤ vi := by omega

theorem nat2 {a1 a2 vi r b : Nat} (h1 : a1 ≤ vi) (h2 : a2 ≤ r) (h3 : a1 + a2 = b)
    (h4 : vi + r = b) : a1 = vi ∧ a2 = r := by omega

theorem fiber {m h : Nat} (w : Fin m → Fin h → Nat) [inst : ∀ P : Prop, Decidable P]
    (b u : Fin h → Nat) (A x y : Finset (Fin m)) :
    (((x ∩ A ∪ y \ A).powerset.filter (fun S => ld w S = b)).filter
        (fun S => ld w (S ∩ A) = u)).card
      = ((x ∩ A).powerset.filter (fun T => ld w T = u)).card *
        ((y \ A).powerset.filter (fun T => u + ld w T = b)).card := by
  rw [← Finset.card_product]
  symm
  apply Finset.card_nbij' (fun p => p.1 ∪ p.2) (fun S => (S ∩ A, S \ A))
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_powerset] at hp ⊢
    obtain ⟨⟨hp1, hu⟩, ⟨hp2, hb⟩⟩ := hp
    have h1 : ∀ a ∈ p.1, a ∈ A := fun a ha => (Finset.mem_inter.1 (hp1 ha)).2
    have h2 : ∀ a ∈ p.2, a ∉ A := fun a ha => (Finset.mem_sdiff.1 (hp2 ha)).2
    have e1 : (p.1 ∪ p.2) ∩ A = p.1 := by
      ext a
      have := h1 a
      have := h2 a
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    have e2 : (p.1 ∪ p.2) \ A = p.2 := by
      ext a
      have := h1 a
      have := h2 a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    refine ⟨⟨Finset.union_subset_union hp1 hp2, ?_⟩, ?_⟩
    · rw [← ld_split w (p.1 ∪ p.2) A, e1, e2, hu, hb]
    · rw [e1, hu]
  · intro S hS
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_powerset] at hS ⊢
    obtain ⟨⟨hS1, hb⟩, hu⟩ := hS
    refine ⟨⟨?_, hu⟩, ⟨?_, ?_⟩⟩
    · intro a ha
      rw [Finset.mem_inter] at ha
      have := hS1 ha.1
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at this ⊢
      tauto
    · intro a ha
      rw [Finset.mem_sdiff] at ha
      have := hS1 ha.1
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at this ⊢
      tauto
    · rw [← hu, ld_split, hb]
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_powerset] at hp
    obtain ⟨⟨hp1, _⟩, ⟨hp2, _⟩⟩ := hp
    have h1 : ∀ a ∈ p.1, a ∈ A := fun a ha => (Finset.mem_inter.1 (hp1 ha)).2
    have h2 : ∀ a ∈ p.2, a ∉ A := fun a ha => (Finset.mem_sdiff.1 (hp2 ha)).2
    apply Prod.ext
    · ext a
      have := h1 a
      have := h2 a
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    · ext a
      have := h1 a
      have := h2 a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
  · intro S _
    exact split_eq S A

theorem main {m h : Nat} (w : Fin m → Fin h → Nat) (b : Fin h → Nat) (A : Finset (Fin m))
    [inst : ∀ P : Prop, Decidable P] :
  let M := Finset (Fin m)
  let load := fun (S : M) (j : Fin h) => ∑ i ∈ S, w i j
  let good := fun S => load S = b
  let H := (((Finset.univ : M).powerset).filter good).image (fun S => load (S ∩ A))
  let Q := H.card
  let N := fun (x y : M) => (((x ∩ A) ∪ (y \ A)).powerset.filter good).card
  (∃ L R : M → Fin Q → Nat, ∀ x y, N x y = ∑ j, L x j * R y j) ∧
  (∃ left right : Fin Q ↪ M,
    (Matrix.of (fun i j : Fin Q => (N (left i) (right j) : Int))).det = 1) ∧
  ∀ s : Nat, (∃ U V : Fin s → M → Prop, ∀ x y,
    0 < N x y ↔ ∃ j, U j x ∧ V j y) ↔ Q ≤ s := by
  intro M load good H Q N
  have hN : ∀ x y, N x y
      = (((x ∩ A) ∪ (y \ A)).powerset.filter (fun S => ld w S = b)).card := fun _ _ => rfl
  have hH : ∀ u, u ∈ H ↔ ∃ S : Finset (Fin m), ld w S = b ∧ ld w (S ∩ A) = u := by
    intro u
    show u ∈ (((Finset.univ : Finset (Finset (Fin m)))).filter (fun S => ld w S = b)).image
      (fun S => ld w (S ∩ A)) ↔ _
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  let e := H.equivFin
  let v : Fin Q → (Fin h → Nat) := fun j => (e.symm j).1
  have hv : ∀ j, v j ∈ H := fun j => (e.symm j).2
  have hvinj : ∀ i j, v i = v j → i = j := fun i j hij => e.symm.injective (Subtype.ext hij)
  let L : M → Fin Q → Nat := fun x j => ((x ∩ A).powerset.filter (fun T => ld w T = v j)).card
  let R : M → Fin Q → Nat := fun y j =>
    ((y \ A).powerset.filter (fun T => v j + ld w T = b)).card
  have hfac : ∀ x y, N x y = ∑ j, L x j * R y j := by
    intro x y
    rw [hN, Finset.card_eq_sum_card_fiberwise (f := fun S => ld w (S ∩ A)) (t := H)]
    · rw [← Finset.sum_coe_sort H, ← e.symm.sum_comp]
      apply Fintype.sum_congr
      intro j
      exact fiber w b (v j) A x y
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      rw [Finset.mem_coe]
      exact (hH _).2 ⟨S, hS.2, rfl⟩
  have hex : ∀ j, ∃ S : M, ld w S = b ∧ ld w (S ∩ A) = v j ∧ ∀ i ∈ S, w i ≠ 0 := by
    intro j
    obtain ⟨S, hS, hSA⟩ := (hH _).1 (hv j)
    refine ⟨S.filter (fun i => w i ≠ 0), ?_, ?_, ?_⟩
    · rw [← hS]
      apply ld_drop w (Finset.filter_subset _ _)
      intro i hi hn
      by_contra hne
      exact hn (Finset.mem_filter.2 ⟨hi, hne⟩)
    · rw [← hSA]
      apply ld_drop w (Finset.inter_subset_inter_right (Finset.filter_subset _ _))
      intro i hi hn
      by_contra hne
      exact hn (Finset.mem_inter.2
        ⟨Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hi).1, hne⟩, (Finset.mem_inter.1 hi).2⟩)
    · intro i hi
      exact (Finset.mem_filter.1 hi).2
  choose S hSb hSA hSpos using hex
  have hr : ∀ j, v j + ld w (S j \ A) = b := by
    intro j
    rw [← hSA j, ld_split, hSb j]
  have hkey : ∀ i j, 0 < N (S i ∩ A) (S j \ A) → ∀ k, v j k ≤ v i k := by
    intro i j hpos k
    rw [hN] at hpos
    obtain ⟨T, hT⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    have h1 := ld_mono w ((subL hT.1).trans Finset.inter_subset_left) k
    have h2 := ld_mono w ((subR hT.1).trans Finset.sdiff_subset) k
    have h3 := congrFun (ld_split w T A) k
    have h4 := congrFun (hr j) k
    have h5 := congrFun (hSA i) k
    rw [hT.2] at h3
    simp only [Pi.add_apply] at h3 h4
    rw [h5] at h1
    exact nat1 h1 h2 h3 h4
  have hdiag : ∀ i, N (S i ∩ A) (S i \ A) = 1 := by
    intro i
    rw [hN, Finset.card_eq_one]
    refine ⟨S i, ?_⟩
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hTsub, hTb⟩
      have s1 := (subL hTsub).trans Finset.inter_subset_left
      have s2 := (subR hTsub).trans Finset.sdiff_subset
      have hle1 := ld_mono w s1
      have hle2 := ld_mono w s2
      have hsum := ld_split w T A
      rw [hTb] at hsum
      have q12 : ∀ k, ld w (T ∩ A) k = ld w (S i ∩ A) k ∧ ld w (T \ A) k = ld w (S i \ A) k := by
        intro k
        have a1 := hle1 k
        have a2 := hle2 k
        have a3 := congrFun hsum k
        have a4 := congrFun (hr i) k
        have a5 := congrFun (hSA i) k
        simp only [Pi.add_apply] at a3 a4
        rw [← a5] at a4
        exact nat2 a1 a2 a3 a4
      have q1 : ld w (T ∩ A) = ld w (S i ∩ A) := funext fun k => (q12 k).1
      have q2 : ld w (T \ A) = ld w (S i \ A) := funext fun k => (q12 k).2
      have r1 := ld_eq_of_sub w s1
        (fun a ha => hSpos i a (Finset.mem_inter.1 ha).1) q1
      have r2 := ld_eq_of_sub w s2
        (fun a ha => hSpos i a (Finset.mem_sdiff.1 ha).1) q2
      rw [← split_eq T A, r1, r2, split_eq]
    · rintro rfl
      exact ⟨self_sub _ _, hSb i⟩
  refine ⟨⟨L, R, hfac⟩, ⟨⟨fun j => S j ∩ A, ?_⟩, ⟨fun j => S j \ A, ?_⟩, ?_⟩, ?_⟩
  · intro i j hij
    apply hvinj
    rw [← hSA i, ← hSA j]
    exact congrArg (ld w) hij
  · intro i j hij
    apply hvinj
    funext k
    have h1 := congrFun (hr i) k
    have h2 := congrFun (hr j) k
    have h3 : ld w (S i \ A) k = ld w (S j \ A) k := by
      rw [show S i \ A = S j \ A from hij]
    simp only [Pi.add_apply] at h1 h2
    rw [h3] at h1
    exact Nat.add_right_cancel (h1.trans h2.symm)
  · rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin Q))]
    · rw [Equiv.Perm.sign_one, one_smul]
      apply Finset.prod_eq_one
      intro i _
      show ((N (S i ∩ A) (S i \ A) : Nat) : Int) = 1
      rw [hdiag]
      rfl
    · intro σ _ hσ
      by_contra hne
      apply hσ
      have hp : ∀ i, 0 < N (S (σ i) ∩ A) (S i \ A) := by
        intro i
        apply Nat.pos_of_ne_zero
        intro hi0
        apply hne
        rw [Finset.prod_eq_zero (Finset.mem_univ i) ?_, smul_zero]
        show ((N (S (σ i) ∩ A) (S i \ A) : Nat) : Int) = 0
        rw [hi0]
        rfl
      have hle : ∀ i k, v i k ≤ v (σ i) k := fun i k => hkey (σ i) i (hp i) k
      have ht : ∀ i, ∑ k, v i k ≤ ∑ k, v (σ i) k := fun i =>
        Finset.sum_le_sum (fun k _ => hle i k)
      have hsum : ∑ i, ∑ k, v i k = ∑ i, ∑ k, v (σ i) k :=
        (Equiv.sum_comp σ (fun i => ∑ k, v i k)).symm
      have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ => ht i)).1 hsum
      apply Equiv.ext
      intro i
      symm
      apply hvinj
      funext k
      exact (Finset.sum_eq_sum_iff_of_le (fun k _ => hle i k)).1
        (heq i (Finset.mem_univ _)) k (Finset.mem_univ _)
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · intro s
    constructor
    · rintro ⟨U, V, hUV⟩
      have hc : ∀ i : Fin Q, ∃ j, U j (S i ∩ A) ∧ V j (S i \ A) := fun i =>
        (hUV _ _).1 (by rw [hdiag]; exact Nat.one_pos)
      choose f hf using hc
      have hinj : Function.Injective f := by
        intro i i' hii'
        have h1 : 0 < N (S i ∩ A) (S i' \ A) :=
          (hUV _ _).2 ⟨f i, (hf i).1, by rw [hii']; exact (hf i').2⟩
        have h2 : 0 < N (S i' ∩ A) (S i \ A) :=
          (hUV _ _).2 ⟨f i', (hf i').1, by rw [← hii']; exact (hf i).2⟩
        apply hvinj
        funext k
        exact Nat.le_antisymm (hkey _ _ h2 k) (hkey _ _ h1 k)
      simpa using Fintype.card_le_of_injective f hinj
    · intro hQs
      refine ⟨fun j x => ∃ hj : j.val < Q, 0 < L x ⟨j.val, hj⟩,
        fun j y => ∃ hj : j.val < Q, 0 < R y ⟨j.val, hj⟩, ?_⟩
      intro x y
      rw [hfac]
      constructor
      · intro hpos
        by_contra hno
        have hz : ∑ j, L x j * R y j = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rcases Nat.eq_zero_or_pos (L x j) with h0 | h0
          · rw [h0, Nat.zero_mul]
          rcases Nat.eq_zero_or_pos (R y j) with h1 | h1
          · rw [h1, Nat.mul_zero]
          exact absurd ⟨⟨j.val, lt_of_lt_of_le j.2 hQs⟩, ⟨j.2, h0⟩, ⟨j.2, h1⟩⟩ hno
        rw [hz] at hpos
        exact Nat.lt_irrefl 0 hpos
      · rintro ⟨j, ⟨hj, h1⟩, ⟨hj', h2⟩⟩
        exact lt_of_lt_of_le (Nat.mul_pos h1 h2)
          (Finset.single_le_sum (f := fun j => L x j * R y j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (⟨j.val, hj⟩ : Fin Q)))

end PEqualNP.Outside.L_meta_61154_aux

theorem PEqualNP.Outside.L_meta_61154 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m h : Nat) (w : Fin m → Fin h → Nat) (b : Fin h → Nat) (A : Finset (Fin m)),
  let M := Finset (Fin m)
  let load := fun (S : M) (j : Fin h) => ∑ i ∈ S, w i j
  let good := fun S => load S = b
  let H := (((Finset.univ : M).powerset).filter good).image (fun S => load (S ∩ A))
  let Q := H.card
  let N := fun (x y : M) => (((x ∩ A) ∪ (y \ A)).powerset.filter good).card
  (∃ L R : M → Fin Q → Nat, ∀ x y, N x y = ∑ j, L x j * R y j) ∧
  (∃ left right : Fin Q ↪ M,
    (Matrix.of (fun i j : Fin Q => (N (left i) (right j) : Int))).det = 1) ∧
  ∀ s : Nat, (∃ U V : Fin s → M → Prop, ∀ x y,
    0 < N x y ↔ ∃ j, U j x ∧ V j y) ↔ Q ≤ s := by
  exact fun _ _ w b A => PEqualNP.Outside.L_meta_61154_aux.main (inst := Classical.propDecidable) w b A
