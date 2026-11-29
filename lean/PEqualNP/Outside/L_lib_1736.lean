import Mathlib

namespace PEqualNP.Outside.L_lib_1736

open scoped Classical

private def adj {α : Type*} (σ : Equiv.Perm α) (P : Finset α) (x y : α) : Prop :=
  (y ∈ P ∧ σ x = y) ∨ (x ∈ P ∧ σ y = x)

private noncomputable def comp {α : Type*} [Fintype α] (σ : Equiv.Perm α)
    (P : Finset α) (x : α) : Finset α :=
  Finset.univ.filter (fun y => Relation.ReflTransGen (adj σ P) x y)

private noncomputable def parts {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (P : Finset α) : Finset (Finset α) :=
  Finset.univ.image (comp σ P)

private def serves {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (k : ℕ) (P : Finset α) : Prop :=
  ∀ (U : Finset α) (π ρ : Equiv.Perm α), U.card = k →
    (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
    U.image (fun i => π i) ∩ P = U.image (fun i => ρ i) ∩ P →
    U.image (fun i => π i) = U.image (fun i => ρ i)

section Core
variable {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} {P : Finset α}

private theorem iterate_invariant (σ : Equiv.Perm α) {R : α → Prop}
    (h : ∀ x, R x → R (σ x)) (x : α) (hx : R x) (j : ℕ) : R ((σ^[j]) x) := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact h _ ih

private theorem perm_cases (σ π : Equiv.Perm α)
    (ht : ∀ x y, ∃ j : ℕ, (σ^[j]) x = y)
    (hg : ∀ i, π i = i ∨ π i = σ i) : π = Equiv.refl α ∨ π = σ := by
  by_cases h : ∀ i, π i = i
  · exact Or.inl (Equiv.ext h)
  push Not at h
  obtain ⟨x, hx⟩ := h
  right
  have step (y : α) (hy : π y ≠ y) : π (σ y) ≠ σ y := by
    have hy' := (hg y).resolve_left hy
    intro he
    exact hy (hy'.trans (π.injective (hy'.trans he.symm)).symm)
  apply Equiv.ext
  intro y
  obtain ⟨j, rfl⟩ := ht x y
  exact (hg _).resolve_left (iterate_invariant σ step x hx j)

private theorem mem_comp {x y : α} : y ∈ comp σ P x ↔ Relation.ReflTransGen (adj σ P) x y := by
  simp [comp]

private theorem comp_self (x : α) : x ∈ comp σ P x := mem_comp.mpr .refl

private theorem comp_mem_parts (x : α) : comp σ P x ∈ parts σ P :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

private theorem comp_eq {x y : α} (h : y ∈ comp σ P x) : comp σ P y = comp σ P x := by
  have hxy := mem_comp.mp h
  have hyx : Relation.ReflTransGen (adj σ P) y x := by
    letI : Std.Symm (adj σ P) := ⟨fun _ _ h => h.symm⟩
    exact Std.Symm.symm _ _ hxy
  ext z
  simp only [mem_comp]
  exact ⟨hxy.trans, hyx.trans⟩

private theorem parts_positive {B : Finset α} (hB : B ∈ parts σ P) : 0 < B.card := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
  exact Finset.card_pos.mpr ⟨x, comp_self x⟩

-- The partition bookkeeping follows partsOf_biUnion and partsOf_disjoint in
-- lean/PEqualNP/Outside/L_lib_966.lean at 9525bb0fd9fee2b8f530de8a95580ab0bcb3a250,
-- adapted from equivalence closure to the symmetric observed-edge relation.
private theorem parts_union : (parts σ P).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨comp σ P x, comp_mem_parts x, comp_self x⟩

private theorem parts_card_union (F : Finset (Finset α)) (hF : F ⊆ parts σ P) :
    (F.biUnion id).card = F.sum Finset.card := by
  apply Finset.card_biUnion
  intro B hB C hC hne
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hF hB)
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hF hC)
  change Disjoint (comp σ P x) (comp σ P y)
  rw [Finset.disjoint_left]
  intro z hz hz'
  exact hne ((comp_eq hz).symm.trans (comp_eq hz'))

private theorem read_iff (U : Finset α) :
    U ∩ P = U.image (fun i => σ i) ∩ P ↔ ∀ x, σ x ∈ P → (x ∈ U ↔ σ x ∈ U) := by
  have hm (x : α) : σ x ∈ U.image (fun i => σ i) ↔ x ∈ U := by
    simp [Finset.mem_image, σ.injective.eq_iff]
  constructor
  · intro h x hx
    have hh := Finset.ext_iff.mp h (σ x)
    simpa [Finset.mem_inter, hx, hm] using hh.symm
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := σ.surjective x
    simp only [Finset.mem_inter, hm]
    exact ⟨fun H => ⟨(h y H.2).mpr H.1, H.2⟩, fun H => ⟨(h y H.2).mp H.1, H.2⟩⟩

private theorem invariant_card {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (ht : ∀ x y, ∃ j : ℕ, (σ^[j]) x = y) (hk : 0 < k) (hkn : k < n)
    (U : Finset (Fin n)) (hU : U.card = k) : U ≠ U.image (fun i => σ i) := by
  intro he
  have step (x : Fin n) (hx : x ∈ U) : σ x ∈ U := by
    rw [he]
    exact Finset.mem_image_of_mem _ hx
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < U.card by rwa [hU])
  have hu : U = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    obtain ⟨j, rfl⟩ := ht x y
    exact iterate_invariant σ step x hx j
  simp [hu] at hU
  omega

private theorem read_union (U : Finset α) :
    U ∩ P = U.image (fun i => σ i) ∩ P ↔ ∃ F ⊆ parts σ P, F.biUnion id = U := by
  constructor
  · intro h
    have hs := (read_iff U).mp h
    have closed {x y : α} (hxy : Relation.ReflTransGen (adj σ P) x y) : x ∈ U ↔ y ∈ U := by
      induction hxy with
      | refl => rfl
      | @tail y z hxy hyz ih =>
        apply ih.trans
        rcases hyz with ⟨hz, rfl⟩ | ⟨hy, he⟩
        · exact hs _ hz
        · simpa only [he] using (hs z (he.symm ▸ hy)).symm
    refine ⟨U.image (comp σ P), Finset.image_subset_image (Finset.subset_univ _), ?_⟩
    ext y
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨B, ⟨x, hx, rfl⟩, hy⟩
      exact (closed (mem_comp.mp hy)).mp hx
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, comp_self y⟩
  · rintro ⟨F, hF, rfl⟩
    apply (read_iff _).mpr
    intro x hx
    have he : comp σ P (σ x) = comp σ P x :=
      comp_eq (mem_comp.mpr (Relation.ReflTransGen.single (Or.inl ⟨hx, rfl⟩)))
    have mem_iff (z : α) : z ∈ F.biUnion id ↔ comp σ P z ∈ F := by
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨B, hB, hz⟩
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hF hB)
        rwa [comp_eq hz]
      · intro hz
        exact ⟨_, hz, comp_self z⟩
    rw [mem_iff, mem_iff, he]

private theorem serves_iff {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (ht : ∀ x y, ∃ j : ℕ, (σ^[j]) x = y) (hk : 0 < k) (hkn : k < n)
    (P : Finset (Fin n)) :
    serves σ k P ↔ ¬ ∃ F ⊆ parts σ P, F.sum Finset.card = k := by
  have hid (U : Finset (Fin n)) : U.image (fun i => Equiv.refl (Fin n) i) = U := by simp
  constructor
  · intro hs
    rintro ⟨F, hF, hc⟩
    let U := F.biUnion id
    have hu : U.card = k := (parts_card_union F hF).trans hc
    have hr := (read_union U).mpr ⟨F, hF, rfl⟩
    apply invariant_card ht hk hkn U hu
    simpa only [hid] using hs U (Equiv.refl _) σ hu (fun _ => Or.inl rfl)
      (fun _ => Or.inr rfl) (by simpa only [hid] using hr)
  · intro hn U π ρ hu hπ hρ he
    have diff (hr : U ∩ P = U.image (fun i => σ i) ∩ P) : False := by
      obtain ⟨F, hF, h⟩ := (read_union U).mp hr
      exact hn ⟨F, hF, (parts_card_union F hF).symm.trans (h ▸ hu)⟩
    rcases perm_cases σ π ht hπ with hp | hp <;> rcases perm_cases σ ρ ht hρ with hr | hr <;>
      subst π <;> subst ρ
    · rfl
    · exact (diff (by simpa only [hid] using he)).elim
    · exact (diff (by simpa only [hid] using he.symm)).elim
    · rfl

private theorem parts_sum {n : ℕ} {σ : Equiv.Perm (Fin n)} {P : Finset (Fin n)} :
    (parts σ P).sum Finset.card = n := by
  rw [← parts_card_union _ (Finset.Subset.refl _), parts_union, Finset.card_univ,
    Fintype.card_fin]

-- The first omitted vertex along the backward orbit is constant on every component.
private theorem parts_count {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ht : ∀ x y, ∃ j : ℕ, (σ^[j]) x = y) (P : Finset (Fin n)) :
    n - P.card ≤ (parts σ P).card := by
  let Q : Finset (Fin n) := Finset.univ \ P
  have hQ : Q.card = n - P.card := by
    simp [Q, Finset.card_sdiff]
  by_cases h : Q.Nonempty
  · obtain ⟨q, hq⟩ := h
    have hq' : q ∉ P := (Finset.mem_sdiff.mp hq).2
    have exits (x : Fin n) : ∃ j : ℕ, (σ.symm^[j]) x ∉ P := by
      obtain ⟨j, hj⟩ := ht q x
      have hinv : Function.LeftInverse σ.symm σ := σ.left_inv
      exact ⟨j, by rw [← hj, hinv.iterate j q]; exact hq'⟩
    let d (x : Fin n) := Nat.find (exits x)
    let root (x : Fin n) := (σ.symm^[d x]) x
    have d0 (x : Fin n) (hx : x ∉ P) : d x = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' (exits x) hx)
    have root_step (x : Fin n) (hx : σ x ∈ P) : root (σ x) = root x := by
      have hit (i : ℕ) : (σ.symm^[i.succ]) (σ x) = (σ.symm^[i]) x := by
        rw [Function.iterate_succ_apply, σ.symm_apply_apply]
      have hle : d (σ x) ≤ (d x).succ :=
        Nat.find_min' (exits (σ x)) (by rw [hit]; exact Nat.find_spec (exits x))
      have hd : d (σ x) = (d x).succ := by
        cases he : d (σ x) with
        | zero =>
          have hh : (σ.symm^[d (σ x)]) (σ x) ∉ P := Nat.find_spec (exits (σ x))
          exact (hh (by simpa [he] using hx)).elim
        | succ i =>
          have hh : (σ.symm^[d (σ x)]) (σ x) ∉ P := Nat.find_spec (exits (σ x))
          rw [he, hit] at hh
          have hi : d x ≤ i := Nat.find_min' (exits x) hh
          omega
      change (σ.symm^[d (σ x)]) (σ x) = (σ.symm^[d x]) x
      rw [hd, hit]
    have root_eq {x y : Fin n} (hxy : Relation.ReflTransGen (adj σ P) x y) :
        root x = root y := by
      induction hxy with
      | refl => rfl
      | @tail y z _ he ih =>
        apply ih.trans
        rcases he with ⟨hz, rfl⟩ | ⟨hy, he⟩
        · exact (root_step _ hz).symm
        · simpa only [he] using (root_step z (he.symm ▸ hy))
    have root_id {x : Fin n} (hx : x ∈ Q) : root x = x := by
      change (σ.symm^[d x]) x = x
      rw [d0 x (Finset.mem_sdiff.mp hx).2]
      rfl
    have hi : Set.InjOn (comp σ P) Q := by
      intro x hx y hy he
      have hxy : y ∈ comp σ P x := he ▸ comp_self (σ := σ) (P := P) y
      simpa only [root_id hx, root_id hy] using root_eq (mem_comp.mp hxy)
    rw [← hQ, ← Finset.card_image_of_injOn hi]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ Q))
  · have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [← hQ, he, Finset.card_empty]
    exact Nat.zero_le _

end Core

private def FullSubsetSums {α : Type*} (w : α → ℕ) (A : Finset α) : Prop :=
  ∀ t : ℕ, t ≤ A.sum w → ∃ F : Finset α, F ⊆ A ∧ F.sum w = t

private theorem fullSubsetSums_insert {α : Type*} [DecidableEq α] {w : α → ℕ}
    {A : Finset α} {a : α} (ha : a ∉ A) (hA : FullSubsetSums w A)
    (ha' : w a ≤ A.sum w + 1) : FullSubsetSums w (insert a A) := by
  intro t ht
  by_cases hts : t ≤ A.sum w
  · obtain ⟨F, hFA, hFt⟩ := hA t hts
    refine ⟨F, ?_, hFt⟩
    intro x hx
    exact Finset.mem_insert_of_mem (hFA hx)
  · have ht' : t ≤ w a + A.sum w := by simpa only [Finset.sum_insert ha] using ht
    obtain ⟨F, hFA, hFt⟩ := hA (t - w a) (by omega)
    refine ⟨insert a F, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hFA hx)
    · have haF : a ∉ F := fun hx => ha (hFA hx)
      rw [Finset.sum_insert haF, hFt]
      omega

/-- A gap below the total bounds the number of parts and determines the equality cases. -/
theorem subsetSumGap {α : Type*} (S : Finset α) (w : α → ℕ) {n k : ℕ}
    (hw : ∀ x ∈ S, 0 < w x) (hs : S.sum w = n) (hkn : k < n)
    (hgap : ¬ ∃ F : Finset α, F ⊆ S ∧ F.sum w = k) :
    2 * S.card ≤ n ∧
      (2 * S.card = n →
        ((∀ x ∈ S, w x = 2) ∧ k % 2 = 1) ∨
          (2 * k = n ∧ ∃ x ∈ S, w x = S.card + 1 ∧
            ∀ y ∈ S, y ≠ x → w y = 1)) := by
  classical
  let C := S.powerset.filter (FullSubsetSums w)
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), ?_⟩⟩
    intro t ht
    have ht0 : t ≤ 0 := by simpa only [Finset.sum_empty] using ht
    exact ⟨∅, Finset.empty_subset _, by rw [Finset.sum_empty]; omega⟩
  obtain ⟨A, hAC, hmax⟩ := Finset.exists_max_image C Finset.card hC
  obtain ⟨hAS₀, hA⟩ := Finset.mem_filter.mp
    (show A ∈ S.powerset.filter (FullSubsetSums w) from hAC)
  have hAS : A ⊆ S := Finset.mem_powerset.mp hAS₀
  let s := A.sum w
  let R := S \ A
  let b := R.card
  have hsum : R.sum w + s = n := (Finset.sum_sdiff hAS).trans hs
  have hcard : b + A.card = S.card := Finset.card_sdiff_add_card_eq_card hAS
  have hsk : s < k := by
    by_contra! h
    obtain ⟨F, hFA, hFt⟩ := hA k h
    exact hgap ⟨F, hFA.trans hAS, hFt⟩
  have hb : 1 ≤ b := by
    by_contra! h
    have h0 : b = 0 := by omega
    have hR : R = ∅ := Finset.card_eq_zero.mp h0
    have hRsum : R.sum w = 0 := by rw [hR, Finset.sum_empty]
    omega
  have hbig : ∀ x ∈ R, s + 2 ≤ w x := by
    intro x hx
    obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp (show x ∈ S \ A from hx)
    by_contra! h
    have hsub : insert x A ⊆ S := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxS
      · exact hAS hy
    have hi : insert x A ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hsub,
        fullSubsetSums_insert hxA hA (show w x ≤ s + 1 by omega)⟩
    have hle := hmax _ hi
    rw [Finset.card_insert_of_notMem hxA] at hle
    omega
  have hone : ∀ x ∈ A, (1 : ℕ) ≤ w x := fun x hx => hw x (hAS hx)
  have hj : A.card ≤ s := calc
    A.card = A.sum (fun _ => 1) := by simp
    _ ≤ s := Finset.sum_le_sum hone
  have hconst : R.sum (fun _ => s + 2) = b * (s + 2) :=
    Finset.sum_const_nat (fun _ _ => rfl)
  have hrlow : b * s + 2 * b ≤ R.sum w := by
    have h : R.sum (fun _ => s + 2) ≤ R.sum w := Finset.sum_le_sum hbig
    rwa [hconst, Nat.mul_add, Nat.mul_comm b 2] at h
  have hslow : s ≤ b * s := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right s hb
  refine ⟨by omega, ?_⟩
  intro heq
  have hsb : b * s = s := by omega
  have hj' : A.card = s := by omega
  have hr' : R.sum w = b * s + 2 * b := by omega
  have hRexact : ∀ x ∈ R, w x = s + 2 := by
    have hsum' : R.sum (fun _ => s + 2) = R.sum w := by
      rw [hconst, hr', Nat.mul_add, Nat.mul_comm b 2]
    intro x hx
    exact ((Finset.sum_eq_sum_iff_of_le hbig).mp hsum' x hx).symm
  by_cases hs0 : s = 0
  · left
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (hj'.trans hs0)
    have hw2 : ∀ x ∈ S, w x = 2 := by
      intro x hx
      have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hx, by simp [hA0]⟩
      simpa [hs0] using hRexact x hxR
    refine ⟨hw2, ?_⟩
    by_contra! h
    have hsize : k / 2 ≤ S.card := by omega
    obtain ⟨F, hFS, hFcard⟩ := Finset.exists_subset_card_eq hsize
    have hFsum : F.sum w = F.card * 2 := Finset.sum_const_nat (fun x hx => hw2 x (hFS hx))
    exact hgap ⟨F, hFS, by omega⟩
  · right
    have hb1 : b = 1 := by
      by_contra hne
      have h2 : 2 ≤ b := by omega
      have hmul := Nat.mul_le_mul_right s h2
      omega
    have hn' : n = 2 * s + 2 := by
      rw [hb1, Nat.one_mul] at hr'
      omega
    have hsk' : s < n - k := by
      by_contra! h
      obtain ⟨F, hFA, hFt⟩ := hA (n - k) h
      have hFS : F ⊆ S := hFA.trans hAS
      have hc : (S \ F).sum w + F.sum w = n := (Finset.sum_sdiff hFS).trans hs
      exact hgap ⟨S \ F, Finset.sdiff_subset, by omega⟩
    refine ⟨by omega, ?_⟩
    obtain ⟨x, hR⟩ := Finset.card_eq_one.mp (show R.card = 1 from hb1)
    have hxR : x ∈ R := by simp [hR]
    have hxS : x ∈ S := (Finset.mem_sdiff.mp (show x ∈ S \ A from hxR)).1
    have hxW : w x = s + 2 := hRexact x hxR
    refine ⟨x, hxS, by omega, ?_⟩
    have hAones : ∀ y ∈ A, w y = 1 := by
      have hsum' : A.sum (fun _ => 1) = A.sum w := by simpa using hj'
      intro y hy
      exact ((Finset.sum_eq_sum_iff_of_le hone).mp hsum' y hy).symm
    intro y hyS hyne
    apply hAones y
    by_contra hyA
    have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hyS, hyA⟩
    rw [hR] at hyR
    exact hyne (Finset.mem_singleton.mp hyR)

/-- Each equality pattern rules out a subset of the specified weight. -/
theorem subsetSumGap_of_pattern {α : Type*} (S : Finset α) (w : α → ℕ) {n k : ℕ}
    (heq : 2 * S.card = n)
    (hpat : ((∀ x ∈ S, w x = 2) ∧ k % 2 = 1) ∨
      (2 * k = n ∧ ∃ x ∈ S, w x = S.card + 1 ∧
        ∀ y ∈ S, y ≠ x → w y = 1)) :
    ¬ ∃ F : Finset α, F ⊆ S ∧ F.sum w = k := by
  classical
  rintro ⟨F, hFS, hsum⟩
  rcases hpat with ⟨hw2, hkodd⟩ | ⟨hk, x, hxS, hxW, hones⟩
  · have hFsum : F.sum w = F.card * 2 := Finset.sum_const_nat (fun x hx => hw2 x (hFS hx))
    omega
  · by_cases hxF : x ∈ F
    · have hxle : w x ≤ F.sum w := Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) hxF
      omega
    · have hne : ∀ y ∈ F, y ≠ x := fun y hy h => hxF (h ▸ hy)
      have hFe : F ⊆ S.erase x := by
        intro y hy
        exact Finset.mem_erase.mpr ⟨hne y hy, hFS hy⟩
      have hFc : F.card ≤ S.card - 1 := by
        simpa only [Finset.card_erase_of_mem hxS] using Finset.card_le_card hFe
      have hxpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
      have hFsum : F.sum w = F.card * 1 :=
        Finset.sum_const_nat (fun y hy => hones y (hFS hy) (hne y hy))
      omega

private theorem construction_coordinates {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ x y, ∃ j : ℕ, (σ^[j]) x = y) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n,
      (e.symm (σ (e i))).val = (i.val + 1) % n := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  have hnf (x : Fin n) : σ x ≠ x := by
    intro hx
    have hne : ∃ y : Fin n, x ≠ y := by
      by_cases h0 : x.val = 0
      · exact ⟨⟨1, by omega⟩, fun hh => by
          have h := congrArg Fin.val hh
          change x.val = 1 at h
          omega⟩
      · exact ⟨z, fun hh => h0 (congrArg Fin.val hh)⟩
    obtain ⟨y, hy⟩ := hne
    obtain ⟨j, hj⟩ := hσ x y
    rw [← Equiv.Perm.coe_pow, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx] at hj
    exact hy hj
  have hc : Equiv.Perm.IsCycle σ := by
    refine ⟨z, hnf z, ?_⟩
    intro y _
    obtain ⟨j, hj⟩ := hσ z y
    refine ⟨(j : ℤ), ?_⟩
    simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hj
  have hs : σ.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, hnf]
  have ho : orderOf σ = n := by simpa [hs] using hc.orderOf
  let f : Fin n → Fin n := fun i => (σ ^ i.val) z
  have hle (a b : Fin n) (hab : a.val ≤ b.val) (heq : f a = f b) : a = b := by
    have hb : b.val = a.val + (b.val - a.val) := by omega
    change (σ ^ a.val) z = (σ ^ b.val) z at heq
    conv at heq => rhs; rw [hb, pow_add, Equiv.Perm.mul_apply]
    have hfix : (σ ^ (b.val - a.val)) z = z :=
      ((σ ^ a.val).injective heq).symm
    have hd : n ∣ b.val - a.val := by
      simpa only [ho] using
        orderOf_dvd_of_pow_eq_one ((hc.pow_eq_one_iff' (hnf z)).2 hfix)
    have hbl := b.isLt
    have hz : b.val - a.val = 0 := by
      by_contra h
      have h' : n ≤ b.val - a.val := Nat.le_of_dvd (by omega) hd
      omega
    exact Fin.ext (by omega)
  have hf : Function.Injective f := by
    intro a b h
    rcases le_total a.val b.val with hab | hba
    · exact hle a b hab h
    · exact (hle b a hba h.symm).symm
  let e : Fin n ≃ Fin n := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨e, fun i => ?_⟩
  have hn0 : 0 < n := by omega
  have hi := i.isLt
  have hpow : σ ^ n = 1 := by simpa only [ho] using pow_orderOf_eq_one σ
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩
  have hj : σ (e i) = e j := by
    change σ ((σ ^ i.val) z) = (σ ^ ((i.val + 1) % n)) z
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases h : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
    · have he : i.val + 1 = n := by omega
      rw [he, Nat.mod_self, hpow, pow_zero]
  rw [hj, e.symm_apply_apply]

private theorem construction_comp_mem {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {P : Finset (Fin n)} {x y : Fin n} :
    y ∈ comp σ P x ↔ Relation.ReflTransGen (adj σ P) x y := by
  classical
  simp [comp]

private theorem construction_reverse {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {P : Finset (Fin n)} {x y : Fin n}
    (h : Relation.ReflTransGen (adj σ P) x y) :
    Relation.ReflTransGen (adj σ P) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single (r := adj σ P) (Or.symm hstep)).trans ih

private theorem construction_keep {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {P : Finset (Fin n)} {Q : Fin n → Prop}
    (hstep : ∀ ⦃x y⦄, adj σ P x y → Q x → Q y)
    {x y : Fin n} (h : Relation.ReflTransGen (adj σ P) x y) (hx : Q x) : Q y := by
  induction h with
  | refl => exact hx
  | tail _ hxy ih => exact hstep hxy ih

private theorem construction_step {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {e : Fin n ≃ Fin n}
    (he : ∀ i : Fin n, (e.symm (σ (e i))).val = (i.val + 1) % n)
    {x y : Fin n} (hy : 0 < (e.symm y).val) :
    σ x = y ↔ (e.symm x).val + 1 = (e.symm y).val := by
  have hx := (e.symm x).isLt
  have hmod : (e.symm (σ x)).val = ((e.symm x).val + 1) % n := by
    simpa only [Equiv.apply_symm_apply] using he (e.symm x)
  constructor
  · intro h
    rw [h] at hmod
    by_cases hlt : (e.symm x).val + 1 < n
    · simpa only [Nat.mod_eq_of_lt hlt] using hmod.symm
    · have hn : (e.symm x).val + 1 = n := by omega
      rw [hn, Nat.mod_self] at hmod
      omega
  · intro h
    apply e.symm.injective
    apply Fin.ext
    rw [hmod, h, Nat.mod_eq_of_lt (e.symm y).isLt]

private theorem construction_pairs {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ x y, ∃ j : ℕ, (σ^[j]) x = y) :
    ∃ P : Finset (Fin n), 2 * P.card = n ∧ ∀ B ∈ parts σ P, B.card = 2 := by
  classical
  obtain ⟨e, he⟩ := construction_coordinates hn σ hσ
  let m := n / 2
  have hm : 2 * m = n := by dsimp [m]; omega
  let rank : Fin n → ℕ := fun x => (e.symm x).val
  have hrank (x : Fin n) : rank x < n := (e.symm x).isLt
  let lo : Fin m → Fin n := fun i => e ⟨2 * i.val, by have := i.isLt; omega⟩
  let hi : Fin m ↪ Fin n := ⟨fun i => e ⟨2 * i.val + 1, by have := i.isLt; omega⟩, by
    intro i j hij
    have h := congrArg Fin.val (e.injective hij)
    change 2 * i.val + 1 = 2 * j.val + 1 at h
    exact Fin.ext (by omega)⟩
  have hlo (i : Fin m) : rank (lo i) = 2 * i.val := by simp [rank, lo]
  have hhi (i : Fin m) : rank (hi i) = 2 * i.val + 1 := by
    change (e.symm (e ⟨2 * i.val + 1, by have := i.isLt; omega⟩)).val = 2 * i.val + 1
    simp
  let P := (Finset.univ : Finset (Fin m)).map hi
  have hcard : P.card = m := by simp [P]
  have hP {y : Fin n} (hy : y ∈ P) : ∃ i : Fin m, hi i = y := by
    obtain ⟨i, _, h⟩ := Finset.mem_map.mp hy
    exact ⟨i, h⟩
  have hedge (i : Fin m) : adj σ P (lo i) (hi i) := by
    left
    refine ⟨Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    apply (construction_step he (show 0 < rank (hi i) by rw [hhi]; omega)).2
    change rank (lo i) + 1 = rank (hi i)
    rw [hlo, hhi]
  have hfwd {x y : Fin n} (hy : y ∈ P) (hxy : σ x = y) : rank x / 2 = rank y / 2 := by
    obtain ⟨i, rfl⟩ := hP hy
    have h := (construction_step he (show 0 < rank (hi i) by rw [hhi]; omega)).1 hxy
    change rank x + 1 = rank (hi i) at h
    rw [hhi] at h ⊢
    omega
  have hkeep {x y : Fin n} (hxy : adj σ P x y) : rank x / 2 = rank y / 2 := by
    rcases hxy with ⟨hy, hxy⟩ | ⟨hx, hyx⟩
    · exact hfwd hy hxy
    · exact (hfwd hx hyx).symm
  have hrank_inj : Function.Injective rank := fun _ _ h => e.symm.injective (Fin.ext h)
  refine ⟨P, by rw [hcard, hm], ?_⟩
  intro B hB
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
  let i : Fin m := ⟨rank x / 2, by have := hrank x; omega⟩
  have hpair (y : Fin n) (hy : rank y / 2 = i.val) : y = lo i ∨ y = hi i := by
    by_cases h : rank y = 2 * i.val
    · left; exact hrank_inj (h.trans (hlo i).symm)
    · right; apply hrank_inj; rw [hhi]; omega
  have hx : x = lo i ∨ x = hi i := hpair x rfl
  have hreach {y : Fin n} (hy : y = lo i ∨ y = hi i) :
      Relation.ReflTransGen (adj σ P) x y := by
    rcases hx with h | h
    · rcases hy with h' | h'
      · exact (show x = y from h.trans h'.symm) ▸ .refl
      · simpa only [h, h'] using Relation.ReflTransGen.single (hedge i)
    · rcases hy with h' | h'
      · have he' : adj σ P (hi i) (lo i) := (hedge i).symm
        simpa only [h, h'] using Relation.ReflTransGen.single he'
      · exact (show x = y from h.trans h'.symm) ▸ .refl
  have hcomp : comp σ P x = {lo i, hi i} := by
    ext y
    rw [construction_comp_mem, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hy => hpair y ?_, hreach⟩
    exact construction_keep (Q := fun w => rank w / 2 = i.val)
      (fun {_ _} h hw => (hkeep h).symm.trans hw) hy rfl
  rw [hcomp, Finset.card_pair]
  intro h
  have hh := congrArg rank h
  rw [hlo, hhi] at hh
  omega

private theorem construction_run {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ x y, ∃ j : ℕ, (σ^[j]) x = y) :
    ∃ P : Finset (Fin n), 2 * P.card = n ∧
      ∃ B ∈ parts σ P, B.card = P.card + 1 ∧
        ∀ C ∈ parts σ P, C ≠ B → C.card = 1 := by
  classical
  obtain ⟨e, he⟩ := construction_coordinates hn σ hσ
  let m := n / 2
  have hm : 2 * m = n := by dsimp [m]; omega
  let rank : Fin n → ℕ := fun x => (e.symm x).val
  let pos (j : ℕ) (hj : j ≤ m) : Fin n := e ⟨j, by omega⟩
  have hpos (j : ℕ) (hj : j ≤ m) : rank (pos j hj) = j := by simp [rank, pos]
  have hrank_inj : Function.Injective rank := fun _ _ h => e.symm.injective (Fin.ext h)
  let obs : Fin m ↪ Fin n := ⟨fun i => pos (i.val + 1) (by have := i.isLt; omega), by
    intro i j hij
    have h := congrArg rank hij
    dsimp only at h
    simp only [hpos] at h
    exact Fin.ext (by omega)⟩
  let P := (Finset.univ : Finset (Fin m)).map obs
  let block : Fin (m + 1) ↪ Fin n := ⟨fun i => pos i.val (by have := i.isLt; omega), by
    intro i j hij
    have h := congrArg rank hij
    dsimp only at h
    simp only [hpos] at h
    exact Fin.ext h⟩
  let B := (Finset.univ : Finset (Fin (m + 1))).map block
  have hcard : P.card = m := by simp [P]
  have hBmem (x : Fin n) : x ∈ B ↔ rank x ≤ m := by
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
      change pos i.val (by have := i.isLt; omega) = x at hi
      rw [← hi]
      simp only [hpos]
      have := i.isLt
      omega
    · intro hx
      refine Finset.mem_map.mpr ⟨⟨rank x, by omega⟩, Finset.mem_univ _, ?_⟩
      apply hrank_inj
      exact hpos (rank x) hx
  have hPmem (x : Fin n) : x ∈ P ↔ 0 < rank x ∧ rank x ≤ m := by
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
      change pos (i.val + 1) (by have := i.isLt; omega) = x at hi
      rw [← hi]
      simp only [hpos]
      have := i.isLt
      omega
    · rintro ⟨hx, hx'⟩
      refine Finset.mem_map.mpr ⟨⟨rank x - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply hrank_inj
      change rank (pos (rank x - 1 + 1) (by omega)) = rank x
      simp only [hpos]
      omega
  have hfwd {x y : Fin n} (hy : y ∈ P) (hxy : σ x = y) : rank x ≤ m ∧ rank y ≤ m := by
    obtain ⟨hy0, hym⟩ := (hPmem y).mp hy
    have h : rank x + 1 = rank y := (construction_step he hy0).mp hxy
    omega
  have hinside {x y : Fin n} (hxy : adj σ P x y) : rank x ≤ m ∧ rank y ≤ m := by
    rcases hxy with ⟨hy, hxy⟩ | ⟨hx, hyx⟩
    · exact hfwd hy hxy
    · exact (hfwd hx hyx).symm
  let z := pos 0 (Nat.zero_le _)
  have hz : rank z ≤ m := by
    change rank (pos 0 (Nat.zero_le m)) ≤ m
    simpa only [hpos] using Nat.zero_le m
  have hreach (j : ℕ) (hj : j ≤ m) : Relation.ReflTransGen (adj σ P) z (pos j hj) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      have hj' : j ≤ m := by omega
      have ha : 0 < rank (pos (j + 1) hj) := by simp only [hpos]; omega
      have hb : pos (j + 1) hj ∈ P := (hPmem _).2 ⟨ha, by simpa only [hpos] using hj⟩
      refine (ih hj').tail (Or.inl ⟨hb, ?_⟩)
      · apply (construction_step he ha).2
        change rank (pos j hj') + 1 = rank (pos (j + 1) hj)
        simp only [hpos]
  have hfrom {x : Fin n} (hx : rank x ≤ m) : Relation.ReflTransGen (adj σ P) z x := by
    have h := hreach (rank x) hx
    have hh : pos (rank x) hx = x := hrank_inj (hpos (rank x) hx)
    rwa [hh] at h
  have hcomp {x : Fin n} (hx : rank x ≤ m) : comp σ P x = B := by
    ext y
    rw [construction_comp_mem, hBmem]
    exact ⟨fun h => construction_keep (Q := fun z => rank z ≤ m)
      (fun {_ _} h _ => (hinside h).2) h hx,
      fun hy => (construction_reverse (hfrom hx)).trans (hfrom hy)⟩
  refine ⟨P, by rw [hcard, hm], B, ?_, by simp [B, hcard], ?_⟩
  · exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hcomp hz⟩
  · intro C hC hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    have hx : ¬ rank x ≤ m := fun h => hne (hcomp h)
    have hs : comp σ P x = {x} := by
      ext y
      rw [construction_comp_mem, Finset.mem_singleton]
      refine ⟨fun h => construction_keep (Q := fun w => w = x) ?_ h rfl, ?_⟩
      · rintro a b hab rfl
        exact (hx (hinside hab).1).elim
      · rintro rfl
        exact .refl
    rw [hs, Finset.card_singleton]


open scoped Classical

private theorem classify {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    (ht : ∀ x y, ∃ j : ℕ, (σ^[j]) x = y) (hk : 0 < k) (hkn : k < n) :
    (∀ P, (serves σ k P ↔ ¬ ∃ F ⊆ parts σ P, F.sum Finset.card = k) ∧
      (serves σ k P → n ≤ 2 * P.card)) ∧
    (∀ P, 2 * P.card = n →
      (serves σ k P ↔ ((∀ B ∈ parts σ P, B.card = 2) ∧ k % 2 = 1) ∨
        (2 * k = n ∧ ∃ B ∈ parts σ P, B.card = P.card + 1 ∧
          ∀ C ∈ parts σ P, C ≠ B → C.card = 1))) ∧
    (n % 2 = 0 → ((∃ P, 2 * P.card = n ∧ serves σ k P) ↔ k % 2 = 1 ∨ 2 * k = n)) := by
  have bound (P : Finset (Fin n)) (hs : serves σ k P) :=
    subsetSumGap (parts σ P) Finset.card (fun _ => parts_positive) parts_sum hkn
      ((serves_iff ht hk hkn P).mp hs)
  have classify_half (P : Finset (Fin n)) (hP : 2 * P.card = n) :
      serves σ k P ↔ ((∀ B ∈ parts σ P, B.card = 2) ∧ k % 2 = 1) ∨
        (2 * k = n ∧ ∃ B ∈ parts σ P, B.card = P.card + 1 ∧
          ∀ C ∈ parts σ P, C ≠ B → C.card = 1) := by
    constructor
    · intro hs
      have h := bound P hs
      have hl := parts_count σ ht P
      have he : (parts σ P).card = P.card := by omega
      simpa only [he] using h.2 (by omega)
    · intro h
      have hs : (parts σ P).sum Finset.card = n := parts_sum
      have he : (parts σ P).card = P.card := by
        rcases h with ⟨h2, _⟩ | ⟨_, B, hB, hBc, h1⟩
        · have hc : (parts σ P).sum Finset.card = (parts σ P).card * 2 :=
            Finset.sum_const_nat h2
          omega
        · have hBc' : 0 < (parts σ P).card := Finset.card_pos.mpr ⟨B, hB⟩
          have hc : ((parts σ P).erase B).sum Finset.card = ((parts σ P).erase B).card * 1 :=
            Finset.sum_const_nat (fun C hC => h1 C (Finset.mem_erase.mp hC).2 (Finset.mem_erase.mp hC).1)
          have ht' := Finset.sum_erase_add (parts σ P) Finset.card hB
          rw [hc, Finset.card_erase_of_mem hB, hs, hBc] at ht'
          omega
      apply (serves_iff ht hk hkn P).mpr
      exact subsetSumGap_of_pattern _ _ (show 2 * (parts σ P).card = n by rwa [he])
        (by simpa only [he] using h)
  refine ⟨?_, classify_half, ?_⟩
  · intro P
    refine ⟨serves_iff ht hk hkn P, fun h => ?_⟩
    have h1 := (bound P h).1
    have h2 := parts_count σ ht P
    omega
  · intro heven
    constructor
    · rintro ⟨P, hP, hS⟩
      rcases (classify_half P hP).mp hS with h | h
      · exact Or.inl h.2
      · exact Or.inr h.1
    · rintro (h | h)
      · obtain ⟨P, hP, hpair⟩ := construction_pairs (by omega) heven σ ht
        exact ⟨P, hP, (classify_half P hP).mpr (Or.inl ⟨hpair, h⟩)⟩
      · obtain ⟨P, hP, hrun⟩ := construction_run (by omega) heven σ ht
        exact ⟨P, hP, (classify_half P hP).mpr (Or.inr ⟨h, hrun⟩)⟩

end PEqualNP.Outside.L_lib_1736

theorem PEqualNP.Outside.L_lib_1736 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n k : Nat) (σ : Equiv.Perm (Fin n)), 0 < k → k < n →
    (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
    let RowSet := Finset (Fin n)
    let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
    let image := fun (U : RowSet) (π : Equiv.Perm (Fin n)) => U.image (fun i => π i)
    let serves := fun (P : RowSet) => ∀ U π ρ, U.card = k → good π → good ρ →
      image U π ∩ P = image U ρ ∩ P → image U π = image U ρ
    let parts := fun (P : RowSet) =>
      let adj := fun x y : Fin n => (y ∈ P ∧ σ x = y) ∨ (x ∈ P ∧ σ y = x)
      (Finset.univ : RowSet).image (fun x =>
        Finset.univ.filter (fun y => Relation.ReflTransGen adj x y))
    (∀ P : RowSet, (serves P ↔ ¬ ∃ F : Finset RowSet, F ⊆ parts P ∧
        F.sum (fun B => B.card) = k) ∧ (serves P → n ≤ 2*P.card)) ∧
    (∀ P : RowSet, 2*P.card = n →
      (serves P ↔ ((∀ B ∈ parts P, B.card = 2) ∧ k % 2 = 1) ∨
        (2*k = n ∧ ∃ B ∈ parts P, B.card = P.card+1 ∧
          ∀ C ∈ parts P, C ≠ B → C.card = 1))) ∧
    (n % 2 = 0 → ((∃ P : RowSet, 2*P.card = n ∧ serves P) ↔ k % 2 = 1 ∨ 2*k = n)) := by
  classical
  intro n k σ hk hkn ht
  dsimp only
  have h := L_lib_1736.classify ht hk hkn
  simp only [L_lib_1736.serves, L_lib_1736.parts, L_lib_1736.comp, Finset.ext_iff,
    Finset.subset_iff, Finset.mem_filter, Finset.mem_inter, Finset.mem_image,
    Finset.mem_univ, true_and] at h ⊢
  delta L_lib_1736.adj at h
  exact h
