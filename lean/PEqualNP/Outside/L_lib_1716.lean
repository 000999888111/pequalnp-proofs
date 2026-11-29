import Mathlib.Combinatorics.Hall.Finite
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1716

private def Good {n : Nat} (E : Fin n → Fin n → Prop) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, E i (π i)

private def Share {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  ∃ i π ρ, Good E π ∧ Good E ρ ∧ π i = x ∧ ρ i = y

private noncomputable def compOf {n : Nat} (E : Fin n → Fin n → Prop) (x : Fin n) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun y => Relation.ReflTransGen (Share E) x y)

private noncomputable def activeOf {n : Nat} (E : Fin n → Fin n → Prop) : Finset (Fin n) :=
  Finset.univ.filter (fun x => 1 < (compOf E x).card)

private noncomputable def partsOf {n : Nat} (E : Fin n → Fin n → Prop) : Finset (Finset (Fin n)) :=
  (activeOf E).image (compOf E)

private def imgOf {n : Nat} (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  U.image (fun i => π i)

private def costOf {n h : Nat} (P : Fin h → Finset (Fin n)) : Nat :=
  ∑ j, (P j).card

private def worksOf {n h : Nat} (E : Fin n → Fin n → Prop) (P : Fin h → Finset (Fin n)) : Prop :=
  ∀ U π ρ, Good E π → Good E ρ → imgOf U π ≠ imgOf U ρ →
    2 ≤ (Finset.univ.filter (fun j =>
      ((imgOf U π) ∩ P j).card % 2 ≠ ((imgOf U ρ) ∩ P j).card % 2)).card

private def slotsOf {n h : Nat} (P : Fin h → Finset (Fin n)) (B : Finset (Fin n)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => (P j ∩ B).Nonempty)

private def hitsOf {n h : Nat} (P : Fin h → Finset (Fin n)) (x : Fin n) : Finset (Fin h) :=
  Finset.univ.filter (fun j => x ∈ P j)

private def Viable {n : Nat} (E : Fin n → Fin n → Prop) (i y : Fin n) : Prop :=
  ∃ π, Good E π ∧ π i = y

private def rowsOf {n : Nat} (π₀ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => π₀ i ∈ B)

private lemma share_symm {n : Nat} {E : Fin n → Fin n → Prop} {x y : Fin n}
    (h : Share E x y) : Share E y x := by
  rcases h with ⟨i, π, ρ, hπ, hρ, hx, hy⟩
  exact ⟨i, ρ, π, hρ, hπ, hy, hx⟩

private lemma rtg_share_symm {n : Nat} {E : Fin n → Fin n → Prop} {x y : Fin n}
    (h : Relation.ReflTransGen (Share E) x y) : Relation.ReflTransGen (Share E) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (share_symm hab) ih

private lemma mem_compOf {n : Nat} {E : Fin n → Fin n → Prop} {x y : Fin n} :
    y ∈ compOf E x ↔ Relation.ReflTransGen (Share E) x y := by
  classical
  simp [compOf]

private lemma self_mem_compOf {n : Nat} {E : Fin n → Fin n → Prop} (x : Fin n) :
    x ∈ compOf E x :=
  mem_compOf.mpr Relation.ReflTransGen.refl

private lemma compOf_eq_of_mem {n : Nat} {E : Fin n → Fin n → Prop} {x y : Fin n}
    (h : y ∈ compOf E x) : compOf E x = compOf E y := by
  ext z
  simp only [mem_compOf]
  constructor
  · intro hxz
    exact (rtg_share_symm (mem_compOf.mp h)).trans hxz
  · intro hyz
    exact (mem_compOf.mp h).trans hyz

private lemma compOf_eq_of_mem_part {n : Nat} {E : Fin n → Fin n → Prop}
    {B : Finset (Fin n)} {x : Fin n} (hB : B ∈ partsOf E) (hx : x ∈ B) :
    B = compOf E x := by
  rcases Finset.mem_image.mp hB with ⟨a, _, rfl⟩
  exact compOf_eq_of_mem hx

private lemma mem_active_of_mem_part {n : Nat} {E : Fin n → Fin n → Prop}
    {B : Finset (Fin n)} {x : Fin n} (hB : B ∈ partsOf E) (hx : x ∈ B) :
    x ∈ activeOf E := by
  classical
  rcases Finset.mem_image.mp hB with ⟨a, ha, rfl⟩
  have hcard : (compOf E a).card = (compOf E x).card := congrArg Finset.card (compOf_eq_of_mem hx)
  simp only [activeOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  omega

private lemma card_ge_two_of_mem_parts {n : Nat} {E : Fin n → Fin n → Prop}
    {B : Finset (Fin n)} (hB : B ∈ partsOf E) : 2 ≤ B.card := by
  classical
  rcases Finset.mem_image.mp hB with ⟨a, ha, rfl⟩
  simp only [activeOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  omega

private lemma partsOf_pairwiseDisjoint {n : Nat} {E : Fin n → Fin n → Prop} :
    Set.PairwiseDisjoint (partsOf E : Set (Finset (Fin n))) id := by
  intro B₁ hB₁ B₂ hB₂ hne
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h1 := compOf_eq_of_mem_part hB₁ hx₁
  have h2 := compOf_eq_of_mem_part hB₂ hx₂
  exact hne (h1.trans h2.symm)

private lemma biUnion_partsOf {n : Nat} {E : Fin n → Fin n → Prop} :
    (partsOf E).biUnion id = activeOf E := by
  ext x
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨B, hB, hx⟩
    exact mem_active_of_mem_part hB hx
  · intro hx
    exact ⟨compOf E x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, self_mem_compOf x⟩

private lemma sum_card_partsOf {n : Nat} {E : Fin n → Fin n → Prop} :
    ∑ B ∈ partsOf E, B.card = (activeOf E).card := by
  have h := Finset.card_biUnion (s := partsOf E) (t := id) (by
    intro B₁ hB₁ B₂ hB₂ hne
    exact partsOf_pairwiseDisjoint hB₁ hB₂ hne)
  rw [biUnion_partsOf] at h
  exact h.symm

private lemma good_mem_comp_iff {n : Nat} {E : Fin n → Fin n → Prop}
    {π ρ : Equiv.Perm (Fin n)} (hπ : Good E π) (hρ : Good E ρ) (x i : Fin n) :
    π i ∈ compOf E x ↔ ρ i ∈ compOf E x := by
  have hs : Share E (π i) (ρ i) := ⟨i, π, ρ, hπ, hρ, rfl, rfl⟩
  simp only [mem_compOf]
  constructor
  · intro h
    exact h.tail hs
  · intro h
    exact h.tail (share_symm hs)

private lemma good_mem_part_iff {n : Nat} {E : Fin n → Fin n → Prop}
    {π ρ : Equiv.Perm (Fin n)} (hπ : Good E π) (hρ : Good E ρ)
    {B : Finset (Fin n)} (hB : B ∈ partsOf E) (i : Fin n) :
    π i ∈ B ↔ ρ i ∈ B := by
  rcases Finset.mem_image.mp hB with ⟨x, _, rfl⟩
  exact good_mem_comp_iff hπ hρ x i

private lemma card_img_inter_comp {n : Nat} {E : Fin n → Fin n → Prop}
    {π ρ : Equiv.Perm (Fin n)} (hπ : Good E π) (hρ : Good E ρ)
    (U : Finset (Fin n)) (x : Fin n) :
    (imgOf U π ∩ compOf E x).card = (imgOf U ρ ∩ compOf E x).card := by
  classical
  have h1 : imgOf U π ∩ compOf E x = (U.filter (fun i => π i ∈ compOf E x)).image π := by
    ext y
    simp only [imgOf, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hy⟩
      exact ⟨i, ⟨hi, hy⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hy⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hy⟩
  have h2 : imgOf U ρ ∩ compOf E x = (U.filter (fun i => ρ i ∈ compOf E x)).image ρ := by
    ext y
    simp only [imgOf, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hy⟩
      exact ⟨i, ⟨hi, hy⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hy⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hy⟩
  rw [h1, h2, Finset.card_image_of_injective _ π.injective, Finset.card_image_of_injective _ ρ.injective]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => good_mem_comp_iff hπ hρ x i)

private lemma symmDiff_img_subset_active {n : Nat} {E : Fin n → Fin n → Prop}
    {π ρ : Equiv.Perm (Fin n)} (hπ : Good E π) (hρ : Good E ρ) (U : Finset (Fin n)) :
    symmDiff (imgOf U π) (imgOf U ρ) ⊆ activeOf E := by
  classical
  intro y hy
  simp only [Finset.mem_symmDiff] at hy
  simp only [activeOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · rcases Finset.mem_image.mp hy1 with ⟨i, hi, rfl⟩
    have hne : π i ≠ ρ i := by
      intro heq
      exact hy2 (Finset.mem_image.mpr ⟨i, hi, heq.symm⟩)
    have hmem : ρ i ∈ compOf E (π i) :=
      mem_compOf.mpr (Relation.ReflTransGen.single ⟨i, π, ρ, hπ, hρ, rfl, rfl⟩)
    have hsub : ({π i, ρ i} : Finset (Fin n)) ⊆ compOf E (π i) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact self_mem_compOf _
      · exact hmem
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    omega
  · rcases Finset.mem_image.mp hy1 with ⟨i, hi, rfl⟩
    have hne : ρ i ≠ π i := by
      intro heq
      exact hy2 (Finset.mem_image.mpr ⟨i, hi, heq.symm⟩)
    have hmem : π i ∈ compOf E (ρ i) :=
      mem_compOf.mpr (Relation.ReflTransGen.single ⟨i, ρ, π, hρ, hπ, rfl, rfl⟩)
    have hsub : ({ρ i, π i} : Finset (Fin n)) ⊆ compOf E (ρ i) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact self_mem_compOf _
      · exact hmem
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    omega

private lemma card_symmDiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext x
    simp [Finset.mem_symmDiff]
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  rw [h1, Finset.card_union_of_disjoint hd]
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at hb
  omega

private lemma parity_inter_ne_iff {α : Type*} [DecidableEq α] (A B S : Finset α) :
    (A ∩ S).card % 2 ≠ (B ∩ S).card % 2 ↔ (symmDiff A B ∩ S).card % 2 = 1 := by
  have hsd : symmDiff A B ∩ S = symmDiff (A ∩ S) (B ∩ S) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  rw [hsd]
  have hc := card_symmDiff_eq (A ∩ S) (B ∩ S)
  omega

private lemma even_card_symmDiff_inter_part {n : Nat} {E : Fin n → Fin n → Prop}
    {π ρ : Equiv.Perm (Fin n)} (hπ : Good E π) (hρ : Good E ρ)
    (U : Finset (Fin n)) {B : Finset (Fin n)} (hB : B ∈ partsOf E) :
    Even ((symmDiff (imgOf U π) (imgOf U ρ) ∩ B).card) := by
  rcases Finset.mem_image.mp hB with ⟨x, _, rfl⟩
  have hsd : symmDiff (imgOf U π) (imgOf U ρ) ∩ compOf E x =
      symmDiff (imgOf U π ∩ compOf E x) (imgOf U ρ ∩ compOf E x) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  rw [hsd]
  have hc := card_symmDiff_eq (imgOf U π ∩ compOf E x) (imgOf U ρ ∩ compOf E x)
  have heq := card_img_inter_comp hπ hρ U x
  rw [Nat.even_iff]
  omega

private lemma strict_hall {n : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {B : Finset (Fin n)} (hB : B ∈ partsOf E)
    {S : Finset (Fin n)} (hSsub : S ⊆ rowsOf π₀ B) (hSne : S.Nonempty) (hSneAll : S ≠ rowsOf π₀ B) :
    open Classical in
    S.card + 1 ≤ (S.biUnion (fun i => Finset.univ.filter (Viable E i))).card := by
  classical
  set T : Finset (Fin n) := S.biUnion (fun i => Finset.univ.filter (Viable E i)) with hTdef
  have himg_sub : S.image π₀ ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π₀, hπ₀, rfl⟩⟩⟩
  have hle : S.card ≤ T.card := by
    calc S.card = (S.image π₀).card := (Finset.card_image_of_injective _ π₀.injective).symm
      _ ≤ T.card := Finset.card_le_card himg_sub
  by_contra hlt
  have hcard_eq : T.card = S.card := by omega
  have hTeq : S.image π₀ = T := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective _ π₀.injective]
    omega
  have hclosed : ∀ x y, Relation.ReflTransGen (Share E) x y → x ∈ T → y ∈ T := by
    intro x y hrtg hx
    induction hrtg with
    | refl => exact hx
    | tail _ hab ih =>
      rcases hab with ⟨i, π, ρ, hπ, hρ, hπi, hρi⟩
      have hSπ_sub : S.image π ⊆ T := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π, hπ, rfl⟩⟩⟩
      have hSπ_eq : S.image π = T := by
        apply Finset.eq_of_subset_of_card_le hSπ_sub
        rw [Finset.card_image_of_injective _ π.injective]
        omega
      have hiS : i ∈ S := by
        have hmem : π i ∈ S.image π := by rw [hSπ_eq, hπi]; exact ih
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
        exact (π.injective hjeq) ▸ hj
      exact Finset.mem_biUnion.mpr ⟨i, hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ρ, hρ, hρi⟩⟩⟩
  rcases hSne with ⟨i₀, hi₀⟩
  have hx₀T : π₀ i₀ ∈ T := himg_sub (Finset.mem_image_of_mem _ hi₀)
  have hx₀B : π₀ i₀ ∈ B := by
    have := hSsub hi₀
    simpa [rowsOf] using this
  have hssub : S ⊂ rowsOf π₀ B := lt_of_le_of_ne hSsub hSneAll
  rcases Finset.exists_of_ssubset hssub with ⟨i₁, hi₁R, hi₁S⟩
  have hx₁B : π₀ i₁ ∈ B := by simpa [rowsOf] using hi₁R
  have hBeq : B = compOf E (π₀ i₀) := compOf_eq_of_mem_part hB hx₀B
  have hrtg : Relation.ReflTransGen (Share E) (π₀ i₀) (π₀ i₁) :=
    mem_compOf.mp (hBeq ▸ hx₁B)
  have hx₁T : π₀ i₁ ∈ T := hclosed _ _ hrtg hx₀T
  rw [← hTeq] at hx₁T
  rcases Finset.mem_image.mp hx₁T with ⟨j, hjS, hjeq⟩
  exact hi₁S ((π₀.injective hjeq) ▸ hjS)

private lemma delete_pair_perm {n : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {B : Finset (Fin n)} (hB : B ∈ partsOf E)
    {r c : Fin n} (hr : r ∈ rowsOf π₀ B) (hc : c ∈ B) :
    ∃ N : Equiv.Perm (Fin n),
      N r = c ∧
      (∀ i, i ∉ rowsOf π₀ B → N i = π₀ i) ∧
      (∀ i, i ∈ rowsOf π₀ B → N i ∈ B) ∧
      (∀ i, i ≠ r → E i (N i)) := by
  classical
  set R' : Finset (Fin n) := (rowsOf π₀ B).erase r with hR'def
  let t : {i // i ∈ R'} → Finset (Fin n) :=
    fun x => (Finset.univ.filter (Viable E x.1)).erase c
  have hhall : ∀ s : Finset {i // i ∈ R'}, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · set S : Finset (Fin n) := s.image Subtype.val with hSdef
      have hSsub : S ⊆ rowsOf π₀ B := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
        exact Finset.mem_of_mem_erase hj
      have hSne : S.Nonempty := hs.image Subtype.val
      have hrNotS : r ∉ S := by
        intro hrS
        rcases Finset.mem_image.mp hrS with ⟨⟨j, hj⟩, _, hjeq⟩
        exact (Finset.mem_erase.mp hj).1 hjeq
      have hSneAll : S ≠ rowsOf π₀ B := by
        intro heq
        exact hrNotS (heq ▸ hr)
      have hsh := strict_hall hπ₀ hB hSsub hSne hSneAll
      have hScard : S.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hbi : s.biUnion t = (S.biUnion (fun i => Finset.univ.filter (Viable E i))).erase c := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and, t, hSdef, Finset.mem_image]
        constructor
        · rintro ⟨⟨i, hi⟩, his, hyc, hvy⟩
          exact ⟨hyc, i, ⟨⟨i, hi⟩, his, rfl⟩, hvy⟩
        · rintro ⟨hyc, i, ⟨⟨j, hj⟩, hjs, rfl⟩, hvy⟩
          exact ⟨⟨j, hj⟩, hjs, hyc, hvy⟩
      rw [hbi]
      have hsh' : S.card + 1 ≤ (S.biUnion (fun i => Finset.univ.filter (Viable E i))).card := by
        convert hsh using 2
      have her := Finset.card_erase_add_one (s := S.biUnion (fun i => Finset.univ.filter (Viable E i))) (a := c)
      by_cases hcm : c ∈ S.biUnion (fun i => Finset.univ.filter (Viable E i))
      · have := her hcm
        omega
      · rw [Finset.erase_eq_of_notMem hcm]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall with ⟨f, hfinj, hfmem⟩
  let g : Fin n → Fin n := fun i =>
    if i = r then c
    else if hi : i ∈ R' then f ⟨i, hi⟩
    else π₀ i
  have hf_in_B : ∀ (x : {i // i ∈ R'}), f x ∈ B ∧ f x ≠ c ∧ E x.1 (f x) := by
    intro x
    have hfx := hfmem x
    simp only [t, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hfx
    rcases hfx with ⟨hneq, π, hπ, hπx⟩
    have hxR : x.1 ∈ rowsOf π₀ B := Finset.mem_of_mem_erase x.2
    have hxB : π₀ x.1 ∈ B := by simpa [rowsOf] using hxR
    have hfxB : f x ∈ B := by
      rw [← hπx]
      exact (good_mem_part_iff hπ₀ hπ hB x.1).mp hxB
    exact ⟨hfxB, hneq, hπx ▸ hπ x.1⟩
  have hginj : Function.Injective g := by
    intro i j hij
    by_cases hir : i = r
    · by_cases hjr : j = r
      · exact hir.trans hjr.symm
      · dsimp only [g] at hij
        rw [if_pos hir, if_neg hjr] at hij
        split_ifs at hij with hjR'
        · exact False.elim ((hf_in_B ⟨j, hjR'⟩).2.1 hij.symm)
        · have hjnotR : j ∉ rowsOf π₀ B := fun h => hjR' (Finset.mem_erase.mpr ⟨hjr, h⟩)
          have : π₀ j ∉ B := by simpa [rowsOf] using hjnotR
          exact False.elim (this (hij ▸ hc))
    · by_cases hjr : j = r
      · dsimp only [g] at hij
        rw [if_neg hir, if_pos hjr] at hij
        split_ifs at hij with hiR'
        · exact False.elim ((hf_in_B ⟨i, hiR'⟩).2.1 hij)
        · have hinotR : i ∉ rowsOf π₀ B := fun h => hiR' (Finset.mem_erase.mpr ⟨hir, h⟩)
          have : π₀ i ∉ B := by simpa [rowsOf] using hinotR
          exact False.elim (this (hij ▸ hc))
      · dsimp only [g] at hij
        rw [if_neg hir, if_neg hjr] at hij
        split_ifs at hij with hiR' hjR' hjR'
        · exact congrArg Subtype.val (hfinj hij)
        · have hjnotR : j ∉ rowsOf π₀ B := fun h => hjR' (Finset.mem_erase.mpr ⟨hjr, h⟩)
          have : π₀ j ∉ B := by simpa [rowsOf] using hjnotR
          exact False.elim (this (hij ▸ (hf_in_B ⟨i, hiR'⟩).1))
        · have hinotR : i ∉ rowsOf π₀ B := fun h => hiR' (Finset.mem_erase.mpr ⟨hir, h⟩)
          have : π₀ i ∉ B := by simpa [rowsOf] using hinotR
          exact False.elim (this (hij ▸ (hf_in_B ⟨j, hjR'⟩).1))
        · exact π₀.injective hij
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_, ?_, ?_, ?_⟩
  · simp [g]
  · intro i hi
    have hir : i ≠ r := fun h => hi (h ▸ hr)
    have hiR' : i ∉ R' := fun h => hi (Finset.mem_of_mem_erase h)
    simp [g, hir, hiR']
  · intro i hi
    by_cases hir : i = r
    · simp [g, hir, hc]
    · have hiR' : i ∈ R' := Finset.mem_erase.mpr ⟨hir, hi⟩
      simp only [Equiv.ofBijective_apply, g, hir, ite_false, dif_pos hiR']
      exact (hf_in_B ⟨i, hiR'⟩).1
  · intro i hir
    by_cases hiR' : i ∈ R'
    · simp only [Equiv.ofBijective_apply, g, hir, ite_false, dif_pos hiR']
      exact (hf_in_B ⟨i, hiR'⟩).2.2
    · simp only [Equiv.ofBijective_apply, g, hir, ite_false, dif_neg hiR']
      exact hπ₀ i

private def Reach {n : Nat} (α : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  ∃ k : Nat, (α ^ k) x = y

private lemma reach_refl {n : Nat} (α : Equiv.Perm (Fin n)) (x : Fin n) : Reach α x x :=
  ⟨0, rfl⟩

private lemma reach_trans {n : Nat} {α : Equiv.Perm (Fin n)} {x y z : Fin n}
    (h1 : Reach α x y) (h2 : Reach α y z) : Reach α x z := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k2 + k1, ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply, hk1, hk2]

private lemma exists_pos_pow_eq {n : Nat} (α : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ k : Nat, 0 < k ∧ (α ^ k) x = x := by
  rcases Finite.exists_ne_map_eq_of_infinite (fun k : Nat => (α ^ k) x) with ⟨a, b, hne, hab⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨b - a, by omega, ?_⟩
  have h1 : b = a + (b - a) := by omega
  rw [h1, pow_add, Equiv.Perm.mul_apply] at hab
  exact ((α ^ a).injective hab).symm

private lemma reach_symm {n : Nat} {α : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : Reach α x y) : Reach α y x := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => exact reach_refl α x
  | succ m ih =>
    have hstep : Reach α ((α ^ (m + 1)) x) ((α ^ m) x) := by
      rcases exists_pos_pow_eq α ((α ^ m) x) with ⟨p, hp, hpeq⟩
      refine ⟨p - 1, ?_⟩
      have h2 : p = (p - 1) + 1 := by omega
      rw [h2, pow_add, pow_one, Equiv.Perm.mul_apply] at hpeq
      have h3 : (α ^ (m + 1)) x = α ((α ^ m) x) := by
        rw [add_comm, pow_add, pow_one, Equiv.Perm.mul_apply]
      rw [h3]
      exact hpeq
    exact reach_trans hstep ih

private lemma reach_step {n : Nat} (α : Equiv.Perm (Fin n)) (x : Fin n) :
    Reach α x (α x) :=
  ⟨1, by simp⟩

private lemma two_col_same_orbit {n : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {B : Finset (Fin n)} (hB : B ∈ partsOf E)
    {u v : Fin n} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    ∃ π ρ : Equiv.Perm (Fin n),
      Good E π ∧ Good E ρ ∧
      (∀ i, i ∉ rowsOf π₀ B → π i = π₀ i) ∧
      (∀ i, i ∉ rowsOf π₀ B → ρ i = π₀ i) ∧
      Reach (π.symm.trans ρ) u v := by
  classical
  set ru : Fin n := π₀.symm u with hru_def
  set rv : Fin n := π₀.symm v with hrv_def
  have hru_mem : ru ∈ rowsOf π₀ B := by simp [rowsOf, hru_def, hu]
  have hrv_mem : rv ∈ rowsOf π₀ B := by simp [rowsOf, hrv_def, hv]
  have hru_ne_rv : ru ≠ rv := fun h => huv (by simpa [hru_def, hrv_def] using congrArg π₀ h)
  have hEruu : E ru u := by
    have := hπ₀ ru
    simpa [hru_def] using this
  have hErvv : E rv v := by
    have := hπ₀ rv
    simpa [hrv_def] using this
  rcases delete_pair_perm hπ₀ hB hru_mem hv with ⟨N₁, hN₁ru, hN₁out, hN₁in, hN₁E⟩
  rcases delete_pair_perm hπ₀ hB hrv_mem hu with ⟨N₂, hN₂rv, hN₂out, hN₂in, hN₂E⟩
  set α : Equiv.Perm (Fin n) := N₁.symm.trans N₂ with hα_def
  have hα_apply : ∀ c, α c = N₂ (N₁.symm c) := fun _ => rfl
  have hα_N₁ : ∀ i, α (N₁ i) = N₂ i := fun i => by simp [hα_def]
  have hN₁_out_B : ∀ i, i ∉ rowsOf π₀ B → N₁ i ∉ B := by
    intro i hi
    rw [hN₁out i hi]
    simpa [rowsOf] using hi
  have hN₁_mem_B_iff : ∀ i, N₁ i ∈ B ↔ i ∈ rowsOf π₀ B := by
    intro i
    constructor
    · intro h
      by_contra hnot
      exact hN₁_out_B i hnot h
    · exact hN₁in i
  have hα_fix_out : ∀ c, c ∉ B → α c = c := by
    intro c hc
    have hnotR : N₁.symm c ∉ rowsOf π₀ B := by
      intro hR
      exact hc (by simpa using hN₁in (N₁.symm c) hR)
    rw [hα_apply, hN₂out _ hnotR, ← hN₁out _ hnotR, Equiv.apply_symm_apply]
  have hα_pres_B : ∀ c, c ∈ B → α c ∈ B := by
    intro c hc
    have hR : N₁.symm c ∈ rowsOf π₀ B := (hN₁_mem_B_iff (N₁.symm c)).mp (by simpa using hc)
    exact hN₂in (N₁.symm c) hR
  have hα_pow_B : ∀ (k : Nat) (c : Fin n), c ∈ B → (α ^ k) c ∈ B := by
    intro k
    induction k with
    | zero => intro c hc; exact hc
    | succ m ih =>
      intro c hc
      rw [add_comm, pow_add, pow_one, Equiv.Perm.mul_apply]
      exact hα_pres_B _ (ih c hc)
  have hreach_in_B : ∀ c d, c ∈ B → Reach α c d → d ∈ B := by
    rintro c d hc ⟨k, rfl⟩
    exact hα_pow_B k c hc
  by_cases huv_reach : Reach α u v
  · set k : Nat := Nat.find huv_reach with hk_def
    have hk_eq : (α ^ k) u = v := Nat.find_spec huv_reach
    have hk_min : ∀ m < k, (α ^ m) u ≠ v := fun m hm => Nat.find_min huv_reach hm
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_eq
      exact huv hk_eq
    have hexK := exists_pos_pow_eq α u
    set K : Nat := Nat.find hexK with hK_def
    have hK_spec := Nat.find_spec hexK
    have hK_pos : 0 < K := hK_spec.1
    have hK_eq : (α ^ K) u = u := hK_spec.2
    have hK_min : ∀ m, 0 < m → m < K → (α ^ m) u ≠ u := by
      intro m hm1 hm2
      have := Nat.find_min hexK hm2
      exact fun heq => this ⟨hm1, heq⟩
    have hk_lt_K : k < K := by
      by_contra hle
      have hge : K ≤ k := not_lt.mp hle
      have hsub : (α ^ (k - K)) u = v := by
        have h1 : k = (k - K) + K := by omega
        rw [h1, pow_add, Equiv.Perm.mul_apply, hK_eq] at hk_eq
        exact hk_eq
      exact hk_min (k - K) (by omega) hsub
    have hpow_inj : ∀ a b, a < K → b < K → (α ^ a) u = (α ^ b) u → a = b := by
      intro a b ha hb hab
      by_contra hne
      wlog hlt : a < b generalizing a b
      · exact this b a hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have h1 : b = a + (b - a) := by omega
      rw [h1, pow_add, Equiv.Perm.mul_apply] at hab
      have h2 : (α ^ (b - a)) u = u := ((α ^ a).injective hab).symm
      exact hK_min (b - a) (by omega) (by omega) h2
    let inA2 : Fin n → Prop := fun c => ∃ m < k, (α ^ m) u = c
    let inA1 : Fin n → Prop := fun c => ∃ m, k ≤ m ∧ m < K ∧ (α ^ m) u = c
    have hA1_disj_A2 : ∀ c, ¬ (inA1 c ∧ inA2 c) := by
      rintro c ⟨⟨m1, hm1a, hm1b, h1⟩, ⟨m2, hm2, h2⟩⟩
      have heq := hpow_inj m1 m2 hm1b (lt_trans hm2 hk_lt_K) (h1.trans h2.symm)
      omega
    have hA1_in_B : ∀ c, inA1 c → c ∈ B := by
      rintro c ⟨m, _, _, rfl⟩
      exact hα_pow_B m u hu
    have hA2_in_B : ∀ c, inA2 c → c ∈ B := by
      rintro c ⟨m, _, rfl⟩
      exact hα_pow_B m u hu
    have hN₁ru_A1 : inA1 (N₁ ru) := ⟨k, le_refl k, hk_lt_K, by rw [hk_eq, hN₁ru]⟩
    have hN₁rv_eq : N₁ rv = (α ^ (K - 1)) u := by
      apply α.injective
      rw [hα_N₁, hN₂rv]
      have h1 : K = 1 + (K - 1) := by omega
      have h2 := hK_eq
      rw [h1, pow_add, pow_one, Equiv.Perm.mul_apply] at h2
      exact h2.symm
    have hN₁rv_A1 : inA1 (N₁ rv) := ⟨K - 1, by omega, by omega, hN₁rv_eq.symm⟩
    have hN₁rv_not_A2 : ¬ inA2 (N₁ rv) := fun h => hA1_disj_A2 _ ⟨hN₁rv_A1, h⟩
    have hN₁ru_not_A2 : ¬ inA2 (N₁ ru) := fun h => hA1_disj_A2 _ ⟨hN₁ru_A1, h⟩
    have hA1_step : ∀ i, i ≠ rv → inA1 (N₁ i) → inA1 (N₂ i) ∧ N₂ i ≠ v := by
      rintro i hirv ⟨m, hm1, hm2, hmeq⟩
      have hm_lt : m < K - 1 := by
        by_contra hge
        have hme : m = K - 1 := by omega
        subst hme
        exact hirv (N₁.injective (hmeq.symm.trans hN₁rv_eq.symm))
      have hN₂eq : N₂ i = (α ^ (m + 1)) u := by
        rw [← hα_N₁, ← hmeq, add_comm, pow_add, pow_one, Equiv.Perm.mul_apply]
      refine ⟨⟨m + 1, by omega, by omega, hN₂eq.symm⟩, ?_⟩
      intro hv_eq
      rw [hN₂eq, ← hk_eq] at hv_eq
      have := hpow_inj (m + 1) k (by omega) hk_lt_K hv_eq
      omega
    have hA2_step : ∀ i, inA2 (N₁ i) → (inA2 (N₂ i) ∧ N₂ i ≠ u) ∨ N₂ i = v := by
      rintro i ⟨m, hm, hmeq⟩
      have hN₂eq : N₂ i = (α ^ (m + 1)) u := by
        rw [← hα_N₁, ← hmeq, add_comm, pow_add, pow_one, Equiv.Perm.mul_apply]
      by_cases hmk : m + 1 < k
      · left
        refine ⟨⟨m + 1, hmk, hN₂eq.symm⟩, ?_⟩
        intro hu_eq
        rw [hN₂eq] at hu_eq
        exact hK_min (m + 1) (by omega) (by omega) hu_eq
      · right
        have hm1 : m + 1 = k := by omega
        rw [hN₂eq, hm1, hk_eq]
    let π_fn : Fin n → Fin n := fun i =>
      if i = rv then v else if inA1 (N₁ i) then N₂ i else N₁ i
    let ρ_fn : Fin n → Fin n := fun i =>
      if i = ru then u else if inA2 (N₁ i) then N₂ i else N₁ i
    have hπ_inj : Function.Injective π_fn := by
      intro i j hij
      by_cases hirv : i = rv <;> by_cases hjrv : j = rv
      · exact hirv.trans hjrv.symm
      · simp only [π_fn, hirv, hjrv, ite_true, ite_false] at hij
        split_ifs at hij with h1
        · exact False.elim ((hA1_step j hjrv h1).2 hij.symm)
        · exact False.elim (h1 (hij ▸ ⟨k, le_refl k, hk_lt_K, hk_eq⟩))
      · simp only [π_fn, hirv, hjrv, ite_true, ite_false] at hij
        split_ifs at hij with h1
        · exact False.elim ((hA1_step i hirv h1).2 hij)
        · exact False.elim (h1 (hij ▸ ⟨k, le_refl k, hk_lt_K, hk_eq⟩))
      · simp only [π_fn, hirv, hjrv, ite_false] at hij
        split_ifs at hij with h1 h2 h2
        · exact N₂.injective hij
        · exact False.elim (h2 (hij ▸ (hA1_step i hirv h1).1))
        · exact False.elim (h1 (hij.symm ▸ (hA1_step j hjrv h2).1))
        · exact N₁.injective hij
    have hρ_inj : Function.Injective ρ_fn := by
      intro i j hij
      by_cases hiru : i = ru <;> by_cases hjru : j = ru
      · exact hiru.trans hjru.symm
      · simp only [ρ_fn, hiru, hjru, ite_true, ite_false] at hij
        split_ifs at hij with h1
        · rcases hA2_step j h1 with ⟨_, hne⟩ | hv_eq
          · exact False.elim (hne hij.symm)
          · exact False.elim (huv (hij.trans hv_eq))
        · exact False.elim (h1 (hij ▸ ⟨0, hk_pos, rfl⟩))
      · simp only [ρ_fn, hiru, hjru, ite_true, ite_false] at hij
        split_ifs at hij with h1
        · rcases hA2_step i h1 with ⟨_, hne⟩ | hv_eq
          · exact False.elim (hne hij)
          · exact False.elim (huv (hij.symm.trans hv_eq))
        · exact False.elim (h1 (hij ▸ ⟨0, hk_pos, rfl⟩))
      · simp only [ρ_fn, hiru, hjru, ite_false] at hij
        split_ifs at hij with h1 h2 h2
        · exact N₂.injective hij
        · rcases hA2_step i h1 with ⟨hA2N₂, _⟩ | hv_eq
          · exact False.elim (h2 (hij ▸ hA2N₂))
          · exact False.elim (hjru (N₁.injective (hij.symm.trans (hv_eq.trans hN₁ru.symm))))
        · rcases hA2_step j h2 with ⟨hA2N₂, _⟩ | hv_eq
          · exact False.elim (h1 (hij.symm ▸ hA2N₂))
          · exact False.elim (hiru (N₁.injective (hij.trans (hv_eq.trans hN₁ru.symm))))
        · exact N₁.injective hij
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective π_fn (Finite.injective_iff_bijective.mp hπ_inj)
    let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective ρ_fn (Finite.injective_iff_bijective.mp hρ_inj)
    refine ⟨π, ρ, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [π, Equiv.ofBijective_apply, π_fn]
      split_ifs with h1 h2
      · subst h1; exact hErvv
      · exact hN₂E i h1
      · have hiru : i ≠ ru := fun h => h2 (h ▸ hN₁ru_A1)
        exact hN₁E i hiru
    · intro i
      simp only [ρ, Equiv.ofBijective_apply, ρ_fn]
      split_ifs with h1 h2
      · subst h1; exact hEruu
      · have hirv : i ≠ rv := fun h => hN₁rv_not_A2 (h ▸ h2)
        exact hN₂E i hirv
      · exact hN₁E i h1
    · intro i hi
      have hirv : i ≠ rv := fun h => hi (h ▸ hrv_mem)
      have hnotA1 : ¬ inA1 (N₁ i) := fun h => hN₁_out_B i hi (hA1_in_B _ h)
      simp only [π, Equiv.ofBijective_apply, π_fn, hirv, hnotA1, ite_false]
      exact hN₁out i hi
    · intro i hi
      have hiru : i ≠ ru := fun h => hi (h ▸ hru_mem)
      have hnotA2 : ¬ inA2 (N₁ i) := fun h => hN₁_out_B i hi (hA2_in_B _ h)
      simp only [ρ, Equiv.ofBijective_apply, ρ_fn, hiru, hnotA2, ite_false]
      exact hN₁out i hi
    · refine ⟨k, ?_⟩
      have hwalk : ∀ m ≤ k, ((π.symm.trans ρ) ^ m) u = (α ^ m) u := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
          rw [pow_succ', Equiv.Perm.mul_apply]
          set c : Fin n := (α ^ m) u
          have hcA2 : inA2 c := ⟨m, by omega, rfl⟩
          have hcnotA1 : ¬ inA1 c := fun h => hA1_disj_A2 c ⟨h, hcA2⟩
          set i : Fin n := N₁.symm c
          have hN₁i : N₁ i = c := Equiv.apply_symm_apply N₁ c
          have hirv : i ≠ rv := fun h => hcnotA1 (hN₁i ▸ h ▸ hN₁rv_A1)
          have hiru : i ≠ ru := fun h => hcnotA1 (hN₁i ▸ h ▸ hN₁ru_A1)
          have hπi : π i = c := by
            simp only [π, Equiv.ofBijective_apply, π_fn, hirv, ite_false, hN₁i, hcnotA1]
          have hπsymm : π.symm c = i := by
            rw [← hπi, Equiv.symm_apply_apply]
          have hρi : ρ i = N₂ i := by
            simp only [ρ, Equiv.ofBijective_apply, ρ_fn, hiru, ite_false, hN₁i, hcA2, ite_true]
          show ρ (π.symm c) = α c
          rw [hπsymm, hρi, hα_apply]
      rw [hwalk k (le_refl k), hk_eq]
  · let inOv : Fin n → Prop := fun i => Reach α v (N₁ i)
    let inOu : Fin n → Prop := fun i => Reach α u (N₁ i)
    have hdisj : ∀ i, ¬ (inOv i ∧ inOu i) := by
      rintro i ⟨hv1, hu1⟩
      exact huv_reach (reach_trans hu1 (reach_symm hv1))
    have hru_Ov : inOv ru := by simp only [inOv, hN₁ru]; exact reach_refl α v
    have hrv_Ou : inOu rv := by
      have h1 : Reach α (N₁ rv) u := by
        rw [← hN₂rv, ← hα_N₁]
        exact reach_step α (N₁ rv)
      exact reach_symm h1
    have hrv_not_Ov : ¬ inOv rv := fun h => hdisj rv ⟨h, hrv_Ou⟩
    have hru_not_Ou : ¬ inOu ru := fun h => hdisj ru ⟨hru_Ov, h⟩
    have hOv_pres : ∀ i, inOv i → Reach α v (N₂ i) := by
      intro i hi
      rw [← hα_N₁]
      exact reach_trans hi (reach_step α (N₁ i))
    have hOu_pres : ∀ i, inOu i → Reach α u (N₂ i) := by
      intro i hi
      rw [← hα_N₁]
      exact reach_trans hi (reach_step α (N₁ i))
    let π_fn : Fin n → Fin n := fun i => if inOv i then N₂ i else N₁ i
    let ρ_fn : Fin n → Fin n := fun i =>
      if i = ru then u else if i = rv then v else if inOu i then N₂ i else N₁ i
    have hπ_inj : Function.Injective π_fn := by
      intro i j hij
      simp only [π_fn] at hij
      split_ifs at hij with h1 h2 h2
      · exact N₂.injective hij
      · exact False.elim (h2 (show Reach α v (N₁ j) by rw [← hij]; exact hOv_pres i h1))
      · exact False.elim (h1 (show Reach α v (N₁ i) by rw [hij]; exact hOv_pres j h2))
      · exact N₁.injective hij
    have hρ_inj : Function.Injective ρ_fn := by
      intro i j hij
      by_cases hiru : i = ru <;> by_cases hjru : j = ru
      · exact hiru.trans hjru.symm
      · dsimp only [ρ_fn] at hij
        rw [if_pos hiru, if_neg hjru] at hij
        split_ifs at hij with h1 h2
        · exact False.elim (huv hij)
        · exact False.elim (h1 (N₂.injective (hij.symm.trans hN₂rv.symm)))
        · exact False.elim (h2 (show Reach α u (N₁ j) by rw [← hij]; exact reach_refl α u))
      · dsimp only [ρ_fn] at hij
        rw [if_neg hiru, if_pos hjru] at hij
        split_ifs at hij with h1 h2
        · exact False.elim (huv hij.symm)
        · exact False.elim (h1 (N₂.injective (hij.trans hN₂rv.symm)))
        · exact False.elim (h2 (show Reach α u (N₁ i) by rw [hij]; exact reach_refl α u))
      · by_cases hirv : i = rv <;> by_cases hjrv : j = rv
        · exact hirv.trans hjrv.symm
        · dsimp only [ρ_fn] at hij
          rw [if_neg hiru, if_pos hirv, if_neg hjru, if_neg hjrv] at hij
          split_ifs at hij with h1
          · exact False.elim (huv_reach (hij ▸ hOu_pres j h1))
          · exact False.elim (hjru (N₁.injective (hij.symm.trans hN₁ru.symm)))
        · dsimp only [ρ_fn] at hij
          rw [if_neg hiru, if_neg hirv, if_neg hjru, if_pos hjrv] at hij
          split_ifs at hij with h1
          · exact False.elim (huv_reach (hij.symm ▸ hOu_pres i h1))
          · exact False.elim (hiru (N₁.injective (hij.trans hN₁ru.symm)))
        · dsimp only [ρ_fn] at hij
          rw [if_neg hiru, if_neg hirv, if_neg hjru, if_neg hjrv] at hij
          split_ifs at hij with h1 h2 h2
          · exact N₂.injective hij
          · exact False.elim (h2 (show Reach α u (N₁ j) by rw [← hij]; exact hOu_pres i h1))
          · exact False.elim (h1 (show Reach α u (N₁ i) by rw [hij]; exact hOu_pres j h2))
          · exact N₁.injective hij
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective π_fn (Finite.injective_iff_bijective.mp hπ_inj)
    let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective ρ_fn (Finite.injective_iff_bijective.mp hρ_inj)
    refine ⟨π, ρ, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [π, Equiv.ofBijective_apply, π_fn]
      split_ifs with h1
      · have hirv : i ≠ rv := fun h => hrv_not_Ov (h ▸ h1)
        exact hN₂E i hirv
      · have hiru : i ≠ ru := fun h => h1 (h ▸ hru_Ov)
        exact hN₁E i hiru
    · intro i
      simp only [ρ, Equiv.ofBijective_apply, ρ_fn]
      split_ifs with h1 h2 h3
      · subst h1; exact hEruu
      · subst h2; exact hErvv
      · exact hN₂E i h2
      · exact hN₁E i h1
    · intro i hi
      have hnotOv : ¬ inOv i := fun h => hN₁_out_B i hi (hreach_in_B v (N₁ i) hv h)
      simp only [π, Equiv.ofBijective_apply, π_fn, hnotOv, ite_false]
      exact hN₁out i hi
    · intro i hi
      have hiru : i ≠ ru := fun h => hi (h ▸ hru_mem)
      have hirv : i ≠ rv := fun h => hi (h ▸ hrv_mem)
      have hnotOu : ¬ inOu i := fun h => hN₁_out_B i hi (hreach_in_B u (N₁ i) hu h)
      simp only [ρ, Equiv.ofBijective_apply, ρ_fn, hiru, hirv, hnotOu, ite_false]
      exact hN₁out i hi
    · set k : Nat := Nat.find hrv_Ou with hk_def
      have hk_eq : (α ^ k) u = N₁ rv := Nat.find_spec hrv_Ou
      have hk_min : ∀ m < k, (α ^ m) u ≠ N₁ rv := fun m hm => Nat.find_min hrv_Ou hm
      have hwalk : ∀ m ≤ k, ((π.symm.trans ρ) ^ m) u = (α ^ m) u := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
          rw [pow_succ', Equiv.Perm.mul_apply]
          set c : Fin n := (α ^ m) u
          set i : Fin n := N₁.symm c
          have hN₁i : N₁ i = c := Equiv.apply_symm_apply N₁ c
          have hiOu : inOu i := by dsimp only [inOu]; rw [hN₁i]; exact ⟨m, rfl⟩
          have hinotOv : ¬ inOv i := fun h => hdisj i ⟨h, hiOu⟩
          have hiru : i ≠ ru := fun h => hru_not_Ou (h ▸ hiOu)
          have hirv : i ≠ rv := fun h => hk_min m (by omega) (by change c = N₁ rv; rw [← hN₁i, h])
          have hπi : π i = c := by
            simp only [π, Equiv.ofBijective_apply, π_fn, hinotOv, ite_false, hN₁i]
          have hπsymm : π.symm c = i := by
            rw [← hπi, Equiv.symm_apply_apply]
          have hρi : ρ i = N₂ i := by
            simp only [ρ, Equiv.ofBijective_apply, ρ_fn, hiru, hirv, hiOu, ite_false, ite_true]
          show ρ (π.symm c) = α c
          rw [hπsymm, hρi, hα_apply]
      refine ⟨k + 1, ?_⟩
      rw [add_comm, pow_add, pow_one, Equiv.Perm.mul_apply, hwalk k (le_refl k), hk_eq]
      have hπrv : π rv = N₁ rv := by
        simp only [π, Equiv.ofBijective_apply, π_fn, hrv_not_Ov, ite_false]
      have hπsymm_rv : π.symm (N₁ rv) = rv := by
        rw [← hπrv, Equiv.symm_apply_apply]
      have hρrv : ρ rv = v := by
        simp only [ρ, Equiv.ofBijective_apply, ρ_fn, hru_ne_rv.symm, ite_false, ite_true]
      simp only [Equiv.trans_apply, hπsymm_rv, hρrv]

private lemma block_pair_swap {n : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {B : Finset (Fin n)} (hB : B ∈ partsOf E)
    {u v : Fin n} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    ∃ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)),
      Good E π ∧ Good E ρ ∧
      U ⊆ rowsOf π₀ B ∧
      (∀ i, i ∉ rowsOf π₀ B → π i = π₀ i) ∧
      (∀ i, i ∉ rowsOf π₀ B → ρ i = π₀ i) ∧
      symmDiff (imgOf U π) (imgOf U ρ) = {u, v} := by
  classical
  rcases two_col_same_orbit hπ₀ hB hu hv huv with ⟨π, ρ, hπ, hρ, hπout, hρout, hreach⟩
  set β : Equiv.Perm (Fin n) := π.symm.trans ρ with hβ_def
  set k : Nat := Nat.find hreach with hk_def
  have hk_eq : (β ^ k) u = v := Nat.find_spec hreach
  have hk_min : ∀ m < k, (β ^ m) u ≠ v := fun m hm => Nat.find_min hreach hm
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_eq
    exact huv hk_eq
  have hβ_pres_B : ∀ c, c ∈ B → β c ∈ B := by
    intro c hc
    have h1 : π (π.symm c) ∈ B := by simpa using hc
    exact (good_mem_part_iff hπ hρ hB (π.symm c)).mp h1
  have hβ_pow_B : ∀ (m : Nat), (β ^ m) u ∈ B := by
    intro m
    induction m with
    | zero => exact hu
    | succ m ih =>
      rw [add_comm, pow_add, pow_one, Equiv.Perm.mul_apply]
      exact hβ_pres_B _ ih
  have hdistinct : ∀ a b, a ≤ k → b ≤ k → (β ^ a) u = (β ^ b) u → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have h1 : b = a + (b - a) := by omega
    rw [h1, pow_add, Equiv.Perm.mul_apply] at hab
    have hper : (β ^ (b - a)) u = u := ((β ^ a).injective hab).symm
    have h2 : k = (k - (b - a)) + (b - a) := by omega
    have h3 : (β ^ (k - (b - a))) u = v := by
      have hk := hk_eq
      rw [h2, pow_add, Equiv.Perm.mul_apply, hper] at hk
      exact hk
    exact hk_min (k - (b - a)) (by omega) h3
  set U : Finset (Fin n) := (Finset.range k).image (fun m => π.symm ((β ^ m) u)) with hU_def
  have hU_sub : U ⊆ rowsOf π₀ B := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩
    simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (good_mem_part_iff hπ hπ₀ hB (π.symm ((β ^ m) u))).mp (by simpa using hβ_pow_B m)
  have himg_π : imgOf U π = (Finset.range k).image (fun m => (β ^ m) u) := by
    ext y
    simp only [imgOf, hU_def, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨m, hm, (Equiv.apply_symm_apply π _).symm⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨π.symm ((β ^ m) u), ⟨m, hm, rfl⟩, Equiv.apply_symm_apply π _⟩
  have himg_ρ : imgOf U ρ = (Finset.range k).image (fun m => (β ^ (m + 1)) u) := by
    ext y
    simp only [imgOf, hU_def, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      refine ⟨m, hm, ?_⟩
      rw [add_comm, pow_add, pow_one, Equiv.Perm.mul_apply]
      rfl
    · rintro ⟨m, hm, rfl⟩
      refine ⟨π.symm ((β ^ m) u), ⟨m, hm, rfl⟩, ?_⟩
      rw [add_comm, pow_add, pow_one, Equiv.Perm.mul_apply]
      rfl
  refine ⟨U, π, ρ, hπ, hρ, hU_sub, hπout, hρout, ?_⟩
  ext y
  rw [Finset.mem_symmDiff, himg_π, himg_ρ]
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨⟨m, hm, rfl⟩, hnot⟩ | ⟨⟨m, hm, rfl⟩, hnot⟩)
    · left
      by_cases hm0 : m = 0
      · subst hm0; rfl
      · exfalso
        exact hnot ⟨m - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]⟩
    · right
      by_cases hmk : m + 1 = k
      · rw [hmk, hk_eq]
      · exfalso
        exact hnot ⟨m + 1, by omega, rfl⟩
  · rintro (rfl | rfl)
    · left
      refine ⟨⟨0, hk_pos, rfl⟩, ?_⟩
      rintro ⟨m, hm, heq⟩
      have := hdistinct (m + 1) 0 (by omega) (Nat.zero_le k) heq
      omega
    · right
      refine ⟨⟨k - 1, by omega, by rw [Nat.sub_add_cancel hk_pos, hk_eq]⟩, ?_⟩
      rintro ⟨m, hm, heq⟩
      exact hk_min m hm heq

private lemma multi_block_pair_swap {n : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {S : Finset (Finset (Fin n))} (hS : S ⊆ partsOf E)
    (u v : Finset (Fin n) → Fin n)
    (hu : ∀ B ∈ S, u B ∈ B) (hv : ∀ B ∈ S, v B ∈ B) (huv : ∀ B ∈ S, u B ≠ v B) :
    ∃ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)),
      Good E π ∧ Good E ρ ∧
      symmDiff (imgOf U π) (imgOf U ρ) = S.biUnion (fun B => {u B, v B}) := by
  classical
  have hchoose : ∀ B : Finset (Fin n),
      ∃ data : Finset (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        B ∈ S →
          Good E data.2.1 ∧ Good E data.2.2 ∧
          data.1 ⊆ rowsOf π₀ B ∧
          (∀ i, i ∉ rowsOf π₀ B → data.2.1 i = π₀ i) ∧
          (∀ i, i ∉ rowsOf π₀ B → data.2.2 i = π₀ i) ∧
          symmDiff (imgOf data.1 data.2.1) (imgOf data.1 data.2.2) = {u B, v B} := by
    intro B
    by_cases hBS : B ∈ S
    · rcases block_pair_swap hπ₀ (hS hBS) (hu B hBS) (hv B hBS) (huv B hBS) with
        ⟨U, π, ρ, h1, h2, h3, h4, h5, h6⟩
      exact ⟨(U, π, ρ), fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨(∅, π₀, π₀), fun h => False.elim (hBS h)⟩
  choose data hdata using hchoose
  let U_of : Finset (Fin n) → Finset (Fin n) := fun B => (data B).1
  let π_of : Finset (Fin n) → Equiv.Perm (Fin n) := fun B => (data B).2.1
  let ρ_of : Finset (Fin n) → Equiv.Perm (Fin n) := fun B => (data B).2.2
  have huniq : ∀ {B₁ B₂ : Finset (Fin n)} {i : Fin n},
      B₁ ∈ S → B₂ ∈ S → i ∈ rowsOf π₀ B₁ → i ∈ rowsOf π₀ B₂ → B₁ = B₂ := by
    intro B₁ B₂ i h1 h2 hi1 hi2
    by_contra hne
    have hdisj := partsOf_pairwiseDisjoint (hS h1) (hS h2) hne
    have hm1 : π₀ i ∈ B₁ := by simpa [rowsOf] using hi1
    have hm2 : π₀ i ∈ B₂ := by simpa [rowsOf] using hi2
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  let π_fn : Fin n → Fin n := fun i =>
    if h : ∃ B ∈ S, i ∈ rowsOf π₀ B then π_of (Classical.choose h) i else π₀ i
  let ρ_fn : Fin n → Fin n := fun i =>
    if h : ∃ B ∈ S, i ∈ rowsOf π₀ B then ρ_of (Classical.choose h) i else π₀ i
  have hπ_on : ∀ {B : Finset (Fin n)} {i : Fin n}, B ∈ S → i ∈ rowsOf π₀ B → π_fn i = π_of B i := by
    intro B i hBS hi
    have hex : ∃ B' ∈ S, i ∈ rowsOf π₀ B' := ⟨B, hBS, hi⟩
    simp only [π_fn, dif_pos hex]
    have hspec := Classical.choose_spec hex
    rw [huniq hspec.1 hBS hspec.2 hi]
  have hρ_on : ∀ {B : Finset (Fin n)} {i : Fin n}, B ∈ S → i ∈ rowsOf π₀ B → ρ_fn i = ρ_of B i := by
    intro B i hBS hi
    have hex : ∃ B' ∈ S, i ∈ rowsOf π₀ B' := ⟨B, hBS, hi⟩
    simp only [ρ_fn, dif_pos hex]
    have hspec := Classical.choose_spec hex
    rw [huniq hspec.1 hBS hspec.2 hi]
  have hπ_mem_B : ∀ {B : Finset (Fin n)} {i : Fin n}, B ∈ S → i ∈ rowsOf π₀ B → π_fn i ∈ B := by
    intro B i hBS hi
    rw [hπ_on hBS hi]
    exact (good_mem_part_iff hπ₀ (hdata B hBS).1 (hS hBS) i).mp (by simpa [rowsOf] using hi)
  have hρ_mem_B : ∀ {B : Finset (Fin n)} {i : Fin n}, B ∈ S → i ∈ rowsOf π₀ B → ρ_fn i ∈ B := by
    intro B i hBS hi
    rw [hρ_on hBS hi]
    exact (good_mem_part_iff hπ₀ (hdata B hBS).2.1 (hS hBS) i).mp (by simpa [rowsOf] using hi)
  have hπ_inj : Function.Injective π_fn := by
    intro i j hij
    by_cases hi : ∃ B ∈ S, i ∈ rowsOf π₀ B
    · rcases hi with ⟨B₁, hB₁, hi₁⟩
      by_cases hj : ∃ B ∈ S, j ∈ rowsOf π₀ B
      · rcases hj with ⟨B₂, hB₂, hj₂⟩
        have hm1 : π_fn i ∈ B₁ := hπ_mem_B hB₁ hi₁
        have hm2 : π_fn j ∈ B₂ := hπ_mem_B hB₂ hj₂
        have hBeq : B₁ = B₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (partsOf_pairwiseDisjoint (hS hB₁) (hS hB₂) hne) hm1 (hij ▸ hm2)
        subst hBeq
        rw [hπ_on hB₁ hi₁, hπ_on hB₁ hj₂] at hij
        exact (π_of B₁).injective hij
      · have hjm : π_fn j = π₀ j := by simp [π_fn, hj]
        have hm1 : π₀ j ∈ B₁ := hjm ▸ hij ▸ hπ_mem_B hB₁ hi₁
        exact False.elim (hj ⟨B₁, hB₁, by simpa [rowsOf] using hm1⟩)
    · by_cases hj : ∃ B ∈ S, j ∈ rowsOf π₀ B
      · rcases hj with ⟨B₂, hB₂, hj₂⟩
        have him : π_fn i = π₀ i := by simp [π_fn, hi]
        have hm2 : π₀ i ∈ B₂ := him ▸ hij.symm ▸ hπ_mem_B hB₂ hj₂
        exact False.elim (hi ⟨B₂, hB₂, by simpa [rowsOf] using hm2⟩)
      · simp only [π_fn, dif_neg hi, dif_neg hj] at hij
        exact π₀.injective hij
  have hρ_inj : Function.Injective ρ_fn := by
    intro i j hij
    by_cases hi : ∃ B ∈ S, i ∈ rowsOf π₀ B
    · rcases hi with ⟨B₁, hB₁, hi₁⟩
      by_cases hj : ∃ B ∈ S, j ∈ rowsOf π₀ B
      · rcases hj with ⟨B₂, hB₂, hj₂⟩
        have hm1 : ρ_fn i ∈ B₁ := hρ_mem_B hB₁ hi₁
        have hm2 : ρ_fn j ∈ B₂ := hρ_mem_B hB₂ hj₂
        have hBeq : B₁ = B₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (partsOf_pairwiseDisjoint (hS hB₁) (hS hB₂) hne) hm1 (hij ▸ hm2)
        subst hBeq
        rw [hρ_on hB₁ hi₁, hρ_on hB₁ hj₂] at hij
        exact (ρ_of B₁).injective hij
      · have hjm : ρ_fn j = π₀ j := by simp [ρ_fn, hj]
        have hm1 : π₀ j ∈ B₁ := hjm ▸ hij ▸ hρ_mem_B hB₁ hi₁
        exact False.elim (hj ⟨B₁, hB₁, by simpa [rowsOf] using hm1⟩)
    · by_cases hj : ∃ B ∈ S, j ∈ rowsOf π₀ B
      · rcases hj with ⟨B₂, hB₂, hj₂⟩
        have him : ρ_fn i = π₀ i := by simp [ρ_fn, hi]
        have hm2 : π₀ i ∈ B₂ := him ▸ hij.symm ▸ hρ_mem_B hB₂ hj₂
        exact False.elim (hi ⟨B₂, hB₂, by simpa [rowsOf] using hm2⟩)
      · simp only [ρ_fn, dif_neg hi, dif_neg hj] at hij
        exact π₀.injective hij
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective π_fn (Finite.injective_iff_bijective.mp hπ_inj)
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective ρ_fn (Finite.injective_iff_bijective.mp hρ_inj)
  let U : Finset (Fin n) := S.biUnion U_of
  have hπ_good : Good E π := by
    intro i
    simp only [π, Equiv.ofBijective_apply]
    by_cases hi : ∃ B ∈ S, i ∈ rowsOf π₀ B
    · rcases hi with ⟨B, hBS, hiB⟩
      rw [hπ_on hBS hiB]
      exact (hdata B hBS).1 i
    · simp only [π_fn, dif_neg hi]
      exact hπ₀ i
  have hρ_good : Good E ρ := by
    intro i
    simp only [ρ, Equiv.ofBijective_apply]
    by_cases hi : ∃ B ∈ S, i ∈ rowsOf π₀ B
    · rcases hi with ⟨B, hBS, hiB⟩
      rw [hρ_on hBS hiB]
      exact (hdata B hBS).2.1 i
    · simp only [ρ_fn, dif_neg hi]
      exact hπ₀ i
  have himg_π_eq : imgOf U π = S.biUnion (fun B => imgOf (U_of B) (π_of B)) := by
    ext y
    simp only [imgOf, U, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, ⟨B, hBS, hiU⟩, rfl⟩
      have hiR := (hdata B hBS).2.2.1 hiU
      refine ⟨B, hBS, i, hiU, ?_⟩
      simp only [π, Equiv.ofBijective_apply, hπ_on hBS hiR]
    · rintro ⟨B, hBS, i, hiU, rfl⟩
      have hiR := (hdata B hBS).2.2.1 hiU
      refine ⟨i, ⟨B, hBS, hiU⟩, ?_⟩
      simp only [π, Equiv.ofBijective_apply, hπ_on hBS hiR]
  have himg_ρ_eq : imgOf U ρ = S.biUnion (fun B => imgOf (U_of B) (ρ_of B)) := by
    ext y
    simp only [imgOf, U, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, ⟨B, hBS, hiU⟩, rfl⟩
      have hiR := (hdata B hBS).2.2.1 hiU
      refine ⟨B, hBS, i, hiU, ?_⟩
      simp only [ρ, Equiv.ofBijective_apply, hρ_on hBS hiR]
    · rintro ⟨B, hBS, i, hiU, rfl⟩
      have hiR := (hdata B hBS).2.2.1 hiU
      refine ⟨i, ⟨B, hBS, hiU⟩, ?_⟩
      simp only [ρ, Equiv.ofBijective_apply, hρ_on hBS hiR]
  have himg_π_sub : ∀ B ∈ S, imgOf (U_of B) (π_of B) ⊆ B := by
    intro B hBS y hy
    rcases Finset.mem_image.mp hy with ⟨i, hiU, rfl⟩
    have hiR := (hdata B hBS).2.2.1 hiU
    exact (good_mem_part_iff hπ₀ (hdata B hBS).1 (hS hBS) i).mp (by simpa [rowsOf] using hiR)
  have himg_ρ_sub : ∀ B ∈ S, imgOf (U_of B) (ρ_of B) ⊆ B := by
    intro B hBS y hy
    rcases Finset.mem_image.mp hy with ⟨i, hiU, rfl⟩
    have hiR := (hdata B hBS).2.2.1 hiU
    exact (good_mem_part_iff hπ₀ (hdata B hBS).2.1 (hS hBS) i).mp (by simpa [rowsOf] using hiR)
  refine ⟨U, π, ρ, hπ_good, hρ_good, ?_⟩
  ext y
  rw [Finset.mem_symmDiff, himg_π_eq, himg_ρ_eq]
  simp only [Finset.mem_biUnion]
  constructor
  · rintro (⟨⟨B, hBS, hy1⟩, hnot⟩ | ⟨⟨B, hBS, hy1⟩, hnot⟩)
    · refine ⟨B, hBS, ?_⟩
      rw [← (hdata B hBS).2.2.2.2.2, Finset.mem_symmDiff]
      left
      exact ⟨hy1, fun hy2 => hnot ⟨B, hBS, hy2⟩⟩
    · refine ⟨B, hBS, ?_⟩
      rw [← (hdata B hBS).2.2.2.2.2, Finset.mem_symmDiff]
      right
      exact ⟨hy1, fun hy2 => hnot ⟨B, hBS, hy2⟩⟩
  · rintro ⟨B, hBS, hy⟩
    rw [← (hdata B hBS).2.2.2.2.2, Finset.mem_symmDiff] at hy
    rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · left
      refine ⟨⟨B, hBS, hy1⟩, ?_⟩
      rintro ⟨B', hB'S, hy'⟩
      have hBeq : B = B' := by
        by_contra hne
        exact Finset.disjoint_left.mp (partsOf_pairwiseDisjoint (hS hBS) (hS hB'S) hne)
          (himg_π_sub B hBS hy1) (himg_ρ_sub B' hB'S hy')
      subst hBeq
      exact hy2 hy'
    · right
      refine ⟨⟨B, hBS, hy1⟩, ?_⟩
      rintro ⟨B', hB'S, hy'⟩
      have hBeq : B = B' := by
        by_contra hne
        exact Finset.disjoint_left.mp (partsOf_pairwiseDisjoint (hS hBS) (hS hB'S) hne)
          (himg_ρ_sub B hBS hy1) (himg_π_sub B' hB'S hy')
      subst hBeq
      exact hy2 hy'

private lemma sum_hits_card_eq_cost {n h : Nat} (P : Fin h → Finset (Fin n)) :
    ∑ x : Fin n, (hitsOf P x).card = costOf P := by
  simp only [hitsOf, costOf, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp

private lemma pair_symmDiff_hits_ge_two {n h : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {P : Fin h → Finset (Fin n)} (hW : worksOf E P)
    {B : Finset (Fin n)} (hB : B ∈ partsOf E)
    {u v : Fin n} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    2 ≤ (symmDiff (hitsOf P u) (hitsOf P v)).card := by
  rcases block_pair_swap hπ₀ hB hu hv huv with ⟨U, π, ρ, hπ, hρ, _, _, _, hsd⟩
  have hne : imgOf U π ≠ imgOf U ρ := by
    intro heq
    rw [heq, symmDiff_self, Finset.bot_eq_empty] at hsd
    have hu_in : u ∈ (∅ : Finset (Fin n)) := by
      rw [hsd]; exact Finset.mem_insert_self u {v}
    exact Finset.notMem_empty u hu_in
  have h2 := hW U π ρ hπ hρ hne
  have hfilt : Finset.univ.filter (fun j =>
      ((imgOf U π) ∩ P j).card % 2 ≠ ((imgOf U ρ) ∩ P j).card % 2) =
      symmDiff (hitsOf P u) (hitsOf P v) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, hitsOf]
    rw [parity_inter_ne_iff, hsd]
    by_cases hju : u ∈ P j <;> by_cases hjv : v ∈ P j
    · have h1 : ({u, v} : Finset (Fin n)) ∩ P j = {u, v} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl) <;> simp [hju, hjv]
      rw [h1, Finset.card_pair huv]
      simp [hju, hjv]
    · have h1 : ({u, v} : Finset (Fin n)) ∩ P j = {u} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact False.elim (hjv hx)
        · rintro rfl; exact ⟨Or.inl rfl, hju⟩
      rw [h1, Finset.card_singleton]
      simp [hju, hjv]
    · have h1 : ({u, v} : Finset (Fin n)) ∩ P j = {v} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exact False.elim (hju hx)
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hjv⟩
      rw [h1, Finset.card_singleton]
      simp [hju, hjv]
    · have h1 : ({u, v} : Finset (Fin n)) ∩ P j = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      rw [h1, Finset.card_empty]
      simp [hju, hjv]
  rw [← hfilt]
  exact h2

private lemma pair_sum_hits_ge_two {n h : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {P : Fin h → Finset (Fin n)} (hW : worksOf E P)
    {B : Finset (Fin n)} (hB : B ∈ partsOf E)
    {u v : Fin n} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    2 ≤ (hitsOf P u).card + (hitsOf P v).card := by
  have h1 := pair_symmDiff_hits_ge_two hπ₀ hW hB hu hv huv
  have h2 := card_symmDiff_eq (hitsOf P u) (hitsOf P v)
  omega

private lemma block_sum_hits_ge_card {n h : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {P : Fin h → Finset (Fin n)} (hW : worksOf E P)
    {B : Finset (Fin n)} (hB : B ∈ partsOf E) :
    B.card ≤ ∑ x ∈ B, (hitsOf P x).card := by
  by_cases hall : ∀ x ∈ B, 1 ≤ (hitsOf P x).card
  · calc B.card = ∑ _x ∈ B, 1 := by simp
      _ ≤ ∑ x ∈ B, (hitsOf P x).card := Finset.sum_le_sum hall
  · push_neg at hall
    rcases hall with ⟨x₀, hx₀, hzero⟩
    have hge2 : ∀ y ∈ B.erase x₀, 2 ≤ (hitsOf P y).card := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hne, hyB⟩
      have h2 := pair_sum_hits_ge_two hπ₀ hW hB hx₀ hyB hne.symm
      omega
    have hsum : 2 * (B.card - 1) ≤ ∑ x ∈ B, (hitsOf P x).card := by
      calc 2 * (B.card - 1) = (B.erase x₀).card * 2 := by
            rw [Finset.card_erase_of_mem hx₀, mul_comm]
        _ = ∑ _y ∈ B.erase x₀, 2 := by simp
        _ ≤ ∑ y ∈ B.erase x₀, (hitsOf P y).card := Finset.sum_le_sum hge2
        _ ≤ ∑ x ∈ B, (hitsOf P x).card :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset x₀ B)
    have hB2 := card_ge_two_of_mem_parts hB
    omega

private lemma part1 {n h : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {P : Fin h → Finset (Fin n)} (hW : worksOf E P) :
    (activeOf E).card ≤ costOf P := by
  calc (activeOf E).card = ∑ B ∈ partsOf E, B.card := sum_card_partsOf.symm
    _ ≤ ∑ B ∈ partsOf E, ∑ x ∈ B, (hitsOf P x).card :=
        Finset.sum_le_sum (fun B hB => block_sum_hits_ge_card hπ₀ hW hB)
    _ = ∑ x ∈ activeOf E, (hitsOf P x).card := by
        symm
        rw [← biUnion_partsOf, Finset.sum_biUnion partsOf_pairwiseDisjoint]
        rfl
    _ ≤ ∑ x : Fin n, (hitsOf P x).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = costOf P := sum_hits_card_eq_cost P

private lemma sum_hits_block_eq_sum_inter {n h : Nat} (P : Fin h → Finset (Fin n)) (B : Finset (Fin n)) :
    ∑ x ∈ B, (hitsOf P x).card = ∑ j : Fin h, (P j ∩ B).card := by
  have h1 : ∀ x, (hitsOf P x).card = ∑ j : Fin h, if x ∈ P j then 1 else 0 := by
    intro x
    rw [hitsOf, Finset.card_filter]
  have h2 : ∀ j : Fin h, (P j ∩ B).card = ∑ x ∈ B, if x ∈ P j then 1 else 0 := by
    intro j
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

private lemma exists_alt_cycle {α β : Type*} [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    {F : Finset (α × β)} (hFne : F.Nonempty)
    (hL : ∀ a, (F.filter (fun e => e.1 = a)).card ≠ 1)
    (hR : ∀ b, (F.filter (fun e => e.2 = b)).card ≠ 1) :
    ∃ (m : Nat) (as : Nat → α) (bs : Nat → β),
      2 ≤ m ∧
      (∀ i < m, ∀ j < m, as i = as j → i = j) ∧
      (∀ i < m, ∀ j < m, bs i = bs j → i = j) ∧
      (∀ i < m, (as i, bs i) ∈ F) ∧
      (∀ i < m, (as ((i + 1) % m), bs i) ∈ F) := by
  classical
  have hnextL : ∀ a b, (a, b) ∈ F → ∃ a', a' ≠ a ∧ (a', b) ∈ F := by
    intro a b hab
    have hmem : (a, b) ∈ F.filter (fun e => e.2 = b) := Finset.mem_filter.mpr ⟨hab, rfl⟩
    have hpos : 0 < (F.filter (fun e => e.2 = b)).card := Finset.card_pos.mpr ⟨(a, b), hmem⟩
    have hge2 : 1 < (F.filter (fun e => e.2 = b)).card := by
      have := hR b; omega
    rcases Finset.exists_mem_ne hge2 (a, b) with ⟨⟨a', b'⟩, hm', hne'⟩
    rcases Finset.mem_filter.mp hm' with ⟨hF', rfl⟩
    refine ⟨a', fun haeq => hne' (by simp [haeq]), hF'⟩
  have hnextR : ∀ a b, (a, b) ∈ F → ∃ b', b' ≠ b ∧ (a, b') ∈ F := by
    intro a b hab
    have hmem : (a, b) ∈ F.filter (fun e => e.1 = a) := Finset.mem_filter.mpr ⟨hab, rfl⟩
    have hpos : 0 < (F.filter (fun e => e.1 = a)).card := Finset.card_pos.mpr ⟨(a, b), hmem⟩
    have hge2 : 1 < (F.filter (fun e => e.1 = a)).card := by
      have := hL a; omega
    rcases Finset.exists_mem_ne hge2 (a, b) with ⟨⟨a', b'⟩, hm', hne'⟩
    rcases Finset.mem_filter.mp hm' with ⟨hF', rfl⟩
    refine ⟨b', fun hbeq => hne' (by simp [hbeq]), hF'⟩
  choose stepL hstepL_ne hstepL_mem using hnextL
  choose stepR hstepR_ne hstepR_mem using hnextR
  rcases hFne with ⟨⟨a₀, b₀⟩, hab₀⟩
  let walk : Nat → {e : α × β // e ∈ F} :=
    Nat.rec ⟨(a₀, b₀), hab₀⟩ (fun _ prev =>
      let a' := stepL prev.1.1 prev.1.2 prev.2
      let ha' := hstepL_mem prev.1.1 prev.1.2 prev.2
      let b' := stepR a' prev.1.2 ha'
      ⟨(a', b'), hstepR_mem a' prev.1.2 ha'⟩)
  let A : Nat → α := fun t => (walk t).1.1
  let B : Nat → β := fun t => (walk t).1.2
  have hAB_mem : ∀ t, (A t, B t) ∈ F := fun t => (walk t).2
  have hA_succ_mem : ∀ t, (A (t + 1), B t) ∈ F := fun t =>
    hstepL_mem (walk t).1.1 (walk t).1.2 (walk t).2
  have hA_ne_succ : ∀ t, A (t + 1) ≠ A t := fun t =>
    hstepL_ne (walk t).1.1 (walk t).1.2 (walk t).2
  have hB_ne_succ : ∀ t, B (t + 1) ≠ B t := fun t =>
    hstepR_ne _ _ (hstepL_mem (walk t).1.1 (walk t).1.2 (walk t).2)
  let V : Nat → Sum α β := fun k =>
    if k % 2 = 0 then Sum.inl (A (k / 2)) else Sum.inr (B (k / 2))
  have hrep : ∃ d : Nat, 0 < d ∧ ∃ p : Nat, V p = V (p + d) := by
    rcases Finite.exists_ne_map_eq_of_infinite V with ⟨p, q, hne, hpq⟩
    wlog hlt : p < q generalizing p q
    · exact this q p (Ne.symm hne) hpq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    exact ⟨q - p, by omega, p, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hpq⟩
  set d : Nat := Nat.find hrep with hd_def
  have hd_spec := Nat.find_spec hrep
  have hd_pos : 0 < d := hd_spec.1
  rcases hd_spec.2 with ⟨p, hVp⟩
  have hd_min : ∀ d', 0 < d' → d' < d → ∀ p', V p' ≠ V (p' + d') := by
    intro d' hd'1 hd'2 p' heq
    exact Nat.find_min hrep hd'2 ⟨hd'1, p', heq⟩
  have hV_inj : ∀ i < d, ∀ j < d, V (p + i) = V (p + j) → i = j := by
    intro i hi j hj hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have : p + j = (p + i) + (j - i) := by omega
    rw [this] at hij
    exact hd_min (j - i) (by omega) (by omega) (p + i) hij
  have hd_even : d % 2 = 0 := by
    by_contra hodd
    have hVp' : V p = V (p + d) := hVp
    by_cases hp : p % 2 = 0
    · have hp1 : (p + d) % 2 ≠ 0 := by omega
      simp [V, hp, hp1] at hVp'
    · have hp1 : (p + d) % 2 = 0 := by omega
      simp [V, hp, hp1] at hVp'
  have hd_ne2 : d ≠ 2 := by
    intro hd2
    have hVp' : V p = V (p + 2) := by rw [← hd2]; exact hVp
    by_cases hp : p % 2 = 0
    · have hp2 : (p + 2) % 2 = 0 := by omega
      simp only [V, hp, hp2, ite_true, Sum.inl.injEq] at hVp'
      have hdiv : (p + 2) / 2 = p / 2 + 1 := by omega
      rw [hdiv] at hVp'
      exact hA_ne_succ (p / 2) hVp'.symm
    · have hp2 : (p + 2) % 2 ≠ 0 := by omega
      simp only [V, hp, hp2, ite_false, Sum.inr.injEq] at hVp'
      have hdiv : (p + 2) / 2 = p / 2 + 1 := by omega
      rw [hdiv] at hVp'
      exact hB_ne_succ (p / 2) hVp'.symm
  set m : Nat := d / 2 with hm_def
  have hm_ge2 : 2 ≤ m := by omega
  have hd_eq : d = 2 * m := by omega
  by_cases hp : p % 2 = 0
  · set t0 : Nat := p / 2
    have hp_eq : p = 2 * t0 := by omega
    have hAt : A (t0 + m) = A t0 := by
      have hVp' : V p = V (p + d) := hVp
      have hp2 : (p + d) % 2 = 0 := by omega
      simp only [V, hp, hp2, ite_true, Sum.inl.injEq] at hVp'
      have hdiv : (p + d) / 2 = t0 + m := by omega
      rw [hdiv] at hVp'
      exact hVp'.symm
    refine ⟨m, fun i => A (t0 + i), fun i => B (t0 + i), hm_ge2, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      have h1 : V (p + 2 * i) = V (p + 2 * j) := by
        have e1 : (p + 2 * i) % 2 = 0 := by omega
        have e2 : (p + 2 * j) % 2 = 0 := by omega
        have d1 : (p + 2 * i) / 2 = t0 + i := by omega
        have d2 : (p + 2 * j) / 2 = t0 + j := by omega
        simp [V, e1, e2, d1, d2, hij]
      have := hV_inj (2 * i) (by omega) (2 * j) (by omega) h1
      omega
    · intro i hi j hj hij
      have h1 : V (p + (2 * i + 1)) = V (p + (2 * j + 1)) := by
        have e1 : (p + (2 * i + 1)) % 2 ≠ 0 := by omega
        have e2 : (p + (2 * j + 1)) % 2 ≠ 0 := by omega
        have d1 : (p + (2 * i + 1)) / 2 = t0 + i := by omega
        have d2 : (p + (2 * j + 1)) / 2 = t0 + j := by omega
        simp [V, e1, e2, d1, d2, hij]
      have := hV_inj (2 * i + 1) (by omega) (2 * j + 1) (by omega) h1
      omega
    · intro i _; exact hAB_mem (t0 + i)
    · intro i hi
      dsimp only
      by_cases hlast : i + 1 = m
      · rw [hlast, Nat.mod_self, add_zero, ← hAt, ← hlast]
        exact hA_succ_mem (t0 + i)
      · have hmod : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, ← Nat.add_assoc]
        exact hA_succ_mem (t0 + i)
  · set t0 : Nat := p / 2
    have hp_eq : p = 2 * t0 + 1 := by omega
    have hBt : B (t0 + m) = B t0 := by
      have hVp' : V p = V (p + d) := hVp
      have hp2 : (p + d) % 2 ≠ 0 := by omega
      simp only [V, hp, hp2, ite_false, Sum.inr.injEq] at hVp'
      have hdiv : (p + d) / 2 = t0 + m := by omega
      rw [hdiv] at hVp'
      exact hVp'.symm
    refine ⟨m, fun i => A (t0 + 1 + i), fun i => B (t0 + 1 + i), hm_ge2, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      have h1 : V (p + (2 * i + 1)) = V (p + (2 * j + 1)) := by
        have e1 : (p + (2 * i + 1)) % 2 = 0 := by omega
        have e2 : (p + (2 * j + 1)) % 2 = 0 := by omega
        have d1 : (p + (2 * i + 1)) / 2 = t0 + 1 + i := by omega
        have d2 : (p + (2 * j + 1)) / 2 = t0 + 1 + j := by omega
        simp [V, e1, e2, d1, d2, hij]
      have := hV_inj (2 * i + 1) (by omega) (2 * j + 1) (by omega) h1
      omega
    · intro i hi j hj hij
      have hidx : ∀ r < m, B (t0 + 1 + r) = B (t0 + (r + 1) % m) := by
        intro r hr
        by_cases hlast : r + 1 = m
        · rw [hlast, Nat.mod_self, add_zero, ← hBt, ← hlast]; ring_nf
        · rw [Nat.mod_eq_of_lt (by omega)]; ring_nf
      have h1 : V (p + 2 * ((i + 1) % m)) = V (p + 2 * ((j + 1) % m)) := by
        have e1 : (p + 2 * ((i + 1) % m)) % 2 ≠ 0 := by omega
        have e2 : (p + 2 * ((j + 1) % m)) % 2 ≠ 0 := by omega
        have d1 : (p + 2 * ((i + 1) % m)) / 2 = t0 + (i + 1) % m := by omega
        have d2 : (p + 2 * ((j + 1) % m)) / 2 = t0 + (j + 1) % m := by omega
        simp only [V, e1, e2, ite_false, d1, d2, Sum.inr.injEq]
        rw [← hidx i hi, ← hidx j hj]
        exact hij
      have hlt1 : 2 * ((i + 1) % m) < d := by
        have := Nat.mod_lt (i + 1) (by omega : 0 < m); omega
      have hlt2 : 2 * ((j + 1) % m) < d := by
        have := Nat.mod_lt (j + 1) (by omega : 0 < m); omega
      have hmeq : (i + 1) % m = (j + 1) % m := by
        have := hV_inj _ hlt1 _ hlt2 h1; omega
      by_cases hi1 : i + 1 = m <;> by_cases hj1 : j + 1 = m
      · omega
      · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmeq; omega
      · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmeq; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmeq; omega
    · intro i _; exact hAB_mem (t0 + 1 + i)
    · intro i hi
      dsimp only
      by_cases hlast : i + 1 = m
      · rw [hlast, Nat.mod_self, add_zero]
        have heq1 : t0 + 1 + i = t0 + m := by omega
        rw [heq1, hBt]
        exact hA_succ_mem t0
      · have hmod : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have heq1 : t0 + 1 + (i + 1) = (t0 + 1 + i) + 1 := by omega
        rw [heq1]
        exact hA_succ_mem (t0 + 1 + i)

private lemma part2_forward {n h : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀)
    {P : Fin h → Finset (Fin n)} (hcost : costOf P = (activeOf E).card) (hW : worksOf E P) :
    (∀ j, P j ⊆ activeOf E) ∧
    (∀ B ∈ partsOf E, (slotsOf P B).card = B.card ∧ (∀ j, (P j ∩ B).card ≤ 1) ∧
      (3 ≤ B.card → ∀ x ∈ B, (hitsOf P x).card = 1)) ∧
    ∀ F : Finset (Finset (Fin n) × Fin h), F.Nonempty →
      (∀ e ∈ F, e.1 ∈ partsOf E ∧ e.2 ∈ slotsOf P e.1) →
      (∃ B ∈ partsOf E, (F.filter (fun e => e.1 = B)).card = 1) ∨
      ∃ j : Fin h, (F.filter (fun e => e.2 = j)).card = 1 := by
  classical
  have hsum_active : ∑ x ∈ activeOf E, (hitsOf P x).card = (activeOf E).card := by
    have h1 : (activeOf E).card ≤ ∑ x ∈ activeOf E, (hitsOf P x).card := by
      calc (activeOf E).card = ∑ B ∈ partsOf E, B.card := sum_card_partsOf.symm
        _ ≤ ∑ B ∈ partsOf E, ∑ x ∈ B, (hitsOf P x).card :=
            Finset.sum_le_sum (fun B hB => block_sum_hits_ge_card hπ₀ hW hB)
        _ = ∑ x ∈ activeOf E, (hitsOf P x).card := by
            symm
            rw [← biUnion_partsOf, Finset.sum_biUnion partsOf_pairwiseDisjoint]
            rfl
    have h2 : ∑ x ∈ activeOf E, (hitsOf P x).card ≤ costOf P := by
      rw [← sum_hits_card_eq_cost P]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hP_sub : ∀ j, P j ⊆ activeOf E := by
    have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)) \ activeOf E, (hitsOf P x).card = 0 := by
      have htot : ∑ x ∈ (Finset.univ : Finset (Fin n)) \ activeOf E, (hitsOf P x).card = 0 := by
        have hs := Finset.sum_sdiff (s₁ := activeOf E) (s₂ := Finset.univ)
          (f := fun x => (hitsOf P x).card) (Finset.subset_univ _)
        rw [sum_hits_card_eq_cost P, hcost, hsum_active] at hs
        omega
      intro x hx
      have := Finset.single_le_sum (f := fun x => (hitsOf P x).card)
        (fun _ _ => Nat.zero_le _) hx
      omega
    intro j x hx
    by_contra hnot
    have hmem : x ∈ (Finset.univ : Finset (Fin n)) \ activeOf E :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    have hz := hzero x hmem
    have hpos : 0 < (hitsOf P x).card := Finset.card_pos.mpr ⟨j, by simp [hitsOf, hx]⟩
    omega
  have hblock_sum_eq : ∀ B ∈ partsOf E, ∑ x ∈ B, (hitsOf P x).card = B.card := by
    have htot : ∑ B ∈ partsOf E, B.card = ∑ B ∈ partsOf E, ∑ x ∈ B, (hitsOf P x).card := by
      rw [sum_card_partsOf, ← hsum_active, ← biUnion_partsOf, Finset.sum_biUnion partsOf_pairwiseDisjoint]
      rfl
    intro B hB
    by_contra hne
    have hlt : B.card < ∑ x ∈ B, (hitsOf P x).card :=
      lt_of_le_of_ne (block_sum_hits_ge_card hπ₀ hW hB) (Ne.symm hne)
    have hsum_lt : ∑ B' ∈ partsOf E, B'.card < ∑ B' ∈ partsOf E, ∑ x ∈ B', (hitsOf P x).card :=
      Finset.sum_lt_sum (fun B' hB' => block_sum_hits_ge_card hπ₀ hW hB') ⟨B, hB, hlt⟩
    omega
  have hblock_props : ∀ B ∈ partsOf E,
      (slotsOf P B).card = B.card ∧ (∀ j, (P j ∩ B).card ≤ 1) ∧
      (3 ≤ B.card → ∀ x ∈ B, (hitsOf P x).card = 1) := by
    intro B hB
    have hB2 := card_ge_two_of_mem_parts hB
    have hBsum := hblock_sum_eq B hB
    by_cases hB3 : 3 ≤ B.card
    · have hall1 : ∀ x ∈ B, 1 ≤ (hitsOf P x).card := by
        intro x hx
        by_contra h0
        have hge2 : ∀ y ∈ B.erase x, 2 ≤ (hitsOf P y).card := by
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hne, hyB⟩
          have := pair_sum_hits_ge_two hπ₀ hW hB hx hyB hne.symm
          omega
        have hsum : 2 * (B.card - 1) ≤ ∑ z ∈ B, (hitsOf P z).card := by
          calc 2 * (B.card - 1) = (B.erase x).card * 2 := by
                rw [Finset.card_erase_of_mem hx, mul_comm]
            _ = ∑ _y ∈ B.erase x, 2 := by simp
            _ ≤ ∑ y ∈ B.erase x, (hitsOf P y).card := Finset.sum_le_sum hge2
            _ ≤ ∑ z ∈ B, (hitsOf P z).card := Finset.sum_le_sum_of_subset (Finset.erase_subset x B)
        omega
      have heq1 : ∀ x ∈ B, (hitsOf P x).card = 1 := by
        intro x hx
        by_contra hne
        have hgt : 1 < (hitsOf P x).card := lt_of_le_of_ne (hall1 x hx) (Ne.symm hne)
        have hlt : ∑ _z ∈ B, 1 < ∑ z ∈ B, (hitsOf P z).card :=
          Finset.sum_lt_sum hall1 ⟨x, hx, hgt⟩
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
        omega
      have hcap1 : ∀ j, (P j ∩ B).card ≤ 1 := by
        intro j
        by_contra hgt
        rcases Finset.one_lt_card.mp (by omega : 1 < (P j ∩ B).card) with ⟨u, hu, v, hv, huv⟩
        rcases Finset.mem_inter.mp hu with ⟨huP, huB⟩
        rcases Finset.mem_inter.mp hv with ⟨hvP, hvB⟩
        have hhu : hitsOf P u = {j} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨by simp [hitsOf, huP], fun j' hj' => ?_⟩
          have hsub : ({j', j} : Finset (Fin h)) ⊆ hitsOf P u := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hj'
            · simp [hitsOf, huP]
          by_contra hne
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne, heq1 u huB] at this
          omega
        have hhv : hitsOf P v = {j} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨by simp [hitsOf, hvP], fun j' hj' => ?_⟩
          have hsub : ({j', j} : Finset (Fin h)) ⊆ hitsOf P v := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hj'
            · simp [hitsOf, hvP]
          by_contra hne
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne, heq1 v hvB] at this
          omega
        have hsd := pair_symmDiff_hits_ge_two hπ₀ hW hB huB hvB huv
        rw [hhu, hhv, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] at hsd
        omega
      have hslots : (slotsOf P B).card = B.card := by
        have hsum_j : ∑ j : Fin h, (P j ∩ B).card = (slotsOf P B).card := by
          calc ∑ j : Fin h, (P j ∩ B).card
              = ∑ j ∈ slotsOf P B, (P j ∩ B).card := by
                symm
                apply Finset.sum_subset (Finset.subset_univ _)
                intro j _ hjnot
                simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.not_nonempty_iff_eq_empty] at hjnot
                rw [hjnot, Finset.card_empty]
            _ = ∑ _j ∈ slotsOf P B, 1 := by
                refine Finset.sum_congr rfl (fun j hj => ?_)
                simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have hpos : 0 < (P j ∩ B).card := Finset.card_pos.mpr hj
                have hle := hcap1 j
                omega
            _ = (slotsOf P B).card := by simp
        rw [← hsum_j, ← sum_hits_block_eq_sum_inter P B, hBsum]
      exact ⟨hslots, hcap1, fun _ => heq1⟩
    · have hBcard2 : B.card = 2 := by omega
      rcases Finset.card_eq_two.mp hBcard2 with ⟨u, v, huv, rfl⟩
      have huB : u ∈ ({u, v} : Finset (Fin n)) := Finset.mem_insert_self u {v}
      have hvB : v ∈ ({u, v} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hsum2 : (hitsOf P u).card + (hitsOf P v).card = 2 := by
        simpa [Finset.sum_pair huv, Finset.card_pair huv] using hBsum
      have hsd2 := pair_symmDiff_hits_ge_two hπ₀ hW hB huB hvB huv
      have hceq := card_symmDiff_eq (hitsOf P u) (hitsOf P v)
      have hinter0 : (hitsOf P u ∩ hitsOf P v).card = 0 := by omega
      have hdisj_uv : Disjoint (hitsOf P u) (hitsOf P v) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
      have hslots_eq : slotsOf P {u, v} = hitsOf P u ∪ hitsOf P v := by
        ext j
        simp only [slotsOf, hitsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨x, hx⟩
          rcases Finset.mem_inter.mp hx with ⟨hxP, hxB⟩
          rcases Finset.mem_insert.mp hxB with rfl | hx2
          · exact Or.inl hxP
          · rw [Finset.mem_singleton.mp hx2] at hxP; exact Or.inr hxP
        · rintro (huP | hvP)
          · exact ⟨u, Finset.mem_inter.mpr ⟨huP, huB⟩⟩
          · exact ⟨v, Finset.mem_inter.mpr ⟨hvP, hvB⟩⟩
      have hslots : (slotsOf P {u, v}).card = ({u, v} : Finset (Fin n)).card := by
        rw [hslots_eq, Finset.card_union_of_disjoint hdisj_uv, hsum2, hBcard2]
      have hcap1 : ∀ j, (P j ∩ {u, v}).card ≤ 1 := by
        intro j
        by_contra hgt
        have hsub : ({u, v} : Finset (Fin n)) ⊆ P j := by
          have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := P j) (s₂ := {u, v}))
            (by rw [hBcard2]; omega)
          intro x hx
          exact (Finset.mem_inter.mp (this ▸ hx)).1
        have hju : j ∈ hitsOf P u := by simp [hitsOf, hsub huB]
        have hjv : j ∈ hitsOf P v := by simp [hitsOf, hsub hvB]
        exact Finset.disjoint_left.mp hdisj_uv hju hjv
      exact ⟨hslots, hcap1, fun h3 => by omega⟩
  refine ⟨hP_sub, hblock_props, ?_⟩
  intro F hFne hFsub
  by_contra hno
  push_neg at hno
  rcases hno with ⟨hL0, hR0⟩
  have hL : ∀ B, (F.filter (fun e => e.1 = B)).card ≠ 1 := by
    intro B
    by_cases hBp : B ∈ partsOf E
    · exact hL0 B hBp
    · have hempty : F.filter (fun e => e.1 = B) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he he1
        exact hBp (he1 ▸ (hFsub e he).1)
      rw [hempty, Finset.card_empty]
      omega
  rcases exists_alt_cycle hFne hL hR0 with ⟨m, Bs, js, hm2, hB_inj, hj_inj, hmem1, hmem2⟩
  have hpair_for_idx : ∀ i < m, ∃ u v : Fin n,
      u ∈ Bs i ∧ v ∈ Bs i ∧ u ≠ v ∧
      symmDiff (hitsOf P u) (hitsOf P v) = {js i, js ((i + m - 1) % m)} := by
    intro i hi
    set prev : Nat := (i + m - 1) % m
    have hprev_lt : prev < m := Nat.mod_lt _ (by omega)
    have hprev_succ : (prev + 1) % m = i := by
      have : (prev + 1) % m = ((i + m - 1) + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]
      have h1 : i + m - 1 + 1 = i + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hprev_ne : prev ≠ i := by
      intro heq
      have h1 : (i + 1) % m = i := by simpa [heq] using hprev_succ
      by_cases hlast : i + 1 = m
      · rw [hlast, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hj_ne : js i ≠ js prev := fun heq => hprev_ne (hj_inj prev hprev_lt i hi heq.symm)
    have hBp : Bs i ∈ partsOf E := (hFsub _ (hmem1 i hi)).1
    have hji_slot : js i ∈ slotsOf P (Bs i) := (hFsub _ (hmem1 i hi)).2
    have hjprev_slot : js prev ∈ slotsOf P (Bs i) := by
      have := hmem2 prev hprev_lt
      rw [hprev_succ] at this
      exact (hFsub _ this).2
    have hBp_props := hblock_props (Bs i) hBp
    by_cases hB3 : 3 ≤ (Bs i).card
    · rcases (by simpa [slotsOf] using hji_slot : (P (js i) ∩ Bs i).Nonempty) with ⟨u, hu⟩
      rcases (by simpa [slotsOf] using hjprev_slot : (P (js prev) ∩ Bs i).Nonempty) with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hu with ⟨huP, huB⟩
      rcases Finset.mem_inter.mp hv with ⟨hvP, hvB⟩
      have hhu : hitsOf P u = {js i} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨by simp [hitsOf, huP], fun j' hj' => ?_⟩
        by_contra hne
        have hsub : ({j', js i} : Finset (Fin h)) ⊆ hitsOf P u := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hj'
          · simp [hitsOf, huP]
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne, hBp_props.2.2 hB3 u huB] at this
        omega
      have hhv : hitsOf P v = {js prev} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨by simp [hitsOf, hvP], fun j' hj' => ?_⟩
        by_contra hne
        have hsub : ({j', js prev} : Finset (Fin h)) ⊆ hitsOf P v := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hj'
          · simp [hitsOf, hvP]
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne, hBp_props.2.2 hB3 v hvB] at this
        omega
      have huv : u ≠ v := by
        intro heq
        subst heq
        have : js i ∈ ({js prev} : Finset (Fin h)) := by rw [← hhv, hhu]; exact Finset.mem_singleton_self _
        exact hj_ne (Finset.mem_singleton.mp this)
      refine ⟨u, v, huB, hvB, huv, ?_⟩
      rw [hhu, hhv]
      ext j
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hj_ne⟩
        · exact Or.inr ⟨rfl, hj_ne.symm⟩
    · have hB2 : (Bs i).card = 2 := by
        have := card_ge_two_of_mem_parts hBp; omega
      rcases Finset.card_eq_two.mp hB2 with ⟨u, v, huv, hBseq⟩
      have huB : u ∈ Bs i := by rw [hBseq]; exact Finset.mem_insert_self u {v}
      have hvB : v ∈ Bs i := by rw [hBseq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hslots2 : slotsOf P (Bs i) = {js i, js prev} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        · rw [hBp_props.1, hB2, Finset.card_pair hj_ne]
      have hsd_sub : symmDiff (hitsOf P u) (hitsOf P v) ⊆ slotsOf P (Bs i) := by
        intro j hj
        simp only [Finset.mem_symmDiff, hitsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with ⟨huP, _⟩ | ⟨hvP, _⟩
        · exact ⟨u, Finset.mem_inter.mpr ⟨huP, huB⟩⟩
        · exact ⟨v, Finset.mem_inter.mpr ⟨hvP, hvB⟩⟩
      have hsd_eq : symmDiff (hitsOf P u) (hitsOf P v) = slotsOf P (Bs i) := by
        apply Finset.eq_of_subset_of_card_le hsd_sub
        rw [hBp_props.1, hB2]
        exact pair_symmDiff_hits_ge_two hπ₀ hW hBp huB hvB huv
      exact ⟨u, v, huB, hvB, huv, hsd_eq.trans hslots2⟩
  set S : Finset (Finset (Fin n)) := (Finset.range m).image Bs with hS_def
  have hS_sub : S ⊆ partsOf E := by
    intro B hBS
    rcases Finset.mem_image.mp hBS with ⟨i, hi, rfl⟩
    exact (hFsub _ (hmem1 i (Finset.mem_range.mp hi))).1
  have hidx_choose : ∀ B : Finset (Fin n),
      ∃ p : Fin n × Fin n,
        ∀ i < m, Bs i = B →
          p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧
          symmDiff (hitsOf P p.1) (hitsOf P p.2) = {js i, js ((i + m - 1) % m)} := by
    intro B
    by_cases hBex : ∃ i < m, Bs i = B
    · rcases hBex with ⟨i, hi, rfl⟩
      rcases hpair_for_idx i hi with ⟨u, v, hu, hv, huv, hsd⟩
      refine ⟨(u, v), fun i' hi' heq => ?_⟩
      have := hB_inj i' hi' i hi heq
      subst this
      exact ⟨hu, hv, huv, hsd⟩
    · have hn_pos : 0 < n := by
        have hB0p : Bs 0 ∈ partsOf E := (hFsub _ (hmem1 0 (by omega))).1
        have hpos : 0 < (Bs 0).card := by have := card_ge_two_of_mem_parts hB0p; omega
        rcases Finset.card_pos.mp hpos with ⟨x, _⟩
        exact Fin.pos x
      refine ⟨(⟨0, hn_pos⟩, ⟨0, hn_pos⟩),
        fun i hi heq => False.elim (hBex ⟨i, hi, heq⟩)⟩
  choose p hp using hidx_choose
  have huS : ∀ B ∈ S, (p B).1 ∈ B := by
    intro B hBS
    rcases Finset.mem_image.mp hBS with ⟨i, hi, rfl⟩
    exact (hp (Bs i) i (Finset.mem_range.mp hi) rfl).1
  have hvS : ∀ B ∈ S, (p B).2 ∈ B := by
    intro B hBS
    rcases Finset.mem_image.mp hBS with ⟨i, hi, rfl⟩
    exact (hp (Bs i) i (Finset.mem_range.mp hi) rfl).2.1
  have huvS : ∀ B ∈ S, (p B).1 ≠ (p B).2 := by
    intro B hBS
    rcases Finset.mem_image.mp hBS with ⟨i, hi, rfl⟩
    exact (hp (Bs i) i (Finset.mem_range.mp hi) rfl).2.2.1
  rcases multi_block_pair_swap hπ₀ hS_sub (fun B => (p B).1) (fun B => (p B).2) huS hvS huvS with
    ⟨U, π, ρ, hπ, hρ, hsdU⟩
  have hneU : imgOf U π ≠ imgOf U ρ := by
    intro heq
    rw [heq, symmDiff_self, Finset.bot_eq_empty] at hsdU
    have h0S : Bs 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hu0 : (p (Bs 0)).1 ∈ (∅ : Finset (Fin n)) := by
      rw [hsdU]
      exact Finset.mem_biUnion.mpr ⟨Bs 0, h0S, Finset.mem_insert_self _ _⟩
    exact Finset.notMem_empty _ hu0
  have hW2 := hW U π ρ hπ hρ hneU
  have hall_even : ∀ j : Fin h,
      ((imgOf U π) ∩ P j).card % 2 = ((imgOf U ρ) ∩ P j).card % 2 := by
    intro j
    by_contra hne
    have hodd : (symmDiff (imgOf U π) (imgOf U ρ) ∩ P j).card % 2 = 1 :=
      (parity_inter_ne_iff _ _ _).mp hne
    rw [hsdU] at hodd
    have hdisj_bi : Set.PairwiseDisjoint (S : Set (Finset (Fin n))) (fun B => ({(p B).1, (p B).2} : Finset (Fin n)) ∩ P j) := by
      intro B₁ hB₁ B₂ hB₂ hneB
      apply Disjoint.mono (Finset.inter_subset_left) (Finset.inter_subset_left)
      apply Disjoint.mono _ _ (partsOf_pairwiseDisjoint (hS_sub hB₁) (hS_sub hB₂) hneB)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact huS B₁ hB₁
        · rw [Finset.mem_singleton.mp hx2]; exact hvS B₁ hB₁
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact huS B₂ hB₂
        · rw [Finset.mem_singleton.mp hx2]; exact hvS B₂ hB₂
    have hinter_bi : (S.biUnion (fun B => ({(p B).1, (p B).2} : Finset (Fin n)))) ∩ P j =
        S.biUnion (fun B => ({(p B).1, (p B).2} : Finset (Fin n)) ∩ P j) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨B, hBS, hxB⟩, hxP⟩; exact ⟨B, hBS, hxB, hxP⟩
      · rintro ⟨B, hBS, hxB, hxP⟩; exact ⟨⟨B, hBS, hxB⟩, hxP⟩
    rw [hinter_bi, Finset.card_biUnion (by intro B₁ hB₁ B₂ hB₂ hneB; exact hdisj_bi hB₁ hB₂ hneB)] at hodd
    rw [hS_def, Finset.sum_image (fun i hi i' hi' heq =>
      hB_inj i (Finset.mem_range.mp hi) i' (Finset.mem_range.mp hi') heq)] at hodd
    have hterm_mod : ∀ i ∈ Finset.range m,
        (({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j).card % 2 =
        (if j = js i then 1 else 0) + (if j = js ((i + m - 1) % m) then 1 else 0) := by
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hspec := hp (Bs i) i him rfl
      have hsd_i := hspec.2.2.2
      have hprev_lt : (i + m - 1) % m < m := Nat.mod_lt _ (by omega)
      have hprev_ne : (i + m - 1) % m ≠ i := by
        intro heq
        have h1 : ((i + m - 1) % m + 1) % m = i := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i + m - 1 + 1 = i + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt him]
        rw [heq] at h1
        by_cases hlast : i + 1 = m
        · rw [hlast, Nat.mod_self] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hj_ne_prev : js i ≠ js ((i + m - 1) % m) :=
        fun h => hprev_ne (hj_inj _ hprev_lt i him h.symm)
      have hiff : (({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j).card % 2 = 1 ↔
          j = js i ∨ j = js ((i + m - 1) % m) := by
        have h1 : j ∈ symmDiff (hitsOf P (p (Bs i)).1) (hitsOf P (p (Bs i)).2) ↔
            j = js i ∨ j = js ((i + m - 1) % m) := by
          rw [hsd_i]; simp
        rw [← h1]
        simp only [Finset.mem_symmDiff, hitsOf, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1p : (p (Bs i)).1 ∈ P j <;> by_cases h2p : (p (Bs i)).2 ∈ P j
        · have he : ({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j = {(p (Bs i)).1, (p (Bs i)).2} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · exact And.left
            · rintro (rfl | rfl) <;> simp [h1p, h2p]
          rw [he, Finset.card_pair hspec.2.2.1]; simp [h1p, h2p]
        · have he : ({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j = {(p (Bs i)).1} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩; · rfl
              · exact False.elim (h2p hx)
            · rintro rfl; exact ⟨Or.inl rfl, h1p⟩
          rw [he, Finset.card_singleton]; simp [h1p, h2p]
        · have he : ({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j = {(p (Bs i)).2} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩; · exact False.elim (h1p hx)
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, h2p⟩
          rw [he, Finset.card_singleton]; simp [h1p, h2p]
        · have he : ({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j = ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) <;> assumption
          rw [he, Finset.card_empty]; simp [h1p, h2p]
      by_cases hjeq1 : j = js i
      · have hjeq2 : j ≠ js ((i + m - 1) % m) := by rw [hjeq1]; exact hj_ne_prev
        rw [if_pos hjeq1, if_neg hjeq2, add_zero]
        exact hiff.mpr (Or.inl hjeq1)
      · by_cases hjeq2 : j = js ((i + m - 1) % m)
        · rw [if_neg hjeq1, if_pos hjeq2, zero_add]
          exact hiff.mpr (Or.inr hjeq2)
        · rw [if_neg hjeq1, if_neg hjeq2, add_zero]
          have hnot : (({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j).card % 2 ≠ 1 :=
            fun h => (hiff.mp h).elim hjeq1 hjeq2
          omega
    have hsum_mod : (∑ i ∈ Finset.range m, (({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j).card) % 2 =
        (∑ i ∈ Finset.range m, (({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j).card % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    rw [hsum_mod] at hodd
    have hsum_split : ∑ i ∈ Finset.range m, (({(p (Bs i)).1, (p (Bs i)).2} : Finset (Fin n)) ∩ P j).card % 2 =
        (∑ i ∈ Finset.range m, if j = js i then 1 else 0) +
        (∑ i ∈ Finset.range m, if j = js ((i + m - 1) % m) then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm_mod
    have hshift : ∑ i ∈ Finset.range m, (if j = js ((i + m - 1) % m) then 1 else 0) =
        ∑ i ∈ Finset.range m, (if j = js i then 1 else 0) := by
      refine Finset.sum_bij (fun i _ => (i + m - 1) % m) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro i1 hi1 i2 hi2 heq
        have h1 : i1 < m := Finset.mem_range.mp hi1
        have h2 : i2 < m := Finset.mem_range.mp hi2
        have hstep : ∀ i < m, ((i + m - 1) % m + 1) % m = i := by
          intro i hi
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i + m - 1 + 1 = i + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        rw [← hstep i1 h1, ← hstep i2 h2, heq]
      · intro r hr
        have hrm : r < m := Finset.mem_range.mp hr
        refine ⟨(r + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        by_cases hlast : r + 1 = m
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hr1 : (r + 1) % m = r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hr1]
          have : r + 1 + m - 1 = r + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hrm]
      · intro _ _; rfl
    rw [hsum_split, hshift] at hodd
    omega
  have hempty : Finset.univ.filter (fun j =>
      ((imgOf U π) ∩ P j).card % 2 ≠ ((imgOf U ρ) ∩ P j).card % 2) = ∅ := by
    ext j
    simp [hall_even j]
  have h2z : 2 ≤ 0 := by
    calc 2 ≤ (Finset.univ.filter (fun j =>
          ((imgOf U π) ∩ P j).card % 2 ≠ ((imgOf U ρ) ∩ P j).card % 2)).card := hW2
      _ = 0 := by rw [hempty, Finset.card_empty]
  omega

private lemma part2_backward {n h : Nat} {E : Fin n → Fin n → Prop}
    {P : Fin h → Finset (Fin n)}
    (hPsub : ∀ j, P j ⊆ activeOf E)
    (hBprops : ∀ B ∈ partsOf E, (slotsOf P B).card = B.card ∧ (∀ j, (P j ∩ B).card ≤ 1) ∧
      (3 ≤ B.card → ∀ x ∈ B, (hitsOf P x).card = 1))
    (hacyc : ∀ F : Finset (Finset (Fin n) × Fin h), F.Nonempty →
      (∀ e ∈ F, e.1 ∈ partsOf E ∧ e.2 ∈ slotsOf P e.1) →
      (∃ B ∈ partsOf E, (F.filter (fun e => e.1 = B)).card = 1) ∨
      ∃ j : Fin h, (F.filter (fun e => e.2 = j)).card = 1) :
    worksOf E P := by
  classical
  intro U π ρ hπ hρ hne
  set D : Finset (Fin n) := symmDiff (imgOf U π) (imgOf U ρ) with hD_def
  have hDne : D.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    exact hne (symmDiff_eq_bot.mp hem)
  have hDsub : D ⊆ activeOf E := symmDiff_img_subset_active hπ hρ U
  set F : Finset (Finset (Fin n) × Fin h) :=
    ((partsOf E) ×ˢ (Finset.univ : Finset (Fin h))).filter
      (fun e => e.2 ∈ slotsOf P e.1 ∧ ((D ∩ e.1) ∩ P e.2).card = 1) with hF_def
  have hFsub : ∀ e ∈ F, e.1 ∈ partsOf E ∧ e.2 ∈ slotsOf P e.1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hprod, hslot, _⟩
    exact ⟨(Finset.mem_product.mp hprod).1, hslot⟩
  have hdegB : ∀ B ∈ partsOf E,
      Even (F.filter (fun e => e.1 = B)).card ∧
      ((D ∩ B).Nonempty → 2 ≤ (F.filter (fun e => e.1 = B)).card) := by
    intro B hB
    have hBp := hBprops B hB
    have hcard_inter_le1 : ∀ j, ((D ∩ B) ∩ P j).card ≤ 1 := by
      intro j
      calc ((D ∩ B) ∩ P j).card ≤ (P j ∩ B).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_inter] at hx ⊢
            exact ⟨hx.2, hx.1.2⟩
        _ ≤ 1 := hBp.2.1 j
    have hdeg_eq_sum : (F.filter (fun e => e.1 = B)).card =
        ∑ j : Fin h, ((D ∩ B) ∩ P j).card := by
      have hbi : (F.filter (fun e => e.1 = B)) =
          (Finset.univ.filter (fun j : Fin h => ((D ∩ B) ∩ P j).card = 1)).image (fun j => (B, j)) := by
        ext ⟨B', j⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hF_def,
          Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _, hc1⟩, rfl⟩
          exact ⟨j, hc1, rfl, rfl⟩
        · rintro ⟨j', hc1, rfl, rfl⟩
          have hslot : j' ∈ slotsOf P B := by
            simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.card_pos.mp (by omega : 0 < ((D ∩ B) ∩ P j').card) with ⟨x, hx⟩
            simp only [Finset.mem_inter] at hx
            exact ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1.2⟩⟩
          exact ⟨⟨⟨hB, trivial⟩, hslot, hc1⟩, rfl⟩
      rw [hbi, Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).2)]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hle := hcard_inter_le1 j
      split_ifs with h1
      · exact h1.symm
      · omega
    have hDBeven := even_card_symmDiff_inter_part hπ hρ U hB
    rw [← hD_def] at hDBeven
    by_cases hDBne : (D ∩ B).Nonempty
    · have hDB2 : 2 ≤ (D ∩ B).card := by
        have hpos := Finset.card_pos.mpr hDBne
        rw [Nat.even_iff] at hDBeven
        omega
      by_cases hB3 : 3 ≤ B.card
      · have hsum_DB : ∑ j : Fin h, ((D ∩ B) ∩ P j).card = (D ∩ B).card := by
          have h1 := sum_hits_block_eq_sum_inter P (D ∩ B)
          have h2 : ∑ j : Fin h, (P j ∩ (D ∩ B)).card = ∑ j : Fin h, ((D ∩ B) ∩ P j).card := by
            refine Finset.sum_congr rfl (fun j _ => by rw [Finset.inter_comm])
          rw [← h2, ← h1]
          calc ∑ x ∈ D ∩ B, (hitsOf P x).card = ∑ _x ∈ D ∩ B, 1 := by
                refine Finset.sum_congr rfl (fun x hx => hBp.2.2 hB3 x (Finset.mem_inter.mp hx).2)
            _ = (D ∩ B).card := by simp
        rw [hdeg_eq_sum, hsum_DB]
        exact ⟨hDBeven, fun _ => hDB2⟩
      · have hB2 : B.card = 2 := by
          have := card_ge_two_of_mem_parts hB; omega
        have hDB_eq_B : D ∩ B = B :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hsum_B : ∑ j : Fin h, ((D ∩ B) ∩ P j).card = 2 := by
          rw [hDB_eq_B]
          have h1 : ∑ j : Fin h, (B ∩ P j).card = ∑ j ∈ slotsOf P B, (P j ∩ B).card := by
            trans (∑ j : Fin h, (P j ∩ B).card)
            · refine Finset.sum_congr rfl (fun j _ => by rw [Finset.inter_comm])
            · symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro j _ hjnot
              simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.not_nonempty_iff_eq_empty] at hjnot
              rw [hjnot, Finset.card_empty]
          rw [h1]
          calc ∑ j ∈ slotsOf P B, (P j ∩ B).card = ∑ _j ∈ slotsOf P B, 1 := by
                refine Finset.sum_congr rfl (fun j hj => ?_)
                simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have hpos := Finset.card_pos.mpr hj
                have hle := hBp.2.1 j
                omega
            _ = (slotsOf P B).card := by simp
            _ = 2 := by rw [hBp.1, hB2]
        rw [hdeg_eq_sum, hsum_B]
        exact ⟨⟨1, rfl⟩, fun _ => le_refl 2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hDBne
      rw [hdeg_eq_sum, hDBne]
      simp
  have hFne : F.Nonempty := by
    rcases hDne with ⟨x, hxD⟩
    have hxA : x ∈ activeOf E := hDsub hxD
    have hB : compOf E x ∈ partsOf E := Finset.mem_image.mpr ⟨x, hxA, rfl⟩
    have hDBne : (D ∩ compOf E x).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxD, self_mem_compOf x⟩⟩
    have hge2 := (hdegB _ hB).2 hDBne
    rcases Finset.card_pos.mp (by omega : 0 < (F.filter (fun e => e.1 = compOf E x)).card) with ⟨e, he⟩
    exact ⟨e, (Finset.mem_filter.mp he).1⟩
  have hnoB1 : ¬ ∃ B ∈ partsOf E, (F.filter (fun e => e.1 = B)).card = 1 := by
    rintro ⟨B, hB, h1⟩
    have hev := (hdegB B hB).1
    rw [Nat.even_iff] at hev
    omega
  rcases (hacyc F hFne hFsub).resolve_left hnoB1 with ⟨j₁, hj₁⟩
  have hF_even : Even F.card := by
    have hsumF : F.card = ∑ B ∈ partsOf E, (F.filter (fun e => e.1 = B)).card := by
      have hpart : F = (partsOf E).biUnion (fun B => F.filter (fun e => e.1 = B)) := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro he; exact ⟨e.1, (hFsub e he).1, he, rfl⟩
        · rintro ⟨B, _, he, _⟩; exact he
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion]
      intro B₁ _ B₂ _ hneB
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact hneB ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
    rw [hsumF]
    have hmod : (∑ B ∈ partsOf E, (F.filter (fun e => e.1 = B)).card) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have hz : ∑ B ∈ partsOf E, (F.filter (fun e => e.1 = B)).card % 2 = 0 := by
        apply Finset.sum_eq_zero
        intro B hB
        exact Nat.even_iff.mp (hdegB B hB).1
      rw [hz]
    exact Nat.even_iff.mpr hmod
  have hsum_j : ∑ j : Fin h, (F.filter (fun e => e.2 = j)).card = F.card := by
    have hpart : F = (Finset.univ : Finset (Fin h)).biUnion (fun j => F.filter (fun e => e.2 = j)) := by
      ext e
      simp
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro j₁ _ j₂ _ hnej
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hnej ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  have hex_j₂ : ∃ j₂ : Fin h, j₂ ≠ j₁ ∧ (F.filter (fun e => e.2 = j₂)).card % 2 = 1 := by
    by_contra hno
    push_neg at hno
    have hother_even : ∀ j ∈ (Finset.univ : Finset (Fin h)).erase j₁,
        (F.filter (fun e => e.2 = j)).card % 2 = 0 := by
      intro j hj
      have hne := (Finset.mem_erase.mp hj).1
      have := hno j hne
      omega
    have htot := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin h)))
      (f := fun j => (F.filter (fun e => e.2 = j)).card) (a := j₁) (Finset.mem_univ j₁)
    rw [hsum_j, hj₁] at htot
    have hrest : (∑ j ∈ (Finset.univ : Finset (Fin h)).erase j₁,
        (F.filter (fun e => e.2 = j)).card) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have hz : ∑ j ∈ (Finset.univ : Finset (Fin h)).erase j₁,
          (F.filter (fun e => e.2 = j)).card % 2 = 0 :=
        Finset.sum_eq_zero hother_even
      rw [hz]
    have hFmod := Nat.even_iff.mp hF_even
    omega
  rcases hex_j₂ with ⟨j₂, hj₂ne, hj₂odd⟩
  have hdeg_j_eq : ∀ j : Fin h, (D ∩ P j).card = (F.filter (fun e => e.2 = j)).card := by
    intro j
    have hsplit : D ∩ P j = (partsOf E).biUnion (fun B => (D ∩ B) ∩ P j) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hxD, hxP⟩
        have hxA : x ∈ activeOf E := hPsub j hxP
        exact ⟨compOf E x, Finset.mem_image.mpr ⟨x, hxA, rfl⟩, ⟨hxD, self_mem_compOf x⟩, hxP⟩
      · rintro ⟨B, _, ⟨hxD, _⟩, hxP⟩
        exact ⟨hxD, hxP⟩
    rw [hsplit, Finset.card_biUnion (by
      intro B₁ hB₁ B₂ hB₂ hneB
      apply Disjoint.mono (Finset.inter_subset_left.trans Finset.inter_subset_right)
        (Finset.inter_subset_left.trans Finset.inter_subset_right)
      exact partsOf_pairwiseDisjoint hB₁ hB₂ hneB)]
    have hbi : F.filter (fun e => e.2 = j) =
        ((partsOf E).filter (fun B => ((D ∩ B) ∩ P j).card = 1)).image (fun B => (B, j)) := by
      ext ⟨B, j'⟩
      simp only [Finset.mem_filter, Finset.mem_image, hF_def, Finset.mem_product, Finset.mem_univ,
        and_true, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hB, _, hc1⟩, rfl⟩
        exact ⟨B, ⟨hB, hc1⟩, rfl, rfl⟩
      · rintro ⟨B', ⟨hB', hc1⟩, rfl, rfl⟩
        have hslot : j ∈ slotsOf P B' := by
          simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.card_pos.mp (by omega : 0 < ((D ∩ B') ∩ P j).card) with ⟨x, hx⟩
          simp only [Finset.mem_inter] at hx
          exact ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1.2⟩⟩
        exact ⟨⟨hB', hslot, hc1⟩, rfl⟩
    rw [hbi, Finset.card_image_of_injective _ (fun B₁ B₂ h => (Prod.mk.inj h).1), Finset.card_filter]
    refine Finset.sum_congr rfl (fun B hB => ?_)
    have hle : ((D ∩ B) ∩ P j).card ≤ 1 := by
      calc ((D ∩ B) ∩ P j).card ≤ (P j ∩ B).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_inter] at hx ⊢
            exact ⟨hx.2, hx.1.2⟩
        _ ≤ 1 := (hBprops B hB).2.1 j
    split_ifs with h1
    · exact h1
    · omega
  have hsub2 : ({j₁, j₂} : Finset (Fin h)) ⊆
      Finset.univ.filter (fun j => ((imgOf U π) ∩ P j).card % 2 ≠ ((imgOf U ρ) ∩ P j).card % 2) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [parity_inter_ne_iff, hdeg_j_eq j]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [hj₁]
    · exact hj₂odd
  have hcard2 := Finset.card_le_card hsub2
  rw [Finset.card_pair hj₂ne.symm] at hcard2
  exact hcard2

private lemma forest_edge_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : Nat) :
    ∀ (L : Finset α) (R : Finset β) (F : Finset (α × β)),
      F.card = m →
      (L.Nonempty ∨ R.Nonempty) →
      (∀ e ∈ F, e.1 ∈ L ∧ e.2 ∈ R) →
      (∀ F' : Finset (α × β), F' ⊆ F → F'.Nonempty →
        (∃ a ∈ L, (F'.filter (fun e => e.1 = a)).card = 1) ∨
        ∃ b ∈ R, (F'.filter (fun e => e.2 = b)).card = 1) →
      F.card + 1 ≤ L.card + R.card := by
  induction m with
  | zero =>
    intro L R F hF0 hne _ _
    rw [hF0]
    rcases hne with hL | hR
    · have := Finset.card_pos.mpr hL; omega
    · have := Finset.card_pos.mpr hR; omega
  | succ k ih =>
    intro L R F hFk _ hFsub hacyc
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    rcases hacyc F (Finset.Subset.refl F) hFne with ⟨a, haL, ha1⟩ | ⟨b, hbR, hb1⟩
    · rcases Finset.card_eq_one.mp ha1 with ⟨e₀, he₀eq⟩
      have he₀mem : e₀ ∈ F.filter (fun e => e.1 = a) := by rw [he₀eq]; exact Finset.mem_singleton_self e₀
      rcases Finset.mem_filter.mp he₀mem with ⟨he₀F, he₀1⟩
      have hF'sub : ∀ e ∈ F.erase e₀, e.1 ∈ L.erase a ∧ e.2 ∈ R := by
        intro e he
        rcases Finset.mem_erase.mp he with ⟨hne, heF⟩
        refine ⟨Finset.mem_erase.mpr ⟨fun he1 => hne ?_, (hFsub e heF).1⟩, (hFsub e heF).2⟩
        have : e ∈ F.filter (fun e => e.1 = a) := Finset.mem_filter.mpr ⟨heF, he1⟩
        rw [he₀eq] at this
        exact Finset.mem_singleton.mp this
      have hih := ih (L.erase a) R (F.erase e₀) (by rw [Finset.card_erase_of_mem he₀F, hFk]; simp)
        (Or.inr ⟨e₀.2, (hFsub e₀ he₀F).2⟩) hF'sub (by
          intro F' hF'F hF'ne
          rcases hacyc F' (hF'F.trans (Finset.erase_subset _ _)) hF'ne with ⟨a', ha'L, ha'1⟩ | ⟨b', hb'R, hb'1⟩
          · left
            have ha'ne : a' ≠ a := by
              intro heq
              subst heq
              rcases Finset.card_pos.mp (by omega : 0 < (F'.filter (fun e => e.1 = a')).card) with ⟨e, he⟩
              rcases Finset.mem_filter.mp he with ⟨heF', he1⟩
              exact (Finset.mem_erase.mp (hF'sub e (hF'F heF')).1).1 he1
            exact ⟨a', Finset.mem_erase.mpr ⟨ha'ne, ha'L⟩, ha'1⟩
          · exact Or.inr ⟨b', hb'R, hb'1⟩)
      rw [Finset.card_erase_of_mem he₀F, Finset.card_erase_of_mem haL] at hih
      have haLpos : 1 ≤ L.card := Finset.card_pos.mpr ⟨a, haL⟩
      omega
    · rcases Finset.card_eq_one.mp hb1 with ⟨e₀, he₀eq⟩
      have he₀mem : e₀ ∈ F.filter (fun e => e.2 = b) := by rw [he₀eq]; exact Finset.mem_singleton_self e₀
      rcases Finset.mem_filter.mp he₀mem with ⟨he₀F, he₀2⟩
      have hF'sub : ∀ e ∈ F.erase e₀, e.1 ∈ L ∧ e.2 ∈ R.erase b := by
        intro e he
        rcases Finset.mem_erase.mp he with ⟨hne, heF⟩
        refine ⟨(hFsub e heF).1, Finset.mem_erase.mpr ⟨fun he2 => hne ?_, (hFsub e heF).2⟩⟩
        have : e ∈ F.filter (fun e => e.2 = b) := Finset.mem_filter.mpr ⟨heF, he2⟩
        rw [he₀eq] at this
        exact Finset.mem_singleton.mp this
      have hih := ih L (R.erase b) (F.erase e₀) (by rw [Finset.card_erase_of_mem he₀F, hFk]; simp)
        (Or.inl ⟨e₀.1, (hFsub e₀ he₀F).1⟩) hF'sub (by
          intro F' hF'F hF'ne
          rcases hacyc F' (hF'F.trans (Finset.erase_subset _ _)) hF'ne with ⟨a', ha'L, ha'1⟩ | ⟨b', hb'R, hb'1⟩
          · exact Or.inl ⟨a', ha'L, ha'1⟩
          · right
            have hb'ne : b' ≠ b := by
              intro heq
              subst heq
              rcases Finset.card_pos.mp (by omega : 0 < (F'.filter (fun e => e.2 = b')).card) with ⟨e, he⟩
              rcases Finset.mem_filter.mp he with ⟨heF', he2⟩
              exact (Finset.mem_erase.mp (hF'sub e (hF'F heF')).2).1 he2
            exact ⟨b', Finset.mem_erase.mpr ⟨hb'ne, hb'R⟩, hb'1⟩)
      rw [Finset.card_erase_of_mem he₀F, Finset.card_erase_of_mem hbR] at hih
      have hbRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨b, hbR⟩
      omega

private lemma part3 {n h : Nat} {E : Fin n → Fin n → Prop}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : Good E π₀) :
    (∃ P : Fin h → Finset (Fin n), worksOf E P ∧ costOf P = (activeOf E).card) ↔
    (if (partsOf E).Nonempty then (activeOf E).card + 1 - (partsOf E).card else 0) ≤ h := by
  classical
  constructor
  · rintro ⟨P, hW, hcost⟩
    by_cases hne : (partsOf E).Nonempty
    · rw [if_pos hne]
      rcases part2_forward hπ₀ hcost hW with ⟨_, hBprops, hacyc⟩
      set Efull : Finset (Finset (Fin n) × Fin h) :=
        ((partsOf E) ×ˢ (Finset.univ : Finset (Fin h))).filter (fun e => e.2 ∈ slotsOf P e.1)
      have hEcard : Efull.card = (activeOf E).card := by
        have hpart : Efull = (partsOf E).biUnion (fun B => (slotsOf P B).image (fun j => (B, j))) := by
          ext ⟨B, j⟩
          simp only [Efull, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
            Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hB, hj⟩; exact ⟨B, hB, j, hj, rfl, rfl⟩
          · rintro ⟨B', hB', j', hj', rfl, rfl⟩; exact ⟨hB', hj'⟩
        rw [hpart, Finset.card_biUnion (by
          intro B₁ _ B₂ _ hneB
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he1 he2
          rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp he2 with ⟨_, _, h2⟩
          exact hneB (Prod.mk.inj h2).1.symm)]
        calc ∑ B ∈ partsOf E, ((slotsOf P B).image (fun j => (B, j))).card
            = ∑ B ∈ partsOf E, (slotsOf P B).card := by
              refine Finset.sum_congr rfl (fun B _ => Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).2))
          _ = ∑ B ∈ partsOf E, B.card := Finset.sum_congr rfl (fun B hB => (hBprops B hB).1)
          _ = (activeOf E).card := sum_card_partsOf
      have hfb := forest_edge_bound Efull.card (partsOf E) (Finset.univ : Finset (Fin h)) Efull rfl
        (Or.inl hne)
        (fun e he => ⟨(Finset.mem_product.mp (Finset.mem_filter.mp he).1).1, Finset.mem_univ _⟩)
        (fun F' hF'sub hF'ne => by
          rcases hacyc F' hF'ne (fun e he => by
            have := hF'sub he
            exact ⟨(Finset.mem_product.mp (Finset.mem_filter.mp this).1).1,
              (Finset.mem_filter.mp this).2⟩) with ⟨B, hB, h1⟩ | ⟨j, h1⟩
          · exact Or.inl ⟨B, hB, h1⟩
          · exact Or.inr ⟨j, Finset.mem_univ _, h1⟩)
      rw [hEcard, Finset.card_univ, Fintype.card_fin] at hfb
      omega
    · rw [if_neg hne]; exact Nat.zero_le h
  · intro hh
    by_cases hne : (partsOf E).Nonempty
    · rw [if_pos hne] at hh
      have hparts_le : (partsOf E).card ≤ (activeOf E).card := by
        calc (partsOf E).card = ∑ _B ∈ partsOf E, 1 := by simp
          _ ≤ ∑ B ∈ partsOf E, B.card :=
              Finset.sum_le_sum (fun B hB => by have := card_ge_two_of_mem_parts hB; omega)
          _ = (activeOf E).card := sum_card_partsOf
      have hh_pos : 0 < h := by omega
      let j0 : Fin h := ⟨0, hh_pos⟩
      have hrep_ex : ∀ B : Finset (Fin n), ∃ x : Fin n, B ∈ partsOf E → x ∈ B := by
        intro B
        by_cases hB : B ∈ partsOf E
        · have hpos : 0 < B.card := by have := card_ge_two_of_mem_parts hB; omega
          rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
          exact ⟨x, fun _ => hx⟩
        · exact ⟨⟨0, by
            rcases hne with ⟨B0, hB0⟩
            have hpos : 0 < B0.card := by have := card_ge_two_of_mem_parts hB0; omega
            rcases Finset.card_pos.mp hpos with ⟨x, _⟩
            exact Fin.pos x⟩, fun h => False.elim (hB h)⟩
      choose rep hrep using hrep_ex
      have hrep_inj : ∀ B₁ ∈ partsOf E, ∀ B₂ ∈ partsOf E, rep B₁ = rep B₂ → B₁ = B₂ := by
        intro B₁ hB₁ B₂ hB₂ heq
        by_contra hneB
        exact Finset.disjoint_left.mp (partsOf_pairwiseDisjoint hB₁ hB₂ hneB)
          (hrep B₁ hB₁) (heq ▸ hrep B₂ hB₂)
      set reps : Finset (Fin n) := (partsOf E).image rep with hreps_def
      have hreps_sub : reps ⊆ activeOf E := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨B, hB, rfl⟩
        exact mem_active_of_mem_part hB (hrep B hB)
      have hreps_card : reps.card = (partsOf E).card :=
        Finset.card_image_of_injOn (fun B₁ hB₁ B₂ hB₂ heq => hrep_inj B₁ hB₁ B₂ hB₂ heq)
      set rest : Finset (Fin n) := activeOf E \ reps with hrest_def
      have hrest_card : rest.card = (activeOf E).card - (partsOf E).card := by
        rw [Finset.card_sdiff_of_subset hreps_sub, hreps_card]
      have hrest_lt : rest.card + 1 ≤ h := by omega
      let erest : {x // x ∈ rest} ≃ Fin rest.card := Fintype.equivFinOfCardEq (Fintype.card_coe rest)
      let slotOf : Fin n → Fin h := fun x =>
        if hx : x ∈ rest then ⟨(erest ⟨x, hx⟩).val + 1, by have := (erest ⟨x, hx⟩).isLt; omega⟩
        else j0
      let P : Fin h → Finset (Fin n) := fun j => (activeOf E).filter (fun x => slotOf x = j)
      have hslot_inj_rest : ∀ x ∈ rest, ∀ y ∈ rest, slotOf x = slotOf y → x = y := by
        intro x hx y hy hxy
        simp only [slotOf, dif_pos hx, dif_pos hy, Fin.mk.injEq, Nat.add_right_cancel_iff] at hxy
        have heq : erest ⟨x, hx⟩ = erest ⟨y, hy⟩ := Fin.ext hxy
        exact congrArg Subtype.val (erest.injective heq)
      have hslot_ne0_rest : ∀ x ∈ rest, slotOf x ≠ j0 := by
        intro x hx heq
        simp only [slotOf, dif_pos hx, j0, Fin.mk.injEq] at heq
        omega
      have hslot_eq0_rep : ∀ B ∈ partsOf E, slotOf (rep B) = j0 := by
        intro B hB
        have hnot : rep B ∉ rest := by
          simp only [hrest_def, Finset.mem_sdiff, not_and, not_not]
          intro _
          exact Finset.mem_image_of_mem rep hB
        simp [slotOf, hnot]
      have hrest_of_ne_rep : ∀ B ∈ partsOf E, ∀ x ∈ B, x ≠ rep B → x ∈ rest := by
        intro B hB x hx hxne
        refine Finset.mem_sdiff.mpr ⟨mem_active_of_mem_part hB hx, ?_⟩
        intro hxrep
        rcases Finset.mem_image.mp hxrep with ⟨B', hB', hBeq⟩
        have hBeq' : B = B' := by
          by_contra hneB
          exact Finset.disjoint_left.mp (partsOf_pairwiseDisjoint hB hB' hneB) hx (hBeq ▸ hrep B' hB')
        subst hBeq'
        exact hxne hBeq.symm
      have hhits1 : ∀ x ∈ activeOf E, (hitsOf P x).card = 1 := by
        intro x hx
        have h1 : hitsOf P x = {slotOf x} := by
          ext j
          simp only [hitsOf, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h.symm
          · rintro rfl; exact ⟨hx, rfl⟩
        rw [h1, Finset.card_singleton]
      have hhits0 : ∀ x, x ∉ activeOf E → (hitsOf P x).card = 0 := by
        intro x hx
        have h1 : hitsOf P x = ∅ := by
          ext j
          simp [hitsOf, P, hx]
        rw [h1, Finset.card_empty]
      have hcostP : costOf P = (activeOf E).card := by
        rw [← sum_hits_card_eq_cost P]
        calc ∑ x : Fin n, (hitsOf P x).card = ∑ x ∈ activeOf E, (hitsOf P x).card := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro x _ hxnot
              exact hhits0 x hxnot
          _ = ∑ _x ∈ activeOf E, 1 := Finset.sum_congr rfl hhits1
          _ = (activeOf E).card := by simp
      have hPsub : ∀ j, P j ⊆ activeOf E := fun j => Finset.filter_subset _ _
      have hBprops : ∀ B ∈ partsOf E, (slotsOf P B).card = B.card ∧ (∀ j, (P j ∩ B).card ≤ 1) ∧
          (3 ≤ B.card → ∀ x ∈ B, (hitsOf P x).card = 1) := by
        intro B hB
        have hslot_inj_B : ∀ x ∈ B, ∀ y ∈ B, slotOf x = slotOf y → x = y := by
          intro x hx y hy hxy
          by_cases hxr : x = rep B <;> by_cases hyr : y = rep B
          · exact hxr.trans hyr.symm
          · subst hxr
            rw [hslot_eq0_rep B hB] at hxy
            exact False.elim (hslot_ne0_rest y (hrest_of_ne_rep B hB y hy hyr) hxy.symm)
          · subst hyr
            rw [hslot_eq0_rep B hB] at hxy
            exact False.elim (hslot_ne0_rest x (hrest_of_ne_rep B hB x hx hxr) hxy)
          · exact hslot_inj_rest x (hrest_of_ne_rep B hB x hx hxr) y (hrest_of_ne_rep B hB y hy hyr) hxy
        have hslots_eq : slotsOf P B = B.image slotOf := by
          ext j
          simp only [slotsOf, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨x, hx⟩
            rcases Finset.mem_inter.mp hx with ⟨hxP, hxB⟩
            exact ⟨x, hxB, (Finset.mem_filter.mp hxP).2⟩
          · rintro ⟨x, hxB, rfl⟩
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨mem_active_of_mem_part hB hxB, rfl⟩, hxB⟩⟩
        have hcap1 : ∀ j, (P j ∩ B).card ≤ 1 := by
          intro j
          by_contra hgt
          rcases Finset.one_lt_card.mp (by omega : 1 < (P j ∩ B).card) with ⟨x, hx, y, hy, hxy⟩
          rcases Finset.mem_inter.mp hx with ⟨hxP, hxB⟩
          rcases Finset.mem_inter.mp hy with ⟨hyP, hyB⟩
          exact hxy (hslot_inj_B x hxB y hyB ((Finset.mem_filter.mp hxP).2.trans (Finset.mem_filter.mp hyP).2.symm))
        refine ⟨?_, hcap1, fun _ x hx => hhits1 x (mem_active_of_mem_part hB hx)⟩
        rw [hslots_eq, Finset.card_image_of_injOn (fun x hx y hy hxy => hslot_inj_B x hx y hy hxy)]
      have hacyc : ∀ F : Finset (Finset (Fin n) × Fin h), F.Nonempty →
          (∀ e ∈ F, e.1 ∈ partsOf E ∧ e.2 ∈ slotsOf P e.1) →
          (∃ B ∈ partsOf E, (F.filter (fun e => e.1 = B)).card = 1) ∨
          ∃ j : Fin h, (F.filter (fun e => e.2 = j)).card = 1 := by
        intro F hFne hFsub
        by_cases hex_ne0 : ∃ e ∈ F, e.2 ≠ j0
        · rcases hex_ne0 with ⟨⟨B₀, j⟩, heF, hjne0⟩
          right
          refine ⟨j, ?_⟩
          have heq_single : F.filter (fun e => e.2 = j) = {(B₀, j)} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨Finset.mem_filter.mpr ⟨heF, rfl⟩, fun ⟨B₁, j₁⟩ he1 => ?_⟩
            rcases Finset.mem_filter.mp he1 with ⟨he1F, hj1eq⟩
            dsimp only at hj1eq
            subst hj1eq
            have hB₀ := (hFsub _ heF).1
            have hB₁ := (hFsub _ he1F).1
            have hslot₀ := (hFsub _ heF).2
            have hslot₁ := (hFsub _ he1F).2
            rcases (by simpa [slotsOf] using hslot₀ : (P j₁ ∩ B₀).Nonempty) with ⟨x₀, hx₀⟩
            rcases (by simpa [slotsOf] using hslot₁ : (P j₁ ∩ B₁).Nonempty) with ⟨x₁, hx₁⟩
            rcases Finset.mem_inter.mp hx₀ with ⟨hx₀P, hx₀B⟩
            rcases Finset.mem_inter.mp hx₁ with ⟨hx₁P, hx₁B⟩
            have hs0 : slotOf x₀ = j₁ := (Finset.mem_filter.mp hx₀P).2
            have hs1 : slotOf x₁ = j₁ := (Finset.mem_filter.mp hx₁P).2
            have hx₀rest : x₀ ∈ rest := by
              by_contra hnot
              have : slotOf x₀ = j0 := by simp [slotOf, hnot]
              exact hjne0 (hs0.symm.trans this)
            have hx₁rest : x₁ ∈ rest := by
              by_contra hnot
              have : slotOf x₁ = j0 := by simp [slotOf, hnot]
              exact hjne0 (hs1.symm.trans this)
            have hxeq : x₀ = x₁ := hslot_inj_rest x₀ hx₀rest x₁ hx₁rest (hs0.trans hs1.symm)
            have hBeq : B₁ = B₀ := by
              by_contra hneB
              exact Finset.disjoint_left.mp (partsOf_pairwiseDisjoint hB₁ hB₀ hneB) hx₁B (hxeq ▸ hx₀B)
            simp [hBeq]
          rw [heq_single, Finset.card_singleton]
        · push Not at hex_ne0
          rcases hFne with ⟨⟨B₀, j₀⟩, heF⟩
          have hj₀eq : j₀ = j0 := hex_ne0 (B₀, j₀) heF
          subst hj₀eq
          left
          refine ⟨B₀, (hFsub _ heF).1, ?_⟩
          have heq_single : F.filter (fun e => e.1 = B₀) = {(B₀, j0)} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨Finset.mem_filter.mpr ⟨heF, rfl⟩, fun ⟨B₁, j₁⟩ he1 => ?_⟩
            rcases Finset.mem_filter.mp he1 with ⟨he1F, hB1eq⟩
            dsimp only at hB1eq
            have hj1 : j₁ = j0 := hex_ne0 (B₁, j₁) he1F
            exact Prod.ext hB1eq hj1
          rw [heq_single, Finset.card_singleton]
      exact ⟨P, part2_backward hPsub hBprops hacyc, hcostP⟩
    · have hparts_empty : partsOf E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hactive_empty : activeOf E = ∅ := by
        rw [← biUnion_partsOf, hparts_empty, Finset.biUnion_empty]
      let P : Fin h → Finset (Fin n) := fun _ => ∅
      have hcostP : costOf P = (activeOf E).card := by
        simp [costOf, P, hactive_empty]
      have hW : worksOf E P := part2_backward
        (fun j => by simp [P])
        (fun B hB => False.elim (by rw [hparts_empty] at hB; exact Finset.notMem_empty B hB))
        (fun F hFne hFsub => by
          rcases hFne with ⟨e, he⟩
          have hB := (hFsub e he).1
          rw [hparts_empty] at hB
          exact False.elim (Finset.notMem_empty _ hB))
      exact ⟨P, hW, hcostP⟩

private def interStd {n : Nat} (A B : Finset (Fin n)) : Finset (Fin n) := A ∩ B

private def diffSlotsStd {n h : Nat} (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n))
    (P : Fin h → Finset (Fin n)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => ((imgOf U π) ∩ P j).card % 2 ≠ ((imgOf U ρ) ∩ P j).card % 2)

private def filt1Std {n h : Nat} (F : Finset (Finset (Fin n) × Fin h)) (B : Finset (Fin n)) :
    Finset (Finset (Fin n) × Fin h) := F.filter (fun e => e.1 = B)

private def filt2Std {n h : Nat} (F : Finset (Finset (Fin n) × Fin h)) (j : Fin h) :
    Finset (Finset (Fin n) × Fin h) := F.filter (fun e => e.2 = j)

end PEqualNP.Outside.L_lib_1716

theorem PEqualNP.Outside.L_lib_1716 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (E : Fin n → Fin n → Prop),
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, E i (π i)
  (∃ π, good π) →
  let share := fun x y : Fin n => ∃ i π ρ, good π ∧ good ρ ∧ π i = x ∧ ρ i = y
  let comp := fun x => Finset.univ.filter (fun y => Relation.ReflTransGen share x y)
  let active := Finset.univ.filter (fun x => 1 < (comp x).card)
  let parts := active.image comp
  let RowSet := Finset (Fin n)
  let image := fun (U : RowSet) (π : Equiv.Perm (Fin n)) => U.image (fun i => π i)
  ∀ h : Nat,
    let cost := fun (P : Fin h → RowSet) => ∑ j, (P j).card
    let works := fun (P : Fin h → RowSet) => ∀ U π ρ, good π → good ρ →
      image U π ≠ image U ρ → 2 ≤ (Finset.univ.filter (fun j =>
        ((image U π) ∩ P j).card % 2 ≠ ((image U ρ) ∩ P j).card % 2)).card
    let slots := fun (P : Fin h → RowSet) (B : RowSet) =>
      Finset.univ.filter (fun j => (P j ∩ B).Nonempty)
    (∀ P, works P → active.card ≤ cost P) ∧
    (∀ P, cost P = active.card →
      (works P ↔ (∀ j, P j ⊆ active) ∧
        (∀ B ∈ parts, (slots P B).card = B.card ∧ (∀ j, (P j ∩ B).card ≤ 1) ∧
          (3 ≤ B.card → ∀ x ∈ B, (Finset.univ.filter (fun j => x ∈ P j)).card = 1)) ∧
        ∀ F : Finset (RowSet × Fin h), F.Nonempty →
          (∀ e ∈ F, e.1 ∈ parts ∧ e.2 ∈ slots P e.1) →
          (∃ B ∈ parts, (F.filter (fun e => e.1 = B)).card = 1) ∨
          ∃ j : Fin h, (F.filter (fun e => e.2 = j)).card = 1)) ∧
    ((∃ P, works P ∧ cost P = active.card) ↔
      (if parts.Nonempty then active.card + 1 - parts.card else 0) ≤ h)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n E good h0 share comp active parts RowSet image h cost works slots
  rcases h0 with ⟨π₀, hπ₀⟩
  have hcomp : ∀ x, comp x = PEqualNP.Outside.L_lib_1716.compOf E x := by
    intro x; ext y
    simp only [comp, PEqualNP.Outside.L_lib_1716.compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hactive : active = PEqualNP.Outside.L_lib_1716.activeOf E := by
    ext x
    simp only [active, PEqualNP.Outside.L_lib_1716.activeOf, Finset.mem_filter, Finset.mem_univ, true_and, hcomp]
  have hparts : parts = PEqualNP.Outside.L_lib_1716.partsOf E := by
    ext B
    simp only [parts, PEqualNP.Outside.L_lib_1716.partsOf, Finset.mem_image, hactive, hcomp]
  have himg : ∀ U π, image U π = PEqualNP.Outside.L_lib_1716.imgOf U π := by
    intro U π; ext y
    simp only [image, PEqualNP.Outside.L_lib_1716.imgOf, Finset.mem_image]
  have hinter : ∀ (A B : Finset (Fin n)), A ∩ B = PEqualNP.Outside.L_lib_1716.interStd A B := by
    intro A B; ext x
    simp only [PEqualNP.Outside.L_lib_1716.interStd, Finset.mem_inter]
  have hworks : ∀ P, works P ↔ PEqualNP.Outside.L_lib_1716.worksOf E P := by
    intro P
    have hfeq : ∀ U π ρ,
        Finset.univ.filter (fun j => ((image U π) ∩ P j).card % 2 ≠ ((image U ρ) ∩ P j).card % 2) =
        PEqualNP.Outside.L_lib_1716.diffSlotsStd U π ρ P := by
      intro U π ρ; ext j
      simp only [PEqualNP.Outside.L_lib_1716.diffSlotsStd, Finset.mem_filter, Finset.mem_univ,
        true_and, himg, hinter]
      rfl
    constructor
    · intro hW U π ρ hπ hρ hne
      have h1 := hW U π ρ hπ hρ (by rw [himg, himg]; exact hne)
      rw [hfeq] at h1
      exact h1
    · intro hW U π ρ hπ hρ hne
      have h1 := hW U π ρ hπ hρ (by rw [← himg, ← himg]; exact hne)
      rw [hfeq]
      exact h1
  have hslots : ∀ P B, slots P B = PEqualNP.Outside.L_lib_1716.slotsOf P B := by
    intro P B; ext j
    simp only [slots, PEqualNP.Outside.L_lib_1716.slotsOf, Finset.mem_filter, Finset.mem_univ, true_and, hinter]
    rfl
  have hhits : ∀ (P : Fin h → RowSet) (x : Fin n),
      Finset.univ.filter (fun j => x ∈ P j) = PEqualNP.Outside.L_lib_1716.hitsOf P x := by
    intro P x; ext j
    simp only [PEqualNP.Outside.L_lib_1716.hitsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfilt1 : ∀ (F : Finset (RowSet × Fin h)) (B : RowSet),
      F.filter (fun e => e.1 = B) = PEqualNP.Outside.L_lib_1716.filt1Std F B := by
    intro F B; ext e
    simp only [PEqualNP.Outside.L_lib_1716.filt1Std, Finset.mem_filter]
  have hfilt2 : ∀ (F : Finset (RowSet × Fin h)) (j : Fin h),
      F.filter (fun e => e.2 = j) = PEqualNP.Outside.L_lib_1716.filt2Std F j := by
    intro F j; ext e
    simp only [PEqualNP.Outside.L_lib_1716.filt2Std, Finset.mem_filter]
  refine ⟨?_, ?_, ?_⟩
  · intro P hW
    rw [hactive]
    exact PEqualNP.Outside.L_lib_1716.part1 hπ₀ ((hworks P).mp hW)
  · intro P hcost
    rw [hworks P, hactive, hparts]
    rw [hactive] at hcost
    have hcost' : PEqualNP.Outside.L_lib_1716.costOf P = (PEqualNP.Outside.L_lib_1716.activeOf E).card := hcost
    constructor
    · intro hW
      rcases PEqualNP.Outside.L_lib_1716.part2_forward hπ₀ hcost' hW with ⟨h1, h2, h3⟩
      refine ⟨h1, fun B hB => ?_, fun F hFne hFsub => ?_⟩
      · rcases h2 B hB with ⟨hs, hc, h3c⟩
        refine ⟨by rw [hslots]; exact hs, fun j => by rw [hinter]; exact hc j,
          fun hB3 x hx => by rw [hhits]; exact h3c hB3 x hx⟩
      · rcases h3 F hFne (fun e he => by
          rcases hFsub e he with ⟨he1, he2⟩
          exact ⟨he1, by rw [← hslots]; exact he2⟩) with ⟨B, hB, h1B⟩ | ⟨j, h1j⟩
        · exact Or.inl ⟨B, hB, by rw [hfilt1]; exact h1B⟩
        · exact Or.inr ⟨j, by rw [hfilt2]; exact h1j⟩
    · rintro ⟨h1, h2, h3⟩
      refine PEqualNP.Outside.L_lib_1716.part2_backward h1 (fun B hB => ?_) (fun F hFne hFsub => ?_)
      · rcases h2 B hB with ⟨hs, hc, h3c⟩
        refine ⟨by rw [← hslots]; exact hs, fun j => by have hcj := hc j; rw [hinter] at hcj; exact hcj,
          fun hB3 x hx => by have hx1 := h3c hB3 x hx; rw [hhits] at hx1; exact hx1⟩
      · rcases h3 F hFne (fun e he => by
          rcases hFsub e he with ⟨he1, he2⟩
          exact ⟨he1, by rw [hslots]; exact he2⟩) with ⟨B, hB, h1B⟩ | ⟨j, h1j⟩
        · rw [hfilt1] at h1B; exact Or.inl ⟨B, hB, h1B⟩
        · rw [hfilt2] at h1j; exact Or.inr ⟨j, h1j⟩
  · rw [hactive, hparts]
    have hex : (∃ P : Fin h → RowSet, works P ∧ cost P = (PEqualNP.Outside.L_lib_1716.activeOf E).card) ↔
        (∃ P : Fin h → Finset (Fin n), PEqualNP.Outside.L_lib_1716.worksOf E P ∧
          PEqualNP.Outside.L_lib_1716.costOf P = (PEqualNP.Outside.L_lib_1716.activeOf E).card) := by
      constructor <;> rintro ⟨P, hW, hc⟩
      · exact ⟨P, (hworks P).mp hW, hc⟩
      · exact ⟨P, (hworks P).mpr hW, hc⟩
    rw [hex]
    convert PEqualNP.Outside.L_lib_1716.part3 (h := h) hπ₀ using 2
    split_ifs <;> rfl
