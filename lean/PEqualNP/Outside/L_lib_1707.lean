import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1707_aux

open Finset Polynomial

lemma states_mono {α : Type*} [DecidableEq α] [DecidableEq (Finset α)]
    [Fintype (Equiv.Perm α)] (U : Finset α)
    (E1 E2 : α → α → Prop)
    [DecidablePred (fun π : Equiv.Perm α => ∀ i, E1 i (π i))]
    [DecidablePred (fun π : Equiv.Perm α => ∀ i, E2 i (π i))]
    (hE : ∀ i j, E1 i j → E2 i j) :
    (Finset.univ.filter (fun π : Equiv.Perm α => ∀ i, E1 i (π i))).image
        (fun π => U.image (fun i => π i)) ⊆
      (Finset.univ.filter (fun π : Equiv.Perm α => ∀ i, E2 i (π i))).image
        (fun π => U.image (fun i => π i)) := by
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨π, hπ, rfl⟩
  refine Finset.mem_image.mpr ⟨π, ?_, rfl⟩
  rw [Finset.mem_filter] at hπ ⊢
  exact ⟨Finset.mem_univ _, fun i => hE i (π i) (hπ.2 i)⟩

lemma sdiff_card_eq_of_card_eq {α : Type*} [DecidableEq α]
    {U S : Finset α} (hcard : U.card = S.card) :
    (U \ S).card = (S \ U).card := by
  have h1 : (U \ S).card + (U ∩ S).card = U.card := Finset.card_sdiff_add_card_inter U S
  have h2 : (S \ U).card + (S ∩ U).card = S.card := Finset.card_sdiff_add_card_inter S U
  rw [Finset.inter_comm] at h2
  omega

lemma equiv_of_card_eq {α : Type*} [DecidableEq α]
    {A B : Finset α} (hcard : A.card = B.card) :
    Nonempty (A ≃ B) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp [hcard]

abbrev fitsPred {α : Type*} (H : α → α → Prop)
    (A B : Finset α) (forward : Bool) : Prop :=
  ∃ f : α → α, Set.InjOn f (↑A : Set α) ∧
    ∀ i ∈ A, f i ∈ B ∧ (if forward then H i (f i) else H (f i) i)

lemma small_iff {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq (Finset α)]
    [Fintype (Equiv.Perm α)] (U : Finset α) (H : α → α → Prop)
    (hH : ∀ i j, H i j → i ∈ U ∧ j ∉ U)
    [DecidablePred (fun π : Equiv.Perm α => ∀ i, i = π i ∨ H i (π i) ∨ H (π i) i)]
    (S : Finset α) :
    S ∈ (Finset.univ.filter (fun π : Equiv.Perm α =>
        ∀ i, i = π i ∨ H i (π i) ∨ H (π i) i)).image
        (fun π => U.image (fun i => π i)) ↔
      (U \ S).card = (S \ U).card ∧ fitsPred H (U \ S) (S \ U) true := by
  set A := U \ S
  set B := S \ U
  constructor
  · intro hS
    rcases Finset.mem_image.mp hS with ⟨π, hπ, himg⟩
    rw [Finset.mem_filter] at hπ
    have hcardU : U.card = S.card := by
      rw [← himg, Finset.card_image_of_injective U π.injective]
    refine ⟨sdiff_card_eq_of_card_eq hcardU, π, ?_, ?_⟩
    · intro x _ y _ hxy
      exact π.injective hxy
    · intro i hi
      have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hπiS : π i ∈ S := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ hiU
      have hsm := hπ.2 i
      rcases hsm with heq | (h1 | h2)
      · exact False.elim (hiS (heq ▸ hπiS))
      · exact ⟨Finset.mem_sdiff.mpr ⟨hπiS, (hH i (π i) h1).2⟩, by simpa using h1⟩
      · exact False.elim ((hH (π i) i h2).2 hiU)
  · rintro ⟨hcard, f, hinj, hf⟩
    have hf' : ∀ i ∈ A, f i ∈ B ∧ H i (f i) := by
      intro i hi
      have h := hf i hi
      exact ⟨h.1, by simpa using h.2⟩
    have hsub : A.image f ⊆ B := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact (hf' x hx).1
    have hcardimg : (A.image f).card = B.card := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    have himgB : A.image f = B := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardimg.symm)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_sdiff.mp hxA).1
    let eAB : A ≃ B := Equiv.ofBijective
      (fun a : A => ⟨f a.1, (hf' a.1 a.2).1⟩)
      ⟨fun a1 a2 h => by
        apply Subtype.ext
        exact hinj a1.2 a2.2 (congrArg Subtype.val h),
       fun b => by
        have hb : b.1 ∈ A.image f := himgB.symm ▸ b.2
        rcases Finset.mem_image.mp hb with ⟨a, ha, hfa⟩
        exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
    let g : α → α := fun x =>
      if hxA : x ∈ A then f x
      else if hxB : x ∈ B then (eAB.symm ⟨x, hxB⟩).1
      else x
    have hgA : ∀ {x}, (hx : x ∈ A) → g x = f x := fun hx => dif_pos hx
    have hgB : ∀ {x}, x ∉ A → (hx : x ∈ B) → g x = (eAB.symm ⟨x, hx⟩).1 :=
      fun hxA hxB => by dsimp only [g]; rw [dif_neg hxA, dif_pos hxB]
    have hgO : ∀ {x}, x ∉ A → x ∉ B → g x = x :=
      fun hxA hxB => by dsimp only [g]; rw [dif_neg hxA, dif_neg hxB]
    have hinv : Function.Involutive g := by
      intro x
      by_cases hxA : x ∈ A
      · rw [hgA hxA]
        have hfxB : f x ∈ B := (hf' x hxA).1
        have hfxA : f x ∉ A := Finset.disjoint_right.mp hdisj hfxB
        rw [hgB hfxA hfxB]
        exact congrArg Subtype.val (eAB.symm_apply_apply ⟨x, hxA⟩)
      · by_cases hxB : x ∈ B
        · rw [hgB hxA hxB]
          have haA : (eAB.symm ⟨x, hxB⟩).1 ∈ A := (eAB.symm ⟨x, hxB⟩).2
          rw [hgA haA]
          exact congrArg Subtype.val (eAB.apply_symm_apply ⟨x, hxB⟩)
        · rw [hgO hxA hxB, hgO hxA hxB]
    let π : Equiv.Perm α := hinv.toPerm g
    refine Finset.mem_image.mpr ⟨π, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      change i = g i ∨ H i (g i) ∨ H (g i) i
      by_cases hiA : i ∈ A
      · rw [hgA hiA]
        exact Or.inr (Or.inl (hf' i hiA).2)
      · by_cases hiB : i ∈ B
        · rw [hgB hiA hiB]
          set a := eAB.symm ⟨i, hiB⟩
          have hfa : f a.1 = i := congrArg Subtype.val (eAB.apply_symm_apply ⟨i, hiB⟩)
          have hHa : H a.1 (f a.1) := (hf' a.1 a.2).2
          rw [hfa] at hHa
          exact Or.inr (Or.inr hHa)
        · rw [hgO hiA hiB]
          exact Or.inl rfl
    · ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hiU, rfl⟩
        change g i ∈ S
        by_cases hiA : i ∈ A
        · rw [hgA hiA]
          exact (Finset.mem_sdiff.mp (hf' i hiA).1).1
        · have hiS : i ∈ S := by
            by_contra h
            exact hiA (Finset.mem_sdiff.mpr ⟨hiU, h⟩)
          have hiB : i ∉ B := fun hb => (Finset.mem_sdiff.mp hb).2 hiU
          rw [hgO hiA hiB]
          exact hiS
      · intro hyS
        by_cases hyU : y ∈ U
        · have hyA : y ∉ A := fun ha => (Finset.mem_sdiff.mp ha).2 hyS
          have hyB : y ∉ B := fun hb => (Finset.mem_sdiff.mp hb).2 hyU
          refine ⟨y, hyU, ?_⟩
          change g y = y
          exact hgO hyA hyB
        · have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨hyS, hyU⟩
          set a := eAB.symm ⟨y, hyB⟩
          refine ⟨a.1, (Finset.mem_sdiff.mp a.2).1, ?_⟩
          change g a.1 = y
          rw [hgA a.2]
          exact congrArg Subtype.val (eAB.apply_symm_apply ⟨y, hyB⟩)

lemma large_iff {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq (Finset α)]
    [Fintype (Equiv.Perm α)] (U : Finset α) (H : α → α → Prop)
    (hH : ∀ i j, H i j → i ∈ U ∧ j ∉ U)
    [DecidablePred (fun π : Equiv.Perm α =>
      ∀ i, (i ∈ U ↔ π i ∈ U) ∨ H i (π i) ∨ H (π i) i)]
    (S : Finset α) :
    S ∈ (Finset.univ.filter (fun π : Equiv.Perm α =>
        ∀ i, (i ∈ U ↔ π i ∈ U) ∨ H i (π i) ∨ H (π i) i)).image
        (fun π => U.image (fun i => π i)) ↔
      (U \ S).card = (S \ U).card ∧
        fitsPred H (U \ S) (Finset.univ \ U) true ∧ fitsPred H (S \ U) U false := by
  set A := U \ S
  set B := S \ U
  constructor
  · intro hS
    rcases Finset.mem_image.mp hS with ⟨π, hπ, himg⟩
    rw [Finset.mem_filter] at hπ
    have hcardU : U.card = S.card := by
      rw [← himg, Finset.card_image_of_injective U π.injective]
    refine ⟨sdiff_card_eq_of_card_eq hcardU, ⟨π.symm, ?_, ?_⟩, ⟨π.symm, ?_, ?_⟩⟩
    · intro x _ y _ hxy
      exact π.symm.injective hxy
    · intro i hi
      have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hkU : π.symm i ∉ U := by
        intro hk
        apply hiS
        rw [← himg]
        exact Finset.mem_image.mpr ⟨π.symm i, hk, π.apply_symm_apply i⟩
      have hlg := hπ.2 (π.symm i)
      rw [π.apply_symm_apply] at hlg
      rcases hlg with hiff | (h1 | h2)
      · exact False.elim (hkU (hiff.mpr hiU))
      · exact False.elim (hkU (hH _ _ h1).1)
      · exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkU⟩, by simpa using h2⟩
    · intro x _ y _ hxy
      exact π.symm.injective hxy
    · intro j hj
      have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
      have hjU : j ∉ U := (Finset.mem_sdiff.mp hj).2
      have hkU : π.symm j ∈ U := by
        rw [← himg] at hjS
        rcases Finset.mem_image.mp hjS with ⟨i, hiU, rfl⟩
        simpa using hiU
      have hlg := hπ.2 (π.symm j)
      rw [π.apply_symm_apply] at hlg
      rcases hlg with hiff | (h1 | h2)
      · exact False.elim (hjU (hiff.mp hkU))
      · exact ⟨hkU, by simpa using h1⟩
      · exact False.elim (hjU (hH _ _ h2).1)
  · rintro ⟨hcard, ⟨f1, hinj1, hf1⟩, ⟨f2, hinj2, hf2⟩⟩
    have hf1' : ∀ i ∈ A, f1 i ∈ Finset.univ \ U ∧ H i (f1 i) := by
      intro i hi
      have h := hf1 i hi
      exact ⟨h.1, by simpa using h.2⟩
    have hf2' : ∀ j ∈ B, f2 j ∈ U ∧ H (f2 j) j := by
      intro j hj
      have h := hf2 j hj
      exact ⟨h.1, by simpa using h.2⟩
    set T1 := A.image f1
    set T2 := B.image f2
    have hT1sub : T1 ⊆ Finset.univ \ U := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact (hf1' a ha).1
    have hT2sub : T2 ⊆ U := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact (hf2' b hb).1
    have hT1card : T1.card = A.card := Finset.card_image_of_injOn hinj1
    have hT2card : T2.card = B.card := Finset.card_image_of_injOn hinj2
    let e1 : A ≃ T1 := Equiv.ofBijective
      (fun a : A => ⟨f1 a.1, Finset.mem_image_of_mem _ a.2⟩)
      ⟨fun a1 a2 h => Subtype.ext (hinj1 a1.2 a2.2 (congrArg Subtype.val h)),
       fun t => by
        rcases Finset.mem_image.mp t.2 with ⟨a, ha, hfa⟩
        exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
    let e2 : B ≃ T2 := Equiv.ofBijective
      (fun b : B => ⟨f2 b.1, Finset.mem_image_of_mem _ b.2⟩)
      ⟨fun b1 b2 h => Subtype.ext (hinj2 b1.2 b2.2 (congrArg Subtype.val h)),
       fun t => by
        rcases Finset.mem_image.mp t.2 with ⟨b, hb, hfb⟩
        exact ⟨⟨b, hb⟩, Subtype.ext hfb⟩⟩
    have hcardUrem : (U \ T2).card = (U ∩ S).card := by
      have h1 : (U \ T2).card + T2.card = U.card := Finset.card_sdiff_add_card_eq_card hT2sub
      have h2 : A.card + (U ∩ S).card = U.card := Finset.card_sdiff_add_card_inter U S
      omega
    have hcardUcrem : ((Finset.univ \ U) \ T1).card = ((Finset.univ \ U) \ B).card := by
      have hBsub : B ⊆ Finset.univ \ U := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
      have h1 : ((Finset.univ \ U) \ T1).card + T1.card = (Finset.univ \ U).card :=
        Finset.card_sdiff_add_card_eq_card hT1sub
      have h2 : ((Finset.univ \ U) \ B).card + B.card = (Finset.univ \ U).card :=
        Finset.card_sdiff_add_card_eq_card hBsub
      omega
    obtain ⟨eU⟩ := equiv_of_card_eq hcardUrem
    obtain ⟨eUc⟩ := equiv_of_card_eq hcardUcrem
    let g : α → α := fun x =>
      if hxT2 : x ∈ T2 then (e2.symm ⟨x, hxT2⟩).1
      else if hxU : x ∈ U then (eU ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxT2⟩⟩).1
      else if hxT1 : x ∈ T1 then (e1.symm ⟨x, hxT1⟩).1
      else (eUc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩, hxT1⟩⟩).1
    let ginv : α → α := fun y =>
      if hyB : y ∈ B then (e2 ⟨y, hyB⟩).1
      else if hyUS : y ∈ U ∩ S then (eU.symm ⟨y, hyUS⟩).1
      else if hyA : y ∈ A then (e1 ⟨y, hyA⟩).1
      else (eUc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        intro hyU
        by_cases hyS : y ∈ S
        · exact hyUS (Finset.mem_inter.mpr ⟨hyU, hyS⟩)
        · exact hyA (Finset.mem_sdiff.mpr ⟨hyU, hyS⟩)⟩, hyB⟩⟩).1
    have hg1 : ∀ {x}, (hx : x ∈ T2) → g x = (e2.symm ⟨x, hx⟩).1 := fun hx => dif_pos hx
    have hg2 : ∀ {x}, (hx1 : x ∉ T2) → (hx2 : x ∈ U) →
        g x = (eU ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).1 :=
      fun hx1 hx2 => by dsimp only [g]; rw [dif_neg hx1, dif_pos hx2]
    have hg3 : ∀ {x}, (hx1 : x ∉ T2) → (hx2 : x ∉ U) → (hx3 : x ∈ T1) →
        g x = (e1.symm ⟨x, hx3⟩).1 :=
      fun hx1 hx2 hx3 => by dsimp only [g]; rw [dif_neg hx1, dif_neg hx2, dif_pos hx3]
    have hg4 : ∀ {x}, (hx1 : x ∉ T2) → (hx2 : x ∉ U) → (hx3 : x ∉ T1) →
        g x = (eUc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩, hx3⟩⟩).1 :=
      fun hx1 hx2 hx3 => by dsimp only [g]; rw [dif_neg hx1, dif_neg hx2, dif_neg hx3]
    have hgi1 : ∀ {y}, (hy : y ∈ B) → ginv y = (e2 ⟨y, hy⟩).1 := fun hy => dif_pos hy
    have hgi2 : ∀ {y}, (hy1 : y ∉ B) → (hy2 : y ∈ U ∩ S) →
        ginv y = (eU.symm ⟨y, hy2⟩).1 :=
      fun hy1 hy2 => by dsimp only [ginv]; rw [dif_neg hy1, dif_pos hy2]
    have hgi3 : ∀ {y}, (hy1 : y ∉ B) → (hy2 : y ∉ U ∩ S) → (hy3 : y ∈ A) →
        ginv y = (e1 ⟨y, hy3⟩).1 :=
      fun hy1 hy2 hy3 => by dsimp only [ginv]; rw [dif_neg hy1, dif_neg hy2, dif_pos hy3]
    have hgi4 : ∀ {y}, (hy1 : y ∉ B) → (hy2 : y ∉ U ∩ S) → (hy3 : y ∉ A) → (hyU : y ∉ U) →
        ginv y = (eUc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyU⟩, hy1⟩⟩).1 :=
      fun hy1 hy2 hy3 _ => by dsimp only [ginv]; rw [dif_neg hy1, dif_neg hy2, dif_neg hy3]
    have hleft : Function.LeftInverse ginv g := by
      intro x
      by_cases hxT2 : x ∈ T2
      · rw [hg1 hxT2, hgi1 (e2.symm ⟨x, hxT2⟩).2]
        exact congrArg Subtype.val (e2.apply_symm_apply ⟨x, hxT2⟩)
      · by_cases hxU : x ∈ U
        · rw [hg2 hxT2 hxU]
          set y := eU ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxT2⟩⟩
          have hyUS : y.1 ∈ U ∩ S := y.2
          have hyB : y.1 ∉ B := fun hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp hyUS).1
          rw [hgi2 hyB hyUS]
          exact congrArg Subtype.val (eU.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxT2⟩⟩)
        · by_cases hxT1 : x ∈ T1
          · rw [hg3 hxT2 hxU hxT1]
            set a := e1.symm ⟨x, hxT1⟩
            have haA : a.1 ∈ A := a.2
            have haB : a.1 ∉ B := fun hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp haA).1
            have haUS : a.1 ∉ U ∩ S := fun h => (Finset.mem_sdiff.mp haA).2 (Finset.mem_inter.mp h).2
            rw [hgi3 haB haUS haA]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨x, hxT1⟩)
          · rw [hg4 hxT2 hxU hxT1]
            set z := eUc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩, hxT1⟩⟩
            have hz1 : z.1 ∈ (Finset.univ \ U) \ B := z.2
            have hzB : z.1 ∉ B := (Finset.mem_sdiff.mp hz1).2
            have hzU : z.1 ∉ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz1).1).2
            have hzUS : z.1 ∉ U ∩ S := fun h => hzU (Finset.mem_inter.mp h).1
            have hzA : z.1 ∉ A := fun h => hzU (Finset.mem_sdiff.mp h).1
            rw [hgi4 hzB hzUS hzA hzU]
            exact congrArg Subtype.val
              (eUc.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩, hxT1⟩⟩)
    have hright : Function.RightInverse ginv g := by
      intro y
      by_cases hyB : y ∈ B
      · rw [hgi1 hyB, hg1 (e2 ⟨y, hyB⟩).2]
        exact congrArg Subtype.val (e2.symm_apply_apply ⟨y, hyB⟩)
      · by_cases hyUS : y ∈ U ∩ S
        · rw [hgi2 hyB hyUS]
          set x := eU.symm ⟨y, hyUS⟩
          have hxU : x.1 ∈ U := (Finset.mem_sdiff.mp x.2).1
          have hxT2 : x.1 ∉ T2 := (Finset.mem_sdiff.mp x.2).2
          rw [hg2 hxT2 hxU]
          exact congrArg Subtype.val (eU.apply_symm_apply ⟨y, hyUS⟩)
        · by_cases hyA : y ∈ A
          · rw [hgi3 hyB hyUS hyA]
            set t := e1 ⟨y, hyA⟩
            have htT1 : t.1 ∈ T1 := t.2
            have htU : t.1 ∉ U := (Finset.mem_sdiff.mp (hT1sub htT1)).2
            have htT2 : t.1 ∉ T2 := fun h => htU (hT2sub h)
            rw [hg3 htT2 htU htT1]
            exact congrArg Subtype.val (e1.symm_apply_apply ⟨y, hyA⟩)
          · have hyU : y ∉ U := by
              intro h
              by_cases hyS : y ∈ S
              · exact hyUS (Finset.mem_inter.mpr ⟨h, hyS⟩)
              · exact hyA (Finset.mem_sdiff.mpr ⟨h, hyS⟩)
            rw [hgi4 hyB hyUS hyA hyU]
            set x := eUc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyU⟩, hyB⟩⟩
            have hxT1 : x.1 ∉ T1 := (Finset.mem_sdiff.mp x.2).2
            have hxU : x.1 ∉ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2
            have hxT2 : x.1 ∉ T2 := fun h => hxU (hT2sub h)
            rw [hg4 hxT2 hxU hxT1]
            exact congrArg Subtype.val
              (eUc.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyU⟩, hyB⟩⟩)
    let π : Equiv.Perm α := ⟨g, ginv, hleft, hright⟩
    refine Finset.mem_image.mpr ⟨π, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      change (i ∈ U ↔ g i ∈ U) ∨ H i (g i) ∨ H (g i) i
      by_cases hiT2 : i ∈ T2
      · rw [hg1 hiT2]
        set b := e2.symm ⟨i, hiT2⟩
        have hfb : f2 b.1 = i := congrArg Subtype.val (e2.apply_symm_apply ⟨i, hiT2⟩)
        have hHb : H (f2 b.1) b.1 := (hf2' b.1 b.2).2
        rw [hfb] at hHb
        exact Or.inr (Or.inl hHb)
      · by_cases hiU : i ∈ U
        · rw [hg2 hiT2 hiU]
          have hmem : (eU ⟨i, Finset.mem_sdiff.mpr ⟨hiU, hiT2⟩⟩).1 ∈ U :=
            (Finset.mem_inter.mp (eU ⟨i, Finset.mem_sdiff.mpr ⟨hiU, hiT2⟩⟩).2).1
          exact Or.inl ⟨fun _ => hmem, fun _ => hiU⟩
        · by_cases hiT1 : i ∈ T1
          · rw [hg3 hiT2 hiU hiT1]
            set a := e1.symm ⟨i, hiT1⟩
            have hfa : f1 a.1 = i := congrArg Subtype.val (e1.apply_symm_apply ⟨i, hiT1⟩)
            have hHa : H a.1 (f1 a.1) := (hf1' a.1 a.2).2
            rw [hfa] at hHa
            exact Or.inr (Or.inr hHa)
          · rw [hg4 hiT2 hiU hiT1]
            have hmem : (eUc ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiU⟩, hiT1⟩⟩).1 ∉ U :=
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
                (eUc ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiU⟩, hiT1⟩⟩).2).1).2
            exact Or.inl ⟨fun h => False.elim (hiU h), fun h => False.elim (hmem h)⟩
    · ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hiU, rfl⟩
        change g i ∈ S
        by_cases hiT2 : i ∈ T2
        · rw [hg1 hiT2]
          exact (Finset.mem_sdiff.mp (e2.symm ⟨i, hiT2⟩).2).1
        · rw [hg2 hiT2 hiU]
          exact (Finset.mem_inter.mp (eU ⟨i, Finset.mem_sdiff.mpr ⟨hiU, hiT2⟩⟩).2).2
      · intro hyS
        by_cases hyU : y ∈ U
        · have hyUS : y ∈ U ∩ S := Finset.mem_inter.mpr ⟨hyU, hyS⟩
          have hyB : y ∉ B := fun h => (Finset.mem_sdiff.mp h).2 hyU
          refine ⟨ginv y, ?_, hright y⟩
          rw [hgi2 hyB hyUS]
          exact (Finset.mem_sdiff.mp (eU.symm ⟨y, hyUS⟩).2).1
        · have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨hyS, hyU⟩
          refine ⟨ginv y, ?_, hright y⟩
          rw [hgi1 hyB]
          exact hT2sub (e2 ⟨y, hyB⟩).2

lemma konig_matching {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (H : α → α → Prop) (c : ℕ)
    (hH : ∀ i j, H i j → i ∈ U ∧ j ∉ U)
    (hmin : ∀ C : Finset α, (∀ i ∈ U, ∀ j, j ∉ U → H i j → i ∈ C ∨ j ∈ C) → c ≤ C.card) :
    ∃ A ⊆ U, A.card = c ∧ ∃ f : α → α, Set.InjOn f (↑A : Set α) ∧
      ∀ i ∈ A, f i ∉ U ∧ H i (f i) := by
  classical
  have hcU : c ≤ U.card := hmin U (fun i hi _ _ _ => Or.inl hi)
  set k := U.card - c
  let t : U → Finset (Sum α (Fin k)) := fun u =>
    (Finset.univ.filter (fun j => j ∉ U ∧ H u.1 j)).image Sum.inl ∪
      (Finset.univ : Finset (Fin k)).image Sum.inr
  have hall : ∀ s : Finset U, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · set S : Finset α := s.image Subtype.val
      have hSU : S ⊆ U := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact u.2
      have hScard : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      set N : Finset α := Finset.univ.filter (fun j => j ∉ U ∧ ∃ i ∈ S, H i j)
      have hsub : N.image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr ⊆ s.biUnion t := by
        intro y hy
        rw [Finset.mem_biUnion]
        rcases Finset.mem_union.mp hy with hyL | hyR
        · rcases Finset.mem_image.mp hyL with ⟨j, hjN, rfl⟩
          rcases (Finset.mem_filter.mp hjN).2 with ⟨hjU, i, hiS, hij⟩
          rcases Finset.mem_image.mp hiS with ⟨u, hus, rfl⟩
          refine ⟨u, hus, Finset.mem_union_left _ ?_⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjU, hij⟩, rfl⟩
        · rcases hs with ⟨u, hus⟩
          exact ⟨u, hus, Finset.mem_union_right _ hyR⟩
      have hdisj : Disjoint (N.image Sum.inl) ((Finset.univ : Finset (Fin k)).image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro y hL hR
        rcases Finset.mem_image.mp hL with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hR with ⟨_, _, h⟩
        cases h
      have hcard_union : (N.image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr).card =
          N.card + k := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin]
      have hcov : ∀ i ∈ U, ∀ j, j ∉ U → H i j → i ∈ (U \ S) ∪ N ∨ j ∈ (U \ S) ∪ N := by
        intro i hiU j hjU hij
        by_cases hiS : i ∈ S
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjU, i, hiS, hij⟩))
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiU, hiS⟩))
      have hc_le : c ≤ ((U \ S) ∪ N).card := hmin _ hcov
      have hu_le : ((U \ S) ∪ N).card ≤ (U \ S).card + N.card := Finset.card_union_le _ _
      have hsdiff : (U \ S).card + S.card = U.card := Finset.card_sdiff_add_card_eq_card hSU
      have hbi : N.card + k ≤ (s.biUnion t).card := by
        rw [← hcard_union]
        exact Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  set good : Finset U := Finset.univ.filter (fun u : U => ∃ j : α, g u = Sum.inl j)
  set bad : Finset U := Finset.univ.filter (fun u : U => ∃ r : Fin k, g u = Sum.inr r)
  have hgb_disj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨j, hj⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨r, hr⟩
    rw [hj] at hr
    cases hr
  have hgb_union : good ∪ bad = Finset.univ := by
    ext u
    simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases h : g u with
    | inl j => exact Or.inl ⟨j, rfl⟩
    | inr r => exact Or.inr ⟨r, rfl⟩
  have hbad_le : bad.card ≤ k := by
    have hsub : bad.image g ⊆ (Finset.univ : Finset (Fin k)).image Sum.inr := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨r, hr⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr.symm⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hginj,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hsum : good.card + bad.card = U.card := by
    rw [← Finset.card_union_of_disjoint hgb_disj, hgb_union, Finset.card_univ, Fintype.card_coe]
  have hgood_ge : c ≤ good.card := by omega
  obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hgood_ge
  set A : Finset α := G.image Subtype.val
  have hAU : A ⊆ U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact u.2
  have hAcard : A.card = c := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hGcard]
  let f : α → α := fun a =>
    if ha : a ∈ U then
      if h : ∃ j : α, g ⟨a, ha⟩ = Sum.inl j then Classical.choose h else a
    else a
  have hf_spec : ∀ (a : α) (ha : a ∈ A), g ⟨a, hAU ha⟩ = Sum.inl (f a) := by
    intro a ha
    have haU : a ∈ U := hAU ha
    rcases Finset.mem_image.mp ha with ⟨u, huG, rfl⟩
    have hu_good : u ∈ good := hGsub huG
    have hex : ∃ j : α, g u = Sum.inl j := (Finset.mem_filter.mp hu_good).2
    have heq : (⟨u.1, haU⟩ : U) = u := Subtype.ext rfl
    dsimp only [f]
    rw [dif_pos haU]
    have hex' : ∃ j : α, g ⟨u.1, haU⟩ = Sum.inl j := heq.symm ▸ hex
    rw [dif_pos hex']
    exact Classical.choose_spec hex'
  refine ⟨A, hAU, hAcard, f, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ A := hx
    have hy' : y ∈ A := hy
    have h1 := hf_spec x hx'
    have h2 := hf_spec y hy'
    rw [hxy, ← h2] at h1
    exact congrArg Subtype.val (hginj h1)
  · intro a ha
    have haU : a ∈ U := hAU ha
    have h1 := hf_spec a ha
    have hmem : Sum.inl (f a) ∈ t ⟨a, haU⟩ := h1 ▸ hg ⟨a, haU⟩
    rcases Finset.mem_union.mp hmem with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨j, hj, hinj⟩
      injection hinj with hjf
      subst hjf
      exact (Finset.mem_filter.mp hj).2
    · rcases Finset.mem_image.mp hR with ⟨_, _, h⟩
      cases h

lemma lower_bound_of_eligible {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq (Finset α)]
    [Fintype (Equiv.Perm α)] (E : α → α → Prop) (U : Finset α) (c : ℕ)
    [DecidablePred (fun π : Equiv.Perm α => ∀ i, E i (π i))]
    (hrefl : ∀ i, E i i) (hsym : ∀ i j, E i j → E j i)
    (hmin : ∀ C : Finset α, (∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C) → c ≤ C.card) :
    2 ^ c ≤ ((Finset.univ.filter (fun π : Equiv.Perm α => ∀ i, E i (π i))).image
      (fun π => U.image (fun i => π i))).card := by
  let H : α → α → Prop := fun i j => i ∈ U ∧ j ∉ U ∧ E i j
  letI : DecidablePred (fun π : Equiv.Perm α => ∀ i, i = π i ∨ H i (π i) ∨ H (π i) i) :=
    Classical.decPred _
  have hH : ∀ i j, H i j → i ∈ U ∧ j ∉ U := fun _ _ h => ⟨h.1, h.2.1⟩
  have hminH : ∀ C : Finset α, (∀ i ∈ U, ∀ j, j ∉ U → H i j → i ∈ C ∨ j ∈ C) → c ≤ C.card := by
    intro C hC
    exact hmin C (fun i hi j hj hij => hC i hi j hj ⟨hi, hj, hij⟩)
  obtain ⟨A, hAU, hAcard, f, hinj, hf⟩ := konig_matching U H c hH hminH
  have hsmallE : ∀ i j, (i = j ∨ H i j ∨ H j i) → E i j := by
    intro i j h
    rcases h with rfl | (h1 | h2)
    · exact hrefl i
    · exact h1.2.2
    · exact hsym j i h2.2.2
  set statesE := (Finset.univ.filter (fun π : Equiv.Perm α => ∀ i, E i (π i))).image
    (fun π => U.image (fun i => π i))
  set statesS := (Finset.univ.filter (fun π : Equiv.Perm α =>
    ∀ i, i = π i ∨ H i (π i) ∨ H (π i) i)).image (fun π => U.image (fun i => π i))
  have hsubE : statesS ⊆ statesE := states_mono U _ E hsmallE
  have hcard_pow : (A.powerset).card = 2 ^ c := by rw [Finset.card_powerset, hAcard]
  rw [← hcard_pow]
  refine le_trans ?_ (Finset.card_le_card hsubE)
  refine Finset.card_le_card_of_injOn (fun A' => (U \ A') ∪ A'.image f) ?_ ?_
  · intro A' hA'
    have hA'A : A' ⊆ A := Finset.mem_powerset.mp hA'
    have hA'U : A' ⊆ U := hA'A.trans hAU
    have hUS : U \ ((U \ A') ∪ A'.image f) = A' := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hxU, hx⟩
        by_contra hxA'
        exact hx (Or.inl ⟨hxU, hxA'⟩)
      · intro hxA'
        refine ⟨hA'U hxA', ?_⟩
        rintro (⟨_, h⟩ | ⟨a, haA', hfa⟩)
        · exact h hxA'
        · exact (hf a (hA'A haA')).1 (hfa.symm ▸ hA'U hxA')
    have hSU : ((U \ A') ∪ A'.image f) \ U = A'.image f := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hyU, _⟩ | ⟨a, ha, rfl⟩, hyU'⟩
        · exact False.elim (hyU' hyU)
        · exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Or.inr ⟨a, ha, rfl⟩, (hf a (hA'A ha)).1⟩
    have hinj' : Set.InjOn f (↑A' : Set α) := hinj.mono (by exact_mod_cast hA'A)
    show ((U \ A') ∪ A'.image f) ∈ statesS
    rw [small_iff U H hH, hUS, hSU]
    refine ⟨(Finset.card_image_of_injOn hinj').symm, f, hinj', ?_⟩
    intro i hi
    exact ⟨Finset.mem_image_of_mem _ hi, by simpa using (hf i (hA'A hi)).2⟩
  · intro A1 hA1 A2 hA2 heq
    have h1U : A1 ⊆ U := (Finset.mem_powerset.mp hA1).trans hAU
    have h2U : A2 ⊆ U := (Finset.mem_powerset.mp hA2).trans hAU
    have hA1A : A1 ⊆ A := Finset.mem_powerset.mp hA1
    have hA2A : A2 ⊆ A := Finset.mem_powerset.mp hA2
    have hUS1 : U \ ((U \ A1) ∪ A1.image f) = A1 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hxU, hx⟩; by_contra h; exact hx (Or.inl ⟨hxU, h⟩)
      · intro hx; refine ⟨h1U hx, ?_⟩
        rintro (⟨_, h⟩ | ⟨a, ha, hfa⟩)
        · exact h hx
        · exact (hf a (hA1A ha)).1 (hfa.symm ▸ h1U hx)
    have hUS2 : U \ ((U \ A2) ∪ A2.image f) = A2 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hxU, hx⟩; by_contra h; exact hx (Or.inl ⟨hxU, h⟩)
      · intro hx; refine ⟨h2U hx, ?_⟩
        rintro (⟨_, h⟩ | ⟨a, ha, hfa⟩)
        · exact h hx
        · exact (hf a (hA2A ha)).1 (hfa.symm ▸ h2U hx)
    dsimp only at heq
    rw [← hUS1, ← hUS2, heq]

lemma coeff_mul_eq_sum (p q : Polynomial ℕ) (n : ℕ) :
    (p * q).coeff n = ∑ k ∈ Finset.range (n + 1), p.coeff k * q.coeff (n - k) :=
  (Polynomial.coeff_mul p q n).trans
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n)

lemma coeff_one_add_X_pow (a i : ℕ) :
    ((1 + Polynomial.X : Polynomial ℕ) ^ a).coeff i = a.choose i := by
  rw [add_comm]
  simpa using Polynomial.coeff_X_add_one_pow ℕ a i

lemma coeff_one_add_C_mul_X_pow (d b j : ℕ) :
    ((1 + Polynomial.C d * Polynomial.X : Polynomial ℕ) ^ b).coeff j = b.choose j * d ^ j := by
  induction b generalizing j with
  | zero =>
    cases j <;> simp [Polynomial.coeff_one]
  | succ b ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc]
    cases j with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero, ih 0]
      simp
    | succ j =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih (j + 1), ih j,
        Nat.choose_succ_succ]
      ring

lemma coeff_X_add_C_pow (d a j : ℕ) :
    ((Polynomial.X + Polynomial.C d : Polynomial ℕ) ^ a).coeff j =
      if j ≤ a then a.choose j * d ^ (a - j) else 0 := by
  induction a generalizing j with
  | zero =>
    cases j <;> simp [Polynomial.coeff_one]
  | succ a ih =>
    rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
    cases j with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero, zero_add, ih 0]
      simp [pow_succ]
    | succ j =>
      rw [Polynomial.coeff_mul_X, ih j, ih (j + 1)]
      by_cases h1 : j + 1 ≤ a
      · have h0 : j ≤ a := by omega
        have h2 : j + 1 ≤ a + 1 := by omega
        rw [if_pos h0, if_pos h1, if_pos h2, Nat.choose_succ_succ]
        have hsub : a + 1 - (j + 1) = a - j := by omega
        have hsub2 : a - j = (a - (j + 1)) + 1 := by omega
        rw [hsub, hsub2, pow_succ]
        ring
      · by_cases h0 : j ≤ a
        · have heq : j = a := by omega
          subst heq
          simp
        · have h2 : ¬ j + 1 ≤ a + 1 := by omega
          rw [if_neg h0, if_neg h1, if_neg h2]
          simp

lemma coeff_prod_poly (a b d k : ℕ) :
    (((1 + Polynomial.X : Polynomial ℕ) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff k =
      ∑ i ∈ Finset.range (k + 1), a.choose i * (b.choose (k - i) * d ^ (k - i)) := by
  rw [coeff_mul_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_one_add_X_pow, coeff_one_add_C_mul_X_pow]

lemma coeff_rev_eq (a b d k : ℕ) (hk : k ≤ a + b) :
    (((1 + Polynomial.X : Polynomial ℕ) ^ b *
      (Polynomial.X + Polynomial.C d) ^ a)).coeff (a + b - k) =
    (((1 + Polynomial.X : Polynomial ℕ) ^ b *
      (1 + Polynomial.C d * Polynomial.X) ^ a)).coeff k := by
  have hL : (((1 + Polynomial.X : Polynomial ℕ) ^ b *
      (Polynomial.X + Polynomial.C d) ^ a)).coeff (a + b - k) =
      ∑ i ∈ Finset.range (b + 1),
        if i ≤ a + b - k then
          b.choose i * (if a + b - k - i ≤ a then a.choose (a + b - k - i) * d ^ (a - (a + b - k - i)) else 0)
        else 0 := by
    rw [coeff_mul_eq_sum]
    have h1 : (∑ i ∈ Finset.range (a + b - k + 1),
        ((1 + Polynomial.X : Polynomial ℕ) ^ b).coeff i *
          ((Polynomial.X + Polynomial.C d) ^ a).coeff (a + b - k - i)) =
        ∑ i ∈ Finset.range (a + b + 1),
          if i ≤ a + b - k then
            b.choose i * (if a + b - k - i ≤ a then a.choose (a + b - k - i) * d ^ (a - (a + b - k - i)) else 0)
          else 0 := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (a + b + 1)).filter (fun i => i ≤ a + b - k) =
          Finset.range (a + b - k + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [coeff_one_add_X_pow, coeff_X_add_C_pow]
    rw [h1]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi => ?_)).symm
    simp only [Finset.mem_range] at hi
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp
    · rfl
  have hR : (((1 + Polynomial.X : Polynomial ℕ) ^ b *
      (1 + Polynomial.C d * Polynomial.X) ^ a)).coeff k =
      ∑ i ∈ Finset.range (b + 1),
        if i ≤ k then b.choose i * (a.choose (k - i) * d ^ (k - i)) else 0 := by
    rw [coeff_prod_poly]
    have h1 : ∀ i ∈ Finset.range (k + 1),
        (if i ≤ b then b.choose i * (a.choose (k - i) * d ^ (k - i)) else 0) =
        b.choose i * (a.choose (k - i) * d ^ (k - i)) := by
      intro i _
      split_ifs with h
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [← Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hL, hR]
  rw [← Finset.sum_range_reflect (fun i =>
    if i ≤ a + b - k then
      b.choose i * (if a + b - k - i ≤ a then a.choose (a + b - k - i) * d ^ (a - (a + b - k - i)) else 0)
    else 0) (b + 1)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hib : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : b + 1 - 1 - i = b - i := by omega
  rw [hsub]
  by_cases hik : i ≤ k
  · rw [if_pos hik]
    by_cases hkia : k - i ≤ a
    · have h1 : b - i ≤ a + b - k := by omega
      have h2 : a + b - k - (b - i) ≤ a := by omega
      rw [if_pos h1, if_pos h2, Nat.choose_symm hib]
      have hki : a - (a + b - k - (b - i)) = k - i := by omega
      have hki2 : a + b - k - (b - i) = a - (k - i) := by omega
      rw [hki, hki2, Nat.choose_symm hkia]
    · have h1 : ¬ b - i ≤ a + b - k := by omega
      have hlt : a < k - i := by omega
      rw [if_neg h1, Nat.choose_eq_zero_of_lt hlt]; simp
  · rw [if_neg hik]
    have h1 : b - i ≤ a + b - k := by omega
    have h2 : ¬ a + b - k - (b - i) ≤ a := by omega
    rw [if_pos h1, if_neg h2, mul_zero]

lemma sum_poly_prod_eq_F (a b d : ℕ) :
    (∑ k ∈ Finset.range (a + b + 1),
      (((1 + Polynomial.X : Polynomial ℕ) ^ a * (1 + Polynomial.C d * Polynomial.X) ^ b).coeff k) *
      (((1 + Polynomial.X : Polynomial ℕ) ^ b * (1 + Polynomial.C d * Polynomial.X) ^ a).coeff k)) =
    (((1 + Polynomial.X : Polynomial ℕ) ^ (a + b) *
      (Polynomial.X + Polynomial.C d) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff (a + b) := by
  have hmul : (1 + Polynomial.X : Polynomial ℕ) ^ (a + b) *
      (Polynomial.X + Polynomial.C d) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b =
      ((1 + Polynomial.X : Polynomial ℕ) ^ a * (1 + Polynomial.C d * Polynomial.X) ^ b) *
      ((1 + Polynomial.X : Polynomial ℕ) ^ b * (Polynomial.X + Polynomial.C d) ^ a) := by
    rw [pow_add]; ring
  rw [hmul, coeff_mul_eq_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkle : k ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_rev_eq a b d k hkle]

lemma coeff_prod_zero_of_gt (a b d k : ℕ) (hk : a + b < k) :
    (((1 + Polynomial.X : Polynomial ℕ) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff k = 0 := by
  rw [coeff_prod_poly]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  by_cases hia : i ≤ a
  · have hgt : b < k - i := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

def SymUni (P : Polynomial ℕ) (D : ℕ) : Prop :=
  (∀ i > D, P.coeff i = 0) ∧
  (∀ i ≤ D, P.coeff i = P.coeff (D - i)) ∧
  (∀ i, 2 * i + 2 ≤ D → P.coeff i ≤ P.coeff (i + 1))

lemma symUni_one : SymUni 1 0 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => by omega⟩
  · cases i with
    | zero => omega
    | succ i => simp [Polynomial.coeff_one]
  · have : i = 0 := by omega
    subst this; rfl

lemma symUni_add {P Q : Polynomial ℕ} {D : ℕ} (hP : SymUni P D) (hQ : SymUni Q D) :
    SymUni (P + Q) D := by
  refine ⟨fun i hi => by simp [hP.1 i hi, hQ.1 i hi],
    fun i hi => by simp [hP.2.1 i hi, hQ.2.1 i hi],
    fun i hi => by simp only [Polynomial.coeff_add]; exact Nat.add_le_add (hP.2.2 i hi) (hQ.2.2 i hi)⟩

lemma symUni_C_mul {P : Polynomial ℕ} {D : ℕ} (k : ℕ) (hP : SymUni P D) :
    SymUni (Polynomial.C k * P) D := by
  refine ⟨fun i hi => by simp [hP.1 i hi],
    fun i hi => by simp [hP.2.1 i hi],
    fun i hi => by simp only [Polynomial.coeff_C_mul]; exact Nat.mul_le_mul_left k (hP.2.2 i hi)⟩

lemma symUni_mul_X {P : Polynomial ℕ} {D : ℕ} (hP : SymUni P D) :
    SymUni (P * Polynomial.X) (D + 2) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · cases i with
    | zero => simp
    | succ i => rw [Polynomial.coeff_mul_X]; exact hP.1 i (by omega)
  · cases i with
    | zero =>
      simp only [Polynomial.coeff_mul_X_zero, Nat.sub_zero]
      have hgt : D + 1 > D := by omega
      rw [show D + 2 = (D + 1) + 1 by omega, Polynomial.coeff_mul_X, hP.1 (D + 1) hgt]
    | succ i =>
      rw [Polynomial.coeff_mul_X]
      by_cases hiD : i ≤ D
      · have hsub : D + 2 - (i + 1) = (D - i) + 1 := by omega
        rw [hsub, Polynomial.coeff_mul_X, hP.2.1 i hiD]
      · have h1 : P.coeff i = 0 := hP.1 i (by omega)
        have h2 : D + 2 - (i + 1) = 0 := by omega
        rw [h1, h2, Polynomial.coeff_mul_X_zero]
  · cases i with
    | zero => simp
    | succ i =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X]
      exact hP.2.2 i (by omega)

lemma symUni_mul_one_add_X {P : Polynomial ℕ} {D : ℕ} (hP : SymUni P D) :
    SymUni (P * (1 + Polynomial.X)) (D + 1) := by
  have hcoeff : ∀ i, (P * (1 + Polynomial.X)).coeff i =
      P.coeff i + (match i with | 0 => 0 | j + 1 => P.coeff j) := by
    intro i
    rw [mul_add, mul_one, Polynomial.coeff_add]
    cases i <;> simp
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hcoeff]
    cases i with
    | zero => omega
    | succ j => simp [hP.1 (j + 1) (by omega), hP.1 j (by omega)]
  · rw [hcoeff, hcoeff]
    cases i with
    | zero =>
      simp only [Nat.sub_zero, add_zero]
      rw [hP.1 (D + 1) (by omega), zero_add, hP.2.1 0 (Nat.zero_le D), Nat.sub_zero]
    | succ j =>
      by_cases hj : j + 1 ≤ D
      · have hsub : D + 1 - (j + 1) = D - j := by omega
        have hsub2 : D - j = (D - (j + 1)) + 1 := by omega
        rw [hsub, hsub2]
        dsimp only
        rw [hP.2.1 (j + 1) hj, hP.2.1 j (by omega), ← hsub2, add_comm]
      · have heq : j = D := by omega
        subst heq
        simp only [Nat.sub_self, add_zero]
        rw [hP.1 (j + 1) (by omega), zero_add, hP.2.1 j le_rfl, Nat.sub_self]
  · rw [hcoeff, hcoeff]
    cases i with
    | zero => simp
    | succ j =>
      dsimp only
      have hle : P.coeff j ≤ P.coeff (j + 2) := by
        by_cases h2 : 2 * j + 4 ≤ D
        · exact le_trans (hP.2.2 j (by omega)) (hP.2.2 (j + 1) (by omega))
        · have heq : D = 2 * j + 3 := by omega
          have hsym : P.coeff (j + 2) = P.coeff (j + 1) := by
            have := hP.2.1 (j + 2) (by omega)
            rw [heq] at this
            simpa [show 2 * j + 3 - (j + 2) = j + 1 by omega] using this
          rw [hsym]
          exact hP.2.2 j (by omega)
      rw [show j + 1 + 1 = j + 2 by omega]
      omega

lemma symUni_R (c a d : ℕ) (hd : 0 < d) :
    SymUni ((1 + Polynomial.X : Polynomial ℕ) ^ c *
      ((Polynomial.X + Polynomial.C d) * (1 + Polynomial.C d * Polynomial.X)) ^ a) (c + 2 * a) := by
  have h1 : SymUni ((1 + Polynomial.X : Polynomial ℕ) ^ c) c := by
    induction c with
    | zero => simpa using symUni_one
    | succ c ih =>
      rw [pow_succ]
      exact symUni_mul_one_add_X ih
  have hstep : ∀ (P : Polynomial ℕ) (D : ℕ), SymUni P D →
      SymUni (P * ((Polynomial.X + Polynomial.C d) * (1 + Polynomial.C d * Polynomial.X))) (D + 2) := by
    intro P D hP
    have hid : P * ((Polynomial.X + Polynomial.C d) * (1 + Polynomial.C d * Polynomial.X)) =
        Polynomial.C d * (P * (1 + Polynomial.X) * (1 + Polynomial.X)) +
        Polynomial.C ((d - 1) ^ 2) * (P * Polynomial.X) := by
      have hpoly : (Polynomial.X + Polynomial.C d) * (1 + Polynomial.C d * Polynomial.X) =
          Polynomial.C d * ((1 + Polynomial.X) * (1 + Polynomial.X)) +
          Polynomial.C ((d - 1) ^ 2) * Polynomial.X := by
        have hdd : 2 * d + (d - 1) ^ 2 = d * d + 1 := by
          obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          simp only [Nat.add_sub_cancel]
          ring
        apply Polynomial.ext
        intro i
        cases i with
        | zero => simp
        | succ i =>
          cases i with
          | zero =>
            simp only [Polynomial.coeff_add, Polynomial.coeff_mul,
              Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
            simp [Finset.Nat.sum_antidiagonal_succ]
            omega
          | succ i =>
            cases i with
            | zero =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_mul,
                Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
              simp [Finset.Nat.sum_antidiagonal_succ]
            | succ i =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_mul,
                Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
              simp [Finset.Nat.sum_antidiagonal_succ]
      rw [hpoly]; ring
    rw [hid]
    exact symUni_add
      (symUni_C_mul d (symUni_mul_one_add_X (symUni_mul_one_add_X hP)))
      (symUni_C_mul ((d - 1) ^ 2) (symUni_mul_X hP))
  induction a with
  | zero => simpa using h1
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, show c + 2 * (a + 1) = (c + 2 * a) + 2 by omega]
    exact hstep _ _ ih

lemma symUni_right_dec {P : Polynomial ℕ} {D j : ℕ} (hP : SymUni P D) (hj : D ≤ 2 * j) :
    P.coeff (j + 1) ≤ P.coeff j := by
  by_cases h : j < D
  · set i := D - (j + 1)
    have h1 : P.coeff (j + 1) = P.coeff i := hP.2.1 (j + 1) (by omega)
    have h2 : P.coeff j = P.coeff (i + 1) := by
      have := hP.2.1 j (by omega)
      rw [show D - j = i + 1 by omega] at this
      exact this
    rw [h1, h2]
    exact hP.2.2 i (by omega)
  · rw [hP.1 (j + 1) (by omega)]
    exact Nat.zero_le _

lemma balance_step (c a b d : ℕ) (hd : 0 < d) (hsum : a + b = c) (hgap : a + 2 ≤ b) :
    (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff c ≤
    (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ (a + 1) *
      (1 + Polynomial.C d * Polynomial.X) ^ (b - 1))).coeff c := by
  set m := b - a - 1
  have hm : b = a + m + 1 := by omega
  have hc : c = 2 * a + m + 1 := by omega
  have hb1 : b - 1 = a + m := by omega
  set R : Polynomial ℕ := (1 + Polynomial.X : Polynomial ℕ) ^ c *
    ((Polynomial.X + Polynomial.C d) * (1 + Polynomial.C d * Polynomial.X)) ^ a
  set Q : Polynomial ℕ := R * (1 + Polynomial.C d * Polynomial.X) ^ m
  have hL : (1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b = Q * (1 + Polynomial.C d * Polynomial.X) := by
    simp only [Q, R, hm, pow_add, pow_one, mul_pow]; ring
  have hR : (1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ (a + 1) *
      (1 + Polynomial.C d * Polynomial.X) ^ (b - 1) = Q * (Polynomial.X + Polynomial.C d) := by
    simp only [Q, R, hb1, pow_add, pow_one, mul_pow]; ring
  have hLc : (Q * (1 + Polynomial.C d * Polynomial.X)).coeff c =
      Q.coeff c + d * Q.coeff (c - 1) := by
    have hcpos : c = (c - 1) + 1 := by omega
    conv_lhs => rw [hcpos]
    rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, ← hcpos, mul_comm (Q.coeff (c - 1)) d]
  have hRc : (Q * (Polynomial.X + Polynomial.C d)).coeff c =
      d * Q.coeff c + Q.coeff (c - 1) := by
    have hcpos : c = (c - 1) + 1 := by omega
    conv_lhs => rw [hcpos]
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      ← hcpos, mul_comm (Q.coeff c) d, add_comm]
  rw [hL, hR, hLc, hRc]
  suffices hQ : Q.coeff (c - 1) ≤ Q.coeff c by
    have hmul : (d - 1) * Q.coeff (c - 1) ≤ (d - 1) * Q.coeff c := Nat.mul_le_mul_left _ hQ
    have h1 : d * Q.coeff (c - 1) = (d - 1) * Q.coeff (c - 1) + Q.coeff (c - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      simp only [Nat.add_sub_cancel]; ring
    have h2 : d * Q.coeff c = (d - 1) * Q.coeff c + Q.coeff c := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      simp only [Nat.add_sub_cancel]; ring
    omega
  have hSym : SymUni R (c + 2 * a) := symUni_R c a d hd
  have hQexpr : ∀ n, m ≤ n → Q.coeff n =
      ∑ k ∈ Finset.range (m + 1), m.choose k * d ^ k * R.coeff (n - k) := by
    intro n hn
    rw [show Q = (1 + Polynomial.C d * Polynomial.X) ^ m * R by simp only [Q]; ring,
      coeff_mul_eq_sum]
    have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [coeff_one_add_C_mul_X_pow]
    · intro k _ hk
      simp only [Finset.mem_range] at hk
      rw [coeff_one_add_C_mul_X_pow, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hQm1 : Q.coeff (c - 1) = ∑ k ∈ Finset.range (m + 1), m.choose k * d ^ k * R.coeff (c - 1 - k) :=
    hQexpr (c - 1) (by omega)
  have hQ0 : Q.coeff c = ∑ k ∈ Finset.range (m + 1), m.choose k * d ^ k * R.coeff (c - k) :=
    hQexpr c (by omega)
  suffices h2 : 2 * Q.coeff (c - 1) ≤ 2 * Q.coeff c by omega
  have h2L : 2 * Q.coeff (c - 1) = ∑ k ∈ Finset.range (m + 1),
      (m.choose k * d ^ k * R.coeff (c - 1 - k) +
        m.choose (m - k) * d ^ (m - k) * R.coeff (c - 1 - (m - k))) := by
    rw [two_mul, hQm1, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_range_reflect (fun k => m.choose k * d ^ k * R.coeff (c - 1 - k)) (m + 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show m + 1 - 1 - k = m - k by omega]
  have h2R : 2 * Q.coeff c = ∑ k ∈ Finset.range (m + 1),
      (m.choose k * d ^ k * R.coeff (c - k) +
        m.choose (m - k) * d ^ (m - k) * R.coeff (c - (m - k))) := by
    rw [two_mul, hQ0, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_range_reflect (fun k => m.choose k * d ^ k * R.coeff (c - k)) (m + 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show m + 1 - 1 - k = m - k by omega]
  rw [h2L, h2R]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.choose_symm hkm]
  have hsym1 : R.coeff (c - 1 - (m - k)) = R.coeff (c - k) := by
    have := hSym.2.1 (c - k) (by omega)
    rw [show c + 2 * a - (c - k) = c - 1 - (m - k) by omega] at this
    exact this.symm
  have hsym2 : R.coeff (c - (m - k)) = R.coeff (c - 1 - k) := by
    have := hSym.2.1 (c - 1 - k) (by omega)
    rw [show c + 2 * a - (c - 1 - k) = c - (m - k) by omega] at this
    exact this.symm
  rw [hsym1, hsym2]
  set u := R.coeff (c - 1 - k)
  set v := R.coeff (c - k)
  set ch := m.choose k
  have hpair : d ^ k * u + d ^ (m - k) * v ≤ d ^ k * v + d ^ (m - k) * u := by
    by_cases hhalf : 2 * k < m
    · have hpow : d ^ k ≤ d ^ (m - k) := Nat.pow_le_pow_right hd (by omega)
      have hvu : v ≤ u := by
        have hv : c - k = (c - 1 - k) + 1 := by omega
        change R.coeff (c - k) ≤ R.coeff (c - 1 - k)
        rw [hv]
        exact symUni_right_dec hSym (by omega)
      nlinarith
    · by_cases heq : 2 * k = m
      · have : m - k = k := by omega
        rw [this]; omega
      · have hpow : d ^ (m - k) ≤ d ^ k := Nat.pow_le_pow_right hd (by omega)
        have huv : u ≤ v := by
          have hv : c - k = (c - 1 - k) + 1 := by omega
          change R.coeff (c - 1 - k) ≤ R.coeff (c - k)
          rw [hv]
          exact hSym.2.2 (c - 1 - k) (by omega)
        nlinarith
  have hfac1 : ch * d ^ k * u + ch * d ^ (m - k) * v = ch * (d ^ k * u + d ^ (m - k) * v) := by ring
  have hfac2 : ch * d ^ k * v + ch * d ^ (m - k) * u = ch * (d ^ k * v + d ^ (m - k) * u) := by ring
  rw [hfac1, hfac2]
  exact Nat.mul_le_mul_left ch hpair

lemma balance_all (c a b d : ℕ) (hd : 0 < d) (hsum : a + b = c) :
    (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff c ≤
    (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ (c / 2) *
      (1 + Polynomial.C d * Polynomial.X) ^ (c - c / 2))).coeff c := by
  have hsymF : ∀ x y, x + y = c →
      (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ x *
        (1 + Polynomial.C d * Polynomial.X) ^ y)).coeff c =
      (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ y *
        (1 + Polynomial.C d * Polynomial.X) ^ x)).coeff c := by
    intro x y hxy
    rw [← hxy, ← sum_poly_prod_eq_F x y d, add_comm x y, ← sum_poly_prod_eq_F y x d]
    refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  suffices hle : ∀ diff x y, x + y = c → x ≤ y → y - x = diff →
      (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ x *
        (1 + Polynomial.C d * Polynomial.X) ^ y)).coeff c ≤
      (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ (c / 2) *
        (1 + Polynomial.C d * Polynomial.X) ^ (c - c / 2))).coeff c by
    by_cases hab : a ≤ b
    · exact hle (b - a) a b hsum hab rfl
    · rw [hsymF a b hsum]
      exact hle (a - b) b a (by omega) (by omega) rfl
  intro diff
  induction diff using Nat.strong_induction_on with
  | ind diff ih =>
    intro x y hxy hle_xy hdiff
    by_cases hsmall : diff ≤ 1
    · have hx : x = c / 2 := by omega
      have hy : y = c - c / 2 := by omega
      rw [hx, hy]
    · have h1 := balance_step c x y d hd hxy (by omega)
      have h2 := ih (diff - 2) (by omega) (x + 1) (y - 1) (by omega) (by omega) (by omega)
      exact le_trans h1 h2

lemma card_fits_le {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq (Finset α)]
    (L R : Finset α) (H : α → α → Prop) (CL CR : Finset α) (d k : ℕ)
    [∀ r : α, DecidablePred (fun i => i ∈ L ∧ H i r)]
    [DecidablePred (fun A : Finset α => A.card = k ∧
      ∃ f : α → α, Set.InjOn f (↑A : Set α) ∧ ∀ i ∈ A, f i ∈ R ∧ H i (f i))]
    (hCL : CL ⊆ L) (hCR : CR ⊆ R)
    (hcov : ∀ i ∈ L, ∀ j ∈ R, H i j → i ∈ CL ∨ j ∈ CR)
    (hdeg : ∀ r ∈ CR, (Finset.univ.filter (fun i => i ∈ L ∧ H i r)).card ≤ d) :
    (L.powerset.filter (fun A : Finset α => A.card = k ∧
      ∃ f : α → α, Set.InjOn f (↑A : Set α) ∧ ∀ i ∈ A, f i ∈ R ∧ H i (f i))).card ≤
    (((1 + Polynomial.X : Polynomial ℕ) ^ CL.card *
      (1 + Polynomial.C d * Polynomial.X) ^ CR.card)).coeff k := by
  set good : Finset (Finset α) := L.powerset.filter (fun A : Finset α => A.card = k ∧
    ∃ f : α → α, Set.InjOn f (↑A : Set α) ∧ ∀ i ∈ A, f i ∈ R ∧ H i (f i))
  rw [coeff_prod_poly]
  have hpart : good.card = ∑ i ∈ Finset.range (k + 1),
      (good.filter (fun A => (A ∩ CL).card = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hA
        have hle : (A ∩ CL).card ≤ k := by
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := CL))
          have hk : A.card = k := (Finset.mem_filter.mp hA).2.1
          omega
        exact ⟨(A ∩ CL).card, by omega, hA, rfl⟩
      · rintro ⟨_, _, hA, _⟩
        exact hA
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hij (e1.symm.trans e2)
  rw [hpart]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  set j := k - i
  letI : DecidablePred (fun A2 : Finset α => A2.card = j ∧
    ∃ f : α → α, Set.InjOn f (↑A2 : Set α) ∧ ∀ x ∈ A2, f x ∈ CR ∧ H x (f x)) := Classical.decPred _
  set Bj : Finset (Finset α) := (L \ CL).powerset.filter (fun A2 => A2.card = j ∧
    ∃ f : α → α, Set.InjOn f (↑A2 : Set α) ∧ ∀ x ∈ A2, f x ∈ CR ∧ H x (f x))
  have hslice_le : (good.filter (fun A => (A ∩ CL).card = i)).card ≤
      (CL.powersetCard i).card * Bj.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun A => (A ∩ CL, A \ CL)) ?_ ?_
    · intro A hA
      have hAg : A ∈ good := (Finset.mem_filter.mp hA).1
      have hAi : (A ∩ CL).card = i := (Finset.mem_filter.mp hA).2
      have hAL : A ⊆ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hAg).1
      rcases (Finset.mem_filter.mp hAg).2 with ⟨hAk, f, hinj, hf⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAi⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, f, ?_, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨hAL (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      · dsimp only
        have hsum := Finset.card_sdiff_add_card_inter A CL
        omega
      · exact hinj.mono (by exact_mod_cast Finset.sdiff_subset)
      · intro x hx
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
        have hxCL : x ∉ CL := (Finset.mem_sdiff.mp hx).2
        have hfx := hf x hxA
        rcases hcov x (hAL hxA) (f x) hfx.1 hfx.2 with h1 | h2
        · exact False.elim (hxCL h1)
        · exact ⟨h2, hfx.2⟩
    · intro A1 _ A2 _ heq
      have h1 : A1 ∩ CL = A2 ∩ CL := congrArg Prod.fst heq
      have h2 : A1 \ CL = A2 \ CL := congrArg Prod.snd heq
      rw [← Finset.sdiff_union_inter A1 CL, ← Finset.sdiff_union_inter A2 CL, h1, h2]
  have hBj_le : Bj.card ≤ CR.card.choose j * d ^ j := by
    have hcovB : Bj ⊆ (CR.powersetCard j).biUnion (fun S =>
        (Fintype.piFinset (fun r : S => Finset.univ.filter (fun x => x ∈ L ∧ H x r.1))).image
          (fun g => S.attach.image g)) := by
      intro A2 hA2
      have hA2L : A2 ⊆ L \ CL := Finset.mem_powerset.mp (Finset.mem_filter.mp hA2).1
      rcases (Finset.mem_filter.mp hA2).2 with ⟨hA2card, f, hinj, hf⟩
      set S := A2.image f
      have hSCR : S ⊆ CR := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
        exact (hf x hx).1
      have hScard : S.card = j := by rw [Finset.card_image_of_injOn hinj, hA2card]
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hSCR, hScard⟩, ?_⟩
      let g : ∀ r : S, α := fun r => Classical.choose (Finset.mem_image.mp r.2)
      have hg_spec : ∀ r : S, g r ∈ A2 ∧ f (g r) = r.1 :=
        fun r => Classical.choose_spec (Finset.mem_image.mp r.2)
      refine Finset.mem_image.mpr ⟨g, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro r
        have hgr := hg_spec r
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (hA2L hgr.1)).1, ?_⟩
        have hHgr := (hf (g r) hgr.1).2
        rwa [hgr.2] at hHgr
      · ext x
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨r, hrS, rfl⟩
          exact (hg_spec ⟨r, hrS⟩).1
        · intro hxA2
          have hfxS : f x ∈ S := Finset.mem_image_of_mem _ hxA2
          refine ⟨f x, hfxS, ?_⟩
          have hspec := hg_spec ⟨f x, hfxS⟩
          exact hinj hspec.1 hxA2 hspec.2
    refine le_trans (Finset.card_le_card hcovB) (le_trans Finset.card_biUnion_le ?_)
    calc
      ∑ S ∈ CR.powersetCard j,
          ((Fintype.piFinset (fun r : S => Finset.univ.filter (fun x => x ∈ L ∧ H x r.1))).image
            (fun g => S.attach.image g)).card
        ≤ ∑ S ∈ CR.powersetCard j,
          (Fintype.piFinset (fun r : S => Finset.univ.filter (fun x => x ∈ L ∧ H x r.1))).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ S ∈ CR.powersetCard j, d ^ j := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          rw [Fintype.card_piFinset]
          have hSCR : S ⊆ CR := (Finset.mem_powersetCard.mp hS).1
          have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
          calc
            ∏ r : S, (Finset.univ.filter (fun x => x ∈ L ∧ H x r.1)).card
              ≤ ∏ _r : S, d := Finset.prod_le_prod' (fun r _ => hdeg r.1 (hSCR r.2))
            _ = d ^ j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hScard]
      _ = CR.card.choose j * d ^ j := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  rw [Finset.card_powersetCard] at hslice_le
  exact le_trans hslice_le (Nat.mul_le_mul_left _ hBj_le)

lemma upper_bound_of_eligible {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq (Finset α)]
    [Fintype (Equiv.Perm α)] (E : α → α → Prop) (U : Finset α) (c d : ℕ) (hd : 0 < d)
    [DecidablePred (fun π : Equiv.Perm α => ∀ i, E i (π i))]
    [∀ i : α, DecidablePred (fun j => E i j ∧ ¬ (i ∈ U ↔ j ∈ U))]
    (hsym : ∀ i j, E i j → E j i)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => E i j ∧ ¬ (i ∈ U ↔ j ∈ U))).card ≤ d)
    (hcov : ∃ C : Finset α, (∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C) ∧ C.card = c) :
    ((Finset.univ.filter (fun π : Equiv.Perm α => ∀ i, E i (π i))).image
      (fun π => U.image (fun i => π i))).card ≤
    (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ (c / 2) *
      (1 + Polynomial.C d * Polynomial.X) ^ (c - c / 2))).coeff c := by
  rcases hcov with ⟨C, hCcov, hCcard⟩
  let H : α → α → Prop := fun i j => i ∈ U ∧ j ∉ U ∧ E i j
  letI : DecidablePred (fun π : Equiv.Perm α =>
    ∀ i, (i ∈ U ↔ π i ∈ U) ∨ H i (π i) ∨ H (π i) i) := Classical.decPred _
  letI : ∀ r : α, DecidablePred (fun i => i ∈ U ∧ H i r) := fun _ => Classical.decPred _
  letI : ∀ l : α, DecidablePred (fun j => j ∈ Finset.univ \ U ∧ H l j) := fun _ => Classical.decPred _
  letI : ∀ k : ℕ, DecidablePred (fun A : Finset α => A.card = k ∧
    ∃ f : α → α, Set.InjOn f (↑A : Set α) ∧ ∀ i ∈ A, f i ∈ Finset.univ \ U ∧ H i (f i)) :=
    fun _ => Classical.decPred _
  letI : ∀ k : ℕ, DecidablePred (fun B : Finset α => B.card = k ∧
    ∃ f : α → α, Set.InjOn f (↑B : Set α) ∧ ∀ j ∈ B, f j ∈ U ∧ H (f j) j) :=
    fun _ => Classical.decPred _
  have hH : ∀ i j, H i j → i ∈ U ∧ j ∉ U := fun _ _ h => ⟨h.1, h.2.1⟩
  have hElarge : ∀ i j, E i j → (i ∈ U ↔ j ∈ U) ∨ H i j ∨ H j i := by
    intro i j hij
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · exact Or.inl ⟨fun _ => hj, fun _ => hi⟩
    · exact Or.inr (Or.inl ⟨hi, hj, hij⟩)
    · exact Or.inr (Or.inr ⟨hj, hi, hsym i j hij⟩)
    · exact Or.inl ⟨fun h => False.elim (hi h), fun h => False.elim (hj h)⟩
  set statesE := (Finset.univ.filter (fun π : Equiv.Perm α => ∀ i, E i (π i))).image
    (fun π => U.image (fun i => π i))
  set statesL := (Finset.univ.filter (fun π : Equiv.Perm α =>
    ∀ i, (i ∈ U ↔ π i ∈ U) ∨ H i (π i) ∨ H (π i) i)).image (fun π => U.image (fun i => π i))
  have hsubL : statesE ⊆ statesL := states_mono U E _ hElarge
  set CL := C ∩ U
  set CR := C \ U
  have hsum_ab : CL.card + CR.card = c := by
    have h := Finset.card_sdiff_add_card_inter C U
    change CR.card + CL.card = C.card at h
    omega
  set V := Finset.univ \ U
  set goodA : ℕ → Finset (Finset α) := fun k =>
    U.powerset.filter (fun A => A.card = k ∧
      ∃ f : α → α, Set.InjOn f (↑A : Set α) ∧ ∀ i ∈ A, f i ∈ V ∧ H i (f i))
  set goodB : ℕ → Finset (Finset α) := fun k =>
    V.powerset.filter (fun B => B.card = k ∧
      ∃ f : α → α, Set.InjOn f (↑B : Set α) ∧ ∀ j ∈ B, f j ∈ U ∧ H (f j) j)
  have hA_le : ∀ k, (goodA k).card ≤
      (((1 + Polynomial.X : Polynomial ℕ) ^ CL.card *
        (1 + Polynomial.C d * Polynomial.X) ^ CR.card)).coeff k := by
    intro k
    refine card_fits_le U V H CL CR d k Finset.inter_subset_right ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hr).2⟩
    · intro i hi j hj hij
      rcases hCcov i hi j (Finset.mem_sdiff.mp hj).2 hij.2.2 with h1 | h2
      · exact Or.inl (Finset.mem_inter.mpr ⟨h1, hi⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨h2, (Finset.mem_sdiff.mp hj).2⟩)
    · intro r hr
      have hrU : r ∉ U := (Finset.mem_sdiff.mp hr).2
      refine le_trans (Finset.card_le_card ?_) (hdeg r)
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hiU, hij⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym i r hij.2.2, ?_⟩
      intro hiff; exact hrU (hiff.mpr hiU)
  have hB_le : ∀ k, (goodB k).card ≤
      (((1 + Polynomial.X : Polynomial ℕ) ^ CR.card *
        (1 + Polynomial.C d * Polynomial.X) ^ CL.card)).coeff k := by
    intro k
    refine card_fits_le V U (fun j i => H i j) CR CL d k ?_ Finset.inter_subset_right ?_ ?_
    · intro r hr
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hr).2⟩
    · intro j hj i hi hij
      rcases hCcov i hi j (Finset.mem_sdiff.mp hj).2 hij.2.2 with h1 | h2
      · exact Or.inr (Finset.mem_inter.mpr ⟨h1, hi⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨h2, (Finset.mem_sdiff.mp hj).2⟩)
    · intro l hl
      have hlU : l ∈ U := (Finset.mem_inter.mp hl).2
      refine le_trans (Finset.card_le_card ?_) (hdeg l)
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hjV, hij⟩
      have hjU : j ∉ U := (Finset.mem_sdiff.mp hjV).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.2.2, ?_⟩
      intro hiff; exact hjU (hiff.mp hlU)
  have hS_card_le : ∀ S ∈ statesL, (U \ S).card ≤ c := by
    intro S hS
    rw [large_iff U H hH] at hS
    by_contra hgt
    have hA_mem : U \ S ∈ goodA (U \ S).card := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, rfl, ?_⟩
      rcases hS.2.1 with ⟨f, hinj, hf⟩
      exact ⟨f, hinj, fun i hi => ⟨(hf i hi).1, by simpa using (hf i hi).2⟩⟩
    have hpos : 0 < (goodA (U \ S).card).card := Finset.card_pos.mpr ⟨_, hA_mem⟩
    have hzero := coeff_prod_zero_of_gt CL.card CR.card d (U \ S).card (by omega)
    have hle := hA_le (U \ S).card
    omega
  have hL_le : statesL.card ≤ ∑ k ∈ Finset.range (c + 1), (goodA k).card * (goodB k).card := by
    have h1 : statesL.card ≤ ((Finset.range (c + 1)).biUnion (fun k => goodA k ×ˢ goodB k)).card := by
      refine Finset.card_le_card_of_injOn (fun S => (U \ S, S \ U)) ?_ ?_
      · intro S hS
        have hS' : S ∈ statesL := hS
        have hle := hS_card_le S hS'
        rw [large_iff U H hH] at hS'
        refine Finset.mem_biUnion.mpr ⟨(U \ S).card, Finset.mem_range.mpr (by omega), ?_⟩
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, rfl, ?_⟩
          rcases hS'.2.1 with ⟨f, hinj, hf⟩
          exact ⟨f, hinj, fun i hi => ⟨(hf i hi).1, by simpa using (hf i hi).2⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hS'.1.symm, ?_⟩
          · intro x hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
          · rcases hS'.2.2 with ⟨f, hinj, hf⟩
            exact ⟨f, hinj, fun j hj => ⟨(hf j hj).1, by simpa using (hf j hj).2⟩⟩
      · intro S1 _ S2 _ heq
        have h1 : U \ S1 = U \ S2 := congrArg Prod.fst heq
        have h2 : S1 \ U = S2 \ U := congrArg Prod.snd heq
        ext x
        by_cases hxU : x ∈ U
        · have hx1 : x ∈ U \ S1 ↔ x ∈ U \ S2 := by rw [h1]
          simp only [Finset.mem_sdiff, hxU, true_and] at hx1
          tauto
        · have hx2 : x ∈ S1 \ U ↔ x ∈ S2 \ U := by rw [h2]
          simp only [Finset.mem_sdiff, hxU, not_false_eq_true, and_true] at hx2
          exact hx2
    refine le_trans h1 (le_trans Finset.card_biUnion_le ?_)
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [Finset.card_product]
  have hsum_le : (∑ k ∈ Finset.range (c + 1), (goodA k).card * (goodB k).card) ≤
      (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ CL.card *
        (1 + Polynomial.C d * Polynomial.X) ^ CR.card)).coeff c := by
    rw [← hsum_ab, ← sum_poly_prod_eq_F CL.card CR.card d]
    exact Finset.sum_le_sum (fun k _ => Nat.mul_le_mul (hA_le k) (hB_le k))
  exact le_trans (Finset.card_le_card hsubL) (le_trans hL_le (le_trans hsum_le
    (balance_all c CL.card CR.card d hd hsum_ab)))

open scoped Classical in
lemma lower_tight_aux (c d : ℕ) (hd : 0 < d) :
    ∃ (E : Fin (2 * c) → Fin (2 * c) → Prop) (U : Finset (Fin (2 * c))),
      (∀ i, E i i) ∧ (∀ i j, E i j → E j i) ∧
      (∀ i, (Finset.univ.filter (fun j => E i j ∧ ¬ (i ∈ U ↔ j ∈ U))).card ≤ d) ∧
      (∃ C : Finset (Fin (2 * c)), (∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C) ∧ C.card = c) ∧
      (∀ C : Finset (Fin (2 * c)), (∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C) → c ≤ C.card) ∧
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * c)) => ∀ i, E i (π i))).image
        (fun π => U.image (fun i => π i))).card = 2 ^ c := by
  set U : Finset (Fin (2 * c)) := Finset.univ.filter (fun i : Fin (2 * c) => i.val < c)
  let H : Fin (2 * c) → Fin (2 * c) → Prop := fun i j => i.val < c ∧ j.val = i.val + c
  let E : Fin (2 * c) → Fin (2 * c) → Prop := fun i j => i = j ∨ H i j ∨ H j i
  have hUcard : U.card = c := by
    have hbij : U = (Finset.univ : Finset (Fin c)).image (fun t : Fin c => ⟨t.val, by omega⟩) := by
      ext i
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨t, rfl⟩; exact t.2
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext hv
  have hH : ∀ i j, H i j → i ∈ U ∧ j ∉ U := by
    intro i j ⟨h1, h2⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hrefl : ∀ i, E i i := fun _ => Or.inl rfl
  have hsym : ∀ i j, E i j → E j i := by
    intro i j h
    rcases h with rfl | (h1 | h2)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  have hdeg : ∀ i, (Finset.univ.filter (fun j => E i j ∧ ¬ (i ∈ U ↔ j ∈ U))).card ≤ d := by
    intro i
    by_cases hi : i.val < c
    · have hsub : Finset.univ.filter (fun j : Fin (2 * c) => E i j ∧ ¬ (i ∈ U ↔ j ∈ U)) ⊆
          {⟨i.val + c, by omega⟩} := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨hEij, hdiff⟩
        rw [Finset.mem_singleton]
        rcases hEij with rfl | (h1 | h2)
        · exact False.elim (hdiff Iff.rfl)
        · exact Fin.ext h1.2
        · omega
      exact le_trans (Finset.card_le_card hsub) (by simp; omega)
    · have hsub : Finset.univ.filter (fun j : Fin (2 * c) => E i j ∧ ¬ (i ∈ U ↔ j ∈ U)) ⊆
          {⟨i.val - c, by omega⟩} := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨hEij, hdiff⟩
        rw [Finset.mem_singleton]
        rcases hEij with rfl | (h1 | h2)
        · exact False.elim (hdiff Iff.rfl)
        · omega
        · apply Fin.ext; dsimp only; omega
      exact le_trans (Finset.card_le_card hsub) (by simp; omega)
  have hmin : ∀ C : Finset (Fin (2 * c)),
      (∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C) → c ≤ C.card := by
    intro C hC
    have hinj : (Finset.univ : Finset (Fin c)).card ≤ C.card := by
      refine Finset.card_le_card_of_injOn
        (fun t : Fin c =>
          let u : Fin (2 * c) := ⟨t.val, by omega⟩
          let v : Fin (2 * c) := ⟨t.val + c, by omega⟩
          if u ∈ C then u else v) ?_ ?_
      · intro t _
        dsimp only
        by_cases hu : (⟨t.val, by omega⟩ : Fin (2 * c)) ∈ C
        · rw [if_pos hu]; exact hu
        · rw [if_neg hu]
          have h1 : (⟨t.val, by omega⟩ : Fin (2 * c)) ∈ U := by
            simp [U]
          have h2 : (⟨t.val + c, by omega⟩ : Fin (2 * c)) ∉ U := by
            simp [U]
          have h3 : E ⟨t.val, by omega⟩ ⟨t.val + c, by omega⟩ := Or.inr (Or.inl ⟨t.2, rfl⟩)
          rcases hC _ h1 _ h2 h3 with h | h
          · exact False.elim (hu h)
          · exact h
      · intro t1 _ t2 _ heq
        dsimp only at heq
        split_ifs at heq <;> apply Fin.ext <;> have hv := congrArg Fin.val heq <;> dsimp only at hv <;> omega
    simpa using hinj
  have hge : 2 ^ c ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * c)) => ∀ i, E i (π i))).image
      (fun π => U.image (fun i => π i))).card :=
    lower_bound_of_eligible E U c hrefl hsym hmin
  have hle : ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * c)) => ∀ i, E i (π i))).image
      (fun π => U.image (fun i => π i))).card ≤ 2 ^ c := by
    have hpow : U.powerset.card = 2 ^ c := by rw [Finset.card_powerset, hUcard]
    rw [← hpow]
    refine Finset.card_le_card_of_injOn (fun S => U \ S) ?_ ?_
    · intro S _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro S1 hS1 S2 hS2 hUS
      dsimp only at hUS
      have hSU_eq : ∀ S, S ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * c)) => ∀ i, E i (π i))).image
          (fun π => U.image (fun i => π i)) →
          S \ U = (U \ S).image (fun i => ⟨(i.val + c) % (2 * c), Nat.mod_lt _ (by
            have := i.2; omega)⟩) := by
        intro S hS
        rw [small_iff U H hH] at hS
        rcases hS with ⟨hcard, f, hinj, hf⟩
        have hfval : ∀ i ∈ U \ S, f i = ⟨(i.val + c) % (2 * c), Nat.mod_lt _ (by have := i.2; omega)⟩ := by
          intro i hi
          have hHi : H i (f i) := by simpa using (hf i hi).2
          apply Fin.ext
          dsimp only
          rw [hHi.2, Nat.mod_eq_of_lt (by omega)]
        have hsub : (U \ S).image f ⊆ S \ U := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          exact (hf i hi).1
        have heq_img : (U \ S).image f = S \ U :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [Finset.card_image_of_injOn hinj, hcard]))
        rw [← heq_img]
        exact Finset.image_congr (fun i hi => hfval i hi)
      have hSU : S1 \ U = S2 \ U := by rw [hSU_eq S1 hS1, hSU_eq S2 hS2, hUS]
      ext x
      by_cases hxU : x ∈ U
      · have hx1 : x ∈ U \ S1 ↔ x ∈ U \ S2 := by rw [hUS]
        simp only [Finset.mem_sdiff, hxU, true_and] at hx1
        tauto
      · have hx2 : x ∈ S1 \ U ↔ x ∈ S2 \ U := by rw [hSU]
        simp only [Finset.mem_sdiff, hxU, not_false_eq_true, and_true] at hx2
        exact hx2
  refine ⟨E, U, hrefl, hsym, fun i => ?_, ⟨U, fun i hi _ _ _ => Or.inl hi, hUcard⟩, hmin, ?_⟩
  · convert hdeg i
  · convert le_antisymm hle hge


abbrev starBlk (c d : ℕ) (i : Fin (c * (d + 1))) : ℕ := i.val / (d + 1)
abbrev starOff (c d : ℕ) (i : Fin (c * (d + 1))) : ℕ := i.val % (d + 1)

lemma starBlk_lt {c d : ℕ} (i : Fin (c * (d + 1))) : starBlk c d i < c :=
  Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)

lemma starOff_lt {c d : ℕ} (i : Fin (c * (d + 1))) : starOff c d i < d + 1 :=
  Nat.mod_lt _ (by omega)

def starMkV (c d : ℕ) (t r : ℕ) (ht : t < c) (hr : r < d + 1) : Fin (c * (d + 1)) :=
  ⟨t * (d + 1) + r, by
    have h1 : t * (d + 1) + r < t * (d + 1) + (d + 1) := Nat.add_lt_add_left hr _
    have h2 : (t + 1) * (d + 1) ≤ c * (d + 1) := Nat.mul_le_mul_right (d + 1) ht
    nlinarith⟩

lemma starMkV_blk {c d t r : ℕ} {ht : t < c} {hr : r < d + 1} :
    starBlk c d (starMkV c d t r ht hr) = t := by
  simp only [starBlk, starMkV]
  rw [mul_comm t (d + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

lemma starMkV_off {c d t r : ℕ} {ht : t < c} {hr : r < d + 1} :
    starOff c d (starMkV c d t r ht hr) = r := by
  simp only [starOff, starMkV]
  rw [mul_comm t (d + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma starMkV_eq {c d : ℕ} (i : Fin (c * (d + 1))) :
    starMkV c d (starBlk c d i) (starOff c d i) (starBlk_lt i) (starOff_lt i) = i := by
  apply Fin.ext
  simp only [starMkV, starBlk, starOff]
  rw [mul_comm, Nat.div_add_mod]

abbrev starU (c d : ℕ) : Finset (Fin (c * (d + 1))) :=
  Finset.univ.filter (fun i =>
    (starBlk c d i < c / 2 ∧ starOff c d i = 0) ∨ (c / 2 ≤ starBlk c d i ∧ starOff c d i ≠ 0))

abbrev starH (c d : ℕ) (i j : Fin (c * (d + 1))) : Prop :=
  i ∈ starU c d ∧ j ∉ starU c d ∧ starBlk c d i = starBlk c d j

open scoped Classical in
lemma upper_tight_A_ge (c d : ℕ) (hd : 0 < d) (hcpos : 0 < c) (k : ℕ) :
    (((1 + Polynomial.X : Polynomial ℕ) ^ (c / 2) *
      (1 + Polynomial.C d * Polynomial.X) ^ (c - c / 2))).coeff k ≤
    ((starU c d).powerset.filter (fun A =>
      A.card = k ∧ fitsPred (starH c d) A (Finset.univ \ starU c d) true)).card := by
  set a := c / 2
  set b := c - c / 2
  have hab : a + b = c := by omega
  let blk := starBlk c d
  let off := starOff c d
  have hblk_lt : ∀ i : Fin (c * (d + 1)), blk i < c := starBlk_lt
  have hoff_lt : ∀ i : Fin (c * (d + 1)), off i < d + 1 := starOff_lt
  let mkV := starMkV c d
  have hmkV_blk : ∀ {t r ht hr}, blk (mkV t r ht hr) = t := @starMkV_blk c d
  have hmkV_off : ∀ {t r ht hr}, off (mkV t r ht hr) = r := @starMkV_off c d
  have hmkV_eq : ∀ i : Fin (c * (d + 1)), mkV (blk i) (off i) (hblk_lt i) (hoff_lt i) = i := starMkV_eq
  set U := starU c d
  set V := Finset.univ \ U
  let H := starH c d
  set goodA : ℕ → Finset (Finset (Fin (c * (d + 1)))) := fun k =>
    U.powerset.filter (fun A => A.card = k ∧ fitsPred H A V true)
  show (((1 + Polynomial.X : Polynomial ℕ) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff k ≤ (goodA k).card
  rw [coeff_prod_poly]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
      (fun i => (goodA k).filter (fun A => (A.filter (fun x => blk x < a)).card = i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub : (Finset.range (k + 1)).biUnion
      (fun i => (goodA k).filter (fun A => (A.filter (fun x => blk x < a)).card = i)) ⊆ goodA k := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨_, _, h⟩
    exact (Finset.mem_filter.mp h).1
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  set j := k - i
  set Rset := Finset.Ico a c
  have hRcard : Rset.card = b := by simp [Rset]; omega
  have hdom_card : ((Finset.range a).powersetCard i ×ˢ
      ((Rset.powersetCard j).sigma (fun S =>
        Fintype.piFinset (fun _ : S => (Finset.univ : Finset (Fin d)))))).card =
      a.choose i * (b.choose j * d ^ j) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_range, Finset.card_sigma]
    congr 1
    calc
      ∑ S ∈ Rset.powersetCard j,
          (Fintype.piFinset (fun _ : S => (Finset.univ : Finset (Fin d)))).card
        = ∑ _S ∈ Rset.powersetCard j, d ^ j := by
            refine Finset.sum_congr rfl (fun S hS => ?_)
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
              (Finset.mem_powersetCard.mp hS).2]
      _ = b.choose j * d ^ j := by
          rw [Finset.sum_const, Finset.card_powersetCard, hRcard, smul_eq_mul]
  rw [← hdom_card]
  let build : Finset ℕ × (Σ S : Finset ℕ, S → Fin d) → Finset (Fin (c * (d + 1))) :=
    fun ⟨L, ⟨S, ch⟩⟩ =>
      L.attach.image (fun t =>
        if ht : t.1 < c then mkV t.1 0 ht (by omega) else mkV 0 0 (by omega) (by omega)) ∪
      S.attach.image (fun r =>
        if hr : r.1 < c then mkV r.1 ((ch r).val + 1) hr (by have := (ch r).2; omega)
        else mkV 0 0 (by omega) (by omega))
  refine Finset.card_le_card_of_injOn build ?_ ?_
  · rintro ⟨L, ⟨S, ch⟩⟩ hmem
    rcases Finset.mem_product.mp hmem with ⟨hL, hSch⟩
    rcases Finset.mem_powersetCard.mp hL with ⟨hLa, hLi⟩
    rcases Finset.mem_sigma.mp hSch with ⟨hS, _⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hSR, hSj⟩
    set A1 := L.attach.image (fun t =>
      if ht : t.1 < c then mkV t.1 0 ht (by omega) else mkV 0 0 (by omega) (by omega))
    set A2 := S.attach.image (fun r =>
      if hr : r.1 < c then mkV r.1 ((ch r).val + 1) hr (by have := (ch r).2; omega)
      else mkV 0 0 (by omega) (by omega))
    have hA1_mem : ∀ x ∈ A1, blk x ∈ L ∧ blk x < a ∧ off x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨t, htL⟩, _, rfl⟩
      have hta : t < a := Finset.mem_range.mp (hLa htL)
      have htc : t < c := by omega
      rw [dif_pos htc]; simp only [hmkV_blk, hmkV_off]
      exact ⟨htL, hta, trivial⟩
    have hA2_mem : ∀ x ∈ A2, ∃ (hr : blk x ∈ S), a ≤ blk x ∧ off x = (ch ⟨blk x, hr⟩).val + 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨r, hrS⟩, _, rfl⟩
      have hra : a ≤ r := (Finset.mem_Ico.mp (hSR hrS)).1
      have hrc : r < c := (Finset.mem_Ico.mp (hSR hrS)).2
      rw [dif_pos hrc]; simp only [hmkV_blk, hmkV_off]
      exact ⟨hrS, hra, trivial⟩
    have hA1_card : A1.card = i := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hLi]
      · intro t1 t2 h
        have h1c : t1.1 < c := by have := Finset.mem_range.mp (hLa t1.2); omega
        have h2c : t2.1 < c := by have := Finset.mem_range.mp (hLa t2.2); omega
        dsimp only at h
        rw [dif_pos h1c, dif_pos h2c] at h
        have hb := congrArg blk h
        simp only [hmkV_blk] at hb
        exact Subtype.ext hb
    have hA2_card : A2.card = j := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hSj]
      · intro r1 r2 h
        have h1c : r1.1 < c := (Finset.mem_Ico.mp (hSR r1.2)).2
        have h2c : r2.1 < c := (Finset.mem_Ico.mp (hSR r2.2)).2
        dsimp only at h
        rw [dif_pos h1c, dif_pos h2c] at h
        have hb := congrArg blk h
        simp only [hmkV_blk] at hb
        exact Subtype.ext hb
    have hdisj12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hlt := (hA1_mem x h1).2.1
      rcases hA2_mem x h2 with ⟨_, hge, _⟩
      omega
    have hUsub : A1 ∪ A2 ⊆ U := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨(hA1_mem x h1).2.1, (hA1_mem x h1).2.2⟩⟩
      · rcases hA2_mem x h2 with ⟨_, hge, hoff⟩
        change starOff c d x = _ at hoff
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hge, by omega⟩⟩
    have hblk_inj : Set.InjOn blk (↑(A1 ∪ A2) : Set (Fin (c * (d + 1)))) := by
      intro x hx y hy hb
      have hx' : x ∈ A1 ∪ A2 := hx
      have hy' : y ∈ A1 ∪ A2 := hy
      rcases Finset.mem_union.mp hx' with hx1 | hx2 <;> rcases Finset.mem_union.mp hy' with hy1 | hy2
      · have hx0 := (hA1_mem x hx1).2.2
        have hy0 := (hA1_mem y hy1).2.2
        rw [← hmkV_eq x, ← hmkV_eq y]; apply Fin.ext; simp only [mkV, starMkV]; rw [hb, hx0, hy0]
      · have := (hA1_mem x hx1).2.1; rcases hA2_mem y hy2 with ⟨_, hge, _⟩; omega
      · have := (hA1_mem y hy1).2.1; rcases hA2_mem x hx2 with ⟨_, hge, _⟩; omega
      · rcases hA2_mem x hx2 with ⟨hrx, _, hox⟩
        rcases hA2_mem y hy2 with ⟨hry, _, hoy⟩
        have hoff : off x = off y := by
          rw [hox, hoy]
          have : (⟨blk x, hrx⟩ : S) = ⟨blk y, hry⟩ := Subtype.ext hb
          rw [this]
        rw [← hmkV_eq x, ← hmkV_eq y]; apply Fin.ext; simp only [mkV, starMkV]; rw [hb, hoff]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUsub, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj12, hA1_card, hA2_card]; omega
    · let f : Fin (c * (d + 1)) → Fin (c * (d + 1)) := fun x =>
        if blk x < a then mkV (blk x) 1 (hblk_lt x) (by omega)
        else mkV (blk x) 0 (hblk_lt x) (by omega)
      refine ⟨f, ?_, ?_⟩
      · intro x hx y hy hxy
        have hbx : blk (f x) = blk x := by
          dsimp only [f]; split_ifs <;> exact hmkV_blk
        have hby : blk (f y) = blk y := by
          dsimp only [f]; split_ifs <;> exact hmkV_blk
        exact hblk_inj hx hy (hbx.symm.trans ((congrArg blk hxy).trans hby))
      · intro x hx
        have hxU : x ∈ U := hUsub hx
        have hbx : blk (f x) = blk x := by
          dsimp only [f]; split_ifs <;> exact hmkV_blk
        have hfxU : f x ∉ U := by
          dsimp only [f]
          split_ifs with hlt
          · simp only [U, starU, mkV, Finset.mem_filter, Finset.mem_univ, true_and, starMkV_blk, starMkV_off]
            omega
          · simp only [U, starU, mkV, Finset.mem_filter, Finset.mem_univ, true_and, starMkV_blk, starMkV_off]
            omega
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfxU⟩, by simpa using ⟨hxU, hfxU, hbx.symm⟩⟩
    · have hfilt : (A1 ∪ A2).filter (fun x => blk x < a) = A1 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hlt⟩
          · exact h1
          · rcases hA2_mem x h2 with ⟨_, hge, _⟩; omega
        · intro h1; exact ⟨Or.inl h1, (hA1_mem x h1).2.1⟩
      rw [hfilt, hA1_card]
  · rintro ⟨L1, ⟨S1, ch1⟩⟩ h1 ⟨L2, ⟨S2, ch2⟩⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hL1, hS1c⟩
    rcases Finset.mem_powersetCard.mp hL1 with ⟨hL1a, _⟩
    rcases Finset.mem_sigma.mp hS1c with ⟨hS1, _⟩
    rcases Finset.mem_powersetCard.mp hS1 with ⟨hS1R, _⟩
    rcases Finset.mem_product.mp h2 with ⟨hL2, hS2c⟩
    rcases Finset.mem_powersetCard.mp hL2 with ⟨hL2a, _⟩
    rcases Finset.mem_sigma.mp hS2c with ⟨hS2, _⟩
    rcases Finset.mem_powersetCard.mp hS2 with ⟨hS2R, _⟩
    have hL_rec : ∀ (L S : Finset ℕ) (ch : S → Fin d), L ⊆ Finset.range a → S ⊆ Rset →
        (build ⟨L, ⟨S, ch⟩⟩).image blk ∩ Finset.range a = L := by
      intro L S ch hLa hSR
      ext t
      simp only [build, Finset.mem_inter, Finset.mem_image, Finset.mem_union,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨⟨x, ⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩, rfl⟩, hta⟩
        · have huc : u < c := by have := Finset.mem_range.mp (hLa hu); omega
          rw [dif_pos huc]; simp only [hmkV_blk]; exact hu
        · have hrc : r < c := (Finset.mem_Ico.mp (hSR hr)).2
          have hra : a ≤ r := (Finset.mem_Ico.mp (hSR hr)).1
          rw [dif_pos hrc] at hta; simp only [hmkV_blk] at hta; omega
      · intro htL
        have hta : t < a := Finset.mem_range.mp (hLa htL)
        have htc : t < c := by omega
        refine ⟨⟨mkV t 0 htc (by omega), Or.inl ⟨t, htL, dif_pos htc⟩, hmkV_blk⟩, hta⟩
    have hS_rec : ∀ (L S : Finset ℕ) (ch : S → Fin d), L ⊆ Finset.range a → S ⊆ Rset →
        (build ⟨L, ⟨S, ch⟩⟩).image blk ∩ Rset = S := by
      intro L S ch hLa hSR
      ext r
      simp only [build, Finset.mem_inter, Finset.mem_image, Finset.mem_union,
        Finset.mem_attach, true_and, Subtype.exists, Rset, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨x, ⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩, rfl⟩, hra, _⟩
        · have hua : u < a := Finset.mem_range.mp (hLa hu)
          have huc : u < c := by omega
          rw [dif_pos huc] at hra; simp only [hmkV_blk] at hra; omega
        · have hsc : s < c := (Finset.mem_Ico.mp (hSR hs)).2
          rw [dif_pos hsc]; simp only [hmkV_blk]; exact hs
      · intro hrS
        have hra : a ≤ r := (Finset.mem_Ico.mp (hSR hrS)).1
        have hrc : r < c := (Finset.mem_Ico.mp (hSR hrS)).2
        refine ⟨⟨mkV r ((ch ⟨r, hrS⟩).val + 1) hrc (by have := (ch ⟨r, hrS⟩).2; omega),
          Or.inr ⟨r, hrS, dif_pos hrc⟩, hmkV_blk⟩, hra, hrc⟩
    have hLeq : L1 = L2 := by
      rw [← hL_rec L1 S1 ch1 hL1a hS1R, ← hL_rec L2 S2 ch2 hL2a hS2R, heq]
    have hSeq : S1 = S2 := by
      rw [← hS_rec L1 S1 ch1 hL1a hS1R, ← hS_rec L2 S2 ch2 hL2a hS2R, heq]
    subst hLeq; subst hSeq
    have hcheq : ch1 = ch2 := by
      funext r
      have hrc : r.1 < c := (Finset.mem_Ico.mp (hS1R r.2)).2
      have hra : a ≤ r.1 := (Finset.mem_Ico.mp (hS1R r.2)).1
      have hmem1 : mkV r.1 ((ch1 r).val + 1) hrc (by have := (ch1 r).2; omega) ∈
          build ⟨L1, ⟨S1, ch1⟩⟩ := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, dif_pos hrc⟩)
      rw [heq] at hmem1
      rcases Finset.mem_union.mp hmem1 with hL | hS
      · rcases Finset.mem_image.mp hL with ⟨u, _, hu⟩
        have hua : u.1 < a := Finset.mem_range.mp (hL1a u.2)
        have huc : u.1 < c := by omega
        rw [dif_pos huc] at hu
        have hb := congrArg blk hu
        simp only [hmkV_blk] at hb; omega
      · rcases Finset.mem_image.mp hS with ⟨s, _, hs⟩
        have hsc : s.1 < c := (Finset.mem_Ico.mp (hS1R s.2)).2
        rw [dif_pos hsc] at hs
        have hb := congrArg blk hs
        have ho := congrArg off hs
        simp only [hmkV_blk] at hb
        simp only [hmkV_off] at ho
        have hsr : s = r := Subtype.ext hb
        subst hsr
        exact Fin.ext (by omega)
    rw [hcheq]

open scoped Classical in
lemma upper_tight_B_ge (c d : ℕ) (hd : 0 < d) (hcpos : 0 < c) (k : ℕ) :
    (((1 + Polynomial.X : Polynomial ℕ) ^ (c - c / 2) *
      (1 + Polynomial.C d * Polynomial.X) ^ (c / 2))).coeff k ≤
    ((Finset.univ \ starU c d).powerset.filter (fun B =>
      B.card = k ∧ fitsPred (starH c d) B (starU c d) false)).card := by
  set a := c / 2
  set b := c - c / 2
  have hab : a + b = c := by omega
  let blk := starBlk c d
  let off := starOff c d
  have hblk_lt : ∀ i : Fin (c * (d + 1)), blk i < c := starBlk_lt
  have hoff_lt : ∀ i : Fin (c * (d + 1)), off i < d + 1 := starOff_lt
  let mkV := starMkV c d
  have hmkV_blk : ∀ {t r ht hr}, blk (mkV t r ht hr) = t := @starMkV_blk c d
  have hmkV_off : ∀ {t r ht hr}, off (mkV t r ht hr) = r := @starMkV_off c d
  have hmkV_eq : ∀ i : Fin (c * (d + 1)), mkV (blk i) (off i) (hblk_lt i) (hoff_lt i) = i := starMkV_eq
  set U := starU c d
  set V := Finset.univ \ U
  let H := starH c d
  set goodB : ℕ → Finset (Finset (Fin (c * (d + 1)))) := fun k =>
    V.powerset.filter (fun B => B.card = k ∧ fitsPred H B U false)
  show (((1 + Polynomial.X : Polynomial ℕ) ^ b *
      (1 + Polynomial.C d * Polynomial.X) ^ a)).coeff k ≤ (goodB k).card
  rw [coeff_prod_poly]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
      (fun i => (goodB k).filter (fun B => (B.filter (fun x => a ≤ blk x)).card = i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro B h1 h2
    exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub : (Finset.range (k + 1)).biUnion
      (fun i => (goodB k).filter (fun B => (B.filter (fun x => a ≤ blk x)).card = i)) ⊆ goodB k := by
    intro B hB
    rcases Finset.mem_biUnion.mp hB with ⟨_, _, h⟩
    exact (Finset.mem_filter.mp h).1
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  set j := k - i
  set Lset := Finset.Ico a c
  have hLcard : Lset.card = b := by simp [Lset]; omega
  have hdom_card : ((Lset.powersetCard i) ×ˢ
      (((Finset.range a).powersetCard j).sigma (fun S =>
        Fintype.piFinset (fun _ : S => (Finset.univ : Finset (Fin d)))))).card =
      b.choose i * (a.choose j * d ^ j) := by
    rw [Finset.card_product, Finset.card_powersetCard, hLcard, Finset.card_sigma]
    congr 1
    calc
      ∑ S ∈ (Finset.range a).powersetCard j,
          (Fintype.piFinset (fun _ : S => (Finset.univ : Finset (Fin d)))).card
        = ∑ _S ∈ (Finset.range a).powersetCard j, d ^ j := by
            refine Finset.sum_congr rfl (fun S hS => ?_)
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
              (Finset.mem_powersetCard.mp hS).2]
      _ = a.choose j * d ^ j := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, smul_eq_mul]
  rw [← hdom_card]
  let buildB : Finset ℕ × (Σ S : Finset ℕ, S → Fin d) → Finset (Fin (c * (d + 1))) :=
    fun ⟨L, ⟨S, ch⟩⟩ =>
      L.attach.image (fun t =>
        if ht : t.1 < c then mkV t.1 0 ht (by omega) else mkV 0 0 (by omega) (by omega)) ∪
      S.attach.image (fun r =>
        if hr : r.1 < c then mkV r.1 ((ch r).val + 1) hr (by have := (ch r).2; omega)
        else mkV 0 0 (by omega) (by omega))
  refine Finset.card_le_card_of_injOn buildB ?_ ?_
  · rintro ⟨L, ⟨S, ch⟩⟩ hmem
    rcases Finset.mem_product.mp hmem with ⟨hL, hSch⟩
    rcases Finset.mem_powersetCard.mp hL with ⟨hLR, hLi⟩
    rcases Finset.mem_sigma.mp hSch with ⟨hS, _⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hSa, hSj⟩
    set B1 := L.attach.image (fun t =>
      if ht : t.1 < c then mkV t.1 0 ht (by omega) else mkV 0 0 (by omega) (by omega))
    set B2 := S.attach.image (fun r =>
      if hr : r.1 < c then mkV r.1 ((ch r).val + 1) hr (by have := (ch r).2; omega)
      else mkV 0 0 (by omega) (by omega))
    have hB1_mem : ∀ x ∈ B1, blk x ∈ L ∧ a ≤ blk x ∧ off x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨t, htL⟩, _, rfl⟩
      have hta : a ≤ t := (Finset.mem_Ico.mp (hLR htL)).1
      have htc : t < c := (Finset.mem_Ico.mp (hLR htL)).2
      rw [dif_pos htc]; simp only [hmkV_blk, hmkV_off]
      exact ⟨htL, hta, trivial⟩
    have hB2_mem : ∀ x ∈ B2, ∃ (hr : blk x ∈ S), blk x < a ∧ off x = (ch ⟨blk x, hr⟩).val + 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨r, hrS⟩, _, rfl⟩
      have hra : r < a := Finset.mem_range.mp (hSa hrS)
      have hrc : r < c := by omega
      rw [dif_pos hrc]; simp only [hmkV_blk, hmkV_off]
      exact ⟨hrS, hra, trivial⟩
    have hB1_card : B1.card = i := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hLi]
      · intro t1 t2 h
        have h1c : t1.1 < c := (Finset.mem_Ico.mp (hLR t1.2)).2
        have h2c : t2.1 < c := (Finset.mem_Ico.mp (hLR t2.2)).2
        dsimp only at h
        rw [dif_pos h1c, dif_pos h2c] at h
        have hb := congrArg blk h
        simp only [hmkV_blk] at hb
        exact Subtype.ext hb
    have hB2_card : B2.card = j := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hSj]
      · intro r1 r2 h
        have h1c : r1.1 < c := by have := Finset.mem_range.mp (hSa r1.2); omega
        have h2c : r2.1 < c := by have := Finset.mem_range.mp (hSa r2.2); omega
        dsimp only at h
        rw [dif_pos h1c, dif_pos h2c] at h
        have hb := congrArg blk h
        simp only [hmkV_blk] at hb
        exact Subtype.ext hb
    have hdisj12 : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hge := (hB1_mem x h1).2.1
      rcases hB2_mem x h2 with ⟨_, hlt, _⟩
      omega
    have hVsub : B1 ∪ B2 ⊆ V := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hx with h1 | h2
      · have hge := (hB1_mem x h1).2.1
        have ho0 := (hB1_mem x h1).2.2
        change a ≤ starBlk c d x at hge
        change starOff c d x = 0 at ho0
        simp only [U, starU, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rcases hB2_mem x h2 with ⟨_, hlt, hoff⟩
        change starBlk c d x < a at hlt
        change starOff c d x = _ at hoff
        simp only [U, starU, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hblk_inj : Set.InjOn blk (↑(B1 ∪ B2) : Set (Fin (c * (d + 1)))) := by
      intro x hx y hy hb
      have hx' : x ∈ B1 ∪ B2 := hx
      have hy' : y ∈ B1 ∪ B2 := hy
      rcases Finset.mem_union.mp hx' with hx1 | hx2 <;> rcases Finset.mem_union.mp hy' with hy1 | hy2
      · have hx0 := (hB1_mem x hx1).2.2
        have hy0 := (hB1_mem y hy1).2.2
        rw [← hmkV_eq x, ← hmkV_eq y]; apply Fin.ext; simp only [mkV, starMkV]; rw [hb, hx0, hy0]
      · have := (hB1_mem x hx1).2.1; rcases hB2_mem y hy2 with ⟨_, hlt, _⟩; omega
      · have := (hB1_mem y hy1).2.1; rcases hB2_mem x hx2 with ⟨_, hlt, _⟩; omega
      · rcases hB2_mem x hx2 with ⟨hrx, _, hox⟩
        rcases hB2_mem y hy2 with ⟨hry, _, hoy⟩
        have hoff : off x = off y := by
          rw [hox, hoy]
          have : (⟨blk x, hrx⟩ : S) = ⟨blk y, hry⟩ := Subtype.ext hb
          rw [this]
        rw [← hmkV_eq x, ← hmkV_eq y]; apply Fin.ext; simp only [mkV, starMkV]; rw [hb, hoff]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hVsub, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj12, hB1_card, hB2_card]; omega
    · let f : Fin (c * (d + 1)) → Fin (c * (d + 1)) := fun x =>
        if a ≤ blk x then mkV (blk x) 1 (hblk_lt x) (by omega)
        else mkV (blk x) 0 (hblk_lt x) (by omega)
      refine ⟨f, ?_, ?_⟩
      · intro x hx y hy hxy
        have hbx : blk (f x) = blk x := by
          dsimp only [f]; split_ifs <;> exact hmkV_blk
        have hby : blk (f y) = blk y := by
          dsimp only [f]; split_ifs <;> exact hmkV_blk
        exact hblk_inj hx hy (hbx.symm.trans ((congrArg blk hxy).trans hby))
      · intro x hx
        have hxU : x ∉ U := (Finset.mem_sdiff.mp (hVsub hx)).2
        have hbx : blk (f x) = blk x := by
          dsimp only [f]; split_ifs <;> exact hmkV_blk
        have hfxU : f x ∈ U := by
          dsimp only [f]
          split_ifs with hge
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨?_, ?_⟩⟩
            · simp only [mkV, starMkV_blk]; exact hge
            · simp only [mkV, starMkV_off]; omega
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨?_, ?_⟩⟩
            · simp only [mkV, starMkV_blk]; omega
            · simp only [mkV, starMkV_off]
        exact ⟨hfxU, by simpa using ⟨hfxU, hxU, hbx⟩⟩
    · have hfilt : (B1 ∪ B2).filter (fun x => a ≤ blk x) = B1 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hge⟩
          · exact h1
          · rcases hB2_mem x h2 with ⟨_, hlt, _⟩; omega
        · intro h1; exact ⟨Or.inl h1, (hB1_mem x h1).2.1⟩
      rw [hfilt, hB1_card]
  · rintro ⟨L1, ⟨S1, ch1⟩⟩ h1 ⟨L2, ⟨S2, ch2⟩⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hL1, hS1c⟩
    rcases Finset.mem_powersetCard.mp hL1 with ⟨hL1R, _⟩
    rcases Finset.mem_sigma.mp hS1c with ⟨hS1, _⟩
    rcases Finset.mem_powersetCard.mp hS1 with ⟨hS1a, _⟩
    rcases Finset.mem_product.mp h2 with ⟨hL2, hS2c⟩
    rcases Finset.mem_powersetCard.mp hL2 with ⟨hL2R, _⟩
    rcases Finset.mem_sigma.mp hS2c with ⟨hS2, _⟩
    rcases Finset.mem_powersetCard.mp hS2 with ⟨hS2a, _⟩
    have hL_rec : ∀ (L S : Finset ℕ) (ch : S → Fin d), L ⊆ Lset → S ⊆ Finset.range a →
        (buildB ⟨L, ⟨S, ch⟩⟩).image blk ∩ Lset = L := by
      intro L S ch hLR hSa
      ext t
      simp only [buildB, Finset.mem_inter, Finset.mem_image, Finset.mem_union,
        Finset.mem_attach, true_and, Subtype.exists, Lset, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨x, ⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩, rfl⟩, hta, _⟩
        · have huc : u < c := (Finset.mem_Ico.mp (hLR hu)).2
          rw [dif_pos huc]; simp only [hmkV_blk]; exact hu
        · have hra : r < a := Finset.mem_range.mp (hSa hr)
          have hrc : r < c := by omega
          rw [dif_pos hrc] at hta; simp only [hmkV_blk] at hta; omega
      · intro htL
        have hta : a ≤ t := (Finset.mem_Ico.mp (hLR htL)).1
        have htc : t < c := (Finset.mem_Ico.mp (hLR htL)).2
        refine ⟨⟨mkV t 0 htc (by omega), Or.inl ⟨t, htL, dif_pos htc⟩, hmkV_blk⟩, hta, htc⟩
    have hS_rec : ∀ (L S : Finset ℕ) (ch : S → Fin d), L ⊆ Lset → S ⊆ Finset.range a →
        (buildB ⟨L, ⟨S, ch⟩⟩).image blk ∩ Finset.range a = S := by
      intro L S ch hLR hSa
      ext r
      simp only [buildB, Finset.mem_inter, Finset.mem_image, Finset.mem_union,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨⟨x, ⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩, rfl⟩, hra⟩
        · have hua : a ≤ u := (Finset.mem_Ico.mp (hLR hu)).1
          have huc : u < c := (Finset.mem_Ico.mp (hLR hu)).2
          rw [dif_pos huc] at hra; simp only [hmkV_blk] at hra; omega
        · have hsc : s < c := by have := Finset.mem_range.mp (hSa hs); omega
          rw [dif_pos hsc]; simp only [hmkV_blk]; exact hs
      · intro hrS
        have hra : r < a := Finset.mem_range.mp (hSa hrS)
        have hrc : r < c := by omega
        refine ⟨⟨mkV r ((ch ⟨r, hrS⟩).val + 1) hrc (by have := (ch ⟨r, hrS⟩).2; omega),
          Or.inr ⟨r, hrS, dif_pos hrc⟩, hmkV_blk⟩, hra⟩
    have hLeq : L1 = L2 := by
      rw [← hL_rec L1 S1 ch1 hL1R hS1a, ← hL_rec L2 S2 ch2 hL2R hS2a, heq]
    have hSeq : S1 = S2 := by
      rw [← hS_rec L1 S1 ch1 hL1R hS1a, ← hS_rec L2 S2 ch2 hL2R hS2a, heq]
    subst hLeq; subst hSeq
    have hcheq : ch1 = ch2 := by
      funext r
      have hra : r.1 < a := Finset.mem_range.mp (hS1a r.2)
      have hrc : r.1 < c := by omega
      have hmem1 : mkV r.1 ((ch1 r).val + 1) hrc (by have := (ch1 r).2; omega) ∈
          buildB ⟨L1, ⟨S1, ch1⟩⟩ := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, dif_pos hrc⟩)
      rw [heq] at hmem1
      rcases Finset.mem_union.mp hmem1 with hL | hS
      · rcases Finset.mem_image.mp hL with ⟨u, _, hu⟩
        have hua : a ≤ u.1 := (Finset.mem_Ico.mp (hL1R u.2)).1
        have huc : u.1 < c := (Finset.mem_Ico.mp (hL1R u.2)).2
        rw [dif_pos huc] at hu
        have hb := congrArg blk hu
        simp only [hmkV_blk] at hb; omega
      · rcases Finset.mem_image.mp hS with ⟨s, _, hs⟩
        have hsc : s.1 < c := by have := Finset.mem_range.mp (hS1a s.2); omega
        rw [dif_pos hsc] at hs
        have hb := congrArg blk hs
        have ho := congrArg off hs
        simp only [hmkV_blk] at hb
        simp only [hmkV_off] at ho
        have hsr : s = r := Subtype.ext hb
        subst hsr
        exact Fin.ext (by omega)
    rw [hcheq]

open scoped Classical in
lemma upper_tight_aux (c d : ℕ) (hd : 0 < d) :
    ∃ (E : Fin (c * (d + 1)) → Fin (c * (d + 1)) → Prop) (U : Finset (Fin (c * (d + 1)))),
      (∀ i, E i i) ∧ (∀ i j, E i j → E j i) ∧
      (∀ i, (Finset.univ.filter (fun j => E i j ∧ ¬ (i ∈ U ↔ j ∈ U))).card ≤ d) ∧
      (∃ C : Finset (Fin (c * (d + 1))), (∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C) ∧ C.card = c) ∧
      (∀ C : Finset (Fin (c * (d + 1))), (∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C) → c ≤ C.card) ∧
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin (c * (d + 1))) => ∀ i, E i (π i))).image
        (fun π => U.image (fun i => π i))).card =
      (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ (c / 2) *
        (1 + Polynomial.C d * Polynomial.X) ^ (c - c / 2))).coeff c := by
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · refine ⟨fun _ _ => True, ∅, fun _ => trivial, fun _ _ _ => trivial,
      fun i => absurd i.2 (by simp), ⟨∅, fun i hi => by simp at hi, rfl⟩, fun _ _ => Nat.zero_le _, ?_⟩
    simp only [Nat.zero_div, Nat.sub_zero, pow_zero, mul_one, Polynomial.coeff_one_zero]
    have hfilt : (Finset.univ.filter (fun π : Equiv.Perm (Fin (0 * (d + 1))) => ∀ _i : Fin (0 * (d + 1)), True)).image
        (fun π => (∅ : Finset (Fin (0 * (d + 1)))).image (fun i => π i)) = {∅} := by
      ext S
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.image_empty, Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨Equiv.refl _, fun _ => trivial, rfl⟩
    rw [hfilt, Finset.card_singleton]
  set a := c / 2
  set b := c - c / 2
  have hab : a + b = c := by omega
  let blk := starBlk c d
  let off := starOff c d
  have hblk_lt : ∀ i : Fin (c * (d + 1)), blk i < c := starBlk_lt
  have hoff_lt : ∀ i : Fin (c * (d + 1)), off i < d + 1 := starOff_lt
  let mkV := starMkV c d
  have hmkV_blk : ∀ {t r ht hr}, blk (mkV t r ht hr) = t := @starMkV_blk c d
  have hmkV_off : ∀ {t r ht hr}, off (mkV t r ht hr) = r := @starMkV_off c d
  have hmkV_eq : ∀ i : Fin (c * (d + 1)), mkV (blk i) (off i) (hblk_lt i) (hoff_lt i) = i := starMkV_eq
  set U := starU c d
  let H := starH c d
  let E : Fin (c * (d + 1)) → Fin (c * (d + 1)) → Prop :=
    fun i j => (i ∈ U ↔ j ∈ U) ∨ H i j ∨ H j i
  have hH : ∀ i j, H i j → i ∈ U ∧ j ∉ U := fun _ _ h => ⟨h.1, h.2.1⟩
  have hrefl : ∀ i, E i i := fun _ => Or.inl Iff.rfl
  have hsym : ∀ i j, E i j → E j i := by
    intro i j h
    rcases h with hiff | (h1 | h2)
    · exact Or.inl hiff.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  have hdeg : ∀ i, (Finset.univ.filter (fun j => E i j ∧ ¬ (i ∈ U ↔ j ∈ U))).card ≤ d := by
    intro i
    have hsub : Finset.univ.filter (fun j => E i j ∧ ¬ (i ∈ U ↔ j ∈ U)) ⊆
        (Finset.univ.filter (fun j => blk j = blk i ∧ j ≠ i)) := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hEij, hdiff⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rcases hEij with hiff | (h1 | h2)
        · exact False.elim (hdiff hiff)
        · exact h1.2.2.symm
        · exact h2.2.2
      · intro hji; subst hji; exact hdiff Iff.rfl
    have hblk_card : (Finset.univ.filter (fun j : Fin (c * (d + 1)) => blk j = blk i)).card = d + 1 := by
      have heq : Finset.univ.filter (fun j : Fin (c * (d + 1)) => blk j = blk i) =
          (Finset.univ : Finset (Fin (d + 1))).image (fun r : Fin (d + 1) => mkV (blk i) r.val (hblk_lt i) r.2) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hb
          refine ⟨⟨off j, hoff_lt j⟩, ?_⟩
          apply Fin.ext
          simp only [mkV, starMkV, blk, starBlk, off, starOff] at hb ⊢
          rw [← hb, mul_comm, Nat.div_add_mod]
        · rintro ⟨r, rfl⟩
          exact hmkV_blk
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro r1 r2 h
        have ho := congrArg off h
        dsimp only at ho
        simp only [hmkV_off] at ho
        exact Fin.ext ho
    have herase : Finset.univ.filter (fun j : Fin (c * (d + 1)) => blk j = blk i ∧ j ≠ i) =
        (Finset.univ.filter (fun j : Fin (c * (d + 1)) => blk j = blk i)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    have himem : i ∈ Finset.univ.filter (fun j : Fin (c * (d + 1)) => blk j = blk i) := by
      simp
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [herase, Finset.card_erase_of_mem himem, hblk_card]
    omega
  set centers : Finset (Fin (c * (d + 1))) :=
    (Finset.univ : Finset (Fin c)).image (fun t : Fin c => mkV t.val 0 t.2 (by omega))
  have hcenters_card : centers.card = c := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro t1 t2 h
      have hb := congrArg blk h
      dsimp only at hb
      simp only [hmkV_blk] at hb
      exact Fin.ext hb
  have hcenters_cov : ∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ centers ∨ j ∈ centers := by
    intro i hiU j hjU hEij
    have hblk_eq : blk i = blk j := by
      rcases hEij with hiff | (h1 | h2)
      · exact False.elim (hjU (hiff.mp hiU))
      · exact h1.2.2
      · exact h2.2.2.symm
    have hi_prop := (Finset.mem_filter.mp (show i ∈ starU c d from hiU)).2
    rcases hi_prop with ⟨hba, ho0⟩ | ⟨hba, _⟩
    · left
      refine Finset.mem_image.mpr ⟨⟨blk i, hblk_lt i⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      simp only [mkV, starMkV, blk, starBlk, off, starOff] at ho0 ⊢
      rw [← ho0, mul_comm, Nat.div_add_mod]
    · right
      have hj0 : off j = 0 := by
        by_contra hne
        apply hjU
        have hba' : a ≤ starBlk c d j := by
          change starBlk c d i = starBlk c d j at hblk_eq
          change a ≤ starBlk c d i at hba
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hba', hne⟩⟩
      refine Finset.mem_image.mpr ⟨⟨blk j, hblk_lt j⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      simp only [mkV, starMkV, blk, starBlk, off, starOff] at hj0 ⊢
      rw [← hj0, mul_comm, Nat.div_add_mod]
  have hmin : ∀ C : Finset (Fin (c * (d + 1))),
      (∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C) → c ≤ C.card := by
    intro C hC
    have h1 : (Finset.univ : Finset (Fin c)).card ≤ C.card := by
      refine Finset.card_le_card_of_injOn
        (fun t : Fin c =>
          let u := mkV t.val 0 t.2 (by omega)
          let v := mkV t.val 1 t.2 (by omega)
          if u ∈ C then u else v) ?_ ?_
      · intro t _
        dsimp only
        set u := mkV t.val 0 t.2 (by omega)
        set v := mkV t.val 1 t.2 (by omega)
        have hbu : starBlk c d u = t.val := hmkV_blk
        have hou : starOff c d u = 0 := hmkV_off
        have hbv : starBlk c d v = t.val := hmkV_blk
        have hov : starOff c d v = 1 := hmkV_off
        by_cases hu : u ∈ C
        · rw [if_pos hu]; exact hu
        · rw [if_neg hu]
          by_cases hta : t.val < a
          · have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hbu ▸ hta, hou⟩⟩
            have hvU : v ∉ U := by
              simp only [U, starU, Finset.mem_filter, Finset.mem_univ, true_and, hbv, hov]
              omega
            have hEuv : E u v := Or.inr (Or.inl ⟨huU, hvU, hbu.trans hbv.symm⟩)
            rcases hC u huU v hvU hEuv with h | h
            · exact False.elim (hu h)
            · exact h
          · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by omega, by omega⟩⟩
            have huU : u ∉ U := by
              simp only [U, starU, Finset.mem_filter, Finset.mem_univ, true_and, hbu, hou]
              omega
            have hEvu : E v u := Or.inr (Or.inl ⟨hvU, huU, hbv.trans hbu.symm⟩)
            rcases hC v hvU u huU hEvu with h | h
            · exact h
            · exact False.elim (hu h)
      · intro t1 _ t2 _ heq
        dsimp only at heq
        have hb := congrArg blk heq
        split_ifs at hb
        · simp only [hmkV_blk] at hb; exact Fin.ext hb
        · simp only [hmkV_blk] at hb; exact Fin.ext hb
        · simp only [hmkV_blk] at hb; exact Fin.ext hb
        · simp only [hmkV_blk] at hb; exact Fin.ext hb
    simpa using h1
  have hle : ((Finset.univ.filter (fun π : Equiv.Perm (Fin (c * (d + 1))) => ∀ i, E i (π i))).image
      (fun π => U.image (fun i => π i))).card ≤
      (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ a *
        (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff c :=
    upper_bound_of_eligible E U c d hd hsym hdeg ⟨centers, hcenters_cov, hcenters_card⟩
  set V := Finset.univ \ U
  set goodA : ℕ → Finset (Finset (Fin (c * (d + 1)))) := fun k =>
    U.powerset.filter (fun A => A.card = k ∧ fitsPred H A V true)
  set goodB : ℕ → Finset (Finset (Fin (c * (d + 1)))) := fun k =>
    V.powerset.filter (fun B => B.card = k ∧ fitsPred H B U false)
  have hA_ge : ∀ k, (((1 + Polynomial.X : Polynomial ℕ) ^ a *
      (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff k ≤ (goodA k).card :=
    fun k => upper_tight_A_ge c d hd hcpos k
  have hB_ge : ∀ k, (((1 + Polynomial.X : Polynomial ℕ) ^ b *
      (1 + Polynomial.C d * Polynomial.X) ^ a)).coeff k ≤ (goodB k).card :=
    fun k => upper_tight_B_ge c d hd hcpos k
  have hge : (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ a *
        (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff c ≤
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin (c * (d + 1))) => ∀ i, E i (π i))).image
        (fun π => U.image (fun i => π i))).card := by
    have hF_eq : (((1 + Polynomial.X : Polynomial ℕ) ^ c * (Polynomial.X + Polynomial.C d) ^ a *
        (1 + Polynomial.C d * Polynomial.X) ^ b)).coeff c =
        ∑ k ∈ Finset.range (a + b + 1),
          (((1 + Polynomial.X : Polynomial ℕ) ^ a * (1 + Polynomial.C d * Polynomial.X) ^ b).coeff k) *
          (((1 + Polynomial.X : Polynomial ℕ) ^ b * (1 + Polynomial.C d * Polynomial.X) ^ a).coeff k) := by
      rw [← hab, sum_poly_prod_eq_F a b d]
    rw [hF_eq]
    have hsum_le : (∑ k ∈ Finset.range (a + b + 1),
        (((1 + Polynomial.X : Polynomial ℕ) ^ a * (1 + Polynomial.C d * Polynomial.X) ^ b).coeff k) *
        (((1 + Polynomial.X : Polynomial ℕ) ^ b * (1 + Polynomial.C d * Polynomial.X) ^ a).coeff k)) ≤
        ∑ k ∈ Finset.range (a + b + 1), (goodA k).card * (goodB k).card :=
      Finset.sum_le_sum (fun k _ => Nat.mul_le_mul (hA_ge k) (hB_ge k))
    refine le_trans hsum_le ?_
    have hdisjP : Set.PairwiseDisjoint (↑(Finset.range (a + b + 1)) : Set ℕ)
        (fun k => goodA k ×ˢ goodB k) := by
      intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨A, B⟩ h1 h2
      have hk1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.1
      have hk2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.1
      exact hne (hk1.symm.trans hk2)
    have hcard_bi : ((Finset.range (a + b + 1)).biUnion (fun k => goodA k ×ˢ goodB k)).card =
        ∑ k ∈ Finset.range (a + b + 1), (goodA k).card * (goodB k).card := by
      rw [Finset.card_biUnion hdisjP]
      refine Finset.sum_congr rfl (fun k _ => Finset.card_product _ _)
    rw [← hcard_bi]
    refine Finset.card_le_card_of_injOn (fun p => (U \ p.1) ∪ p.2) ?_ ?_
    · rintro ⟨A, B⟩ hp
      rcases Finset.mem_biUnion.mp hp with ⟨k, _, hAB⟩
      rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
      have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hBV : B ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      have hAk : A.card = k := (Finset.mem_filter.mp hA).2.1
      have hBk : B.card = k := (Finset.mem_filter.mp hB).2.1
      have hUS : U \ ((U \ A) ∪ B) = A := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxU, hx⟩; by_contra h; exact hx (Or.inl ⟨hxU, h⟩)
        · intro hxA; refine ⟨hAU hxA, ?_⟩
          rintro (⟨_, h⟩ | hxB)
          · exact h hxA
          · exact (Finset.mem_sdiff.mp (hBV hxB)).2 (hAU hxA)
      have hSU : ((U \ A) ∪ B) \ U = B := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨⟨hyU, _⟩ | hyB, hyU'⟩
          · exact False.elim (hyU' hyU)
          · exact hyB
        · intro hyB; exact ⟨Or.inr hyB, (Finset.mem_sdiff.mp (hBV hyB)).2⟩
      rw [Finset.mem_coe]
      dsimp only
      have hmemL : ((U \ A) ∪ B) ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin (c * (d + 1))) => ∀ i, (i ∈ U ↔ π i ∈ U) ∨ H i (π i) ∨ H (π i) i)).image (fun π => U.image (fun i => π i)) := by
        rw [large_iff U H hH, hUS, hSU]
        exact ⟨hAk.trans hBk.symm, (Finset.mem_filter.mp hA).2.2, (Finset.mem_filter.mp hB).2.2⟩
      convert hmemL
    · rintro ⟨A1, B1⟩ hp1 ⟨A2, B2⟩ hp2 heq
      rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, hAB1⟩
      rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, hAB2⟩
      have hA1U : A1 ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hAB1).1).1
      have hB1V : B1 ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hAB1).2).1
      have hA2U : A2 ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hAB2).1).1
      have hB2V : B2 ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hAB2).2).1
      have hUS : ∀ A B, A ⊆ U → B ⊆ V → U \ ((U \ A) ∪ B) = A := by
        intro A B hAU hBV
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxU, hx⟩; by_contra h; exact hx (Or.inl ⟨hxU, h⟩)
        · intro hxA; refine ⟨hAU hxA, ?_⟩
          rintro (⟨_, h⟩ | hxB)
          · exact h hxA
          · exact (Finset.mem_sdiff.mp (hBV hxB)).2 (hAU hxA)
      have hSU : ∀ A B, B ⊆ V → ((U \ A) ∪ B) \ U = B := by
        intro A B hBV
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨⟨hyU, _⟩ | hyB, hyU'⟩
          · exact False.elim (hyU' hyU)
          · exact hyB
        · intro hyB; exact ⟨Or.inr hyB, (Finset.mem_sdiff.mp (hBV hyB)).2⟩
      dsimp only at heq
      have hAeq : A1 = A2 := by rw [← hUS A1 B1 hA1U hB1V, ← hUS A2 B2 hA2U hB2V, heq]
      have hBeq : B1 = B2 := by rw [← hSU A1 B1 hB1V, ← hSU A2 B2 hB2V, heq]
      exact Prod.ext hAeq hBeq
  refine ⟨E, U, hrefl, hsym, fun i => ?_, ⟨centers, hcenters_cov, hcenters_card⟩, hmin, ?_⟩
  · convert hdeg i
  · convert le_antisymm hle hge

lemma count_eq_of_dec {α : Type*} [Fintype α]
    (d1 d1' : DecidableEq α) (d2 d2' : DecidableEq (Finset α))
    (fp fp' : Fintype (Equiv.Perm α))
    (E : α → α → Prop) (U : Finset α)
    (dp : DecidablePred (fun π : Equiv.Perm α => ∀ i, E i (π i)))
    (dp' : DecidablePred (fun π : Equiv.Perm α => ∀ i, E i (π i))) :
    (@Finset.image _ _ d2 (fun π => @Finset.image _ _ d1 (fun i => π i) U)
      (@Finset.filter _ (fun π : Equiv.Perm α => ∀ i, E i (π i)) dp (@Finset.univ _ fp))).card =
    (@Finset.image _ _ d2' (fun π => @Finset.image _ _ d1' (fun i => π i) U)
      (@Finset.filter _ (fun π : Equiv.Perm α => ∀ i, E i (π i)) dp' (@Finset.univ _ fp'))).card := by
  have h1 : d1 = d1' := Subsingleton.elim _ _
  have h2 : d2 = d2' := Subsingleton.elim _ _
  have h3 : fp = fp' := Subsingleton.elim _ _
  have h4 : dp = dp' := Subsingleton.elim _ _
  subst h1; subst h2; subst h3; subst h4; rfl

lemma deg_eq_of_dec {α : Type*} [Fintype α]
    (p : α → Prop) (dp dp' : DecidablePred p) :
    (@Finset.filter α p dp Finset.univ).card = (@Finset.filter α p dp' Finset.univ).card := by
  have h : dp = dp' := Subsingleton.elim _ _
  subst h; rfl

end PEqualNP.Outside.L_lib_1707_aux

open PEqualNP.Outside.L_lib_1707_aux in
theorem PEqualNP.Outside.L_lib_1707 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (c d : Nat), 0 < d →
  let count := fun {n : Nat} (E : Fin n → Fin n → Prop) (U : Finset (Fin n)) =>
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, E i (π i))).image
      (fun π => U.image (fun i => π i))).card
  let eligible := fun {n : Nat} (E : Fin n → Fin n → Prop) (U : Finset (Fin n)) =>
    let covers := fun C : Finset (Fin n) => ∀ i ∈ U, ∀ j, j ∉ U → E i j → i ∈ C ∨ j ∈ C
    (∀ i, E i i) ∧ (∀ i j, E i j → E j i) ∧
    (∀ i, (Finset.univ.filter (fun j => E i j ∧ ¬ (i ∈ U ↔ j ∈ U))).card ≤ d) ∧
    (∃ C : Finset (Fin n), covers C ∧ C.card = c) ∧
    (∀ C : Finset (Fin n), covers C → c ≤ C.card)
  let x : Polynomial Nat := Polynomial.X
  let upper := ((1+x)^c * (x+Polynomial.C d)^(c/2) *
    (1+Polynomial.C d*x)^(c-c/2)).coeff c
  (∀ (n : Nat) (E : Fin n → Fin n → Prop) (U : Finset (Fin n)),
    eligible E U → 2^c ≤ count E U ∧ count E U ≤ upper) ∧
  (∃ (E : Fin (2*c) → Fin (2*c) → Prop) (U : Finset (Fin (2*c))),
    eligible E U ∧ count E U = 2^c) ∧
  (∃ (E : Fin (c*(d+1)) → Fin (c*(d+1)) → Prop) (U : Finset (Fin (c*(d+1)))),
    eligible E U ∧ count E U = upper) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro c d hd
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro n E U ⟨hrefl, hsym, hdeg, hcov, hmin⟩
    refine ⟨?_, ?_⟩
    · exact lower_bound_of_eligible E U c hrefl hsym hmin
    · exact upper_bound_of_eligible E U c d hd hsym hdeg hcov
  · rcases lower_tight_aux c d hd with ⟨E, U, hrefl, hsym, hdeg, hcov, hmin, hcnt⟩
    refine ⟨E, U, ⟨hrefl, hsym, ?_, hcov, hmin⟩, ?_⟩
    · intro i
      rw [deg_eq_of_dec _ _ _]
      exact hdeg i
    · rw [count_eq_of_dec _ _ _ _ _ _ E U _ _]
      exact hcnt
  · rcases upper_tight_aux c d hd with ⟨E, U, hrefl, hsym, hdeg, hcov, hmin, hcnt⟩
    refine ⟨E, U, ⟨hrefl, hsym, ?_, hcov, hmin⟩, ?_⟩
    · intro i
      rw [deg_eq_of_dec _ _ _]
      exact hdeg i
    · rw [count_eq_of_dec _ _ _ _ _ _ E U _ _]
      exact hcnt
