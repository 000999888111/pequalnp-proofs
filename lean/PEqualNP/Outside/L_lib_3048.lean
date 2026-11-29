import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3048_aux

section hall

variable {k q a m : ℕ}

def fitsA (N : Fin m → Fin a → Finset (Fin k)) (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (U : Finset (Fin a)) : Prop :=
  ∃ g : Fin a → Fin q, Set.InjOn g (U : Set (Fin a)) ∧ ∀ i ∈ U, ∀ v ∈ N h i, v ∉ D → g i ≠ c v

noncomputable def av (N : Fin m → Fin a → Finset (Fin k)) (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (i : Fin a) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun γ => ∀ v ∈ N h i, v ∉ D → γ ≠ c v)

theorem mem_av (N : Fin m → Fin a → Finset (Fin k)) (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (i : Fin a) (γ : Fin q) : γ ∈ av N D c h i ↔ ∀ v ∈ N h i, v ∉ D → γ ≠ c v := by
  unfold av
  simp

theorem fits_card (N : Fin m → Fin a → Finset (Fin k)) (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (U : Finset (Fin a)) (hf : fitsA N D c h U) : U.card ≤ (U.biUnion (av N D c h)).card := by
  classical
  obtain ⟨g, hg, hgc⟩ := hf
  apply Finset.card_le_card_of_injOn g
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨i, hi, (mem_av N D c h i (g i)).mpr (hgc i hi)⟩
  · exact hg

theorem fits_of_hall (N : Fin m → Fin a → Finset (Fin k)) (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (hh : ∀ s : Finset (Fin a), s.card ≤ (s.biUnion (av N D c h)).card) :
    fitsA N D c h Finset.univ := by
  classical
  obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (av N D c h)).mp hh
  refine ⟨f, fun x _ y _ hxy => hf hxy, fun i _ => (mem_av N D c h i (f i)).mp (hfm i)⟩

theorem fail_union (N : Fin m → Fin a → Finset (Fin k)) (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (hp : ∀ U : Finset (Fin a), U ≠ Finset.univ → fitsA N D c h U)
    (hfail : ¬ fitsA N D c h Finset.univ) : (Finset.univ.biUnion (av N D c h)).card < a := by
  classical
  by_contra hc
  apply hfail
  apply fits_of_hall
  intro s
  by_cases hs : s = Finset.univ
  · rw [hs]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · exact fits_card N D c h s (hp s hs)

def IsPat (N : Fin m → Fin a → Finset (Fin k)) (h : Fin m) (P : Finset (Fin k × Fin q)) : Prop :=
  ∃ C : Finset (Fin q), C.card = q - a + 1 ∧ ∃ f : Fin q → Fin a → Fin k,
    (∀ γ ∈ C, ∀ i, f γ i ∈ N h i) ∧ P = (C ×ˢ (Finset.univ : Finset (Fin a))).image (fun z => (f z.1 z.2, z.1))

noncomputable def Pat (N : Fin m → Fin a → Finset (Fin k)) (h : Fin m) : Finset (Finset (Fin k × Fin q)) := by
  classical
  exact Finset.univ.filter (fun P => IsPat N h P)

theorem mem_Pat (N : Fin m → Fin a → Finset (Fin k)) (h : Fin m) (P : Finset (Fin k × Fin q)) :
    P ∈ Pat N h ↔ IsPat N h P := by
  unfold Pat
  simp

def matched (D : Finset (Fin k)) (c : Fin k → Fin q) (P : Finset (Fin k × Fin q)) : Prop :=
  ∀ z ∈ P, z.1 ∉ D ∧ c z.1 = z.2

theorem pat_card (N : Fin m → Fin a → Finset (Fin k)) (h : Fin m) (P : Finset (Fin k × Fin q))
    (hP : IsPat N h P) : P.card ≤ a * (q - a + 1) := by
  obtain ⟨C, hC, f, -, rfl⟩ := hP
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, hC, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

theorem matched_fail (N : Fin m → Fin a → Finset (Fin k)) (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (haq : a ≤ q) (ha : 1 ≤ a) (P : Finset (Fin k × Fin q)) (hP : IsPat N h P)
    (hm : matched D c P) : ¬ fitsA N D c h Finset.univ := by
  classical
  intro hf
  have h1 := fits_card N D c h Finset.univ hf
  obtain ⟨C, hC, f, hfN, rfl⟩ := hP
  have hsub : Finset.univ.biUnion (av N D c h) ⊆ Cᶜ := by
    intro γ hγ
    rw [Finset.mem_biUnion] at hγ
    obtain ⟨i, -, hi⟩ := hγ
    rw [Finset.mem_compl]
    intro hγC
    have hz := hm (f γ i, γ) (Finset.mem_image.mpr ⟨(γ, i), Finset.mem_product.mpr ⟨hγC, Finset.mem_univ _⟩, rfl⟩)
    exact (mem_av N D c h i γ).mp hi (f γ i) (hfN γ hγC i) hz.1 hz.2.symm
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin, hC] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem fail_matched (N : Fin m → Fin a → Finset (Fin k)) (D : Finset (Fin k)) (c : Fin k → Fin q)
    (h : Fin m) (haq : a ≤ q) (hp : ∀ U : Finset (Fin a), U ≠ Finset.univ → fitsA N D c h U)
    (hfail : ¬ fitsA N D c h Finset.univ) : ∃ P, IsPat N h P ∧ matched D c P := by
  classical
  have hu := fail_union N D c h hp hfail
  have hc : q - a + 1 ≤ (Finset.univ.biUnion (av N D c h))ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨C, hCs, hCc⟩ := Finset.exists_subset_card_eq hc
  have hblk : ∀ γ ∈ C, ∀ i, ∃ v, v ∈ N h i ∧ v ∉ D ∧ c v = γ := by
    intro γ hγ i
    have h1 := hCs hγ
    rw [Finset.mem_compl, Finset.mem_biUnion] at h1
    have h2 : γ ∉ av N D c h i := fun hm => h1 ⟨i, Finset.mem_univ _, hm⟩
    rw [mem_av] at h2
    push_neg at h2
    obtain ⟨v, hv1, hv2, hv3⟩ := h2
    exact ⟨v, hv1, hv2, hv3.symm⟩
  have hblk' : ∀ γ : Fin q, ∀ i : Fin a, ∃ v : Fin k, γ ∈ C → (v ∈ N h i ∧ v ∉ D ∧ c v = γ) := by
    intro γ i
    by_cases hγ : γ ∈ C
    · obtain ⟨v, hv⟩ := hblk γ hγ i
      exact ⟨v, fun _ => hv⟩
    · by_cases hk : Nonempty (Fin k)
      · exact ⟨Classical.choice hk, fun h' => absurd h' hγ⟩
      · have hCe : C = ∅ := by
          have hq1 : 1 ≤ C.card := by omega
          obtain ⟨γ0, hγ0⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
          obtain ⟨v, -⟩ := hblk γ0 hγ0 i
          exact absurd ⟨v⟩ hk
        rw [hCe] at hCc
        simp at hCc
  choose f hf using hblk'
  refine ⟨(C ×ˢ (Finset.univ : Finset (Fin a))).image (fun z => (f z.1 z.2, z.1)),
    ⟨C, hCc, f, fun γ hγ i => (hf γ i hγ).1, rfl⟩, ?_⟩
  intro z hz
  rw [Finset.mem_image] at hz
  obtain ⟨⟨γ, i⟩, hγi, rfl⟩ := hz
  rw [Finset.mem_product] at hγi
  exact ⟨(hf γ i hγi.1).2.1, (hf γ i hγi.1).2.2⟩

theorem card_small (k q d : ℕ) :
    ((Finset.univ : Finset (Finset (Fin k × Fin q))).filter (fun P => P.card ≤ d)).card =
      ∑ j ∈ Finset.range (d+1), Nat.choose (k*q) j := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin k × Fin q))).filter (fun P => P.card ≤ d) =
      (Finset.range (d+1)).biUnion (fun j => Finset.powersetCard j Finset.univ) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hP
      exact ⟨P.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [h, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro i _ j _ hij
    show Disjoint (Finset.powersetCard i Finset.univ) (Finset.powersetCard j Finset.univ)
    rw [Finset.disjoint_left]
    intro P h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    exact hij (h1.2.symm.trans h2.2)

end hall

section main

variable {k q a m : ℕ}

theorem main_aux (h3 : 3 ≤ a) (haq : a ≤ q) (N : Fin m → Fin a → Finset (Fin k)) :
    ∃ B : Finset (Finset (Fin k × Fin q)), ∃ J : Finset (Fin m),
      (∀ P ∈ B, P.card ≤ a * (q - a + 1)) ∧ J.card ≤ B.card ∧
      B.card ≤ (∑ j ∈ Finset.range (a * (q - a + 1) + 1), Nat.choose (k*q) j) ∧
      ∀ (D : Finset (Fin k)) (c : Fin k → Fin q),
        (∀ h, ∀ U : Finset (Fin a), U ≠ Finset.univ → fitsA N D c h U) →
        ((∀ h, fitsA N D c h Finset.univ) ↔ ∀ P ∈ B, ¬ matched D c P) ∧
        ((∀ h, fitsA N D c h Finset.univ) ↔ ∀ h ∈ J, fitsA N D c h Finset.univ) := by
  classical
  let B : Finset (Finset (Fin k × Fin q)) := Finset.univ.biUnion (Pat N)
  have hB : ∀ P ∈ B, ∃ h, IsPat N h P := by
    intro P hP
    obtain ⟨h, -, hh⟩ := Finset.mem_biUnion.mp hP
    exact ⟨h, (mem_Pat N h P).mp hh⟩
  let par : B → Fin m := fun P => Classical.choose (hB P.1 P.2)
  have hpar : ∀ P : B, IsPat N (par P) P.1 := fun P => Classical.choose_spec (hB P.1 P.2)
  let J : Finset (Fin m) := B.attach.image par
  refine ⟨B, J, ?_, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨h, hh⟩ := hB P hP
    exact pat_card N h P hh
  · exact Finset.card_image_le.trans (by simp)
  · rw [← card_small]
    apply Finset.card_le_card
    intro P hP
    rw [Finset.mem_filter]
    obtain ⟨h, hh⟩ := hB P hP
    exact ⟨Finset.mem_univ _, pat_card N h P hh⟩
  · intro D c hp
    have hfm : ∀ h, ¬ fitsA N D c h Finset.univ → ∃ P ∈ B, matched D c P := by
      intro h hf
      obtain ⟨P, hP, hm⟩ := fail_matched N D c h haq (hp h) hf
      exact ⟨P, Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, (mem_Pat N h P).mpr hP⟩, hm⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hall P hP hm
      obtain ⟨h, hh⟩ := hB P hP
      exact matched_fail N D c h haq (by omega) P hh hm (hall h)
    · intro hno h
      by_contra hf
      obtain ⟨P, hP, hm⟩ := hfm h hf
      exact hno P hP hm
    · intro hall h _
      exact hall h
    · intro hJ h
      by_contra hf
      obtain ⟨P, hP, hm⟩ := hfm h hf
      have hpJ : par ⟨P, hP⟩ ∈ J := Finset.mem_image.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩
      exact matched_fail N D c _ haq (by omega) P (hpar ⟨P, hP⟩) hm (hJ _ hpJ)

end main

end PEqualNP.Outside.L_lib_3048_aux

theorem PEqualNP.Outside.L_lib_3048 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k q a m : Nat, 3 ≤ a → a ≤ q →
  ∀ N : Fin m → Fin a → Finset (Fin k),
  let d := a * (q-a+1)
  let fits := fun (D : Finset (Fin k)) (c : Fin k → Fin q)
      (h : Fin m) (U : Finset (Fin a)) =>
    ∃ g : Fin a → Fin q, Set.InjOn g (U : Set (Fin a)) ∧
      ∀ i ∈ U, ∀ v ∈ N h i, v ∉ D → g i ≠ c v
  let full := (Finset.univ : Finset (Fin a))
  ∃ B : Finset (Finset (Fin k × Fin q)), ∃ J : Finset (Fin m),
    (∀ P ∈ B, P.card ≤ d) ∧ J.card ≤ B.card ∧
    B.card ≤ (∑ j ∈ Finset.range (d+1), Nat.choose (k*q) j) ∧
    ∀ (D : Finset (Fin k)) (c : Fin k → Fin q),
      (∀ h, ∀ U : Finset (Fin a), U ≠ full → fits D c h U) →
      ((∀ h, fits D c h full) ↔
        ∀ P ∈ B, ¬ (∀ z ∈ P, z.1 ∉ D ∧ c z.1 = z.2)) ∧
      ((∀ h, fits D c h full) ↔ ∀ h ∈ J, fits D c h full) := by
  intro k q a m h3 haq N
  dsimp only
  exact PEqualNP.Outside.L_lib_3048_aux.main_aux h3 haq N
