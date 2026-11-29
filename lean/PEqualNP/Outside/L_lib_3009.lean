import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3009
open Finset

private abbrev LL (q : ℕ) := {s : Finset (Fin q) // s.Nonempty}

private def Fits {q a b : ℕ} (x : Fin a → LL q) (y : Fin b → LL q) : Prop :=
  ∃ (f : Fin a → Fin q) (g : Fin b → Fin q),
    (∀ i, f i ∈ (x i).val) ∧ (∀ j, g j ∈ (y j).val) ∧ ∀ i j, f i ≠ g j

private def Transv {q : ℕ} (P : Finset (Finset (Fin q))) (S : Finset (Fin q)) : Prop :=
  ∀ s ∈ P, ∃ c ∈ s, c ∈ S

instance decTransv {q : ℕ} (P : Finset (Finset (Fin q))) : DecidablePred (Transv P) :=
  fun S => by unfold Transv; infer_instance

private def img {q a : ℕ} (x : Fin a → LL q) : Finset (Finset (Fin q)) := univ.image (fun i => (x i).1)

private def FitsL {q b : ℕ} (P : Finset (Finset (Fin q))) (y : Fin b → LL q) : Prop :=
  ∃ S, Transv P S ∧ ∀ j, ∃ c ∈ (y j).1, c ∉ S

private theorem fits_iff {q a b : ℕ} (x : Fin a → LL q) (y : Fin b → LL q) :
    Fits x y ↔ FitsL (img x) y := by
  classical
  constructor
  · rintro ⟨f, g, hf, hg, hfg⟩
    refine ⟨univ.image f, ?_, fun j => ⟨g j, hg j, ?_⟩⟩
    · intro s hs
      simp only [img, mem_image, mem_univ, true_and] at hs
      obtain ⟨i, rfl⟩ := hs
      exact ⟨f i, hf i, mem_image_of_mem _ (mem_univ _)⟩
    · simp only [mem_image, mem_univ, true_and, not_exists]
      intro i h; exact hfg i j h
  · rintro ⟨S, hS, hT⟩
    have hS' : ∀ i, ∃ c ∈ (x i).1, c ∈ S := fun i =>
      hS _ (by simp only [img, mem_image, mem_univ, true_and]; exact ⟨i, rfl⟩)
    choose f hf1 hf2 using hS'
    choose g hg1 hg2 using hT
    exact ⟨f, g, hf1, hg1, fun i j h => hg2 j (h ▸ hf2 i)⟩

private theorem fits_symm {q a b : ℕ} (x : Fin a → LL q) (y : Fin b → LL q) :
    Fits x y ↔ Fits y x := by
  constructor
  · rintro ⟨f, g, hf, hg, h⟩; exact ⟨g, f, hg, hf, fun i j e => h j i e.symm⟩
  · rintro ⟨f, g, hf, hg, h⟩; exact ⟨g, f, hg, hf, fun i j e => h j i e.symm⟩

private def mins {q : ℕ} (U : Finset (Finset (Fin q))) : Finset (Finset (Fin q)) :=
  U.filter (fun s => ∀ s' ∈ U, s' ⊆ s → s' = s)

private theorem mins_sub {q : ℕ} (U : Finset (Finset (Fin q))) : mins U ⊆ U := filter_subset _ _

private theorem mins_anti {q : ℕ} (U : Finset (Finset (Fin q))) :
    ∀ s ∈ mins U, ∀ t ∈ mins U, s ⊆ t → s = t := by
  intro s hs t ht hst
  simp only [mins, mem_filter] at hs ht
  exact ht.2 s hs.1 hst

private theorem exists_mins {q : ℕ} (U : Finset (Finset (Fin q))) :
    ∀ s ∈ U, ∃ s' ∈ mins U, s' ⊆ s := by
  intro s hs
  have hne : (U.filter (fun s' => s' ⊆ s)).Nonempty := ⟨s, mem_filter.2 ⟨hs, subset_refl _⟩⟩
  obtain ⟨s', hs', hmin⟩ := exists_min_image _ (fun s' : Finset (Fin q) => s'.card) hne
  rw [mem_filter] at hs'
  refine ⟨s', ?_, hs'.2⟩
  simp only [mins, mem_filter]
  refine ⟨hs'.1, fun s'' h1 h2 => ?_⟩
  have := hmin s'' (mem_filter.2 ⟨h1, h2.trans hs'.2⟩)
  exact eq_of_subset_of_card_le h2 this

private theorem transv_mins {q : ℕ} (U : Finset (Finset (Fin q))) (S : Finset (Fin q)) :
    Transv (mins U) S ↔ Transv U S := by
  constructor
  · intro h s hs
    obtain ⟨s', hs', hsub⟩ := exists_mins U s hs
    obtain ⟨c, hc, hcS⟩ := h s' hs'
    exact ⟨c, hsub hc, hcS⟩
  · intro h s hs; exact h s (mins_sub U hs)

private theorem co_img {q b : ℕ} (y : Fin b → LL q) (S : Finset (Fin q)) :
    (∀ j, ∃ c ∈ (y j).1, c ∉ S) ↔ ∀ g ∈ img y, ¬ g ⊆ S := by
  constructor
  · intro h g hg hgS
    simp only [img, mem_image, mem_univ, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    obtain ⟨c, hc, hcS⟩ := h j
    exact hcS (hgS hc)
  · intro h j
    have := h _ (by simp only [img, mem_image, mem_univ, true_and]; exact ⟨j, rfl⟩)
    rw [not_subset] at this
    obtain ⟨c, hc, hcS⟩ := this
    exact ⟨c, hc, hcS⟩

private theorem co_mins {q : ℕ} (U : Finset (Finset (Fin q))) (S : Finset (Fin q)) :
    (∀ g ∈ mins U, ¬ g ⊆ S) ↔ ∀ g ∈ U, ¬ g ⊆ S := by
  constructor
  · intro h g hg hgS
    obtain ⟨g', hg', hsub⟩ := exists_mins U g hg
    exact h g' hg' (hsub.trans hgS)
  · intro h g hg; exact h g (mins_sub U hg)

private theorem exists_real {q a : ℕ} (F : Finset (Finset (Fin q))) (hne : F.Nonempty)
    (hs : ∀ s ∈ F, s.Nonempty) (hc : F.card ≤ a) : ∃ x : Fin a → LL q, img x = F := by
  classical
  obtain ⟨s0, hs0⟩ := hne
  let e := F.equivFin
  refine ⟨fun i => if h : i.val < F.card then ⟨(e.symm ⟨i.val, h⟩).1, hs _ (e.symm _).2⟩
    else ⟨s0, hs s0 hs0⟩, ?_⟩
  ext s
  simp only [img, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.val < F.card
    · rw [dif_pos h] at hi; rw [← hi]; exact (e.symm _).2
    · rw [dif_neg h] at hi; rw [← hi]; exact hs0
  · intro hsF
    let k := e ⟨s, hsF⟩
    refine ⟨⟨k.val, by omega⟩, ?_⟩
    have hk : k.val < F.card := k.2
    simp only [dif_pos hk]
    have : e.symm ⟨k.val, hk⟩ = ⟨s, hsF⟩ := by
      show e.symm k = _
      exact e.symm_apply_apply _
    rw [this]

private def Below {q : ℕ} (F' F : Finset (Finset (Fin q))) : Prop := ∀ s ∈ F, ∃ s' ∈ F', s' ⊆ s

private theorem below_iff {q : ℕ} (F' F : Finset (Finset (Fin q))) :
    (∃ S, Transv F' S ∧ ¬ Transv F S) ↔ ¬ Below F' F := by
  classical
  constructor
  · rintro ⟨S, h1, h2⟩ hb
    apply h2
    intro s hs
    obtain ⟨s', hs', hsub⟩ := hb s hs
    obtain ⟨c, hc, hcS⟩ := h1 s' hs'
    exact ⟨c, hsub hc, hcS⟩
  · intro hb
    simp only [Below, not_forall, not_exists, not_and] at hb
    obtain ⟨s, hs, hno⟩ := hb
    refine ⟨univ \ s, ?_, ?_⟩
    · intro s' hs'
      have := hno s' hs'
      rw [not_subset] at this
      obtain ⟨c, hc, hcs⟩ := this
      exact ⟨c, hc, by simp [hcs]⟩
    · intro h
      obtain ⟨c, hc, hcS⟩ := h s hs
      simp [hc] at hcS

private def Tr {q : ℕ} (F : Finset (Finset (Fin q))) : Finset (Finset (Fin q)) :=
  mins (univ.filter (fun S => Transv F S))

private theorem transv_mono {q : ℕ} (F : Finset (Finset (Fin q))) (S T : Finset (Fin q))
    (h : T ⊆ S) (hT : Transv F T) : Transv F S := by
  intro s hs
  obtain ⟨c, hc, hcT⟩ := hT s hs
  exact ⟨c, hc, h hcT⟩

private theorem fitsL_tr {q b : ℕ} (F' F : Finset (Finset (Fin q))) (y : Fin b → LL q)
    (hy : img y = Tr F) : FitsL F' y ↔ ¬ Below F' F := by
  rw [← below_iff]
  unfold FitsL
  constructor
  · rintro ⟨S, h1, h2⟩
    refine ⟨S, h1, fun hS => ?_⟩
    rw [co_img, hy, Tr, co_mins] at h2
    exact h2 S (by simp [hS]) (subset_refl _)
  · rintro ⟨S, h1, h2⟩
    refine ⟨S, h1, ?_⟩
    rw [co_img, hy, Tr, co_mins]
    intro g hg hgS
    simp only [mem_filter, mem_univ, true_and] at hg
    exact h2 (transv_mono F S g hgS hg)

private def Pprof {q : ℕ} (m : ℕ) (F : Finset (Finset (Fin q))) : Prop :=
  F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t

private def Sing (q : ℕ) : Finset (Finset (Fin q)) := univ.image (fun c => ({c} : Finset (Fin q)))

private theorem card_sing (q : ℕ) : (Sing q).card = q := by
  unfold Sing
  rw [card_image_of_injective _ (fun a b h => by simpa using h)]
  simp

private theorem card_tr {q : ℕ} (F : Finset (Finset (Fin q))) : (Tr F).card ≤ q.choose (q / 2) := by
  have h : IsAntichain (· ⊆ ·) (SetLike.coe (Tr F)) := by
    intro s hs t ht hne hst
    exact hne (mins_anti _ s hs t ht hst)
  have := h.sperner
  simpa using this

private noncomputable def ind (P : Prop) : ℚ := @ite ℚ P (Classical.propDecidable P) 1 0

private theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by
  unfold ind; exact @if_pos P (Classical.propDecidable P) h ℚ 1 0

private theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind; exact @if_neg P (Classical.propDecidable P) h ℚ 1 0

private theorem tri_indep {ι Z : Type} [Fintype ι] [Fintype Z] (u : ι → Z → ℚ) (wt : ι → Z → ℚ)
    (le : ι → ι → Prop) (μ : ι → ℕ)
    (hφ : ∀ α β, ∑ z, wt β z * u α z = ind (le α β))
    (hrefl : ∀ α, le α α)
    (hstrict : ∀ α β, le α β → α ≠ β → μ β < μ α) : LinearIndependent ℚ u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  obtain ⟨i0, hi0⟩ := not_forall.mp hne
  have hS : (univ.filter (fun i => g i ≠ 0)).Nonempty := ⟨i0, by simp [hi0]⟩
  obtain ⟨β, hβ, hmax⟩ := exists_max_image _ μ hS
  have h1 : ∑ z, wt β z * (∑ i, g i • u i) z = 0 := by rw [hg]; simp
  have h2 : ∑ z, wt β z * (∑ i, g i • u i) z = ∑ i, g i * ind (le i β) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    rw [← hφ i β, Finset.mul_sum]
    apply sum_congr rfl; intro z _; ring
  have h3 : ∑ i, g i * ind (le i β) = g β := by
    rw [Finset.sum_eq_single β]
    · rw [ind_pos (hrefl β), mul_one]
    · intro i _ hiβ
      by_cases hl : le i β
      · have hlt := hstrict i β hl hiβ
        by_cases hgi : g i = 0
        · simp [hgi]
        · have := hmax i (by simp [hgi]); omega
      · simp [ind_neg hl]
    · intro h; exact absurd (mem_univ β) h
  rw [mem_filter] at hβ
  exact hβ.2 (by rw [← h3, ← h2, h1])

private theorem ie_point {K : Type} [Fintype K] [DecidableEq K] (t : ℕ) (A B : K → Prop)
    (ht : ∀ T : Finset K, (∀ j ∈ T, A j ∧ B j) → T.card ≤ t) :
    ind (¬ ∃ j, A j ∧ B j) = ∑ S ∈ univ.filter (fun S : Finset K => S.card ≤ t),
      (∏ j ∈ S, -ind (A j)) * ∏ j ∈ S, ind (B j) := by
  have e1 : ind (¬∃ j, A j ∧ B j) = ∏ j, (-(ind (A j) * ind (B j)) + 1) := by
    by_cases h : ∃ j, A j ∧ B j
    · obtain ⟨j, hj⟩ := h
      rw [ind_neg (not_not_intro ⟨j, hj⟩)]; symm
      apply prod_eq_zero (mem_univ j)
      rw [ind_pos hj.1, ind_pos hj.2]; ring
    · rw [ind_pos h]; symm
      apply prod_eq_one; intro j _
      have hn : ¬(A j ∧ B j) := fun hj => h ⟨j, hj⟩
      by_cases ha : A j
      · rw [ind_pos ha, ind_neg (fun hb => hn ⟨ha, hb⟩)]; ring
      · rw [ind_neg ha]; ring
  rw [e1, prod_add]
  simp only [prod_const_one, mul_one]
  have e2 : ∀ S : Finset K, ∏ j ∈ S, -(ind (A j) * ind (B j)) =
      (∏ j ∈ S, -ind (A j)) * ∏ j ∈ S, ind (B j) := fun S => by
    rw [← prod_mul_distrib]; apply prod_congr rfl; intro j _; ring
  simp only [e2]
  symm
  rw [powerset_univ]
  apply sum_subset (filter_subset _ _)
  intro S _ hS
  simp only [mem_filter, mem_univ, true_and, not_le] at hS
  by_contra hne
  have hall : ∀ j ∈ S, A j ∧ B j := by
    intro j hj
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    rw [prod_ne_zero_iff] at h1 h2
    have a1 := h1 j hj
    have b1 := h2 j hj
    constructor
    · by_contra ha; rw [ind_neg ha] at a1; simp at a1
    · by_contra hb; rw [ind_neg hb] at b1; simp at b1
  have := ht S hall
  omega

private theorem card_small {K : Type} [Fintype K] [DecidableEq K] (t : ℕ) :
    (univ.filter (fun S : Finset K => S.card ≤ t)).card =
      ∑ j ∈ range (t+1), (Fintype.card K).choose j := by
  have : univ.filter (fun S : Finset K => S.card ≤ t) =
      (range (t+1)).biUnion (fun j => powersetCard j univ) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    constructor
    · intro h; exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [this, card_biUnion]
  · apply sum_congr rfl; intro j _; rw [card_powersetCard, card_univ]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro S h1 h2
    rw [mem_powersetCard] at h1 h2
    exact hij (h1.2.symm.trans h2.2)

private theorem rank_core {ι Z K : Type} [Fintype ι] [Fintype Z] [Fintype K] [DecidableEq K] (t : ℕ)
    (lf : K → ι → Prop) (rt : K → Z → Prop) (good : ι → Z → Prop)
    (hgood : ∀ α z, good α z ↔ ¬ ∃ j, lf j α ∧ rt j z)
    (ht : ∀ α z (T : Finset K), (∀ j ∈ T, lf j α ∧ rt j z) → T.card ≤ t)
    (hind : LinearIndependent ℚ (fun α (z : Z) => ind (good α z))) :
    Fintype.card ι ≤ ∑ j ∈ range (t+1), (Fintype.card K).choose j := by
  classical
  let W : Finset (Finset K) := univ.filter (fun S => S.card ≤ t)
  let w : Finset K → Z → ℚ := fun S z => ∏ j ∈ S, ind (rt j z)
  let wset : Finset (Z → ℚ) := W.image w
  have hspan : Set.range (fun α (z : Z) => ind (good α z)) ≤
      Submodule.span ℚ (wset : Set (Z → ℚ)) := by
    rintro _ ⟨α, rfl⟩
    show (fun z => ind (good α z)) ∈ _
    have heq : (fun z => ind (good α z)) = ∑ S ∈ W, (∏ j ∈ S, -ind (lf j α)) • w S := by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, W]
      have hg : ind (good α z) = ind (¬ ∃ j, lf j α ∧ rt j z) := by
        rw [propext (hgood α z)]
      rw [hg]
      exact ie_point t (fun j => lf j α) (fun j => rt j z) (ht α z)
    rw [heq]
    apply Submodule.sum_mem; intro S hS
    apply Submodule.smul_mem
    apply Submodule.subset_span
    simp only [wset, coe_image]
    exact ⟨S, hS, rfl⟩
  have h1 := linearIndependent_le_span_aux' _ hind (wset : Set (Z → ℚ)) hspan
  have hc : Fintype.card (↑(wset : Set (Z → ℚ))) = wset.card := by simp
  rw [hc] at h1
  calc Fintype.card ι ≤ wset.card := h1
    _ ≤ W.card := card_image_le
    _ = _ := card_small t

private def full {q : ℕ} (h : 0 < q) : LL q := ⟨univ, ⟨⟨0, h⟩, mem_univ _⟩⟩

private def flex {q : ℕ} (a : ℕ) (h : 0 < q) : Fin a → LL q := fun _ => full h

private theorem img_flex {q a : ℕ} (h : 0 < q) (ha : 0 < a) : img (flex a h) = {univ} := by
  ext s
  simp only [img, flex, full, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨⟨0, ha⟩, rfl⟩

private noncomputable def LPs (q a : ℕ) : Finset (Finset (Finset (Fin q))) := by
  classical exact univ.filter (fun F => Pprof a F ∧ F ≠ Sing q)

private theorem mem_LPs {q a : ℕ} (F : Finset (Finset (Fin q))) : F ∈ LPs q a ↔ Pprof a F ∧ F ≠ Sing q := by
  unfold LPs; simp

private theorem exists_not_sing {q m : ℕ} (F : Finset (Finset (Fin q))) (hP : Pprof m F)
    (hF : F ≠ Sing q) : ∃ c, ({c} : Finset (Fin q)) ∉ F := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hF
  ext s
  simp only [Sing, mem_image, mem_univ, true_and]
  constructor
  · intro hs
    obtain ⟨c, hc⟩ := hP.2.2.1 s hs
    exact ⟨c, hP.2.2.2 _ (h c) s hs (by simpa using hc)⟩
  · rintro ⟨c, rfl⟩; exact h c

private theorem fitsL_flex {q m b : ℕ} (hq : 0 < q) (hb : 0 < b) (F : Finset (Finset (Fin q)))
    (hP : Pprof m F) (hF : F ≠ Sing q) : FitsL F (flex b hq) := by
  obtain ⟨c, hc⟩ := exists_not_sing F hP hF
  refine ⟨univ.erase c, ?_, fun j => ⟨c, mem_univ _, by simp⟩⟩
  intro s hs
  by_contra hno
  simp only [mem_erase, mem_univ, and_true, not_exists, not_and, not_not] at hno
  have : s = {c} := by
    obtain ⟨d, hd⟩ := hP.2.2.1 s hs
    ext e; simp only [mem_singleton]
    exact ⟨fun he => hno e he, fun he => he ▸ (hno d hd) ▸ hd⟩
  exact hc (this ▸ hs)

private theorem flex_flex {q a b : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) :
    Fits (flex a (by omega : 0 < q)) (flex b (by omega : 0 < q)) := by
  rw [fits_iff, img_flex _ ha]
  refine ⟨{⟨0, by omega⟩}, ?_, fun j => ⟨⟨1, by omega⟩, mem_univ _, by
    rw [mem_singleton]; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩⟩
  intro s hs; rw [mem_singleton] at hs; subst hs
  exact ⟨⟨0, by omega⟩, mem_univ _, mem_singleton_self _⟩

private theorem sing_dead {q a b : ℕ} (hq : 0 < q) (hb : 0 < b) (x : Fin a → LL q)
    (hx : img x = Sing q) : ¬ Fits x (flex b hq) := by
  rw [fits_iff, hx]
  rintro ⟨S, h1, h2⟩
  obtain ⟨c, _, hc⟩ := h2 ⟨0, hb⟩
  obtain ⟨d, hd, hdS⟩ := h1 {c} (by simp [Sing])
  rw [mem_singleton] at hd; subst hd; exact hc hdS

private theorem sing_deadR {q a b : ℕ} (hq : 0 < q) (ha : 0 < a) (y : Fin b → LL q)
    (hy : img y = Sing q) : ¬ Fits (flex a hq) y := by
  rw [fits_iff, img_flex _ ha]
  rintro ⟨S, h1, h2⟩
  obtain ⟨c, _, hcS⟩ := h1 univ (mem_singleton_self _)
  have : ({c} : Finset (Fin q)) ∈ img y := by rw [hy]; simp [Sing]
  simp only [img, mem_image, mem_univ, true_and] at this
  obtain ⟨j, hj⟩ := this
  obtain ⟨d, hd, hdS⟩ := h2 j
  rw [hj, mem_singleton] at hd; subst hd; exact hdS hcS

private theorem card_Sing_le {q a : ℕ} (h : q ≤ a) : (Sing q).card ≤ a := by rw [card_sing]; exact h

private theorem sing_ne {q : ℕ} (hq : 0 < q) : (Sing q).Nonempty := ⟨{⟨0, hq⟩}, by simp [Sing]⟩

private theorem sing_sets {q : ℕ} : ∀ s ∈ Sing q, s.Nonempty := by
  intro s hs; simp only [Sing, mem_image, mem_univ, true_and] at hs
  obtain ⟨c, rfl⟩ := hs; exact singleton_nonempty c

private def Ee (q a b : ℕ) : ℕ := (if q ≤ a then 1 else 0) + (if q ≤ b then 1 else 0)

private theorem find_E {q a b n k t : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (left : Fin k → (Fin n → Fin a → LL q) → Prop) (right : Fin k → (Fin n → Fin b → LL q) → Prop)
    (hcov : ∀ x y, ((∃ v, ¬ Fits (x v) (y v)) ↔ ∃ j, left j x ∧ right j y) ∧
      ∀ T : Finset (Fin k), (∀ j ∈ T, left j x ∧ right j y) → T.card ≤ t) :
    ∃ E : Finset (Fin k), E.card = Ee q a b ∧ ∀ j ∈ E, ∀ x y, left j x → right j y →
      (∀ v, Fits (x v) (flex b (by omega : 0 < q))) → (∀ v, Fits (flex a (by omega : 0 < q)) (y v)) → False := by
  have hq0 : 0 < q := by omega
  have hff := flex_flex hq ha hb
  have v0 : Fin n := ⟨0, hn⟩
  have gL : q ≤ a → ∃ j0, right j0 (fun _ => flex b hq0) ∧
      ∀ x y, left j0 x → right j0 y → (∀ v, Fits (x v) (flex b hq0)) → False := by
    intro hqa
    obtain ⟨xs, hxs⟩ := exists_real (a := a) (Sing q) (sing_ne hq0) sing_sets (card_Sing_le hqa)
    have hbad : ∃ v, ¬ Fits ((fun _ => xs) v) ((fun _ => flex b hq0) v) := ⟨v0, sing_dead hq0 hb xs hxs⟩
    obtain ⟨j0, hl, hr⟩ := ((hcov _ _).1).1 hbad
    refine ⟨j0, hr, fun x y hx _ hlive => ?_⟩
    obtain ⟨v, hv⟩ := ((hcov x (fun _ => flex b hq0)).1).2 ⟨j0, hx, hr⟩
    exact hv (hlive v)
  have gR : q ≤ b → ∃ j1, left j1 (fun _ => flex a hq0) ∧
      ∀ x y, left j1 x → right j1 y → (∀ v, Fits (flex a hq0) (y v)) → False := by
    intro hqb
    obtain ⟨ys, hys⟩ := exists_real (a := b) (Sing q) (sing_ne hq0) sing_sets (card_Sing_le hqb)
    have hbad : ∃ v, ¬ Fits ((fun _ => flex a hq0) v) ((fun _ => ys) v) := ⟨v0, sing_deadR hq0 ha ys hys⟩
    obtain ⟨j1, hl, hr⟩ := ((hcov _ _).1).1 hbad
    refine ⟨j1, hl, fun x y _ hy hlive => ?_⟩
    obtain ⟨v, hv⟩ := ((hcov (fun _ => flex a hq0) y).1).2 ⟨j1, hl, hy⟩
    exact hv (hlive v)
  unfold Ee
  by_cases hqa : q ≤ a <;> by_cases hqb : q ≤ b
  · obtain ⟨j0, hr0, h0⟩ := gL hqa
    obtain ⟨j1, hl1, h1⟩ := gR hqb
    have hne : j0 ≠ j1 := by
      intro he
      rw [← he] at hl1
      obtain ⟨v, hv⟩ := ((hcov (fun _ => flex a hq0) (fun _ => flex b hq0)).1).2 ⟨j0, hl1, hr0⟩
      exact hv hff
    refine ⟨{j0, j1}, by rw [card_pair hne]; simp [hqa, hqb], ?_⟩
    intro j hj x y hx hy hlx hly
    rw [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h0 x y hx hy hlx
    · exact h1 x y hx hy hly
  · obtain ⟨j0, _, h0⟩ := gL hqa
    refine ⟨{j0}, by simp [hqa, hqb], ?_⟩
    intro j hj x y hx hy hlx _
    rw [mem_singleton] at hj; subst hj
    exact h0 x y hx hy hlx
  · obtain ⟨j1, _, h1⟩ := gR hqb
    refine ⟨{j1}, by simp [hqa, hqb], ?_⟩
    intro j hj x y hx hy _ hly
    rw [mem_singleton] at hj; subst hj
    exact h1 x y hx hy hly
  · exact ⟨∅, by simp [hqa, hqb], fun j hj => by simp at hj⟩

private def up {q : ℕ} (F : Finset (Finset (Fin q))) : Finset (Finset (Fin q)) :=
  univ.filter (fun S => ∃ s ∈ F, s ⊆ S)

private theorem up_sub {q : ℕ} {F' F : Finset (Finset (Fin q))} (h : Below F' F) : up F ⊆ up F' := by
  intro S hS
  simp only [up, mem_filter, mem_univ, true_and] at hS ⊢
  obtain ⟨s, hs, hsS⟩ := hS
  obtain ⟨s', hs', hsub⟩ := h s hs
  exact ⟨s', hs', hsub.trans hsS⟩

private theorem below_of_up {q : ℕ} {F' F : Finset (Finset (Fin q))} (h : up F' ⊆ up F) : Below F F' := by
  intro s hs
  have h1 : s ∈ up F' := by
    simp only [up, mem_filter, mem_univ, true_and]; exact ⟨s, hs, subset_refl _⟩
  have h2 := h h1
  simp only [up, mem_filter, mem_univ, true_and] at h2
  exact h2

private theorem anti_eq {q m : ℕ} {F' F : Finset (Finset (Fin q))} (hP : Pprof m F) (hP' : Pprof m F')
    (h1 : Below F' F) (h2 : Below F F') : F' = F := by
  ext s; constructor
  · intro hs
    obtain ⟨s2, hs2, h21⟩ := h2 s hs
    obtain ⟨s3, hs3, h32⟩ := h1 s2 hs2
    have e1 : s3 = s := hP'.2.2.2 s3 hs3 s hs (h32.trans h21)
    rw [e1] at h32
    rw [← subset_antisymm h21 h32]; exact hs2
  · intro hs
    obtain ⟨s2, hs2, h21⟩ := h1 s hs
    obtain ⟨s3, hs3, h32⟩ := h2 s2 hs2
    have e1 : s3 = s := hP.2.2.2 s3 hs3 s hs (h32.trans h21)
    rw [e1] at h32
    rw [← subset_antisymm h21 h32]; exact hs2

private theorem ind_forall {ι : Type} [Fintype ι] (P : ι → Prop) : ind (∀ v, P v) = ∏ v, ind (P v) := by
  by_cases h : ∀ v, P v
  · rw [ind_pos h]; symm; apply prod_eq_one; intro v _; exact ind_pos (h v)
  · obtain ⟨v, hv⟩ := not_forall.mp h
    rw [ind_neg h]; symm; exact prod_eq_zero (mem_univ v) (ind_neg hv)

private noncomputable def w1 {q a : ℕ} (F : LPs q a) (o : Option (LPs q a)) : ℚ :=
  match o with
  | none => 1
  | some G => -ind (G = F ∧ F.1 ≠ {univ})

private theorem lower_core {q a b n k t : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hch : q.choose (q / 2) ≤ b)
    (left : Fin k → (Fin n → Fin a → LL q) → Prop) (right : Fin k → (Fin n → Fin b → LL q) → Prop)
    (hcov : ∀ x y, ((∃ v, ¬ Fits (x v) (y v)) ↔ ∃ j, left j x ∧ right j y) ∧
      ∀ T : Finset (Fin k), (∀ j ∈ T, left j x ∧ right j y) → T.card ≤ t)
    (E : Finset (Fin k))
    (hE : ∀ j ∈ E, ∀ x y, left j x → right j y →
      (∀ v, Fits (x v) (flex b (by omega : 0 < q))) → (∀ v, Fits (flex a (by omega : 0 < q)) (y v)) → False) :
    (LPs q a).card ^ n ≤ ∑ j ∈ range (t+1), (k - E.card).choose j := by
  classical
  have hq0 : 0 < q := by omega
  have hrow : ∀ F : LPs q a, ∃ x : Fin a → LL q, img x = F.1 := fun F => by
    have hP := ((mem_LPs F.1).1 F.2).1
    exact exists_real F.1 hP.1 hP.2.2.1 hP.2.1
  choose row hrow using hrow
  have htr : ∀ F : LPs q a, ∃ y : Fin b → LL q, img y = Tr F.1 := fun F => by
    have hP := ((mem_LPs F.1).1 F.2).1
    refine exists_real (Tr F.1) ?_ ?_ ((card_tr _).trans hch)
    · obtain ⟨s', hs', _⟩ := exists_mins (univ.filter (fun S => Transv F.1 S)) univ (by
        simp only [mem_filter, mem_univ, true_and]
        intro s hs; obtain ⟨c, hc⟩ := hP.2.2.1 s hs; exact ⟨c, hc, mem_univ _⟩)
      exact ⟨s', hs'⟩
    · intro s hs
      have h1 := mins_sub _ hs
      simp only [mem_filter, mem_univ, true_and] at h1
      obtain ⟨s0, hs0⟩ := hP.1
      obtain ⟨c, _, hc⟩ := h1 s0 hs0
      exact ⟨c, hc⟩
  choose ytr hytr using htr
  let col : Option (LPs q a) → Fin b → LL q := fun o => match o with
    | none => flex b hq0
    | some F => if F.1 = {univ} then flex b hq0 else ytr F
  have hlive_row : ∀ F, Fits (row F) (flex b hq0) := by
    intro F
    have hP := (mem_LPs F.1).1 F.2
    rw [fits_iff, hrow]; exact fitsL_flex hq0 hb F.1 hP.1 hP.2
  have hlive_col : ∀ o, Fits (flex a hq0) (col o) := by
    intro o
    cases o with
    | none => exact flex_flex hq ha hb
    | some F =>
      by_cases h : F.1 = {univ}
      · show Fits (flex a hq0) (if F.1 = {univ} then flex b hq0 else ytr F)
        rw [if_pos h]; exact flex_flex hq ha hb
      · show Fits (flex a hq0) (if F.1 = {univ} then flex b hq0 else ytr F)
        rw [if_neg h, fits_iff, img_flex _ ha, fitsL_tr _ _ _ (hytr F)]
        intro hB
        apply h
        have hP := ((mem_LPs F.1).1 F.2).1
        have hall : ∀ s ∈ F.1, s = univ := by
          intro s hs
          obtain ⟨s', hs', hsub⟩ := hB s hs
          rw [mem_singleton] at hs'; subst hs'
          exact eq_univ_of_forall (fun c => hsub (mem_univ c))
        ext s; rw [mem_singleton]
        constructor
        · exact hall s
        · rintro rfl
          obtain ⟨s0, hs0⟩ := hP.1
          have := hall s0 hs0; rw [this] at hs0; exact hs0
  have hg1 : ∀ F' F : LPs q a, F.1 ≠ {univ} →
      (Fits (row F') (col (some F)) ↔ ¬ Below F'.1 F.1) := by
    intro F' F h
    show Fits (row F') (if F.1 = {univ} then flex b hq0 else ytr F) ↔ _
    rw [if_neg h, fits_iff, hrow, fitsL_tr _ _ _ (hytr F)]
  have hbu : ∀ F' F : LPs q a, F.1 = {univ} → Below F'.1 F.1 := by
    intro F' F h s hs
    rw [h, mem_singleton] at hs; subst hs
    obtain ⟨s0, hs0⟩ := (((mem_LPs F'.1).1 F'.2).1).1
    exact ⟨s0, hs0, subset_univ _⟩
  have factor : ∀ F' F : LPs q a,
      ∑ o, w1 F o * ind (Fits (row F') (col o)) = ind (Below F'.1 F.1) := by
    intro F' F
    rw [Fintype.sum_option]
    have h0 : ind (Fits (row F') (col none)) = 1 := ind_pos (hlive_row F')
    rw [h0]
    simp only [w1]
    by_cases hF : F.1 = {univ}
    · rw [ind_pos (hbu F' F hF)]
      have : ∀ G : LPs q a, -ind (G = F ∧ F.1 ≠ {univ}) * ind (Fits (row F') (col (some G))) = 0 := by
        intro G; rw [ind_neg (fun h => h.2 hF)]; ring
      rw [sum_congr rfl (fun G _ => this G)]; simp
    · rw [sum_eq_single F]
      · rw [ind_pos ⟨rfl, hF⟩]
        by_cases hB : Below F'.1 F.1
        · rw [ind_pos hB, ind_neg (fun h => ((hg1 F' F hF).1 h) hB)]; ring
        · rw [ind_neg hB, ind_pos ((hg1 F' F hF).2 hB)]; ring
      · intro G _ hG; rw [ind_neg (fun h => hG h.1)]; ring
      · intro h; exact absurd (mem_univ F) h
  have hind : LinearIndependent ℚ (fun (α : Fin n → LPs q a) (z : Fin n → Option (LPs q a)) =>
      ind (∀ v, Fits (row (α v)) (col (z v)))) := by
    apply tri_indep _ (fun β z => ∏ v, w1 (β v) (z v)) (fun α β => ∀ v, Below (α v).1 (β v).1)
      (fun α => ∑ v, (up (α v).1).card)
    · intro α β
      calc ∑ z : Fin n → Option (LPs q a), (∏ v, w1 (β v) (z v)) * ind (∀ v, Fits (row (α v)) (col (z v)))
          = ∑ z : Fin n → Option (LPs q a), ∏ v, (w1 (β v) (z v) * ind (Fits (row (α v)) (col (z v)))) := by
            apply sum_congr rfl; intro z _; rw [ind_forall, ← prod_mul_distrib]
        _ = ∏ v, ∑ o, w1 (β v) o * ind (Fits (row (α v)) (col o)) := by
            rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
        _ = ∏ v, ind (Below (α v).1 (β v).1) := by
            apply prod_congr rfl; intro v _; exact factor (α v) (β v)
        _ = ind (∀ v, Below (α v).1 (β v).1) := (ind_forall _).symm
    · intro α v s hs; exact ⟨s, hs, subset_refl _⟩
    · intro α β hle hne
      obtain ⟨v0, hv0⟩ := Function.ne_iff.mp hne
      apply sum_lt_sum
      · intro v _; exact card_le_card (up_sub (hle v))
      · refine ⟨v0, mem_univ _, ?_⟩
        apply lt_of_le_of_ne (card_le_card (up_sub (hle v0)))
        intro hc
        have heq : up (β v0).1 = up (α v0).1 :=
          eq_of_subset_of_card_le (up_sub (hle v0)) (by omega)
        have hB : Below (β v0).1 (α v0).1 := below_of_up (heq ▸ subset_refl _)
        exact hv0 (Subtype.ext (anti_eq (((mem_LPs _).1 (β v0).2).1) (((mem_LPs _).1 (α v0).2).1)
          (hle v0) hB))
  have key := rank_core (ι := Fin n → LPs q a) (Z := Fin n → Option (LPs q a))
    (K := {j : Fin k // j ∉ E}) t
    (fun j α => left j.1 (fun v => row (α v))) (fun j z => right j.1 (fun v => col (z v)))
    (fun α z => ∀ v, Fits (row (α v)) (col (z v))) ?_ ?_ hind
  · have hK : Fintype.card {j : Fin k // j ∉ E} = k - E.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hK] at key
    exact key
  · intro α z
    constructor
    · rintro hg ⟨j, hl, hr⟩
      obtain ⟨v, hv⟩ := ((hcov _ _).1).2 ⟨j.1, hl, hr⟩
      exact hv (hg v)
    · intro hno v
      by_contra hv
      obtain ⟨j, hl, hr⟩ := ((hcov (fun v => row (α v)) (fun v => col (z v))).1).1 ⟨v, hv⟩
      by_cases hj : j ∈ E
      · exact hE j hj _ _ hl hr (fun v => hlive_row _) (fun v => hlive_col _)
      · exact hno ⟨⟨j, hj⟩, hl, hr⟩
  · intro α z T hT
    have h1 := (hcov (fun v => row (α v)) (fun v => col (z v))).2
      (T.map (Function.Embedding.subtype _)) (by
        intro j hj; rw [mem_map] at hj
        obtain ⟨j', hj', rfl⟩ := hj; exact hT j' hj')
    rwa [card_map] at h1

private def prof {q a : ℕ} (x : Fin a → LL q) : Finset (Finset (Fin q)) := mins (img x)

private theorem fits_prof {q a b : ℕ} (x : Fin a → LL q) (y : Fin b → LL q) :
    Fits x y ↔ FitsL (prof x) y := by
  rw [fits_iff]
  unfold FitsL prof
  simp only [transv_mins]

private theorem pprof_prof {q a : ℕ} (ha : 0 < a) (x : Fin a → LL q) : Pprof a (prof x) := by
  refine ⟨?_, ?_, ?_, mins_anti _⟩
  · have h0 : (x ⟨0, ha⟩).1 ∈ img x := by
      simp only [img, mem_image, mem_univ, true_and]; exact ⟨_, rfl⟩
    obtain ⟨s', hs', _⟩ := exists_mins _ _ h0
    exact ⟨s', hs'⟩
  · calc (prof x).card ≤ (img x).card := card_le_card (mins_sub _)
      _ ≤ (univ : Finset (Fin a)).card := card_image_le
      _ = a := by simp
  · intro s hs
    have h1 := mins_sub _ hs
    simp only [img, mem_image, mem_univ, true_and] at h1
    obtain ⟨i, rfl⟩ := h1
    exact (x i).2

private theorem sing_not_fitsL {q b : ℕ} (hq : 0 < q) (hb : 0 < b) : ¬ FitsL (Sing q) (flex b hq) := by
  rintro ⟨S, h1, h2⟩
  obtain ⟨c, _, hc⟩ := h2 ⟨0, hb⟩
  obtain ⟨d, hd, hdS⟩ := h1 {c} (by simp [Sing])
  rw [mem_singleton] at hd; subst hd; exact hc hdS

private theorem live_mem {q a b : ℕ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (x : Fin a → LL q)
    (hx : Fits x (flex b hq)) : prof x ∈ LPs q a := by
  rw [mem_LPs]
  refine ⟨pprof_prof ha x, fun h => ?_⟩
  rw [fits_prof, h] at hx
  exact sing_not_fitsL hq hb hx

private theorem deadL_le {q a b : ℕ} (hq : 0 < q) (x : Fin a → LL q) (hx : ¬ Fits x (flex b hq)) :
    q ≤ a := by
  by_contra hlt
  apply hx
  choose f hf using (fun i => (x i).2)
  have hne : univ.image f ≠ univ := by
    intro h
    have := card_image_le (s := (univ : Finset (Fin a))) (f := f)
    rw [h] at this; simp at this; omega
  obtain ⟨c, hc⟩ : ∃ c, c ∉ univ.image f := by
    by_contra h'; simp only [not_exists, not_not] at h'
    exact hne (eq_univ_of_forall h')
  exact ⟨f, fun _ => c, hf, fun _ => mem_univ _, fun i j h =>
    hc (by simp only at h; rw [← h]; exact mem_image_of_mem f (mem_univ i))⟩

private theorem deadR_le {q a b : ℕ} (hq : 0 < q) (y : Fin b → LL q) (hy : ¬ Fits (flex a hq) y) :
    q ≤ b := by
  by_contra hlt
  apply hy
  choose g hg using (fun j => (y j).2)
  have hne : univ.image g ≠ univ := by
    intro h
    have := card_image_le (s := (univ : Finset (Fin b))) (f := g)
    rw [h] at this; simp at this; omega
  obtain ⟨c, hc⟩ : ∃ c, c ∉ univ.image g := by
    by_contra h'; simp only [not_exists, not_not] at h'
    exact hne (eq_univ_of_forall h')
  exact ⟨fun _ => c, g, fun _ => mem_univ _, hg, fun i j h =>
    hc (by simp only at h; rw [h]; exact mem_image_of_mem g (mem_univ j))⟩

private theorem deadL_mono {q a b : ℕ} (hq : 0 < q) (hb : 0 < b) (x : Fin a → LL q) (y : Fin b → LL q)
    (h : Fits x y) : Fits x (flex b hq) := by
  obtain ⟨f, g, hf, hg, hfg⟩ := h
  exact ⟨f, fun _ => g ⟨0, hb⟩, hf, fun _ => mem_univ _, fun i _ => hfg i _⟩

private theorem deadR_mono {q a b : ℕ} (hq : 0 < q) (ha : 0 < a) (x : Fin a → LL q) (y : Fin b → LL q)
    (h : Fits x y) : Fits (flex a hq) y := by
  obtain ⟨f, g, hf, hg, hfg⟩ := h
  exact ⟨fun _ => f ⟨0, ha⟩, g, fun _ => mem_univ _, hg, fun _ j => hfg _ j⟩

private theorem flexP_mem {q a : ℕ} (hq : 2 ≤ q) (ha : 0 < a) : ({univ} : Finset (Finset (Fin q))) ∈ LPs q a := by
  rw [mem_LPs]
  refine ⟨⟨singleton_nonempty _, by simp; omega, ?_, ?_⟩, ?_⟩
  · intro s hs; rw [mem_singleton] at hs; subst hs; exact ⟨⟨0, by omega⟩, mem_univ _⟩
  · intro s hs t ht _; rw [mem_singleton] at hs ht; rw [hs, ht]
  · intro h
    have := congrArg Finset.card h
    rw [card_sing, card_singleton] at this; omega

private theorem cov_of_family {X Y J : Type} [Fintype J] [DecidableEq J] (k t : ℕ) (bad : X → Y → Prop)
    (lf : J → X → Prop) (rt : J → Y → Prop) (A : Finset J) (hA : A.card ≤ k)
    (hin : ∀ j x y, lf j x → rt j y → j ∈ A)
    (hcov : ∀ x y, (bad x y ↔ ∃ j, lf j x ∧ rt j y) ∧
      ∀ T : Finset J, (∀ j ∈ T, lf j x ∧ rt j y) → T.card ≤ t) :
    ∃ (left : Fin k → X → Prop) (right : Fin k → Y → Prop), ∀ x y,
      (bad x y ↔ ∃ j, left j x ∧ right j y) ∧
      ∀ T : Finset (Fin k), (∀ j ∈ T, left j x ∧ right j y) → T.card ≤ t := by
  classical
  obtain ⟨em⟩ : Nonempty (A ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa using hA)
  refine ⟨fun i x => ∃ j : A, em j = i ∧ lf j.1 x, fun i y => ∃ j : A, em j = i ∧ rt j.1 y,
    fun x y => ⟨?_, ?_⟩⟩
  · rw [(hcov x y).1]
    constructor
    · rintro ⟨j, h1, h2⟩
      have hj := hin j x y h1 h2
      exact ⟨em ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl, h1⟩, ⟨⟨j, hj⟩, rfl, h2⟩⟩
    · rintro ⟨i, ⟨j, e1, h1⟩, ⟨j', e2, h2⟩⟩
      have : j = j' := em.injective (e1.trans e2.symm)
      subst this
      exact ⟨j.1, h1, h2⟩
  · intro T hT
    let S : Finset A := univ.filter (fun j => lf j.1 x ∧ rt j.1 y)
    have hTS : T ⊆ S.map em := by
      intro i hi
      obtain ⟨⟨j, e1, h1⟩, ⟨j', e2, h2⟩⟩ := hT i hi
      have : j = j' := em.injective (e1.trans e2.symm)
      subst this
      rw [mem_map]
      exact ⟨j, by simp [S, h1, h2], e1⟩
    have h1 := card_le_card hTS
    rw [card_map] at h1
    have h2 := (hcov x y).2 (S.map (Function.Embedding.subtype _)) (by
      intro j hj; rw [mem_map] at hj
      obtain ⟨j', hj', rfl⟩ := hj
      simp only [S, mem_filter] at hj'; exact hj'.2)
    rw [card_map] at h2
    omega

private theorem sum_range_ite_min (A B r t : ℕ) :
    ∑ i ∈ range t, (if i < r then A else B) = min r t * A + (t - min r t) * B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    rcases Nat.lt_or_ge t r with h1 | h1
    · rw [if_pos h1, Nat.min_eq_right (by omega : t ≤ r), Nat.min_eq_right (by omega : t + 1 ≤ r)]
      simp only [Nat.sub_self, zero_mul, add_zero]; ring
    · rw [if_neg (by omega), Nat.min_eq_left h1, Nat.min_eq_left (by omega : r ≤ t + 1)]
      have : t + 1 - r = (t - r) + 1 := by omega
      rw [this]; ring

private theorem sum_range_ite (A B r t : ℕ) (h : r ≤ t) :
    ∑ i ∈ range t, (if i < r then A else B) = r * A + (t - r) * B := by
  rw [sum_range_ite_min, Nat.min_eq_left h]

private abbrev JT (q a t : ℕ) (ι : Fin t → Type) (fp : LPs q a) :=
  Bool ⊕ (Σ c : Fin t, {π : ι c → LPs q a // π ≠ fun _ => fp})

private def LfU {q a n t : ℕ} (b : ℕ) (hq : 0 < q) (ι : Fin t → Type) (σ : (Σ c, ι c) → Fin n)
    (fp : LPs q a) : JT q a t ι fp → (Fin n → Fin a → LL q) → Prop
  | .inl false, x => ∃ v, ¬ Fits (x v) (flex b hq)
  | .inl true, x => ∀ v, Fits (x v) (flex b hq)
  | .inr p, x => (∀ v, Fits (x v) (flex b hq)) ∧ ∀ i, prof (x (σ ⟨p.1, i⟩)) = (p.2.1 i).1

private def RtU {q a b n t : ℕ} (hq : 0 < q) (ι : Fin t → Type) (σ : (Σ c, ι c) → Fin n)
    (fp : LPs q a) : JT q a t ι fp → (Fin n → Fin b → LL q) → Prop
  | .inl false, _ => True
  | .inl true, y => ∃ v, ¬ Fits (flex a hq) (y v)
  | .inr p, y => (∀ v, Fits (flex a hq) (y v)) ∧ ∃ i, ¬ FitsL (p.2.1 i).1 (y (σ ⟨p.1, i⟩))

private theorem cover_U {q a b n t : ℕ} (hq0 : 0 < q) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (ι : Fin t → Type) (σ : (Σ c, ι c) → Fin n) (hσ : Function.Surjective σ)
    (fp : LPs q a) (hfp : fp.1 = {univ}) (x : Fin n → Fin a → LL q) (y : Fin n → Fin b → LL q) :
    ((∃ v, ¬ Fits (x v) (y v)) ↔ ∃ j, LfU b hq0 ι σ fp j x ∧ RtU hq0 ι σ fp j y) ∧
      ∀ T : Finset (JT q a t ι fp), (∀ j ∈ T, LfU b hq0 ι σ fp j x ∧ RtU hq0 ι σ fp j y) →
        T.card ≤ t := by
  classical
  constructor
  · constructor
    · rintro ⟨v, hv⟩
      by_cases hLX : ∀ v, Fits (x v) (flex b hq0)
      · by_cases hLY : ∀ v, Fits (flex a hq0) (y v)
        · obtain ⟨⟨c, i⟩, rfl⟩ := hσ v
          let π : ι c → LPs q a := fun i' => ⟨prof (x (σ ⟨c, i'⟩)), live_mem hq0 ha hb _ (hLX _)⟩
          have hπ : π ≠ fun _ => fp := by
            intro h
            have e := congrArg (fun f => (f i).1) h
            simp only [π] at e
            apply hv
            rw [fits_prof, e, hfp]
            have := hLY (σ ⟨c, i⟩); rw [fits_iff, img_flex _ ha] at this; exact this
          refine ⟨.inr ⟨c, ⟨π, hπ⟩⟩, ?_, ?_⟩
          · simp only [LfU]; exact ⟨hLX, fun i' => rfl⟩
          · simp only [RtU]; rw [fits_prof] at hv; exact ⟨hLY, i, hv⟩
        · exact ⟨.inl true, by simp only [LfU]; exact hLX, by simp only [RtU]; exact not_forall.mp hLY⟩
      · exact ⟨.inl false, by simp only [LfU]; exact not_forall.mp hLX, by simp only [RtU]⟩
    · rintro ⟨j, hl, hr⟩
      rcases j with β | ⟨c, π, hπ⟩
      · cases β
        · simp only [LfU] at hl
          obtain ⟨v, hv⟩ := hl
          exact ⟨v, fun h => hv (deadL_mono hq0 hb _ _ h)⟩
        · simp only [RtU] at hr
          obtain ⟨v, hv⟩ := hr
          exact ⟨v, fun h => hv (deadR_mono hq0 ha _ _ h)⟩
      · simp only [LfU] at hl
        simp only [RtU] at hr
        obtain ⟨i, hi⟩ := hr.2
        exact ⟨σ ⟨c, i⟩, by rw [fits_prof, hl.2 i]; exact hi⟩
  · intro T hT
    let f : JT q a t ι fp → Fin t := fun j => match j with
      | .inl _ => ⟨0, ht⟩
      | .inr p => p.1
    have hinj : Set.InjOn f T := by
      intro j hj j' hj' hf
      have h1 := hT j hj
      have h2 := hT j' hj'
      rcases j with β | ⟨c, π, hπ⟩ <;> rcases j' with β' | ⟨c', π', hπ'⟩
      · cases β <;> cases β'
        · rfl
        · simp only [LfU, RtU] at h1 h2
          obtain ⟨v, hv⟩ := h1.1; exact absurd (h2.1 v) hv
        · simp only [LfU, RtU] at h1 h2
          obtain ⟨v, hv⟩ := h2.1; exact absurd (h1.1 v) hv
        · rfl
      · cases β
        · simp only [LfU, RtU] at h1 h2
          obtain ⟨v, hv⟩ := h1.1; exact absurd (h2.1.1 v) hv
        · simp only [LfU, RtU] at h1 h2
          obtain ⟨v, hv⟩ := h1.2; exact absurd (h2.2.1 v) hv
      · cases β'
        · simp only [LfU, RtU] at h1 h2
          obtain ⟨v, hv⟩ := h2.1; exact absurd (h1.1.1 v) hv
        · simp only [LfU, RtU] at h1 h2
          obtain ⟨v, hv⟩ := h2.2; exact absurd (h1.2.1 v) hv
      · have hc : c = c' := hf
        subst hc
        simp only [LfU, RtU] at h1 h2
        have : π = π' := by
          funext i; apply Subtype.ext; exact (h1.1.2 i).symm.trans (h2.1.2 i)
        subst this
        rfl
    calc T.card ≤ (univ : Finset (Fin t)).card :=
          card_le_card_of_injOn f (by intro a _; exact mem_univ _) hinj
      _ = t := by simp

private theorem lower_final {q a b n k t : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hch : q.choose (q / 2) ≤ b)
    (left : Fin k → (Fin n → Fin a → LL q) → Prop) (right : Fin k → (Fin n → Fin b → LL q) → Prop)
    (hcov : ∀ x y, ((∃ v, ¬ Fits (x v) (y v)) ↔ ∃ j, left j x ∧ right j y) ∧
      ∀ T : Finset (Fin k), (∀ j ∈ T, left j x ∧ right j y) → T.card ≤ t) :
    Ee q a b ≤ k ∧ (LPs q a).card ^ n ≤ ∑ j ∈ range (t+1), (k - Ee q a b).choose j := by
  obtain ⟨E, hE1, hE2⟩ := find_E hq ha hb hn left right hcov
  refine ⟨hE1 ▸ (by simpa using card_le_univ E), ?_⟩
  rw [← hE1]; exact lower_core hq ha hb hch left right hcov E hE2

private theorem upper_core {q a b n t : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (k : ℕ)
    (hk : k = Ee q a b + (t - n % t) * ((LPs q a).card ^ (n / t) - 1) +
      n % t * ((LPs q a).card ^ (n / t + 1) - 1)) :
    ∃ (left : Fin k → (Fin n → Fin a → LL q) → Prop) (right : Fin k → (Fin n → Fin b → LL q) → Prop),
      ∀ x y, ((∃ v, ¬ Fits (x v) (y v)) ↔ ∃ j, left j x ∧ right j y) ∧
        ∀ T : Finset (Fin k), (∀ j ∈ T, left j x ∧ right j y) → T.card ≤ t := by
  classical
  have hq0 : 0 < q := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = n / t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = n % t := ⟨_, rfl⟩
  rw [← hd, ← hr] at hk
  have hrt : r < t := hr ▸ Nat.mod_lt n ht
  have hn : t * d + r = n := by rw [hd, hr]; exact Nat.div_add_mod n t
  obtain ⟨R, hR⟩ : ∃ R, R = (LPs q a).card := ⟨_, rfl⟩
  rw [← hR] at hk
  let sz : Fin t → ℕ := fun c => if c.val < r then d + 1 else d
  have hsum : ∑ c : Fin t, sz c = n := by
    rw [show (∑ c : Fin t, sz c) = ∑ i ∈ range t, (if i < r then d + 1 else d) from
      Fin.sum_univ_eq_sum_range (fun i => if i < r then d + 1 else d) t, sum_range_ite _ _ _ _ hrt.le]
    have e : t = r + (t - r) := by omega
    have : r * (d + 1) + (t - r) * d = t * d + r := by
      conv_rhs => rw [e]
      ring
    omega
  have hcard : Fintype.card (Σ c : Fin t, Fin (sz c)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum
  let σ : (Σ c : Fin t, Fin (sz c)) ≃ Fin n := Fintype.equivOfCardEq hcard
  let fp : LPs q a := ⟨{univ}, flexP_mem hq ha⟩
  let A : Finset (JT q a t (fun c => Fin (sz c)) fp) := univ.filter (fun j => match j with
    | .inl false => q ≤ a
    | .inl true => q ≤ b
    | .inr _ => True)
  refine cov_of_family k t _ (LfU b hq0 _ σ fp) (RtU hq0 _ σ fp) A ?_ ?_
    (fun x y => cover_U hq0 ha hb ht _ σ σ.surjective fp rfl x y)
  · have e1 : ∀ c : Fin t, Fintype.card {π : Fin (sz c) → LPs q a // π ≠ fun _ => fp} =
        R ^ (sz c) - 1 := by
      intro c
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, hR]
    have hA : A.card = Ee q a b + ∑ c : Fin t, (R ^ (sz c) - 1) := by
      simp only [A, card_filter, Fintype.sum_sum_type, Fintype.sum_bool, Ee]
      simp only [if_true, sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_sigma, e1]
      ring
    have hB : ∑ c : Fin t, (R ^ (sz c) - 1) = r * (R ^ (d + 1) - 1) + (t - r) * (R ^ d - 1) := by
      rw [show (∑ c : Fin t, (R ^ (sz c) - 1)) = ∑ i ∈ range t, (R ^ (if i < r then d + 1 else d) - 1)
        from Fin.sum_univ_eq_sum_range (fun i => R ^ (if i < r then d + 1 else d) - 1) t]
      rw [show (∑ i ∈ range t, (R ^ (if i < r then d + 1 else d) - 1)) =
          ∑ i ∈ range t, (if i < r then R ^ (d + 1) - 1 else R ^ d - 1) from
        sum_congr rfl (fun i _ => by split_ifs <;> rfl)]
      exact sum_range_ite _ _ _ _ hrt.le
    rw [hA, hB, hk]
    apply le_of_eq; ring
  · intro j x y hl hr'
    rcases j with β | p
    · cases β
      · simp only [LfU] at hl
        obtain ⟨v, hv⟩ := hl
        simp only [A, mem_filter, mem_univ, true_and]; exact deadL_le hq0 _ hv
      · simp only [RtU] at hr'
        obtain ⟨v, hv⟩ := hr'
        simp only [A, mem_filter, mem_univ, true_and]; exact deadR_le hq0 _ hv
    · simp [A]

private theorem card_pos_g {α : Type} [Fintype α] {P : α → Prop} {d : DecidablePred P} :
    0 < (@Finset.filter α P d Finset.univ).card ↔ ∃ j, P j := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩; rw [Finset.mem_filter] at hj; exact ⟨j, hj.2⟩
  · rintro ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩

private theorem card_le_g {α : Type} [Fintype α] {P : α → Prop} {d : DecidablePred P} (t : ℕ) :
    (@Finset.filter α P d Finset.univ).card ≤ t ↔ ∀ T : Finset α, (∀ j ∈ T, P j) → T.card ≤ t := by
  constructor
  · intro h T hT
    refine le_trans (Finset.card_le_card ?_) h
    intro j hj; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hT j hj⟩
  · intro h
    exact h _ (fun j hj => (Finset.mem_filter.1 hj).2)

private theorem e_eq {q a b : ℕ} {d1 : Decidable (q ≤ a)} {d2 : Decidable (q ≤ b)} :
    (@ite ℕ (q ≤ a) d1 1 0) + (@ite ℕ (q ≤ b) d2 1 0) = Ee q a b := by
  by_cases h1 : q ≤ a <;> by_cases h2 : q ≤ b <;> simp [Ee, h1, h2]

private theorem R_eq {q m : ℕ} (hq : 1 ≤ q)
    {d : DecidablePred (fun F : Finset (Finset (Fin q)) =>
      F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t)}
    {d2 : Decidable (q ≤ m)} :
    (@Finset.filter _ (fun F : Finset (Finset (Fin q)) =>
      F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t) d
      Finset.univ).card - @ite ℕ (q ≤ m) d2 1 0 = (LPs q m).card := by
  have hmem : ∀ F, F ∈ (@Finset.filter _ (fun F : Finset (Finset (Fin q)) =>
      F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t) d
      Finset.univ) ↔ Pprof m F := fun F => by
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; rfl
  by_cases hs : q ≤ m
  · have hsin : Sing q ∈ (@Finset.filter _ (fun F : Finset (Finset (Fin q)) =>
        F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t) d
        Finset.univ) := by
      rw [hmem]
      refine ⟨sing_ne (by omega), by rw [card_sing]; exact hs, sing_sets, ?_⟩
      intro s hs1 t ht1 hst
      simp only [Sing, mem_image, mem_univ, true_and] at hs1 ht1
      obtain ⟨c, rfl⟩ := hs1
      obtain ⟨c', rfl⟩ := ht1
      have : c ∈ ({c'} : Finset (Fin q)) := hst (mem_singleton_self c)
      rw [mem_singleton] at this; rw [this]
    have hL : LPs q m = (@Finset.filter _ (fun F : Finset (Finset (Fin q)) =>
        F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t) d
        Finset.univ).erase (Sing q) := by
      ext F; rw [mem_LPs, mem_erase, hmem]; tauto
    rw [hL, card_erase_of_mem hsin, @if_pos _ d2 hs]
  · have hL : LPs q m = (@Finset.filter _ (fun F : Finset (Finset (Fin q)) =>
        F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t) d
        Finset.univ) := by
      ext F; rw [mem_LPs, hmem]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, fun e => hs ?_⟩
        have := h.2.1; rw [e, card_sing] at this; exact this
    rw [hL, @if_neg _ d2 hs, Nat.sub_zero]

private theorem sum_eq (k t : ℕ) :
    ∑ j ∈ range (t+1), k.choose j = 1 + ∑ j ∈ Finset.Icc 1 t, k.choose j := by
  rw [sum_range_succ', Nat.choose_zero_right, add_comm]
  congr 1
  have : Finset.Icc 1 t = (range t).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext j; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [this, sum_map]; rfl

private def CovP (q a b n k t : ℕ) : Prop :=
  ∃ (left : Fin k → (Fin n → Fin a → LL q) → Prop) (right : Fin k → (Fin n → Fin b → LL q) → Prop),
    ∀ x y, ((∃ v, ¬ Fits (x v) (y v)) ↔ ∃ j, left j x ∧ right j y) ∧
      ∀ T : Finset (Fin k), (∀ j ∈ T, left j x ∧ right j y) → T.card ≤ t

private theorem cov_swap {q a b n k t : ℕ} (h : CovP q a b n k t) : CovP q b a n k t := by
  obtain ⟨l, r, h⟩ := h
  refine ⟨r, l, fun y x => ⟨?_, ?_⟩⟩
  · have := (h x y).1
    simp only [fits_symm (x _) (y _)] at this
    rw [this]; simp only [and_comm]
  · intro T hT
    exact (h x y).2 T (fun j hj => (hT j hj).symm)

private theorem ee_comm (q a b : ℕ) : Ee q a b = Ee q b a := by unfold Ee; omega

private theorem main_low {q a b n t : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hch : q.choose (q / 2) ≤ max a b) (k : ℕ) (hc : CovP q a b n k t) :
    Ee q a b ≤ k ∧ (LPs q (min a b)).card ^ n ≤ ∑ j ∈ range (t+1), (k - Ee q a b).choose j := by
  rcases le_total a b with hab | hab
  · rw [Nat.min_eq_left hab]
    rw [Nat.max_eq_right hab] at hch
    obtain ⟨l, r, h⟩ := hc
    exact lower_final hq ha hb hn hch l r h
  · rw [Nat.min_eq_right hab, ee_comm]
    rw [Nat.max_eq_left hab] at hch
    obtain ⟨l, r, h⟩ := cov_swap hc
    exact lower_final hq hb ha hn hch l r h

private theorem main_up {q a b n t : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    CovP q a b n (Ee q a b + (t - n % t) * ((LPs q (min a b)).card ^ (n / t) - 1) +
      n % t * ((LPs q (min a b)).card ^ (n / t + 1) - 1)) t := by
  rcases le_total a b with hab | hab
  · rw [Nat.min_eq_left hab]
    exact upper_core hq ha hb ht _ rfl
  · rw [Nat.min_eq_right hab, ee_comm]
    exact cov_swap (upper_core hq hb ha ht _ rfl)

private theorem final : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q a b n : Nat), 2 ≤ q → 0 < a → 0 < b → 0 < n →
  let Q := Fin q
  let L := {s : Finset Q // s.Nonempty}
  let A := Fin a → L
  let B := Fin b → L
  let fits := fun (x : A) (y : B) =>
    ∃ (f : Fin a → Q) (g : Fin b → Q),
      (∀ i, f i ∈ (x i).val) ∧ (∀ j, g j ∈ (y j).val) ∧ ∀ i j, f i ≠ g j
  let X := Fin n → A
  let Y := Fin n → B
  let bad := fun (x : X) (y : Y) => ∃ v, ¬ fits (x v) (y v)
  let m := min a b
  let profiles := (Finset.univ.filter (fun F : Finset (Finset Q) =>
    F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧
      ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t)).card
  let R := profiles - (if q ≤ m then 1 else 0)
  let e := (if q ≤ a then 1 else 0) + (if q ≤ b then 1 else 0)
  Nat.choose q (q / 2) ≤ max a b → ∀ t : Nat, 1 ≤ t → t ≤ n →
  let bounded := fun k : Nat =>
    ∃ (left : Fin k → X → Prop) (right : Fin k → Y → Prop),
      ∀ x y, let hits := (Finset.univ.filter (fun j => left j x ∧ right j y)).card
             (bad x y ↔ 0 < hits) ∧ hits ≤ t
  let d := n / t
  let r := n % t
  (∀ k, bounded k →
    e ≤ k ∧ R^n - 1 ≤ (Finset.Icc 1 t).sum (fun j => Nat.choose (k-e) j)) ∧
    bounded (e + (t-r)*(R^d-1) + r*(R^(d+1)-1))) := by
  intro q a b n hq ha hb hn
  dsimp only
  intro hch t ht1 htn
  rw [e_eq, R_eq (by omega)]
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨l, r, h⟩ := hk
    have hc : CovP q a b n k t := ⟨l, r, fun x y => ⟨(h x y).1.trans card_pos_g, (card_le_g t).1 (h x y).2⟩⟩
    obtain ⟨h1, h2⟩ := main_low hq ha hb hn hch k hc
    refine ⟨h1, ?_⟩
    rw [sum_eq] at h2
    omega
  · obtain ⟨l, r, h⟩ := main_up (n := n) hq ha hb (by omega : 0 < t)
    exact ⟨l, r, fun x y => ⟨(h x y).1.trans card_pos_g.symm, (card_le_g t).2 (h x y).2⟩⟩

end PEqualNP.Outside.L_lib_3009

theorem PEqualNP.Outside.L_lib_3009 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q a b n : Nat), 2 ≤ q → 0 < a → 0 < b → 0 < n →
  let Q := Fin q
  let L := {s : Finset Q // s.Nonempty}
  let A := Fin a → L
  let B := Fin b → L
  let fits := fun (x : A) (y : B) =>
    ∃ (f : Fin a → Q) (g : Fin b → Q),
      (∀ i, f i ∈ (x i).val) ∧ (∀ j, g j ∈ (y j).val) ∧ ∀ i j, f i ≠ g j
  let X := Fin n → A
  let Y := Fin n → B
  let bad := fun (x : X) (y : Y) => ∃ v, ¬ fits (x v) (y v)
  let m := min a b
  let profiles := (Finset.univ.filter (fun F : Finset (Finset Q) =>
    F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧
      ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t)).card
  let R := profiles - (if q ≤ m then 1 else 0)
  let e := (if q ≤ a then 1 else 0) + (if q ≤ b then 1 else 0)
  Nat.choose q (q / 2) ≤ max a b → ∀ t : Nat, 1 ≤ t → t ≤ n →
  let bounded := fun k : Nat =>
    ∃ (left : Fin k → X → Prop) (right : Fin k → Y → Prop),
      ∀ x y, let hits := (Finset.univ.filter (fun j => left j x ∧ right j y)).card
             (bad x y ↔ 0 < hits) ∧ hits ≤ t
  let d := n / t
  let r := n % t
  (∀ k, bounded k →
    e ≤ k ∧ R^n - 1 ≤ (Finset.Icc 1 t).sum (fun j => Nat.choose (k-e) j)) ∧
    bounded (e + (t-r)*(R^d-1) + r*(R^(d+1)-1))) := by
  exact PEqualNP.Outside.L_lib_3009.final
