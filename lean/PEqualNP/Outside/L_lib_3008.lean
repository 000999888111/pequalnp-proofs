import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_3008
open Finset

abbrev LL (q : ℕ) := {s : Finset (Fin q) // s.Nonempty}

def Fits {q a b : ℕ} (x : Fin a → LL q) (y : Fin b → LL q) : Prop :=
  ∃ (f : Fin a → Fin q) (g : Fin b → Fin q),
    (∀ i, f i ∈ (x i).val) ∧ (∀ j, g j ∈ (y j).val) ∧ ∀ i j, f i ≠ g j

def Transv {q : ℕ} (P : Finset (Finset (Fin q))) (S : Finset (Fin q)) : Prop :=
  ∀ s ∈ P, ∃ c ∈ s, c ∈ S

instance decTransv {q : ℕ} (P : Finset (Finset (Fin q))) : DecidablePred (Transv P) :=
  fun S => by unfold Transv; infer_instance

def img {q a : ℕ} (x : Fin a → LL q) : Finset (Finset (Fin q)) := univ.image (fun i => (x i).1)

def FitsL {q b : ℕ} (P : Finset (Finset (Fin q))) (y : Fin b → LL q) : Prop :=
  ∃ S, Transv P S ∧ ∀ j, ∃ c ∈ (y j).1, c ∉ S

theorem fits_iff {q a b : ℕ} (x : Fin a → LL q) (y : Fin b → LL q) :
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

theorem fits_symm {q a b : ℕ} (x : Fin a → LL q) (y : Fin b → LL q) :
    Fits x y ↔ Fits y x := by
  constructor
  · rintro ⟨f, g, hf, hg, h⟩; exact ⟨g, f, hg, hf, fun i j e => h j i e.symm⟩
  · rintro ⟨f, g, hf, hg, h⟩; exact ⟨g, f, hg, hf, fun i j e => h j i e.symm⟩

def mins {q : ℕ} (U : Finset (Finset (Fin q))) : Finset (Finset (Fin q)) :=
  U.filter (fun s => ∀ s' ∈ U, s' ⊆ s → s' = s)

theorem mins_sub {q : ℕ} (U : Finset (Finset (Fin q))) : mins U ⊆ U := filter_subset _ _

theorem mins_anti {q : ℕ} (U : Finset (Finset (Fin q))) :
    ∀ s ∈ mins U, ∀ t ∈ mins U, s ⊆ t → s = t := by
  intro s hs t ht hst
  simp only [mins, mem_filter] at hs ht
  exact ht.2 s hs.1 hst

theorem exists_mins {q : ℕ} (U : Finset (Finset (Fin q))) :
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

theorem transv_mins {q : ℕ} (U : Finset (Finset (Fin q))) (S : Finset (Fin q)) :
    Transv (mins U) S ↔ Transv U S := by
  constructor
  · intro h s hs
    obtain ⟨s', hs', hsub⟩ := exists_mins U s hs
    obtain ⟨c, hc, hcS⟩ := h s' hs'
    exact ⟨c, hsub hc, hcS⟩
  · intro h s hs; exact h s (mins_sub U hs)

theorem co_img {q b : ℕ} (y : Fin b → LL q) (S : Finset (Fin q)) :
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

theorem co_mins {q : ℕ} (U : Finset (Finset (Fin q))) (S : Finset (Fin q)) :
    (∀ g ∈ mins U, ¬ g ⊆ S) ↔ ∀ g ∈ U, ¬ g ⊆ S := by
  constructor
  · intro h g hg hgS
    obtain ⟨g', hg', hsub⟩ := exists_mins U g hg
    exact h g' hg' (hsub.trans hgS)
  · intro h g hg; exact h g (mins_sub U hg)

theorem exists_real {q a : ℕ} (F : Finset (Finset (Fin q))) (hne : F.Nonempty)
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

def Below {q : ℕ} (F' F : Finset (Finset (Fin q))) : Prop := ∀ s ∈ F, ∃ s' ∈ F', s' ⊆ s

theorem below_iff {q : ℕ} (F' F : Finset (Finset (Fin q))) :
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

def Tr {q : ℕ} (F : Finset (Finset (Fin q))) : Finset (Finset (Fin q)) :=
  mins (univ.filter (fun S => Transv F S))

theorem transv_mono {q : ℕ} (F : Finset (Finset (Fin q))) (S T : Finset (Fin q))
    (h : T ⊆ S) (hT : Transv F T) : Transv F S := by
  intro s hs
  obtain ⟨c, hc, hcT⟩ := hT s hs
  exact ⟨c, hc, h hcT⟩

theorem fitsL_tr {q b : ℕ} (F' F : Finset (Finset (Fin q))) (y : Fin b → LL q)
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

def Pprof {q : ℕ} (m : ℕ) (F : Finset (Finset (Fin q))) : Prop :=
  F.Nonempty ∧ F.card ≤ m ∧ (∀ s ∈ F, s.Nonempty) ∧ ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t

def Sing (q : ℕ) : Finset (Finset (Fin q)) := univ.image (fun c => ({c} : Finset (Fin q)))

theorem card_sing (q : ℕ) : (Sing q).card = q := by
  unfold Sing
  rw [card_image_of_injective _ (fun a b h => by simpa using h)]
  simp

theorem card_tr {q : ℕ} (F : Finset (Finset (Fin q))) : (Tr F).card ≤ q.choose (q / 2) := by
  have h : IsAntichain (· ⊆ ·) (SetLike.coe (Tr F)) := by
    intro s hs t ht hne hst
    exact hne (mins_anti _ s hs t ht hst)
  have := h.sperner
  simpa using this

def full {q : ℕ} (h : 0 < q) : LL q := ⟨univ, ⟨⟨0, h⟩, mem_univ _⟩⟩

def flex {q : ℕ} (a : ℕ) (h : 0 < q) : Fin a → LL q := fun _ => full h

theorem img_flex {q a : ℕ} (h : 0 < q) (ha : 0 < a) : img (flex a h) = {univ} := by
  ext s
  simp only [img, flex, full, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨⟨0, ha⟩, rfl⟩

noncomputable def LPs (q a : ℕ) : Finset (Finset (Finset (Fin q))) := by
  classical exact univ.filter (fun F => Pprof a F ∧ F ≠ Sing q)

theorem mem_LPs {q a : ℕ} (F : Finset (Finset (Fin q))) : F ∈ LPs q a ↔ Pprof a F ∧ F ≠ Sing q := by
  unfold LPs; simp

theorem exists_not_sing {q m : ℕ} (F : Finset (Finset (Fin q))) (hP : Pprof m F)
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

theorem fitsL_flex {q m b : ℕ} (hq : 0 < q) (hb : 0 < b) (F : Finset (Finset (Fin q)))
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

theorem flex_flex {q a b : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) :
    Fits (flex a (by omega : 0 < q)) (flex b (by omega : 0 < q)) := by
  rw [fits_iff, img_flex _ ha]
  refine ⟨{⟨0, by omega⟩}, ?_, fun j => ⟨⟨1, by omega⟩, mem_univ _, by
    rw [mem_singleton]; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩⟩
  intro s hs; rw [mem_singleton] at hs; subst hs
  exact ⟨⟨0, by omega⟩, mem_univ _, mem_singleton_self _⟩

theorem sing_dead {q a b : ℕ} (hq : 0 < q) (hb : 0 < b) (x : Fin a → LL q)
    (hx : img x = Sing q) : ¬ Fits x (flex b hq) := by
  rw [fits_iff, hx]
  rintro ⟨S, h1, h2⟩
  obtain ⟨c, _, hc⟩ := h2 ⟨0, hb⟩
  obtain ⟨d, hd, hdS⟩ := h1 {c} (by simp [Sing])
  rw [mem_singleton] at hd; subst hd; exact hc hdS

theorem sing_deadR {q a b : ℕ} (hq : 0 < q) (ha : 0 < a) (y : Fin b → LL q)
    (hy : img y = Sing q) : ¬ Fits (flex a hq) y := by
  rw [fits_iff, img_flex _ ha]
  rintro ⟨S, h1, h2⟩
  obtain ⟨c, _, hcS⟩ := h1 univ (mem_singleton_self _)
  have : ({c} : Finset (Fin q)) ∈ img y := by rw [hy]; simp [Sing]
  simp only [img, mem_image, mem_univ, true_and] at this
  obtain ⟨j, hj⟩ := this
  obtain ⟨d, hd, hdS⟩ := h2 j
  rw [hj, mem_singleton] at hd; subst hd; exact hdS hcS

theorem card_Sing_le {q a : ℕ} (h : q ≤ a) : (Sing q).card ≤ a := by rw [card_sing]; exact h

theorem sing_ne {q : ℕ} (hq : 0 < q) : (Sing q).Nonempty := ⟨{⟨0, hq⟩}, by simp [Sing]⟩

theorem sing_sets {q : ℕ} : ∀ s ∈ Sing q, s.Nonempty := by
  intro s hs; simp only [Sing, mem_image, mem_univ, true_and] at hs
  obtain ⟨c, rfl⟩ := hs; exact singleton_nonempty c

theorem anti_eq {q m : ℕ} {F' F : Finset (Finset (Fin q))} (hP : Pprof m F) (hP' : Pprof m F')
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

end PEqualNP.Outside.L_lib_3008


namespace PEqualNP.Outside.L_lib_3008
open Finset

def Ee (q a b : ℕ) : ℕ := (if q ≤ a then 1 else 0) + (if q ≤ b then 1 else 0)

theorem find_E {q a b n k : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (left : Fin k → (Fin n → Fin a → LL q) → Prop) (right : Fin k → (Fin n → Fin b → LL q) → Prop)
    (hcov : ∀ x y, (∃ v, ¬ Fits (x v) (y v)) ↔ ∃ j, left j x ∧ right j y) :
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
    obtain ⟨j0, hl, hr⟩ := (hcov _ _).1 hbad
    refine ⟨j0, hr, fun x y hx _ hlive => ?_⟩
    obtain ⟨v, hv⟩ := (hcov x (fun _ => flex b hq0)).2 ⟨j0, hx, hr⟩
    exact hv (hlive v)
  have gR : q ≤ b → ∃ j1, left j1 (fun _ => flex a hq0) ∧
      ∀ x y, left j1 x → right j1 y → (∀ v, Fits (flex a hq0) (y v)) → False := by
    intro hqb
    obtain ⟨ys, hys⟩ := exists_real (a := b) (Sing q) (sing_ne hq0) sing_sets (card_Sing_le hqb)
    have hbad : ∃ v, ¬ Fits ((fun _ => flex a hq0) v) ((fun _ => ys) v) := ⟨v0, sing_deadR hq0 ha ys hys⟩
    obtain ⟨j1, hl, hr⟩ := (hcov _ _).1 hbad
    refine ⟨j1, hl, fun x y _ hy hlive => ?_⟩
    obtain ⟨v, hv⟩ := (hcov (fun _ => flex a hq0) y).2 ⟨j1, hl, hy⟩
    exact hv (hlive v)
  unfold Ee
  by_cases hqa : q ≤ a <;> by_cases hqb : q ≤ b
  · obtain ⟨j0, hr0, h0⟩ := gL hqa
    obtain ⟨j1, hl1, h1⟩ := gR hqb
    have hne : j0 ≠ j1 := by
      intro he
      rw [← he] at hl1
      obtain ⟨v, hv⟩ := (hcov (fun _ => flex a hq0) (fun _ => flex b hq0)).2 ⟨j0, hl1, hr0⟩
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

def LC (q a b d : ℕ) : Prop :=
  ∃ (left : Fin d → (Fin a → LL q) → Prop) (right : Fin d → (Fin b → LL q) → Prop),
    ∀ x y, (∃ z : Fin b → LL q, Fits x z) → (∃ z : Fin a → LL q, Fits z y) →
      (¬ Fits x y ↔ ∃ j, left j x ∧ right j y)

def Cov (q a b n k : ℕ) : Prop :=
  ∃ (left : Fin k → (Fin n → Fin a → LL q) → Prop) (right : Fin k → (Fin n → Fin b → LL q) → Prop),
    ∀ x y, (∃ v, ¬ Fits (x v) (y v)) ↔ ∃ j, left j x ∧ right j y

theorem live_flex {q a b : ℕ} (hq : 0 < q) (hb : 0 < b) (x : Fin a → LL q)
    (h : ∃ z : Fin b → LL q, Fits x z) : Fits x (flex b hq) := by
  obtain ⟨z, f, g, hf, _, hfg⟩ := h
  exact ⟨f, fun _ => g ⟨0, hb⟩, hf, fun _ => by simp [flex, full], fun i _ => hfg i _⟩

theorem live_flexR {q a b : ℕ} (hq : 0 < q) (ha : 0 < a) (y : Fin b → LL q)
    (h : ∃ z : Fin a → LL q, Fits z y) : Fits (flex a hq) y := by
  obtain ⟨z, f, g, _, hg, hfg⟩ := h
  exact ⟨fun _ => f ⟨0, ha⟩, g, fun _ => by simp [flex, full], hg, fun _ j => hfg _ j⟩

theorem fitsL_flex' {q b : ℕ} (hq : 0 < q) (F : Finset (Finset (Fin q)))
    (hne : ∀ s ∈ F, s.Nonempty) (c : Fin q) (hc : ({c} : Finset (Fin q)) ∉ F) :
    FitsL F (flex b hq) := by
  refine ⟨univ.erase c, ?_, fun j => ⟨c, mem_univ _, by simp⟩⟩
  intro s hs
  by_contra hno
  simp only [mem_erase, mem_univ, and_true, not_exists, not_and, not_not] at hno
  have : s = {c} := by
    obtain ⟨d, hd⟩ := hne s hs
    ext e; simp only [mem_singleton]
    exact ⟨fun he => hno e he, fun he => he ▸ (hno d hd) ▸ hd⟩
  exact hc (this ▸ hs)

theorem dead_le {q a b : ℕ} (hq : 0 < q) (hb : 0 < b) (x : Fin a → LL q)
    (h : ¬ ∃ z : Fin b → LL q, Fits x z) : q ≤ a := by
  by_contra hlt
  apply h
  refine ⟨flex b hq, ?_⟩
  rw [fits_iff]
  have : ∃ c : Fin q, ({c} : Finset (Fin q)) ∉ img x := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hsub : Sing q ⊆ img x := by
      intro s hs
      simp only [Sing, mem_image, mem_univ, true_and] at hs
      obtain ⟨c, rfl⟩ := hs
      exact hall c
    have h1 := card_le_card hsub
    have h2 : (img x).card ≤ a := by
      unfold img
      exact (card_image_le).trans (by simp)
    rw [card_sing] at h1
    omega
  obtain ⟨c, hc⟩ := this
  refine fitsL_flex' hq _ ?_ c hc
  intro s hs
  simp only [img, mem_image, mem_univ, true_and] at hs
  obtain ⟨i, rfl⟩ := hs
  exact (x i).2

theorem dead_leR {q a b : ℕ} (hq : 0 < q) (ha : 0 < a) (y : Fin b → LL q)
    (h : ¬ ∃ z : Fin a → LL q, Fits z y) : q ≤ b := by
  refine dead_le (b := a) hq ha y ?_
  rintro ⟨z, hz⟩
  exact h ⟨z, (fits_symm z y).2 hz⟩

def pad {q a : ℕ} (hq : 0 < q) (n : ℕ) (v : Fin n) (x : Fin a → LL q) : Fin n → Fin a → LL q :=
  fun w => if w = v then x else flex a hq

theorem pad_self {q a : ℕ} (hq : 0 < q) (n : ℕ) (v : Fin n) (x : Fin a → LL q) :
    pad hq n v x v = x := by simp [pad]

theorem pad_ne {q a : ℕ} (hq : 0 < q) (n : ℕ) (v w : Fin n) (x : Fin a → LL q) (h : w ≠ v) :
    pad hq n v x w = flex a hq := by simp [pad, h]

theorem cov_of_index {q a b n k : ℕ} {ι : Type} [Fintype ι] (hk : Fintype.card ι ≤ k)
    (lI : ι → (Fin n → Fin a → LL q) → Prop) (rI : ι → (Fin n → Fin b → LL q) → Prop)
    (h : ∀ x y, (∃ v, ¬ Fits (x v) (y v)) ↔ ∃ i, lI i x ∧ rI i y) : Cov q a b n k := by
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hk : Fintype.card ι ≤ Fintype.card (Fin k))
  refine ⟨fun j x => ∃ i, emb i = j ∧ lI i x, fun j y => ∃ i, emb i = j ∧ rI i y, fun x y => ?_⟩
  rw [h]
  constructor
  · rintro ⟨i, hl, hr⟩
    exact ⟨emb i, ⟨i, rfl, hl⟩, ⟨i, rfl, hr⟩⟩
  · rintro ⟨j, ⟨i, hi, hl⟩, ⟨i', hi', hr⟩⟩
    have : i = i' := emb.injective (hi.trans hi'.symm)
    subst this
    exact ⟨i, hl, hr⟩

theorem cov_up {q a b n : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (d : ℕ) (hd : LC q a b d)
    (k : ℕ) (hk : n * d + Ee q a b ≤ k) : Cov q a b n k := by
  have hq0 : 0 < q := by omega
  obtain ⟨l0, r0, h0⟩ := hd
  let lI : (Fin n × Fin d) ⊕ Fin (Ee q a b) → (Fin n → Fin a → LL q) → Prop := fun i x =>
    match i with
    | Sum.inl p => (∃ z : Fin b → LL q, Fits (x p.1) z) ∧ l0 p.2 (x p.1)
    | Sum.inr t => (q ≤ a ∧ t.val = 0) → ∃ v, ¬ ∃ z : Fin b → LL q, Fits (x v) z
  let rI : (Fin n × Fin d) ⊕ Fin (Ee q a b) → (Fin n → Fin b → LL q) → Prop := fun i y =>
    match i with
    | Sum.inl p => (∃ z : Fin a → LL q, Fits z (y p.1)) ∧ r0 p.2 (y p.1)
    | Sum.inr t => ¬ (q ≤ a ∧ t.val = 0) → ∃ v, ¬ ∃ z : Fin a → LL q, Fits z (y v)
  refine cov_of_index (ι := (Fin n × Fin d) ⊕ Fin (Ee q a b)) ?_ lI rI ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact hk
  intro x y
  constructor
  · rintro ⟨v, hv⟩
    by_cases hL : ∃ w, ¬ ∃ z : Fin b → LL q, Fits (x w) z
    · obtain ⟨w, hw⟩ := hL
      have hqa : q ≤ a := dead_le hq0 hb _ hw
      have hE : 0 < Ee q a b := by unfold Ee; simp only [if_pos hqa]; omega
      refine ⟨Sum.inr ⟨0, hE⟩, fun _ => ⟨w, hw⟩, fun hn => absurd ⟨hqa, rfl⟩ hn⟩
    by_cases hR : ∃ w, ¬ ∃ z : Fin a → LL q, Fits z (y w)
    · obtain ⟨w, hw⟩ := hR
      have hqb : q ≤ b := dead_leR hq0 ha _ hw
      by_cases hqa : q ≤ a
      · have hE : 1 < Ee q a b := by unfold Ee; simp only [if_pos hqa, if_pos hqb]; omega
        refine ⟨Sum.inr ⟨1, hE⟩, fun h => absurd h.2 (by simp), fun _ => ⟨w, hw⟩⟩
      · have hE : 0 < Ee q a b := by unfold Ee; simp only [if_neg hqa, if_pos hqb]; omega
        refine ⟨Sum.inr ⟨0, hE⟩, fun h => absurd h.1 hqa, fun _ => ⟨w, hw⟩⟩
    have hL' : ∀ w, ∃ z : Fin b → LL q, Fits (x w) z := fun w => by
      by_contra hc; exact hL ⟨w, hc⟩
    have hR' : ∀ w, ∃ z : Fin a → LL q, Fits z (y w) := fun w => by
      by_contra hc; exact hR ⟨w, hc⟩
    obtain ⟨zx, hzx⟩ := hL' v
    obtain ⟨zy, hzy⟩ := hR' v
    obtain ⟨i, hl, hr⟩ := (h0 (x v) (y v) ⟨_, hzx⟩ ⟨_, hzy⟩).1 hv
    exact ⟨Sum.inl (v, i), ⟨⟨_, hzx⟩, hl⟩, ⟨⟨_, hzy⟩, hr⟩⟩
  · rintro ⟨i, hl, hr⟩
    match i, hl, hr with
    | Sum.inl p, hl, hr =>
      exact ⟨p.1, (h0 _ _ hl.1 hr.1).2 ⟨p.2, hl.2, hr.2⟩⟩
    | Sum.inr t, hl, hr =>
      by_cases htag : q ≤ a ∧ t.val = 0
      · obtain ⟨w, hw⟩ := hl htag
        exact ⟨w, fun hf => hw ⟨_, hf⟩⟩
      · obtain ⟨w, hw⟩ := hr htag
        exact ⟨w, fun hf => hw ⟨_, hf⟩⟩

end PEqualNP.Outside.L_lib_3008


namespace PEqualNP.Outside.L_lib_3008
open Finset

theorem cov_down {q a b n : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (k : ℕ) (hc : Cov q a b n k) : ∃ d, LC q a b d ∧ n * d + Ee q a b ≤ k := by
  have hq0 : 0 < q := by omega
  have hff := flex_flex hq ha hb
  obtain ⟨left, right, hcov⟩ := hc
  obtain ⟨J, hJ⟩ : ∃ J : Fin n → Finset (Fin k), ∀ v j, j ∈ J v ↔
      ∃ (x : Fin a → LL q) (y : Fin b → LL q), (∃ z : Fin b → LL q, Fits x z) ∧
        (∃ z : Fin a → LL q, Fits z y) ∧ ¬ Fits x y ∧
        left j (pad hq0 n v x) ∧ right j (pad hq0 n v y) := by
    classical
    exact ⟨fun v => univ.filter (fun j => ∃ (x : Fin a → LL q) (y : Fin b → LL q),
      (∃ z : Fin b → LL q, Fits x z) ∧ (∃ z : Fin a → LL q, Fits z y) ∧ ¬ Fits x y ∧
        left j (pad hq0 n v x) ∧ right j (pad hq0 n v y)), fun v j => by simp⟩
  obtain ⟨E, hEc, hE⟩ := find_E hq ha hb hn left right hcov
  have hLC : ∀ v, LC q a b (J v).card := by
    intro v
    let eq := (J v).equivFin
    refine ⟨fun i x => left (eq.symm i).1 (pad hq0 n v x),
      fun i y => right (eq.symm i).1 (pad hq0 n v y), fun x y hx hy => ?_⟩
    constructor
    · intro hnf
      have hbad : ∃ w, ¬ Fits (pad hq0 n v x w) (pad hq0 n v y w) :=
        ⟨v, by rw [pad_self, pad_self]; exact hnf⟩
      obtain ⟨j, hl, hr⟩ := (hcov _ _).1 hbad
      have hjJ : j ∈ J v := (hJ v j).2 ⟨x, y, hx, hy, hnf, hl, hr⟩
      refine ⟨eq ⟨j, hjJ⟩, ?_, ?_⟩
      · show left (eq.symm (eq ⟨j, hjJ⟩)).1 _
        rw [Equiv.symm_apply_apply]; exact hl
      · show right (eq.symm (eq ⟨j, hjJ⟩)).1 _
        rw [Equiv.symm_apply_apply]; exact hr
    · rintro ⟨i, hl, hr⟩
      obtain ⟨w, hw⟩ := (hcov _ _).2 ⟨_, hl, hr⟩
      by_cases hwv : w = v
      · rw [hwv, pad_self, pad_self] at hw; exact hw
      · rw [pad_ne hq0 n v w x hwv, pad_ne hq0 n v w y hwv] at hw; exact absurd hff hw
  have hdisj : ∀ v w, v ≠ w → Disjoint (J v) (J w) := by
    intro v w hvw
    rw [Finset.disjoint_left]
    intro j hjv hjw
    obtain ⟨x, y, hx, hy, _, hl, _⟩ := (hJ v j).1 hjv
    obtain ⟨x', y', hx', hy', _, _, hr'⟩ := (hJ w j).1 hjw
    obtain ⟨u, hu⟩ := (hcov (pad hq0 n v x) (pad hq0 n w y')).2 ⟨j, hl, hr'⟩
    by_cases huv : u = v
    · rw [huv, pad_self, pad_ne hq0 n w v y' hvw] at hu
      exact hu (live_flex hq0 hb x hx)
    by_cases huw : u = w
    · rw [huw, pad_self, pad_ne hq0 n v w x (Ne.symm hvw)] at hu
      exact hu (live_flexR hq0 ha y' hy')
    rw [pad_ne hq0 n v u x huv, pad_ne hq0 n w u y' huw] at hu
    exact hu hff
  have hEJ : ∀ v, Disjoint E (J v) := by
    intro v
    rw [Finset.disjoint_left]
    intro j hjE hjv
    obtain ⟨x, y, hx, hy, _, hl, hr⟩ := (hJ v j).1 hjv
    refine hE j hjE _ _ hl hr (fun u => ?_) (fun u => ?_)
    · by_cases huv : u = v
      · rw [huv, pad_self]; exact live_flex hq0 hb x hx
      · rw [pad_ne hq0 n v u x huv]; exact hff
    · by_cases huv : u = v
      · rw [huv, pad_self]; exact live_flexR hq0 ha y hy
      · rw [pad_ne hq0 n v u y huv]; exact hff
  have hsum : ∑ v, (J v).card + Ee q a b ≤ k := by
    classical
    have h1 : (univ.biUnion J).card = ∑ v, (J v).card := by
      rw [card_biUnion]
      intro v _ w _ hvw
      exact hdisj v w hvw
    have h2 : Disjoint (univ.biUnion J) E := by
      rw [Finset.disjoint_biUnion_left]
      intro v _
      exact (hEJ v).symm
    have h3 := card_union_of_disjoint h2
    have h4 : ((univ.biUnion J) ∪ E).card ≤ k := by
      have := card_le_univ ((univ.biUnion J) ∪ E)
      simpa using this
    omega
  obtain ⟨v0, _, hmin⟩ := exists_min_image univ (fun v => (J v).card) ⟨⟨0, hn⟩, mem_univ _⟩
  refine ⟨(J v0).card, hLC v0, ?_⟩
  have : n * (J v0).card ≤ ∑ v, (J v).card := by
    have h := Finset.sum_le_sum (fun v (hv : v ∈ (univ : Finset (Fin n))) => hmin v hv)
    simpa using h
  omega

theorem part1 {q a b n : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (k : ℕ) :
    Cov q a b n k ↔ ∃ d, LC q a b d ∧ n * d + Ee q a b ≤ k := by
  constructor
  · exact cov_down hq ha hb hn k
  · rintro ⟨d, hd, hk⟩
    exact cov_up hq ha hb d hd k hk

end PEqualNP.Outside.L_lib_3008


namespace PEqualNP.Outside.L_lib_3008
open Finset

noncomputable def Idx (q a : ℕ) : Finset (Finset (Finset (Fin q))) := by
  classical exact univ.filter (fun F => Pprof a F ∧ F ≠ Sing q ∧ F ≠ {univ})

theorem mem_Idx {q a : ℕ} (F : Finset (Finset (Fin q))) :
    F ∈ Idx q a ↔ Pprof a F ∧ F ≠ Sing q ∧ F ≠ {univ} := by
  unfold Idx; simp

theorem fitsL_mins {q b : ℕ} (U : Finset (Finset (Fin q))) (y : Fin b → LL q) :
    FitsL (mins U) y ↔ FitsL U y := by
  simp only [FitsL, transv_mins]

theorem not_fitsL_sing {q b : ℕ} (hb : 0 < b) (z : Fin b → LL q) : ¬ FitsL (Sing q) z := by
  rintro ⟨S, h1, h2⟩
  obtain ⟨c, hc, hcS⟩ := h2 ⟨0, hb⟩
  obtain ⟨d, hd, hdS⟩ := h1 {c} (by simp [Sing])
  rw [mem_singleton] at hd; subst hd; exact hcS hdS

theorem img_ne {q a : ℕ} (ha : 0 < a) (x : Fin a → LL q) : (img x).Nonempty :=
  ⟨(x ⟨0, ha⟩).1, by simp only [img, mem_image, mem_univ, true_and]; exact ⟨_, rfl⟩⟩

theorem img_sets {q a : ℕ} (x : Fin a → LL q) : ∀ s ∈ img x, s.Nonempty := by
  intro s hs
  simp only [img, mem_image, mem_univ, true_and] at hs
  obtain ⟨i, rfl⟩ := hs
  exact (x i).2

theorem img_card {q a : ℕ} (x : Fin a → LL q) : (img x).card ≤ a := by
  unfold img
  exact (card_image_le).trans (by simp)

theorem lc_upper {q a b : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) :
    LC q a b (Idx q a).card := by
  let eq := (Idx q a).equivFin
  refine ⟨fun i x => mins (img x) = (eq.symm i).1, fun i y => ¬ FitsL (eq.symm i).1 y,
    fun x y hx hy => ?_⟩
  constructor
  · intro hnf
    have hP : mins (img x) ∈ Idx q a := by
      rw [mem_Idx]
      refine ⟨⟨?_, ?_, ?_, mins_anti _⟩, ?_, ?_⟩
      · obtain ⟨s, hs⟩ := img_ne ha x
        obtain ⟨s', hs', _⟩ := exists_mins _ s hs
        exact ⟨s', hs'⟩
      · exact (card_le_card (mins_sub _)).trans (img_card x)
      · intro s hs; exact img_sets x s (mins_sub _ hs)
      · intro h
        obtain ⟨z, hz⟩ := hx
        rw [fits_iff, ← fitsL_mins, h] at hz
        exact not_fitsL_sing hb z hz
      · intro h
        apply hnf
        obtain ⟨z, hz⟩ := hy
        rw [fits_iff] at hz ⊢
        rw [← fitsL_mins, h]
        obtain ⟨S, h1, h2⟩ := hz
        obtain ⟨c, _, hcS⟩ := h1 _ (by
          simp only [img, mem_image, mem_univ, true_and]; exact ⟨⟨0, ha⟩, rfl⟩)
        refine ⟨S, ?_, h2⟩
        intro s hs
        rw [mem_singleton] at hs
        exact ⟨c, by rw [hs]; exact mem_univ _, hcS⟩
    refine ⟨eq ⟨_, hP⟩, ?_, ?_⟩
    · show mins (img x) = (eq.symm (eq ⟨_, hP⟩)).1
      rw [Equiv.symm_apply_apply]
    · show ¬ FitsL (eq.symm (eq ⟨_, hP⟩)).1 y
      rw [Equiv.symm_apply_apply]
      intro hf
      apply hnf
      rw [fits_iff, ← fitsL_mins]
      exact hf
  · rintro ⟨i, hl, hr⟩ hf
    rw [fits_iff, ← fitsL_mins, hl] at hf
    exact hr hf

theorem tr_ne {q : ℕ} (F : Finset (Finset (Fin q))) (hs : ∀ s ∈ F, s.Nonempty) :
    (Tr F).Nonempty := by
  have hu : (univ : Finset (Fin q)) ∈ univ.filter (fun S => Transv F S) := by
    rw [mem_filter]
    refine ⟨mem_univ _, fun s hs' => ?_⟩
    obtain ⟨c, hc⟩ := hs s hs'
    exact ⟨c, hc, mem_univ _⟩
  obtain ⟨s', hs', _⟩ := exists_mins _ _ hu
  exact ⟨s', hs'⟩

theorem tr_sets {q : ℕ} (F : Finset (Finset (Fin q))) (hne : F.Nonempty) :
    ∀ s ∈ Tr F, s.Nonempty := by
  intro s hs
  have h := mins_sub _ hs
  rw [mem_filter] at h
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, _, hcs⟩ := h.2 p hp
  exact ⟨c, hcs⟩

theorem lc_lower {q a b : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hS : q.choose (q / 2) ≤ b) (d : ℕ) (hd : LC q a b d) : (Idx q a).card ≤ d := by
  have hq0 : 0 < q := by omega
  obtain ⟨left, right, h0⟩ := hd
  have hX : ∀ P : {P // P ∈ Idx q a}, ∃ x : Fin a → LL q, img x = P.1 := by
    intro P
    have hP := (mem_Idx _).1 P.2
    exact exists_real _ hP.1.1 hP.1.2.2.1 hP.1.2.1
  have hY : ∀ P : {P // P ∈ Idx q a}, ∃ y : Fin b → LL q, img y = Tr P.1 := by
    intro P
    have hP := (mem_Idx _).1 P.2
    exact exists_real _ (tr_ne _ hP.1.2.2.1) (tr_sets _ hP.1.1) ((card_tr _).trans hS)
  choose xP hxP using hX
  choose yP hyP using hY
  have key : ∀ P P' : {P // P ∈ Idx q a}, Fits (xP P) (yP P') ↔ ¬ Below P.1 P'.1 := by
    intro P P'
    rw [fits_iff, hxP]
    exact fitsL_tr _ _ _ (hyP P')
  have liveX : ∀ P, ∃ z : Fin b → LL q, Fits (xP P) z := by
    intro P
    have hP := (mem_Idx _).1 P.2
    refine ⟨flex b hq0, ?_⟩
    rw [fits_iff, hxP]
    exact fitsL_flex hq0 hb _ hP.1 hP.2.1
  have liveY : ∀ P, ∃ z : Fin a → LL q, Fits z (yP P) := by
    intro P
    have hP := (mem_Idx _).1 P.2
    refine ⟨flex a hq0, ?_⟩
    rw [fits_iff, img_flex hq0 ha, fitsL_tr _ _ _ (hyP P)]
    intro hB
    apply hP.2.2
    rw [← hP.1.1.subset_singleton_iff]
    intro s hs
    obtain ⟨s', hs', hsub⟩ := hB s hs
    rw [mem_singleton] at hs' ⊢
    rw [hs'] at hsub
    exact subset_antisymm (subset_univ _) hsub
  have hrefl : ∀ P : {P // P ∈ Idx q a}, ¬ Fits (xP P) (yP P) := by
    intro P
    rw [key, not_not]
    intro s hs
    exact ⟨s, hs, subset_refl _⟩
  have hphi : ∀ P, ∃ j, left j (xP P) ∧ right j (yP P) := fun P =>
    (h0 _ _ (liveX P) (liveY P)).1 (hrefl P)
  choose φ hφ using hphi
  have hinj : Function.Injective φ := by
    intro P P' he
    have c1 : ¬ Fits (xP P) (yP P') :=
      (h0 _ _ (liveX P) (liveY P')).2 ⟨φ P, (hφ P).1, he ▸ (hφ P').2⟩
    have c2 : ¬ Fits (xP P') (yP P) :=
      (h0 _ _ (liveX P') (liveY P)).2 ⟨φ P, he ▸ (hφ P').1, (hφ P).2⟩
    rw [key, not_not] at c1 c2
    exact Subtype.ext (anti_eq ((mem_Idx _).1 P'.2).1 ((mem_Idx _).1 P.2).1 c1 c2)
  have := Fintype.card_le_of_injective φ hinj
  simpa using this

theorem lc_mono {q a b c d : ℕ} (h : LC q a b c) (hcd : c ≤ d) : LC q a b d := by
  obtain ⟨left, right, h0⟩ := h
  refine ⟨fun j x => ∃ i : Fin c, i.val = j.val ∧ left i x,
    fun j y => ∃ i : Fin c, i.val = j.val ∧ right i y, fun x y hx hy => ?_⟩
  rw [h0 x y hx hy]
  constructor
  · rintro ⟨i, hl, hr⟩
    exact ⟨⟨i.val, by omega⟩, ⟨i, rfl, hl⟩, ⟨i, rfl, hr⟩⟩
  · rintro ⟨j, ⟨i, hi, hl⟩, ⟨i', hi', hr⟩⟩
    have : i = i' := Fin.ext (hi.trans hi'.symm)
    subst this
    exact ⟨i, hl, hr⟩

theorem lc_swap {q a b d : ℕ} (h : LC q a b d) : LC q b a d := by
  obtain ⟨left, right, h0⟩ := h
  refine ⟨fun j x => right j x, fun j y => left j y, fun x y hx hy => ?_⟩
  have hx' : ∃ z : Fin a → LL q, Fits z x := by
    obtain ⟨z, hz⟩ := hx; exact ⟨z, (fits_symm _ _).1 hz⟩
  have hy' : ∃ z : Fin b → LL q, Fits y z := by
    obtain ⟨z, hz⟩ := hy; exact ⟨z, (fits_symm _ _).1 hz⟩
  rw [fits_symm, h0 y x hy' hx']
  constructor
  · rintro ⟨j, h1, h2⟩; exact ⟨j, h2, h1⟩
  · rintro ⟨j, h1, h2⟩; exact ⟨j, h2, h1⟩

theorem lc_iff {q a b : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hS : q.choose (q / 2) ≤ max a b) (d : ℕ) : LC q a b d ↔ (Idx q (min a b)).card ≤ d := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab]
    rw [max_eq_right hab] at hS
    exact ⟨lc_lower hq ha hb hS d, fun h => lc_mono (lc_upper hq ha hb) h⟩
  · have hba : b ≤ a := by omega
    rw [min_eq_right hba]
    rw [max_eq_left hba] at hS
    exact ⟨fun h => lc_lower hq hb ha hS d (lc_swap h),
      fun h => lc_swap (lc_mono (lc_upper hq hb ha) h)⟩

end PEqualNP.Outside.L_lib_3008


namespace PEqualNP.Outside.L_lib_3008
open Finset

theorem pprof_univ {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    Pprof m ({univ} : Finset (Finset (Fin q))) := by
  refine ⟨singleton_nonempty _, by rw [card_singleton]; omega, ?_, ?_⟩
  · intro s hs; rw [mem_singleton] at hs; rw [hs]; exact ⟨⟨0, hq⟩, mem_univ _⟩
  · intro s hs t ht _; rw [mem_singleton] at hs ht; rw [hs, ht]

theorem pprof_sing {q m : ℕ} (hq : 0 < q) (h : q ≤ m) : Pprof m (Sing q) := by
  refine ⟨sing_ne hq, by rw [card_sing]; exact h, sing_sets, ?_⟩
  intro s hs t ht hst
  simp only [Sing, mem_image, mem_univ, true_and] at hs ht
  obtain ⟨c, rfl⟩ := hs
  obtain ⟨d, rfl⟩ := ht
  rw [singleton_subset_singleton] at hst
  rw [hst]

theorem sing_ne_univ {q : ℕ} (hq : 2 ≤ q) : Sing q ≠ {univ} := by
  intro h
  have := card_sing q
  rw [h, card_singleton] at this
  omega

theorem count1 {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (PF : Finset (Finset (Finset (Fin q))))
    (hPF : ∀ F, F ∈ PF ↔ Pprof m F) (h : q ≤ m) : (Idx q m).card + 2 = PF.card := by
  have hq0 : 0 < q := by omega
  have he : Idx q m = (PF.erase {univ}).erase (Sing q) := by
    ext F
    simp only [mem_Idx, mem_erase, hPF]
    tauto
  have h1 : Sing q ∈ PF.erase {univ} := mem_erase.2 ⟨sing_ne_univ hq, (hPF _).2 (pprof_sing hq0 h)⟩
  have h2 : ({univ} : Finset (Finset (Fin q))) ∈ PF := (hPF _).2 (pprof_univ hq0 hm)
  have e1 := card_erase_add_one h1
  have e2 := card_erase_add_one h2
  rw [he]
  omega

theorem count2 {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (PF : Finset (Finset (Finset (Fin q))))
    (hPF : ∀ F, F ∈ PF ↔ Pprof m F) (h : ¬ q ≤ m) : (Idx q m).card + 1 = PF.card := by
  have hq0 : 0 < q := by omega
  have hns : Sing q ∉ PF := by
    rw [hPF]
    intro hP
    have := hP.2.1
    rw [card_sing] at this
    exact h this
  have he : Idx q m = PF.erase {univ} := by
    ext F
    simp only [mem_Idx, mem_erase, hPF]
    constructor
    · rintro ⟨hP, _, hu⟩; exact ⟨hu, hP⟩
    · rintro ⟨hu, hP⟩
      refine ⟨hP, ?_, hu⟩
      rintro rfl
      exact hns ((hPF _).2 hP)
  have h2 : ({univ} : Finset (Finset (Fin q))) ∈ PF := (hPF _).2 (pprof_univ hq0 hm)
  have e2 := card_erase_add_one h2
  rw [he]
  omega

theorem main {q a b n : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (PF : Finset (Finset (Finset (Fin q)))) (hPF : ∀ F, F ∈ PF ↔ Pprof (min a b) F)
    (R e : ℕ) (hR1 : q ≤ min a b → R = PF.card - 1) (hR2 : ¬ q ≤ min a b → R = PF.card)
    (he : e = Ee q a b) :
    (∀ k, Cov q a b n k ↔ ∃ d, LC q a b d ∧ n * d + e ≤ k) ∧
      (q.choose (q / 2) ≤ max a b → ∀ k, Cov q a b n k ↔ n * (R - 1) + e ≤ k) := by
  subst he
  have hm : 0 < min a b := lt_min ha hb
  refine ⟨fun k => part1 hq ha hb hn k, fun hS k => ?_⟩
  have hc : R - 1 = (Idx q (min a b)).card := by
    by_cases h : q ≤ min a b
    · have := count1 hq hm PF hPF h
      rw [hR1 h]; omega
    · have := count2 hq hm PF hPF h
      rw [hR2 h]; omega
  rw [part1 hq ha hb hn k]
  constructor
  · rintro ⟨d, hd, hk⟩
    have h1 := (lc_iff hq ha hb hS d).1 hd
    rw [← hc] at h1
    have h2 : n * (R - 1) ≤ n * d := Nat.mul_le_mul_left n h1
    omega
  · intro hk
    exact ⟨R - 1, (lc_iff hq ha hb hS _).2 (by rw [hc]), hk⟩

end PEqualNP.Outside.L_lib_3008


theorem PEqualNP.Outside.L_lib_3008 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  let localCover := fun d : Nat =>
    ∃ (left : Fin d → A → Prop) (right : Fin d → B → Prop),
      ∀ x y, (∃ z, fits x z) → (∃ z, fits z y) →
        (¬ fits x y ↔ ∃ j, left j x ∧ right j y)
  let cover := fun k : Nat =>
    ∃ (left : Fin k → X → Prop) (right : Fin k → Y → Prop),
      ∀ x y, bad x y ↔ ∃ j, left j x ∧ right j y
  (∀ k, cover k ↔ ∃ d, localCover d ∧ n*d + e ≤ k) ∧
    (Nat.choose q (q / 2) ≤ max a b → ∀ k, cover k ↔ n*(R-1) + e ≤ k)) := by
  intro q a b n hq ha hb hn Q L A B fits X Y bad m profiles R e localCover cover
  letI iP : ∀ P : Prop, Decidable P := Classical.propDecidable
  obtain ⟨PF, hPc, hPF⟩ : ∃ PF : Finset (Finset (Finset (Fin q))), PF.card = profiles ∧
      ∀ F, F ∈ PF ↔ PEqualNP.Outside.L_lib_3008.Pprof (min a b) F :=
    ⟨_, rfl, fun F => by
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rfl⟩
  refine PEqualNP.Outside.L_lib_3008.main hq ha hb hn PF hPF R e ?_ ?_ ?_
  · intro h
    show profiles - (if q ≤ m then 1 else 0) = _
    rw [if_pos (show q ≤ m from h), hPc]
  · intro h
    show profiles - (if q ≤ m then 1 else 0) = _
    rw [if_neg (show ¬ q ≤ m from h), hPc]
    rfl
  · show (if q ≤ a then 1 else 0) + (if q ≤ b then 1 else 0) = _
    unfold PEqualNP.Outside.L_lib_3008.Ee
    by_cases h1 : q ≤ a <;> by_cases h2 : q ≤ b <;> simp [h1, h2]

