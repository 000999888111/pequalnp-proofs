import Mathlib

namespace PEqualNP.Outside.L_pcx_478

private def parity {ι : Type*} [DecidableEq ι] (T X : Finset ι) : ZMod 2 :=
  ∑ i ∈ T, if i ∈ X then 1 else 0

private def diffSet {ι : Type*} [DecidableEq ι] (X Y : Finset ι) : Finset ι :=
  (X \ Y) ∪ (Y \ X)

private theorem diffSet_nonempty {ι : Type*} [DecidableEq ι] {X Y : Finset ι}
    (h : X ≠ Y) : (diffSet X Y).Nonempty := by
  by_contra hn
  apply h
  ext i
  have hi : i ∉ diffSet X Y := fun hm => hn ⟨i, hm⟩
  simp only [diffSet, Finset.mem_union, Finset.mem_sdiff] at hi
  tauto

private theorem parity_diffSet {ι : Type*} [DecidableEq ι] (T X Y : Finset ι) :
    parity T (diffSet X Y) = parity T X + parity T Y := by
  simp only [parity, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [diffSet, Finset.mem_union, Finset.mem_sdiff]
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [hx, hy] <;> decide

private theorem parity_eq_one {ι : Type*} [DecidableEq ι] (T X : Finset ι) :
    parity T X = 1 ↔ (X ∩ T).card % 2 = 1 := by
  have h : parity T X = ((X ∩ T).card : ZMod 2) := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.natCast_card_filter]
    rfl
  rw [h]
  constructor
  · intro he
    simpa [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val he
  · intro he
    apply ZMod.val_injective 2
    simpa [ZMod.val_natCast, ZMod.val_one] using he

private abbrev Triple := ZMod 2 × ZMod 2 × ZMod 2

private def column {ι : Type*} [DecidableEq ι] (X Y Z : Finset ι) (i : ι) : Triple :=
  (if i ∈ X then 1 else 0, if i ∈ Y then 1 else 0, if i ∈ Z then 1 else 0)
private theorem column_sum {ι : Type*} [DecidableEq ι] (T X Y Z : Finset ι) :
    (∑ i ∈ T, column X Y Z i) = (parity T X, parity T Y, parity T Z) := by
  apply Prod.ext
  · simp [column, parity, Prod.fst_sum]
  · apply Prod.ext <;> simp [column, parity, Prod.snd_sum, Prod.fst_sum]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem smallColumnSelection : ∀ C : Finset Triple,
    (∃ v ∈ C, v.1 = 1) → (∃ v ∈ C, v.2.1 = 1) → (∃ v ∈ C, v.2.2 = 1) →
    (∃ v ∈ C, v.1 + v.2.1 + v.2.2 = 1) →
    ∃ D ∈ C.powerset, D.card ≤ 3 ∧ D.sum id = (1, 1, 1) := by decide

private theorem edgeWitness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y z w : Finset ι} (hxy : x ≠ y) (hzw : z ≠ w) (hxz : x ≠ z) (hyw : y ≠ w) :
    ∃ T : Finset ι, T.card ≤ 3 ∧ parity T (diffSet x y) = 1 ∧
      parity T (diffSet z w) = 1 ∧ parity T (diffSet x z) = 1 := by
  classical
  let f := column (diffSet x y) (diffSet z w) (diffSet x z)
  let C := Finset.univ.image f
  have hf (i : ι) : f i ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨i₁, h₁⟩ := diffSet_nonempty hxy
  obtain ⟨i₂, h₂⟩ := diffSet_nonempty hzw
  obtain ⟨i₃, h₃⟩ := diffSet_nonempty hxz
  obtain ⟨i₄, h₄⟩ := diffSet_nonempty hyw
  have hodd : (f i₄).1 + (f i₄).2.1 + (f i₄).2.2 = 1 := by
    simp only [f, column, diffSet, Finset.mem_union, Finset.mem_sdiff] at h₄ ⊢
    by_cases hxi : i₄ ∈ x <;> by_cases hyi : i₄ ∈ y <;>
      by_cases hzi : i₄ ∈ z <;> by_cases hwi : i₄ ∈ w <;>
      simp [hxi, hyi, hzi, hwi] at h₄ ⊢ <;> decide
  obtain ⟨D, hDC, hDcard, hDsum⟩ := smallColumnSelection C
    ⟨_, hf i₁, by simp [f, column, h₁]⟩ ⟨_, hf i₂, by simp [f, column, h₂]⟩
    ⟨_, hf i₃, by simp [f, column, h₃]⟩ ⟨_, hf i₄, hodd⟩
  have hpre (d : D) : ∃ i : ι, f i = d.val := by
    have : d.val ∈ C := Finset.mem_powerset.mp hDC d.property
    simpa [C] using this
  choose g hg using hpre
  have hginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← hg a, ← hg b, hab]
  let T : Finset ι := D.attach.image g
  have hsum : (∑ i ∈ T, f i) = (1, 1, 1) := by
    rw [Finset.sum_image (fun a _ b _ h => hginj h)]
    simp_rw [hg]
    calc
      _ = ∑ v ∈ D, v := Finset.sum_attach D (fun v : Triple => v)
      _ = _ := hDsum
  rw [column_sum] at hsum
  exact ⟨T, by simpa [T, Finset.card_image_of_injective _ hginj] using hDcard,
    congrArg Prod.fst hsum, congrArg (Prod.fst ∘ Prod.snd) hsum,
    congrArg (Prod.snd ∘ Prod.snd) hsum⟩

private def enc {ι : Type*} [DecidableEq ι] (Q : Finset (Finset ι)) (x : Finset ι) :=
  Q.filter (fun T => (x ∩ T).card % 2 = 1)

private theorem mem_enc {ι : Type*} [DecidableEq ι] {Q : Finset (Finset ι)}
    {x T : Finset ι} : T ∈ enc Q x ↔ T ∈ Q ∧ parity T x = 1 := by
  simp only [enc, Finset.mem_filter, parity_eq_one]

private theorem enc_injective {ι : Type*} [DecidableEq ι] {Q : Finset (Finset ι)}
    (hsingle : ∀ i : ι, {i} ∈ Q) : Function.Injective (enc Q) := by
  intro x y he
  ext i
  have probe (x : Finset ι) : {i} ∈ enc Q x ↔ i ∈ x := by
    simp only [mem_enc, hsingle, true_and, parity, Finset.sum_singleton]
    by_cases hi : i ∈ x <;> simp [hi]
  rw [← probe x, ← probe y, he]

private def oriented {α : Type*} [DecidableEq α] (P X Y : Finset α) : Prop :=
  X \ P ⊆ Y ∧ Y ∩ P ⊆ X

private def infP {α : Type*} [DecidableEq α] (P X Y : Finset α) :=
  ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

private def supP {α : Type*} [DecidableEq α] (P X Y : Finset α) :=
  ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

private theorem inf_oriented_left {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    oriented P (infP P X Y) X := by
  constructor <;> intro i hi <;>
    simp only [infP, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hi ⊢ <;> tauto

private theorem oriented_sup_right {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    oriented P Y (supP P X Y) := by
  constructor <;> intro i hi <;>
    simp only [supP, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hi ⊢ <;> tauto

private theorem inf_oriented_right {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    oriented P (infP P X Y) Y := by
  simpa [infP, Finset.inter_comm, Finset.union_comm] using inf_oriented_left P Y X

private theorem oriented_sup_left {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    oriented P X (supP P X Y) := by
  simpa [supP, Finset.inter_comm, Finset.union_comm] using oriented_sup_right P Y X

private theorem inf_sup_of_oriented {α : Type*} [DecidableEq α] {P X Y : Finset α}
    (h : oriented P X Y) : infP P X Y = X ∧ supP P X Y = Y := by
  constructor <;> ext i
  all_goals
    have h1 : i ∈ X ∧ i ∉ P → i ∈ Y := fun hi => h.1 (Finset.mem_sdiff.mpr hi)
    have h2 : i ∈ Y ∧ i ∈ P → i ∈ X := fun hi => h.2 (Finset.mem_inter.mpr hi)
    simp only [infP, supP, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto

private theorem parity_opposite : ∀ a b : ZMod 2, a + b = 1 → (a = 1 ↔ b ≠ 1) := by decide

private theorem no_crossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq (Finset ι)]
    {Q P : Finset (Finset ι)}
    (hit : ∀ X Y Z : Finset ι,
      (∃ T : Finset ι, T.card ≤ 3 ∧ parity T X = 1 ∧ parity T Y = 1 ∧ parity T Z = 1) →
      ∃ T ∈ Q, parity T X = 1 ∧ parity T Y = 1 ∧ parity T Z = 1)
    {x y z w : Finset ι} (hxy : x ≠ y) (hzw : z ≠ w)
    (h₁ : oriented P (enc Q x) (enc Q y)) (h₂ : oriented P (enc Q z) (enc Q w)) :
    x = z ∨ y = w := by
  by_contra! hc
  obtain ⟨T, hT, hxy', hzw', hxz'⟩ := hit _ _ _ (edgeWitness hxy hzw hc.1 hc.2)
  simp only [parity_diffSet] at hxy' hzw' hxz'
  have opp {a b : Finset ι} (h : parity T a + parity T b = 1) :
      T ∈ enc Q a ↔ T ∉ enc Q b := by
    simpa [mem_enc, hT] using parity_opposite _ _ h
  have hT1 : T ∈ P ↔ T ∈ enc Q x := by
    have h11 : T ∈ enc Q x ∧ T ∉ P → T ∈ enc Q y := fun ht => h₁.1 (Finset.mem_sdiff.mpr ht)
    have h12 : T ∈ enc Q y ∧ T ∈ P → T ∈ enc Q x := fun ht => h₁.2 (Finset.mem_inter.mpr ht)
    have ho := opp hxy'
    tauto
  have hT2 : T ∈ P ↔ T ∈ enc Q z := by
    have h21 : T ∈ enc Q z ∧ T ∉ P → T ∈ enc Q w := fun ht => h₂.1 (Finset.mem_sdiff.mpr ht)
    have h22 : T ∈ enc Q w ∧ T ∈ P → T ∈ enc Q z := fun ht => h₂.2 (Finset.mem_inter.mpr ht)
    have ho := opp hzw'
    tauto
  have ho := opp hxz'
  tauto

private theorem centered {α : Type*} (d : α) (E : α → α → Prop)
    (hE : ∀ {x y z w}, E x y → E z w → x = z ∨ y = w) :
    ∃ c, ∀ {x y}, E x y → x = c ∨ y = c := by
  classical
  by_cases h : ∃ x y, E x y
  · obtain ⟨a, b, hab⟩ := h
    by_cases hstarts : ∀ x y, E x y → x = a
    · exact ⟨a, fun hx => Or.inl (hstarts _ _ hx)⟩
    · push Not at hstarts
      obtain ⟨c, d, hcd, hca⟩ := hstarts
      have hdb := (hE hcd hab).resolve_left hca
      subst d
      refine ⟨b, ?_⟩
      intro x y hxy
      refine Or.inr (by_contra ?_)
      intro hyb
      exact hca (((hE hxy hcd).resolve_right hyb).symm.trans ((hE hxy hab).resolve_right hyb))
  · exact ⟨d, fun hx => (h ⟨_, _, hx⟩).elim⟩

private theorem cover_lower {α : Type*} [DecidableEq α] {B : Finset (Finset α)}
    (hne : B.Nonempty) (P : Finset α) {b : Nat} (F : Fin b → Finset (Finset α))
    (hF : ∀ W, W ∈ B ↔ ∃ j, W ∈ F j)
    (hclosed : ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j, infP P X Y ∈ F j ∧ supP P X Y ∈ F j)
    (hcross : ∀ X ∈ B, ∀ Y ∈ B, ∀ Z ∈ B, ∀ W ∈ B,
      X ≠ Y → Z ≠ W → oriented P X Y → oriented P Z W → X = Z ∨ Y = W) :
    B.card ≤ b + 1 := by
  classical
  obtain ⟨d, hd⟩ := hne
  let E (X Y : Finset α) : Prop := (∃ j, X ∈ F j ∧ Y ∈ F j) ∧ X ≠ Y ∧ oriented P X Y
  have hE {X Y Z W} (hXY : E X Y) (hZW : E Z W) : X = Z ∨ Y = W := by
    obtain ⟨⟨i, hiX, hiY⟩, hne1, ho1⟩ := hXY
    obtain ⟨⟨j, hjZ, hjW⟩, hne2, ho2⟩ := hZW
    exact hcross X ((hF X).2 ⟨i, hiX⟩) Y ((hF Y).2 ⟨i, hiY⟩)
      Z ((hF Z).2 ⟨j, hjZ⟩) W ((hF W).2 ⟨j, hjW⟩) hne1 hne2 ho1 ho2
  obtain ⟨c, hc⟩ := centered d E @hE
  have hchain (j) {X Y} (hX : X ∈ F j) (hY : Y ∈ F j) :
      oriented P X Y ∨ oriented P Y X := by
    by_contra! hn
    obtain ⟨hM, hJ⟩ := hclosed j X hX Y hY
    have eMY : infP P X Y ≠ Y := by
      intro h
      exact hn.2 (h ▸ inf_oriented_left P X Y)
    have eMX : infP P X Y ≠ X := by
      intro h
      exact hn.1 (h ▸ inf_oriented_right P X Y)
    have eYJ : Y ≠ supP P X Y := by
      intro h
      exact hn.1 (h.symm ▸ oriented_sup_left P X Y)
    have eXJ : X ≠ supP P X Y := by
      intro h
      exact hn.2 (h.symm ▸ oriented_sup_right P X Y)
    exact (hE ⟨⟨j, hM, hX⟩, eMX, inf_oriented_left P X Y⟩
      ⟨⟨j, hY, hJ⟩, eYJ, oriented_sup_right P X Y⟩).elim eMY eXJ
  have hsmall (j) : ((F j).erase c).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro X Y hX hY
    obtain ⟨hx, hX⟩ := Finset.mem_erase.mp hX
    obtain ⟨hy, hY⟩ := Finset.mem_erase.mp hY
    by_contra hneXY
    rcases hchain j hX hY with h | h
    · exact (hc ⟨⟨j, hX, hY⟩, hneXY, h⟩).elim hx hy
    · exact (hc ⟨⟨j, hY, hX⟩, fun he => hneXY he.symm, h⟩).elim hy hx
  have hsub : B.erase c ⊆ Finset.univ.biUnion (fun j : Fin b => (F j).erase c) := by
    intro W hW
    obtain ⟨j, hj⟩ := (hF W).mp (Finset.mem_erase.mp hW).2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hW).1, hj⟩⟩
  have hcard := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul Finset.univ (fun j : Fin b => (F j).erase c) 1 (fun j _ => hsmall j))
  have hcard' : (B.erase c).card ≤ b := by simpa using hcard
  by_cases hcB : c ∈ B
  · rw [← Finset.card_erase_add_one hcB]
    exact Nat.add_le_add_right hcard' 1
  · rw [Finset.erase_eq_of_notMem hcB] at hcard'
    omega

private theorem cover_upper {α : Type*} [DecidableEq α] {Q : Finset α}
    {B : Finset (Finset α)} (hB : ∀ W ∈ B, W ⊆ Q) (h2 : 2 ≤ B.card)
    {b : Nat} (hb : B.card ≤ b + 1) :
    ∃ (P : Finset α) (F : Fin b → Finset (Finset α)), P ⊆ Q ∧
      (∀ W, W ∈ B ↔ ∃ j, W ∈ F j) ∧
      ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j, infP P X Y ∈ F j ∧ supP P X Y ∈ F j := by
  classical
  obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp h2
  let P := X \ Y
  have horient : oriented P X Y := by
    constructor <;> intro i hi <;> simp only [P, Finset.mem_sdiff, Finset.mem_inter] at hi ⊢ <;> tauto
  let D := B.erase X
  have hD : D.card ≤ b := by
    rw [show D.card = B.card - 1 from Finset.card_erase_of_mem hX]
    omega
  let g : D → Fin b := Fin.castLE hD ∘ Fintype.equivFinOfCardEq (by simp)
  have hginj : Function.Injective g := (Fin.castLE_injective hD).comp (Equiv.injective _)
  have hyD : Y ∈ D := Finset.mem_erase.mpr ⟨hXY.symm, hY⟩
  let F (j : Fin b) : Finset (Finset α) :=
    (D.attach.filter (fun W => g W = j)).image Subtype.val ∪
      (if g ⟨Y, hyD⟩ = j then {X} else ∅)
  have hmem {j W} : W ∈ F j ↔ (∃ h : W ∈ D, g ⟨W, h⟩ = j) ∨
      (W = X ∧ g ⟨Y, hyD⟩ = j) := by
    have hsub : W ∈ (D.attach.filter (fun W => g W = j)).image Subtype.val ↔
        ∃ h : W ∈ D, g ⟨W, h⟩ = j := by
      constructor
      · intro h
        obtain ⟨⟨v, hv⟩, hv', rfl⟩ := Finset.mem_image.mp h
        exact ⟨hv, (Finset.mem_filter.mp hv').2⟩
      · rintro ⟨h, he⟩
        exact Finset.mem_image.mpr ⟨⟨W, h⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, he⟩, rfl⟩
    simp only [F, Finset.mem_union, hsub]
    by_cases hj : g ⟨Y, hyD⟩ = j <;> simp [hj]
  have hpair {j W} (hj : g ⟨Y, hyD⟩ = j) (hW : W ∈ F j) : W = X ∨ W = Y := by
    rcases hmem.mp hW with ⟨h, he⟩ | ⟨he, _⟩
    · exact Or.inr (congrArg Subtype.val (hginj (he.trans hj.symm)))
    · exact Or.inl he
  refine ⟨P, F, (Finset.sdiff_subset).trans (hB _ hX), ?_, ?_⟩
  · intro W
    constructor
    · intro hW
      by_cases he : W = X
      · exact ⟨_, hmem.mpr (Or.inr ⟨he, rfl⟩)⟩
      · have h : W ∈ D := Finset.mem_erase.mpr ⟨he, hW⟩
        exact ⟨_, hmem.mpr (Or.inl ⟨h, rfl⟩)⟩
    · rintro ⟨j, hj⟩
      rcases hmem.mp hj with ⟨h, _⟩ | ⟨rfl, _⟩
      · exact (Finset.mem_erase.mp h).2
      · exact hX
  · intro j U hU V hV
    by_cases hj : g ⟨Y, hyD⟩ = j
    · have hXj : X ∈ F j := hmem.mpr (Or.inr ⟨rfl, hj⟩)
      have hYj : Y ∈ F j := hmem.mpr (Or.inl ⟨hyD, hj⟩)
      have hp := inf_sup_of_oriented horient
      have diag (W : Finset α) (hW : W ∈ F j) :
          infP P W W ∈ F j ∧ supP P W W ∈ F j := by
        have hs := inf_sup_of_oriented (P := P) (X := W) (Y := W)
          ⟨Finset.sdiff_subset, Finset.inter_subset_left⟩
        rw [hs.1, hs.2]
        exact ⟨hW, hW⟩
      have hXYj : infP P X Y ∈ F j ∧ supP P X Y ∈ F j := by
        rw [hp.1, hp.2]
        exact ⟨hXj, hYj⟩
      rcases hpair hj hU with hu | hu <;> rcases hpair hj hV with hv | hv <;>
        rw [hu, hv]
      · exact diag X hXj
      · exact hXYj
      · simpa only [infP, supP, Finset.inter_comm, Finset.union_comm] using hXYj
      · exact diag Y hYj
    · have he : U = V := by
        rcases hmem.mp hU with ⟨hu, hu'⟩ | ⟨_, h⟩
        · rcases hmem.mp hV with ⟨hv, hv'⟩ | ⟨_, h⟩
          · exact congrArg Subtype.val (hginj (hu'.trans hv'.symm))
          · exact (hj h).elim
        · exact (hj h).elim
      subst V
      have hs := inf_sup_of_oriented (P := P) (X := U) (Y := U)
        ⟨Finset.sdiff_subset, Finset.inter_subset_left⟩
      rw [hs.1, hs.2]
      exact ⟨hU, hU⟩

private theorem regions_choose_bound (q : Nat) (hq : 1 ≤ q) :
    6 * (q + 1).choose 3 ≤ q ^ 3 := by
  have hprod : (q + 1) * (q - 1) ≤ q * q := by
    cases q with
    | zero => omega
    | succ p =>
      change (p + 2) * p ≤ (p + 1) * (p + 1)
      calc
        _ ≤ (p + 2) * p + 1 := Nat.le_succ _
        _ = _ := by ring
  have hfac : (q + 1).descFactorial 3 = 6 * (q + 1).choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose (q + 1) 3
  rw [← hfac, Nat.descFactorial_succ (q + 1) 2,
    Nat.descFactorial_succ (q + 1) 1, Nat.descFactorial_succ (q + 1) 0,
    Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one,
    show q + 1 - 2 = q - 1 by omega, show q + 1 - 1 = q by omega]
  calc
    (q - 1) * (q * (q + 1)) = ((q + 1) * (q - 1)) * q := by ring
    _ ≤ (q * q) * q := Nat.mul_le_mul_right q hprod
    _ = q ^ 3 := by ring

private theorem regions (k r : Nat) (hr : 3 ≤ r) (hrk : r ≤ k) :
    ∃ C : Finset (Finset (Fin k)), (∀ S ∈ C, S.card ≤ r) ∧
      (∀ U : Finset (Fin k), U.card ≤ 3 → ∃ S ∈ C, U ⊆ S) ∧
      (16 * r * C.card + k) * r ^ 2 ≤ 336 * k ^ 3 := by
  let s := r / 3
  let q := (k - 1) / s
  let B := Finset.range (q + 1)
  let block (i : Fin k) := i.val / s
  let R (J : Finset Nat) : Finset (Fin k) := Finset.univ.filter fun i => block i ∈ J
  let C := (B.powersetCard 3).image R
  have hs : 0 < s := by dsimp [s]; omega
  have hs₃ : 3 * s ≤ r := by dsimp [s]; omega
  have hs₅ : r ≤ 5 * s := by dsimp [s]; omega
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hblock (i : Fin k) : block i ∈ B := by
    have hi : i.val ≤ k - 1 := by have := i.isLt; omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi))
  refine ⟨C, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hS
    have hcard : (R J).card ≤ (J.product (Finset.range s)).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin k => (block i, i.val % s))
      · intro i hi
        change i ∈ R J at hi
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2,
          Finset.mem_range.mpr (Nat.mod_lt _ hs)⟩
      · intro i _ j _ hij
        have hdiv : i.val / s = j.val / s := congrArg Prod.fst hij
        have hmod : i.val % s = j.val % s := congrArg Prod.snd hij
        apply Fin.ext
        calc
          i.val = s * (i.val / s) + i.val % s := (Nat.div_add_mod _ _).symm
          _ = s * (j.val / s) + j.val % s := by rw [hdiv, hmod]
          _ = j.val := Nat.div_add_mod _ _
    rw [Finset.product_eq_sprod, Finset.card_product, (Finset.mem_powersetCard.mp hJ).2,
      Finset.card_range] at hcard
    exact hcard.trans hs₃
  · intro U hU
    have hUB : U.image block ⊆ B := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact hblock i
    have hU₃ : (U.image block).card ≤ 3 := Finset.card_image_le.trans hU
    have hB₃ : 3 ≤ B.card := by simp only [B, Finset.card_range]; omega
    obtain ⟨J, hUJ, hJB, hJ⟩ := Finset.exists_subsuperset_card_eq hUB hU₃ hB₃
    refine ⟨R J, Finset.mem_image.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨hJB, hJ⟩, rfl⟩, ?_⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUJ (Finset.mem_image_of_mem block hi)⟩
  · have hC : C.card ≤ (q + 1).choose 3 := by
      dsimp only [C]
      calc
        _ ≤ (B.powersetCard 3).card := Finset.card_image_le
        _ = _ := by simp only [Finset.card_powersetCard, B, Finset.card_range]
    have hqs : q * s ≤ k - 1 := Nat.div_mul_le_self (k - 1) s
    have hqr : q * r ≤ 5 * k := calc
      _ ≤ q * (5 * s) := Nat.mul_le_mul_left q hs₅
      _ = 5 * (q * s) := by ring
      _ ≤ 5 * k := Nat.mul_le_mul_left 5 (hqs.trans (Nat.sub_le _ _))
    have hweight : 6 * (C.card * r ^ 3) ≤ 125 * k ^ 3 := calc
      _ = (6 * C.card) * r ^ 3 := by ring
      _ ≤ (6 * (q + 1).choose 3) * r ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC)
      _ ≤ q ^ 3 * r ^ 3 := Nat.mul_le_mul_right _ (regions_choose_bound q (by omega))
      _ = (q * r) ^ 3 := (mul_pow _ _ _).symm
      _ ≤ (5 * k) ^ 3 := pow_le_pow_left' hqr 3
      _ = _ := by ring
    have hsingle : k * r ^ 2 ≤ k ^ 3 := calc
      _ ≤ k * k ^ 2 := Nat.mul_le_mul_left k (pow_le_pow_left' hrk 2)
      _ = _ := by ring
    calc
      _ = 16 * (C.card * r ^ 3) + k * r ^ 2 := by ring
      _ ≤ 336 * k ^ 3 := by omega

-- The union of the sets of tuples missing individual demands is not all tuples.
private theorem localSample {α β : Type*} [Fintype α] [Nonempty α]
    (D : Finset β) (works : α → β → Prop) (r : ℕ) (hr : 0 < r)
    (hD : D.card ≤ 8 ^ r)
    (hdensity : letI := Classical.propDecidable
      ∀ d ∈ D, Fintype.card α ≤ 8 * (Finset.univ.filter (fun a => works a d)).card) :
    ∃ f : Fin (16 * r) → α, ∀ d ∈ D, ∃ i, works (f i) d := by
  classical
  let n := 16 * r
  let a := Fintype.card α
  let bad (d : β) : Finset α := Finset.univ.filter fun x => ¬ works x d
  let miss (d : β) : Finset (Fin n → α) := Finset.univ.filter fun f => ∀ i, ¬ works (f i) d
  have hbad (d : β) (hd : d ∈ D) : 8 * (bad d).card ≤ 7 * a := by
    have htotal : (Finset.univ.filter (fun x => works x d)).card + (bad d).card = a := by
      simpa only [bad, a, Finset.card_univ] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
          (fun x => works x d))
    have hh : a ≤ 8 * (Finset.univ.filter (fun x => works x d)).card := hdensity d hd
    omega
  have hmiss (d : β) (hd : d ∈ D) : 8 ^ n * (miss d).card ≤ (7 * a) ^ n := by
    let e : ↥(miss d) ≃ (Fin n → ↥(bad d)) :=
      { toFun := fun f i => ⟨f.1 i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp f.2).2 i⟩⟩
        invFun := fun f => ⟨fun i => (f i).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (Finset.mem_filter.mp (f i).2).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      8 ^ n * (miss d).card = (8 * (bad d).card) ^ n := by
        rw [← Fintype.card_coe (miss d), Fintype.card_congr e, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_fin, mul_pow]
      _ ≤ (7 * a) ^ n := Nat.pow_le_pow_left (hbad d hd) n
  have hfactor : (8 : ℕ) ^ r * 7 ^ n < 8 ^ n := by
    change (8 : ℕ) ^ r * 7 ^ (16 * r) < 8 ^ (16 * r)
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hr)
  have hunion : 8 ^ n * (D.biUnion miss).card <
      8 ^ n * (Finset.univ : Finset (Fin n → α)).card := calc
    _ ≤ 8 ^ n * ∑ d ∈ D, (miss d).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ d ∈ D, 8 ^ n * (miss d).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _d ∈ D, (7 * a) ^ n := Finset.sum_le_sum fun d hd => hmiss d hd
    _ = D.card * (7 * a) ^ n := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ 8 ^ r * (7 * a) ^ n := Nat.mul_le_mul_right _ hD
    _ = (8 ^ r * 7 ^ n) * a ^ n := by rw [mul_pow, mul_assoc]
    _ < 8 ^ n * a ^ n :=
      Nat.mul_lt_mul_of_pos_right hfactor (pow_pos (Fintype.card_pos (α := α)) _)
    _ = _ := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hlt : (D.biUnion miss).card < (Finset.univ : Finset (Fin n → α)).card :=
    lt_of_mul_lt_mul_left hunion (Nat.zero_le _)
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f, fun d hd => ?_⟩
  by_contra h
  exact hf (Finset.mem_biUnion.mpr ⟨d, hd,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => h ⟨i, hi⟩⟩⟩)

private theorem localProbes {ι : Type*} [DecidableEq ι] (S : Finset ι) (r : ℕ)
    (hS : S.card ≤ r) (hr : 3 ≤ r) :
    ∃ R : Finset (Finset ι), (∀ T ∈ R, T ⊆ S) ∧ R.card ≤ 16 * r ∧
      ∀ X Y Z : Finset ι,
        (∃ T ⊆ S, parity T X = 1 ∧ parity T Y = 1 ∧ parity T Z = 1) →
        ∃ T ∈ R, parity T X = 1 ∧ parity T Y = 1 ∧ parity T Z = 1 := by
  classical
  let G := ↥S → ZMod 2
  let V := ZMod 2 × ZMod 2 × ZMod 2
  let W := Finset ι × Finset ι × Finset ι
  let emb : ↥S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let probe (a : G) : Finset ι := (Finset.univ.filter (fun i : ↥S => a i = 1)).map emb
  let eval (X : Finset ι) (a : G) : ZMod 2 := ∑ i : ↥S, if i.val ∈ X then a i else 0
  have heval (X : Finset ι) (a : G) : eval X a = parity (probe a) X := by
    symm
    simp only [probe, parity, Finset.sum_map, Finset.sum_filter, eval]
    apply Finset.sum_congr rfl
    intro i _
    have hb : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hb (a i) with h | h <;> simp [h, emb]
  have hrestrict (X : Finset ι) (a : G) : eval (X ∩ S) a = eval X a := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.mem_inter, i.property]
  have hprobe (a : G) : probe a ⊆ S := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hrep (T : Finset ι) (hT : T ⊆ S) : ∃ a : G, probe a = T := by
    let a : G := fun i => if i.val ∈ T then 1 else 0
    refine ⟨a, Finset.ext fun i => ?_⟩
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hj' : a j = 1 := (Finset.mem_filter.mp hj).2
      by_contra hh
      change j.val ∉ T at hh
      simp [a, hh] at hj'
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i, hT hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a, hi]⟩, rfl⟩
  let works (a : G) (d : W) : Prop :=
    eval d.1 a = 1 ∧ eval d.2.1 a = 1 ∧ eval d.2.2 a = 1
  let D : Finset W := (S.powerset ×ˢ (S.powerset ×ˢ S.powerset)).filter fun d => ∃ a, works a d
  have hD : D.card ≤ 8 ^ r := calc
    _ ≤ (S.powerset ×ˢ (S.powerset ×ˢ S.powerset)).card := Finset.card_filter_le _ _
    _ = (8 : ℕ) ^ S.card := by
      simp only [Finset.card_product, Finset.card_powerset, ← mul_pow]
      rw [show (2 * (2 * 2) : ℕ) = 8 by decide]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hS
  have hdensity (d : W) (hd : d ∈ D) : Fintype.card G ≤
      8 * (Finset.univ.filter (fun a => works a d)).card := by
    have hzero (X : Finset ι) : eval X 0 = 0 := by
      change (∑ i : ↥S, if i.val ∈ X then (0 : ZMod 2) else 0) = 0
      simp
    have hadd (X : Finset ι) (a b : G) : eval X (a + b) = eval X a + eval X b := by
      simp only [eval, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ∈ X <;> simp [hi] <;> rfl
    let φ : G →+ V :=
      { toFun := fun a => (eval d.1 a, eval d.2.1 a, eval d.2.2 a)
        map_zero' := by change (eval d.1 0, eval d.2.1 0, eval d.2.2 0) = (0, 0, 0); simp [hzero]
        map_add' := fun a b => by
          change (eval d.1 (a + b), eval d.2.1 (a + b), eval d.2.2 (a + b)) =
            (eval d.1 a + eval d.1 b, eval d.2.1 a + eval d.2.1 b, eval d.2.2 a + eval d.2.2 b)
          simp [hadd] }
    let y : V := (1, 1, 1)
    have hworks (a : G) : φ a = y ↔ works a d := by
      change (eval d.1 a, eval d.2.1 a, eval d.2.2 a) = (1, 1, 1) ↔ _
      simp [works]
    obtain ⟨a, ha⟩ : ∃ a, works a d := (Finset.mem_filter.mp hd).2
    have hy : y ∈ Set.range φ := ⟨a, (hworks a).2 ha⟩
    let I := Finset.univ.image (φ : G → V)
    let fiber (v : V) := (Finset.univ.filter (fun a : G => φ a = v)).card
    have hI : I.card ≤ 8 := by
      have hV : Fintype.card V = 8 := by simp [V, Fintype.card_prod, ZMod.card]
      exact (Finset.card_le_univ I).trans hV.le
    calc
      Fintype.card G = ∑ v ∈ I, fiber v := by
        simpa only [Finset.card_univ] using Finset.card_eq_sum_card_image (φ : G → V) Finset.univ
      _ = ∑ _v ∈ I, fiber y := by
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hv
        exact AddMonoidHom.card_fiber_eq_of_mem_range φ ⟨b, hb⟩ hy
      _ = I.card * fiber y := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ 8 * (Finset.univ.filter (fun a => works a d)).card := by
        simpa only [fiber, hworks] using Nat.mul_le_mul_right (fiber y) hI
  obtain ⟨f, hf⟩ := localSample D works r (by omega) hD (by
    intro d hd
    have he : (Finset.univ.filter fun a => works a d) =
        @Finset.filter G (fun a => works a d) (fun a => Classical.propDecidable (works a d))
          Finset.univ := by
      ext a
      simp
    rw [← he]
    exact hdensity d hd)
  refine ⟨Finset.univ.image (fun j => probe (f j)), ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT
    exact hprobe (f j)
  · exact Finset.card_image_le.trans (by simp)
  · intro X Y Z h
    obtain ⟨T, hT, hX, hY, hZ⟩ := h
    obtain ⟨a, rfl⟩ := hrep T hT
    let d : W := (X ∩ S, Y ∩ S, Z ∩ S)
    have hda : works a d := by
      simp only [works, d, hrestrict]
      simpa only [heval] using And.intro hX (And.intro hY hZ)
    have hd : d ∈ D := by
      refine Finset.mem_filter.mpr ⟨?_, ⟨a, hda⟩⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩
    obtain ⟨i, hi⟩ := hf d hd
    exact ⟨probe (f i), Finset.mem_image_of_mem _ (Finset.mem_univ _), by
      simp only [works, d, hrestrict] at hi
      simpa only [heval] using hi⟩


end PEqualNP.Outside.L_pcx_478

open PEqualNP.Outside.L_pcx_478

theorem PEqualNP.Outside.L_pcx_478 :
    letI : ∀ H : Prop, Decidable H := Classical.propDecidable
    ∀ k r : Nat, 3 ≤ r → r ≤ k →
      ∃ Q : Finset (Finset (Fin k)),
        (∀ T ∈ Q, T.card ≤ r) ∧ Q.card * r ^ 2 ≤ 336 * k ^ 3 ∧
        let enc := fun (x : Finset (Fin k)) =>
          Q.filter (fun T => (x ∩ T).card % 2 = 1)
        let coverable := fun (A : Finset (Finset (Fin k))) (b : Nat) =>
          ∃ (P : Finset (Finset (Fin k))) (F : Fin b → Finset (Finset (Finset (Fin k)))),
            P ⊆ Q ∧
            (∀ W, W ∈ A.image enc ↔ ∃ j, W ∈ F j) ∧
            ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j,
              ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P) ∈ F j ∧
              ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P) ∈ F j
        ∀ A : Finset (Finset (Fin k)), 2 ≤ A.card →
          ∀ b : Nat, coverable A b ↔ A.card ≤ b + 1 := by
  classical
  intro k r hr hrk
  obtain ⟨C, hCs, hCover, hCcount⟩ := regions k r hr hrk
  have hR (S : Finset (Fin k)) : ∃ R : Finset (Finset (Fin k)), S ∈ C →
      (∀ T ∈ R, T ⊆ S) ∧ R.card ≤ 16 * r ∧ ∀ X Y Z : Finset (Fin k),
        (∃ T ⊆ S, parity T X = 1 ∧ parity T Y = 1 ∧ parity T Z = 1) →
        ∃ T ∈ R, parity T X = 1 ∧ parity T Y = 1 ∧ parity T Z = 1 := by
    by_cases hs : S ∈ C
    · obtain ⟨R, h⟩ := localProbes S r (hCs S hs) hr
      exact ⟨R, fun _ => h⟩
    · exact ⟨∅, fun h => (hs h).elim⟩
  choose R hR using hR
  let singles : Finset (Finset (Fin k)) := Finset.univ.image (fun i : Fin k => {i})
  let Q := C.biUnion R ∪ singles
  have hsingle (i : Fin k) : {i} ∈ Q :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsize (T) (hT : T ∈ Q) : T.card ≤ r := by
    rcases Finset.mem_union.mp hT with h | h
    · obtain ⟨S, hS, hT⟩ := Finset.mem_biUnion.mp h
      exact (Finset.card_le_card ((hR S hS).1 T hT)).trans (hCs S hS)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      simpa using (show 1 ≤ r by omega)
  have hcount : Q.card * r ^ 2 ≤ 336 * k ^ 3 := by
    have hU := Finset.card_biUnion_le_card_mul C R (16 * r) (fun S hS => (hR S hS).2.1)
    have hS : singles.card ≤ k := Finset.card_image_le.trans (by simp)
    have hQ : Q.card ≤ 16 * r * C.card + k := calc
      _ ≤ (C.biUnion R).card + singles.card := Finset.card_union_le _ _
      _ ≤ C.card * (16 * r) + k := Nat.add_le_add hU hS
      _ = _ := by ring
    exact (Nat.mul_le_mul_right _ hQ).trans hCcount
  have hit (X Y Z : Finset (Fin k))
      (h : ∃ T : Finset (Fin k), T.card ≤ 3 ∧ parity T X = 1 ∧ parity T Y = 1 ∧ parity T Z = 1) :
      ∃ T ∈ Q, parity T X = 1 ∧ parity T Y = 1 ∧ parity T Z = 1 := by
    obtain ⟨T, hT, hx, hy, hz⟩ := h
    obtain ⟨S, hS, hTS⟩ := hCover T hT
    obtain ⟨V, hV, hvx, hvy, hvz⟩ := (hR S hS).2.2 X Y Z ⟨T, hTS, hx, hy, hz⟩
    exact ⟨V, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS, hV⟩), hvx, hvy, hvz⟩
  refine ⟨Q, hsize, hcount, ?_⟩
  intro enc₀ coverable₀ A hA b
  letI : DecidableEq (Finset (Fin k)) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (Finset (Finset (Fin k))) := fun a b => Classical.propDecidable (a = b)
  let B := A.image (enc Q)
  have hBcard : B.card = A.card := Finset.card_image_of_injective _ (enc_injective hsingle)
  have hEnc : enc₀ = enc Q := by
    funext x
    ext T
    simp only [enc₀, enc, Finset.mem_filter]
    have he : @min (Finset (Fin k)) (@Finset.instMin (Fin k)
          (fun a b => Classical.propDecidable (a = b))) x T = x ∩ T := by
      ext i
      simp only [Finset.mem_inter]
    rw [he]
  unfold coverable₀
  rw [hEnc]
  change (∃ (P : Finset (Finset (Fin k))) (F : Fin b → Finset (Finset (Finset (Fin k)))),
    P ⊆ Q ∧ (∀ W, W ∈ B ↔ ∃ j, W ∈ F j) ∧
      ∀ j, ∀ X ∈ F j, ∀ Y ∈ F j, infP P X Y ∈ F j ∧ supP P X Y ∈ F j) ↔ A.card ≤ b + 1
  rw [← hBcard]
  constructor
  · rintro ⟨P, F, _, hF, hclosed⟩
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    refine cover_lower hne P F hF hclosed ?_
    intro X hX Y hY Z hZ W hW hXY hZW hXY' hZW'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hZ
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hW
    rcases no_crossing hit (fun h => hXY (congrArg (enc Q) h))
        (fun h => hZW (congrArg (enc Q) h)) hXY' hZW' with h | h
    · exact Or.inl (congrArg (enc Q) h)
    · exact Or.inr (congrArg (enc Q) h)
  · intro h
    apply cover_upper (Q := Q) (B := B) ?_ (by omega) h
    intro W hW
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hW
    exact Finset.filter_subset _ _
