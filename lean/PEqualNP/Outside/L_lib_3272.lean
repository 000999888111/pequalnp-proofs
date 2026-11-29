import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

namespace PEqualNP.Outside.L_lib_3272

open Finset

noncomputable section
open Classical

variable {G : Type} [Group G] [Fintype G] {k : Nat}

private abbrev Word (G : Type) (k : Nat) := Fin k × Bool → G

private def readBit (o : Fin k × Bool → Nat) (t : Nat) (i : Fin k) (b : Bool) : Bool :=
  decide (o (i,b) < t)

private def done (o : Fin k × Bool → Nat) (t : Nat) : Finset (Fin k) :=
  univ.filter fun i => readBit o t i false = true ∧ readBit o t i true = true

private def half (o : Fin k × Bool → Nat) (t : Nat) : Finset (Fin k) :=
  univ.filter fun i => readBit o t i false ≠ readBit o t i true

private def active (o : Fin k × Bool → Nat) (t : Nat) : Finset (Fin k) := univ \ done o t

private lemma mem_done {o : Fin k × Bool → Nat} {t : Nat} {i : Fin k} :
    i ∈ done o t ↔ readBit o t i false = true ∧ readBit o t i true = true := by
  simp [done]

private lemma mem_half {o : Fin k × Bool → Nat} {t : Nat} {i : Fin k} :
    i ∈ half o t ↔ readBit o t i false ≠ readBit o t i true := by
  simp [half]

private lemma mem_active {o : Fin k × Bool → Nat} {t : Nat} {i : Fin k} :
    i ∈ active o t ↔ i ∉ done o t := by simp [active]

private lemma half_active {o : Fin k × Bool → Nat} {t : Nat} :
    half o t ⊆ active o t := by
  intro i hi
  rw [mem_active]
  intro hd
  obtain ⟨hl, hr⟩ := mem_done.mp hd
  exact mem_half.mp hi (hl.trans hr.symm)

private lemma card_active (o : Fin k × Bool → Nat) (t : Nat) :
    (active o t).card = k - (done o t).card := by
  simp [active, card_sdiff_of_subset (subset_univ _)]

private def diff (a : Word G k) (i : Fin k) : G := a (i,true) * (a (i,false))⁻¹

private def survivors (D : Finset (Fin k)) (a : Word G k) : Finset G :=
  univ \ D.image (diff a)

private def letter (o : Fin k × Bool → Nat) (t : Nat) (a : Word G k) (i : Fin k) : G :=
  if i ∈ half o t then a (i, readBit o t i true) else 1

private def suffix (o : Fin k × Bool → Nat) (t : Nat) (b : Word G k) (i : Fin k) : G :=
  if readBit o t i true then (b (i,false))⁻¹
  else if readBit o t i false then b (i,true) else diff b i

private def twist (r : Bool) (x z : G) : G := if r then x * z else z * x⁻¹

@[simp] private lemma twist_one (r : Bool) (z : G) : twist r 1 z = z := by cases r <;> simp [twist]

private lemma twist_z (r : Bool) (x : G) : Function.Bijective (twist r x) := by
  cases r
  · exact (Equiv.mulRight x⁻¹).bijective
  · exact (Equiv.mulLeft x).bijective

private lemma twist_x (r : Bool) (z : G) : Function.Injective (fun x => twist r x z) := by
  cases r <;> intro x y h <;> simp [twist] at h ⊢ <;> exact h

private def row (A : Finset (Fin k)) (r : Fin k → Bool) (S : Finset G) (x z : Fin k → G) :
    Bool := decide (∃ g ∈ S, ∀ i ∈ A, twist (r i) (x i) (z i) ≠ g)

private lemma row_true {A : Finset (Fin k)} {r : Fin k → Bool} {S : Finset G}
    {x z : Fin k → G} :
    row A r S x z = true ↔ ∃ g ∈ S, ∀ i ∈ A, twist (r i) (x i) (z i) ≠ g := by
  simp [row]

private lemma row_empty (A : Finset (Fin k)) (r : Fin k → Bool) (x z : Fin k → G) :
    row A r ∅ x z = false := by simp [row]

private lemma row_large {A : Finset (Fin k)} {S : Finset G} (r : Fin k → Bool)
    (x z : Fin k → G) (hs : A.card < S.card) : row A r S x z = true := by
  classical
  apply row_true.mpr
  let T := A.image (fun i => twist (r i) (x i) (z i))
  have hn : ¬ S ⊆ T := fun h => (Nat.not_le_of_lt hs) ((card_le_card h).trans card_image_le)
  rw [Finset.not_subset] at hn
  obtain ⟨g, hg, hn⟩ := hn
  exact ⟨g, hg, fun i hi he => hn (mem_image.mpr ⟨i, hi, he⟩)⟩

private lemma row_satisfiable (hq : 2 ≤ Fintype.card G) {A : Finset (Fin k)}
    (r : Fin k → Bool) {S : Finset G} (x : Fin k → G) (hs : S.Nonempty) :
    ∃ z, row A r S x z = true := by
  obtain ⟨g, hg⟩ := hs
  have hc : 0 < ((univ : Finset G).erase g).card := by simp; omega
  obtain ⟨h, hh⟩ := card_pos.mp hc
  choose z hz using fun i => (twist_z (r i) (x i)).2 h
  exact ⟨z, row_true.mpr ⟨g, hg, fun i _ => by rw [hz]; exact (mem_erase.mp hh).1⟩⟩

private def residual (o : Fin k × Bool → Nat) (t : Nat) (a b : Word G k) : Bool :=
  let v := fun p => if o p < t then a p else b p
  decide (∃ g : G, ∀ i : Fin k, g * v (i,false) ≠ v (i,true))

private def residuals (G : Type) [Group G] [Fintype G] (o : Fin k × Bool → Nat) (t : Nat) :
    Finset (Word G k → Bool) := univ.image (residual o t)

private lemma residual_row (o : Fin k × Bool → Nat) (t : Nat) (a b : Word G k) :
    residual o t a b =
      row (active o t) (fun i => readBit o t i true) (survivors (done o t) a)
        (letter o t a) (suffix o t b) := by
  let v : Word G k := fun p => if o p < t then a p else b p
  have hread (i : Fin k) (c : Bool) : v (i,c) = if readBit o t i c then a (i,c) else b (i,c) := by
    simp [v, readBit]
  have hd (i : Fin k) (hi : i ∈ done o t) : diff v i = diff a i := by
    obtain ⟨hl, hr⟩ := mem_done.mp hi
    simp [diff, hread, hr, hl]
  have ha (i : Fin k) (hi : i ∈ active o t) :
      diff v i = twist (readBit o t i true) (letter o t a i) (suffix o t b i) := by
    have hn := mem_active.mp hi
    rw [mem_done] at hn
    by_cases hl : readBit o t i false = true <;>
      by_cases hr : readBit o t i true = true
    · exact False.elim (hn ⟨hl, hr⟩)
    · have hf : readBit o t i true = false := Bool.eq_false_of_not_eq_true hr
      simp [diff, hread, twist, letter, suffix, mem_half, hl, hf]
    · have hf : readBit o t i false = false := Bool.eq_false_of_not_eq_true hl
      simp [diff, hread, twist, letter, suffix, mem_half, hf, hr]
    · have hf : readBit o t i false = false := Bool.eq_false_of_not_eq_true hl
      have hg : readBit o t i true = false := Bool.eq_false_of_not_eq_true hr
      simp [diff, hread, twist, letter, suffix, mem_half, hf, hg]
  have hmul (i : Fin k) (g : G) : (g * v (i,false) ≠ v (i,true)) ↔ diff v i ≠ g := by
    rw [ne_comm, ne_eq, ne_eq, diff, mul_inv_eq_iff_eq_mul, eq_comm]
  apply Bool.eq_iff_iff.mpr
  change (decide (∃ g : G, ∀ i : Fin k, g * v (i,false) ≠ v (i,true)) = true) ↔ _
  rw [decide_eq_true_eq, row_true]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_, fun i hi => ha i hi ▸ (hmul i g).mp (hg i)⟩
    simp only [survivors, mem_sdiff, mem_univ, true_and, mem_image]
    rintro ⟨i, hi, he⟩
    exact (hmul i g).mp (hg i) ((hd i hi).trans he)
  · rintro ⟨g, hg, hx⟩
    refine ⟨g, fun i => (hmul i g).mpr ?_⟩
    by_cases hi : i ∈ done o t
    · rw [hd i hi]
      intro he
      exact (mem_sdiff.mp hg).2 (mem_image.mpr ⟨i, hi, he⟩)
    · have hm := mem_active.mpr hi
      rw [ha i hm]
      exact hx i hm

private lemma suffix_surj (o : Fin k × Bool → Nat) (t : Nat) :
    Function.Surjective (suffix (G := G) o t) := by
  intro z
  let b : Word G k := fun p =>
    if p.2 then z p.1 else if readBit o t p.1 true then (z p.1)⁻¹ else 1
  refine ⟨b, funext fun i => ?_⟩
  by_cases hr : readBit o t i true = true <;> by_cases hl : readBit o t i false = true <;>
    simp [suffix, diff, b, hr, hl]

private lemma image_realize {I : Type} [DecidableEq I] {D : Finset I} {T : Finset G}
    (hn : T.Nonempty) (hc : T.card ≤ D.card) : ∃ f : I → G, D.image f = T := by
  obtain ⟨g, hg⟩ := hn
  have hcard : Fintype.card T ≤ Fintype.card D := by simpa using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : I → G := fun i => if h : ∃ x : T, (e x).val = i then h.choose.val else g
  refine ⟨f, ?_⟩
  ext y
  constructor
  · rintro hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    by_cases h : ∃ x : T, (e x).val = i
    · simpa only [f, dif_pos h] using h.choose.property
    · simpa only [f, dif_neg h] using hg
  · intro hy
    let x : T := ⟨y, hy⟩
    let i := (e x).val
    have h : ∃ u : T, (e u).val = i := ⟨x, rfl⟩
    have he : h.choose = x := e.injective (Subtype.ext h.choose_spec)
    exact mem_image.mpr ⟨i, (e x).property, by rw [show f i = h.choose.val from dif_pos h, he]⟩

private lemma realize (o : Fin k × Bool → Nat) (t : Nat) (T : Finset G) (x : Fin k → G)
    (hT : T.card ≤ (done o t).card) (he : T.Nonempty ∨ done o t = ∅)
    (hx : ∀ i, i ∉ half o t → x i = 1) :
    (fun b => row (active o t) (fun i => readBit o t i true) (univ \ T) x (suffix o t b)) ∈
      residuals G o t := by
  have hf : ∃ f : Fin k → G, (done o t).image f = T := by
    rcases he with h | h
    · exact image_realize h hT
    · have h0 : T = ∅ := card_eq_zero.mp (by simpa [h] using hT)
      exact ⟨fun _ => 1, by simp [h, h0]⟩
  obtain ⟨f, hf⟩ := hf
  let a : Word G k := fun p =>
    if p.1 ∈ done o t then (if p.2 then f p.1 else 1) else x p.1
  have hs : survivors (done o t) a = univ \ T := by
    unfold survivors
    rw [image_congr (g := f) (fun i hi => by have hh : i ∈ done o t := hi; simp [diff, a, hh]), hf]
  have hp : letter o t a = x := by
    funext i
    by_cases hi : i ∈ half o t
    · have hn := mem_active.mp (half_active hi)
      simp [letter, hi, a, hn]
    · simp [letter, hi, hx i hi]
  exact mem_image.mpr ⟨a, mem_univ _, funext fun b => by rw [residual_row, hs, hp]⟩

private def sides (o : Fin k × Bool → Nat) (t : Nat) : Fin k → Bool :=
  fun i => readBit o t i true

private def output (o : Fin k × Bool → Nat) (t : Nat) (S : Finset G) (x : Fin k → G) :
    Word G k → Bool := fun b => row (active o t) (sides o t) S x (suffix o t b)

private lemma output_eq {o : Fin k × Bool → Nat} {t : Nat} {S T : Finset G}
    {x y : Fin k → G} (h : output o t S x = output o t T y) :
    row (active o t) (sides o t) S x = row (active o t) (sides o t) T y := by
  funext z
  obtain ⟨b, rfl⟩ := suffix_surj o t z
  exact congrFun h b

private lemma residual_mem_iff {o : Fin k × Bool → Nat} {t : Nat} {f : Word G k → Bool} :
    f ∈ residuals G o t ↔ ∃ a, output o t (survivors (done o t) a) (letter o t a) = f := by
  simp only [residuals, mem_image, mem_univ, true_and]
  have hy (a : Word G k) :
      residual o t a = output o t (survivors (done o t) a) (letter o t a) :=
    funext (residual_row o t a)
  simp only [hy]

private lemma card_cover {X Y : Type} [DecidableEq X] [DecidableEq Y] {R : Finset Y}
    (C : Finset X) (f : X → Y) (h : ∀ y ∈ R, ∃ x ∈ C, f x = y) :
    R.card ≤ C.card :=
  (card_le_card (fun y hy => mem_image.mpr (h y hy))).trans card_image_le

private lemma card_embed {X Y : Type} [DecidableEq X] [DecidableEq Y] {R : Finset Y}
    (C : Finset X) (f : X → Y) (h : ∀ x ∈ C, f x ∈ R) (hi : Set.InjOn f C) :
    C.card ≤ R.card := by
  rw [← card_image_iff.mpr hi]
  exact card_le_card (by rintro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact h x hx)

private lemma card_compl (S : Finset G) : ((univ : Finset G) \ S).card = Fintype.card G - S.card := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ]

private lemma compl_compl (S : Finset G) : (univ : Finset G) \ (univ \ S) = S := by
  ext g
  simp

private lemma card_omissions (E : Finset G) :
    (E.powerset.erase ∅).card = 2 ^ E.card - 1 := by
  rw [card_erase_of_mem (by simp), card_powerset]

private def proper (G : Type) [Fintype G] : Finset (Finset G) :=
  ((univ : Finset G).powerset.erase ∅).erase univ

private lemma mem_proper {S : Finset G} : S ∈ proper G ↔ S.Nonempty ∧ S ≠ univ := by
  simp [proper, ne_comm, and_comm, Finset.nonempty_iff_ne_empty]

private lemma card_proper (hq : 2 ≤ Fintype.card G) : (proper G).card = 2 ^ Fintype.card G - 2 := by
  have hn : (univ : Finset G) ≠ ∅ := by
    intro h
    have := congrArg Finset.card h
    simp at this
  unfold proper
  rw [card_erase_of_mem (by simp [hn]), card_omissions, card_univ]
  omega

private lemma cap_base (q : Nat) (hq : 2 ≤ q) : 2 ^ q ≤ q * (2 ^ q - 2) := by
  have hp : 4 ≤ 2 ^ q := Nat.pow_le_pow_right (n := 2) (by decide) hq
  have hm := Nat.mul_le_mul_right (2 ^ q - 2) hq
  omega


private lemma different_value (hq : 2 ≤ Fintype.card G) (g : G) : ∃ h : G, h ≠ g := by
  have hc : 0 < ((univ : Finset G).erase g).card := by simp; omega
  obtain ⟨h, hh⟩ := card_pos.mp hc
  exact ⟨h, (mem_erase.mp hh).1⟩

private lemma avoid_match {F : Finset (Fin k)} {T : Finset G} (ban : Fin k → G)
    (hc : T.card ≤ F.card) (hs : ∀ g ∈ T, ∃ i ∈ F, ban i ≠ g) :
    ∃ f : T → Fin k, Function.Injective f ∧ ∀ g, f g ∈ F ∧ ban (f g) ≠ g.val := by
  let choices (g : T) := F.filter fun i => ban i ≠ g.val
  suffices H : ∀ E : Finset T, E.card ≤ (E.biUnion choices).card by
    obtain ⟨f, hfi, hfm⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp H
    exact ⟨f, hfi, fun g => mem_filter.mp (hfm g)⟩
  intro E
  by_cases he : E.card ≤ 1
  · by_cases h0 : E = ∅
    · simp [h0]
    obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.mpr h0
    obtain ⟨i, hi, hne⟩ := hs g.val g.property
    have hp : 0 < (E.biUnion choices).card := card_pos.mpr
      ⟨i, mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨hi, hne⟩⟩⟩
    omega
  · have hsub : F ⊆ E.biUnion choices := by
      intro i hi
      obtain ⟨g, hg, h, hh, hne⟩ := one_lt_card.mp (by omega : 1 < E.card)
      by_cases hgi : ban i = g.val
      · refine mem_biUnion.mpr ⟨h, hh, mem_filter.mpr ⟨hi, ?_⟩⟩
        exact fun heq => hne (Subtype.ext (hgi.symm.trans heq))
      · exact mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨hi, hgi⟩⟩
    exact (E.card_le_univ.trans (by simpa using hc)).trans (card_le_card hsub)

private lemma row_distinguish (hq : 2 ≤ Fintype.card G) {A : Finset (Fin k)}
    (r : Fin k → Bool) {S T : Finset G} {x y : Fin k → G}
    {g : G} (hg : g ∈ S) (hc : T.card ≤ A.card)
    {j : Fin k} (hj : j ∈ A) (he : x j = y j)
    (hd : g ∉ T ∨ ∃ i ∈ A, x i ≠ y i) : row A r S x ≠ row A r T y := by
  choose w hw using fun i => (twist_z (r i) (x i)).2 g
  let ban := fun i => twist (r i) (y i) (w i)
  have hb : ban j = g := by simp [ban, ← he, hw]
  have compat (i : Fin k) (z : G) :
      twist (r i) (x i) z = g ↔ twist (r i) (y i) z = ban i := by
    rw [← hw i]
    exact ⟨fun h => congrArg _ ((twist_z (r i) (x i)).1 h),
      fun h => congrArg _ ((twist_z (r i) (y i)).1 h)⟩
  have finish (v : Fin k → G) (ha : ∀ i ∈ A, v i ≠ ban i)
      (ht : ∀ h ∈ T, ∃ i ∈ A, v i = h) : row A r S x ≠ row A r T y := by
    choose z hz using fun i => (twist_z (r i) (y i)).2 (v i)
    have htrue : row A r S x z = true := row_true.mpr ⟨g, hg, fun i hi h =>
      ha i hi ((hz i).symm.trans ((compat i (z i)).mp h))⟩
    have hfalse : row A r T y z ≠ true := by
      intro h
      obtain ⟨u, hu, hkeep⟩ := row_true.mp h
      obtain ⟨i, hi, hvi⟩ := ht u hu
      exact hkeep i hi ((hz i).trans hvi)
    exact fun h => hfalse ((congrFun h z).symm.trans htrue)
  choose spare hspare using fun i => different_value hq (ban i)
  have fill {F : Finset (Fin k)} {U : Finset G} (hca : U.card ≤ F.card)
      (hja : j ∈ F) (hgu : g ∉ U) :
      ∃ v : Fin k → G, (∀ i, v i ≠ ban i) ∧ ∀ h ∈ U, ∃ i ∈ F, v i = h := by
    obtain ⟨f, hfi, hfm⟩ := avoid_match ban hca
      (fun u hu => ⟨j, hja, by rw [hb]; exact fun e => hgu (e ▸ hu)⟩)
    let v : Fin k → G := fun i =>
      if h : ∃ u : U, f u = i then h.choose.val else spare i
    refine ⟨v, ?_, ?_⟩
    · intro i
      by_cases h : ∃ u : U, f u = i
      · simpa only [v, dif_pos h, h.choose_spec] using (hfm h.choose).2.symm
      · simpa only [v, dif_neg h] using hspare i
    · intro u hu
      let Uu : U := ⟨u, hu⟩
      have hh : ∃ a : U, f a = f Uu := ⟨Uu, rfl⟩
      have hx : hh.choose = Uu := hfi hh.choose_spec
      exact ⟨f Uu, (hfm Uu).1, by rw [show v (f Uu) = hh.choose.val from dif_pos hh, hx]⟩
  by_cases hgt : g ∈ T
  · obtain ⟨i, hi, hxy⟩ := hd.resolve_left (not_not_intro hgt)
    have hij : i ≠ j := fun h => hxy (h ▸ he)
    have hban : g ≠ ban i := by
      intro h
      apply hxy
      exact twist_x (r i) (w i) ((hw i).trans h)
    have hca : (T.erase g).card ≤ (A.erase i).card := by
      rw [card_erase_of_mem hgt, card_erase_of_mem hi]
      omega
    obtain ⟨v, hv, hh⟩ := fill hca (mem_erase.mpr ⟨Ne.symm hij, hj⟩) (by simp)
    apply finish (Function.update v i g)
    · intro l _
      by_cases hl : l = i
      · subst l; simpa using hban
      · simpa [Function.update_of_ne hl] using hv l
    · intro h ht
      by_cases heq : h = g
      · exact ⟨i, hi, by simp [heq]⟩
      · obtain ⟨l, hl, hvl⟩ := hh h (mem_erase.mpr ⟨heq, ht⟩)
        exact ⟨l, (mem_erase.mp hl).2, by simpa [Function.update_of_ne (mem_erase.mp hl).1]⟩
  · obtain ⟨v, hv, hkill⟩ := fill hc hj hgt
    exact finish v (fun i _ => hv i) hkill

private lemma row_identify (hq : 2 ≤ Fintype.card G) {A : Finset (Fin k)}
    (r : Fin k → Bool) {S T : Finset G} {x y : Fin k → G}
    (hs : S.Nonempty) (ht : T.Nonempty) (hcs : S.card ≤ A.card) (hct : T.card ≤ A.card)
    {j : Fin k} (hj : j ∈ A) (he : x j = y j)
    (hf : ∀ i, i ∉ A → x i = y i)
    (h : row A r S x = row A r T y) : S = T ∧ x = y := by
  have hor : S ⊆ T := by
    intro g hg
    by_contra hn
    exact row_distinguish hq r hg hct hj he (Or.inl hn) h
  have hol : T ⊆ S := by
    intro g hg
    by_contra hn
    exact row_distinguish hq r hg hcs hj he.symm (Or.inl hn) h.symm
  refine ⟨Subset.antisymm hor hol, funext fun i => ?_⟩
  by_cases hi : i ∈ A
  · by_contra hn
    obtain ⟨g, hg⟩ := hs
    exact row_distinguish hq r hg hct hj he (Or.inr ⟨i, hi, hn⟩) h
  · exact hf i hi

private def legal (o : Fin k × Bool → Nat) : Prop :=
  Function.Injective o ∧ ∀ p, o p < 2*k

private def paired (p : Fin k × Bool) : Nat := 2*p.1.val + if p.2 then 1 else 0

private lemma paired_legal : legal (paired (k := k)) := by
  constructor
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    have he : i.val = j.val := by cases b <;> cases c <;> simp [paired] at h <;> omega
    have hij := Fin.ext he
    subst j
    cases b <;> cases c <;> simp [paired] at h ⊢
  · rintro ⟨i,b⟩
    have hi := i.isLt
    cases b <;> simp [paired] <;> omega

private lemma paired_half (t : Nat) : (half (paired (k := k)) t).card ≤ 1 := by
  apply card_le_one.mpr
  have hpoint (i : Fin k) (hi : i ∈ half paired t) : 2*i.val+1=t := by
    have h := mem_half.mp hi
    simp only [readBit, paired, Prod.fst, Prod.snd, Bool.false_eq_true, if_false, Nat.add_zero,
      if_true] at h
    by_cases hl : 2*i.val < t <;> by_cases hr : 2*i.val+1 < t <;> simp [hl, hr] at h <;> omega
  exact fun i hi j hj => Fin.ext (by have := hpoint i hi; have := hpoint j hj; omega)

private lemma read_count {o : Fin k × Bool → Nat} (ho : legal o) {t : Nat} (ht : t ≤ 2*k) :
    2*(done o t).card + (half o t).card = t := by
  let R := (univ : Finset (Fin k × Bool)).filter fun p => o p < t
  have huniv : (univ : Finset (Fin k × Bool)).image o = range (2*k) := by
    apply eq_of_subset_of_card_le
    · rintro _ hy
      obtain ⟨p, _, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (ho.2 p)
    · rw [card_image_of_injective _ ho.1]
      simp [Nat.mul_comm]
  have hR : R.image o = range t := by
    ext n
    constructor
    · intro hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (mem_filter.mp hp).2
    · intro hn
      have hn' : n ∈ range (2*k) := mem_range.mpr ((mem_range.mp hn).trans_le ht)
      rw [← huniv] at hn'
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn'
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, mem_range.mp hn⟩, rfl⟩
  have hcard : R.card = t := by
    simpa [card_image_of_injective _ ho.1] using congrArg Finset.card hR
  let f (i : Fin k) : Fin k × Bool := (i, readBit o t i true)
  have hfi : Function.Injective f := fun i j h => congrArg Prod.fst h
  have hparts : R = (done o t ×ˢ (univ : Finset Bool)) ∪ (half o t).image f := by
    ext ⟨i,b⟩
    have hm : (i,b) ∈ R ↔ readBit o t i b = true := by simp [R, readBit]
    rw [hm, mem_union, mem_product, mem_done, mem_image]
    have hmem : (∃ a ∈ half o t, f a = (i,b)) ↔
        (readBit o t i false ≠ readBit o t i true) ∧ readBit o t i true = b := by
      constructor
      · rintro ⟨a, ha, he⟩
        obtain rfl : a = i := congrArg Prod.fst he
        exact ⟨mem_half.mp ha, congrArg Prod.snd he⟩
      · exact fun ⟨hh, he⟩ => ⟨i, mem_half.mpr hh, by simp [f, he]⟩
    rw [hmem]
    cases b <;> cases hl : readBit o t i false <;> cases hr : readBit o t i true <;> simp
  have hd : Disjoint (done o t ×ˢ (univ : Finset Bool)) ((half o t).image f) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
    exact (mem_active.mp (half_active hi)) (mem_product.mp hp).1
  rw [hparts, card_union_of_disjoint hd, card_product, card_image_of_injective _ hfi] at hcard
  simpa [Nat.mul_comm] using hcard


private def place {G : Type} [One G] (j : Fin k) (u : G) (i : Fin k) : G :=
  if i = j then u else 1

private lemma letter_single {o : Fin k × Bool → Nat} {t : Nat} {j : Fin k}
    (hj : half o t = {j}) (a : Word G k) :
    letter o t a = place j (letter o t a j) := by
  funext i
  by_cases hi : i = j
  · simp [place, hi]
  · simp [place, letter, hj, hi]

private lemma survivors_proper {D : Finset (Fin k)} (hD : D.Nonempty) (a : Word G k) :
    survivors D a ≠ univ := by
  obtain ⟨i, hi⟩ := hD
  intro h
  have hm : diff a i ∈ survivors D a := by rw [h]; exact mem_univ _
  exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨i, hi, rfl⟩)

private lemma small_constant (o : Fin k × Bool → Nat) (t : Nat) (hk : k < Fintype.card G) :
    (residuals G o t).card = 1 := by
  have hout (a : Word G k) :
      output o t (survivors (done o t) a) (letter o t a) = fun _ => true := by
    funext b
    apply row_large
    have hD : (done o t).card ≤ k := card_finset_fin_le _
    have hI : ((done o t).image (diff a)).card ≤ (done o t).card := card_image_le
    rw [card_active, survivors, card_compl]
    omega
  have he : residuals G o t = {fun _ => true} := by
    ext f
    rw [residual_mem_iff, mem_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ha.symm.trans (hout a)
    · intro hf
      exact ⟨fun _ => 1, (hout _).trans hf.symm⟩
  rw [he, card_singleton]

private lemma paired_bound (hq : 2 ≤ Fintype.card G) (t : Nat) :
    let q := Fintype.card G
    let cap := q * (2 ^ q - 2) + 1
    (residuals G (paired (k := k)) t).card ≤ cap ∧
      (k < max (q + 2) (2*q - 1) → (residuals G (paired (k := k)) t).card < cap) := by
  dsimp only
  let q := Fintype.card G
  let o := paired (k := k)
  let R := residuals G o t
  let D := done o t
  let A := active o t
  let C := proper G
  change R.card ≤ q * (2 ^ q - 2) + 1 ∧
    (k < max (q + 2) (2*q - 1) → R.card < q * (2 ^ q - 2) + 1)
  have hq' : 2 ≤ q := hq
  have hC : C.card = 2 ^ q - 2 := card_proper hq
  have hbase : 2 ^ q ≤ q * (2 ^ q - 2) := cap_base q hq
  have hp : 4 ≤ 2 ^ q := Nat.pow_le_pow_right (n := 2) (by decide) hq
  have hqcap : q ≤ q * (2 ^ q - 2) := by
    simpa using Nat.mul_le_mul_left q (show 1 ≤ 2 ^ q - 2 by omega)
  by_cases hH : (half o t).Nonempty
  · obtain ⟨j, hj⟩ := hH
    have hsingle : half o t = {j} := by
      apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) ?_).symm
      simpa using paired_half (k := k) t
    let mapKey (p : Finset G × G) : Word G k → Bool := output o t p.1 (place j p.2)
    have expressed (f : Word G k → Bool) (hf : f ∈ R) :
        ∃ a : Word G k, mapKey (survivors D a, letter o t a j) = f := by
      obtain ⟨a, ha⟩ := residual_mem_iff.mp hf
      exact ⟨a, by simpa only [mapKey, ← letter_single hsingle a] using ha⟩
    by_cases hD : D.Nonempty
    · let keys := C ×ˢ (univ : Finset G)
      have hkeys : keys.card = q * (2 ^ q - 2) := by
        simp [keys, hC, q, Nat.mul_comm]
      have hmap {a : Word G k} (hn : (survivors D a).Nonempty) :
          (survivors D a, letter o t a j) ∈ keys :=
        mem_product.mpr ⟨mem_proper.mpr ⟨hn, survivors_proper hD a⟩, mem_univ _⟩
      have general : R.card ≤ q * (2 ^ q - 2) + 1 := by
        apply (card_le_card (t := insert (fun _ => false) (keys.image mapKey)) ?_).trans
          ((card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans_eq
            (congrArg (· + 1) hkeys)))
        intro f hf
        obtain ⟨a, rfl⟩ := expressed f hf
        by_cases hn : (survivors D a).Nonempty
        · exact mem_insert_of_mem (mem_image.mpr ⟨_, hmap hn, rfl⟩)
        · have h0 : survivors D a = ∅ := by simpa using hn
          exact mem_insert.mpr (Or.inl (by funext b; simp [mapKey, output, h0, row_empty]))
      refine ⟨general, fun hk => ?_⟩
      by_cases hdq : D.card < q
      · rw [← hkeys]
        apply Nat.lt_succ_of_le
        apply card_cover keys mapKey
        intro f hf
        obtain ⟨a, ha⟩ := expressed f hf
        have hc : ((D.image (diff a))).card ≤ D.card := card_image_le
        have hs : 0 < (survivors D a).card := by rw [survivors, card_compl]; omega
        exact ⟨_, hmap (card_pos.mp hs), ha⟩
      by_cases hm : A.card < q - 1
      · let Csmall := C.filter fun S => S.card ≤ A.card
        let few := Csmall ×ˢ (univ : Finset G)
        let S₀ := (univ : Finset G).erase 1
        have hS : S₀.card = q - 1 := by simp [S₀, q]
        have hS₀ : S₀ ∈ C := mem_proper.mpr ⟨card_pos.mp (by omega), by
          intro he
          have he' : S₀.card = q := by simp [he, q]
          omega⟩
        have hcsmall : Csmall.card + 1 ≤ C.card := by
          have hsub : Csmall ⊆ C.erase S₀ := by
            intro S hs
            obtain ⟨hsC, hsc⟩ := mem_filter.mp hs
            exact mem_erase.mpr ⟨fun he => by subst S; omega, hsC⟩
          have hh := card_le_card hsub
          rw [card_erase_of_mem hS₀] at hh
          have hpos := card_pos.mpr ⟨S₀, hS₀⟩
          omega
        have hsmall : few.card + 2 ≤ q * (2 ^ q - 2) := by
          have hmul := Nat.mul_le_mul_right q hcsmall
          rw [Nat.add_mul, Nat.one_mul, hC, Nat.mul_comm (2 ^ q - 2) q] at hmul
          have hfew : few.card = Csmall.card * q := by simp [few, q]
          rw [hfew]
          omega
        apply Nat.lt_succ_of_le
        refine (card_le_card (t := insert (fun _ => false) (insert (fun _ => true)
          (few.image mapKey))) ?_).trans ?_
        · intro f hf
          obtain ⟨a, rfl⟩ := expressed f hf
          by_cases hn : (survivors D a).Nonempty
          · by_cases hc : (survivors D a).card ≤ A.card
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
                ⟨_, mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (hmap hn)).1, hc⟩,
                  mem_univ _⟩, rfl⟩))
            · apply mem_insert_of_mem
              exact mem_insert.mpr (Or.inl (funext fun b => row_large _ _ _ (Nat.lt_of_not_ge hc)))
          · have h0 : survivors D a = ∅ := by simpa using hn
            exact mem_insert.mpr (Or.inl (by funext b; simp [mapKey, output, h0, row_empty]))
        · have h1 : (insert (fun _ : Word G k => true) (few.image mapKey)).card ≤ few.card + 1 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
          exact (card_insert_le _ _).trans ((Nat.add_le_add_right h1 1).trans hsmall)
      · have hcA : A.card = k - D.card := card_active o t
        have hlt : k < q + 2 ∨ k < 2*q - 1 := by simpa only [lt_max_iff] using hk
        have htwo : q = 2 := by omega
        have ha1 : A.card = 1 := by omega
        have hjA : j ∈ A := half_active hj
        have haS : A = {j} := by
          apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hjA) _).symm
          simp [ha1]
        let single (z : G) : Word G k → Bool := fun b => decide (suffix o t b j ≠ z)
        have hbound : R.card ≤ q + 1 := by
          refine (card_le_card (t := insert (fun _ => false) (univ.image single)) ?_).trans
            ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans_eq card_univ) 1))
          intro f hf
          obtain ⟨a, rfl⟩ := expressed f hf
          by_cases hn : (survivors D a).Nonempty
          · obtain ⟨g, hg⟩ := hn
            have hSlt : (survivors D a).card < q :=
              card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, survivors_proper hD a⟩)
            have hs : survivors D a = {g} := by
              apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hg) ?_).symm
              simp only [card_singleton]
              omega
            obtain ⟨z, hz⟩ := (twist_z (sides o t j) (letter o t a j)).2 g
            apply mem_insert_of_mem
            refine mem_image.mpr ⟨z, mem_univ _, funext fun b => ?_⟩
            have he : suffix o t b j ≠ z ↔
                twist (sides o t j) (letter o t a j) (suffix o t b j) ≠ g := by
              rw [← hz]
              exact ⟨fun h e => h ((twist_z _ _).1 e), fun h e => h (congrArg _ e)⟩
            apply decide_eq_decide.mpr
            simpa only [mapKey, output, hs, show active o t = {j} from haS, mem_singleton,
              exists_eq_left, forall_eq, place, if_true] using he
          · have h0 : survivors D a = ∅ := by simpa using hn
            exact mem_insert.mpr (Or.inl (by funext b; simp [mapKey, output, h0, row_empty]))
        have hh : q * (2 ^ q - 2) + 1 = 5 := by simp [htwo]
        omega
    · have h0 : D = ∅ := by simpa using hD
      have hh : R.card ≤ q := by
        apply card_cover (univ : Finset G) (fun u => mapKey (univ,u))
        intro f hf
        obtain ⟨a, ha⟩ := expressed f hf
        exact ⟨letter o t a j, mem_univ _, by simpa [h0, survivors] using ha⟩
      omega
  · have h0 : half o t = ∅ := by simpa using hH
    have hletter (a : Word G k) : letter o t a = fun _ => 1 :=
      funext fun i => by simp [letter, h0]
    have hh : R.card ≤ 2 ^ q := by
      rw [← Fintype.card_finset, ← card_univ]
      apply card_cover (univ : Finset (Finset G)) (fun S => output o t S (fun _ => 1))
      intro f hf
      obtain ⟨a, ha⟩ := residual_mem_iff.mp hf
      exact ⟨survivors D a, mem_univ _, by rwa [hletter] at ha⟩
    omega


private def extendLetter (B : Finset (Fin k)) (u : B → G) (i : Fin k) : G :=
  if hi : i ∈ B then u ⟨i, hi⟩ else 1

private lemma family_bound (hq : 2 ≤ Fintype.card G)
    (o : Fin k × Bool → Nat) (t : Nat) (F : Finset (Finset G)) (B : Finset (Fin k))
    (hB : B ⊆ half o t) {j : Fin k} (hj : j ∈ active o t) (hnj : j ∉ B)
    (hF : ∀ T ∈ F, T.card ≤ (done o t).card ∧ (T.Nonempty ∨ done o t = ∅) ∧
      ((univ : Finset G) \ T).Nonempty ∧ ((univ : Finset G) \ T).card ≤ (active o t).card) :
    F.card * Fintype.card G ^ B.card ≤ ((residuals G o t).erase (fun _ => false)).card := by
  let keys := F ×ˢ (univ : Finset (B → G))
  let mapKey (p : Finset G × (B → G)) : Word G k → Bool :=
    output o t (univ \ p.1) (extendLetter B p.2)
  have hcard : keys.card = F.card * Fintype.card G ^ B.card := by
    rw [show keys = F ×ˢ _ from rfl, card_product, card_univ, Fintype.card_pi]
    simp
  rw [← hcard]
  apply card_embed keys mapKey
  · intro p hp
    obtain ⟨hd, he, hs, _⟩ := hF p.1 (mem_product.mp hp).1
    apply mem_erase.mpr
    constructor
    · obtain ⟨z, hz⟩ := row_satisfiable hq (sides o t) (extendLetter B p.2) hs
      obtain ⟨b, rfl⟩ := suffix_surj o t z
      intro hh
      have hfalse := congrFun hh b
      change row (active o t) (sides o t) (univ \ p.1) (extendLetter B p.2)
        (suffix o t b) = false at hfalse
      rw [hz] at hfalse
      contradiction
    · apply realize o t p.1 (extendLetter B p.2) hd he
      intro i hi
      exact dif_neg (fun h => hi (hB h))
  · intro p hp p' hp' he
    obtain ⟨_, _, hs, hcs⟩ := hF p.1 (mem_product.mp hp).1
    obtain ⟨_, _, ht, hct⟩ := hF p'.1 (mem_product.mp hp').1
    have hsame : extendLetter B p.2 j = extendLetter B p'.2 j := by simp [extendLetter, hnj]
    have houtside (i : Fin k) (hi : i ∉ active o t) :
        extendLetter B p.2 i = extendLetter B p'.2 i := by
      have hn : i ∉ B := fun h => hi (half_active (hB h))
      simp [extendLetter, hn]
    obtain ⟨hT, hx⟩ := row_identify hq (sides o t) hs ht hcs hct hj hsame houtside (output_eq he)
    apply Prod.ext
    · simpa only [compl_compl] using congrArg (fun T : Finset G => univ \ T) hT
    · funext i
      simpa [extendLetter, i.property] using congrFun hx i.val

private lemma pow_grow (q d n : Nat) (hq : 2 ≤ q) (hd : 1 ≤ d) :
    2 ^ (d+n) - 1 ≤ (q*q)^n * (2^d-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 2 ≤ 2 ^ (d+n) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ d+n by omega)
    have he : 2 ^ (d+(n+1)) = 2 ^ (d+n) * 2 := by rw [← Nat.add_assoc, pow_succ]
    have hh : 2 ^ (d+(n+1)) - 1 ≤ 3 * (2 ^ (d+n) - 1) := by rw [he]; omega
    have hqq : 3 ≤ q*q := (by decide : 3 ≤ 2*2).trans (Nat.mul_le_mul hq hq)
    calc
      _ ≤ 3 * (2 ^ (d+n) - 1) := hh
      _ ≤ (q*q) * ((q*q)^n * (2^d-1)) := Nat.mul_le_mul hqq ih
      _ = _ := by simp only [pow_succ', Nat.mul_assoc]

private lemma many_keys (q d a : Nat) (hq : 3 ≤ q) (hd : 1 ≤ d) (ha : 1 ≤ a)
    (hs : d+a=q) : q*(2^q-2)+1 ≤ (2^d-1)*q^(2*a) := by
  obtain ⟨n, hn⟩ : ∃ n, a = n+1 := ⟨a-1, by omega⟩
  have he : d+n = q-1 := by omega
  have h := pow_grow q d n (by omega) hd
  rw [he] at h
  have hh := Nat.mul_le_mul_left (q*q) h
  have hpow : (q*q) * ((q*q)^n * (2^d-1)) = (2^d-1)*q^(2*a) := by
    rw [← Nat.mul_assoc, ← pow_succ', hn, pow_mul, pow_two, Nat.mul_comm]
  rw [hpow] at hh
  have hp : 1 ≤ 2^(q-1)-1 := by
    have h1 : 2 ≤ 2^(q-1) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ q-1 by omega)
    omega
  have htwo : 2^q-2 = 2*(2^(q-1)-1) := by
    conv_lhs => rw [show q = (q-1)+1 by omega, pow_succ']
    omega
  have hr : q*2 < q*q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have ht := Nat.mul_lt_mul_of_pos_right hr (show 0 < 2^(q-1)-1 by omega)
  rw [Nat.mul_assoc, ← htwo] at ht
  omega

private lemma cap_power (q : Nat) (hq : 2 ≤ q) :
    q*(2^q-2)+1 ≤ q^(2*q) := by
  have hp : 4 ≤ 2^q := Nat.pow_le_pow_right (n := 2) (by decide) hq
  have ha : q*(2^q - 2)+q*2 = q*2^q := by
    rw [← Nat.mul_add, show 2^q-2+2 = 2^q by omega]
  have hq2 : 1 ≤ q*2 := by omega
  calc
    _ ≤ q*2^q := by omega
    _ ≤ q*q^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq q)
    _ = q^(q+1) := (pow_succ' _ _).symm
    _ ≤ q^(2*q) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma lower (hq : 2 ≤ Fintype.card G) (o : Fin k × Bool → Nat) (ho : legal o)
    (hk : max (Fintype.card G + 2) (2*Fintype.card G - 1) ≤ k) :
    ∃ t ≤ 2*k, Fintype.card G * (2 ^ Fintype.card G - 2) + 1 ≤ (residuals G o t).card := by
  let q := Fintype.card G
  have hq' : 2 ≤ q := hq
  have hka : q+2 ≤ k := (le_max_left _ _).trans hk
  have hkb : 2*q-1 ≤ k := (le_max_right _ _).trans hk
  let t := 2*q+1
  have ht : t ≤ 2*k := by dsimp [t]; omega
  refine ⟨t, ht, ?_⟩
  let D := done o t
  let H := half o t
  let A := active o t
  let R := residuals G o t
  have hcount : 2*D.card+H.card = 2*q+1 := read_count ho ht
  have hA : A.card = k-D.card := card_active o t
  have hdq : D.card ≤ q := by omega
  have hH : H.Nonempty := card_pos.mp (by omega)
  change q*(2^q-2)+1 ≤ R.card
  by_cases he : D.card = q
  · have hH1 : H.card = 1 := by omega
    have hnot : ¬ A ⊆ H := fun hn => by have := card_le_card hn; omega
    obtain ⟨j, hj, hnj⟩ := Finset.not_subset.mp hnot
    have hcap := family_bound hq o t (proper G) H (subset_refl _) hj hnj (by
      intro T hT
      obtain ⟨hn, hv⟩ := mem_proper.mp hT
      have hlt : T.card < q :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hv⟩)
      rw [show ((univ : Finset G) \ T).card = q - T.card from card_compl T]
      exact ⟨hlt.le.trans_eq he.symm, Or.inl hn, card_pos.mp (by rw [card_compl]; omega), by
        change q - T.card ≤ A.card
        have := card_pos.mpr hn
        omega⟩)
    rw [card_proper hq, hH1, pow_one, Nat.mul_comm (2^q-2) q] at hcap
    have hzero : (fun _ : Word G k => false) ∈ R := by
      have hf := realize o t (univ : Finset G) (fun _ => 1) (by rw [card_univ]; exact he.ge)
        (Or.inl (card_pos.mp (by simpa using (show 0 < q by omega)))) (by simp)
      simpa [sdiff_self, row_empty] using hf
    rw [card_erase_of_mem hzero] at hcap
    have hpos := card_pos.mpr ⟨_, hzero⟩
    omega
  · obtain ⟨j, hj⟩ := hH
    let B := H.erase j
    let a := q-D.card
    have had : a + D.card = q := by dsimp [a]; omega
    have ha : 1 ≤ a := by dsimp [a]; omega
    have hB : B.card = 2*a := by
      rw [card_erase_of_mem hj]
      omega
    have hBn : j ∉ B := by simp [B]
    have hBa : B ⊆ H := erase_subset _ _
    have hjA : j ∈ A := half_active hj
    have hqc : q ≤ A.card := by omega
    have count (F : Finset (Finset G))
        (hc : ∀ T ∈ F, T.card ≤ D.card ∧ (T.Nonempty ∨ D = ∅)) :
        F.card * q^(2*a) ≤ R.card := by
      have hb := family_bound hq o t F B hBa hjA hBn (by
        intro T hT
        obtain ⟨hcd, hne⟩ := hc T hT
        exact ⟨hcd, hne, card_pos.mp (by rw [card_compl]; omega),
          (card_le_univ _).trans hqc⟩)
      rw [hB] at hb
      exact hb.trans (card_le_card (erase_subset _ _))
    by_cases hD : D.card = 0
    · have hh := count {∅} (by
        intro T hT
        have h0 : T = ∅ := mem_singleton.mp hT
        simp [h0, card_eq_zero.mp hD])
      rw [card_singleton, Nat.one_mul, show a=q by omega] at hh
      exact (cap_power q hq).trans hh
    · by_cases hq2 : q = 2
      · let F := (univ : Finset G).image fun g => ({g} : Finset G)
        have hD1 : D.card = 1 := by omega
        have ha1 : a = 1 := by omega
        have hh := count F (by
          intro T hT
          obtain ⟨g, _, rfl⟩ := mem_image.mp hT
          simp [hD1])
        have hF : F.card = q := by
          rw [card_image_of_injective _ (fun g h hg => singleton_inj.mp hg), card_univ]
        rw [hF, ha1, hq2] at hh
        rw [hq2]
        exact (by decide : 2*(2^2-2)+1 ≤ 2*2^(2*1)).trans hh
      · obtain ⟨E, _, hE⟩ := exists_subset_card_eq
          (s := (univ : Finset G)) (n := D.card) (by simpa using hdq)
        have hh := count (E.powerset.erase ∅) (by
          intro T hT
          obtain ⟨hne, hsub⟩ := mem_erase.mp hT
          exact ⟨(card_le_card (mem_powerset.mp hsub)).trans_eq hE,
            Or.inl (nonempty_iff_ne_empty.mpr hne)⟩)
        rw [card_omissions, hE] at hh
        exact (many_keys q D.card a (by omega) (by omega) ha (by omega)).trans hh

private def exactResidual (o : Fin k × Bool → Nat) (t : Nat) (a b : Word G k) : Bool :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let v := fun p => if o p < t then a p else b p
  decide (∃ g : G, ∀ i : Fin k, g * v (i,false) ≠ v (i,true))

private def exactRows (G : Type) [Group G] [Fintype G] (o : Fin k × Bool → Nat) (t : Nat) :
    Finset (Word G k → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (univ : Finset (Word G k)).image (exactResidual o t)

private lemma exactRows_eq (o : Fin k × Bool → Nat) (t : Nat) :
    exactRows G o t = residuals G o t := by
  have he (a : Word G k) : exactResidual o t a = residual o t a := by
    funext b
    unfold exactResidual residual
    dsimp only
    apply decide_eq_decide.mpr
    constructor <;> rintro ⟨g, hg⟩ <;> refine ⟨g, fun i => ?_⟩ <;>
      by_cases hl : o (i,false) < t <;> by_cases hr : o (i,true) < t <;>
      simpa only [if_pos, if_neg, hl, hr] using hg i
  have hx (f : Word G k → Bool) :
      f ∈ exactRows G o t ↔ ∃ a, exactResidual o t a = f := by
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    simp only [exactRows, mem_image, mem_univ, true_and]
  ext f
  rw [hx]
  simp only [residuals, mem_image, mem_univ, true_and, he]

private def exactPaired (p : Fin k × Bool) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  2*p.1.val + (if p.2 then 1 else 0)

private lemma exactPaired_eq : exactPaired (k := k) = paired := by
  funext p
  obtain ⟨i,b⟩ := p
  cases b <;> simp [exactPaired, paired]


end
end PEqualNP.Outside.L_lib_3272

theorem PEqualNP.Outside.L_lib_3272 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (G : Type) [Group G] [Fintype G] (k : Nat),
  let q := Fintype.card G
  let pos := (Fin k × Bool)
  let word := pos → G
  let legal := fun (o : pos → Nat) => Function.Injective o ∧ ∀ p, o p < 2*k
  let residual := fun (o : pos → Nat) (t : Nat) (a b : word) =>
    let v := fun p => if o p < t then a p else b p
    decide (∃ g : G, ∀ i : Fin k, g * v (i,false) ≠ v (i,true))
  let width := fun (o : pos → Nat) (t : Nat) =>
    ((Finset.univ : Finset word).image (residual o t)).card
  let paired := fun (p : pos) => 2*p.1.val + (if p.2 then 1 else 0)
  let cap := q*(2^q-2)+1
  2 ≤ q →
    (legal paired ∧ ∀ t ≤ 2*k, width paired t ≤ cap) ∧
    ((∃ o : pos → Nat, legal o ∧ ∀ t ≤ 2*k, width o t < cap) ↔
      k < max (q+2) (2*q-1)) ∧
    (k < q → ∀ (o : pos → Nat) (t : Nat), width o t = 1) := by
  intro G instG instF k
  dsimp only
  intro hq
  change (PEqualNP.Outside.L_lib_3272.legal (PEqualNP.Outside.L_lib_3272.exactPaired (k := k)) ∧
    ∀ t ≤ 2*k, (PEqualNP.Outside.L_lib_3272.exactRows G PEqualNP.Outside.L_lib_3272.exactPaired t).card ≤
      Fintype.card G * (2 ^ Fintype.card G - 2) + 1) ∧
    ((∃ o : Fin k × Bool → Nat, PEqualNP.Outside.L_lib_3272.legal o ∧
      ∀ t ≤ 2*k, (PEqualNP.Outside.L_lib_3272.exactRows G o t).card <
        Fintype.card G * (2 ^ Fintype.card G - 2) + 1) ↔
      k < max (Fintype.card G + 2) (2*Fintype.card G - 1)) ∧
    (k < Fintype.card G → ∀ (o : Fin k × Bool → Nat) (t : Nat),
      (PEqualNP.Outside.L_lib_3272.exactRows G o t).card = 1)
  simp only [PEqualNP.Outside.L_lib_3272.exactRows_eq, PEqualNP.Outside.L_lib_3272.exactPaired_eq]
  refine ⟨⟨PEqualNP.Outside.L_lib_3272.paired_legal, fun t _ =>
    (PEqualNP.Outside.L_lib_3272.paired_bound (k := k) hq t).1⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨o, ho, hw⟩
    by_contra hn
    obtain ⟨t, ht, hb⟩ := PEqualNP.Outside.L_lib_3272.lower hq o ho (Nat.le_of_not_gt hn)
    exact (Nat.not_le_of_lt (hw t ht)) hb
  · intro hk
    exact ⟨PEqualNP.Outside.L_lib_3272.paired, PEqualNP.Outside.L_lib_3272.paired_legal,
      fun t _ => (PEqualNP.Outside.L_lib_3272.paired_bound (k := k) hq t).2 hk⟩
  · exact fun hk o t => PEqualNP.Outside.L_lib_3272.small_constant o t hk
