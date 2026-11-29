import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1645

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private abbrev Name (k : Nat) := Fin k ⊕ Fin k
private abbrev Bank (k : Nat) := Finset (Name (k+1))
private abbrev ci {n h : Nat} (i : Fin n) : Fin (n+h) := i.castAdd h
private abbrev pi {n h : Nat} (e : Fin h) : Fin (n+h) := Fin.natAdd n e
private def liftName {k : Nat} : Name k ↪ Name (k+1) :=
  Function.Embedding.sumMap ⟨Fin.castSucc, Fin.castSucc_injective _⟩
    ⟨Fin.castSucc, Fin.castSucc_injective _⟩

private def left {k : Nat} (i : Fin k) : Name (k+1) := Sum.inl i.castSucc
private def right {k : Nat} (i : Fin k) : Name (k+1) := Sum.inr i.castSucc
private def pair {k : Nat} (i : Fin k) : Bank k := {left i, right i}
private def stock (n h : Nat) : Finset (Bank (n+h)) :=
  (Finset.univ.image fun i => {i}) ∪ (Finset.univ.image fun e : Fin h => pair (pi e))

private def pos {n h : Nat} (a b : Fin h → Fin n) : Finset (Fin (n+h+1) × Fin (n+h+1)) :=
  (Finset.univ.image fun i : Fin n => ((ci (h:=h) i).castSucc, (ci (h:=h) i).castSucc)) ∪
  (Finset.univ.image fun e : Fin h => ((pi (n:=n) e).castSucc, (ci (h:=h) (a e)).castSucc)) ∪
  (Finset.univ.image fun e : Fin h => ((ci (h:=h) (b e)).castSucc, (pi (n:=n) e).castSucc))

private def test {k : Nat} (P : Finset (Fin (k+1) × Fin (k+1))) :=
  P ∪ (Finset.univ.image fun i : Fin (k+1) => (i, Fin.last k)) ∪
    (Finset.univ.image fun j : Fin (k+1) => (Fin.last k, j))

private def seen {k : Nat} (S : Finset (Bank k)) (x : Name (k+1)) : Prop := ∃ B ∈ S, x ∈ B

private def fitSets {k : Nat} (P : Finset (Fin (k+1) × Fin (k+1))) (U V : Finset (Bank k)) :=
  ∀ e ∈ test P, (seen U (Sum.inl e.1) ∨ seen U (Sum.inr e.2)) ∧
    (seen V (Sum.inl e.1) ∨ seen V (Sum.inr e.2)) ↔ e ∈ P

private theorem parts {n h : Nat} (i : Fin (n+h)) :
    (∃ j : Fin n, i = ci j) ∨ ∃ e : Fin h, i = pi e := by
  by_cases hi : i.val < n
  · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
  · right
    refine ⟨⟨i.val - n, by omega⟩, Fin.ext ?_⟩
    change i.val = n + (i.val - n)
    omega

private theorem center_port {n h : Nat} (i : Fin n) (e : Fin h) : ci i ≠ pi e := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = n + e.val at hv
  omega

private theorem port_inj {n h : Nat} : Function.Injective (pi (n:=n) (h:=h)) := by
  intro i j he
  have hv := congrArg Fin.val he
  change n + i.val = n + j.val at hv
  exact Fin.ext (by omega)

private theorem no_last {k : Nat} (i : Fin k) : i.castSucc ≠ Fin.last k := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = k at hv
  omega

private theorem pos_not_last {n h : Nat} {a b : Fin h → Fin n} {e} (he : e ∈ pos a b) :
    e.1 ≠ Fin.last (n+h) ∧ e.2 ≠ Fin.last (n+h) := by
  simp only [pos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> exact ⟨no_last _, no_last _⟩

private theorem pos_ci {n h : Nat} (a b : Fin h → Fin n) (i : Fin n) :
    ((ci (h:=h) i).castSucc, (ci (h:=h) i).castSucc) ∈ pos a b := by
  simp only [pos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl ⟨i, rfl⟩)

private theorem pos_a {n h : Nat} (a b : Fin h → Fin n) (e : Fin h) :
    ((pi (n:=n) e).castSucc, (ci (h:=h) (a e)).castSucc) ∈ pos a b := by
  simp only [pos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨e, rfl⟩)

private theorem pos_b {n h : Nat} (a b : Fin h → Fin n) (e : Fin h) :
    ((ci (h:=h) (b e)).castSucc, (pi (n:=n) e).castSucc) ∈ pos a b := by
  simp only [pos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨e, rfl⟩

private theorem pos_test {k : Nat} {P : Finset (Fin (k+1) × Fin (k+1))} {e} (he : e ∈ P) :
    e ∈ test P := Finset.mem_union_left _ (Finset.mem_union_left _ he)

private theorem same_name_impossible {n h : Nat} {a b : Fin h → Fin n} {U V} (hf : fitSets (pos a b) U V)
    (x : Name (n+h+1)) : ¬ (seen U x ∧ seen V x) := by
  rintro ⟨hu, hv⟩
  cases x with
  | inl i =>
    have hd : (i, Fin.last (n+h)) ∈ test (pos a b) :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    exact (pos_not_last ((hf _ hd).mp ⟨Or.inl hu, Or.inl hv⟩)).2 rfl
  | inr j =>
    have hd : (Fin.last (n+h), j) ∈ test (pos a b) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    exact (pos_not_last ((hf _ hd).mp ⟨Or.inr hu, Or.inr hv⟩)).1 rfl

private theorem endpoints {n h : Nat} {a b : Fin h → Fin n} {U V} (hf : fitSets (pos a b) U V)
    {i j} (he : (i,j) ∈ pos a b) :
    (seen U (Sum.inl i) ∧ seen V (Sum.inr j)) ∨ (seen V (Sum.inl i) ∧ seen U (Sum.inr j)) := by
  obtain ⟨hu, hv⟩ := (hf _ (pos_test he)).mpr he
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (same_name_impossible hf _ ⟨hu, hv⟩).elim
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hv, hu⟩
  · exact (same_name_impossible hf _ ⟨hu, hv⟩).elim

private def paint {n h : Nat} (a b : Fin h → Fin n) (cut : Fin n → Bool) : Name (n+h) → Bool
  | Sum.inl i => if hi : i.val < n then cut ⟨i.val, hi⟩ else cut (a ⟨i.val-n, by omega⟩)
  | Sum.inr i => if hi : i.val < n then !cut ⟨i.val, hi⟩ else !cut (b ⟨i.val-n, by omega⟩)

@[local simp] private theorem paint_lci {n h : Nat} (a b : Fin h → Fin n) (cut) (i : Fin n) :
    paint a b cut (Sum.inl (ci (h:=h) i)) = cut i := by simp [paint]
@[local simp] private theorem paint_rci {n h : Nat} (a b : Fin h → Fin n) (cut) (i : Fin n) :
    paint a b cut (Sum.inr (ci (h:=h) i)) = !cut i := by simp [paint]
@[local simp] private theorem paint_lpi {n h : Nat} (a b : Fin h → Fin n) (cut) (i : Fin h) :
    paint a b cut (Sum.inl (pi (n:=n) i)) = cut (a i) := by simp [paint, Fin.val_natAdd]
@[local simp] private theorem paint_rpi {n h : Nat} (a b : Fin h → Fin n) (cut) (i : Fin h) :
    paint a b cut (Sum.inr (pi (n:=n) i)) = !cut (b i) := by simp [paint, Fin.val_natAdd]

private def crossing {n h : Nat} (a b : Fin h → Fin n) (cut : Fin n → Bool) : Finset (Fin h) :=
  Finset.univ.filter fun e => cut (a e) ≠ cut (b e)

private def skipNames {n h : Nat} (a b : Fin h → Fin n) (cut : Fin n → Bool) : Finset (Name (n+h)) :=
  (crossing a b cut).image fun e => Sum.inr (pi e)

private def reps {n h : Nat} (a b : Fin h → Fin n) (cut : Fin n → Bool) : Finset (Name (n+h)) :=
  Finset.univ \ skipNames a b cut

private theorem reps_card {n h : Nat} (a b : Fin h → Fin n) (cut) :
    (reps a b cut).card + (crossing a b cut).card = 2*(n+h) := by
  have hcard : (skipNames a b cut).card = (crossing a b cut).card :=
    Finset.card_image_of_injective _ (Sum.inr_injective.comp port_inj)
  rw [← hcard, reps, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
  simp [Fintype.card_sum, two_mul]

private theorem rep_l {n h : Nat} (a b : Fin h → Fin n) (cut) (i : Fin (n+h)) :
    Sum.inl i ∈ reps a b cut := by simp [reps, skipNames]

private theorem rep_ci {n h : Nat} (a b : Fin h → Fin n) (cut) (i : Fin n) :
    Sum.inr (ci (h:=h) i) ∈ reps a b cut := by
  simp only [reps, Finset.mem_sdiff, Finset.mem_univ, true_and, skipNames, Finset.mem_image,
    Sum.inr.injEq, not_exists, not_and]
  intro e _ he
  exact center_port i e he.symm

private theorem rep_pi {n h : Nat} (a b : Fin h → Fin n) (cut) (e : Fin h) :
    Sum.inr (pi (n:=n) e) ∈ reps a b cut ↔ cut (a e) = cut (b e) := by
  simp [reps, skipNames, crossing, port_inj.eq_iff]

@[local simp] private theorem lift_l {k : Nat} (i : Fin k) :
    liftName (Sum.inl i) = left i := rfl
@[local simp] private theorem lift_r {k : Nat} (i : Fin k) :
    liftName (Sum.inr i) = right i := rfl

private theorem lower {n h : Nat} (a b : Fin h → Fin n) {U V}
    (hstock : U ∪ V ⊆ stock n h) (hf : fitSets (pos a b) U V) :
    ∃ cut : Fin n → Bool, 2*(n+h) ≤ (U ∪ V).card + (crossing a b cut).card := by
  classical
  let cut (i : Fin n) := decide (seen U (left (ci i)))
  refine ⟨cut, ?_⟩
  have opp {i j} (hp : (i.castSucc,j.castSucc) ∈ pos a b) :
      seen U (left i) ↔ ¬ seen U (right j) := by
    rcases endpoints hf hp with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact iff_of_true hl (fun q => same_name_impossible hf _ ⟨q, hr⟩)
    · exact iff_of_false (fun q => same_name_impossible hf _ ⟨q, hl⟩) (not_not_intro hr)
  have rowcol (i : Fin n) : seen U (right (ci i)) ↔ cut i = false := by
    have := opp (pos_ci a b i)
    simp only [cut, decide_eq_false_iff_not]
    tauto
  have colport (e : Fin h) : seen U (right (pi e)) ↔ cut (b e) = false := by
    have := opp (pos_b a b e)
    simp only [cut, decide_eq_false_iff_not]
    tauto
  have rowport (e : Fin h) : seen U (left (pi e)) ↔ cut (a e) = true := by
    rw [opp (pos_a a b e), rowcol]
    cases cut (a e) <;> simp
  have occurs (x : Name (n+h)) : seen U (liftName x) ∨ seen V (liftName x) := by
    cases x with
    | inl i =>
      rcases parts i with ⟨j, rfl⟩ | ⟨e, rfl⟩
      · rcases endpoints hf (pos_ci a b j) with ⟨he, _⟩ | ⟨he, _⟩
        · exact Or.inl he
        · exact Or.inr he
      · rcases endpoints hf (pos_a a b e) with ⟨he, _⟩ | ⟨he, _⟩
        · exact Or.inl he
        · exact Or.inr he
    | inr i =>
      rcases parts i with ⟨j, rfl⟩ | ⟨e, rfl⟩
      · rcases endpoints hf (pos_ci a b j) with ⟨_, he⟩ | ⟨_, he⟩
        · exact Or.inr he
        · exact Or.inl he
      · rcases endpoints hf (pos_b a b e) with ⟨_, he⟩ | ⟨_, he⟩
        · exact Or.inr he
        · exact Or.inl he
  have chooses (x : Name (n+h)) : ∃ B ∈ U ∪ V, liftName x ∈ B := by
    rcases occurs x with ⟨B, hB, hx⟩ | ⟨B, hB, hx⟩
    · exact ⟨B, Finset.mem_union_left _ hB, hx⟩
    · exact ⟨B, Finset.mem_union_right _ hB, hx⟩
  choose f hfmem hfx using chooses
  have noPair (e : Fin h) (he : cut (a e) = cut (b e)) :
      pair (pi (n:=n) e) ∉ U ∪ V := by
    intro hm
    have hl : left (pi (n:=n) e) ∈ pair (pi (n:=n) e) := by simp [pair]
    have hr : right (pi (n:=n) e) ∈ pair (pi (n:=n) e) := by simp [pair]
    rcases Finset.mem_union.mp hm with hu | hv
    · have h1 := (rowport e).mp ⟨_, hu, hl⟩
      have h2 := (colport e).mp ⟨_, hu, hr⟩
      simp_all
    · cases hc : cut (a e)
      · have h1 : seen U (right (pi e)) := (colport e).mpr (he.symm.trans hc)
        exact same_name_impossible hf _ ⟨h1, ⟨_, hv, hr⟩⟩
      · have h1 : seen U (left (pi e)) := (rowport e).mpr hc
        exact same_name_impossible hf _ ⟨h1, ⟨_, hv, hl⟩⟩
  have hinj : Set.InjOn f (reps a b cut : Set (Name (n+h))) := by
    intro x hx y hy hxy
    have hxm := hfx x
    have hym := hfx y
    rw [← hxy] at hym
    have hs := hstock (hfmem x)
    simp only [stock, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨i, hi⟩ | ⟨e, he⟩
    · rw [← hi, Finset.mem_singleton] at hxm hym
      exact liftName.injective (hxm.trans hym.symm)
    · rw [← he] at hxm hym
      have onlyLeft (z : Name (n+h)) (hz : z ∈ reps a b cut)
          (hm : liftName z ∈ pair (pi (n:=n) e)) : z = Sum.inl (pi e) := by
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm
        · exact liftName.injective hm
        · have hz' : z = Sum.inr (pi e) := liftName.injective hm
          subst z
          exact (noPair e ((rep_pi a b cut e).mp hz) (he.symm ▸ hfmem x)).elim
      exact (onlyLeft x hx hxm).trans (onlyLeft y hy hym).symm
  have hc : (reps a b cut).card ≤ (U ∪ V).card :=
    Finset.card_le_card_of_injOn f (fun i _ => hfmem i) hinj
  have := reps_card a b cut
  omega

private def merged {n h : Nat} (a b : Fin h → Fin n) (cut : Fin n → Bool) (i : Fin (n+h)) : Prop :=
  ∃ e : Fin h, pi e = i ∧ cut (a e) ≠ cut (b e)

private noncomputable def bundle {n h : Nat} (a b : Fin h → Fin n) (cut : Fin n → Bool)
    (x : Name (n+h)) : Bank (n+h) := by
  classical
  exact match x with
  | Sum.inl i => if merged a b cut i then pair i else {left i}
  | Sum.inr i => {right i}

private theorem bundleStock {n h : Nat} (a b : Fin h → Fin n) (cut) (x : Name (n+h)) :
    bundle a b cut x ∈ stock n h := by
  classical
  have single (x : Name (n+h+1)) : {x} ∈ stock n h :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  cases x with
  | inr i => exact single (right i)
  | inl i =>
    by_cases hi : merged a b cut i
    · rw [bundle, if_pos hi]
      obtain ⟨e, rfl, _⟩ := hi
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
    · rw [bundle, if_neg hi]; exact single (left i)

private theorem bundleSelf {n h : Nat} (a b : Fin h → Fin n) (cut) (x : Name (n+h)) :
    liftName x ∈ bundle a b cut x := by
  classical
  cases x with
  | inr i => exact Finset.mem_singleton_self _
  | inl i => simp only [bundle, lift_l]; split <;> simp [pair]

private theorem bundleColors {n h : Nat} (a b : Fin h → Fin n) (cut) (x : Name (n+h))
    (y : Name (n+h+1)) (hy : y ∈ bundle a b cut x) :
    ∃ z, liftName z = y ∧ paint a b cut z = paint a b cut x := by
  classical
  cases x with
  | inr i =>
    exact ⟨Sum.inr i, (Finset.mem_singleton.mp hy).symm, rfl⟩
  | inl i =>
    simp only [bundle] at hy
    split at hy
    · rename_i hi
      obtain ⟨e, rfl, hcut⟩ := hi
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨Sum.inl (pi e), rfl, rfl⟩
      · refine ⟨Sum.inr (pi e), rfl, ?_⟩
        simp only [paint_lpi, paint_rpi]
        cases h₁ : cut (a e) <;> cases h₂ : cut (b e) <;> simp_all
    · exact ⟨Sum.inl i, (Finset.mem_singleton.mp hy).symm, rfl⟩

private def colored {n h : Nat} (a b : Fin h → Fin n) (cut : Fin n → Bool) (c : Bool) :
    Finset (Name (n+h)) := (reps a b cut).filter fun i => paint a b cut i = c

private noncomputable def support {n h : Nat} (a b : Fin h → Fin n) (cut : Fin n → Bool) (c : Bool) :
    Finset (Bank (n+h)) := (colored a b cut c).image (bundle a b cut)

private theorem supportStock {n h : Nat} (a b : Fin h → Fin n) (cut) (c : Bool) :
    support a b cut c ⊆ stock n h := by
  intro B hb
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
  exact bundleStock a b cut x

private theorem supportSeen {n h : Nat} (a b : Fin h → Fin n) (cut) (c : Bool)
    (y : Name (n+h+1)) :
    seen (support a b cut c) y ↔ ∃ z, liftName z = y ∧ paint a b cut z = c := by
  classical
  constructor
  · rintro ⟨B, hB, hy⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨z, hz, hc⟩ := bundleColors a b cut x y hy
    exact ⟨z, hz, hc.trans (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x, rfl, hc⟩
    by_cases hx : x ∈ reps a b cut
    · exact ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hc⟩, rfl⟩,
        bundleSelf a b cut x⟩
    · have hs : x ∈ skipNames a b cut := by simpa [reps] using hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      have hcut := (Finset.mem_filter.mp he).2
      have hpaint : paint a b cut (Sum.inl (pi e)) = c := by
        simp only [paint_lpi] at ⊢
        simp only [paint_rpi] at hc
        cases h₁ : cut (a e) <;> cases h₂ : cut (b e) <;> simp_all
      refine ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
        ⟨rep_l a b cut (pi e), hpaint⟩, rfl⟩, ?_⟩
      simp only [bundle, lift_r, if_pos (show merged a b cut (pi e) from ⟨e, rfl, hcut⟩)]
      simp [pair]

private theorem upper {n h : Nat} (hn : 0 < n) (a b : Fin h → Fin n) (cut : Fin n → Bool) :
    ∃ U V, U ⊆ stock n h ∧ V ⊆ stock n h ∧ U.Nonempty ∧ V.Nonempty ∧
      fitSets (pos a b) U V ∧ U.card + V.card ≤ (reps a b cut).card := by
  classical
  let U := support a b cut true
  let V := support a b cut false
  have colors (c : Bool) (x : Name (n+h)) :
      seen (support a b cut c) (liftName x) ↔ paint a b cut x = c := by
    rw [supportSeen]
    exact ⟨fun ⟨z, hz, hc⟩ => liftName.injective hz ▸ hc, fun hc => ⟨x, rfl, hc⟩⟩
  have both (i j : Fin (n+h))
      (hopp : paint a b cut (Sum.inl i) = !paint a b cut (Sum.inr j)) :
      (seen U (left i) ∨ seen U (right j)) ∧ (seen V (left i) ∨ seen V (right j)) := by
    change (seen U (liftName (Sum.inl i)) ∨ seen U (liftName (Sum.inr j))) ∧
      (seen V (liftName (Sum.inl i)) ∨ seen V (liftName (Sum.inr j)))
    dsimp only [U, V]
    simp only [colors]
    cases h₁ : paint a b cut (Sum.inl i) <;> cases h₂ : paint a b cut (Sum.inr j) <;> simp_all
  have good {e} (hp : e ∈ pos a b) :
      (seen U (Sum.inl e.1) ∨ seen U (Sum.inr e.2)) ∧
      (seen V (Sum.inl e.1) ∨ seen V (Sum.inr e.2)) := by
    simp only [pos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> apply both <;> simp
  have unique (x : Name (n+h+1)) : ¬(seen U x ∧ seen V x) := by
    rintro ⟨hu, hv⟩
    obtain ⟨z, hz, hc⟩ := (supportSeen a b cut true x).mp hu
    obtain ⟨w, hw, hd⟩ := (supportSeen a b cut false x).mp hv
    have he := liftName.injective (hz.trans hw.symm)
    subst w
    simp_all
  have noDummy (c : Bool) : ¬seen (support a b cut c) (Sum.inl (Fin.last (n+h))) ∧
      ¬seen (support a b cut c) (Sum.inr (Fin.last (n+h))) := by
    simp only [supportSeen]
    constructor <;> rintro ⟨z, hz, _⟩ <;> cases z <;>
      simp [left, right, no_last] at hz
  obtain ⟨hU,hV⟩ := good (pos_ci a b ⟨0,hn⟩)
  refine ⟨U, V, supportStock a b cut true, supportStock a b cut false,
    ?_, ?_, ?_, ?_⟩
  · rcases hU with ⟨B, hm, _⟩ | ⟨B, hm, _⟩ <;> exact ⟨B, hm⟩
  · rcases hV with ⟨B, hm, _⟩ | ⟨B, hm, _⟩ <;> exact ⟨B, hm⟩
  · intro e he
    constructor
    · intro hs
      simp only [test, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with (he | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact he
      · exact (unique _ ⟨hs.1.resolve_right (noDummy true).2,
          hs.2.resolve_right (noDummy false).2⟩).elim
      · exact (unique _ ⟨hs.1.resolve_left (noDummy true).1,
          hs.2.resolve_left (noDummy false).1⟩).elim
    · exact good
  · have hu : U.card ≤ (colored a b cut true).card := Finset.card_image_le
    have hv : V.card ≤ (colored a b cut false).card := Finset.card_image_le
    have hdis : Disjoint (colored a b cut true) (colored a b cut false) := by
      rw [Finset.disjoint_left]
      simp only [colored, Finset.mem_filter]
      rintro x ⟨_, ht⟩ ⟨_, hf⟩
      simp_all
    have hcover : colored a b cut true ∪ colored a b cut false = reps a b cut := by
      ext x
      cases hc : paint a b cut x <;> simp [colored, hc]
    have hcard := Finset.card_union_of_disjoint hdis
    rw [hcover] at hcard
    omega


private abbrev readWires (gs : List Gate) (w : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires w

private theorem readWiresSnoc (gs : List Gate) (g : Gate) (w : List Bool) :
    readWires (gs ++ [g]) w =
      readWires gs w ++ [g.op.eval (g.inputs.map fun i => (readWires gs w).getD i false)] := by
  simp only [readWires, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem readWiresLength (gs : List Gate) (w : List Bool) :
    (readWires gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [readWires, Circuit.wires]
  | append_singleton gs g ih =>
    simp only [readWiresSnoc, List.length_append, List.length_singleton, ih, Nat.add_assoc]

/-- Replace a requested last wire by the inputs of its gate, if it was requested. -/
private def readReplace (k a b : Nat) (S : Finset Nat) : Finset Nat :=
  if k ∈ S then insert a (insert b (S.erase k)) else S

private theorem readReplaceUnion (k a b : Nat) (S T : Finset Nat) :
    readReplace k a b S ∪ readReplace k a b T = readReplace k a b (S ∪ T) := by
  by_cases hs : k ∈ S <;> by_cases ht : k ∈ T <;>
    simp only [readReplace, Finset.mem_union, hs, ht, true_or, false_or, or_true, or_false,
      if_true, if_false] <;>
    ext i <;> simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] <;> grind

private theorem readReplaceCard (k a b : Nat) (S : Finset Nat) :
    (readReplace k a b S).card ≤ S.card + 1 := by
  unfold readReplace
  split_ifs with hk
  · have h₁ := Finset.card_insert_le a (insert b (S.erase k))
    have h₂ := Finset.card_insert_le b (S.erase k)
    have h₃ := Finset.card_erase_add_one hk
    omega
  · omega

private def readWireHit (w : List Bool) (S : Finset Nat) : Prop :=
  ∃ i ∈ S, w.getD i false = true

private theorem readHitSnoc (w : List Bool) (a b : Nat) (S : Finset Nat) :
    readWireHit (w ++ [w.getD a false || w.getD b false]) S ↔
      readWireHit w (readReplace w.length a b S) := by
  let z := w.getD a false || w.getD b false
  change readWireHit (w ++ [z]) S ↔ readWireHit w (readReplace w.length a b S)
  have hlast : (w ++ [z]).getD w.length false = z := by
    simpa using List.getD_append_right w [z] false w.length (Nat.le_refl _)
  have hold {i : Nat} (hi : i ≠ w.length) : (w ++ [z]).getD i false = w.getD i false := by
    by_cases hlt : i < w.length
    · exact List.getD_append _ _ _ _ hlt
    · rw [List.getD_append_right w [z] false i (by omega),
        List.getD_eq_default [z] false (n := i - w.length)
          (by simp only [List.length_singleton]; omega),
        List.getD_eq_default w false (n := i) (by omega)]
  by_cases hk : w.length ∈ S
  · rw [readReplace, if_pos hk]
    simp only [readWireHit, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, hval⟩
      by_cases he : i = w.length
      · subst i
        rw [hlast] at hval
        change (w.getD a false || w.getD b false) = true at hval
        rw [Bool.or_eq_true_iff] at hval
        exact hval.elim (fun ha => ⟨a, Or.inl rfl, ha⟩)
          (fun hb => ⟨b, Or.inr (Or.inl rfl), hb⟩)
      · exact ⟨i, Or.inr (Or.inr ⟨he, hi⟩), (hold he) ▸ hval⟩
    · rintro ⟨i, (rfl | rfl | ⟨hi, hm⟩), hval⟩
      · refine ⟨w.length, hk, ?_⟩
        rw [hlast]
        exact Bool.or_eq_true_iff.mpr (Or.inl hval)
      · refine ⟨w.length, hk, ?_⟩
        rw [hlast]
        exact Bool.or_eq_true_iff.mpr (Or.inr hval)
      · exact ⟨i, hm, (hold hi).symm ▸ hval⟩
  · rw [readReplace, if_neg hk]
    unfold readWireHit
    have hne (i : Nat) (hi : i ∈ S) : i ≠ w.length := fun e => hk (e ▸ hi)
    constructor
    · rintro ⟨i, hi, hval⟩
      exact ⟨i, hi, (hold (hne i hi)) ▸ hval⟩
    · rintro ⟨i, hi, hval⟩
      exact ⟨i, hi, (hold (hne i hi)).symm ▸ hval⟩

private def readInputs (N : Nat) (S : Finset Nat) : Finset (Fin N) :=
  Finset.univ.filter fun i => i.val ∈ S

private theorem readHitInputs {N : Nat} (x : Fin N → Bool) (S : Finset Nat) :
    readWireHit (List.ofFn x) S ↔ ∃ i ∈ readInputs N S, x i = true := by
  unfold readWireHit
  constructor
  · rintro ⟨i, hi, hval⟩
    by_cases hlt : i < N
    · have hl : i < (List.ofFn x).length := by simpa using hlt
      rw [List.getD_eq_getElem _ _ hl, List.getElem_ofFn] at hval
      exact ⟨⟨i, hlt⟩, by simpa [readInputs] using hi, hval⟩
    · have hl : (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_gt hlt
      rw [List.getD_eq_default _ _ hl] at hval
      cases hval
  · rintro ⟨i, hi, hval⟩
    have hl : i.val < (List.ofFn x).length := by simpa using i.isLt
    refine ⟨i.val, by simpa [readInputs] using hi, ?_⟩
    rw [List.getD_eq_getElem _ _ hl, List.getElem_ofFn]
    exact hval

/-- Both supports are expanded together so a shared gate costs at most one extra name. -/
private theorem readWiresSupports (N : Nat) (gs : List Gate) :
    (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length = 2) →
    ∀ S T : Finset Nat, ∃ U V : Finset (Fin N),
      (U ∪ V).card ≤ (S ∪ T).card + gs.length ∧
      ∀ x : Fin N → Bool,
        (readWireHit (readWires gs (List.ofFn x)) S ↔ ∃ i ∈ U, x i = true) ∧
        (readWireHit (readWires gs (List.ofFn x)) T ↔ ∃ i ∈ V, x i = true) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S T
    refine ⟨readInputs N S, readInputs N T, ?_, ?_⟩
    · rw [List.length_nil, Nat.add_zero]
      apply Finset.card_le_card_of_injOn (fun i : Fin N => i.val)
      · intro i hi
        change i ∈ readInputs N S ∪ readInputs N T at hi
        change i.val ∈ S ∪ T
        simpa [readInputs, Finset.mem_union] using hi
      · exact Fin.val_injective.injOn
    · intro x
      exact ⟨readHitInputs x S, readHitInputs x T⟩
  | append_singleton gs g ih =>
    intro hg S T
    have hpre : ∀ g' ∈ gs, g'.op = GateOp.or ∧ g'.inputs.length = 2 :=
      fun g' hg' => hg g' (List.mem_append.mpr (Or.inl hg'))
    obtain ⟨hop, hlen⟩ := hg g (List.mem_append.mpr (Or.inr (by simp)))
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
    let k := N + gs.length
    obtain ⟨U, V, hcard, hsem⟩ :=
      ih hpre (readReplace k a b S) (readReplace k a b T)
    refine ⟨U, V, ?_, ?_⟩
    · have hr := readReplaceCard k a b (S ∪ T)
      rw [readReplaceUnion] at hcard
      rw [List.length_append, List.length_singleton]
      omega
    · intro x
      have hk : (readWires gs (List.ofFn x)).length = k := by
        simp [k, readWiresLength]
      have hstep (R : Finset Nat) :
          readWireHit (readWires (gs ++ [g]) (List.ofFn x)) R ↔
            readWireHit (readWires gs (List.ofFn x)) (readReplace k a b R) := by
        simp only [readWiresSnoc, hop, hab, GateOp.eval, List.map_cons, List.map_nil,
          List.any_cons, List.any_nil, id_eq, Bool.or_false]
        simpa only [hk] using readHitSnoc (readWires gs (List.ofFn x)) a b R
      exact ⟨(hstep S).trans (hsem x).1, (hstep T).trans (hsem x).2⟩

/-- Two readouts of a binary OR circuit jointly depend on at most one input name per gate,
plus the two initial readout names. Out-of-range reads are false, so the support argument
also works without the read-back and output bounds. -/
theorem readSupports {N : Nat} {C : Circuit} {u v : Nat}
    (hr : ReadsBack N C) (hg : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hu : u < N + C.size) (hv : v < N + C.size) :
    ∃ U V : Finset (Fin N), (U ∪ V).card ≤ C.size + 2 ∧
      ∀ x : Fin N → Bool,
        (({C with output := u} : Circuit).eval (List.ofFn x) = true ↔ ∃ i ∈ U, x i = true) ∧
        (({C with output := v} : Circuit).eval (List.ofFn x) = true ↔ ∃ i ∈ V, x i = true) := by
  clear hr hu hv
  obtain ⟨U, V, hcard, hsem⟩ := readWiresSupports N C.gates hg {u} {v}
  refine ⟨U, V, ?_, ?_⟩
  · have htwo : (({u} : Finset Nat) ∪ {v}).card ≤ 2 := by
      simpa using Finset.card_union_le ({u} : Finset Nat) {v}
    change (U ∪ V).card ≤ C.gates.length + 2
    omega
  · intro x
    change ((readWires C.gates (List.ofFn x)).getD u false = true ↔ _) ∧
      ((readWires C.gates (List.ofFn x)).getD v false = true ↔ _)
    simpa [readWireHit] using hsem x

-- OR chain and wire evaluation adapted from
-- lean/PEqualNP/MetaComplexity/Helpers/CoverCircuitList.lean at
-- e36bead94dd39b98c26418003b44a468547f2de9.
private def esChain (s f : Nat) (r : List Nat) : List Gate :=
  r.foldl (fun gs v => gs ++
    [⟨GateOp.or, [if gs.length = 0 then f else s + gs.length - 1, v]⟩]) []

private def esOut (s f : Nat) (r : List Nat) : Nat :=
  if r.length = 0 then f else s + r.length - 1

private theorem esSnocAux (s f : Nat) (r : List Nat) (v : Nat) :
    esChain s f (r ++ [v]) = esChain s f r ++
      [⟨GateOp.or, [if (esChain s f r).length = 0 then f else
        s + (esChain s f r).length - 1, v]⟩] := by
  unfold esChain
  rw [List.foldl_append]
  rfl

private theorem esLength (s f : Nat) (r : List Nat) : (esChain s f r).length = r.length := by
  induction r using List.reverseRecOn with
  | nil => rfl
  | append_singleton r v ih => rw [esSnocAux]; simp [ih]

private theorem esSnoc (s f : Nat) (r : List Nat) (v : Nat) :
    esChain s f (r ++ [v]) = esChain s f r ++ [⟨GateOp.or, [esOut s f r, v]⟩] := by
  rw [esSnocAux, esLength]
  rfl

private theorem esOps (s f : Nat) (r : List Nat) :
    ∀ g ∈ esChain s f r, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction r using List.reverseRecOn with
  | nil => intro g hg; simp [esChain] at hg
  | append_singleton r v ih =>
    intro g hg
    rw [esSnoc, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact ih g hg
    · exact ⟨rfl, rfl⟩

private theorem esOutLt (s f : Nat) (r : List Nat) (hf : f < s) :
    esOut s f r < s + r.length := by
  unfold esOut
  split <;> omega

private def esRun (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem esRunAppend (a b : List Gate) (w : List Bool) :
    esRun (a ++ b) w = esRun b (esRun a w) := List.foldl_append

private theorem esRunSingle (g : Gate) (w : List Bool) :
    esRun [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

private theorem esRunPrefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, esRun gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [esRun]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, esRunAppend, esRunSingle, ht]; simp
    · simp [hl]

private theorem esRunLength (gs : List Gate) (w : List Bool) :
    (esRun gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := esRunPrefix gs w
  rw [ht, List.length_append, hl]

private theorem esGetRun (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (esRun gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := esRunPrefix gs w
  rw [ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem esOrTwo (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

private theorem esChainEval (s f : Nat) (r : List Nat) (w : List Bool) (hw : w.length = s)
    (hf : f < s) (hr : ∀ v ∈ r, v < s) :
    (esRun (esChain s f r) w).getD (esOut s f r) false =
      (w.getD f false || r.any (fun v => w.getD v false)) := by
  induction r using List.reverseRecOn with
  | nil => simp [esChain, esRun, esOut]
  | append_singleton r v ih =>
    have hr' : ∀ u ∈ r, u < s := fun u hu => hr u (List.mem_append_left _ hu)
    have hv : v < s := hr v (by simp)
    rw [esSnoc, esRunAppend, esRunSingle]
    have hlen : (esRun (esChain s f r) w).length = s + r.length := by
      rw [esRunLength, esLength, hw]
    have hco : esOut s f (r ++ [v]) = (esRun (esChain s f r) w).length := by
      rw [hlen]; simp [esOut]
    have getLast (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by simp
    rw [hco, getLast]
    have hv' : (esRun (esChain s f r) w).getD v false = w.getD v false :=
      esGetRun _ _ _ (by omega)
    simp only [List.map_cons, List.map_nil, esOrTwo]
    rw [ih hr', hv', List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

private theorem esBackSnoc {N : Nat} {gs : List Gate} {g : Gate}
    (h : ReadsBack N ⟨gs, 0⟩) (hg : ∀ i ∈ g.inputs, i < N + gs.length) :
    ReadsBack N ⟨gs ++ [g], 0⟩ := by
  intro j hj i hi
  change j < (gs ++ [g]).length at hj
  change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
  by_cases hj' : j < gs.length
  · have he : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
    rw [he] at hi
    exact h j hj' i hi
  · have he : j = gs.length := by simp only [List.length_append, List.length_singleton] at hj; omega
    subst j
    have hi' : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by simp
    rw [hi'] at hi
    exact hg i hi

private theorem esBackAppend {N : Nat} (gs : List Gate) (f : Nat) (r : List Nat)
    (h : ReadsBack N ⟨gs, 0⟩) (hf : f < N + gs.length)
    (hr : ∀ v ∈ r, v < N + gs.length) :
    ReadsBack N ⟨gs ++ esChain (N + gs.length) f r, 0⟩ := by
  induction r using List.reverseRecOn with
  | nil => simpa [esChain] using h
  | append_singleton r v ih =>
    rw [esSnoc, ← List.append_assoc]
    apply esBackSnoc (ih (fun u hu => hr u (List.mem_append_left _ hu)))
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have hv := hr v (by simp)
    have ho := esOutLt (N + gs.length) f r hf
    rw [List.length_append, esLength]
    rcases hi with rfl | rfl <;> omega

private theorem esMemLt {N s : Nat} (r : List (Fin N)) (hs : N ≤ s) :
    ∀ v ∈ r.map Fin.val, v < s := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact Nat.lt_of_lt_of_le i.isLt hs

private theorem esFinEval {N s : Nat} (f : Fin N) (r : List (Fin N)) (x : Fin N → Bool)
    (w : List Bool) (hw : w.length = s) (hs : N ≤ s)
    (hx : ∀ i : Fin N, w.getD i.val false = x i) :
    (esRun (esChain s f.val (r.map Fin.val)) w).getD (esOut s f.val (r.map Fin.val)) false = true ↔
      ∃ i ∈ f :: r, x i = true := by
  rw [esChainEval s f.val (r.map Fin.val) w hw (Nat.lt_of_lt_of_le f.isLt hs) (esMemLt r hs)]
  simp only [Bool.or_eq_true, List.any_map, Function.comp_apply, hx, List.any_eq_true]
  constructor
  · rintro (hf | ⟨i, hi, hx'⟩)
    · exact ⟨f, List.mem_cons_self, hf⟩
    · exact ⟨i, List.mem_cons_of_mem _ hi, hx'⟩
  · rintro ⟨i, hi, hx'⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Or.inl hx'
    · exact Or.inr ⟨i, hi, hx'⟩

/-- Two nonempty input supports can be emitted as consecutive binary OR chains. -/
theorem emitSupports {N : Nat} (U V : Finset (Fin N)) (hU : U.Nonempty) (hV : V.Nonempty) :
    ∃ (C : Circuit) (u v : Nat), ReadsBack N C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      u < N + C.size ∧ v < N + C.size ∧ C.size + 2 ≤ U.card + V.card ∧
      ∀ x : Fin N → Bool,
        (({C with output := u} : Circuit).eval (List.ofFn x) = true ↔ ∃ i ∈ U, x i = true) ∧
        (({C with output := v} : Circuit).eval (List.ofFn x) = true ↔ ∃ i ∈ V, x i = true) := by
  classical
  have hcU : U.toList ≠ [] := by
    obtain ⟨i, hi⟩ := hU
    intro he
    have hm : i ∈ U.toList := Finset.mem_toList.mpr hi
    simp [he] at hm
  have hcV : V.toList ≠ [] := by
    obtain ⟨i, hi⟩ := hV
    intro he
    have hm : i ∈ V.toList := Finset.mem_toList.mpr hi
    simp [he] at hm
  cases hUl : U.toList with
  | nil => exact (hcU hUl).elim
  | cons f r =>
    cases hVl : V.toList with
    | nil => exact (hcV hVl).elim
    | cons g t =>
      let A := esChain N f.val (r.map Fin.val)
      let s := N + A.length
      let B := esChain s g.val (t.map Fin.val)
      let u := esOut N f.val (r.map Fin.val)
      let v := esOut s g.val (t.map Fin.val)
      have hA : A.length = r.length := by simp [A, esLength]
      have hB : B.length = t.length := by simp [B, esLength]
      have hs : N ≤ s := Nat.le_add_right _ _
      have hu : u < s := by
        simpa [u, s, hA] using esOutLt N f.val (r.map Fin.val) f.isLt
      have hv : v < s + B.length := by
        simpa [v, B, esLength] using esOutLt s g.val (t.map Fin.val) (g.isLt.trans_le hs)
      have hbackA : ReadsBack N ⟨A, 0⟩ := by
        simpa [A] using esBackAppend ([] : List Gate) f.val (r.map Fin.val)
          (by simp [ReadsBack]) (by simpa using f.isLt) (by simpa using esMemLt r (le_refl N))
      have hback : ReadsBack N ⟨A ++ B, 0⟩ :=
        esBackAppend A g.val (t.map Fin.val) hbackA (g.isLt.trans_le hs) (esMemLt t hs)
      refine ⟨⟨A ++ B, 0⟩, u, v, hback, ?_, ?_, ?_, ?_, ?_⟩
      · intro gate hm
        rcases List.mem_append.mp hm with hm | hm
        · exact esOps _ _ _ gate hm
        · exact esOps _ _ _ gate hm
      · change u < N + (A ++ B).length
        simp only [List.length_append]
        dsimp [s] at hu
        omega
      · simpa [Circuit.size, s, List.length_append, Nat.add_assoc] using hv
      · change (A ++ B).length + 2 ≤ U.card + V.card
        have h₁ : (f :: r).length = U.card := by rw [← hUl, Finset.length_toList]
        have h₂ : (g :: t).length = V.card := by rw [← hVl, Finset.length_toList]
        simp only [List.length_cons] at h₁ h₂
        rw [List.length_append, hA, hB]
        omega
      · intro x
        let w := List.ofFn x
        have hw : w.length = N := by simp [w]
        have hx (i : Fin N) : w.getD i.val false = x i := by
          simp [w, List.getD_eq_getElem?_getD, i.isLt]
        have hwA : (esRun A w).length = s := by rw [esRunLength, hw]
        have hxA (i : Fin N) : (esRun A w).getD i.val false = x i := by
          rw [esGetRun A w _ (by simpa [hw] using i.isLt), hx]
        change ((esRun (A ++ B) w).getD u false = true ↔ ∃ i ∈ U, x i = true) ∧
          ((esRun (A ++ B) w).getD v false = true ↔ ∃ i ∈ V, x i = true)
        rw [esRunAppend, esGetRun B (esRun A w) u (by simpa [hwA] using hu)]
        constructor
        · simpa only [← hUl, Finset.mem_toList] using esFinEval f r x w hw (le_refl N) hx
        · simpa only [← hVl, Finset.mem_toList] using esFinEval g t x (esRun A w) hwA hs hxA


private def fitsCircuit {k : Nat} (F : Finset (Bank k))
    (P : Finset (Fin (k+1) × Fin (k+1))) (s : Nat) : Prop :=
  ∃ (C : Circuit) (u v : Nat), ReadsBack F.card C ∧
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    u < F.card+C.size ∧ v < F.card+C.size ∧ C.size+1 ≤ s ∧
    ∀ e ∈ test P,
      let x := F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B))
      ((({C with output := u} : Circuit).eval x) &&
        (({C with output := v} : Circuit).eval x)) = decide (e ∈ P)

private noncomputable def values {k : Nat} (F : Finset (Bank k)) (e : Fin (k+1) × Fin (k+1))
    (i : Fin F.toList.length) : Bool :=
  decide (Sum.inl e.1 ∈ F.toList.get i ∨ Sum.inr e.2 ∈ F.toList.get i)

private theorem values_list {k : Nat} (F : Finset (Bank k)) (e : Fin (k+1) × Fin (k+1)) :
    List.ofFn (values F e) =
      F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B)) := by
  rw [← List.ofFn_getElem_eq_map]
  rfl

private theorem values_true {k : Nat} (F : Finset (Bank k)) (e : Fin (k+1) × Fin (k+1))
    (I : Finset (Fin F.toList.length)) :
    (∃ i ∈ I, values F e i = true) ↔
      seen (I.image F.toList.get) (Sum.inl e.1) ∨ seen (I.image F.toList.get) (Sum.inr e.2) := by
  simp only [values, decide_eq_true_eq, seen, Finset.mem_image]
  aesop

private theorem values_fit {k : Nat} (F : Finset (Bank k)) (P : Finset (Fin (k+1) × Fin (k+1)))
    (C : Circuit) (u v : Nat) (I J : Finset (Fin F.toList.length))
    (hs : ∀ x : Fin F.toList.length → Bool,
      (({C with output := u} : Circuit).eval (List.ofFn x) = true ↔ ∃ i ∈ I, x i = true) ∧
      (({C with output := v} : Circuit).eval (List.ofFn x) = true ↔ ∃ i ∈ J, x i = true)) :
    (∀ e ∈ test P,
      let x := F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B))
      ((({C with output := u} : Circuit).eval x) &&
        (({C with output := v} : Circuit).eval x)) = decide (e ∈ P)) ↔
      fitSets P (I.image F.toList.get) (J.image F.toList.get) := by
  unfold fitSets
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  obtain ⟨hi, hj⟩ := hs (values F e)
  rw [values_list, values_true] at hi hj
  rw [← hi, ← hj, ← Bool.and_eq_true]
  by_cases he : e ∈ P
  · simp [he]
  · simp [he]

private theorem image_indices {k : Nat} (F S : Finset (Bank k)) (hS : S ⊆ F) :
    ∃ I : Finset (Fin F.toList.length), I.image F.toList.get = S ∧ I.card = S.card := by
  let I := Finset.univ.filter fun i : Fin F.toList.length => F.toList.get i ∈ S
  have he : I.image F.toList.get = S := by
    ext B
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hB
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hS hB))
      exact ⟨i, hB, rfl⟩
  refine ⟨I, he, ?_⟩
  rw [← he, Finset.card_image_of_injective _ (fun _ _ h => F.nodup_toList.get_inj_iff.mp h)]

private theorem circuit_iff {n h : Nat} (hn : 0 < n) (a b : Fin h → Fin n) (s : Nat) :
    fitsCircuit (stock n h) (pos a b) s ↔
      ∃ cut : Fin n → Bool, 2*(n+h) ≤ s+1+(crossing a b cut).card := by
  classical
  let F := stock n h
  constructor
  · rintro ⟨C, u, v, hr, hg, hu, hv, hz, hf⟩
    obtain ⟨I,J,hcard,hs⟩ := readSupports (N := F.toList.length) (by simpa using hr) hg
      (by simpa using hu) (by simpa using hv)
    have hstock : I.image F.toList.get ∪ J.image F.toList.get ⊆ stock n h := by
      intro B hB
      rw [← Finset.image_union] at hB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.mem_toList.mp (List.get_mem _ _)
    obtain ⟨cut, hc⟩ := lower a b hstock ((values_fit F (pos a b) C u v I J hs).mp hf)
    have him : (I.image F.toList.get ∪ J.image F.toList.get).card ≤ (I ∪ J).card := by
      rw [← Finset.image_union]
      exact Finset.card_image_le
    exact ⟨cut, by omega⟩
  · rintro ⟨cut, hc⟩
    obtain ⟨U,V,hU,hV,hnU,hnV,hf,hcard⟩ := upper hn a b cut
    obtain ⟨I,hI,hi⟩ := image_indices F U hU
    obtain ⟨J,hJ,hj⟩ := image_indices F V hV
    have hni : I.Nonempty := Finset.card_pos.mp (hi ▸ Finset.card_pos.mpr hnU)
    have hnj : J.Nonempty := Finset.card_pos.mp (hj ▸ Finset.card_pos.mpr hnV)
    obtain ⟨C,u,v,hr,hg,hu,hv,hz,hs⟩ := emitSupports I J hni hnj
    have hrep := reps_card a b cut
    refine ⟨C,u,v,by simpa using hr,hg,by simpa using hu,by simpa using hv,by omega,?_⟩
    apply (values_fit F (pos a b) C u v I J hs).mpr
    rwa [hI,hJ]

end PEqualNP.Outside.L_lib_1645

theorem PEqualNP.Outside.L_lib_1645 :
let fits := fun {m n : Nat} (F : Finset (Finset (Fin m ⊕ Fin n)))
    (D : Finset (Fin m × Fin n)) (t : Fin m × Fin n → Bool) (s : Nat) =>
  let bank := fun (e : Fin m × Fin n) =>
    F.toList.map (fun B => decide (Sum.inl e.1 ∈ B ∨ Sum.inr e.2 ∈ B))
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack F.card C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    u < F.card+C.size ∧ v < F.card+C.size ∧ C.size+1 ≤ s ∧
    ∀ e ∈ D, ((({C with output := u} : PEqualNP.CircuitLowerBounds.Circuit).eval (bank e)) &&
      (({C with output := v} : PEqualNP.CircuitLowerBounds.Circuit).eval (bank e))) = t e
∀ (n h : Nat), 0 < n → ∀ (a b : Fin h → Fin n),
  let d := n+h+1
  let center := fun i : Fin n => (i.castAdd h).castSucc
  let port := fun e : Fin h => (Fin.natAdd n e).castSucc
  let dummy := Fin.last (n+h)
  let single := (Finset.univ : Finset (Fin d ⊕ Fin d)).image (fun i => ({i} : Finset (Fin d ⊕ Fin d)))
  let F := single ∪ (Finset.univ : Finset (Fin h)).image
    (fun e => ({Sum.inl (port e), Sum.inr (port e)} : Finset (Fin d ⊕ Fin d)))
  let P := ((Finset.univ : Finset (Fin n)).image (fun i => (center i,center i))) ∪
    ((Finset.univ : Finset (Fin h)).image (fun e => (port e, center (a e)))) ∪
    ((Finset.univ : Finset (Fin h)).image (fun e => (center (b e), port e)))
  let D := P ∪ ((Finset.univ : Finset (Fin d)).image (fun i => (i,dummy))) ∪
    ((Finset.univ : Finset (Fin d)).image (fun j => (dummy,j)))
  ∀ s : Nat, fits F D (fun e => decide (e ∈ P)) s ↔
    ∃ cut : Fin n → Bool, 2*(n+h) ≤ s+1+
      ((Finset.univ : Finset (Fin h)).filter (fun e => cut (a e) ≠ cut (b e))).card
:= by
  dsimp only
  intro n h hn a b s
  exact PEqualNP.Outside.L_lib_1645.circuit_iff hn a b s
