import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_3309

open Finset
open scoped BigOperators

abbrev W (q k : Nat) := Fin k → Fin q

noncomputable def cell {q k : Nat} (x : W q k) (a : Fin q) : Finset (Fin k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => x i = a)

noncomputable def eligible {q k : Nat} (x : W q k) (s : Nat) : Finset (Fin q) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun a => q+1-s ≤ (cell x a).card)

noncomputable def widths {q k : Nat} (x : W q k) : Finset Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (range (q+1)).filter (fun s => s ≤ (eligible x s).card)

noncomputable def width {q k : Nat} (x : W q k) : Nat := (widths x).sup id

noncomputable def active {q k : Nat} (x : W q k) : Finset (Fin q) := eligible x (width x)

noncomputable def core {q k : Nat} (x : W q k) : Finset (Finset (Fin k)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (active x).image (cell x)

def fits {q k : Nat} (x y : W q k) : Prop :=
  ∃ p : Equiv.Perm (Fin q), ∀ i, p (x i) ≠ y i

def valid (q : Nat) {k : Nat} (F : Finset (Finset (Fin k))) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  F.card ≤ q ∧ (∀ U ∈ F, q+1-F.card ≤ U.card) ∧
    (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
    k - (F.biUnion (fun U => U)).card ≤ (q-F.card).choose 2

theorem valid_iff {q k : Nat} {F : Finset (Finset (Fin k))} :
    valid q F ↔
      F.card ≤ q ∧ (∀ U ∈ F, q+1-F.card ≤ U.card) ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
      k - (F.biUnion id).card ≤ (q-F.card).choose 2 := by
  have he : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      F.biUnion (fun U => U)) = F.biUnion id := by
    ext i
    simp only [mem_biUnion, id_eq]
  unfold valid
  rw [he]

noncomputable def row {q k : Nat} (x : W q k) : W q k → Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  fun y => decide (fits x y)

@[simp] theorem mem_cell {q k : Nat} {x : W q k} {i : Fin k} {a : Fin q} :
    i ∈ cell x a ↔ x i = a := by simp [cell]

@[simp] theorem mem_eligible {q k : Nat} {x : W q k} {s : Nat} {a : Fin q} :
    a ∈ eligible x s ↔ q+1-s ≤ (cell x a).card := by simp [eligible]

@[simp] theorem mem_widths {q k : Nat} {x : W q k} {s : Nat} :
    s ∈ widths x ↔ s ≤ q ∧ s ≤ (eligible x s).card := by
  simp [widths, Nat.lt_succ_iff]

theorem width_mem {q k : Nat} (x : W q k) : width x ∈ widths x := by
  have h : (widths x).Nonempty := ⟨0, mem_widths.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  obtain ⟨i, hi, he⟩ := (widths x).exists_mem_eq_sup h id
  simpa only [width, he, id_eq] using hi

theorem width_le {q k : Nat} (x : W q k) : width x ≤ q :=
  (mem_widths.mp (width_mem x)).1

theorem le_width {q k : Nat} {x : W q k} {s : Nat} (h : s ≤ (eligible x s).card) :
    s ≤ width x := by
  have hu : (eligible x s).card ≤ q := by simpa using card_le_univ (eligible x s)
  exact le_sup (f := id) (mem_widths.mpr ⟨h.trans hu, h⟩)

theorem card_active {q k : Nat} (x : W q k) : (active x).card = width x := by
  apply le_antisymm _ (mem_widths.mp (width_mem x)).2
  apply le_width
  apply card_le_card
  intro a ha
  exact mem_eligible.mpr ((Nat.sub_le_sub_left (mem_widths.mp (width_mem x)).2 _).trans
    (mem_eligible.mp ha))

theorem active_nonempty_cell {q k : Nat} {x : W q k} {a : Fin q} (ha : a ∈ active x) :
    (cell x a).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by have := width_le x; omega) (mem_eligible.mp ha))

theorem disjoint_cell {q k : Nat} (x : W q k) {a b : Fin q} (h : a ≠ b) :
    Disjoint (cell x a) (cell x b) := by
  exact disjoint_left.mpr fun _ hi hj => h ((mem_cell.mp hi).symm.trans (mem_cell.mp hj))

theorem card_core {q k : Nat} (x : W q k) : (core x).card = width x := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  rw [core, card_image_iff.mpr ?_, card_active]
  intro a ha b _ he
  obtain ⟨i, hi⟩ := active_nonempty_cell ha
  exact (mem_cell.mp hi).symm.trans (mem_cell.mp (he ▸ hi))

theorem mem_core {q k : Nat} {x : W q k} {U : Finset (Fin k)} :
    U ∈ core x ↔ ∃ a ∈ active x, cell x a = U := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact mem_image

theorem active_cover {q k : Nat} (x : W q k) :
    (core x).biUnion id = univ.filter (fun i => x i ∈ active x) := by
  ext i
  simp only [mem_biUnion, mem_core, mem_filter, mem_univ, true_and, id_eq]
  constructor
  · rintro ⟨U, ⟨a, ha, rfl⟩, hi⟩
    rwa [mem_cell.mp hi]
  · intro hi
    exact ⟨cell x (x i), ⟨x i, hi, rfl⟩, mem_cell.mpr rfl⟩

theorem core_disjoint {q k : Nat} {x : W q k} {U V : Finset (Fin k)}
    (hU : U ∈ core x) (hV : V ∈ core x) (h : U ≠ V) : Disjoint U V := by
  obtain ⟨a, _, rfl⟩ := mem_core.mp hU
  obtain ⟨b, _, rfl⟩ := mem_core.mp hV
  exact disjoint_cell x (fun e => h (congrArg (cell x) e))

theorem core_size {q k : Nat} {x : W q k} {U : Finset (Fin k)} (hU : U ∈ core x) :
    q+1-width x ≤ U.card := by
  obtain ⟨a, ha, rfl⟩ := mem_core.mp hU
  exact mem_eligible.mp ha

theorem staircase_bound {A : Type} (T : Finset A) (load : A → Nat)
    (H : ∀ S ⊆ T, S.Nonempty → ∃ a ∈ S, load a ≤ T.card - S.card) :
    ∑ a ∈ T, load a ≤ T.card.choose 2 := by
  classical
  induction T using Finset.induction_on_max_value load with
  | empty => simp
  | @insert a T ha hmax ih =>
    have hc : (insert a T).card = T.card + 1 := card_insert_of_notMem ha
    have htop : load a ≤ T.card := by
      obtain ⟨b, hb, h⟩ := H {a} (by simp) (singleton_nonempty a)
      have : b = a := mem_singleton.mp hb
      subst b
      simpa [hc] using h
    have hrec : ∀ S ⊆ T, S.Nonempty → ∃ b ∈ S, load b ≤ T.card - S.card := by
      intro S hS hs
      have haS : a ∉ S := fun h => ha (hS h)
      obtain ⟨b, hb, h⟩ := H (insert a S)
        (insert_subset_insert a hS) (insert_nonempty a S)
      rw [hc, card_insert_of_notMem haS, Nat.add_sub_add_right] at h
      rcases mem_insert.mp hb with rfl | hb
      · obtain ⟨c, hc⟩ := hs
        exact ⟨c, hc, (hmax c (hS hc)).trans h⟩
      · exact ⟨b, hb, h⟩
    rw [sum_insert ha, hc, Nat.choose_succ_succ, Nat.choose_one_right]
    exact Nat.add_le_add htop (ih hrec)

theorem core_valid {q k : Nat} (x : W q k) : valid q (core x) := by
  classical
  rw [valid_iff]
  have hc := card_core x
  refine ⟨hc ▸ width_le x, fun U hU => hc.symm ▸ core_size hU, fun U hU V hV => core_disjoint hU hV, ?_⟩
  let T : Finset (Fin q) := (active x)ᶜ
  have hT : T.card = q-width x := by
    change ((active x)ᶜ).card = _
    rw [card_compl, Fintype.card_fin, card_active]
  have hsum : ∑ a ∈ T, (cell x a).card = k - ((core x).biUnion id).card := by
    rw [← card_biUnion (fun a _ b _ hab => disjoint_cell x hab)]
    have he : T.biUnion (cell x) = ((core x).biUnion id)ᶜ := by
      rw [active_cover]
      ext i
      simp [T]
    rw [he, card_compl, Fintype.card_fin]
  change k - ((core x).biUnion id).card ≤ (q-(core x).card).choose 2
  rw [← hsum, hc, ← hT]
  apply staircase_bound
  intro S hS hne
  by_contra hn
  push Not at hn
  have hs := card_le_card hS
  rw [hT] at hs hn
  let s := width x + S.card
  have ha : active x ⊆ eligible x s := fun a ha =>
    mem_eligible.mpr ((Nat.sub_le_sub_left (Nat.le_add_right _ _) _).trans (mem_eligible.mp ha))
  have hb : S ⊆ eligible x s := fun a ha => mem_eligible.mpr (by have := hn a ha; dsimp [s]; omega)
  have hd : Disjoint (active x) S := disjoint_left.mpr fun a ha hb =>
    (mem_compl.mp (hS hb)) ha
  have he := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint hd, card_active] at he
  have := le_width (x := x) he
  have := card_pos.mpr hne
  omega

def Obstructs {q k : Nat} (F : Finset (Finset (Fin k))) (y : W q k) : Prop :=
  ∃ S ⊆ F, ∃ B : Finset (Fin q), q+1-S.card ≤ B.card ∧
    ∀ U ∈ S, ∀ b ∈ B, b ∈ U.image y

theorem not_fits {q k : Nat} (x y : W q k) : ¬ fits x y ↔ Obstructs (core x) y := by
  classical
  let allow (a : Fin q) : Finset (Fin q) := ((cell x a).image y)ᶜ
  have hh : fits x y ↔ ∀ A : Finset (Fin q), A.card ≤ (A.biUnion allow).card := by
    rw [all_card_le_biUnion_card_iff_existsInjective']
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, p.injective, fun a => mem_compl.mpr ?_⟩
      rintro h
      obtain ⟨i, hi, he⟩ := mem_image.mp h
      exact hp i (by rw [mem_cell.mp hi, he])
    · rintro ⟨f, hf, h⟩
      let p := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
      exact ⟨p, fun i hi => mem_compl.mp (h (x i))
        (mem_image.mpr ⟨i, mem_cell.mpr rfl, hi.symm⟩)⟩
  have cover (A : Finset (Fin q)) (B : Finset (Fin q)) :
      B ⊆ (A.biUnion allow)ᶜ ↔ ∀ a ∈ A, ∀ b ∈ B, b ∈ (cell x a).image y := by
    simp only [subset_iff, mem_compl, mem_biUnion, allow, not_exists, not_and, not_not]
    exact ⟨fun h a ha b hb => h hb a ha, fun h b hb a ha => h a ha b hb⟩
  rw [hh, Obstructs]
  push Not
  constructor
  · rintro ⟨A, hA⟩
    let B := (A.biUnion allow)ᶜ
    have hAc : A.card ≤ q := by simpa using card_le_univ A
    have hB : q+1-A.card ≤ B.card := by simp [B, card_compl]; omega
    have hrel := (cover A B).mp (Subset.rfl)
    have hAe : A ⊆ eligible x A.card := fun a ha =>
      mem_eligible.mpr (hB.trans ((card_le_card (hrel a ha)).trans card_image_le))
    have hw := le_width (card_le_card hAe)
    have hAa : A ⊆ active x := fun a ha =>
      mem_eligible.mpr ((Nat.sub_le_sub_left hw _).trans (mem_eligible.mp (hAe ha)))
    have he : (A.image (cell x)).card = A.card := by
      apply card_image_iff.mpr
      intro a ha b _ h
      obtain ⟨i, hi⟩ := active_nonempty_cell (hAa ha)
      exact (mem_cell.mp hi).symm.trans (mem_cell.mp (h ▸ hi))
    refine ⟨A.image (cell x), ?_, B, he.symm ▸ hB, ?_⟩
    · intro U hu
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
      exact mem_core.mpr ⟨a, hAa ha, rfl⟩
    intro U hU
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hU
    exact hrel a ha
  · rintro ⟨S, hS, B, hB, hrel⟩
    let A := (active x).filter (fun a => cell x a ∈ S)
    have he : A.image (cell x) = S := by
      ext U
      constructor
      · rintro h
        obtain ⟨a, ha, rfl⟩ := mem_image.mp h
        exact (mem_filter.mp ha).2
      · intro h
        obtain ⟨a, ha, rfl⟩ := mem_core.mp (hS h)
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩, rfl⟩
    have hc : S.card ≤ A.card := he ▸ card_image_le
    have hsub := (cover A B).mpr fun a ha => hrel _ (mem_filter.mp ha).2
    have hcu := card_le_card hsub
    have hAu : (A.biUnion allow).card ≤ q := by simpa using card_le_univ (A.biUnion allow)
    have hSu : S.card ≤ q := (card_le_card hS).trans (by rw [card_core]; exact width_le x)
    rw [card_compl, Fintype.card_fin] at hcu
    exact ⟨A, by omega⟩

theorem fits_of_core_eq {q k : Nat} {x z : W q k} (h : core x = core z) (y : W q k) :
    fits x y ↔ fits z y := by
  have hn : (¬ fits x y) ↔ ¬ fits z y := by rw [not_fits, not_fits, h]
  tauto

theorem obstruction_of_palette {q k : Nat} {x y : W q k} {B : Finset (Fin q)}
    (hy : ∀ i, y i ∈ B) (hB : B.card ≤ q+1-width x) :
    ¬ fits x y ↔ (0 < width x ∧ B.card = q+1-width x ∧
      ∀ U ∈ core x, B ⊆ U.image y) := by
  classical
  have hc := card_core x
  have hw := width_le x
  rw [not_fits, Obstructs]
  constructor
  · rintro ⟨S, hS, D, hD, hh⟩
    have hSc := card_le_card hS
    have hne : S.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.sub_zero] at hD
      have : D.card ≤ q := by simpa using card_le_univ D
      omega
    obtain ⟨U, hU⟩ := hne
    have hdB : D ⊆ B := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hh U hU b hb)
      exact hy i
    have hDB := card_le_card hdB
    have heS : S = core x := eq_of_subset_of_card_le hS (by omega)
    have heD : D = B := eq_of_subset_of_card_le hdB (by omega)
    have := card_pos.mpr ⟨U, hU⟩
    refine ⟨by omega, by omega, ?_⟩
    simpa [heS, heD, subset_iff] using hh
  · rintro ⟨_, h, hh⟩
    exact ⟨core x, Subset.rfl, B, by omega, fun U hU _ hb => hh U hU hb⟩

theorem width_of_ordered_cells {q k h : Nat} (x : W q k) (hh : h ≤ q)
    (hlarge : ∀ a : Fin q, h ≤ a.val → h+1 ≤ (cell x a).card)
    (hsmall : ∀ a : Fin q, a.val < h → (cell x a).card ≤ a.val) :
    width x = q-h := by
  classical
  have hlow : q-h ≤ width x := by
    apply le_width
    let f (i : Fin (q-h)) : eligible x (q-h) :=
      ⟨⟨h+i.val, by have := i.isLt; omega⟩, mem_eligible.mpr (by
        have hb := hlarge ⟨h+i.val, by have := i.isLt; omega⟩ (by simp)
        omega)⟩
    have hf : Function.Injective f := by
      intro i j hij
      have he := congrArg (fun a : eligible x (q-h) => a.val.val) hij
      change h+i.val = h+j.val at he
      exact Fin.ext (Nat.add_left_cancel he)
    have hc := Fintype.card_le_of_injective f hf
    rwa [Fintype.card_fin, Fintype.card_coe] at hc
  apply le_antisymm _ hlow
  by_contra hn
  have hw := width_le x
  let t := q+1-width x
  have ht : t ≤ h := by dsimp [t]; omega
  have hval (a : active x) : t ≤ a.val.val := by
    by_cases ha : a.val.val < h
    · exact (mem_eligible.mp a.2).trans (hsmall a.val ha)
    · omega
  let f (a : active x) : Fin (q-t) := ⟨a.val.val-t, by
    have := a.val.isLt
    have := hval a
    omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he := congrArg Fin.val hab
    change a.val.val-t = b.val.val-t at he
    apply Subtype.ext
    apply Fin.ext
    have := hval a
    have := hval b
    omega
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fin, card_active] at h
  dsimp [t] at h
  omega

theorem exists_slots {A : Type} (R : Finset A) (h : Nat)
    (hr : R.card ≤ h.choose 2) : Nonempty (R ↪ Σ j : Fin h, Fin j.val) := by
  classical
  rw [Function.Embedding.nonempty_iff_card_le]
  rw [Fintype.card_coe, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rwa [Fin.sum_univ_eq_sum_range (fun i : Nat => i) h, sum_range_id, ← Nat.choose_two_right]

theorem realize_core {q k : Nat} {F : Finset (Finset (Fin k))} (H : valid q F) :
    ∃ x : W q k, core x = F := by
  classical
  rw [valid_iff] at H
  obtain ⟨hs, hsize, hd, hrest⟩ := H
  let h := q-F.card
  let R : Finset (Fin k) := (F.biUnion id)ᶜ
  obtain ⟨g⟩ := exists_slots R h (by rwa [card_compl, Fintype.card_fin])
  let e := F.equivFin
  let label (U : F) : Fin q := ⟨h+(e U).val, by have := (e U).isLt; dsimp [h]; omega⟩
  have labInj : Function.Injective label := by
    intro U V H
    have he : h+(e U).val = h+(e V).val := congrArg Fin.val H
    exact e.injective (Fin.ext (Nat.add_left_cancel he))
  have hlabel (U : F) : h ≤ (label U).val := Nat.le_add_right _ _
  have isLabel (a : Fin q) (ha : h ≤ a.val) : ∃ U : F, label U = a := by
    let i : Fin F.card := ⟨a.val-h, by have := a.isLt; dsimp [h] at *; omega⟩
    refine ⟨e.symm i, Fin.ext ?_⟩
    change h+(e (e.symm i)).val = a.val
    rw [Equiv.apply_symm_apply]
    change h+(a.val-h) = a.val
    omega
  have hmem (i : Fin k) : i ∈ R ↔ ¬ ∃ U : F, i ∈ (U : Finset (Fin k)) := by
    simp [R]
  let slot (i : Fin k) (hi : ¬ ∃ U : F, i ∈ (U : Finset (Fin k))) := g ⟨i, (hmem i).mpr hi⟩
  let x (i : Fin k) : Fin q := if hi : ∃ U : F, i ∈ (U : Finset (Fin k)) then label hi.choose
    else ⟨(slot i hi).1.val, (slot i hi).1.isLt.trans_le (Nat.sub_le _ _)⟩
  have hc (U : F) : cell x (label U) = (U : Finset (Fin k)) := by
    ext i
    rw [mem_cell]
    unfold x
    split
    · rename_i hi
      constructor
      · intro he
        simpa only [labInj he] using hi.choose_spec
      · intro hU
        congr 1
        apply Subtype.ext
        by_contra hne
        exact disjoint_left.mp (hd _ hi.choose.2 _ U.2 hne) hi.choose_spec hU
    · rename_i hi
      exact ⟨fun he => by
        have hv := congrArg Fin.val he
        have := hlabel U
        have := (slot i hi).1.isLt
        dsimp at hv
        omega, fun hU => (hi ⟨U, hU⟩).elim⟩
  have hsmall (a : Fin q) (ha : a.val < h) : (cell x a).card ≤ a.val := by
    have aux (i : cell x a) :
        ∃ hi : ¬ ∃ U : F, i.val ∈ (U : Finset (Fin k)), (slot i.val hi).1.val = a.val := by
      have he := mem_cell.mp i.2
      unfold x at he
      split at he
      · rename_i hi
        exact (Nat.not_le.mpr ha (he ▸ hlabel hi.choose)).elim
      · rename_i hi
        exact ⟨hi, congrArg Fin.val he⟩
    let j (i : cell x a) := slot i.val (aux i).choose
    have hj (i : cell x a) : (j i).1.val = a.val := (aux i).choose_spec
    let f (i : cell x a) : Fin a.val := ⟨(j i).2.val, by rw [← hj i]; exact (j i).2.isLt⟩
    have hf : Function.Injective f := by
      intro i l hel
      have he : (j i).2.val = (j l).2.val := congrArg Fin.val hel
      have he' : (j i).1 = (j l).1 := Fin.ext ((hj i).trans (hj l).symm)
      have hjl : j i = j l := Sigma.ext he' ((Fin.heq_ext_iff (congrArg Fin.val he')).mpr he)
      exact Subtype.ext (congrArg (fun v : R => v.val) (g.injective hjl))
    have he := Fintype.card_le_of_injective f hf
    rwa [Fintype.card_coe, Fintype.card_fin] at he
  have hlarge (a : Fin q) (ha : h ≤ a.val) : h+1 ≤ (cell x a).card := by
    obtain ⟨U, rfl⟩ := isLabel a ha
    rw [hc]
    have := hsize U U.2
    dsimp [h]
    omega
  have hw := width_of_ordered_cells x (Nat.sub_le _ _) hlarge hsmall
  have ha (a : Fin q) : a ∈ active x ↔ h ≤ a.val := by
    change a ∈ eligible x (width x) ↔ _
    rw [mem_eligible, hw]
    have ht : q+1-(q-h) = h+1 := by have : h ≤ q := Nat.sub_le _ _; omega
    rw [ht]
    refine ⟨fun hh => ?_, hlarge a⟩
    by_contra hn
    have := hsmall a (by omega)
    omega
  refine ⟨x, ?_⟩
  ext U
  rw [mem_core]
  constructor
  · rintro ⟨a, ha', rfl⟩
    obtain ⟨V, rfl⟩ := isLabel a ((ha a).mp ha')
    rw [hc]
    exact V.2
  · intro hU
    exact ⟨label ⟨U,hU⟩, (ha _).mpr (hlabel _), hc ⟨U,hU⟩⟩

theorem paint {k n : Nat} (F : Finset (Finset (Fin k)))
    (hd : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V)
    (f : ∀ U : F, U.val → Fin n) (d : Fin n) :
    ∃ g : Fin k → Fin n, (∀ U : F, ∀ i : U.val, g i = f U i) ∧
      (∀ i, (¬ ∃ U : F, i ∈ U.val) → g i = d) := by
  classical
  let g (i : Fin k) : Fin n := if h : ∃ U : F, i ∈ U.val then f h.choose ⟨i, h.choose_spec⟩ else d
  refine ⟨g, ?_, fun i h => dif_neg h⟩
  intro U i
  have h : ∃ V : F, i.val ∈ V.val := ⟨U, i.2⟩
  have hu : h.choose = U := by
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hd _ h.choose.2 _ U.2 hn) h.choose_spec i.2
  dsimp [g]
  rw [dif_pos h]
  have aux (A B : F) (e : A = B) (ha : i.val ∈ A.val) (hb : i.val ∈ B.val) :
      f A ⟨i, ha⟩ = f B ⟨i, hb⟩ := by
    subst B
    rfl
  exact aux h.choose U hu h.choose_spec i.2

theorem paint_avoiding {k n : Nat} (hn : 0 < n) (F : Finset (Finset (Fin k)))
    (hd : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V)
    (hs : ∀ U ∈ F, n+1 ≤ U.card)
    (V : Finset (Fin k)) (hv : ∀ U ∈ F, ¬ U ⊆ V) :
    ∃ g : Fin k → Fin (n+1), (∀ U ∈ F, ∀ b, ∃ i ∈ U, g i = b) ∧
      (∀ i ∈ V, g i ≠ 0) := by
  classical
  have hpt (U : F) : ∃ i ∈ U.val, i ∉ V := by
    by_contra h
    apply hv U U.2
    intro i hi
    by_contra hvi
    exact h ⟨i, hi, hvi⟩
  let p (U : F) := (hpt U).choose
  have hp (U : F) : p U ∈ U.val := (hpt U).choose_spec.1
  have hpV (U : F) : p U ∉ V := (hpt U).choose_spec.2
  have hc (U : F) : Fintype.card (Fin n) ≤ Fintype.card (U.val.erase (p U) : Finset (Fin k)) := by
    rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem (hp U)]
    have := hs U U.2
    omega
  let e (U : F) := Classical.choice (Function.Embedding.nonempty_of_card_le (hc U))
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f (U : F) (i : U.val) : Fin (n+1) :=
    if he : i.val = p U then 0
    else (Function.invFun (e U) ⟨i, mem_erase.mpr ⟨he, i.2⟩⟩).succ
  obtain ⟨g, hg, hg'⟩ := paint F hd f (Fin.succ ⟨0, hn⟩)
  refine ⟨g, ?_, ?_⟩
  · intro U hU b
    let A : F := ⟨U, hU⟩
    refine Fin.cases ?_ (fun c => ?_) b
    · exact ⟨p A, hp A, (hg A ⟨p A, hp A⟩).trans (dif_pos rfl)⟩
    · let i := e A c
      have hi := mem_erase.mp i.2
      refine ⟨i, hi.2, (hg A ⟨i, hi.2⟩).trans ?_⟩
      change (if h : i.val = p A then 0 else
        (Function.invFun (e A) ⟨i, mem_erase.mpr ⟨h, hi.2⟩⟩).succ) = c.succ
      rw [dif_neg hi.1, Function.leftInverse_invFun (e A).injective c]
  · intro i hi
    by_cases he : ∃ U : F, i ∈ U.val
    · obtain ⟨U, hU⟩ := he
      rw [hg U ⟨i, hU⟩]
      have hh : i ≠ p U := fun eq => hpV U (eq ▸ hi)
      simp only [f, dif_neg hh]
      exact Fin.succ_ne_zero _
    · rw [hg' i he]
      exact Fin.succ_ne_zero _

theorem palette_test {q k t : Nat} {x : W q k} (ht : t ≤ q)
    (g : Fin k → Fin t) (hs : t ≤ q+1-width x) :
    (¬ fits x (fun i => Fin.castLE ht (g i))) ↔
      0 < width x ∧ t = q+1-width x ∧ ∀ U ∈ core x, ∀ b, ∃ i ∈ U, g i = b := by
  classical
  let B : Finset (Fin q) := univ.image (Fin.castLE ht)
  have inj : Function.Injective (Fin.castLE ht) := fun _ _ h =>
    Fin.ext (congrArg (fun b : Fin q => b.val) h)
  have hc : B.card = t := by
    change (univ.image (Fin.castLE ht)).card = t
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have hy (i : Fin k) : Fin.castLE ht (g i) ∈ B := mem_image.mpr ⟨g i, mem_univ _, rfl⟩
  rw [obstruction_of_palette hy (hc.symm ▸ hs), hc]
  simp only [and_congr_right_iff]
  intro _ _
  constructor
  · intro h U hU b
    have hb : Fin.castLE ht b ∈ B := mem_image.mpr ⟨b, mem_univ _, rfl⟩
    obtain ⟨i, hi, he⟩ := mem_image.mp (h U hU hb)
    exact ⟨i, hi, inj he⟩
  · intro h U hU b hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    obtain ⟨i, hi, rfl⟩ := h U hU j
    exact mem_image.mpr ⟨i, hi, rfl⟩

theorem width_of_same_row {q k : Nat} {x z : W q k}
    (H : ∀ y, fits x y ↔ fits z y) : width x = width z := by
  have aux (x z : W q k) (H : ∀ y, fits x y ↔ fits z y) : width x ≤ width z := by
    by_contra hn
    have hw := width_le x
    let t := q+1-width x
    have ht : 0 < t := by dsimp [t]; omega
    have hq : t ≤ q := by dsimp [t]; omega
    have hz : t < q+1-width z := by dsimp [t]; omega
    have hg : ∃ g : Fin k → Fin t, ∀ U ∈ core x, ∀ b, ∃ i ∈ U, g i = b := by
      obtain ⟨n, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
      rw [h]
      by_cases hn' : n = 0
      · subst n
        refine ⟨fun _ => 0, fun U hU b => ?_⟩
        have hpos := core_size hU
        obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < U.card)
        exact ⟨i, hi, Subsingleton.elim _ _⟩
      · obtain ⟨g,hg,_⟩ := paint_avoiding (Nat.pos_of_ne_zero hn') (core x)
          (fun _ hU _ hV => core_disjoint hU hV)
          (fun U hU => by have := core_size hU; omega) ∅
          (fun U hU hsub => by
            have he := card_le_card hsub
            simp only [card_empty] at he
            have := core_size hU
            omega)
        exact ⟨g, hg⟩
    obtain ⟨g,hg⟩ := hg
    have hx' := (palette_test (x := x) hq g (Nat.le_refl _)).mpr ⟨by omega, rfl, hg⟩
    have hz' := (palette_test (x := z) hq g hz.le).mp (fun h => hx' ((H _).mpr h))
    omega
  exact le_antisymm (aux x z H) (aux z x fun y => (H y).symm)

theorem two_targets {q : Nat} {a b c d : Fin q} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Equiv.Perm (Fin q), p a = c ∧ p b = d := by
  classical
  let f (i : Bool) := if i then a else b
  let g (i : Bool) := if i then c else d
  have hf : Function.Injective f := by
    intro i j h
    cases i <;> cases j <;> simp_all [f, eq_comm]
  have hg : Function.Injective g := by
    intro i j h
    cases i <;> cases j <;> simp_all [g, eq_comm]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨p, hp true, hp false⟩

theorem core_containment {q k : Nat} (hq : 2 ≤ q) {x z : W q k}
    (H : ∀ y, fits x y ↔ fits z y) {V : Finset (Fin k)} (hV : V ∈ core z) :
    ∃ U ∈ core x, U ⊆ V := by
  classical
  have hw := width_of_same_row H
  have hz := width_le z
  have hpos : 0 < width z := by
    have := card_pos.mpr ⟨V, hV⟩
    rwa [card_core] at this
  by_cases hfull : width z = q
  · obtain ⟨a, _, rfl⟩ := mem_core.mp hV
    let zero : Fin q := ⟨0, by omega⟩
    let one : Fin q := ⟨1, by omega⟩
    have hone : one ≠ zero := by
      intro he
      have hh := congrArg Fin.val he
      change 1 = 0 at hh
      omega
    let y (i : Fin k) := if i ∈ cell z a then one else zero
    let c : Fin q := if a = zero then one else zero
    have hac : a ≠ c := by
      dsimp [c]
      split <;> rename_i h
      · exact h.symm ▸ Ne.symm hone
      · exact h
    obtain ⟨p, ha, _⟩ := two_targets hac (Ne.symm hone)
    have hzfit : fits z y := by
      refine ⟨p, ?_⟩
      intro i
      by_cases hi : z i = a
      · rw [hi, ha]
        change zero ≠ (if i ∈ cell z a then one else zero)
        rw [if_pos (mem_cell.mpr hi)]
        exact Ne.symm hone
      · change p (z i) ≠ (if i ∈ cell z a then one else zero)
        rw [if_neg (fun h => hi (mem_cell.mp h))]
        exact fun h => hi (p.injective (h.trans ha.symm))
    obtain ⟨p', hp'⟩ := (H y).mpr hzfit
    let b := p'.symm zero
    have hb' : p' b = zero := p'.apply_symm_apply zero
    have hxall : active x = univ := (active x).eq_univ_of_card
      (by rw [card_active, hw, hfull, Fintype.card_fin])
    refine ⟨cell x b, mem_core.mpr ⟨b, by simp [hxall], rfl⟩, ?_⟩
    intro i hi
    by_contra h
    exact hp' i (by rw [mem_cell.mp hi, hb']; exact (if_neg h).symm)
  · let n := q-width z
    have hn : 0 < n := by dsimp [n]; omega
    have ht : n+1 ≤ q := by dsimp [n]; omega
    have htZ : n+1 = q+1-width z := by dsimp [n]; omega
    have htX : n+1 = q+1-width x := by rw [hw, htZ]
    by_contra hv
    push Not at hv
    obtain ⟨g, hg, hg'⟩ := paint_avoiding hn (core x) (fun _ hU _ hV => core_disjoint hU hV)
      (fun U hU => by rw [htX]; exact core_size hU) V hv
    have hnx := (palette_test (x := x) ht g htX.le).mpr ⟨by omega, htX, hg⟩
    have hnz := (palette_test (x := z) ht g htZ.le).mp (fun h => hnx ((H _).mpr h))
    obtain ⟨i, hi, he⟩ := hnz.2.2 V hV 0
    exact hg' i hi he

theorem core_of_same_row {q k : Nat} (hq : 2 ≤ q) {x z : W q k}
    (H : ∀ y, fits x y ↔ fits z y) : core x = core z := by
  have aux (x z : W q k) (H : ∀ y, fits x y ↔ fits z y) : core x ⊆ core z := by
    intro U hU
    obtain ⟨V, hV, hVU⟩ := core_containment hq (fun y => (H y).symm) hU
    obtain ⟨U', hU', hUV⟩ := core_containment hq H hV
    have he : U' = U := by
      by_contra hn
      have hs := core_size hU'
      have hw := width_le x
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < U'.card)
      exact disjoint_left.mp (core_disjoint hU' hU hn) hi (hVU (hUV hi))
    exact (le_antisymm hVU (he ▸ hUV)) ▸ hV
  exact Subset.antisymm (aux x z H) (aux z x fun y => (H y).symm)

theorem perm_preserves_core {q k : Nat} (hq : 2 ≤ q) (x : W q k) (p : Equiv.Perm (Fin q)) :
    core (fun i => p (x i)) = core x := by
  apply core_of_same_row hq
  intro y
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨p.trans r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨p.symm.trans r, fun i => by simpa using hr i⟩

theorem core_three_colors {k : Nat} (hk : 4 ≤ k) (x : W 3 k) (i j : Fin k) :
    x i = x j ↔ i = j ∨ ∃ U ∈ core x, i ∈ U ∧ j ∈ U := by
  classical
  have hv := (valid_iff.mp (core_valid x)).2.2.2
  have hp : 0 < width x := by
    by_contra hn
    have hc : (core x).card = 0 := by rw [card_core]; omega
    rw [card_eq_zero.mp hc] at hv
    simp only [biUnion_empty, card_empty, Nat.sub_zero] at hv
    exact (by decide : ¬ 4 ≤ (3 : Nat).choose 2) (hk.trans hv)
  have hr : (((core x).biUnion id)ᶜ).card ≤ 1 := by
    rw [card_compl, Fintype.card_fin]
    apply hv.trans
    rw [card_core]
    exact (Nat.choose_le_choose 2 (by omega : 3-width x ≤ 2)).trans (by decide)
  constructor
  · intro he
    by_cases ha : x i ∈ active x
    · exact Or.inr ⟨cell x (x i), mem_core.mpr ⟨_, ha, rfl⟩, mem_cell.mpr rfl,
        mem_cell.mpr he.symm⟩
    · left
      have hi : i ∈ ((core x).biUnion id)ᶜ := by simp [active_cover, ha]
      have hj : j ∈ ((core x).biUnion id)ᶜ := by simp [active_cover, ← he, ha]
      by_contra hn
      have hs : {i,j} ⊆ ((core x).biUnion id)ᶜ := by simp [insert_subset_iff, hi, hj]
      have h := card_le_card hs
      rw [card_pair hn] at h
      omega
  · rintro (rfl | ⟨U, hU, hi, hj⟩)
    · rfl
    · obtain ⟨a, _, rfl⟩ := mem_core.mp hU
      exact (mem_cell.mp hi).trans (mem_cell.mp hj).symm

theorem relabel {q k : Nat} {x z : W q k} (H : ∀ i j, x i = x j ↔ z i = z j) :
    ∃ p : Equiv.Perm (Fin q), ∀ i, z i = p (x i) := by
  classical
  let r (a : Set.range x) : Fin k := a.2.choose
  have hr (a : Set.range x) : x (r a) = a.val := a.2.choose_spec
  let f (a : Set.range x) := z (r a)
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact (hr a).symm.trans (((H _ _).mpr h).trans (hr b))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
  refine ⟨p, fun i => ?_⟩
  let a : Set.range x := ⟨x i, ⟨i, rfl⟩⟩
  exact ((H i (r a)).mp (hr a).symm).trans (hp a).symm

theorem three_core_relabel {k : Nat} (hk : 4 ≤ k) {x z : W 3 k} (H : core x = core z) :
    ∃ p : Equiv.Perm (Fin 3), ∀ i, z i = p (x i) :=
  relabel fun i j => (core_three_colors hk x i j).trans
    (H.symm ▸ (core_three_colors hk z i j).symm)

theorem third_unique : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b →
    d ≠ a → d ≠ b → c = d := by decide

noncomputable def allCores (q k : Nat) : Finset (Finset (Finset (Fin k))) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.image (core (q := q) (k := k))

noncomputable def allRows (q k : Nat) : Finset (W q k → Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.image (row (q := q) (k := k))

noncomputable def allFamilies (q k : Nat) : Finset (Finset (Finset (Fin k))) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (valid q)

theorem image_cores (q k : Nat) : allCores q k = allFamilies q k := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ext F
  change F ∈ univ.image (core (q := q) (k := k)) ↔ F ∈ univ.filter (valid q)
  simp only [mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨x, h⟩ => h ▸ core_valid x, realize_core⟩

theorem image_card_le_of_fibers {A B C : Type} [Fintype A] [DecidableEq B] [DecidableEq C]
    (f : A → B) (g : A → C) (H : ∀ x z, g x = g z → f x = f z) :
    (univ.image f).card ≤ (univ.image g).card := by
  classical
  let r (b : univ.image f) : A := (mem_image.mp b.2).choose
  have hr (b : univ.image f) : f (r b) = b.val := (mem_image.mp b.2).choose_spec.2
  let h (b : univ.image f) : univ.image g := ⟨g (r b), mem_image_of_mem _ (mem_univ _)⟩
  have hh : Function.Injective h := by
    intro b c he
    exact Subtype.ext ((hr b).symm.trans ((H _ _ (congrArg Subtype.val he)).trans (hr c)))
  have hc := Fintype.card_le_of_injective h hh
  rwa [Fintype.card_coe, Fintype.card_coe] at hc

theorem card_rows (q k : Nat) (hq : 2 ≤ q) : (allRows q k).card = (allCores q k).card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold allRows allCores
  apply le_antisymm
  · apply image_card_le_of_fibers
    intro x z he
    funext y
    exact decide_eq_decide.mpr (fits_of_core_eq he y)
  · apply image_card_le_of_fibers
    intro x z he
    apply core_of_same_row hq
    intro y
    exact decide_eq_decide.mp (congrFun he y)

theorem three_count (k : Nat) (hk : 4 ≤ k) : 6*(allCores 3 k).card = 3^k+3 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let const (a : Fin 3) : W 3 k := fun _ => a
  let C := core (const 0)
  let fiber (F : Finset (Finset (Fin k))) := (univ : Finset (W 3 k)).filter (fun z => core z = F)
  let i0 : Fin k := ⟨0, (Nat.zero_lt_succ 3).trans_le hk⟩
  have hc : ∀ a, core (const a) = C := by
    intro a
    obtain ⟨p, hp⟩ := relabel (x := const 0) (z := const a) (fun i j => by simp [const])
    have he : const a = fun i => p ((const 0) i) := funext hp
    rw [he, perm_preserves_core (Nat.le_succ 2)]
  have hC : C ∈ allCores 3 k := mem_image.mpr ⟨const 0, mem_univ _, rfl⟩
  have hCfib : (fiber C).card = 3 := by
    have he : fiber C = univ.image const := by
      ext z
      simp only [fiber, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · intro hz
        obtain ⟨p,hp⟩ := three_core_relabel hk (x := const 0) (z := z) hz.symm
        exact ⟨p 0, funext fun i => (hp i).symm⟩
      · rintro ⟨a,rfl⟩
        exact hc a
    rw [he, card_image_of_injective _ (fun _ _ h => congrFun h i0), card_univ, Fintype.card_fin]
  have hOther (F : Finset (Finset (Fin k))) (hF : F ∈ allCores 3 k) (hn : F ≠ C) :
      (fiber F).card = 6 := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hF
    obtain ⟨j,hj⟩ : ∃ j, x i0 ≠ x j := by
      by_contra h
      push Not at h
      have he : x = const (x i0) := funext fun j => (h j).symm
      exact hn (he.symm ▸ hc (x i0))
    let act (p : Equiv.Perm (Fin 3)) : W 3 k := fun i => p (x i)
    have he : fiber (core x) = univ.image act := by
      ext z
      simp only [fiber, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · intro hz
        obtain ⟨p,hp⟩ := three_core_relabel hk hz.symm
        exact ⟨p, (funext hp).symm⟩
      · rintro ⟨p,rfl⟩
        exact perm_preserves_core (Nat.le_succ 2) x p
    have hi : Function.Injective act := by
      intro p r h
      have h0 := congrFun h i0
      have h1 := congrFun h j
      change p (x i0) = r (x i0) at h0
      change p (x j) = r (x j) at h1
      apply Equiv.ext
      intro a
      by_cases hA : a = x i0
      · simpa only [hA] using h0
      by_cases hB : a = x j
      · simpa only [hB] using h1
      exact third_unique _ _ _ _ (fun h => hj (p.injective h))
        (fun h => hA (p.injective h)) (fun h => hB (p.injective h))
        (fun h => hA (r.injective (h.trans h0)))
        (fun h => hB (r.injective (h.trans h1)))
    rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_perm, Fintype.card_fin] <;> rfl
  have hsum : (∑ F ∈ allCores 3 k, ((fiber F).card + if F = C then 3 else 0)) =
      ∑ _F ∈ allCores 3 k, 6 := by
    apply sum_congr rfl
    intro F hF
    by_cases he : F = C
    · subst F
      simp [hCfib]
    · simp [he, hOther F hF he]
  have hfib : (∑ F ∈ allCores 3 k, (fiber F).card) = 3^k := by
    change (∑ F ∈ univ.image (core (q := 3) (k := k)), (fiber F).card) = _
    rw [← card_eq_sum_card_image]
    simp [W, Fintype.card_fun]
  have hfixed : (∑ F ∈ allCores 3 k, (if F = C then 3 else 0 : Nat)) = 3 := by
    simp [hC]
  have htotal : (∑ _F ∈ allCores 3 k, (6 : Nat)) = 6*(allCores 3 k).card := by
    rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  rw [sum_add_distrib, hfib, hfixed, htotal] at hsum
  exact hsum.symm

theorem collision {q k : Nat} (hq : 4 ≤ q) (hk : q+2 ≤ k) :
    ∃ x z : W q k, (∀ y, fits x y ↔ fits z y) ∧
      ¬ ∃ p : Equiv.Perm (Fin q), ∀ i, z i = p (x i) := by
  classical
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let top : Fin q := ⟨q-1, by omega⟩
  let one : Fin q := ⟨1, by omega⟩
  let two : Fin q := ⟨2, by omega⟩
  let B : Finset (Fin k) := univ.filter (fun i : Fin k => i.val < 2)
  have hBt : B.card = 2 := by
    change (univ.filter (fun i : Fin k => i.val < 2)).card = 2
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
  have h1t : one ≠ top := by
    intro e
    have h : 1 = q-1 := congrArg Fin.val e
    omega
  have h2t : two ≠ top := by
    intro e
    have h : 2 = q-1 := congrArg Fin.val e
    omega
  have h21 : two ≠ one := by
    intro e
    have h : 2 = 1 := congrArg Fin.val e
    omega
  let word (b : Bool) (i : Fin k) : Fin q :=
    if 2 ≤ i.val then top else if i.val = 0 ∧ b = true then one else two
  have hmain (b : Bool) : cell (word b) top = Bᶜ := by
    ext i
    rw [mem_cell, mem_compl]
    by_cases h : 2 ≤ i.val
    · simp [B, word, h, Nat.not_lt.mpr h] <;> omega
    · simp [B, word, h, Nat.lt_of_not_ge h, ite_eq_iff, h1t, h2t] <;> omega
  have hbig (b : Bool) : q ≤ (cell (word b) top).card := by
    rw [hmain, card_compl, Fintype.card_fin, hBt]
    omega
  have hsmall (b : Bool) (a : Fin q) (ha : a.val < q-1) : (cell (word b) a).card ≤ a.val := by
    have hh : a ≠ top := by
      intro he
      have h : a.val = q-1 := congrArg Fin.val he
      omega
    have hlow {i : Fin k} (hi : i ∈ cell (word b) a) : i.val < 2 := by
      by_contra hn
      have h : 2 ≤ i.val := by omega
      exact hh ((mem_cell.mp hi).symm.trans (if_pos h))
    by_cases h : a = one
    · subst a
      have hs : cell (word b) one ⊆ {i0} := by
        intro i hi
        have hl := hlow hi
        have he := mem_cell.mp hi
        have hz : i.val = 0 := by
          by_contra hn
          exact h21 ((by simpa [word, Nat.not_le.mpr hl, hn] using he) : two = one)
        exact mem_singleton.mpr (Fin.ext hz)
      exact (card_le_card hs).trans (by simp [one])
    · have hm : (cell (word b) a).card ≤ 2 := by
        rw [← hBt]
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, hlow hi⟩
      by_cases h' : a = two
      · simpa [h', two] using hm
      · have he : cell (word b) a = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          have hl := hlow hi
          have he := mem_cell.mp hi
          change (if 2 ≤ i.val then top else if i.val = 0 ∧ b = true then one else two) = a at he
          rw [if_neg (Nat.not_le.mpr hl)] at he
          split at he
          · exact h he.symm
          · exact h' he.symm
        simp [he]
  have hcore (b : Bool) : core (word b) = {Bᶜ} := by
    have he (a : Fin q) (ha : q-1 ≤ a.val) : a = top := by
      apply Fin.ext
      change a.val = q-1
      have := a.isLt
      omega
    have hw := width_of_ordered_cells (word b) (Nat.sub_le q 1)
      (fun a ha => by rw [he a ha]; have := hbig b; omega) (hsmall b)
    have ht : top ∈ active (word b) := by
      apply mem_eligible.mpr
      have := hbig b
      omega
    ext U
    rw [mem_core, mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hc := mem_eligible.mp ha
      have hat : q-1 ≤ a.val := by
        by_contra hn
        have := hsmall b a (by omega)
        omega
      rw [he a hat, hmain]
    · rintro rfl
      exact ⟨top, ht, hmain b⟩
  refine ⟨word false, word true, fits_of_core_eq ((hcore false).trans (hcore true).symm), ?_⟩
  rintro ⟨p, hp⟩
  have h0 := hp i0
  have h1 := hp i1
  change one = p two at h0
  change two = p two at h1
  exact h21 (h1.trans h0.symm)

theorem solve (q k : Nat) (hq : 2 ≤ q) :
    allCores q k = allFamilies q k ∧ (allRows q k).card = (allFamilies q k).card ∧
      (q = 3 → 4 ≤ k → 6*(allRows q k).card = 3^k+3) ∧
      (4 ≤ q → q+2 ≤ k → ∃ x z : W q k, (∀ y, fits x y ↔ fits z y) ∧
        ¬ ∃ p : Equiv.Perm (Fin q), ∀ i, z i = p (x i)) := by
  refine ⟨image_cores q k, (card_rows q k hq).trans (congrArg Finset.card (image_cores q k)), ?_, collision⟩
  rintro rfl hk
  rw [card_rows 3 k hq]
  exact three_count k hk

end PEqualNP.Outside.L_lib_3309

theorem PEqualNP.Outside.L_lib_3309 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q k : Nat), 2 ≤ q →
  let W := Fin k → Fin q
  let cell := fun (x : W) (a : Fin q) => Finset.univ.filter (fun i => x i = a)
  let eligible := fun (x : W) (s : Nat) =>
    Finset.univ.filter (fun a => q+1-s ≤ (cell x a).card)
  let width := fun (x : W) =>
    ((Finset.range (q+1)).filter (fun s => s ≤ (eligible x s).card)).sup id
  let active := fun (x : W) => eligible x (width x)
  let coreOf := fun (x : W) => (active x).image (cell x)
  let fits := fun (x y : W) => ∃ p : Equiv.Perm (Fin q), ∀ i, p (x i) ≠ y i
  let families := Finset.univ.filter (fun F : Finset (Finset (Fin k)) =>
    F.card ≤ q ∧ (∀ U ∈ F, q+1-F.card ≤ U.card) ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
      k - (F.biUnion (fun U => U)).card ≤ (q-F.card).choose 2)
  let count := (Finset.univ.image (fun x : W => fun y : W => decide (fits x y))).card
  Finset.univ.image coreOf = families ∧ count = families.card ∧
    (q = 3 → 4 ≤ k → 6*count = 3^k+3) ∧
    (4 ≤ q → q+2 ≤ k → ∃ x z : W, (∀ y, fits x y ↔ fits z y) ∧
      ¬ ∃ p : Equiv.Perm (Fin q), ∀ i, z i = p (x i)) := by
  intro q k hq
  exact PEqualNP.Outside.L_lib_3309.solve q k hq
