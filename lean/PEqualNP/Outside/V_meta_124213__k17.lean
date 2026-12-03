import PEqualNP.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Order.Fin.Basic

namespace PEqualNP.Outside.V_meta_124213__k17

namespace Case26Resources

variable {α : Type} [DecidableEq α]

def Ready (stock : Finset (Finset α)) : Prop :=
  ∀ w ∈ stock, 1 < w.card →
    ∃ a ∈ stock, ∃ b ∈ stock, a ⊂ w ∧ b ⊂ w ∧ a ∪ b = w

def project (stock : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  stock.image (fun w => w.erase i)

theorem ready_project {stock : Finset (Finset α)} (h : Ready stock) (i : α) :
    Ready (project stock i) := by
  intro w hw hwc
  classical
  let pre := stock.filter fun x => x.erase i = w
  obtain ⟨u, hu, hmin⟩ := pre.exists_min_image Finset.card (by
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hw
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, he⟩⟩)
  obtain ⟨hus, hue⟩ := Finset.mem_filter.mp hu
  have huc : 1 < u.card := by
    rw [← hue] at hwc
    exact hwc.trans_le Finset.card_erase_le
  obtain ⟨a, ha, b, hb, hau, hbu, hab⟩ := h u hus huc
  have hproper (x) (hx : x ∈ stock) (hxu : x ⊂ u) : x.erase i ⊂ w := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hue ▸ Finset.erase_subset_erase i hxu.le, ?_⟩
    intro e
    exact (Finset.card_lt_card hxu).not_ge (hmin x (Finset.mem_filter.mpr ⟨hx, e⟩))
  refine ⟨a.erase i, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
    b.erase i, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hproper a ha hau, hproper b hb hbu, ?_⟩
  rw [← hue, ← hab]
  ext x
  simp only [Finset.mem_union, Finset.mem_erase]
  tauto

private theorem project_drop {stock : Finset (Finset α)} {i : α}
    (he : (∅ : Finset α) ∈ stock) (hi : {i} ∈ stock) :
    (project stock i).card + 1 ≤ stock.card := by
  have hsub : project stock i ⊆ project (stock.erase {i}) i := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    by_cases h : u = {i}
    · subst u
      exact Finset.mem_image.mpr ⟨∅, Finset.mem_erase.mpr ⟨by simp, he⟩, by simp⟩
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨h, hu⟩, rfl⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have herr := Finset.card_erase_add_one hi
  omega

theorem project_drop_composite {stock : Finset (Finset α)} {i : α}
    (h : Ready stock) (he : (∅ : Finset α) ∈ stock) (hi : {i} ∈ stock)
    (used : ∃ w ∈ stock, i ∈ w ∧ 1 < w.card) :
    (project stock i).card + 2 ≤ stock.card := by
  classical
  let needs := stock.filter fun w => i ∈ w ∧ 1 < w.card
  obtain ⟨w, hw, hmin⟩ := needs.exists_min_image Finset.card (by
    obtain ⟨u, hu, hui, huc⟩ := used
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hui, huc⟩⟩)
  obtain ⟨hws, _, hwc⟩ := Finset.mem_filter.mp hw
  obtain ⟨a, ha, b, hb, haw, hbw, hab⟩ := h w hws hwc
  have hsingle (x) (hx : x ∈ stock) (hxw : x ⊂ w) (hix : i ∈ x) : x = {i} := by
    have hl : ¬1 < x.card := fun hc =>
      (Finset.card_lt_card hxw).not_ge (hmin x (Finset.mem_filter.mpr ⟨hx, hix, hc⟩))
    have hsub : {i} ⊆ x := Finset.singleton_subset_iff.mpr hix
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using Nat.le_of_not_gt hl)).symm
  have hpeer : ∃ p ∈ stock, p ⊂ w ∧ p.erase i = w.erase i := by
    have hiab : i ∈ a ∨ i ∈ b := Finset.mem_union.mp (hab ▸ (Finset.mem_filter.mp hw).2.1)
    rcases hiab with hia | hib
    · refine ⟨b, hb, hbw, ?_⟩
      rw [← hab, hsingle a ha haw hia]
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      tauto
    · refine ⟨a, ha, haw, ?_⟩
      rw [← hab, hsingle b hb hbw hib]
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      tauto
  obtain ⟨p, hp, hpw, hcollision⟩ := hpeer
  have hw₁ : w ≠ {i} := by
    intro e
    simp [e] at hwc
  let reduced := stock.erase w
  have hsub : project stock i ⊆ project reduced i := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    by_cases h : v = w
    · subst v
      exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpw.ne, hp⟩, hcollision⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨h, hv⟩, rfl⟩
  have hwe : (∅ : Finset α) ≠ w := by
    intro e
    simp [← e] at hwc
  have hdrop := project_drop
    (Finset.mem_erase.mpr ⟨hwe, he⟩) (Finset.mem_erase.mpr ⟨hw₁.symm, hi⟩)
  have hcard := Finset.card_le_card hsub
  have herr := Finset.card_erase_add_one hws
  dsimp [reduced] at hcard
  omega

theorem ready_filter {stock : Finset (Finset α)} (h : Ready stock)
    (allowed : Finset α → Prop) [DecidablePred allowed]
    (down : ∀ {a w}, a ⊆ w → allowed w → allowed a) :
    Ready (stock.filter allowed) := by
  intro w hw hcard
  obtain ⟨hws, hwa⟩ := Finset.mem_filter.mp hw
  obtain ⟨a, ha, b, hb, haw, hbw, hab⟩ := h w hws hcard
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, down haw.le hwa⟩,
    b, Finset.mem_filter.mpr ⟨hb, down hbw.le hwa⟩, haw, hbw, hab⟩

def inputs : List Nat := [1, 2, 4, 8, 16, 32, 64]
def targets : List Nat := [10, 29, 41, 101]
def auxiliary : List Nat :=
  [5, 9, 12, 13, 17, 20, 21, 24, 25, 28, 33, 36, 37, 40, 65, 68, 69, 96, 97, 100]

def canJoin (stock : List Nat) (word : Nat) : Bool :=
  let proper := stock.filter (fun x => x != word && x &&& word == x)
  proper.any (fun a => proper.any (fun b => a ||| b == word))

def readyWords (extras : List Nat) : Bool :=
  (targets ++ extras).all (canJoin (inputs ++ targets ++ extras))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem quotient_three_impossible :
    ((List.range 4).flatMap (fun n => auxiliary.sublistsLen n)).all
      (fun extras => !readyWords extras) = true := by decide +kernel

private theorem packed_universe :
    (List.range 128).all (fun x =>
      !(targets.any (fun t => x &&& t == x)) ||
        (0 :: inputs ++ targets ++ auxiliary).contains x) = true := by decide +kernel

theorem quotient_bound (stock : Finset Nat)
    (base : ∀ x ∈ 0 :: inputs ++ targets, x ∈ stock)
    (bounded : ∀ x ∈ stock, x < 128)
    (useful : ∀ x ∈ stock, x ∈ 0 :: inputs ∨ ∃ t ∈ targets, x &&& t = x)
    (ready : ∀ x ∈ stock, x ∉ 0 :: inputs →
      ∃ a ∈ stock, ∃ b ∈ stock, a ≠ x ∧ b ≠ x ∧
        a &&& x = a ∧ b &&& x = b ∧ a ||| b = x) :
    16 ≤ stock.card := by
  classical
  by_contra! small
  let roots := 0 :: inputs ++ targets
  let extra := auxiliary.filter fun x => decide (x ∈ stock)
  have roots_card : roots.toFinset.card = 12 := by decide +kernel
  have extra_nodup : extra.Nodup := List.Nodup.filter _ (by decide : auxiliary.Nodup)
  have split : stock \ roots.toFinset = extra.toFinset := by
    ext x
    simp only [Finset.mem_sdiff, List.mem_toFinset, extra, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨?_, hx⟩
      rcases useful x hx with h | ⟨t, ht, he⟩
      · exact (hn (List.mem_append.mpr (Or.inl h))).elim
      have check := List.all_eq_true.mp packed_universe x (List.mem_range.mpr (bounded x hx))
      have yes : targets.any (fun t => x &&& t == x) = true :=
        List.any_eq_true.mpr ⟨t, ht, beq_iff_eq.mpr he⟩
      have inAll : x ∈ roots ++ auxiliary := by
        simpa only [yes, Bool.not_true, Bool.false_or, List.contains_iff_mem] using check
      exact (List.mem_append.mp inAll).resolve_left hn
    · rintro ⟨ha, hx⟩
      have hd : auxiliary.all (fun x => !roots.contains x) = true := by decide +kernel
      have hnr := List.all_eq_true.mp hd x ha
      exact ⟨hx, by simpa [List.contains_iff_mem] using hnr⟩
  have size := Finset.card_sdiff_add_card_eq_card (s := roots.toFinset) (t := stock)
    (fun x hx => base x (List.mem_toFinset.mp hx))
  rw [split, List.toFinset_card_of_nodup extra_nodup, roots_card] at size
  have in_choices : extra ∈ (List.range 4).flatMap (fun n => auxiliary.sublistsLen n) :=
    List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (by omega),
      List.mem_sublistsLen_self List.filter_sublist⟩
  have no := List.all_eq_true.mp quotient_three_impossible extra in_choices
  have cover (x) (hx : x ∈ stock) (hn : x ≠ 0) : x ∈ inputs ++ targets ++ extra := by
    by_cases hr : x ∈ roots
    · exact List.mem_append.mpr (Or.inl
        ((List.mem_cons.mp hr).resolve_left hn))
    · have h' : x ∈ stock \ roots.toFinset :=
        Finset.mem_sdiff.mpr ⟨hx, by simpa using hr⟩
      rw [split] at h'
      simp [List.mem_toFinset.mp h']
  have yes : readyWords extra = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have notInput : x ∉ 0 :: inputs := by
      intro hi
      rcases List.mem_append.mp hx with ht | he
      · have hd : targets.all (fun y => !(0 :: inputs).contains y) = true := by decide +kernel
        simpa [List.contains_iff_mem, hi] using List.all_eq_true.mp hd x ht
      · have he' : x ∈ stock \ roots.toFinset := by
          rw [split]
          exact List.mem_toFinset.mpr he
        exact (Finset.mem_sdiff.mp he').2 (List.mem_toFinset.mpr
          (List.mem_append.mpr (Or.inl hi)))
    have hxStock : x ∈ stock := by
      rcases List.mem_append.mp hx with ht | he
      · exact base x (by simp [ht])
      · exact of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨a, ha, b, hb, han, hbn, hal, hbl, hab⟩ := ready x hxStock notInput
    have ha₀ : a ≠ 0 := fun e => hbn (by simpa [e] using hab)
    have hb₀ : b ≠ 0 := fun e => han (by simpa [e] using hab)
    exact List.any_eq_true.mpr ⟨a, List.mem_filter.mpr ⟨cover a ha ha₀, by simp [han, hal]⟩,
      List.any_eq_true.mpr ⟨b, List.mem_filter.mpr ⟨cover b hb hb₀, by simp [hbn, hbl]⟩,
        beq_iff_eq.mpr hab⟩⟩
  simp [yes] at no

def kept : List Nat := [0, 1, 3, 4, 5, 7, 9]
def rawTargets : List (Finset Nat) :=
  [{1, 4, 6}, {0, 10}, {0, 4, 6, 7, 10}, {3, 11},
   {0, 3, 4, 5, 6, 10, 11}, {0, 3, 7, 9, 10, 11}]
def quotientTargets : List (Finset Nat) :=
  [{1, 4}, {0, 3, 4, 5}, {0, 4, 7}, {0, 3, 7, 9}]

private def packWith (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => packWith f n ||| (if f n then 2^n else 0)

private theorem packWith_bit (f : Nat → Bool) (n i : Nat) :
    (packWith f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [packWith]
  | succ n ih =>
    rw [packWith, Nat.testBit_or, ih]
    rcases Nat.lt_trichotomy i n with h | h | h
    · have h1 : i < n+1 := by omega
      have h2 : n ≠ i := by omega
      cases f n <;> simp [h, h1, h2]
    · subst i
      cases f n <;> simp
    · have h1 : ¬ i < n+1 := by omega
      have h0 : ¬ i < n := by omega
      cases f n <;> simp [h1, h0, h.ne]

def pack (w : Finset Nat) : Nat :=
  packWith (fun i => decide (kept[i]?.getD 0 ∈ w)) kept.length

private theorem pack_union (a b : Finset Nat) : pack (a ∪ b) = pack a ||| pack b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pack, packWith_bit, Finset.mem_union, Nat.testBit_or]
  by_cases ha : kept[i]?.getD 0 ∈ a <;> by_cases hb : kept[i]?.getD 0 ∈ b <;>
    simp [ha, hb]

private theorem pack_mono {a b : Finset Nat} (h : a ⊆ b) : pack a &&& pack b = pack a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, pack, packWith_bit]
  by_cases hi : kept[i]?.getD 0 ∈ a
  · simp [hi, h hi]
  · simp [hi]

private theorem pack_inj {a b : Finset Nat} (ha : a ⊆ kept.toFinset)
    (hb : b ⊆ kept.toFinset) (he : pack a = pack b) : a = b := by
  ext x
  by_cases hx : x ∈ kept.toFinset
  · obtain ⟨i, hi, hix⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    have bit := congrArg (fun n => n.testBit i) he
    simpa [pack, packWith_bit, hi, List.getElem?_eq_getElem hi, hix] using bit
  · exact ⟨fun h => (hx (ha h)).elim, fun h => (hx (hb h)).elim⟩

def erasures (w : Finset Nat) : Finset Nat :=
  ((((w.erase 10).erase 11).erase 6).erase 2).erase 8

theorem raw_support_lower (stock : Finset (Finset Nat))
    (ready : Ready stock) (empty : ∅ ∈ stock)
    (roots : ∀ i < 12, ({i} : Finset Nat) ∈ stock)
    (required : ∀ w ∈ rawTargets, w ∈ stock) : 24 ≤ stock.card := by
  let s1 := project stock 10
  let s2 := project s1 11
  let s3 := project s2 6
  let s4 := project s3 2
  let s5 := project s4 8
  have lift {s : Finset (Finset Nat)} {w : Finset Nat} (h : w ∈ s) (i : Nat) :
      w.erase i ∈ project s i := Finset.mem_image.mpr ⟨w, h, rfl⟩
  have empty_step {s : Finset (Finset Nat)} (h : ∅ ∈ s) (i : Nat) :
      ∅ ∈ project s i := by simpa using lift h i
  have root_step {s : Finset (Finset Nat)} {x i : Nat} (h : ({x} : Finset Nat) ∈ s)
      (hne : x ≠ i) : ({x} : Finset Nat) ∈ project s i := by
    simpa [Finset.erase_eq_of_notMem (by simpa using hne.symm : i ∉ ({x} : Finset Nat))]
      using lift h i
  have e1 : ∅ ∈ s1 := empty_step empty 10
  have e2 : ∅ ∈ s2 := empty_step e1 11
  have e3 : ∅ ∈ s3 := empty_step e2 6
  have e4 : ∅ ∈ s4 := empty_step e3 2
  have r1 := ready_project ready 10
  have r2 := ready_project r1 11
  have r3 := ready_project r2 6
  have r4 := ready_project r3 2
  have r5 := ready_project r4 8
  have q1 : s1.card + 2 ≤ stock.card :=
    project_drop_composite ready empty (roots 10 (by decide))
      ⟨{0, 10}, required _ (by decide), by decide, by decide⟩
  have q2 : s2.card + 2 ≤ s1.card :=
    project_drop_composite r1 e1 (root_step (roots 11 (by decide)) (by decide))
      ⟨({3, 11} : Finset Nat).erase 10, lift (required _ (by decide)) 10, by decide, by decide⟩
  have q3 : s3.card + 2 ≤ s2.card :=
    project_drop_composite r2 e2
      (root_step (root_step (roots 6 (by decide)) (by decide)) (by decide))
      ⟨(({1, 4, 6} : Finset Nat).erase 10).erase 11,
        lift (lift (required _ (by decide)) 10) 11, by decide, by decide⟩
  have q4 : s4.card + 1 ≤ s3.card :=
    project_drop e3
      (root_step (root_step (root_step (roots 2 (by decide)) (by decide)) (by decide)) (by decide))
  have q5 : s5.card + 1 ≤ s4.card :=
    project_drop e4 (root_step (root_step (root_step (root_step (roots 8 (by decide))
      (by decide)) (by decide)) (by decide)) (by decide))
  have survives {w : Finset Nat} (h : w ∈ stock) : erasures w ∈ s5 :=
    lift (lift (lift (lift (lift h 10) 11) 6) 2) 8
  let allowed (w : Finset Nat) := ∃ t ∈ quotientTargets, w ⊆ t
  classical
  let useful := s5.filter allowed
  have useful_ready : Ready useful :=
    ready_filter r5 allowed (fun h ⟨t, ht, hw⟩ => ⟨t, ht, h.trans hw⟩)
  have known : ∀ w ∈ useful, w ⊆ kept.toFinset := by
    intro w hw
    obtain ⟨t, ht, sub⟩ := (Finset.mem_filter.mp hw).2
    have all : ∀ t ∈ quotientTargets, t ⊆ kept.toFinset := by decide +kernel
    exact sub.trans (all t ht)
  have target_live (t) (ht : t ∈ quotientTargets) : t ∈ useful := by
    have includes : ∀ t ∈ quotientTargets, t ∈ rawTargets.map erasures := by decide +kernel
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (includes t ht)
    exact Finset.mem_filter.mpr ⟨survives (required w hw), erasures w, ht, Finset.Subset.rfl⟩
  have root_live (x) (hx : x ∈ kept) : ({x} : Finset Nat) ∈ useful := by
    have under : ∀ x ∈ kept, x < 12 := by decide +kernel
    have stay : ∀ x ∈ kept, erasures ({x} : Finset Nat) = {x} := by decide +kernel
    have allow : ∀ x ∈ kept, ∃ t ∈ quotientTargets, ({x} : Finset Nat) ⊆ t := by decide +kernel
    exact Finset.mem_filter.mpr ⟨stay x hx ▸ survives (roots x (under x hx)), allow x hx⟩
  have empty_live : (∅ : Finset Nat) ∈ useful :=
    Finset.mem_filter.mpr
      ⟨empty_step e4 8, {1, 4}, by decide +kernel, Finset.empty_subset _⟩
  have packedCard : 16 ≤ (useful.image pack).card := by
    apply quotient_bound
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Finset.mem_image.mpr ⟨∅, empty_live, by decide +kernel⟩
      rcases List.mem_append.mp hx with hx | hx
      · have h : inputs = kept.map (fun i => pack {i}) := by decide +kernel
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (h ▸ hx)
        exact Finset.mem_image.mpr ⟨{i}, root_live i hi, rfl⟩
      · have h : targets = quotientTargets.map pack := by decide +kernel
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (h ▸ hx)
        exact Finset.mem_image.mpr ⟨t, target_live t ht, rfl⟩
    · intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      change pack w < 2 ^ kept.length
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      simp [pack, packWith_bit, show ¬i < kept.length from Nat.not_lt.mpr hi]
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t, ht, hsub⟩ := (Finset.mem_filter.mp hw).2
      have eq : targets = quotientTargets.map pack := by decide +kernel
      have listed : pack t ∈ targets := eq ▸ List.mem_map.mpr ⟨t, ht, rfl⟩
      exact Or.inr ⟨pack t, listed, pack_mono hsub⟩
    · intro x hx hni
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hc : 1 < w.card := by
        by_contra! small
        rcases Nat.eq_zero_or_pos w.card with h0 | hp
        · have h := Finset.card_eq_zero.mp h0
          exact hni (by rw [h]; exact List.mem_cons.mpr (Or.inl (by decide +kernel)))
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : w.card = 1)
          have hi := List.mem_toFinset.mp (known _ hw (Finset.mem_singleton_self i))
          apply hni ∘ List.mem_cons.mpr ∘ Or.inr
          rw [show inputs = kept.map (fun i => pack {i}) from by decide +kernel]
          exact List.mem_map.mpr ⟨i, hi, rfl⟩
      obtain ⟨a, ha, b, hb, haw, hbw, hab⟩ := useful_ready w hw hc
      exact ⟨pack a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        pack b, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
        fun e => haw.ne (pack_inj (known a ha) (known w hw) e),
        fun e => hbw.ne (pack_inj (known b hb) (known w hw) e),
        pack_mono haw.le, pack_mono hbw.le, by rw [← pack_union, hab]⟩
  have bound := packedCard.trans
    (Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset allowed s5)))
  omega

def pairFamily : List (Nat × Nat) :=
  [(258048, 21463119103), (2130976705, 63266860735),
   (4363141380, 68719418495), (17452565567, 34913257504)]

def supportPairs : List (Finset Nat × Finset Nat) :=
  [({2}, {0, 4, 6, 7, 10}), ({1, 4, 6}, {0, 3, 7, 9, 10, 11}),
   ({8}, {0, 3, 4, 5, 6, 10, 11}), ({0, 10}, {3, 11})]

def expand (s : Finset Nat) : Nat :=
  packWith (fun k => decide (k / 6 % 6 ∈ s ∨ 6 + k % 6 ∈ s)) 36

theorem expand_cell (s : Finset Nat) (r c : Nat) (hr : r < 6) (hc : c < 6) :
    (expand s).testBit (6*r+c) = decide (r ∈ s ∨ 6+c ∈ s) := by
  have hb : 6*r+c < 36 := by omega
  have hrow : (6*r+c)/6 % 6 = r := by omega
  have hcol : (6*r+c)%6 = c := by omega
  simp [expand, packWith_bit, hb, hrow, hcol]

theorem expand_zero {s : Finset Nat} (range : s ⊆ Finset.range 12) :
    expand s = 0 ↔ s = ∅ := by
  constructor
  · intro hz
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hx12 := Finset.mem_range.mp (range hx)
    by_cases hr : x < 6
    · have bit := expand_cell s x 0 hr (by decide)
      simp [hz, hx] at bit
    · have hc : x - 6 < 6 := by omega
      have hx' : 6 + (x - 6) ∈ s := by rwa [show 6 + (x - 6) = x by omega]
      have bit := expand_cell s 0 (x - 6) (by decide) hc
      simp [hz, hx'] at bit
  · rintro rfl
    decide +kernel

private theorem expand_recovers {s t : Finset Nat}
    (hs : s ⊆ Finset.range 12) (ht : t ⊆ Finset.range 12)
    (r c : Nat) (hr : r < 6) (hc : c < 6) (nr : r ∉ t) (nc : 6+c ∉ t)
    (eq : expand s = expand t) : s = t := by
  have cells (i j : Nat) (hi : i < 6) (hj : j < 6) :
      (i ∈ s ∨ 6+j ∈ s) ↔ (i ∈ t ∨ 6+j ∈ t) := by
    have h := (expand_cell s i j hi hj).symm.trans
      ((congrArg (fun x : Nat => x.testBit (6*i+j)) eq).trans (expand_cell t i j hi hj))
    exact decide_eq_decide.mp h
  have absent : r ∉ s ∧ 6+c ∉ s := by
    have e := cells r c hr hc
    simpa [nr, nc] using e
  ext x
  by_cases hx : x < 12
  · by_cases hx' : x < 6
    · simpa [nc, absent.2] using cells x c hx' hc
    · have hc' : x-6 < 6 := by omega
      have e : 6+(x-6) = x := by omega
      simpa [e, nr, absent.1] using cells r (x-6) hr hc'
  · exact ⟨fun h => (hx (Finset.mem_range.mp (hs h))).elim,
      fun h => (hx (Finset.mem_range.mp (ht h))).elim⟩

private theorem expandPair_eq {s t a b : Finset Nat}
    (hs : s ⊆ Finset.range 12) (ht : t ⊆ Finset.range 12) (ab : (a,b) ∈ supportPairs)
    (e : (expand s, expand t) = (expand a, expand b)) : (s,t) = (a,b) := by
  have admissible : ∀ p ∈ supportPairs, p.1 ⊆ Finset.range 12 ∧ p.2 ⊆ Finset.range 12 ∧
      (∃ r ∈ List.range 6, ∃ c ∈ List.range 6, r ∉ p.1 ∧ 6+c ∉ p.1) ∧
      (∃ r ∈ List.range 6, ∃ c ∈ List.range 6, r ∉ p.2 ∧ 6+c ∉ p.2) := by decide +kernel
  obtain ⟨ha, hb, ⟨ra, hra, ca, hca, rna, cna⟩, ⟨rb, hrb, cb, hcb, rnb, cnb⟩⟩ := admissible _ ab
  have eq1 := expand_recovers hs ha ra ca (List.mem_range.mp hra) (List.mem_range.mp hca) rna cna
    (congrArg Prod.fst e)
  have eq2 := expand_recovers ht hb rb cb (List.mem_range.mp hrb) (List.mem_range.mp hcb) rnb cnb
    (congrArg Prod.snd e)
  rw [eq1, eq2]

private theorem expandedFamily : pairFamily = supportPairs.map (fun (a,b) => (expand a, expand b)) := by
  decide +kernel

theorem supports_of_pair {s t : Finset Nat}
    (hs : s ⊆ Finset.range 12) (ht : t ⊆ Finset.range 12)
    (pair : (expand s, expand t) ∈ pairFamily) : (s,t) ∈ supportPairs := by
  obtain ⟨⟨a,b⟩, ab, e⟩ := List.mem_map.mp (expandedFamily ▸ pair)
  simpa only [expandPair_eq hs ht ab e.symm] using ab

def pureProducts : List Nat := pairFamily.map (fun (a, b) => a &&& b)
def table : Nat := 5340740645

theorem pure_obstruction :
    table.testBit 0 = true ∧ table.testBit 7 = false ∧
      pureProducts.all (fun word => !word.testBit 0 || word.testBit 7) = true := by
  decide +kernel

def mixedCandidates : List Nat :=
  pairFamily.flatMap fun (a, b) => pureProducts.flatMap fun pure =>
    [a &&& b, (a ||| pure) &&& b, a &&& (b ||| pure), (a ||| pure) &&& (b ||| pure)]

theorem one_mix_impossible : mixedCandidates.length = 64 ∧ table ∉ mixedCandidates := by
  decide +kernel

structure GateData (n : Nat) where
  input : Finset (Fin n)
  isOr : Fin n → Bool
  left : Fin n → Fin n
  right : Fin n → Fin n
  support : Fin n → Finset Nat
  raw : Fin n → Nat
  value : Fin n → Nat
  earlier : ∀ w ∉ input, left w < w ∧ right w < w
  input_value : ∀ w ∈ input, value w = raw w
  input_small : ∀ w ∈ input, (support w).card ≤ 1
  support_range : ∀ w, support w ⊆ (Finset.range 12)
  raw_zero : ∀ w, raw w = 0 ↔ support w = ∅
  or_support : ∀ w ∉ input, isOr w = true → support w = support (left w) ∪ support (right w)
  and_support : ∀ w ∉ input, isOr w = false → support w = support (left w) ∩ support (right w)
  or_raw : ∀ w ∉ input, isOr w = true → raw w = raw (left w) ||| raw (right w)
  or_value : ∀ w ∉ input, isOr w = true → value w = value (left w) ||| value (right w)
  and_value : ∀ w ∉ input, isOr w = false → value w = value (left w) &&& value (right w)

namespace GateData

variable {n : Nat} (D : GateData n)

def prod (w : Fin n) : Prop :=
  w ∉ D.input ∧ D.isOr w = false ∧ (D.raw (D.left w) ≠ 0 ∨ D.raw (D.right w) ≠ 0)

def join (w : Fin n) : Prop :=
  w ∉ D.input ∧ D.isOr w = true ∧ D.raw (D.left w) ≠ 0 ∧ D.raw (D.right w) ≠ 0

def mix (w : Fin n) : Prop :=
  w ∉ D.input ∧ D.isOr w = true ∧
    ((D.raw (D.left w) = 0 ∧ D.raw (D.right w) ≠ 0) ∨
     (D.raw (D.left w) ≠ 0 ∧ D.raw (D.right w) = 0))

def zero (w : Fin n) : Prop := w ∉ D.input ∧ D.raw w = 0 ∧ ¬ D.prod w

def good (word : Nat) : Prop := word.testBit 0 = true → word.testBit 7 = true

private theorem good_or {a b : Nat} (ha : good a) (hb : good b) : good (a ||| b) := by
  simp only [good, Nat.testBit_or, Bool.or_eq_true]
  exact Or.imp ha hb

private theorem good_and {a b : Nat} (ha : good a) (hb : good b) : good (a &&& b) := by
  simp only [good, Nat.testBit_and, Bool.and_eq_true]
  exact And.imp ha hb

private theorem good_pure {x : Nat} (h : x ∈ pureProducts) : good x := by
  have hx := List.all_eq_true.mp pure_obstruction.2.2 x h
  intro ha
  simpa [ha] using hx

private theorem raw_nonzero_of_pair {a b : Nat} (h : (a, b) ∈ pairFamily) : a ≠ 0 ∧ b ≠ 0 := by
  have hnn : ∀ p ∈ pairFamily, p.1 ≠ 0 ∧ p.2 ≠ 0 := by decide +kernel
  exact hnn _ h

variable (pairs : ∀ w, D.prod w → (D.raw (D.left w), D.raw (D.right w)) ∈ pairFamily)
variable (disj : ∀ w, D.prod w → D.support (D.left w) ∩ D.support (D.right w) = ∅)

include disj in
theorem and_zero {w : Fin n} (hi : w ∉ D.input) (op : D.isOr w = false) : D.raw w = 0 := by
  rw [D.raw_zero, D.and_support w hi op]
  by_cases hp : D.prod w
  · exact disj w hp
  · have hz : D.raw (D.left w) = 0 ∧ D.raw (D.right w) = 0 := by
      simpa [prod, hi, op] using hp
    rw [(D.raw_zero _).mp hz.1]
    simp

include pairs disj in
theorem no_mix_prefix (w : Fin n) (none : ∀ v ≤ w, ¬ D.mix v) :
    (D.raw w ≠ 0 → D.value w = D.raw w) ∧ (D.raw w = 0 → good (D.value w)) := by
  induction w using (measure (fun v : Fin n => v.val)).wf.induction with
  | h w ih =>
    by_cases hi : w ∈ D.input
    · rw [D.input_value w hi]
      exact ⟨fun _ => rfl, fun hz => by simp [good, hz]⟩
    obtain ⟨hl, hr⟩ := D.earlier w hi
    obtain ⟨lan, laz⟩ := ih (D.left w) hl (fun v h => none v (h.trans hl.le))
    obtain ⟨ran, raz⟩ := ih (D.right w) hr (fun v h => none v (h.trans hr.le))
    cases op : D.isOr w
    · have hw := D.and_zero disj hi op
      refine ⟨fun h => (h hw).elim, fun _ => ?_⟩
      rw [D.and_value w hi op]
      by_cases hp : D.prod w
      · have p := pairs w hp
        obtain ⟨hna, hnb⟩ := raw_nonzero_of_pair p
        rw [lan hna, ran hnb]
        exact good_pure (List.mem_map.mpr ⟨_, p, rfl⟩)
      · have hz : D.raw (D.left w) = 0 ∧ D.raw (D.right w) = 0 := by
          simpa [prod, hi, op] using hp
        exact good_and (laz hz.1) (raz hz.2)
    · rw [D.or_value w hi op, D.or_raw w hi op]
      have hz : D.raw (D.left w) ||| D.raw (D.right w) = 0 ↔
          D.raw (D.left w) = 0 ∧ D.raw (D.right w) = 0 := Nat.or_eq_zero_iff
      refine ⟨fun hn => ?_, fun h => good_or (laz (hz.mp h).1) (raz (hz.mp h).2)⟩
      have hm := none w le_rfl
      have both : D.raw (D.left w) ≠ 0 ∧ D.raw (D.right w) ≠ 0 := by
        simp only [mix, hi, op, not_false_eq_true, true_and] at hm
        rw [ne_eq, hz, not_and_or] at hn
        tauto
      rw [lan both.1, ran both.2]

include pairs disj in
private theorem pure_output {out : Fin n} (hout : D.raw out = 0) (hvalue : D.value out = table)
    (none : ∀ v, ¬ D.mix v) : False := by
  have goodOut := (D.no_mix_prefix pairs disj out (fun v _ => none v)).2 hout
  rw [hvalue] at goodOut
  have obs := goodOut pure_obstruction.1
  rw [pure_obstruction.2.1] at obs
  contradiction

include disj in
private theorem single_mix_nonzero (m : Fin n) (extra : Nat)
    (unique : ∀ w, D.mix w → w = m)
    (atMix : D.value m = D.raw m ||| extra) (w : Fin n) (hn : D.raw w ≠ 0) :
    D.value w = D.raw w ∨ D.value w = D.raw w ||| extra := by
  induction w using (measure (fun w : Fin n => w.val)).wf.induction with
  | h w ih =>
    by_cases hi : w ∈ D.input
    · exact Or.inl (D.input_value w hi)
    cases op : D.isOr w
    · exact (hn (D.and_zero disj hi op)).elim
    by_cases hm : D.mix w
    · rw [unique w hm]
      exact Or.inr atMix
    have o := D.or_raw w hi op
    have ha : D.raw (D.left w) ≠ 0 ∧ D.raw (D.right w) ≠ 0 := by
      simp only [mix, hi, op, not_false_eq_true, true_and] at hm
      rw [o, ne_eq, Nat.or_eq_zero_iff, not_and_or] at hn
      tauto
    obtain ⟨ea, eb⟩ := D.earlier w hi
    rw [D.or_value w hi op, o]
    rcases ih (D.left w) ea ha.1 with h | h <;>
      rcases ih (D.right w) eb ha.2 with j | j <;> rw [h, j]
    · exact Or.inl rfl
    · exact Or.inr (by ac_rfl)
    · exact Or.inr (by ac_rfl)
    · exact Or.inr (by
        calc
          _ = (D.raw (D.left w) ||| D.raw (D.right w)) ||| (extra ||| extra) := by ac_rfl
          _ = _ := by rw [Nat.or_self])

private theorem candidate_mem {a b c x y : Nat}
    (pair : (a, b) ∈ pairFamily) (pure : c ∈ pureProducts)
    (hleft : x = a ∨ x = a ||| c) (hright : y = b ∨ y = b ||| c) :
    x &&& y ∈ mixedCandidates := by
  apply List.mem_flatMap.mpr
  refine ⟨(a,b), pair, List.mem_flatMap.mpr ⟨c, pure, ?_⟩⟩
  rcases hleft with rfl | rfl <;> rcases hright with rfl | rfl <;> simp

include pairs disj in
private theorem one_mix_output {out m : Fin n} (hout : D.raw out = 0)
    (hvalue : D.value out = table) (hm : D.mix m) (unique : ∀ w, D.mix w → w = m)
    (noZero : ∀ w, ¬ D.zero w) : False := by
  have output_prod : D.prod out := by
    by_contra h
    apply noZero out
    refine ⟨fun hi => ?_, hout, h⟩
    have e : table = 0 := hvalue.symm.trans ((D.input_value out hi).trans hout)
    exact (by decide : table ≠ 0) e
  have mleft (z : Fin n) (hz : D.raw z = 0) (early : z < m) :
      D.value z = 0 ∨ D.value z ∈ pureProducts := by
    by_cases hi : z ∈ D.input
    · exact Or.inl ((D.input_value z hi).trans hz)
    have pz : D.prod z := by
      by_contra np
      exact noZero z ⟨hi, hz, np⟩
    have p := pairs z pz
    obtain ⟨ha, hb⟩ := raw_nonzero_of_pair p
    obtain ⟨el, er⟩ := D.earlier z hi
    have before (v : Fin n) (hv : v < m) (j : Fin n) (hj : j ≤ v) : ¬ D.mix j :=
      fun h => (lt_of_le_of_lt hj hv).ne (unique j h)
    have ja := (D.no_mix_prefix pairs disj (D.left z) (before _ (el.trans early))).1 ha
    have jb := (D.no_mix_prefix pairs disj (D.right z) (before _ (er.trans early))).1 hb
    right
    rw [D.and_value z hi pz.2.1, ja, jb]
    exact List.mem_map.mpr ⟨_, p, rfl⟩
  have plain (v : Fin n) (hv : v < m) (hn : D.raw v ≠ 0) : D.value v = D.raw v :=
    (D.no_mix_prefix pairs disj v (fun j h hj => (lt_of_le_of_lt h hv).ne (unique j hj))).1 hn
  obtain ⟨hi, op, flags⟩ := hm
  obtain ⟨el, er⟩ := D.earlier m hi
  obtain ⟨c, cin, cv⟩ : ∃ c, (c = 0 ∨ c ∈ pureProducts) ∧ D.value m = D.raw m ||| c := by
    rw [D.or_value m hi op, D.or_raw m hi op]
    rcases flags with ⟨hz, hn⟩ | ⟨hn, hz⟩
    · exact ⟨_, mleft _ hz el, by rw [plain _ er hn, hz, Nat.zero_or, Nat.or_comm]⟩
    · exact ⟨_, mleft _ hz er, by rw [plain _ el hn, hz, Nat.or_zero]⟩
  have outPair := pairs out output_prod
  obtain ⟨ha, hb⟩ := raw_nonzero_of_pair outPair
  have readA := D.single_mix_nonzero disj m c unique cv (D.left out) ha
  have readB := D.single_mix_nonzero disj m c unique cv (D.right out) hb
  have targetHit : table ∈ mixedCandidates := by
    rw [← hvalue, D.and_value out output_prod.1 output_prod.2.1]
    rcases cin with rfl | cp
    · simp only [Nat.or_zero, or_self] at readA readB
      exact candidate_mem outPair (by decide +kernel : 77824 ∈ pureProducts)
        (Or.inl readA) (Or.inl readB)
    · exact candidate_mem outPair cp readA readB
  exact one_mix_impossible.2 targetHit

include disj in
private theorem support_origin (w : Fin n) (large : 1 < (D.support w).card) :
    ∃ v, D.join v ∧ D.support w = D.support v ∧
      D.support (D.left v) ⊂ D.support v ∧ D.support (D.right v) ⊂ D.support v := by
  induction w using (measure (fun v : Fin n => v.val)).wf.induction with
  | h w ih =>
    by_cases hi : w ∈ D.input
    · exact (large.not_ge (D.input_small w hi)).elim
    cases op : D.isOr w
    · have empty := (D.raw_zero w).mp (D.and_zero disj hi op)
      simp [empty] at large
    obtain ⟨el, er⟩ := D.earlier w hi
    have h := D.or_support w hi op
    by_cases eqL : D.support (D.left w) = D.support w
    · obtain ⟨v, hv, he, hl, hr⟩ := ih (D.left w) el (eqL ▸ large)
      exact ⟨v, hv, eqL.symm.trans he, hl, hr⟩
    by_cases eqR : D.support (D.right w) = D.support w
    · obtain ⟨v, hv, he, hl, hr⟩ := ih (D.right w) er (eqR ▸ large)
      exact ⟨v, hv, eqR.symm.trans he, hl, hr⟩
    have al : D.raw (D.left w) ≠ 0 := fun hz => eqR (by
      rw [h, (D.raw_zero _).mp hz, Finset.empty_union])
    have ar : D.raw (D.right w) ≠ 0 := fun hz => eqL (by
      rw [h, (D.raw_zero _).mp hz, Finset.union_empty])
    refine ⟨w, ⟨hi, op, al, ar⟩, rfl, ?_, ?_⟩
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨h ▸ Finset.subset_union_left, eqL⟩
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨h ▸ Finset.subset_union_right, eqR⟩

noncomputable def producers : Finset (Fin n) :=
  open Classical in Finset.univ.filter D.prod

noncomputable def joins : Finset (Fin n) :=
  open Classical in Finset.univ.filter D.join

noncomputable def mixes : Finset (Fin n) :=
  open Classical in Finset.univ.filter D.mix

noncomputable def zeros : Finset (Fin n) :=
  open Classical in Finset.univ.filter D.zero

include disj in
theorem join_lower (required : ∀ t ∈ rawTargets, ∃ w, D.support w = t) :
    11 ≤ D.joins.card := by
  classical
  let base := insert ∅ ((Finset.range 12).image (fun i => ({i} : Finset Nat)))
  let stock := base ∪ D.joins.image D.support
  have all_support (w) : D.support w ∈ stock := by
    by_cases h : 1 < (D.support w).card
    · obtain ⟨v, hv, eq, _, _⟩ := D.support_origin disj w h
      exact Finset.mem_union_right base
        (Finset.mem_image.mpr ⟨v, by simpa [joins] using hv, eq.symm⟩)
    have hs : (D.support w).card ≤ 1 := Nat.le_of_not_gt h
    rcases Nat.eq_zero_or_pos (D.support w).card with he | hp
    · simp [stock, base, Finset.card_eq_zero.mp he]
    · obtain ⟨i, eq⟩ := Finset.card_eq_one.mp (by omega : (D.support w).card = 1)
      have range := D.support_range w (eq ▸ Finset.mem_singleton_self i)
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, range, eq.symm⟩))
  have isReady : Ready stock := by
    intro t ht hc
    obtain hbase | hjoin := Finset.mem_union.mp ht
    · rcases Finset.mem_insert.mp hbase with rfl | hh
      · simp at hc
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hh
        simp at hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hjoin
    obtain ⟨v, hv, e, ha, hb⟩ := D.support_origin disj w hc
    exact ⟨D.support (D.left v), all_support _, D.support (D.right v), all_support _,
      e ▸ ha, e ▸ hb, (D.or_support v hv.1 hv.2.1).symm.trans e.symm⟩
  have lower : 24 ≤ stock.card := raw_support_lower stock isReady
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    (fun i hi => Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)))
    (fun t ht => by obtain ⟨w, rfl⟩ := required t ht; exact all_support w)
  have bcard : base.card ≤ 13 := by decide +kernel
  have upper : stock.card ≤ base.card + D.joins.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  omega

include pairs disj in
theorem remaining_lower (out : Fin n) (hout : D.raw out = 0) (hvalue : D.value out = table) :
    2 ≤ (D.mixes ∪ D.zeros).card := by
  classical
  by_contra! small
  have one := Finset.card_le_one.mp (show (D.mixes ∪ D.zeros).card ≤ 1 by omega)
  by_cases present : ∃ m, D.mix m
  · obtain ⟨m, hm⟩ := present
    have mm : m ∈ D.mixes ∪ D.zeros := by simp [mixes, hm]
    have uniq (w) (hw : D.mix w) : w = m :=
      one w (by simp [mixes, hw]) m mm
    have noZero (w) (hw : D.zero w) : False := by
      have e := one w (by simp [zeros, hw]) m mm
      have h := D.or_raw m hm.1 hm.2.1
      have hz : D.raw m = 0 := e ▸ hw.2.1
      rw [h, Nat.or_eq_zero_iff] at hz
      rcases hm.2.2 with hn | hn
      · exact hn.2 hz.2
      · exact hn.1 hz.1
    exact D.one_mix_output pairs disj hout hvalue hm uniq noZero
  · exact D.pure_output pairs disj hout hvalue (fun w h => present ⟨w, h⟩)

theorem partition :
    D.producers ∪ D.joins ∪ (D.mixes ∪ D.zeros) = Finset.univ \ D.input := by
  classical
  ext w
  simp only [Finset.mem_union, producers, joins, mixes, zeros, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ((hp | hj) | hm | hz)
    · exact hp.1
    · exact hj.1
    · exact hm.1
    · exact hz.1
  intro hi
  cases op : D.isOr w
  · by_cases p : D.prod w
    · exact Or.inl (Or.inl p)
    · have hz : D.raw (D.left w) = 0 ∧ D.raw (D.right w) = 0 := by
        simpa [prod, hi, op] using p
      have hraw : D.raw w = 0 := by
        rw [D.raw_zero, D.and_support w hi op, (D.raw_zero _).mp hz.1]
        simp
      exact Or.inr (Or.inr ⟨hi, hraw, p⟩)
  · by_cases a : D.raw (D.left w) = 0 <;> by_cases b : D.raw (D.right w) = 0
    · have hz : D.raw w = 0 := by rw [D.or_raw w hi op, a, b, Nat.zero_or]
      exact Or.inr (Or.inr ⟨hi, hz, by simp [prod, op]⟩)
    · exact Or.inr (Or.inl ⟨hi, op, Or.inl ⟨a, b⟩⟩)
    · exact Or.inr (Or.inl ⟨hi, op, Or.inr ⟨a, b⟩⟩)
    · exact Or.inl (Or.inr ⟨hi, op, a, b⟩)

theorem mixes_zeros_disjoint : Disjoint D.mixes D.zeros := by
  classical
  apply Finset.disjoint_left.mpr
  intro w hm hz
  have mixed : D.mix w := by simpa [mixes] using hm
  have zeroRaw : D.raw w = 0 := (show D.zero w from by simpa [zeros] using hz).2.1
  rw [D.or_raw w mixed.1 mixed.2.1, Nat.or_eq_zero_iff] at zeroRaw
  rcases mixed.2.2 with h | h
  · exact h.2 zeroRaw.2
  · exact h.1 zeroRaw.1

include pairs disj in
theorem gate_lower (out : Fin n) (hout : D.raw out = 0) (hvalue : D.value out = table)
    (producer_count : D.producers.card = 4)
    (required : ∀ t ∈ rawTargets, ∃ w, D.support w = t) :
    17 ≤ (Finset.univ \ D.input).card := by
  classical
  have dPJ : Disjoint D.producers D.joins := by
    apply Finset.disjoint_left.mpr
    simp only [producers, joins, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun {_} hp hj => Bool.noConfusion (hp.2.1.symm.trans hj.2.1)
  have dRest : Disjoint (D.producers ∪ D.joins) (D.mixes ∪ D.zeros) := by
    apply Finset.disjoint_left.mpr
    simp only [producers, joins, mixes, zeros, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]
    rintro w (hp | hj) (hm | hz)
    · exact Bool.noConfusion (hp.2.1.symm.trans hm.2.1)
    · exact hz.2.2 hp
    · rcases hm.2.2 with h | h
      · exact hj.2.2.1 h.1
      · exact hj.2.2.2 h.2
    · have hr := hz.2.1
      rw [D.or_raw w hj.1 hj.2.1, Nat.or_eq_zero_iff] at hr
      exact hj.2.2.1 hr.1
  have rest := D.remaining_lower pairs disj out hout hvalue
  have joinCount := D.join_lower disj required
  rw [← D.partition, Finset.card_union_of_disjoint dRest,
    Finset.card_union_of_disjoint dPJ, producer_count]
  omega

theorem option23_family_lower (out : Fin n) (hout : D.raw out = 0) (hvalue : D.value out = table)
    (expand_eq : ∀ w, D.raw w = expand (D.support w))
    (producer_count : D.producers.card = 4)
    (family : ∀ p, p ∈ pairFamily ↔
      ∃ w, D.prod w ∧ (D.raw (D.left w), D.raw (D.right w)) = p) :
    17 ≤ (Finset.univ \ D.input).card := by
  have pf (w) (hw : D.prod w) : (D.raw (D.left w), D.raw (D.right w)) ∈ pairFamily :=
    (family _).mpr ⟨w, hw, rfl⟩
  have sp (w) (hw : D.prod w) : (D.support (D.left w), D.support (D.right w)) ∈ supportPairs := by
    apply supports_of_pair (D.support_range _) (D.support_range _)
    simpa only [← expand_eq] using pf w hw
  have ds (w) (hw : D.prod w) : D.support (D.left w) ∩ D.support (D.right w) = ∅ := by
    have all : ∀ p ∈ supportPairs, p.1 ∩ p.2 = ∅ := by decide +kernel
    exact all _ (sp w hw)
  refine D.gate_lower pf ds out hout hvalue producer_count (fun t ht => ?_)
  have every : ∀ t ∈ rawTargets, ∃ p ∈ supportPairs, t = p.1 ∨ t = p.2 := by decide +kernel
  obtain ⟨⟨a,b⟩, hp, ends⟩ := every t ht
  have expanded : (expand a, expand b) ∈ pairFamily :=
    expandedFamily ▸ List.mem_map.mpr ⟨(a,b), hp, rfl⟩
  obtain ⟨w, _, hw⟩ := (family _).mp expanded
  rw [expand_eq (D.left w), expand_eq (D.right w)] at hw
  have actual := expandPair_eq (D.support_range _) (D.support_range _) hp hw
  rcases ends with rfl | rfl
  · exact ⟨D.left w, congrArg Prod.fst actual⟩
  · exact ⟨D.right w, congrArg Prod.snd actual⟩

end GateData

end Case26Resources

namespace SparseFoundation

namespace Group4.Fanout

open Finset
open Relation
open scoped BigOperators

structure OrderedCircuit (N : Nat) where
  input : Finset (Fin N)
  parents : Fin N → Finset (Fin N)
  isOr : Fin N → Bool
  inputParents : ∀ w ∈ input, parents w = ∅
  parentsCard : ∀ w ∉ input, (parents w).card = 2
  earlier : ∀ {w v}, v ∈ parents w → v < w
  value : Finset (Fin N) → Fin N → Bool
  inputValue : ∀ P w, w ∈ input → value P w = decide (w ∈ P)
  gateValue : ∀ P w, w ∉ input → value P w =
    if isOr w then decide (∃ v ∈ parents w, value P v = true)
    else decide (∀ v ∈ parents w, value P v = true)

namespace OrderedCircuit

variable {N : Nat} (D : OrderedCircuit N)

def users (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => x ∈ D.parents w

def outdeg (x : Fin N) : Nat := (D.users x).card

theorem mem_users {v w : Fin N} : w ∈ D.users v ↔ v ∈ D.parents w := by
  simp [users]

def orStep (v w : Fin N) : Prop :=
  D.users v = {w} ∧ D.isOr w = true

abbrev orPath := ReflTransGen D.orStep

def OrEnd (v w : Fin N) : Prop :=
  D.orPath v w ∧ ¬ ∃ z, D.orStep w z

theorem unique_user {v w z : Fin N} (hx : D.users v = {w}) (hz : v ∈ D.parents z) :
    z = w := by
  have h := (D.mem_users).mpr hz
  rwa [hx, mem_singleton] at h

theorem successor_parent {v w : Fin N} (h : D.orStep v w) : v ∈ D.parents w :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem successor_lt {v w : Fin N} (h : D.orStep v w) : v < w :=
  D.earlier (D.successor_parent h)

theorem successor_eq {v w z : Fin N} (hw : D.orStep v w) (hz : D.orStep v z) : z = w :=
  D.unique_user hw.1 (D.successor_parent hz)

theorem path_le {v w : Fin N} (h : D.orPath v w) : v ≤ w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact Nat.le_trans ih (Nat.le_of_lt (D.successor_lt hs))

theorem find_end (v : Fin N) : ∃ w, D.OrEnd v w := by
  induction v using (measure (fun w : Fin N => N - w.val)).wf.induction with
  | h v ih =>
    by_cases next : ∃ z, D.orStep v z
    · obtain ⟨z, hz⟩ := next
      have lt := D.successor_lt hz
      have hlt : N - z.val < N - v.val := by
        have hzN := z.isLt
        change v.val < z.val at lt
        omega
      obtain ⟨w, hp, hf⟩ := ih z hlt
      exact ⟨w, hp.head hz, hf⟩
    · exact ⟨v, .refl, next⟩

theorem end_or_follow {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → a = w ∨ ∃ b, D.orStep a b := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · exact Or.inl h.symm
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst _ ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact Or.inr ⟨_, hst⟩
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem suffix_to_end {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → D.orPath a w := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · subst a
      exact .refl
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst htail ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact htail.head hst
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem gate_congr {P Q : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (h : ∀ v ∈ D.parents w, D.value P v = D.value Q v) :
    D.value P w = D.value Q w := by
  rw [D.gateValue P w hw, D.gateValue Q w hw]
  split_ifs
  · congr 1
    apply propext
    exact exists_congr (fun x => and_congr_right fun hx => by rw [h x hx])
  · congr 1
    apply propext
    exact forall_congr' (fun x => imp_congr_right fun hx => by rw [h x hx])

theorem gate_true {P : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (ha : ∃ v ∈ D.parents w, D.value P v = true)
    (hall : D.isOr w = false → ∀ v ∈ D.parents w, D.value P v = true) :
    D.value P w = true := by
  rw [D.gateValue P w hw]
  cases hwop : D.isOr w
  · simpa [hwop] using hall hwop
  · simpa [hwop] using ha

theorem value_mono {P Q : Finset (Fin N)} (h : P ⊆ Q) (w : Fin N) :
    D.value P w = true → D.value Q w = true := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro yes
    by_cases hw : w ∈ D.input
    · simp only [D.inputValue _ _ hw, decide_eq_true_eq] at yes ⊢
      exact h yes
    · rw [D.gateValue P w hw] at yes
      rw [D.gateValue Q w hw]
      cases form : D.isOr w
      · simp [form] at yes ⊢
        exact fun v hv => ih v (D.earlier hv) (yes v hv)
      · simp [form] at yes ⊢
        obtain ⟨v, hv, hv'⟩ := yes
        exact ⟨v, hv, ih v (D.earlier hv) hv'⟩

theorem value_zero (w : Fin N) : D.value ∅ w = false := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases hw : w ∈ D.input
    · simp [D.inputValue _ _ hw]
    · rw [D.gateValue ∅ w hw]
      obtain ⟨a, ah⟩ := card_pos.mp (by rw [D.parentsCard w hw]; decide : 0 < (D.parents w).card)
      cases form : D.isOr w
      · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
        exact fun h => Bool.false_ne_true ((ih _ (D.earlier ah)).symm.trans (h _ ah))
      · simp only [ite_true, decide_eq_false_iff_not]
        exact fun ⟨v,hv,ht⟩ => Bool.false_ne_true ((ih _ (D.earlier hv)).symm.trans ht)

theorem good_or_path {P : Finset (Fin N)} {v w : Fin N}
    (h : D.orPath v w) (yes : D.value P v = true) : D.value P w = true := by
  induction h with
  | refl => exact yes
  | @tail j k hp hs ih =>
    have hm := D.successor_parent hs
    have nw : k ∉ D.input := fun hmem => by simp [D.inputParents _ hmem] at hm
    rw [D.gateValue P _ nw, if_pos hs.2]
    exact decide_eq_true ⟨_, hm, ih⟩

theorem stable_outside {P Q : Finset (Fin N)} {x e : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) :
    ∀ w, ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw
    by_cases source : w ∈ D.input
    · rw [D.inputValue P _ source, D.inputValue Q _ source,
        decide_eq_decide]
      refine differ w source ?_
      rintro rfl
      exact hw .refl
    · apply D.gate_congr source
      intro a ha
      by_cases reach : D.orPath x a
      · rcases D.end_or_follow h a reach with rfl | ⟨b, hab⟩
        · exact stop
        · have hb := D.unique_user hab.1 ha
          exact False.elim (hw (reach.tail (hb ▸ hab)))
      · exact ih a (D.earlier ha) reach

theorem stable_off_end {P Q : Finset (Fin N)} {x e w : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) (hw : ¬ D.orPath x w) :
    D.value P w = D.value Q w := D.stable_outside h differ stop w hw

end OrderedCircuit

namespace OrderedCircuit

variable {N : Nat} (D : OrderedCircuit N)

noncomputable def endWire (x : Fin N) : Fin N :=
  Classical.choose (D.find_end x)

theorem end_spec (x : Fin N) : D.OrEnd x (D.endWire x) :=
  Classical.choose_spec (D.find_end x)

theorem paths_join_at_end {x y w : Fin N}
    (hx : D.orPath x w) (hy : D.orPath y w) :
    D.endWire x = D.endWire y := by
  have hyToX := hy.trans (D.suffix_to_end (D.end_spec x) w hx)
  rcases D.end_or_follow (D.end_spec y) _ hyToX with endEq | next
  · exact endEq
  · exact False.elim ((D.end_spec x).2 next)

structure Sparse where
  output : Fin N
  outputNoUsers : D.users output = ∅
  everyWireUsed : ∀ w, w ≠ output → 0 < D.outdeg w
  singletonFalse : ∀ x ∈ D.input, D.value {x} output = false

namespace Sparse

variable {D} (S : D.Sparse)

def Adj (x y : Fin N) : Prop := D.value {x,y} S.output = true

theorem adj_symm {x y} (h : S.Adj x y) : S.Adj y x := by
  simpa [Adj, Finset.pair_comm] using h

theorem not_loop {x} (hx : x ∈ D.input) : ¬ S.Adj x x := by
  simp [Adj, S.singletonFalse _ hx]

theorem own_end (_S : D.Sparse) {x} (hx : x ∈ D.input) : D.value {x} (D.endWire x) = true :=
  D.good_or_path (D.end_spec x).1 (by rw [D.inputValue _ _ hx]; simp)

theorem no_output_path {x} (hx : x ∈ D.input) : ¬ D.orPath x S.output := by
  intro ht
  have yes := D.good_or_path (P := {x}) ht (by rw [D.inputValue _ _ hx]; simp)
  rw [S.singletonFalse _ hx] at yes
  contradiction

theorem end_not_output {x} (hx : x ∈ D.input) : D.endWire x ≠ S.output :=
  fun he => S.no_output_path hx (he ▸ (D.end_spec x).1)

theorem support_dominates {x y} (hx : x ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) :
    ∀ z, S.Adj x z → S.Adj y z := by
  intro z h
  let P : Finset (Fin N) := {y,z}
  let Q : Finset (Fin N) := insert x P
  have hboth : D.value P (D.endWire x) = D.value Q (D.endWire x) :=
    (D.value_mono (P := {y}) (Q := P) (by simp [P]) _ signal).trans
      (D.value_mono (P := {y}) (Q := Q) (by simp [P,Q]) _ signal).symm
  have e := D.stable_off_end (D.end_spec x)
    (P := P) (Q := Q) (fun v _ hv => by simp [P,Q,hv]) hboth (S.no_output_path hx)
  have positive : D.value Q S.output = true :=
    D.value_mono (P := {x,z}) (Q := Q) (by simp [P,Q,insert_subset_iff]) _ h
  exact e.trans positive

theorem path_support_dominates {x y w} (hx : x ∈ D.input)
    (pending : D.orPath x w) (signal : D.value {y} w = true) :
    ∀ z, S.Adj x z → S.Adj y z :=
  S.support_dominates hx (D.good_or_path (D.suffix_to_end (D.end_spec x) w pending) signal)

theorem support_not_adj {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) : ¬ S.Adj x y :=
  fun edge => S.not_loop hy (S.support_dominates hx signal _ edge)

theorem same_end_twins {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (eq : D.endWire x = D.endWire y) : ∀ z, S.Adj x z ↔ S.Adj y z := by
  intro z
  constructor
  · apply S.support_dominates hx
    rw [eq]
    exact S.own_end hy
  · apply S.support_dominates hy
    rw [← eq]
    exact S.own_end hx

theorem pos_distinct_ends {x y} (hx : x ∈ D.input) (hy : y ∈ D.input) (h : S.Adj x y) :
    D.endWire x ≠ D.endWire y :=
  fun eq => S.not_loop hy ((S.same_end_twins hx hy eq y).mp h)

def Branch (_S : D.Sparse) (x : Fin N) : Prop := 2 ≤ D.outdeg (D.endWire x)

end Sparse

def AndExit (x g : Fin N) : Prop :=
  D.users (D.endWire x) = {g} ∧ D.isOr g = false

theorem exit_parent {x g} (h : D.AndExit x g) : D.endWire x ∈ D.parents g :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem exit_not_input {x g} (h : D.AndExit x g) : g ∉ D.input := by
  intro hn
  have hp := D.exit_parent h
  simp [D.inputParents _ hn] at hp

theorem other_parent {x g} (h : D.AndExit x g) :
    ∃ z ∈ D.parents g, z ≠ D.endWire x := by
  have H := card_erase_of_mem (D.exit_parent h)
  rw [D.parentsCard _ (D.exit_not_input h)] at H
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((D.parents g).erase (D.endWire x)).card)
  exact ⟨z, mem_of_mem_erase hz, ne_of_mem_erase hz⟩

theorem no_path_to_partner {x g z} (h : D.AndExit x g)
    (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) : ¬ D.orPath x z := by
  intro path
  rcases D.end_or_follow (D.end_spec x) z path with he | ⟨w,hw⟩
  · exact hne he
  · have hg := D.unique_user hw.1 hz
    have eq : D.isOr g = true := hg.symm ▸ hw.2
    rw [h.2] at eq
    contradiction

theorem stable_at_and {x g : Fin N} (h : D.AndExit x g)
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (region : Fin N → Prop)
    (earlierRegion : ∀ {w v}, region w → v ∈ D.parents w → region v)
    (gateEqual : region g → D.value P g = D.value Q g) :
    ∀ w, region w → ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw hpath
    by_cases wi : w ∈ D.input
    · rw [D.inputValue P _ wi, D.inputValue Q _ wi, decide_eq_decide]
      exact diff w wi (fun e => hpath (e ▸ .refl))
    · by_cases he : w = g
      · subst w
        exact gateEqual hw
      · apply D.gate_congr wi
        intro a ha
        by_cases reach : D.orPath x a
        · rcases D.end_or_follow (D.end_spec x) a reach with e | ⟨b,hb⟩
          · subst a
            exact False.elim (he (D.unique_user h.1 ha))
          · have eb := D.unique_user hb.1 ha
            exact False.elim (hpath (reach.tail (eb ▸ hb)))
        · exact ih a (D.earlier ha) (earlierRegion hw ha) reach

theorem stable_before_and {x g z} (h : D.AndExit x g)
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (earlier : z < g) (hpath : ¬ D.orPath x z) :
    D.value P z = D.value Q z :=
  D.stable_at_and h diff (· < g) (fun hr hp => (D.earlier hp).trans hr)
    (fun impossible => (lt_irrefl g impossible).elim) z earlier hpath

theorem unbranch_singleton {x g} (hx : x ∈ D.input) (h : D.AndExit x g) (w : Fin N) :
    D.value {x} w = true ↔ D.orPath x w := by
  constructor
  · intro ht
    by_contra hn
    obtain ⟨z,hz,hne⟩ := D.other_parent h
    have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ ({x} : Finset (Fin N)) ↔
        a ∈ (∅ : Finset (Fin N))) := by
      intro a _ ha
      simp [ha]
    have hzoff : D.value {x} z = false := (D.stable_before_and h diff (D.earlier hz)
      (D.no_path_to_partner h hz hne)).trans (D.value_zero z)
    have hgoff : D.value {x} g = false := by
      rw [D.gateValue {x} g (D.exit_not_input h), if_neg (by simp [h.2])]
      exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
    have hsame : D.value {x} w = D.value ∅ w :=
      D.stable_at_and h diff (fun _ => True) (fun _ _ => trivial)
        (fun _ => hgoff.trans (D.value_zero g).symm) w trivial hn
    rw [D.value_zero, ht] at hsame
    contradiction
  · intro path
    exact D.good_or_path path (by rw [D.inputValue _ _ hx]; simp)

namespace Sparse

variable {D} (S : D.Sparse)

theorem find_and_exit {x y} (hx : x ∈ D.input) (hb : ¬ S.Branch x)
    (hy : y ∈ D.input) (adj : S.Adj x y) :
    ∃ g, D.AndExit x g := by
  have pos : 0 < D.outdeg (D.endWire x) := by
    by_contra! dead
    have empty : D.users (D.endWire x) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
    have stable (w : Fin N) : ¬ D.orPath x w → D.value {x,y} w = D.value {y} w := by
      induction w using (measure (fun v : Fin N => v.val)).wf.induction with
      | h w ih =>
        intro off
        by_cases hw : w ∈ D.input
        · have ne : w ≠ x := fun e => off (e ▸ .refl)
          simp [D.inputValue _ _ hw, ne]
        · apply D.gate_congr hw
          intro a ha
          apply ih a (D.earlier ha)
          intro path
          rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,step⟩
          · have mem := D.mem_users.mpr ha
            rw [eq,empty] at mem
            exact Finset.notMem_empty _ mem
          · exact off (path.tail ((D.unique_user step.1 ha) ▸ step))
    exact Bool.false_ne_true (((S.singletonFalse _ hy).symm.trans (stable _ (S.no_output_path hx)).symm).trans adj)
  have one : (D.users (D.endWire x)).card = 1 := by
    unfold Branch outdeg at hb
    unfold outdeg at pos
    omega
  obtain ⟨g,hg⟩ := card_eq_one.mp one
  have hop : D.isOr g = false := by
    cases e : D.isOr g
    · rfl
    · exact False.elim ((D.end_spec x).2 ⟨g,hg,e⟩)
  exact ⟨g,hg,hop⟩
theorem exit_guard {x y g z} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (he : D.AndExit x g) (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) :
    D.value {y} z = true := by
  by_contra! no
  let P : Finset (Fin N) := {y}
  let Q : Finset (Fin N) := {x,y}
  have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q) := by
    intro a _ ha
    simp [P,Q,ha]
  have hzP : D.value P z = false := Bool.eq_false_iff.mpr no
  have hzQ : D.value Q z = false :=
    (D.stable_before_and he diff (D.earlier hz) (D.no_path_to_partner he hz hne)).symm.trans hzP
  have off (R : Finset (Fin N)) (bad : D.value R z = false) : D.value R g = false := by
    rw [D.gateValue R g (D.exit_not_input he), if_neg (by simp [he.2])]
    exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (bad.symm.trans (yes z hz)))
  have e := D.stable_at_and he diff (fun _ => True) (fun _ _ => trivial)
      (fun _ => (off P hzP).trans (off Q hzQ).symm) S.output trivial (S.no_output_path hx)
  change D.value {y} S.output = D.value {x,y} S.output at e
  rw [S.singletonFalse _ hy, adj] at e
  contradiction

theorem matching_exits {x y g h} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) (ey : D.AndExit y h) : g = h := by
  obtain ⟨z,hz,hne⟩ := D.other_parent ex
  have ht := S.exit_guard hx hy adj ex hz hne
  have walk := (D.unbranch_singleton hy ey z).mp ht
  rcases D.end_or_follow (D.end_spec y) z walk with same | ⟨b,step⟩
  · subst z
    exact D.unique_user ey.1 hz
  · have same := D.unique_user step.1 hz
    have e : D.isOr g = true := same ▸ step.2
    rw [ex.2] at e
    contradiction

theorem parents_pair {x y g : Fin N} (ex : D.AndExit x g) (ey : D.AndExit y g)
    (diff : D.endWire x ≠ D.endWire y) :
    D.parents g = {D.endWire x, D.endWire y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact D.exit_parent ex
    · exact D.exit_parent ey
  · rw [D.parentsCard g (D.exit_not_input ex)]
    simp [diff]

theorem unbranch_neighbors_same_end {x y z gx gy gz}
    (hx : x ∈ D.input) (hy : y ∈ D.input) (hz : z ∈ D.input)
    (hxy : S.Adj x y) (hxz : S.Adj x z)
    (xx : D.AndExit x gx) (yy : D.AndExit y gy) (zz : D.AndExit z gz) :
    D.endWire y = D.endWire z := by
  have gxy := S.matching_exits hx hy hxy xx yy
  have gxz := S.matching_exits hx hz hxz xx zz
  subst gy
  subst gz
  have p := parents_pair (D := D) xx zz (S.pos_distinct_ends hx hz hxz)
  have em := D.exit_parent yy
  rw [p, mem_insert, mem_singleton] at em
  exact em.resolve_left (S.pos_distinct_ends hx hy hxy).symm

theorem unbranch_neighbors_cross {x y gx gy : Fin N}
    (hx : x ∈ D.input) (hy : y ∈ D.input)
    (hxy : S.Adj x y) (xx : D.AndExit x gx) (yy : D.AndExit y gy) :
    ∀ {a b}, a ∈ D.input → b ∈ D.input → S.Adj x a → S.Adj y b → S.Adj a b := by
  intro a b ha _ hxa hyb
  have same := S.matching_exits hx hy hxy xx yy
  subst gy
  have hyPartner := D.exit_parent yy
  have yes := S.exit_guard hx ha hxa xx hyPartner (S.pos_distinct_ends hx hy hxy).symm
  exact S.support_dominates hy yes b hyb

theorem single_exit_boundary {x y g} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) :
    D.value {y} g = false ∧ ∃ z ∈ D.parents g, D.value {y} z = true := by
  obtain ⟨z,hz,hd⟩ := D.other_parent ex
  have no : D.value {y} (D.endWire x) = false := by
    cases e : D.value {y} (D.endWire x)
    · rfl
    · exact False.elim (S.support_not_adj hx hy e adj)
  refine ⟨?_, z, hz, S.exit_guard hx hy adj ex hz hd⟩
  rw [D.gateValue _ _ (D.exit_not_input ex), if_neg (by simp [ex.2])]
  exact decide_eq_false_iff_not.mpr (fun yes =>
    Bool.false_ne_true (no.symm.trans (yes _ (D.exit_parent ex))))

theorem single_exit_injective {a x y g} (ha : a ∈ D.input) (hx : x ∈ D.input)
    (hy : y ∈ D.input) (hax : S.Adj a x) (hay : S.Adj a y)
    (ex : D.AndExit x g) (ey : D.AndExit y g) : D.endWire x = D.endWire y := by
  by_contra distinct
  have px := D.exit_parent ex
  have py := D.exit_parent ey
  have yes := S.exit_guard hx ha (S.adj_symm hax) ex py (fun eq => distinct eq.symm)
  exact S.support_not_adj hy ha yes (S.adj_symm hay)

theorem first_meet {x y : Fin N} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (h : S.Adj x y) :
    ∃ g, D.isOr g = false ∧ D.value {x} g = false ∧ D.value {y} g = false ∧
      ∃ a ∈ D.parents g, ∃ b ∈ D.parents g, a ≠ b ∧
        D.value {x} a = true ∧ D.value {y} a = false ∧
        D.value {x} b = false ∧ D.value {y} b = true := by
  classical
  let interesting := univ.filter fun w =>
    D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false
  have hmem : ∀ (w : Fin N), w ∈ interesting ↔
      D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false := by
    simp [interesting]
  have nonempty : interesting.Nonempty :=
    ⟨S.output, (hmem _).mpr ⟨h,S.singletonFalse _ hx,S.singletonFalse _ hy⟩⟩
  let g := interesting.min' nonempty
  obtain ⟨gxy,gx,gy⟩ := (hmem g).mp (Finset.min'_mem _ nonempty)
  have input : g ∉ D.input := by
    intro hg
    rw [D.inputValue _ _ hg, decide_eq_true_eq, mem_insert, mem_singleton] at gxy
    rcases gxy with ex | ey
    · rw [ex, D.inputValue _ _ hx] at gx
      simp at gx
    · rw [ey, D.inputValue _ _ hy] at gy
      simp at gy
  have parent_on : ∀ a ∈ D.parents g, D.value {x,y} a = true →
      D.value {x} a = true ∨ D.value {y} a = true := by
    intro a ha hpair
    by_contra! hn
    have amem := (hmem a).mpr ⟨hpair, Bool.eq_false_iff.mpr hn.1, Bool.eq_false_iff.mpr hn.2⟩
    exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
  have andGate : D.isOr g = false := by
    cases f : D.isOr g
    · rfl
    · change D.value {x,y} g = true at gxy
      rw [D.gateValue _ _ input, if_pos f, decide_eq_true_eq] at gxy
      obtain ⟨a,ha,hp⟩ := gxy
      rcases parent_on a ha hp with tx | ty
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gx
        exact False.elim (gx ⟨a,ha,tx⟩)
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gy
        exact False.elim (gy ⟨a,ha,ty⟩)
  have aop : ¬ D.isOr g = true := by simp [andGate]
  rw [D.gateValue _ _ input, if_neg aop, decide_eq_true_eq] at gxy
  have some_fails (P : Finset (Fin N)) (hfalse : D.value P g = false) :
      ∃ a ∈ D.parents g, D.value P a = false := by
    rw [D.gateValue _ _ input, if_neg aop, decide_eq_false_iff_not] at hfalse
    by_contra! no
    exact hfalse (fun v hv => by
      by_contra! hn
      exact no v hv (Bool.eq_false_iff.mpr hn))
  obtain ⟨a,ah,ay⟩ := some_fails {y} gy
  obtain ⟨b,bh,bx⟩ := some_fails {x} gx
  have atx := (parent_on a ah (gxy a ah)).resolve_right (by simp [ay])
  have bty := (parent_on b bh (gxy b bh)).resolve_left (by simp [bx])
  have ab : a ≠ b := by
    rintro rfl
    rw [atx] at bx
    contradiction
  exact ⟨g,andGate,gx,gy,a,ah,b,bh,ab,atx,ay,bx,bty⟩

end Sparse

end OrderedCircuit

end Group4.Fanout

namespace Group4.Fanout.OrderedBridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
  simp [List.getD_eq_getElem?_getD]

theorem run_init (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, run_snoc, getD_ltz false _ _ _ (by
      rw [run_length, List.length_append]; omega), ih]

theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  have := run_init [] gs x i (by simpa using hi)
  simpa [run] using this

theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (run gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen : (run gs x).length = x.length + gs.length := run_length gs x
    have same : ∀ (k : ℕ), k ≤ gs.length → ∀ l : List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_init gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), run_init gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, run_snoc, ← hlen, getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)

abbrev Wire (n : Nat) (C : Circuit) := Fin (n + C.size)

abbrev earlierBinary (n : Nat) (C : Circuit) :=
  ∀ j < C.gates.length, ∃ a b, (gateAt C j).inputs = [a,b] ∧
    a < n + j ∧ b < n + j ∧ a ≠ b

private def raw (n : Nat) (C : Circuit) : Finset (Wire n C) :=
  univ.filter fun w => w.val < n

private def actualGate (n : Nat) (C : Circuit) (w : Wire n C) : Gate :=
  gateAt C (w.val - n)

private def parents (n : Nat) (C : Circuit) (w : Wire n C) : Finset (Wire n C) :=
  if w.val < n then ∅ else
    univ.filter fun v => v.val ∈ (actualGate n C w).inputs

private def isOr (n : Nat) (C : Circuit) (w : Wire n C) : Bool :=
  match (actualGate n C w).op with
  | .or => true
  | _ => false

def fromInputs (n : Nat) (C : Circuit) (P : Finset (Wire n C)) : List Bool :=
  List.ofFn fun i : Fin n => decide (Fin.castAdd C.size i ∈ P)

private def circuitValue (n : Nat) (C : Circuit) (P : Finset (Wire n C)) (w : Wire n C) :
    Bool :=
  (C.wires (fromInputs n C P)).getD w.val false

private theorem raw_iff {n C} {w : Wire n C} : w ∈ raw n C ↔ w.val < n := by
  simp [raw]

private theorem gate_index {n C} (w : Wire n C) (hw' : n ≤ w.val) :
    w.val - n < C.gates.length := by
  have hw : w.val < n + C.gates.length := w.isLt
  omega

private theorem two_parents {n C} (sh : earlierBinary n C) {w : Wire n C} (hw : n ≤ w.val) :
    ∃ a b : Wire n C, (actualGate n C w).inputs = [a.val,b.val] ∧
      a < w ∧ b < w ∧ a ≠ b ∧ parents n C w = {a,b} := by
  obtain ⟨x,y,hxy,hx,hy,hne⟩ := sh (w.val-n) (gate_index w hw)
  have hxw : x < w.val := by omega
  have hyw : y < w.val := by omega
  let a : Wire n C := ⟨x, hxw.trans w.isLt⟩
  let b : Wire n C := ⟨y, hyw.trans w.isLt⟩
  refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
  ext v
  simp [parents, actualGate, Nat.not_lt_of_ge hw, hxy, a,b,Fin.ext_iff]

private theorem value_of_input {n C} (P : Finset (Wire n C)) (w : Wire n C)
    (hw : w ∈ raw n C) : circuitValue n C P w = decide (w ∈ P) := by
  have small := raw_iff.mp hw
  have xlen : (fromInputs n C P).length = n := by simp [fromInputs]
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false = _
  rw [run_input _ _ _ (by simpa [xlen] using small)]
  rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
  simp only [fromInputs, List.getElem_ofFn]
  change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
  have eq : Fin.castAdd C.size ⟨w.val,small⟩ = w := Fin.ext rfl
  rw [eq]

private theorem value_of_gate {n C} (P : Finset (Wire n C)) {w a b : Wire n C}
    (hw : n ≤ w.val) (ha : a < w) (hb : b < w) (inp : (actualGate n C w).inputs = [a.val,b.val]) :
    circuitValue n C P w =
      (actualGate n C w).op.eval [circuitValue n C P a, circuitValue n C P b] := by
  let j := w.val - n
  have hj : j < C.gates.length := gate_index w hw
  have hwj : w.val = n + j := by dsimp [j]; omega
  have hlen : (fromInputs n C P).length = n := by simp [fromInputs]
  have hg : C.gates[j]'hj = actualGate n C w := by
    unfold actualGate gateAt
    exact (List.getD_eq_getElem _ _ hj).symm
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false =
    (actualGate n C w).op.eval
      [(run C.gates (fromInputs n C P)).getD a.val false,
        (run C.gates (fromInputs n C P)).getD b.val false]
  have ix : w.val = (fromInputs n C P).length + j :=
    hwj.trans (congrArg (· + j) hlen.symm)
  rw [ix, run_gate _ _ j hj, hg, inp]
  simp [← ix, show a.val < w.val from ha, show b.val < w.val from hb]

def toOrdered (n : Nat) (C : Circuit) (hmono : Monotone2 C) (sh : earlierBinary n C) :
    OrderedCircuit (n + C.size) where
  input := raw n C
  parents := parents n C
  isOr := isOr n C
  inputParents := by
    intro w hw
    simp [parents, raw_iff.mp hw]
  parentsCard := by
    intro w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,_,_,_,hne,he⟩ := two_parents sh after
    simp [he, hne]
  earlier := by
    intro w v hv
    by_cases less : w.val < n
    · simp [parents, less] at hv
    · obtain ⟨a,b,_,ha,hb,_,he⟩ := two_parents sh (Nat.le_of_not_lt less)
      rw [he, mem_insert, mem_singleton] at hv
      exact hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
  value := circuitValue n C
  inputValue := value_of_input
  gateValue := by
    intro P w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,inp,ha,hb,hne,he⟩ := two_parents sh after
    have hgc : actualGate n C w ∈ C.gates := by
      unfold actualGate gateAt
      rw [List.getD_eq_getElem _ _ (gate_index w after)]
      exact List.getElem_mem (gate_index w after)
    have hop := (hmono (actualGate n C w) hgc).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rw [value_of_gate P after ha hb inp, he]
    rcases hop with hop | hop <;> simp [isOr, hop, GateOp.eval]

def inputLift {n : Nat} (C : Circuit) (i : Fin n) : Wire n C := Fin.castAdd C.size i

def rowLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.castAdd 6 r)

def colLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.natAdd 6 r)

theorem same_pair (C : Circuit) (i j : Fin 6) :
    fromInputs 12 C {rowLift C i, colLift C j} = oneEach i j := by
  unfold fromInputs oneEach
  rw [List.ofFn_add (n := 6) (m := 6)]
  congr 1
  · congr 1
    funext a
    have hn : (a : Nat) ≠ j.val + 6 := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
  · congr 1
    funext a
    have hn : (a.val + 6) ≠ i.val := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]

theorem output_on_pair {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12+C.size) (r c : Fin 6) :
    (toOrdered 12 C hm hs).value {rowLift C r, colLift C c} ⟨C.output,ho⟩ =
      C.eval (oneEach r c) := by
  change (C.wires (fromInputs 12 C {rowLift C r, colLift C c})).getD C.output false = _
  rw [same_pair, Circuit.eval]

theorem output_singleton_false {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C) (ho : C.output < 12 + C.size)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    ∀ v ∈ (toOrdered 12 C hm hs).input,
      (toOrdered 12 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
  let D := toOrdered 12 C hm hs
  intro v hv
  have hv12 := raw_iff.mp hv
  by_contra bad
  have on : D.value {v} ⟨C.output,ho⟩ = true := by
    cases e : D.value {v} ⟨C.output,ho⟩
    · exact False.elim (bad e)
    · rfl
  by_cases h : v.val < 6
  · let r : Fin 6 := ⟨v.val,h⟩
    obtain ⟨c, hc⟩ := nfullRow r
    have eq : v = rowLift C r := Fin.ext rfl
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hc] at e
    exact Bool.false_ne_true (e.symm.trans onPair)
  · let c : Fin 6 := ⟨v.val-6,by omega⟩
    obtain ⟨r, hr⟩ := nfullCol c
    have eq : v = colLift C c := Fin.ext (by simp [c,colLift,inputLift]; omega)
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hr] at e
    exact Bool.false_ne_true (e.symm.trans onPair)

def toSparse {A : Fin 6 → Fin 6 → Bool} {C : Circuit} (hm : Monotone2 C)
    (hs : earlierBinary 12 C) (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    (toOrdered 12 C hm hs).Sparse where
  output := ⟨C.output, by omega⟩
  outputNoUsers := by
    apply eq_empty_of_forall_notMem
    intro v hp
    have p := (OrderedCircuit.mem_users _).mp hp
    have q := (toOrdered 12 C hm hs).earlier p
    change C.output < v.val at q
    have w := v.isLt
    omega
  everyWireUsed := by
    intro v h
    have hne : v.val ≠ C.output := fun eq => h (Fin.ext eq)
    obtain ⟨j,hj,hread⟩ := used v.val v.isLt hne
    let t : Wire 12 C := ⟨12+j,by simp [Circuit.size]; omega⟩
    apply card_pos.mpr
    refine ⟨t, (OrderedCircuit.mem_users _).mpr ?_⟩
    change v ∈ parents 12 C t
    simp [parents, actualGate, t, hread]
  singletonFalse := output_singleton_false hm hs (by omega) rep nfullRow nfullCol

end Group4.Fanout.OrderedBridge

namespace Group4.Sized

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge

variable {width : Nat}

def oneWord : (BitVec width) := BitVec.allOnes width

def gateWord (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
  let values := g.inputs.map (fun w => p.getD w 0)
  match g.op, values with
  | .and, [] => oneWord
  | .and, [a] => a
  | .and, a :: b :: _ => a &&& b
  | .or, [] => 0
  | .or, [a] => a
  | .or, a :: b :: _ => a ||| b
  | .not, _ => 0
  | .mod _, _ => 0
  | .maj, _ => 0

def wordRun (gates : List Gate) (p : List (BitVec width)) : List (BitVec width) :=
  gates.foldl (fun ws g => ws ++ [gateWord ws g]) p

def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k

private theorem read_getD (k : Nat) (p : List (BitVec width)) (w : Nat) :
    readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
  by_cases inside : w < p.length
  · simp [inside]
  · rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
    simp [readBit]

theorem gateBit {g : Gate} (k : Fin width) (ws : List (BitVec width))
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    readBit k.val (gateWord ws g) =
      g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
  obtain ⟨op,l⟩ := g
  have h₁ := hg.1
  have h₂ := hg.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁
  obtain rfl | rfl := h₁
  all_goals
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [gateWord, GateOp.eval, readBit, oneWord, k.isLt]
    · simpa [gateWord, GateOp.eval] using (read_getD k.val ws a)
    · simp only [gateWord, GateOp.eval, List.map_cons, List.map_nil]
      simp only [readBit, BitVec.getLsbD_and, BitVec.getLsbD_or]
      rw [← read_getD, ← read_getD]
      simp [readBit]
    · simp at h₂

theorem wordRunBit (gs : List Gate) (k : Fin width) (roots : List (BitVec width))
    (valid : Monotone2 ⟨gs,0⟩) :
    (wordRun gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)) := by
  induction gs generalizing roots with
  | nil => rfl
  | cons g gs ih =>
    have step := gateBit k roots (valid g (by simp))
    have remainder : Monotone2 ⟨gs,0⟩ := fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
    change (wordRun gs (roots ++ [gateWord roots g])).map (readBit k.val) =
      run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
        (fun w => (roots.map (readBit k.val)).getD w false))])
    rw [ih _ remainder]
    simp only [List.map_append,List.map_singleton,step]

def Available (ws : List (BitVec width)) (x : (BitVec width)) : Prop :=
  x = 0 ∨ x = oneWord ∨ x ∈ ws

inductive BuildStep (ws : List (BitVec width)) : (BitVec width) → Prop
  | conj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a &&& b)
  | disj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a ||| b)

inductive Built (roots : List (BitVec width)) : Nat → List (BitVec width) → Prop
  | base : Built roots 0 roots
  | add {n ws w} : Built roots n ws → BuildStep ws w → ¬Available ws w →
      Built roots (n+1) (ws ++ [w])

theorem available_getD {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w) (i : Nat) :
    Available ws (p.getD i 0) := by
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Or.inl rfl

theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a &&& b) ∨ BuildStep ws (a &&& b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
    exact Or.inl (Or.inl rfl)
  · rw [show oneWord &&& b = b from BitVec.allOnes_and]
    exact Or.inl hb
  · rcases hb with rfl | rfl | hb
    · rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
      exact Or.inl (Or.inl rfl)
    · rw [show a &&& oneWord = a from BitVec.and_allOnes]
      exact Or.inl (Or.inr (Or.inr ha))
    · exact Or.inr (.conj ha hb)

theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a ||| b) ∨ BuildStep ws (a ||| b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
    exact Or.inl hb
  · rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
    exact Or.inl (Or.inr (Or.inl rfl))
  · rcases hb with rfl | rfl | hb
    · rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
      exact Or.inl (Or.inr (Or.inr ha))
    · rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
      exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (.disj ha hb)

theorem gateWord_available {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w)
    (g : Gate) :
    Available ws (gateWord p g) ∨ BuildStep ws (gateWord p g) := by
  have hi (i : Nat) := available_getD h i
  obtain ⟨o, l⟩ := g
  cases o
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (hi a)
    · exact available_and (hi a) (hi b)
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (hi a)
    · exact available_or (hi a) (hi b)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)

theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
    Available (ws ++ [w]) x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_append_left _ h))

theorem wordRun_available (gs : List Gate) (p ws : List (BitVec width)) (n : Nat)
    (hb : Built roots n ws) (h : ∀ w ∈ p, Available ws w) :
    ∃ (k : Nat) (ys : List (BitVec width)), k ≤ n + gs.length ∧ Built roots k ys ∧
      ∀ w ∈ wordRun gs p, Available ys w := by
  induction gs generalizing p ws n with
  | nil => exact ⟨n, ws, by simp, hb, h⟩
  | cons g gs ih =>
    have finish {k : Nat} {ys : List (BitVec width)} (hn : k ≤ n + 1) (hy : Built roots k ys)
        (hay : ∀ w ∈ p ++ [gateWord p g], Available ys w) :
        ∃ (t : Nat) (zs : List (BitVec width)), t ≤ n + (g :: gs).length ∧ Built roots t zs ∧
          ∀ w ∈ wordRun (g :: gs) p, Available zs w := by
      obtain ⟨t, zs, ht, hz, hzmem⟩ := ih _ _ _ hy hay
      exact ⟨t, zs, by simp [List.length_cons] at *; omega, hz, hzmem⟩
    by_cases ha : Available ws (gateWord p g)
    · apply finish (k := n) (ys := ws) (by omega) hb
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact h w hw
      · simpa only [List.mem_singleton.mp hw] using ha
    · have hs := (gateWord_available h g).resolve_left ha
      apply finish (k := n+1) (ys := ws ++ [gateWord p g]) (by omega) (.add hb hs ha)
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact available_append (h w hw)
      · exact Or.inr (Or.inr (List.mem_append_right _ hw))

private theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
    wordRun (gs ++ [g]) roots = wordRun gs roots ++ [gateWord (wordRun gs roots) g] := by
  simp [wordRun, List.foldl_append]

theorem builtLength {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
  induction b with
  | base => rfl
  | add _ _ _ ih => simp [ih, Nat.add_assoc]

private theorem stepData {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
    ∃ (a b : (BitVec width)) (isOr : Bool), a ∈ ws ∧ b ∈ ws ∧
      w = if isOr then a ||| b else a &&& b := by
  cases step with
  | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
  | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩

private theorem appendBinary {n : Nat} {C : Circuit} (old : earlierBinary n C)
    {a b : Nat} {op : GateOp}
    (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
    earlierBinary n ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ := by
  intro i hi
  by_cases before : i < C.gates.length
  · have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ i = gateAt C i := by
      unfold gateAt
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left before]
    rw [same]
    exact old i before
  · have eq : i = C.gates.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    exact ⟨a,b,by simp [gateAt, List.getD_eq_getElem?_getD],aOld,bOld,ne⟩

theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
    ∃ C : Circuit, C.gates.length = k ∧ wordRun C.gates roots = ws ∧
      Monotone2 C ∧ earlierBinary roots.length C := by
  induction build with
  | base =>
    refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
    · simp [Monotone2]
    · intro i h
      simp at h
  | @add k ws w prior step fresh ih =>
    obtain ⟨C,length,encoded,mono,binary⟩ := ih
    obtain ⟨a,b,mode,am,bm,equation⟩ := stepData step
    obtain ⟨i,hi,v_i⟩ := List.getElem_of_mem am
    obtain ⟨j,hj,v_j⟩ := List.getElem_of_mem bm
    have oldLength := builtLength prior
    have different : i ≠ j := by
      intro same
      subst j
      have swap : a = b := v_i.symm.trans v_j
      have eqW : w = a := by
        rw [← swap] at equation
        cases mode <;> simpa using equation
      exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
    let op : GateOp := if mode then .or else .and
    let g : Gate := ⟨op,[i,j]⟩
    let grown : Circuit := ⟨C.gates ++ [g],0⟩
    have evaluated : gateWord ws g = w := by
      have argI : ws.getD i 0 = a := by
        rw [List.getD_eq_getElem _ _ hi]
        exact v_i
      have argJ : ws.getD j 0 = b := by
        rw [List.getD_eq_getElem _ _ hj]
        exact v_j
      rw [equation]
      cases mode <;> simp only [g,op,gateWord,List.map_cons,List.map_nil,Bool.false_eq_true,
        if_false,if_true,argI,argJ]
    refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
    · change wordRun (C.gates ++ [g]) roots = ws ++ [w]
      rw [run_snoc,encoded,evaluated]
    · intro q hq
      rcases List.mem_append.mp hq with inner | appended
      · exact mono q inner
      · obtain rfl := List.mem_singleton.mp appended
        cases mode <;> simp [g,op]
    · exact appendBinary binary (by omega) (by omega) different

private theorem lastInMinimum {k : Nat} {ws : List (BitVec width)}
    (program : Built roots k ws) {target : (BitVec width)} (hits : target ∈ ws) (fresh : target ∉ roots)
    (minimal : ∀ j < k, ¬∃ ys, Built roots j ys ∧ target ∈ ys) :
    0 < k ∧ ws.getD (roots.length+k-1) 0 = target := by
  cases program with
  | base => exact False.elim (fresh hits)
  | @add k starting w run _ _ =>
    have hlen := builtLength run
    have onlyLast : target = w := by
      rcases List.mem_append.mp hits with older | new
      · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
      · exact List.mem_singleton.mp new
    refine ⟨by omega, ?_⟩
    have ix : roots.length+(k+1)-1 = starting.length := by omega
    rw [ix, getD_at']
    exact onlyLast.symm

def represents {n : Nat} (input : Fin width → Fin n → Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
  ∀ p : Fin width, C.eval (List.ofFn (input p)) = readBit p.val target

theorem normalizeSamples {n : Nat} (input : Fin width → Fin n → Bool)
    (roots : List (BitVec width)) (length : roots.length = n)
    (real : ∀ p : Fin width, roots.map (readBit p.val) = List.ofFn (input p))
    (target : (BitVec width)) (proper : target ≠ 0 ∧ target ≠ oneWord ∧ target ∉ roots)
    {C : Circuit} (mono : Monotone2 C) (correct : represents input target C) :
    ∃ D : Circuit, Monotone2 D ∧ represents input target D ∧ D.size ≤ C.size ∧
      earlierBinary n D ∧ D.output + 1 = n+D.size ∧
      ∀ E : Circuit, Monotone2 E → represents input target E → D.size ≤ E.size := by
  classical
  have reaches (F : Circuit) (ok : Monotone2 F) (samples : represents input target F) :
      ∃ k ≤ F.size, ∃ ys, Built roots k ys ∧ target ∈ ys := by
    have output : (wordRun F.gates roots).getD F.output 0 = target := by
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      let i : Fin width := ⟨p,hp⟩
      change readBit p ((wordRun F.gates roots).getD F.output 0) = readBit p target
      rw [read_getD, wordRunBit F.gates i roots ok, real i]
      exact samples i
    obtain ⟨k,ys,upper,run,h⟩ := wordRun_available F.gates roots roots 0
      (Built.base : Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
    have avail := available_getD h F.output
    rw [output] at avail
    exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
      (avail.resolve_left proper.1).resolve_left proper.2.1⟩
  obtain ⟨k,cap,ys,run,hit⟩ := reaches C mono correct
  let good (k : Nat) := ∃ ys, Built roots k ys ∧ target ∈ ys
  have goodSome : ∃ k, good k := ⟨k,ys,run,hit⟩
  let k₀ := Nat.find goodSome
  have kCap : k₀ ≤ C.size := (Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap
  obtain ⟨ys,run,hit⟩ := Nat.find_spec goodSome
  have last := lastInMinimum run hit proper.2.2 (fun _ small => Nat.find_min goodSome small)
  obtain ⟨A,len,tab,mono,binary⟩ := realizeBuilt run
  let D : Circuit := ⟨A.gates,n+k₀-1⟩
  have dlen : D.size = k₀ := len
  have kpos : 0 < k₀ := last.1
  have dOut : D.output+1 = n+D.size := by
    change n+k₀-1+1 = _
    omega
  have same (i : Fin width) : D.eval (List.ofFn (input i)) = readBit i.val target := by
    have eq := wordRunBit A.gates i roots mono
    rw [tab,real i] at eq
    have value := congrArg (fun ls : List Bool => ls.getD (n+k₀-1) false) eq
    have hitLast : ys.getD (n+k₀-1) 0 = target := by simpa only [length] using last.2
    rw [← read_getD,hitLast] at value
    exact value.symm
  refine ⟨D,mono,same,?_,?_,dOut,?_⟩
  · rw [dlen]; exact kCap
  · intro j hj
    obtain ⟨a,b,inputs,ha,hb,distinct⟩ := binary j hj
    exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
  · intro E allows answer
    obtain ⟨q,upper,words,trace,found⟩ := reaches E allows answer
    have smaller : k₀ ≤ q := Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩)
    rw [dlen]
    exact smaller.trans upper

end Group4.Sized

namespace PEqualNP.CircuitMoves

open PEqualNP.CircuitLowerBounds

def eraseRedirect (n m p i : ℕ) : ℕ :=
  if i = n + m then p else if n + m < i then i - 1 else i

def eraseGate (n : ℕ) (C : Circuit) (m p : ℕ) : Circuit :=
  if m < C.gates.length then
    { gates := C.gates.take m ++
        (C.gates.drop (m + 1)).map (fun g => ⟨g.op, g.inputs.map (eraseRedirect n m p)⟩)
      output := eraseRedirect n m p C.output }
  else C

end PEqualNP.CircuitMoves

namespace Group4.Fanout.NoDeadWire

open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset

private def renamed (n m : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (eraseRedirect n m 0)⟩

private theorem drop_gates (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).gates =
      C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) := by
  unfold eraseGate
  rw [ite_eq_left hm]
  rfl

private theorem drop_size (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).size + 1 = C.size := by
  simp only [Circuit.size, drop_gates n m C hm, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

private theorem drop_mono (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (hc : Monotone2 C) : Monotone2 (eraseGate n C m 0) := by
  intro g hg
  rw [drop_gates n m C hm, List.mem_append, List.mem_map] at hg
  rcases hg with l | ⟨u, hu, rfl⟩
  · exact hc g (List.mem_of_mem_take l)
  · have h := hc u (List.mem_of_mem_drop hu)
    exact ⟨h.1, by simpa [renamed] using h.2⟩

private theorem read_append (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false =
      if i < w.length then w.getD i false else if i = w.length then b else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2
    simp
  · have : 1 ≤ i - w.length := by omega
    rw [List.getElem?_eq_none (by simpa using this)]
    rfl

private theorem unread_suffix (n m : ℕ) (gs : List Gate)
    (no : ∀ g ∈ gs, n + m ∉ g.inputs) (before after : List Bool)
    (lengths : before.length = after.length + 1) (loc : n + m ≤ after.length)
    (agree : ∀ i, i ≠ n + m → before.getD i false =
      after.getD (eraseRedirect n m 0 i) false) :
    ∀ i, i ≠ n + m → (run gs before).getD i false =
      (run (gs.map (renamed n m)) after).getD (eraseRedirect n m 0 i) false := by
  induction gs generalizing before after with
  | nil => exact agree
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun j => before.getD j false)
    let c := (renamed n m g).op.eval ((renamed n m g).inputs.map fun j => after.getD j false)
    change ∀ i, i ≠ n + m → (run gs (before ++ [b])).getD i false =
      (run (gs.map (renamed n m)) (after ++ [c])).getD (eraseRedirect n m 0 i) false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
      (by simp; omega)
    have bc : b = c := by
      simp only [b, c, renamed, List.map_map]
      congr 1
      exact List.map_congr_left fun j hj =>
        agree j (fun h => no g List.mem_cons_self (h ▸ hj))
    intro i hi
    have he := agree i hi
    have er : eraseRedirect n m 0 i = (if n + m < i then i - 1 else i) := by
      simp [eraseRedirect, hi]
    rw [read_append, read_append]
    by_cases early : i < before.length
    · have ee : eraseRedirect n m 0 i < after.length := by
        rw [er]
        split_ifs <;> omega
      simpa only [ite_eq_left early, ite_eq_left ee] using he
    · by_cases here : i = before.length
      · have ee : eraseRedirect n m 0 i = after.length := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_left here, ite_eq_right (by omega), ite_eq_left ee]
        exact bc
      · have ee : after.length < eraseRedirect n m 0 i := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_right here, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] :=
  List.getD_eq_getElem _ _ hj

private theorem drop_eval (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (ho : C.output ≠ n + m)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs)
    (xs : List Bool) (len : xs.length = n) :
    C.eval xs = (eraseGate n C m 0).eval xs := by
  let pre := C.gates.take m
  let gs := C.gates.drop (m + 1)
  let a := run pre xs
  let b := C.gates[m].op.eval (C.gates[m].inputs.map fun i => a.getD i false)
  have alen : a.length = n + m := by
    simp [a, pre, run_length, len, Nat.min_eq_left hm.le]
  have gc : C.gates = (pre ++ [C.gates[m]]) ++ gs := by
    simp [pre, gs]
  have old : run C.gates xs = run gs (a ++ [b]) := by
    rw [gc]
    have happ (l r : List Gate) : run (l ++ r) xs = run r (run l xs) := by
      simp [run, List.foldl_append]
    rw [happ, run_snoc]
  have new : run (eraseGate n C m 0).gates xs = run (gs.map (renamed n m)) a := by
    simp [drop_gates n m C hm, run, List.foldl_append, gs, a, pre]
  have out : (eraseGate n C m 0).output = eraseRedirect n m 0 C.output := by
    simp [eraseGate, hm]
  have noSuffix : ∀ g ∈ gs, n + m ∉ g.inputs := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have small : m + 1 + j < C.gates.length := by
      change j < (C.gates.drop (m + 1)).length at hj
      rw [List.length_drop] at hj
      omega
    have no' := no (m + 1 + j) small
    rw [gateAt_eq small] at no'
    simpa only [gs, List.getElem_drop] using no'
  have inputAgree : ∀ i, i ≠ n + m → (a ++ [b]).getD i false =
      a.getD (eraseRedirect n m 0 i) false := by
    intro i hi
    rw [read_append, alen]
    by_cases h : i < n + m
    · simp [h, hi, eraseRedirect, show ¬n + m < i by omega]
    · rw [ite_eq_right h, ite_eq_right hi, eraseRedirect, ite_eq_right hi, ite_eq_left (by omega)]
      exact (List.getD_eq_default _ _ (by omega)).symm
  change (run C.gates xs).getD C.output false =
    (run (eraseGate n C m 0).gates xs).getD (eraseGate n C m 0).output false
  rw [old, new, out]
  exact unread_suffix n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho

private theorem drop_binary (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (shape : earlierBinary n C)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    earlierBinary n (eraseGate n C m 0) := by
  let D := eraseGate n C m 0
  have len : D.gates.length + 1 = C.gates.length := drop_size n m C hm
  have gs : D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) :=
    drop_gates n m C hm
  intro j hj
  change j < D.gates.length at hj
  by_cases pre : j < m
  · have old : j < C.gates.length := by omega
    have eq : gateAt D j = gateAt C j := by
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = gateAt C j
      rw [gs, List.getD_eq_getElem _ _ all,
        List.getElem_append_left (by simpa [List.length_take, Nat.min_eq_left hm.le] using pre),
        List.getElem_take, gateAt_eq old]
    rw [eq]
    exact shape j old
  · have old : j + 1 < C.gates.length := by omega
    have eq : gateAt D j = renamed n m (gateAt C (j+1)) := by
      have after : (C.gates.take m).length ≤ j := by simp [List.length_take]; omega
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = renamed n m (gateAt C (j+1))
      rw [gs, List.getD_eq_getElem _ _ all, List.getElem_append_right after,
        List.getElem_map, List.getElem_drop, gateAt_eq old]
      congr 2
      simp only [List.length_take, Nat.min_eq_left hm.le]
      omega
    obtain ⟨a,b,hp,ha,hb,hab⟩ := shape (j+1) old
    have an : a ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    have bn : b ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    refine ⟨eraseRedirect n m 0 a,eraseRedirect n m 0 b,?_ ,?_ ,?_ ,?_⟩
    · change (gateAt D j).inputs = _
      rw [eq]
      change ((gateAt C (j+1)).inputs.map _) = _
      rw [hp]
      rfl
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega

theorem erase_unused_at {n : ℕ} {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ n + m)
    (unused : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary n D ∧
      D.output + 1 = n + D.size ∧ ∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs := by
  let D := eraseGate n C m 0
  have sizes : D.size + 1 = C.size := drop_size n m C bound
  have above : n + m < C.output := by
    change m < C.size at bound
    omega
  refine ⟨D, sizes, drop_mono n m C bound hm, drop_binary n m C bound hs unused, ?_, ?_⟩
  · have output : D.output = C.output - 1 := by
      simp [D, eraseGate, bound, eraseRedirect, notOutput, above]
    omega
  · exact drop_eval n m C bound notOutput unused

theorem erase_unused {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ 12 + m)
    (unused : ∀ j < C.gates.length, 12 + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary 12 D ∧
      D.output + 1 = 12 + D.size ∧ ∀ xs : List Bool, xs.length = 12 → C.eval xs = D.eval xs :=
  erase_unused_at hm hs last m bound notOutput unused

private theorem run_ignores (gs : List Gate) (w : ℕ)
    (no : ∀ g ∈ gs, w ∉ g.inputs) (x y : List Bool)
    (lengths : x.length = y.length)
    (agree : ∀ j, j ≠ w → x.getD j false = y.getD j false) :
    ∀ j, j ≠ w → (run gs x).getD j false = (run gs y).getD j false := by
  induction gs generalizing x y with
  | nil => exact agree
  | cons g gs ih =>
    let a := g.op.eval (g.inputs.map fun j => x.getD j false)
    let b := g.op.eval (g.inputs.map fun j => y.getD j false)
    have same : a = b := congrArg g.op.eval (List.map_congr_left fun j hj =>
      agree j (fun eq => no g List.mem_cons_self (eq ▸ hj)))
    change ∀ j, j ≠ w → (run gs (x ++ [a])).getD j false =
      (run gs (y ++ [b])).getD j false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
    intro j ne
    rw [read_append, read_append, lengths, same]
    split_ifs <;> first | exact agree j ne | rfl

theorem unread_input_eval {n : ℕ} {C : Circuit} {i : Fin n}
    (out : C.output ≠ i.val)
    (no : ∀ j < C.gates.length, i.val ∉ (gateAt C j).inputs)
    {x y : Fin n → Bool} (agree : ∀ j, j ≠ i → x j = y j) :
    C.eval (List.ofFn x) = C.eval (List.ofFn y) := by
  have noGate : ∀ g ∈ C.gates, i.val ∉ g.inputs := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    simpa only [gateAt_eq hj] using no j hj
  have same : ∀ j, j ≠ i.val →
      (List.ofFn x).getD j false = (List.ofFn y).getD j false := by
    intro j ne
    by_cases small : j < n
    · have hx : j < (List.ofFn x).length := by simpa using small
      have hy : j < (List.ofFn y).length := by simpa using small
      rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy,
        List.getElem_ofFn, List.getElem_ofFn]
      exact agree ⟨j,small⟩ (fun eq => ne (congrArg Fin.val eq))
    · rw [List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]
  exact run_ignores C.gates i.val noGate _ _ (by simp) same _ out

theorem all_used_of_minimal {n : ℕ} {C : Circuit} {P : Circuit → Prop}
    (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size)
    (inUse : ∀ w < n, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (preserve : ∀ D : Circuit, (∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs) → P D)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary n D →
      D.output + 1 = n + D.size → P D → C.size ≤ D.size) :
    ∀ w < n + C.size, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  intro w hw hne
  by_cases h : w < n
  · exact inUse w h hne
  · by_contra! no
    let m := w-n
    have eq : n+m=w := by dsimp [m]; omega
    have small : m < C.gates.length := by change m < C.size; omega
    obtain ⟨D, ds, dm, db, dl, same⟩ :=
      erase_unused_at hm hs last m small (by omega) (by simpa [eq] using no)
    have mc := minimal D dm db dl (preserve D same)
    omega

private theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
    (no : ∀ t, v ∉ D.parents t) {P Q : Finset (Fin N)}
    (same : ∀ w, w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w, w ≠ v → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h : w ∈ D.input
    · rw [D.inputValue _ _ h, D.inputValue _ _ h, decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu
      exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))

private theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12 + C.size)
    (rep : Represents A C)
    (rowOff : ∀ r, ∃ c, A r c = false) (colOff : ∀ c, ∃ r, A r c = false)
    (rowOn : ∀ r, ∃ c, A r c = true) (colOn : ∀ c, ∃ r, A r c = true)
    (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
    ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  let D := toOrdered 12 C hm hs
  let v : Wire 12 C := ⟨w,by omega⟩
  let o : Wire 12 C := ⟨C.output,ho⟩
  have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
  have one := output_singleton_false hm hs ho rep rowOff colOff
  by_contra! hn
  have no : ∀ t, v ∉ D.parents t := by
    intro t hit
    have ht : ¬ t.val < 12 := by
      intro h
      rw [D.inputParents _ (raw_mem t h)] at hit
      simp at hit
    have hit' := physical_parent (hm := hm) (hs := hs) hit
    have lim := t.isLt
    change t.val < 12 + C.gates.length at lim
    exact hn _ (by omega) hit'
  have compare (a b : Wire 12 C) (h1 : v = a) :
      D.value {a,b} o = D.value {b} o := by
    apply value_ignore D no _ o ne
    intro u hu
    have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
    simp [ux]
  by_cases r : w < 6
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift C j) (raw_mem _ (by simp [colLift,inputLift]; omega))
    have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift C i) (raw_mem _ (by simp [rowLift,inputLift]; omega))
    have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
    have same := compare (colLift C j) (rowLift C i) e
    have perm : ({colLift C j, rowLift C i} : Finset (Wire 12 C)) =
        {rowLift C i, colLift C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

end Group4.Fanout.NoDeadWire

namespace Group4.Fanout

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def uses (pred : V → Finset V) (v : V) : Finset V :=
  univ.filter fun w => v ∈ pred w

def leaving (pred : V → Finset V) (wires : Finset V) : Finset V :=
  univ.filter fun w => w ∉ wires ∧ ∃ v ∈ wires, v ∈ pred w

theorem sum_uses (pred : V → Finset V) (wires : Finset V) :
    (∑ v ∈ wires, (uses pred v).card) =
      ∑ w : V, (pred w ∩ wires).card := by
  classical
  calc
    _ = ∑ v ∈ wires, ∑ w : V, if v ∈ pred w then 1 else 0 := by
      simp [uses, sum_boole]
    _ = ∑ w : V, ∑ v ∈ wires, if v ∈ pred w then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      apply congrArg Finset.card
      ext v
      simp [and_comm]

theorem leaving_le (pred : V → Finset V) (wires : Finset V) {source : V}
    (hs : source ∈ wires)
    (reachable : ∀ v ∈ wires, v ≠ source → (pred v ∩ wires).Nonempty)
    :
    (leaving pred wires).card ≤ 1 + ∑ v ∈ wires, ((uses pred v).card - 1) := by
  classical
  let boundary := leaving pred wires
  have dis : Disjoint wires boundary := by
    rw [Finset.disjoint_left]
    intro w hw hb
    exact (Finset.mem_filter.mp hb).2.1 hw
  have boundaryCard : boundary.card ≤ ∑ v ∈ boundary, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := boundary) (f := fun _ => 1) (g := fun v => (pred v ∩ wires).card)
      (fun a ha => by
        obtain ⟨a',ha',hpred⟩ := (Finset.mem_filter.mp ha).2.2
        exact card_pos.mpr ⟨a', mem_inter.mpr ⟨hpred, ha'⟩⟩)
    simpa using h
  have wiresCard : wires.card - 1 ≤ ∑ v ∈ wires, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := wires.erase source) (f := fun _ => 1)
      (g := fun v => (pred v ∩ wires).card)
      (fun v hv => card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
    have k := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card) (erase_subset source wires)
    simpa [card_erase_of_mem hs] using h.trans k
  have both := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card)
    (subset_univ (wires ∪ boundary))
  rw [sum_union dis, ← sum_uses pred wires] at both
  have outSum : (∑ v ∈ wires, (uses pred v).card) ≤
      (∑ v ∈ wires, ((uses pred v).card - 1)) + wires.card := by
    rw [card_eq_sum_ones wires, ← sum_add_distrib]
    exact sum_le_sum (fun w _ => by omega)
  have : (leaving pred wires).card = boundary.card := rfl
  have positive : 0 < wires.card := card_pos.mpr ⟨source, hs⟩
  omega

end Group4.Fanout

namespace Group4.Fanout

open Finset
open scoped BigOperators

private theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
    {pred : V → Finset V} {A : Finset V} {w : V} :
    w ∈ leaving pred A ↔ w ∉ A ∧ ∃ v ∈ A, v ∈ pred w := by
  simp [leaving]

namespace OrderedCircuit

variable {N : Nat} {D : OrderedCircuit N}

theorem parent_pair_of_card {g a b : Fin N} (ha : a ∈ D.parents g)
    (hb : b ∈ D.parents g) (hne : a ≠ b) :
    D.parents g = {a,b} := by
  have hgi : g ∉ D.input := fun h => by simp [D.inputParents _ h] at ha
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  · rw [D.parentsCard _ hgi]
    simp [hne]

namespace Sparse

variable (S : D.Sparse)

noncomputable def excess (_S : D.Sparse) : Nat :=
  ∑ w : Fin N, (D.outdeg w - 1)

theorem excess_count (hn : 0 < N) :
    S.excess + (N - 1) = 2 * (N - D.input.card) := by
  classical
  have hsum := sum_uses D.parents (univ : Finset (Fin N))
  change (∑ w : Fin N, D.outdeg w) = _ at hsum
  simp only [inter_univ] at hsum
  have gateDec : ∀ w, (D.parents w).card = if w ∈ D.input then 0 else 2 := by
    intro w
    by_cases hw : w ∈ D.input
    · simp [hw, D.inputParents _ hw]
    · simp [hw, D.parentsCard _ hw]
  have totalOut : (∑ w : Fin N, D.outdeg w) = 2 * (N - D.input.card) := by
    rw [hsum]
    simp_rw [gateDec]
    rw [sum_ite]
    simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _), Nat.mul_comm]
  let nonoutput : Finset (Fin N) := univ.erase S.output
  have output0 : D.outdeg S.output = 0 := by simp [outdeg, S.outputNoUsers]
  have hrem1 := sum_erase_add univ (fun w : Fin N => D.outdeg w - 1)
    (mem_univ S.output)
  have hrem2 := sum_erase_add univ D.outdeg (mem_univ S.output)
  simp only [output0, Nat.zero_sub, Nat.add_zero] at hrem1 hrem2
  have hs : (∑ x ∈ nonoutput, (D.outdeg x - 1)) + nonoutput.card =
      ∑ x ∈ nonoutput, D.outdeg x := by
    rw [card_eq_sum_ones nonoutput, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    have pos := S.everyWireUsed w (ne_of_mem_erase hw)
    simpa using Nat.sub_add_cancel (show 1 ≤ D.outdeg w by omega)
  have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
  unfold excess
  rw [←hrem1, ←hnon, hs, hrem2, totalOut]

def active (_S : D.Sparse) (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => D.value {x} w = true

theorem active_eq {x w} : w ∈ S.active x ↔ D.value {x} w = true := by
  simp [active]

theorem active_parent {x} (hx : x ∈ D.input) :
    ∀ w ∈ S.active x, w ≠ x → (D.parents w ∩ S.active x).Nonempty := by
  intro w hw hne
  have val := S.active_eq.mp hw
  have hin : w ∉ D.input := by
    intro q
    simpa [D.inputValue _ _ q, hne] using val
  rw [D.gateValue _ _ hin] at val
  cases p : D.isOr w
  · simp [p] at val
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard _ hin]; decide : 0 < (D.parents w).card)
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr (val _ hv)⟩⟩
  · simp [p] at val
    obtain ⟨v, hv, yes⟩ := val
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr yes⟩⟩

theorem boundary_le_branch_excess {x} (hx : x ∈ D.input) (T : Finset (Fin N))
    (ht : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (leaving D.parents (S.active x)).card ≤
      1 + (S.active x ∩ T).card + (S.excess - T.card) := by
  classical
  have hxact : x ∈ S.active x := by
    simp [active, D.inputValue _ _ hx]
  have general := leaving_le D.parents (S.active x)
    (source := x) hxact (S.active_parent hx)
  change (leaving D.parents (S.active x)).card ≤
    1 + ∑ w ∈ S.active x, (D.outdeg w - 1) at general
  let fee (w : Fin N) : Nat := if w ∈ T then 1 else 0
  let remainder (w : Fin N) : Nat := D.outdeg w - 1 - fee w
  have split (A : Finset (Fin N)) :
      (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, remainder w := by
    have pieces (w : Fin N) : D.outdeg w - 1 = fee w + remainder w := by
      by_cases hT : w ∈ T
      · have pos := ht w hT
        simp only [fee, hT, ite_true, remainder]
        omega
      · simp [fee, hT, remainder]
    simp_rw [pieces]
    rw [sum_add_distrib]
    have check : A.filter (fun w => w ∈ T) = A ∩ T := by
      ext w
      simp
    congr 1
    simp only [fee, sum_boole, check, Nat.cast_id]
  have limits := sum_le_sum_of_subset (f := remainder) (subset_univ (S.active x))
  have total := split univ
  change S.excess = _ at total
  rw [univ_inter] at total
  rw [split] at general
  omega

instance decidableAdj (v w) : Decidable (S.Adj v w) := by
  unfold Adj
  infer_instance

noncomputable instance decidableBranch (w) : Decidable (S.Branch w) := by
  unfold Branch
  infer_instance

noncomputable def branchReps (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter S.Branch

noncomputable def unbranchReps (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter fun w => ¬ S.Branch w

def dominates (R : Finset (Fin N)) (v w : Fin N) : Prop :=
  ∀ z ∈ R, S.Adj w z → S.Adj v z

instance decidableDominates (R) (v w) : Decidable (S.dominates R v w) := by
  unfold dominates
  infer_instance

noncomputable def dominated (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  ((S.branchReps R).erase v).filter (S.dominates R v)

noncomputable def unbranchNbrs (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  (S.unbranchReps R).filter (S.Adj v)

noncomputable def branchWires (R : Finset (Fin N)) : Finset (Fin N) :=
  (S.branchReps R).image D.endWire

theorem branch_count_le_excess {R : Finset (Fin N)}
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w) :
    (S.branchReps R).card ≤ S.excess := by
  classical
  let T := S.branchWires R
  have same : T.card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  have paid : T.card ≤ ∑ w ∈ T, (D.outdeg w - 1) := by
    rw [card_eq_sum_ones T]
    apply sum_le_sum
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have take : 2 ≤ D.outdeg (D.endWire v) := (mem_filter.mp hv).2
    omega
  rw [←same]
  exact paid.trans (sum_le_sum_of_subset (f := fun w => D.outdeg w - 1) (subset_univ T))

theorem active_branch_card {R : Finset (Fin N)} (sub : R ⊆ D.input) {x : Fin N} :
    (S.active x ∩ S.branchWires R).card ≤ 1 + (S.dominated R x).card := by
  classical
  have inc : S.active x ∩ S.branchWires R ⊆ (insert x (S.dominated R x)).image D.endWire := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
    have vi : v ∈ D.input := sub ((mem_filter.mp hv).1)
    have sig := S.active_eq.mp (mem_inter.mp hw).1
    have dom : S.dominates R x v := fun z _ hvz => S.support_dominates vi sig z hvz
    apply mem_image.mpr
    refine ⟨v, ?_,rfl⟩
    by_cases e : v = x
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩, dom⟩)
  exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))

theorem branch_compact_capacity {R : Finset (Fin N)} (sub : R ⊆ D.input)
    {v : Fin N} (hv : v ∈ R) :
    (leaving D.parents (S.active v)).card ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card) := by
  have hT : ∀ w ∈ S.branchWires R, 2 ≤ D.outdeg w := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hx).2
  have hi := S.boundary_le_branch_excess (sub hv) _ hT
  have hc := S.active_branch_card sub (x := v)
  omega

def needsNewExit (R : Finset (Fin N)) (v : Fin N) : Prop :=
  ∃ p ∈ S.branchReps R, S.Adj v p ∧ ∀ u ∈ S.unbranchNbrs R v, ¬ S.dominates R p u

noncomputable instance decidableNeedsNewExit (R) (v) :
    Decidable (S.needsNewExit R v) := by
  unfold needsNewExit
  infer_instance

theorem branch_exit_requirement {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v : Fin N} (hv : v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      (leaving D.parents (S.active v)).card := by
  classical
  let U := S.unbranchNbrs R v
  let L := leaving D.parents (S.active v)
  have hvI := sub hv
  have parts (u : Fin N) (hu : u ∈ U) : u ∈ R ∧ ¬S.Branch u ∧ S.Adj v u := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    obtain ⟨hu,hn⟩ := mem_filter.mp h₁
    exact ⟨hu,hn,h₂⟩
  have found (u : Fin N) (hu : u ∈ U) : ∃ g, D.AndExit u g :=
    S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1 hvI (S.adj_symm (parts u hu).2.2)
  let ex (u : Fin N) : Fin N := if h : u ∈ U then Classical.choose (found u h) else v
  have hx (u : Fin N) (hu : u ∈ U) : D.AndExit u (ex u) := by
    simp only [ex, dif_pos hu]
    exact Classical.choose_spec (found u hu)
  have hsub : U.image ex ⊆ L := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    have hi := parts u hu
    obtain ⟨off,z,hz,on⟩ := S.single_exit_boundary (sub hi.1) hvI (S.adj_symm hi.2.2) (hx u hu)
    apply mem_leaving_iff.mpr
    refine ⟨?_, z, S.active_eq.mpr on, hz⟩
    intro yes
    exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
  have hsame : (U.image ex).card = U.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have hA := parts a ha
    have hB := parts b hb
    apply separate hA.1 hB.1
    have exB : D.AndExit b (ex a) := hab.symm ▸ hx b hb
    exact S.single_exit_injective hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
  change U.card + (if S.needsNewExit R v then 1 else 0) ≤ L.card
  by_cases need : S.needsNewExit R v
  · rw [if_pos need]
    obtain ⟨p,hp,hvp,hn⟩ := need
    have hpI : p ∈ D.input := sub ((mem_filter.mp hp).1)
    obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩ := S.first_meet hvI hpI hvp
    have hg : g ∈ L := by
      apply mem_leaving_iff.mpr
      refine ⟨?_, a, S.active_eq.mpr ona, ha⟩
      intro yes
      exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
    have fresh : g ∉ U.image ex := by
      intro same
      obtain ⟨u,hu,eq⟩ := mem_image.mp same
      have exit : D.AndExit u g := eq ▸ hx u hu
      have m := D.exit_parent exit
      rw [parent_pair_of_card ha hb diff, mem_insert, mem_singleton] at m
      have uh := parts u hu
      rcases m with ea | eb
      · have vu : D.value {v} (D.endWire u) = true := ea.symm ▸ ona
        exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
      · have pu : D.value {p} (D.endWire u) = true := eb.symm ▸ onb
        apply (hn _ hu)
        exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
    have ct := card_le_card (insert_subset hg hsub)
    rw [card_insert_of_notMem fresh, hsame] at ct
    exact ct
  · have facts := card_le_card hsub
    rw [hsame] at facts
    simpa [need] using facts

theorem branch_graph_necessary {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v : Fin N} (hv : v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchReps R).card) := by
  have hi := S.branch_exit_requirement sub separate hv
  have hc := S.branch_compact_capacity sub hv
  have eq : (S.branchWires R).card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  rw [eq] at hc
  exact hi.trans hc

end Sparse

end OrderedCircuit

end Group4.Fanout

namespace Group4.Finite

abbrev Matching := List (Nat × Nat)
abbrev Graph := List Nat

def maskOf (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0

def countBits (n w : Nat) : Nat := (List.range n).countP w.testBit

def members (n w : Nat) : List Nat := (List.range n).filter w.testBit

def locate (classes : List Nat) (v : Nat) : Nat := (classes.findIdx? (fun s => s.testBit v)).getD 0

def full (n : Nat) : Nat := (1 <<< n)-1

def neighborhoods (graph : Graph) (v : Nat) : Nat := graph.getD v 0

def others (n v : Nat) : Nat := full n ^^^ (1 <<< v)

def possibleDominates (g z : Graph) (b r : Nat) : Bool :=
  (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0

def pays (g z : Graph) (u limit : Nat) : Bool :=
  let n := g.length
  let b := full n ^^^ u
  let bCount := countBits n b
  bCount ≤ limit && (members n b).all fun v =>
    let peers := ((members n (b &&& others n v)).filter (possibleDominates g z v)).length
    let demand := members n (neighborhoods g v &&& u)
    let branchEdge := (members n (neighborhoods g v &&& b)).any (fun w =>
      demand.all (fun j => !possibleDominates g z w j))
    demand.length + (if branchEdge then 1 else 0) ≤ 2 + (limit-bCount) + peers

def arcMasks (n : Nat) (arcs : List (Nat × Nat)) : Graph :=
  (List.range n).map (fun i => arcs.foldl
    (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
      else if b == i then acc ||| (1 <<< a) else acc) 0)

def complement (g : Graph) : Graph :=
  g.map (fun mask => full g.length ^^^ mask)

end Group4.Finite
namespace Group4.Finite

theorem one_shift_test (p q : Nat) : (1 <<< p).testBit q = decide (q = p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem members_mem {n m q : Nat} : q ∈ members n m ↔ q < n ∧ m.testBit q = true := by
  simp [members]

theorem members_count (n m : Nat) : (members n m).length = countBits n m := by
  simp [members, countBits, List.countP_eq_length_filter]

private theorem maskFold_bit (l : List Nat) (i acc : Nat) :
    (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
      (acc.testBit i || decide (i ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, one_shift_test]
    simp [Bool.or_assoc]

theorem maskOf_bit (l : List Nat) (i : Nat) : (maskOf l).testBit i = decide (i ∈ l) := by
  simp [maskOf, maskFold_bit]

private def touch (i acc : Nat) (e : Nat × Nat) : Nat :=
  if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc

private def endpoints (i j : Nat) (e : Nat × Nat) : Prop :=
  (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j)

private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
    Decidable (endpoints i j e) := by
  unfold endpoints
  infer_instance

private theorem touch_bit (i j acc : Nat) (e : Nat × Nat) :
    (touch i acc e).testBit j = (acc.testBit j || decide (endpoints i j e)) := by
  rcases e with ⟨a,b⟩
  change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
    (acc.testBit j || decide (endpoints i j (a,b)))
  by_cases h₁ : a = i
  · have eq : (j=b) ↔ endpoints i j (a,b) := by
      unfold endpoints
      dsimp
      omega
    rw [if_pos h₁, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
  · by_cases h₂ : b = i
    · have eq : (j=a) ↔ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      rw [if_neg h₁, if_pos h₂, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
    · have neq : ¬ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      simp [h₁,h₂,neq]

private theorem arcs_fold_bit (l : List (Nat × Nat)) (i j acc : Nat) :
    (l.foldl (touch i) acc).testBit j =
      (acc.testBit j || l.any (fun e => decide (endpoints i j e))) := by
  induction l generalizing acc with
  | nil => simp
  | cons e t ih =>
    rw [List.foldl_cons, ih, touch_bit, Bool.or_assoc, List.any_cons]

theorem arcs_testBit {n i j : Nat} (l : List (Nat × Nat)) (h : i < n) :
    (neighborhoods (arcMasks n l) i).testBit j = true ↔
      ∃ e ∈ l, (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j) := by
  have g : neighborhoods (arcMasks n l) i = l.foldl (touch i) 0 := by
    unfold neighborhoods
    rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
    simp [arcMasks] <;> (congr 1 <;> rfl)
  simp [g, arcs_fold_bit, endpoints]

end Group4.Finite

namespace Group4.Finite

def arc (g : Graph) (p q : Nat) : Bool := (neighborhoods g p).testBit q

def pairConflict (g z : Graph) (p q : Nat) : Bool :=
  arc g p q && !(members g.length (neighborhoods g p)).all (fun u =>
    (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0)

def conflictMasks (g z : Graph) : Graph :=
  (List.range g.length).map fun p =>
    maskOf ((List.range g.length).filter fun q => pairConflict g z p q || pairConflict g z q p)

def canAdd (g forbidden : Graph) (p chosen : Nat) : Bool :=
  let ns := neighborhoods g p &&& chosen
  (neighborhoods forbidden p &&& chosen) == 0 &&
    (ns == 0 ||
      ((ns &&& (ns - 1)) == 0 && (neighborhoods g ns.log2 &&& chosen) == 0))

def grow (g forbidden : Graph) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, chosen => [chosen]
  | rem+1, p, skip, chosen =>
    (if canAdd g forbidden p chosen then
      grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
    else []) ++
    (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)

def passingFast (g z : Graph) (cap : Nat) : List Nat :=
  (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)

def consume (bits : List Bool) (p chosen : Nat) : Nat :=
  match bits with
  | [] => chosen
  | use :: rest => consume rest (p+1) (if use then chosen ||| (1 <<< p) else chosen)

def validSteps (g bad : Graph) (bits : List Bool) (p chosen : Nat) : Prop :=
  match bits with
  | [] => True
  | use :: rest =>
    if use then
      canAdd g bad p chosen = true ∧ validSteps g bad rest (p+1) (chosen ||| (1 <<< p))
    else validSteps g bad rest (p+1) chosen

theorem grow_complete (g bad : Graph) (bits : List Bool) (p chosen skip : Nat)
    (budget : bits.count false ≤ skip)
    (follows : validSteps g bad bits p chosen) :
    consume bits p chosen ∈ grow g bad bits.length p skip chosen := by
  induction bits generalizing p chosen skip with
  | nil => simp [consume, grow]
  | cons x xs ih =>
    cases x
    · have positive : skip ≠ 0 := by simp at budget; omega
      simp only [List.count_cons_self, List.length_cons] at budget ⊢
      simp only [consume, grow, Bool.false_eq_true, ↓reduceIte, if_neg positive]
      apply List.mem_append_right
      apply ih
      · omega
      · simpa [validSteps] using follows
    · have h : canAdd g bad p chosen = true ∧
          validSteps g bad xs (p+1) (chosen ||| (1 <<< p)) := by
        simpa [validSteps] using follows
      simp only [List.count_cons, Bool.false_eq_true, beq_false, List.length_cons] at budget ⊢
      simp only [consume, grow, ↓reduceIte, if_pos h.1]
      apply List.mem_append_left
      apply ih
      · simpa using budget
      · exact h.2

end Group4.Finite

namespace Group4.Finite

theorem and_mask_zero {m : Nat} {l : List Nat}
    (h : ∀ i ∈ l, m.testBit i = false) : m &&& maskOf l = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,maskOf_bit]
  by_cases p : i ∈ l
  · simp [p,h i p]
  · simp [p]

theorem and_mask_single {m : Nat} {l : List Nat} {q : Nat}
    (hq : q ∈ l) (on : m.testBit q = true)
    (unique : ∀ i ∈ l, m.testBit i = true → i=q) :
    m &&& maskOf l = 1 <<< q := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,maskOf_bit,one_shift_test]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩

theorem canAdd_of_relation (g forbidden : Graph) (p : Nat) (selected : List Nat)
    (compatible : ∀ q ∈ selected, (neighborhoods forbidden p).testBit q = false)
    (oneNbr : ∀ q ∈ selected, ∀ r ∈ selected, arc g p q = true → arc g p r = true → q=r)
    (disconnected : ∀ q ∈ selected, arc g p q = true → ∀ r ∈ selected, arc g q r = false) :
    canAdd g forbidden p (maskOf selected) = true := by
  have noBad := and_mask_zero compatible
  unfold canAdd
  dsimp
  rw [noBad]
  by_cases h : ∃ q ∈ selected, arc g p q = true
  · obtain ⟨q,hq,hx⟩ := h
    have sq := and_mask_single hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
    have sg : (1 <<< q : Nat) &&& ((1 <<< q) - 1) = 0 := by
      simp [Nat.shiftLeft_eq]
    have ln : (1 <<< q : Nat).log2 = q := by simp [Nat.shiftLeft_eq, Nat.log2_two_pow]
    have qnone := and_mask_zero (disconnected q hq hx)
    simp [sq,sg,ln,qnone]
  · have zero : neighborhoods g p &&& maskOf selected = 0 := by
      apply and_mask_zero
      intro q hq
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ⟨q,hq,yes⟩
    simp [zero]

def selectedIndices : Nat → List Bool → List Nat
  | _, [] => []
  | p, b::bs => if b then p :: selectedIndices (p+1) bs else selectedIndices (p+1) bs

theorem maskOf_append (a b : List Nat) : maskOf (a++b) = maskOf a ||| maskOf b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [maskOf_bit]

theorem maskOf_singleton (p : Nat) : maskOf [p] = 1 <<< p := by
  simp [maskOf]

theorem mask_append_single (l : List Nat) (p : Nat) : maskOf (l++[p]) = maskOf l ||| (1 <<< p) := by
  rw [maskOf_append,maskOf_singleton]

theorem consume_selected (bits : List Bool) (p : Nat) (prior : List Nat) :
    consume bits p (maskOf prior) = maskOf (prior ++ selectedIndices p bits) := by
  induction bits generalizing p prior with
  | nil => simp [consume,selectedIndices]
  | cons b tail ih =>
    cases b
    · simp [consume,selectedIndices,ih]
    · simp only [consume,selectedIndices,ite_true,← mask_append_single,ih]
      rw [List.append_assoc]
      rfl

theorem valid_selected_steps (g bad : Graph) (bits : List Bool) (p : Nat) (prior : List Nat)
    (R : Nat → Prop) (prev : ∀ q ∈ prior, q < p ∧ R q)
    (future : ∀ q ∈ selectedIndices p bits, R q)
    (can : ∀ r, R r → ∀ known : List Nat, (∀ q ∈ known, q < r ∧ R q) →
      canAdd g bad r (maskOf known) = true) :
    validSteps g bad bits p (maskOf prior) := by
  induction bits generalizing p prior with
  | nil => trivial
  | cons b tail ih =>
    cases b
    · change validSteps g bad tail (p+1) (maskOf prior)
      apply ih
      · intro q hq
        obtain ⟨hq',hRq⟩ := prev q hq
        exact ⟨by omega,hRq⟩
      · exact future
    · change canAdd g bad p (maskOf prior) = true ∧
        validSteps g bad tail (p+1) (maskOf prior ||| (1 <<< p))
      have hp : R p := future p (by simp [selectedIndices])
      refine ⟨can p hp prior prev,?_⟩
      rw [← mask_append_single]
      apply ih
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · obtain ⟨h0,hR⟩ := prev q h
          exact ⟨by omega,hR⟩
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨Nat.lt_succ_self _,hp⟩
      · exact fun q hq => future q (by simp [selectedIndices,hq])

theorem grow_of_selected (g bad : Graph) (bits : List Bool) (cap : Nat)
    (R : Nat → Prop) (budget : bits.count false ≤ cap)
    (future : ∀ q ∈ selectedIndices 0 bits, R q)
    (can : ∀ p, R p → ∀ prior : List Nat, (∀ q ∈ prior, q < p ∧ R q) →
      canAdd g bad p (maskOf prior) = true) :
    maskOf (selectedIndices 0 bits) ∈ grow g bad bits.length 0 cap 0 := by
  have steps := valid_selected_steps g bad bits 0 [] R (by simp) future can
  have yes := grow_complete g bad bits 0 (maskOf []) cap budget steps
  rw [consume_selected] at yes
  simpa [maskOf] using yes

theorem selectedIndices_filter (p count : Nat) (f : Nat → Bool) :
    selectedIndices p ((List.range' p count).map f) = (List.range' p count).filter f := by
  induction count generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.range', List.map_cons, List.filter_cons]
    by_cases h : f p = true <;> simp [selectedIndices,h,ih]

theorem branch_count_false (n u : Nat) :
    ((List.range n).map u.testBit).count false = countBits n (full n ^^^ u) := by
  simp only [List.count_eq_countP,List.countP_map,countBits]
  apply List.countP_congr
  intro j hj
  have lt := List.mem_range.mp hj
  have fullBit : (full n).testBit j = true := by simp [full,Nat.shiftLeft_eq,lt]
  rw [Nat.testBit_xor,fullBit,Bool.true_xor]
  change (u.testBit j == false) = true ↔ (!u.testBit j) = true
  cases u.testBit j <;> decide

theorem maskOf_members {n u : Nat} (outside : ∀ i, n ≤ i → u.testBit i = false) :
    maskOf (members n u) = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [maskOf_bit,decide_eq_true_eq,members_mem]
  constructor
  · exact And.right
  · intro h
    by_cases ih : i<n
    · exact ⟨ih,h⟩
    · rw [outside i (Nat.le_of_not_lt ih)] at h
      contradiction

theorem passingFast_of_cap {g z : Graph} {u cap : Nat}
    (outside : ∀ i, g.length ≤ i → u.testBit i = false)
    (budget : countBits g.length (full g.length ^^^ u) ≤ cap)
    (can : ∀ p, p < g.length → u.testBit p = true →
      ∀ known : List Nat, (∀ q ∈ known, q < p ∧ q < g.length ∧ u.testBit q = true) →
        canAdd g (conflictMasks g z) p (maskOf known) = true)
    (payment : pays g z u cap = true) :
    u ∈ passingFast g z cap := by
  let n := g.length
  let bs := (List.range n).map u.testBit
  have hselected : selectedIndices 0 bs = members n u := by
    simp only [bs,members,List.range_eq_range']
    exact selectedIndices_filter 0 n u.testBit
  have hfuel : bs.count false ≤ cap := by
    exact (branch_count_false n u).trans_le budget
  have selection : ∀ q ∈ selectedIndices 0 bs, q<n ∧ u.testBit q = true := by
    intro q hq
    rw [hselected] at hq
    exact members_mem.mp hq
  have h := grow_of_selected g (conflictMasks g z) bs cap
    (fun q => q<n ∧ u.testBit q = true) hfuel selection
    (fun p hp known prev => can p hp.1 hp.2 known prev)
  have length : bs.length = g.length := by simp [bs,n]
  rw [hselected,maskOf_members outside,length] at h
  exact List.mem_filter.mpr ⟨h,payment⟩

end Group4.Finite

namespace Group4.Finite

theorem pairConflict_false {g z : Graph} {p q : Nat}
    (rowBound : ∀ j, g.length ≤ j → arc g q j = false)
    (compatible : arc g p q = true →
      ∀ a b, a < g.length → b < g.length →
        arc g p a = true → arc g q b = true → arc z a b = false ∧ a ≠ b) :
    pairConflict g z p q = false := by
  by_cases hit : arc g p q = true
  · have all :
        (members g.length (neighborhoods g p)).all
          (fun u => (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨hr,onA⟩ := members_mem.mp ha
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.testBit_zero]
      by_cases hb : b < g.length
      · by_cases onB : arc g q b = true
        · obtain ⟨off,ne⟩ := compatible hit a b hr hb onA onB
          have bne : b ≠ a := fun e => ne e.symm
          simp [show (neighborhoods z a).testBit b = false from off, bne]
        · have no : (neighborhoods g q).testBit b = false := Bool.eq_false_iff.mpr onB
          simp [no]
      · have no : (neighborhoods g q).testBit b = false := rowBound b (Nat.le_of_not_lt hb)
        simp [no]
    unfold pairConflict
    rw [hit,all]
    rfl
  · have no := Bool.eq_false_iff.mpr hit
    simp [pairConflict,no]

theorem conflict_mask_bit_false {g z : Graph} {p q : Nat} (hp : p < g.length)
    (h1 : pairConflict g z p q = false) (h2 : pairConflict g z q p = false) :
    (neighborhoods (conflictMasks g z) p).testBit q = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
  simp [conflictMasks,maskOf_bit,h1,h2]

end Group4.Finite

namespace Group4.Finite

theorem possibleDominates_relax {g z G Z : Graph}
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
    {v r : Nat} (strong : possibleDominates G Z v r = true) :
    possibleDominates g z v r = true := by
  have final : neighborhoods G r &&& (neighborhoods Z v ||| (1 <<< v)) = 0 :=
    beq_iff_eq.mp strong
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp bad
  have L := keptTrue r bit left
  unfold arc at L
  have R : ((neighborhoods Z v).testBit bit || (1 <<< v).testBit bit) = true := by
    apply Bool.or_eq_true_iff.mpr
    exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
  have truth := Bool.and_eq_true_iff.mpr ⟨L,R⟩
  rw [← Nat.testBit_or, ← Nat.testBit_and, final, Nat.zero_testBit] at truth
  contradiction

theorem members_nodup (n mask : Nat) : (members n mask).Nodup :=
  (List.nodup_range (n := n)).filter _

theorem pays_relax {g z G Z : Graph} (same : g.length = G.length)
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
    {u cap : Nat} (bound : pays G Z u cap = true) : pays g z u cap = true := by
  let n := G.length
  let b := full n ^^^ u
  let bCount := countBits n b
  simp only [pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
  refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
  intro v vb
  have bv := of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
  let d := members n (neighborhoods g v &&& u)
  let D := members n (neighborhoods G v &&& u)
  let p := (members n (b &&& others n v)).filter (possibleDominates g z v)
  let P := (members n (b &&& others n v)).filter (possibleDominates G Z v)
  let extra (g z : Graph) (l : List Nat) :=
    (members n (neighborhoods g v &&& b)).any fun w =>
      l.all fun j => !possibleDominates g z w j
  have adjSubset (mask : Nat) :
      members n (neighborhoods g v &&& mask) ⊆
        members n (neighborhoods G v &&& mask) := by
    intro a ha
    rw [members_mem,Nat.testBit_and,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
  have ds : d ⊆ D := adjSubset u
  have nd : d.Nodup := members_nodup _ _
  have bigNodup : D.Nodup := members_nodup _ _
  have pNodup : P.Nodup := (members_nodup _ _).filter _
  have peer_included : P ⊆ p := by
    intro a ha
    obtain ⟨mem,dom⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨mem,possibleDominates_relax keptTrue keptFalse dom⟩
  have peer_count := pNodup.length_le_of_subset peer_included
  have deg_count := nd.length_le_of_subset ds
  have strictCount :
      d.length + (if extra g z d then 1 else 0) ≤
        D.length + (if extra G Z D then 1 else 0) := by
    by_cases eq : d.length = D.length
    · have memEq : ∀ a ∈ D, a ∈ d := by
        have inc : d.toFinset ⊆ D.toFinset := fun a h =>
          List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
        have card : D.toFinset.card ≤ d.toFinset.card := by
          rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
        have eqF := Finset.eq_of_subset_of_card_le inc card
        intro a ha
        rw [← List.mem_toFinset, eqF]
        exact List.mem_toFinset.mpr ha
      by_cases fresh : extra g z d = true
      · obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp fresh
        have new : extra G Z D = true := List.any_eq_true.mpr ⟨w,adjSubset b hw,by
          apply List.all_eq_true.mpr
          intro j hj
          have no := List.all_eq_true.mp yes j (memEq j hj)
          cases e : possibleDominates G Z w j
          · rfl
          · have := possibleDominates_relax keptTrue keptFalse e
            simp [this] at no⟩
        simp [eq,fresh,new]
      · simp [eq,fresh]
    · have lt : d.length < D.length := by omega
      split_ifs <;> omega
  change (D.length + (if extra G Z D then 1 else 0) ≤ 2+(cap-bCount)+P.length) at bv
  apply decide_eq_true
  change (d.length + (if extra g z d then 1 else 0) ≤ 2+(cap-bCount)+p.length)
  omega

end Group4.Finite

namespace Group4.Fanout

open Finset OrderedCircuit
open Group4.Finite

structure Numbered {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (n : Nat) where
  classWire : Fin n → Fin N
  classWire_raw : ∀ q, classWire q ∈ D.input
  classWire_end_injective : Function.Injective (D.endWire ∘ classWire)

namespace Numbered

variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)

set_option maxHeartbeats 1500000 in
abbrev Class (_K : Numbered S n) := Fin n

set_option maxHeartbeats 1500000 in
noncomputable def classBank : Finset (Fin N) := Finset.univ.image K.classWire

set_option maxHeartbeats 1500000 in
theorem classBank_subset : K.classBank ⊆ D.input := by
  intro w hw
  obtain ⟨q,_,rfl⟩ := mem_image.mp hw
  exact K.classWire_raw q

set_option maxHeartbeats 1500000 in
theorem classBank_end_unique {v w : Fin N} (hv : v ∈ K.classBank) (hw : w ∈ K.classBank)
    (eq : D.endWire v = D.endWire w) : v = w := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hv
  obtain ⟨q,_,rfl⟩ := mem_image.mp hw
  exact congrArg K.classWire (K.classWire_end_injective eq)

set_option maxHeartbeats 1500000 in
abbrev classAdj (v w : K.Class) : Prop :=
  S.Adj (K.classWire v) (K.classWire w)

set_option maxHeartbeats 1500000 in
noncomputable def neighbors (v : K.Class) : List Nat :=
  ((List.finRange n).filter fun w => decide (K.classAdj v w)).map Fin.val

set_option maxHeartbeats 1500000 in
theorem neighbor_mem (v w : K.Class) : w.val ∈ K.neighbors v ↔ K.classAdj v w := by
  unfold neighbors
  rw [List.mem_map]
  constructor
  · rintro ⟨c,hc,e⟩
    have h := List.mem_filter.mp hc
    exact (Fin.ext e : c = w) ▸ of_decide_eq_true h.2
  · intro h
    exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩

set_option maxHeartbeats 1500000 in
noncomputable def actualGraph : Graph :=
  List.ofFn fun v : K.Class => maskOf (K.neighbors v)

set_option maxHeartbeats 1500000 in
theorem graph_length : K.actualGraph.length = n := by
  simp [actualGraph]

set_option maxHeartbeats 1500000 in
theorem graph_bit (v w : K.Class) :
    (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph, List.getElem_ofFn, maskOf_bit, decide_eq_true_eq]
  exact K.neighbor_mem v w

set_option maxHeartbeats 1500000 in
theorem class_adj_symm (v w : K.Class) : K.classAdj v w ↔ K.classAdj w v :=
  ⟨S.adj_symm,S.adj_symm⟩

set_option maxHeartbeats 1500000 in
theorem not_class_loop (v : K.Class) : ¬ K.classAdj v v :=
  S.not_loop (K.classWire_raw v)

set_option maxHeartbeats 1500000 in
noncomputable def unbranchMask : Nat :=
  maskOf (((List.finRange n).filter
    fun w => decide (¬ S.Branch (K.classWire w))).map Fin.val)

set_option maxHeartbeats 1500000 in
theorem unbranch_mask_bit (u : K.Class) :
    K.unbranchMask.testBit u.val = true ↔ ¬ S.Branch (K.classWire u) := by
  simp only [unbranchMask, maskOf_bit, decide_eq_true_eq]
  rw [List.mem_map]
  constructor
  · rintro ⟨v,hv,e⟩
    exact (Fin.ext e : v = u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
  · intro h
    exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩

set_option maxHeartbeats 1500000 in
theorem classWire_injective : Function.Injective K.classWire :=
  fun _ _ eq => K.classWire_end_injective (congrArg D.endWire eq)

set_option maxHeartbeats 1500000 in
theorem count_class_predicate (mask : Nat) (pred : Fin N → Prop) [DecidablePred pred]
    (spec : ∀ v : K.Class, mask.testBit v.val = true ↔ pred (K.classWire v)) :
    countBits n mask = (K.classBank.filter pred).card := by
  let chosen : Finset (Fin n) := univ.filter fun v => pred (K.classWire v)
  let integers := members n mask
  have equalFirst : integers.toFinset = chosen.image Fin.val := by
    ext w
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro hw
      obtain ⟨hi,hit⟩ := members_mem.mp hw
      let v : Fin n := ⟨w,hi⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact members_mem.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
  have equalLast : chosen.image K.classWire = K.classBank.filter pred := by
    ext w
    change w ∈ chosen.image K.classWire ↔ w ∈ (univ.image K.classWire).filter pred
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have norm : integers.Nodup := (List.nodup_range (n := n)).filter _
  calc
    countBits n mask = integers.length := (members_count _ _).symm
    _ = integers.toFinset.card := (List.toFinset_card_of_nodup norm).symm
    _ = (chosen.image Fin.val).card := by rw [equalFirst]
    _ = chosen.card := card_image_of_injective _ Fin.val_injective
    _ = (chosen.image K.classWire).card := (card_image_of_injective _ K.classWire_injective).symm
    _ = (K.classBank.filter pred).card := by rw [equalLast]

set_option maxHeartbeats 1500000 in
theorem branch_mask_bit (v : K.Class) :
    ((full n) ^^^ K.unbranchMask).testBit v.val = true ↔
      S.Branch (K.classWire v) := by
  have hi : (full n).testBit v.val = true := by
    simp [full, Nat.shiftLeft_eq, v.isLt]
  rw [Nat.testBit_xor, hi, Bool.true_xor]
  calc
    _ ↔ ¬ K.unbranchMask.testBit v.val = true := by
      cases K.unbranchMask.testBit v.val <;> decide
    _ ↔ _ := by simp [K.unbranch_mask_bit]

set_option maxHeartbeats 1500000 in
theorem count_branch_mask :
    countBits n
        (full n ^^^ K.unbranchMask) =
      (S.branchReps K.classBank).card :=
  K.count_class_predicate _ S.Branch K.branch_mask_bit

set_option maxHeartbeats 1500000 in
private theorem full_bit {n j : Nat} (h : j<n) : (full n).testBit j = true := by
  simp [full,Nat.shiftLeft_eq,h]

set_option maxHeartbeats 1500000 in
theorem complement_graph_bit (v w : K.Class) :
    (neighborhoods (complement K.actualGraph) v.val).testBit w.val = true ↔ ¬ K.classAdj v w := by
  have hv : v.val < K.actualGraph.length := by rw [K.graph_length]; exact v.isLt
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simpa [complement] using hv)]
  simp only [complement,List.getElem_map]
  rw [Nat.testBit_xor,full_bit (by rw [K.graph_length]; exact w.isLt),Bool.true_xor]
  have hx := K.graph_bit v w
  unfold neighborhoods at hx
  rw [List.getD_eq_getElem _ _ hv] at hx
  cases e : K.actualGraph[v.val].testBit w.val <;> simp [e] at hx ⊢
  · exact hx
  · simp [hx]

set_option maxHeartbeats 1500000 in
theorem graph_off_scope (v : K.Class) (w : Nat) (h : n ≤ w) :
    (neighborhoods K.actualGraph v.val).testBit w = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph,List.getElem_ofFn,maskOf_bit,decide_eq_false_iff_not]
  intro hit
  obtain ⟨w',_,eq⟩ := List.mem_map.mp hit
  have lt := w'.isLt
  rw [eq] at lt
  omega

set_option maxHeartbeats 1500000 in
private theorem actual_possible_iff (v r : K.Class) :
    possibleDominates K.actualGraph (complement K.actualGraph) v.val r.val = true ↔
      S.dominates K.classBank (K.classWire v) (K.classWire r) := by
  unfold possibleDominates
  rw [beq_iff_eq]
  constructor
  · intro e q hq hrq
    obtain ⟨w,_,rfl⟩ := mem_image.mp hq
    have yes := (K.graph_bit r w).mpr hrq
    have bad := congrArg (fun x : Nat => x.testBit w.val) e
    rw [Nat.testBit_and, Nat.testBit_or, yes, Bool.true_and, Nat.zero_testBit] at bad
    have off := (Bool.or_eq_false_iff.mp bad).1
    by_contra ne
    exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
  · intro condition
    apply Nat.eq_of_testBit_eq
    intro w
    simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.zero_testBit]
    by_cases inScope : w < n
    · let q : K.Class := ⟨w,inScope⟩
      by_cases hit : K.classAdj r q
      · have h := condition _ (mem_image_of_mem _ (mem_univ q)) hit
        have no : (neighborhoods (complement K.actualGraph) v.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h' => (K.complement_graph_bit v q).mp h' h)
        have neq : w ≠ v.val := by
          intro e
          have E : q = v := Fin.ext e
          rw [E] at h
          exact K.not_class_loop v h
        simp [no,neq]
      · have off : (neighborhoods K.actualGraph r.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h => hit ((K.graph_bit r q).mp h))
        simp [off]
    · simp [K.graph_off_scope r w (Nat.le_of_not_lt inScope)]

set_option maxHeartbeats 1500000 in
private theorem count_of_nodup (l : List Nat) (nodup : l.Nodup)
    {n : Nat} (scope : ∀ w ∈ l, w<n) : countBits n (maskOf l) = l.length := by
  let p := members n (maskOf l)
  have eq : ∀ w, w ∈ p ↔ w ∈ l := by
    intro w
    change w ∈ members n (maskOf l) ↔ w ∈ l
    rw [members_mem,maskOf_bit,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨scope w h,h⟩⟩
  have np : p.Nodup := (List.nodup_range (n := n)).filter _
  have len : p.length = l.length := Nat.le_antisymm
    (np.length_le_of_subset fun w h => (eq w).mp h)
    (nodup.length_le_of_subset fun w h => (eq w).mpr h)
  exact (members_count n (maskOf l)).symm.trans len

set_option maxHeartbeats 1500000 in
private theorem demand_count (v : K.Class) :
    (members n
      (neighborhoods K.actualGraph v.val &&& K.unbranchMask)).length =
      (S.unbranchNbrs K.classBank (K.classWire v)).card := by
  rw [members_count]
  have e := K.count_class_predicate (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
    (fun w => ¬ S.Branch w ∧ S.Adj (K.classWire v) w) (fun a => by
      rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.unbranch_mask_bit]
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩⟩)
  rw [e]
  simp [Sparse.unbranchNbrs,Sparse.unbranchReps,Finset.filter_filter]

set_option maxHeartbeats 1500000 in
private theorem other_bit (v w : K.Class) :
    (others n v.val).testBit w.val = true ↔ w ≠ v := by
  have hi := full_bit w.isLt
  unfold others
  rw [Nat.testBit_xor,hi,Bool.true_xor,one_shift_test]
  by_cases h : w = v
  · simp [h]
  · have h' : w.val ≠ v.val := fun e => h (Fin.ext e)
    simp [h,h']

set_option maxHeartbeats 1500000 in
private theorem peer_count (v : K.Class) (b : Nat)
    (branch : ∀ w : K.Class, b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
    ((members n (b &&& others n v.val)).filter
      (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length =
      (S.dominated K.classBank (K.classWire v)).card := by
  let list := (members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)
  have nd : list.Nodup := ((List.nodup_range (n := n)).filter _).filter _
  have scope : ∀ w ∈ list, w<n := fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
  have count := count_of_nodup list nd scope
  have matchesBit (w : K.Class) : (maskOf list).testBit w.val = true ↔
      (S.Branch (K.classWire w) ∧ K.classWire w ≠ K.classWire v) ∧
      S.dominates K.classBank (K.classWire v) (K.classWire w) := by
    rw [maskOf_bit,decide_eq_true_eq,List.mem_filter,members_mem,
      Nat.testBit_and,Bool.and_eq_true,branch,K.other_bit,K.actual_possible_iff]
    have one : w ≠ v ↔ K.classWire w ≠ K.classWire v :=
      ⟨fun h e => h (K.classWire_injective e),fun h e => h (congrArg K.classWire e)⟩
    rw [one]
    exact ⟨fun ⟨⟨_,p⟩,d⟩ => ⟨p,d⟩,fun ⟨p,d⟩ => ⟨⟨w.isLt,p⟩,d⟩⟩
  change list.length = _
  rw [←count,K.count_class_predicate _ (fun w =>
    (S.Branch w ∧ w ≠ K.classWire v) ∧ S.dominates K.classBank (K.classWire v) w) matchesBit]
  congr 1
  ext w
  simp only [Sparse.dominated,Sparse.branchReps,Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun ⟨inBank,⟨isBranch,other⟩,dom⟩ => ⟨⟨other,inBank,isBranch⟩,dom⟩,
    fun ⟨⟨other,inBank,isBranch⟩,dom⟩ => ⟨inBank,⟨isBranch,other⟩,dom⟩⟩

set_option maxHeartbeats 1500000 in
theorem actual_pays {cap : Nat} (bound : S.excess ≤ cap) :
    pays K.actualGraph (complement K.actualGraph) K.unbranchMask cap = true := by
  classical
  let b := full n ^^^ K.unbranchMask
  have bcount : countBits n b = (S.branchReps K.classBank).card := K.count_branch_mask
  have hclass (w : K.Class) : K.classWire w ∈ K.classBank :=
    mem_image_of_mem _ (mem_univ w)
  have hbranch := S.branch_count_le_excess K.classBank_end_unique
  simp only [pays,K.graph_length,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
  intro index hi
  let v : K.Class := ⟨index,(members_mem.mp hi).1⟩
  let demand := members n (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
  let peers := ((members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length
  let extra := (members n (neighborhoods K.actualGraph v.val &&& b)).any (fun w =>
    demand.all fun j => !possibleDominates K.actualGraph (complement K.actualGraph) w j)
  apply decide_eq_true
  change demand.length + (if extra then 1 else 0) ≤ 2 + (cap-countBits n b) + peers
  have needed := S.branch_graph_necessary K.classBank_subset K.classBank_end_unique (hclass v)
  have extra_necessary (hex : extra = true) : S.needsNewExit K.classBank (K.classWire v) := by
    obtain ⟨j,hj,yes⟩ := List.any_eq_true.mp hex
    obtain ⟨hj',hit⟩ := members_mem.mp hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    let w : K.Class := ⟨j,hj'⟩
    refine ⟨K.classWire w,mem_filter.mpr ⟨hclass w,(K.branch_mask_bit w).mp hit.2⟩,
      (K.graph_bit v w).mp hit.1,?_⟩
    intro u hu dom
    obtain ⟨hu,huAdj⟩ := mem_filter.mp hu
    obtain ⟨hu,huBranch⟩ := mem_filter.mp hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    have amem : a.val ∈ demand := by
      apply members_mem.mpr
      refine ⟨a.isLt,?_⟩
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(K.graph_bit v a).mpr huAdj,(K.unbranch_mask_bit a).mpr huBranch⟩
    have fail := List.all_eq_true.mp yes a.val amem
    have success := (K.actual_possible_iff w a).mpr dom
    change (!possibleDominates K.actualGraph (complement K.actualGraph) w.val a.val) = true at fail
    simp [success] at fail
  have extra_le : (if extra then (1 : Nat) else 0) ≤
      (if S.needsNewExit K.classBank (K.classWire v) then 1 else 0) := by
    by_cases h : extra = true
    · simp [h,extra_necessary h]
    · simp [h]
  have peerEq : peers = (S.dominated K.classBank (K.classWire v)).card :=
    K.peer_count v b K.branch_mask_bit
  rw [bcount,K.demand_count v,peerEq]
  omega

set_option maxHeartbeats 1500000 in
theorem unbranch_outside (i : Nat) (hi : n ≤ i) :
    K.unbranchMask.testBit i = false := by
  unfold unbranchMask
  rw [maskOf_bit,decide_eq_false_iff_not]
  intro h
  obtain ⟨v,_,eq⟩ := List.mem_map.mp h
  have lt := v.isLt
  rw [eq] at lt
  omega

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_unique {v w r : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r))
    (hvw : K.classAdj v w) (hvr : K.classAdj v r) : w = r := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_,rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end
    (K.classWire_raw v) (K.classWire_raw w) (K.classWire_raw r) hvw hvr vg wg rg

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_cross {v w : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) {a b : K.Class}
    (hva : K.classAdj v a) (hwb : K.classAdj w b) : K.classAdj a b := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w)
    hvw vg wg (K.classWire_raw a) (K.classWire_raw b) hva hwb

set_option maxHeartbeats 1500000 in
theorem passing_of_arcs {g z : Graph} (width : g.length = n)
    (outside : ∀ (v : K.Class) j, g.length ≤ j → arc g v.val j = false)
    (on : ∀ v w : K.Class, arc g v.val w.val = true → K.classAdj v w)
    (off : ∀ v w : K.Class, arc z v.val w.val = true → ¬ K.classAdj v w)
    {cap : Nat} (bound : S.excess ≤ cap) (payment : pays g z K.unbranchMask cap = true) :
    K.unbranchMask ∈ passingFast g z cap := by
  apply passingFast_of_cap _ _ _ payment
  · intro i h
    rw [width] at h
    exact K.unbranch_outside i h
  · rw [width,K.count_branch_mask]
    exact (S.branch_count_le_excess K.classBank_end_unique).trans bound
  · intro p hp useP selected prior
    let v : K.Class := ⟨p,width ▸ hp⟩
    have vUn := (K.unbranch_mask_bit v).mp useP
    have idx (q : Nat) (hq : q ∈ selected) : q < n :=
      width ▸ (prior q hq).2.1
    let point (q : Nat) (hq : q ∈ selected) : K.Class := ⟨q,idx q hq⟩
    have pointUn (q : Nat) (hq : q ∈ selected) : ¬ S.Branch (K.classWire (point q hq)) :=
      (K.unbranch_mask_bit (point q hq)).mp (prior q hq).2.2
    have noConflict (a b : K.Class) (aUn : ¬ S.Branch (K.classWire a))
        (bUn : ¬ S.Branch (K.classWire b)) : pairConflict g z a.val b.val = false := by
      apply pairConflict_false (outside b)
      intro hab i j hi hj hai hbj
      let x : K.Class := ⟨i,width ▸ hi⟩
      let y : K.Class := ⟨j,width ▸ hj⟩
      have hxy := K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj)
      refine ⟨Bool.eq_false_iff.mpr (fun yes => off x y yes hxy),?_⟩
      intro eq
      have coincide : y = x := Fin.ext eq.symm
      rw [coincide] at hxy
      exact K.not_class_loop x hxy
    apply canAdd_of_relation
    · intro q hq
      exact conflict_mask_bit_false hp
        (noConflict v (point q hq) vUn (pointUn q hq))
        (noConflict (point q hq) v (pointUn q hq) vUn)
    · intro q hq r hr hpq hpr
      exact congrArg (fun w : K.Class => w.val) (K.class_unbranch_unique vUn (pointUn q hq) (pointUn r hr)
        (on v (point q hq) hpq) (on v (point r hr) hpr))
    · intro q hq hpq r hr
      apply Bool.eq_false_iff.mpr
      intro hqr
      have eq := K.class_unbranch_unique (pointUn q hq) vUn (pointUn r hr)
        ((K.class_adj_symm v (point q hq)).mp (on v (point q hq) hpq))
        (on (point q hq) (point r hr) hqr)
      have contradictionEq : p = r := congrArg (fun w : K.Class => w.val) eq
      have earlier := (prior r hr).1
      omega

set_option maxHeartbeats 1500000 in
theorem actual_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.unbranchMask ∈ passingFast K.actualGraph (complement K.actualGraph) cap := by
  apply K.passing_of_arcs K.graph_length _ _ _ bound (K.actual_pays bound)
  · intro v j hj
    rw [K.graph_length] at hj
    exact K.graph_off_scope v j hj
  · intro v w h
    exact (K.graph_bit v w).mp h
  · intro v w h
    exact (K.complement_graph_bit v w).mp h

end Numbered

end Group4.Fanout

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def OnSide (_ : D.Sparse) (gate vertex parent : Fin N) : Prop :=
  D.isOr gate = false ∧ parent ∈ D.parents gate ∧ D.value {vertex} parent = true ∧
    ∀ other ∈ D.parents gate, other ≠ parent → D.value {vertex} other = false

theorem side_unique {g v a b : Fin N} (ha : S.OnSide g v a) (hb : S.OnSide g v b) : a = b := by
  by_contra ne
  have notB := ha.2.2.2 b hb.2.1 (Ne.symm ne)
  exact Bool.false_ne_true (notB.symm.trans hb.2.2.1)

private theorem side_of_parents {g v a b : Fin N} (hg : D.isOr g = false)
    (ha : a ∈ D.parents g) (hb : b ∈ D.parents g) (neq : a ≠ b)
    (yes : D.value {v} a = true) (no : D.value {v} b = false) :
    S.OnSide g v a := by
  refine ⟨hg,ha,yes,?_⟩
  intro w hw hn
  rw [parent_pair_of_card ha hb neq, mem_insert, mem_singleton] at hw
  exact (hw.resolve_left hn) ▸ no

theorem pair_crosses {v w : Fin N} (hv : v ∈ D.input) (hw : w ∈ D.input) (h : S.Adj v w) :
    ∃ g a b, a ≠ b ∧ S.OnSide g v a ∧ S.OnSide g w b := by
  obtain ⟨g,op,_,_,a,ha,b,hb,ne,vA,wA,vB,wB⟩ := S.first_meet hv hw h
  exact ⟨g,a,b,ne,S.side_of_parents op ha hb ne vA vB,
    S.side_of_parents op hb ha ne.symm wB wA⟩

theorem pin_occupies_side {u g : Fin N} (hu : u ∈ D.input) (exit : D.AndExit u g) :
    S.OnSide g u (D.endWire u) := by
  refine ⟨exit.2,D.exit_parent exit,S.own_end hu,?_⟩
  intro w hw hne
  apply Bool.eq_false_iff.mpr
  intro yes
  exact D.no_path_to_partner exit hw hne ((D.unbranch_singleton hu exit w).mp yes)

theorem pin_neighbors_cross {u v g : Fin N} (hu : u ∈ D.input) (hv : v ∈ D.input)
    (edge : S.Adj u v) (exit : D.AndExit u g) :
    ∃ parent, parent ≠ D.endWire u ∧ S.OnSide g v parent := by
  obtain ⟨z,hz,ne⟩ := D.other_parent exit
  have zero : D.value {v} (D.endWire u) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (S.support_not_adj hu hv yes) edge
  exact ⟨z,ne,S.side_of_parents exit.2 hz (D.exit_parent exit) ne
    (S.exit_guard hu hv edge exit hz ne) zero⟩

theorem pin_own_side_dominates {u v g : Fin N} (hu : u ∈ D.input)
    (h : S.OnSide g v (D.endWire u)) :
    ∀ w, S.Adj u w → S.Adj v w := S.support_dominates hu h.2.2.1

theorem onSide_boundary {g v a : Fin N} (side : S.OnSide g v a) :
    g ∈ leaving D.parents (S.active v) := by
  rcases side with ⟨op,ha,active,other⟩
  have gi : g ∉ D.input := by
    intro gi
    simp [D.inputParents _ gi] at ha
  have ne : ∃ b ∈ D.parents g, b ≠ a := by
    have card := D.parentsCard _ gi
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((D.parents g).erase a).card by
      rw [card_erase_of_mem ha,card]
      decide)
    exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
  obtain ⟨b,hb,bne⟩ := ne
  have off : g ∉ S.active v := by
    intro live
    have yes := S.active_eq.mp live
    rw [D.gateValue _ _ gi, if_neg (by simp [op]), decide_eq_true_eq] at yes
    exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
  simp only [leaving, mem_filter, mem_univ, true_and]
  exact ⟨off,a,S.active_eq.mpr active,ha⟩

theorem cut_budget {v : Fin N} (hv : v ∈ D.input) (branch : Finset (Fin N))
    (eachBranch : ∀ w ∈ branch, 2 ≤ D.outdeg w) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ parent, S.OnSide g v parent) :
    gates.card ≤ 1 + (S.active v ∩ branch).card + (S.excess - branch.card) := by
  apply Nat.le_trans _ (S.boundary_le_branch_excess hv branch eachBranch)
  apply card_le_card
  intro g hg
  obtain ⟨p,hp⟩ := counted g hg
  exact S.onSide_boundary hp

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.CutCheck

structure Cut where
  posA : Nat
  posB : Nat
  negA : Nat
  negB : Nat
  pinA : Nat
  pinB : Nat
deriving DecidableEq

def flip (c : Cut) : Cut :=
  ⟨c.posB,c.posA,c.negB,c.negA,c.pinB,c.pinA⟩

def aligned (v : Nat) (c : Cut) : Cut :=
  if c.posA.testBit v then c else flip c

def touches (v : Nat) (c : Cut) : Bool := (c.posA ||| c.posB).testBit v

def merge (a b : Cut) : Option Cut :=
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
      (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
  then none else some r

def selectEach {α : Type} : List α → List (α × List α)
  | [] => []
  | h :: t => (h,t) :: (selectEach t).map fun (x, rest) => (x,h :: rest)

def selectPairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest =>
    (selectEach rest).map (fun (b, others) => (a,b,others)) ++
    (selectPairs rest).map (fun (b,c,others) => (b,c,a :: others))

def next (v : Nat) (cuts : List Cut) : List (List Cut) :=
  let used := cuts.filter (touches v)
  let other := cuts.filter (fun c => !touches v c)
  (selectPairs used).filterMap fun (a,b,rest) =>
    (merge (aligned v a) (aligned v b)).map fun output => output :: (rest ++ other)

def excessAt (cap : List Nat) (cuts : List Cut) (v : Nat) : Nat :=
  ((cuts.filter (touches v)).length - cap.getD v 0)

def maxVertex (cap : List Nat) (cuts : List Cut) : Nat :=
  (List.range cap.length).foldl (fun best u =>
    if excessAt cap cuts best < excessAt cap cuts u then u else best) 0

def rejects (cap : List Nat) : Nat → List Cut → Bool
  | 0, _ => false
  | steps + 1, cuts =>
    let v := maxVertex cap cuts
    if excessAt cap cuts v == 0 then false
    else (next v cuts).all (rejects cap steps)

theorem selectEach_complete {α : Type} (prior after : List α) (chosen : α) :
    (chosen,prior ++ after) ∈ selectEach (prior ++ chosen :: after) := by
  induction prior with
  | nil => simp [selectEach]
  | cons a rest ih =>
    rw [List.cons_append, List.cons_append, selectEach]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨(chosen,rest ++ after),ih,rfl⟩

theorem selectPairs_complete {α : Type} (prior between after : List α) (a b : α) :
    (a,b,prior ++ between ++ after) ∈
      selectPairs (prior ++ a :: (between ++ b :: after)) := by
  induction prior with
  | nil =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(b,between ++ after),selectEach_complete between after b,rfl⟩
  | cons x rest ih =>
    rw [List.cons_append, List.cons_append, List.cons_append, selectPairs]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(a,b,rest ++ between ++ after),ih,rfl⟩

theorem rejects_sound {P : List Cut → Prop} {cap : List Nat}
    (cover : ∀ {cuts v}, P cuts → 0 < excessAt cap cuts v → ∃ child ∈ next v cuts, P child)
    {fuel : Nat} {cuts : List Cut} (rejection : rejects cap fuel cuts = true) : ¬ P cuts := by
  induction fuel generalizing cuts with
  | zero => simp [rejects] at rejection
  | succ fuel ih =>
    intro possible
    let vertex := maxVertex cap cuts
    by_cases exhausted : excessAt cap cuts vertex = 0
    · simp [rejects,vertex,exhausted] at rejection
    · have ready : 0 < excessAt cap cuts vertex := Nat.pos_of_ne_zero exhausted
      obtain ⟨child,inChild,good⟩ := cover possible ready
      have children : (next vertex cuts).all (rejects cap fuel) = true := by
        simpa [rejects,vertex,exhausted] using rejection
      exact ih (List.all_eq_true.mp children child inChild) good

end Group4.CutCheck

namespace Group4.CutCheck

def key (c : Cut) : Nat × Nat × Nat × Nat := (c.posA,c.posB,c.negA,c.negB)

def noLater (a b : Cut) : Bool :=
  if a.posA ≠ b.posA then decide (a.posA < b.posA)
  else if a.posB ≠ b.posB then decide (a.posB < b.posB)
  else if a.negA ≠ b.negA then decide (a.negA < b.negA)
  else decide (a.negB ≤ b.negB)

def insert (x : Cut) : List Cut → List Cut
  | [] => [x]
  | y :: ys => if noLater x y then x :: y :: ys else y :: insert x ys

def canonical (cuts : List Cut) : List Cut :=
  cuts.foldr (fun c rest => let d := flip c; insert (if noLater c d then c else d) rest) []

def walkChildren (step : List Cut → List Nat → Option (List Nat)) :
    List (List Cut) → List Nat → Option (List Nat)
  | [], history => some history
  | current :: rest, history => (step current history).bind (walkChildren step rest)

def check (cap : List Nat) : Nat → List Cut → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, board, v :: history =>
    if excessAt cap board v == 0 then none
    else walkChildren (check cap fuel) ((next v board).map canonical) history

private theorem anyChecked {step : List Cut → List Nat → Option (List Nat)}
    {all : List (List Cut)} {input output : List Nat}
    (checked : walkChildren step all input = some output) {want : List Cut} (hw : want ∈ all) :
    ∃ before after, step want before = some after := by
  induction all generalizing input with
  | nil => cases hw
  | cons top rest ih =>
    simp only [walkChildren] at checked
    cases hs : step top input with
    | none => simp [hs] at checked
    | some mid =>
      rw [hs] at checked
      rcases List.mem_cons.mp hw with same | tail
      · subst want
        exact ⟨input,mid,hs⟩
      · exact ih checked tail

theorem check_sound {P : List Cut → Prop} {cap : List Nat}
    (cover : ∀ {board v}, P board → 0 < excessAt cap board v →
      ∃ child ∈ next v board, P (canonical child))
    {fuel : Nat} {board : List Cut} {trace remainder : List Nat}
    (checked : check cap fuel board trace = some remainder) : ¬ P board := by
  induction fuel generalizing board trace remainder with
  | zero => simp [check] at checked
  | succ fuel ih =>
    intro possible
    cases trace with
    | nil => simp [check] at checked
    | cons vertex past =>
      by_cases empty : excessAt cap board vertex = 0
      · simp [check,empty] at checked
      · have over : 0 < excessAt cap board vertex := Nat.pos_of_ne_zero empty
        obtain ⟨child,mem,yes⟩ := cover possible over
        have ok : walkChildren (check cap fuel) ((next vertex board).map canonical) past = some remainder := by
          simpa [check,empty] using checked
        obtain ⟨front,back,run⟩ := anyChecked ok (List.mem_map_of_mem mem)
        exact ih run yes

end Group4.CutCheck

namespace Group4.CutCheck

structure Model (cap : List Nat) where
  side : Nat → Nat → Bool → Bool
  opposite : ∀ gate v, side gate v false = true → side gate v true = false
  capacity : ∀ (v : Nat) (gates : List Nat), gates.Nodup →
    (∀ g ∈ gates, ∃ b, side g v b = true) → gates.length ≤ cap.getD v 0

structure Paints {cap : List Nat} (M : Model cap) (c : Cut) (g : Nat) (o : Bool) : Prop where
  left : ∀ v, c.posA.testBit v = true → M.side g v o = true
  right : ∀ v, c.posB.testBit v = true → M.side g v (!o) = true
  forbidsLeft : ∀ v, c.negA.testBit v = true → M.side g v o = false
  forbidsRight : ∀ v, c.negB.testBit v = true → M.side g v (!o) = false

def Bare (c : Cut) : Prop := c.pinA = 0 ∧ c.pinB = 0

def Feasible {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
  ∀ c ∈ board, Bare c ∧ ∃ code : Nat × Bool, Paints M c code.1 code.2

private theorem noDouble {cap : List Nat} (M : Model cap)
    {g v : Nat} {o : Bool} (a : M.side g v o = true)
    (b : M.side g v (!o) = true) : False := by
  cases o
  · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
  · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)

private theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) : Paints M (flip c) g (!o) := by
  refine ⟨h.right,?_,h.forbidsRight,?_⟩
  · simpa [flip] using h.left
  · simpa [flip] using h.forbidsLeft

private theorem paintedAlign {cap : List Nat} {M : Model cap} {g v : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) (touch : touches v c = true) :
    ∃ color : Bool, Paints M (aligned v c) g color ∧ M.side g v color = true := by
  rw [touches, Nat.testBit_or, Bool.or_eq_true] at touch
  by_cases yes : c.posA.testBit v = true
  · exact ⟨o,by simpa [aligned,yes] using h,h.left _ yes⟩
  · have other := touch.resolve_left yes
    exact ⟨!o,by simpa [aligned,yes] using paintedFlip h,h.right _ other⟩

private theorem bareAlign {c : Cut} (base : Bare c) (v : Nat) : Bare (aligned v c) := by
  rcases base with ⟨a,b⟩
  by_cases has : c.posA.testBit v = true <;> simp [aligned,has,Bare,flip,a,b]

private theorem noOverlap {p q : Nat}
    (separate : ∀ v, p.testBit v = true → q.testBit v = true → False) :
    p &&& q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)

private theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
    (pa : Bare a) (pb : Bare b) : ∃ r, merge a b = some r ∧ Bare r ∧ Paints M r g o := by
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  have all : Paints M r g o := by
    constructor
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.left v) (hb.left v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.right v) (hb.right v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
  have cross : r.posA &&& r.posB = 0 := noOverlap
    (fun v x y => noDouble M (all.left v x) (all.right v y))
  have absentA : r.posA &&& r.negA = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
  have absentB : r.posB &&& r.negB = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
        (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
      then none else some r) = some r
    simp [cross,absentA,absentB,pa.1,pa.2]
  · simp [r,Bare,pa.1,pa.2,pb.1,pb.2]

private theorem insert_mem {x a : Cut} {board : List Cut}
    (h : x ∈ insert a board) : x = a ∨ x ∈ board := by
  induction board with
  | nil => simpa [insert] using h
  | cons y ys ih =>
    unfold insert at h
    split at h
    · exact List.mem_cons.mp h
    · rcases List.mem_cons.mp h with same | later
      · exact Or.inr (same ▸ List.mem_cons_self)
      · rcases ih later with head | rest
        · exact Or.inl head
        · exact Or.inr (List.mem_cons_of_mem _ rest)

theorem feasible_canonical {cap : List Nat} {M : Model cap} {board : List Cut}
    (h : Feasible M board) : Feasible M (canonical board) := by
  induction board with
  | nil => intro x hx; cases hx
  | cons a list ih =>
    have tail : Feasible M list := fun c hc => h c (List.mem_cons_of_mem _ hc)
    intro c hc
    change c ∈ insert (if noLater a (flip a) then a else flip a) (canonical list) at hc
    rcases insert_mem hc with new | old
    · obtain ⟨pins,s,actual⟩ := h a List.mem_cons_self
      rw [new]
      by_cases earlier : noLater a (flip a) = true
      · simpa [earlier] using h a List.mem_cons_self
      · simp only [earlier, ite_false]
        exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,paintedFlip actual⟩
    · exact ih tail c old

private theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (duplicated : ¬(l.map f).Nodup) :
    ∃ pre mid post a b, l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b := by
  induction l with
  | nil => exact False.elim (duplicated List.nodup_nil)
  | cons a old ih =>
    by_cases ha : f a ∈ old.map f
    · obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
      obtain ⟨mid,post,form⟩ := List.append_of_mem inB
      exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
    · have rest : ¬List.Nodup (old.map f) := by
        intro yes
        exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
      obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
      exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩

theorem stepCovers {cap : List Nat} (M : Model cap) {board : List Cut} {v : Nat}
    (possible : Feasible M board) (over : 0 < excessAt cap board v) :
    ∃ child ∈ next v board, Feasible M child := by
  classical
  let used := board.filter (touches v)
  let code (c : Cut) : Nat × Bool :=
    if h : c ∈ board then Classical.choose (possible c h).2 else (0,false)
  have paint (c : Cut) (hc : c ∈ board) : Paints M c (code c).1 (code c).2 := by
    have chosen := Classical.choose_spec (possible c hc).2
    simpa [code,hc] using chosen
  have isOn (c : Cut) (hc : c ∈ used) : ∃ o, M.side (code c).1 v o = true := by
    have test := List.mem_filter.mp hc
    obtain ⟨color,_,positive⟩ := paintedAlign (paint c test.1) test.2
    exact ⟨color,positive⟩
  let batch := used.map (fun c => (code c).1)
  have duplicate : ¬batch.Nodup := by
    intro no
    have less := M.capacity v batch no (by
      intro g hg
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
      exact isOn c hc)
    have hf : batch.length = used.length := by simp [batch]
    change 0 < used.length - cap.getD v 0 at over
    omega
  obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision (fun c => (code c).1) used duplicate
  have ha : a ∈ used := by simp [shape]
  have hb : b ∈ used := by simp [shape]
  have aTest := List.mem_filter.mp ha
  have bTest := List.mem_filter.mp hb
  obtain ⟨oa,pa,ta⟩ := paintedAlign (paint a aTest.1) aTest.2
  obtain ⟨ob,pb,tb⟩ := paintedAlign (paint b bTest.1) bTest.2
  rw [← same] at pb tb
  have color : oa = ob := by
    cases oa <;> cases ob
    · rfl
    · exact False.elim (noDouble M (o := false) ta tb)
    · exact False.elim (noDouble M (o := true) ta tb)
    · rfl
  rw [← color] at pb
  obtain ⟨out,existsMerge,outZero,outPainted⟩ := paintedMerge pa pb
    (bareAlign (possible a aTest.1).1 v) (bareAlign (possible b bTest.1).1 v)
  let other := board.filter (fun c => !touches v c)
  let tail := pre ++ mid ++ post
  refine ⟨out :: (tail ++ other),?_,?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨(a,b,tail),?_,?_⟩
    · change (a,b,tail) ∈ selectPairs used
      rw [shape]
      exact selectPairs_complete pre mid post a b
    · change ((merge (aligned v a) (aligned v b)).map (fun c => c :: (tail ++ other))) =
        some (out :: (tail ++ other))
      rw [existsMerge]
      rfl
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | rest
    · exact ⟨outZero,⟨(code a).1,oa⟩,outPainted⟩
    · apply possible
      rcases List.mem_append.mp rest with before | elsewhere
      · have enters : c ∈ used := by
          change c ∈ (pre ++ mid) ++ post at before
          rw [shape]
          rcases List.mem_append.mp before with earlier | later
          · rcases List.mem_append.mp earlier with first | middle
            · exact List.mem_append_left _ first
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ middle))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
        exact (List.mem_filter.mp enters).1
      · exact (List.mem_filter.mp elsewhere).1

theorem model_excluded {cap : List Nat} {fuel : Nat} {board : List Cut} {recipe : List Nat}
    (checked : check cap fuel board recipe = some []) (M : Model cap) : ¬Feasible M board := by
  apply check_sound (P := Feasible M) ?_ checked
  intro board v possible over
  obtain ⟨child,listed,good⟩ := stepCovers M possible over
  exact ⟨child,listed,feasible_canonical good⟩

end Group4.CutCheck

namespace Group4.CutCheck

open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit

def rootMask (n : Nat) (p : Nat → Bool) : Nat :=
  maskOf ((List.range n).filter p)

theorem rootMask_bit {n v : Nat} {p : Nat → Bool} :
    (rootMask n p).testBit v = true ↔ v < n ∧ p v = true := by
  simp [rootMask, maskOf_bit]

def rootEdge (graph : Graph) (a b : Nat) : Bool :=
  (neighborhoods graph a).testBit b

def branchPair (graph : Graph) (u : Nat) (a b : Nat) : Bool :=
  decide (a < b) && (!u.testBit a && (!u.testBit b && rootEdge graph a b))

def pairCut (a b : Nat) : Cut := ⟨1 <<< a, 1 <<< b, 0, 0, 0, 0⟩

def knownZero (zeros : Graph) (a b : Nat) : Bool :=
  (a == b) || rootEdge zeros a b

def pinBlocked (n : Nat) (graph zeros : Graph) (u a b : Nat) : Bool :=
  (u.testBit b && decide (b ≠ a)) ||
    (List.range n).any (fun z => rootEdge graph a z && knownZero zeros b z)

def pinCut (n : Nat) (graph zeros : Graph) (u a : Nat) : Cut :=
  ⟨1 <<< a, rootMask n (rootEdge graph a), rootMask n (pinBlocked n graph zeros u a), 0, 0, 0⟩

def rootCuts (n : Nat) (graph zeros : Graph) (u : Nat) : List Cut :=
  ((List.range n).flatMap fun a =>
    (List.range n).filterMap fun b =>
      if branchPair graph u a b then some (pairCut a b) else none) ++
    ((List.range n).filterMap fun a =>
      if u.testBit a then some (pinCut n graph zeros u a) else none)

theorem rootCuts_cases {n u : Nat} {graph zeros : Graph} {c : Cut}
    (member : c ∈ rootCuts n graph zeros u) :
    (∃ a b : Fin n, branchPair graph u a.val b.val = true ∧ c = pairCut a.val b.val) ∨
      (∃ a : Fin n, u.testBit a.val = true ∧ c = pinCut n graph zeros u a.val) := by
  rcases List.mem_append.mp member with edge | pin
  · obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp edge
    obtain ⟨b,hb,found⟩ := List.mem_filterMap.mp hit
    have aLt : a < n := List.mem_range.mp ha
    have bLt : b < n := List.mem_range.mp hb
    by_cases h : branchPair graph u a b = true
    · exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found
  · obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp pin
    have aLt : a < n := List.mem_range.mp ha
    by_cases h : u.testBit a = true
    · exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found

def rootBranchCount (n u : Nat) : Nat :=
  (List.range n).countP (fun w => !u.testBit w)

def rootEligible (n : Nat) (graph zeros : Graph) (u v w : Nat) : Bool :=
  !u.testBit w && (List.range n).all (fun z => !rootEdge graph w z || !knownZero zeros v z)

def rootCap (n maxExcess : Nat) (graph zeros : Graph) (u v : Nat) : Nat :=
  if u.testBit v then 1 else
    1 + (maxExcess - rootBranchCount n u) + (List.range n).countP (rootEligible n graph zeros u v)

def rootCaps (n maxExcess : Nat) (graph zeros : Graph) (u : Nat) : List Nat :=
  (List.range n).map (rootCap n maxExcess graph zeros u)

theorem rootCaps_get {n v : Nat} (maxExcess : Nat) (graph zeros : Graph) (u : Nat) (h : v < n) :
    (rootCaps n maxExcess graph zeros u).getD v 0 = rootCap n maxExcess graph zeros u v := by
  rw [List.getD_eq_getElem _ _ (by simpa [rootCaps] using h)]
  simp [rootCaps]

private theorem count_range_mask (n : Nat) (p : Nat → Bool) :
    (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
  let marks := (List.range n).filter p
  let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
  have eq : marks.toFinset = indices.image Fin.val := by
    ext j
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro h
      obtain ⟨h1,h2⟩ : j < n ∧ p j = true := by simpa [marks] using h
      exact ⟨⟨j,h1⟩, by simp [indices,h2], rfl⟩
    · rintro ⟨j,h,rfl⟩
      have k : p j.val = true := (mem_filter.mp h).2
      simp [marks,j.isLt,k]
  have unique : marks.Nodup := (List.nodup_range (n := n)).filter _
  calc
    (List.range n).countP p = marks.length := by simp [marks,List.countP_eq_length_filter]
    _ = marks.toFinset.card := (List.toFinset_card_of_nodup unique).symm
    _ = (indices.image Fin.val).card := by rw [eq]
    _ = indices.card := card_image_of_injective _ Fin.val_injective

section Actual

variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)

noncomputable def wireColor (D : OrderedCircuit N) (g p : Fin N) : Bool := by
  classical
  exact decide (∃ a ∈ D.parents g, a < p)

theorem wireColor_other {g p q : Fin N} (hp : p ∈ D.parents g)
    (hq : q ∈ D.parents g) (ne : p ≠ q) : wireColor D g q = !wireColor D g p := by
  classical
  unfold wireColor
  rw [parent_pair_of_card hp hq ne]
  by_cases less : p < q
  · have notLess : ¬ q < p := not_lt_of_ge (le_of_lt less)
    simp [less,notLess]
  · have reverse : q < p := lt_of_le_of_ne (le_of_not_gt less) ne.symm
    simp [less,reverse]

noncomputable def actualSide (rep : Fin n → Fin N) (g v : Nat) (b : Bool) : Bool := by
  classical
  exact if hg : g < N then
    if hv : v < n then
      decide (∃ p, S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p ∧ wireColor D ⟨g,hg⟩ p = b)
    else false
  else false

theorem actualSide_iff (rep : Fin n → Fin N) (g : Fin N) (v : Fin n) (b : Bool) :
    actualSide S rep g.val v.val b = true ↔
      ∃ p, S.OnSide g (rep v) p ∧ wireColor D g p = b := by
  simp [actualSide,g.isLt,v.isLt]

theorem actualSide_bounds (rep : Fin n → Fin N) {g v : Nat} {b : Bool}
    (h : actualSide S rep g v b = true) : g < N ∧ v < n := by
  by_cases gOk : g < N
  · by_cases vOk : v < n
    · exact ⟨gOk,vOk⟩
    · simp [actualSide,gOk,vOk] at h
  · simp [actualSide,gOk] at h

theorem actualSide_opposite (rep : Fin n → Fin N) (g v : Nat)
    (h : actualSide S rep g v false = true) : actualSide S rep g v true = false := by
  obtain ⟨gOk,vOk⟩ := actualSide_bounds S rep h
  let g' : Fin N := ⟨g,gOk⟩
  let v' : Fin n := ⟨v,vOk⟩
  obtain ⟨a,sideA,colorA⟩ := (actualSide_iff S rep g' v' false).mp h
  apply Bool.eq_false_iff.mpr
  intro both
  obtain ⟨b,sideB,colorB⟩ := (actualSide_iff S rep g' v' true).mp both
  have e := S.side_unique sideA sideB
  rw [← e,colorA] at colorB
  contradiction

theorem unbranch_onSide_gate {v ex g p : Fin N} (vi : v ∈ D.input)
    (exit : D.AndExit v ex) (on : S.OnSide g v p) : g = ex := by
  have path := (D.unbranch_singleton vi exit p).mp on.2.2.1
  rcases D.end_or_follow (D.end_spec v) p path with last | ⟨next,hnext⟩
  · rw [last] at on
    exact D.unique_user exit.1 on.2.1
  · have eq := D.unique_user hnext.1 on.2.1
    have op := on.1
    rw [eq,hnext.2] at op
    contradiction

theorem root_capacity (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) (v : Fin n) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) :
    gates.card ≤ (rootCaps n maxExcess graph zeros u).getD v.val 0 := by
  classical
  rw [rootCaps_get _ _ _ _ v.isLt]
  by_cases noFork : u.testBit v.val = true
  · obtain ⟨w,adj⟩ := neighbors v
    obtain ⟨ex,hex⟩ := S.find_and_exit (input v) ((unbranchSpec v).mp noFork) (input w) adj
    have sub : gates ⊆ {ex} := by
      intro g hg
      obtain ⟨p,hp⟩ := counted g hg
      exact Finset.mem_singleton.mpr (unbranch_onSide_gate S (input v) hex hp)
    have count := card_le_card sub
    simpa [rootCap,noFork] using count
  · let forked := (univ : Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
    let terminal (w : Fin n) := D.endWire (rep w)
    let branch := forked.image terminal
    have cardBranch : branch.card = rootBranchCount n u := by
      rw [card_image_of_injective forked separate]
      exact (count_range_mask n (fun w => !u.testBit w)).symm
    have each : ∀ w ∈ branch, 2 ≤ D.outdeg w := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have off : !u.testBit j.val = true := (mem_filter.mp hj).2
      have warm : S.Branch (rep j) := by
        by_contra no
        rw [(unbranchSpec j).mpr no] at off
        contradiction
      exact warm
    let sources := (univ : Finset (Fin n)).filter (fun w => rootEligible n graph zeros u v.val w.val = true)
    have inclusion : S.active (rep v) ∩ branch ⊆ sources.image terminal := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
      have sig := S.active_eq.mp (mem_inter.mp hw).1
      have dominates (z : Fin n) (edge : rootEdge graph j.val z.val = true) :
          (!knownZero zeros v.val z.val) = true := by
        cases off : knownZero zeros v.val z.val
        · rfl
        exfalso
        have on := S.support_dominates (input j) sig (rep z) (edgeSpec j z edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq : v = z := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input z) (eq ▸ on)
        · exact noEdge v z known on
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by
        unfold rootEligible
        rw [Bool.and_eq_true]
        refine ⟨(mem_filter.mp hj).2, List.all_eq_true.mpr ?_⟩
        intro z hz
        let z' : Fin n := ⟨z,List.mem_range.mp hz⟩
        by_cases alt : rootEdge graph j.val z = true
        · exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
        · simp [Bool.eq_false_iff.mpr alt]⟩, rfl⟩
    have sigCount : (S.active (rep v) ∩ branch).card ≤ (List.range n).countP (rootEligible n graph zeros u v.val) := by
      exact (card_le_card inclusion).trans ((card_image_le).trans
        ((count_range_mask n (rootEligible n graph zeros u v.val)).symm.le))
    have spend := S.cut_budget (input v) branch each gates counted
    have extra : S.excess - branch.card ≤ maxExcess - rootBranchCount n u := by
      rw [cardBranch]
      exact Nat.sub_le_sub_right excessBound _
    simp only [rootCap,noFork,Bool.false_eq_true,ite_false]
    omega

end Actual

end Group4.CutCheck

namespace Group4.CutCheck

open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit

section Actual

variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem actualSide_capacity (rep : Fin n → Fin N) (cap : List Nat)
    (bound : ∀ v : Fin n, ∀ gates : Finset (Fin N),
      (∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) → gates.card ≤ cap.getD v.val 0)
    (v : Nat) (gates : List Nat) (unique : gates.Nodup)
    (hit : ∀ g ∈ gates, ∃ b, actualSide S rep g v b = true) :
    gates.length ≤ cap.getD v 0 := by
  classical
  by_cases vOk : v < n
  · let j : Fin n := ⟨v,vOk⟩
    have bounded (g : Nat) (hg : g ∈ gates) : g < N := by
      obtain ⟨b,hb⟩ := hit g hg
      exact (actualSide_bounds S rep hb).1
    let actual := (univ : Finset (Fin N)).filter fun g => g.val ∈ gates
    have mapEq : actual.image Fin.val = gates.toFinset := by
      ext k
      rw [mem_image,List.mem_toFinset]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact (mem_filter.mp hg).2
      · intro hk
        let g : Fin N := ⟨k,bounded k hk⟩
        exact ⟨g,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    have count : actual.card = gates.length := by
      rw [← List.toFinset_card_of_nodup unique, ← mapEq,
        card_image_of_injective actual Fin.val_injective]
    have used := bound j actual (by
      intro g hg
      obtain ⟨b,ok⟩ := hit g.val (mem_filter.mp hg).2
      obtain ⟨p,on,_⟩ := (actualSide_iff S rep g j b).mp ok
      exact ⟨p,on⟩)
    simpa [count,j] using used
  · cases gates with
    | nil => exact Nat.zero_le _
    | cons g gates =>
      obtain ⟨b,ok⟩ := hit g List.mem_cons_self
      exact (vOk (actualSide_bounds S rep ok).2).elim

noncomputable def numberedRootModel (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) : Model (rootCaps n maxExcess graph zeros u) where
  side := actualSide S rep
  opposite := actualSide_opposite S rep
  capacity := actualSide_capacity S rep _
    (root_capacity S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)

private theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
  rw [one_shift_test] at h
  exact of_decide_eq_true h

theorem rootCuts_feasible (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) :
    Feasible (numberedRootModel S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec
      excessBound) (rootCuts n graph zeros u) := by
  intro cut member
  rcases rootCuts_cases member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
  · have on : rootEdge graph a.val b.val = true := by
      simp only [branchPair,Bool.and_eq_true] at yes
      exact yes.2.2.2
    obtain ⟨g,x,y,ne,hx,hy⟩ := S.pair_crosses (input a) (input b) (edgeSpec a b on)
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g x⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same : v = a.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨x,hx,rfl⟩
    · intro v vbit
      have same : v = b.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g b _).mpr ⟨y,hy,wireColor_other hx.2.1 hy.2.1 ne⟩
    · intro v absent
      simp [pairCut] at absent
    · intro v absent
      simp [pairCut] at absent
  · obtain ⟨w,adj⟩ := neighbors a
    obtain ⟨g,exit⟩ := S.find_and_exit (input a) ((unbranchSpec a).mp unbranched) (input w) adj
    let endParent := D.endWire (rep a)
    have own : S.OnSide g (rep a) endParent := S.pin_occupies_side (input a) exit
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same : v = a.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨endParent,own,rfl⟩
    · intro v vbit
      obtain ⟨vlt,neighbor⟩ := rootMask_bit.mp vbit
      let b : Fin n := ⟨v,vlt⟩
      obtain ⟨p,other,on⟩ := S.pin_neighbors_cross (input a) (input b)
        (edgeSpec a b neighbor) exit
      exact (actualSide_iff S rep g b _).mpr ⟨p,on,wireColor_other own.2.1 on.2.1 other.symm⟩
    · intro v vbit
      obtain ⟨vlt,forbidden⟩ := rootMask_bit.mp vbit
      let b : Fin n := ⟨v,vlt⟩
      apply Bool.eq_false_iff.mpr
      intro pos
      obtain ⟨p,active,color⟩ := (actualSide_iff S rep g b (wireColor D g endParent)).mp pos
      have equality : p = endParent := by
        by_contra nonsame
        have reverse : endParent ≠ p := fun same => nonsame same.symm
        have oth := wireColor_other own.2.1 active.2.1 reverse
        have impossible : wireColor D g endParent = !wireColor D g endParent :=
          color.symm.trans oth
        cases eval : wireColor D g endParent <;> simp [eval] at impossible
      have onEnd : S.OnSide g (rep b) (D.endWire (rep a)) := by
        rw [equality] at active
        exact active
      unfold pinBlocked at forbidden
      rw [Bool.or_eq_true] at forbidden
      rcases forbidden with alt | alt
      · rw [Bool.and_eq_true] at alt
        have noBranch : u.testBit b.val = true := alt.1
        have neVal : b.val ≠ a.val := of_decide_eq_true alt.2
        obtain ⟨w',adj'⟩ := neighbors b
        obtain ⟨gb,exitb⟩ := S.find_and_exit (input b) ((unbranchSpec b).mp noBranch) (input w') adj'
        have path := (D.unbranch_singleton (input b) exitb (D.endWire (rep a))).mp onEnd.2.2.1
        have ends := D.paths_join_at_end (D.end_spec (rep a)).1 path
        exact neVal (congrArg Fin.val (separate ends).symm)
      · obtain ⟨w,wmem,collision⟩ := List.any_eq_true.mp alt
        let c : Fin n := ⟨w,List.mem_range.mp wmem⟩
        rw [Bool.and_eq_true] at collision
        obtain ⟨aEdge,bAbsent⟩ := collision
        have reached := S.pin_own_side_dominates (input a) onEnd (rep c) (edgeSpec a c aEdge)
        rcases Bool.or_eq_true_iff.mp bAbsent with same | known
        · have eq : b = c := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input c) (eq ▸ reached)
        · exact noEdge b c known reached
    · intro v vbit
      simp [pinCut] at vbit

end Actual

def widenActualModel {cap wider : List Nat} (M : Model cap)
    (more : ∀ v, cap.getD v 0 ≤ wider.getD v 0) : Model wider where
  side := M.side
  opposite := M.opposite
  capacity := fun v gates hd hp => (M.capacity v gates hd hp).trans (more v)

theorem feasible_subboard {cap wider : List Nat} {M : Model cap} {full board : List Cut}
    (possible : Feasible M full) (subset : ∀ c ∈ board, c ∈ full)
    (more : ∀ v, cap.getD v 0 ≤ wider.getD v 0) :
    Feasible (widenActualModel M more) board := by
  intro c hc
  obtain ⟨hBare,k,painted⟩ := possible c (subset c hc)
  exact ⟨hBare,k,⟨painted.left,painted.right,painted.forbidsLeft,painted.forbidsRight⟩⟩

end Group4.CutCheck

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def activeExcess (x : Fin N) : Nat :=
  ∑ w ∈ S.active x, (D.outdeg w - 1)

def TightBoundary (x : Fin N) : Prop :=
  (leaving D.parents (S.active x)).card = 1 + S.activeExcess x

private theorem edge_count (A : Finset (Fin N)) (used : ∀ w ∈ A, 1 ≤ D.outdeg w) :
    (∑ g : Fin N, (D.parents g ∩ A).card) =
      (∑ w ∈ A, (D.outdeg w - 1)) + A.card := by
  rw [← sum_uses D.parents A]
  change (∑ w ∈ A, D.outdeg w) = _
  rw [card_eq_sum_ones A, ← sum_add_distrib]
  exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm

theorem active_used {x : Fin N} (hx : x ∈ D.input) {w : Fin N}
    (hw : w ∈ S.active x) : 1 ≤ D.outdeg w := by
  have hn : w ≠ S.output := by
    intro eq
    have on := S.active_eq.mp hw
    rw [eq, S.singletonFalse x hx] at on
    contradiction
  exact S.everyWireUsed w hn

private theorem leaving_parent {A : Finset (Fin N)} {g : Fin N}
    (h : g ∈ leaving D.parents A) : g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g := by
  simpa only [leaving,mem_filter,mem_univ,true_and] using h

theorem tight_parent_count {x g : Fin N} (hx : x ∈ D.input)
    (t : S.TightBoundary x) (hg : g ∈ S.active x) :
    (D.parents g ∩ S.active x).card ≤ 1 := by
  classical
  by_cases eq : g = x
  · subst g
    simp [D.inputParents _ hx]
  let A := S.active x
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have xIn : x ∈ A := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  have takeA (w : Fin N) (hw : w ∈ A.erase x) : 1 ≤ f w :=
    card_pos.mpr (S.active_parent hx w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
  have takeB (w : Fin N) (hw : w ∈ B) : 1 ≤ f w := by
    obtain ⟨_,p,hp,hread⟩ := leaving_parent (D := D) hw
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
  have dis : Disjoint (A.erase x) B := by
    rw [Finset.disjoint_left]
    intro w ha hb
    exact (leaving_parent (D := D) hb).1 (mem_of_mem_erase ha)
  by_contra! failure
  have strict : A.card - 1 < ∑ w ∈ A.erase x, f w := by
    have grow := Finset.sum_lt_sum (s := A.erase x) (f := fun _ => 1) (g := f)
      takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
    simpa [card_erase_of_mem xIn] using grow
  have bCount : B.card ≤ ∑ w ∈ B, f w := by
    simpa using Finset.sum_le_sum (s := B) (f := fun _ => 1) (g := f) takeB
  have fit := Finset.sum_le_sum_of_subset (f := f) (subset_univ (A.erase x ∪ B))
  rw [sum_union dis] at fit
  have total : ∑ w : Fin N, f w = S.activeExcess x + A.card :=
    edge_count A (fun w hw => S.active_used hx  hw)
  have budget : B.card = 1 + S.activeExcess x := t
  have Apos : 0 < A.card := card_pos.mpr ⟨x,xIn⟩
  omega

private theorem gate_not_input {g p : Fin N} (read : p ∈ D.parents g) : g ∉ D.input := by
  intro h
  simpa [D.inputParents _ h] using read

theorem active_or_of_tight {x g : Fin N} (hx : x ∈ D.input) (t : S.TightBoundary x)
    (gInput : g ∉ D.input) (on : g ∈ S.active x) : D.isOr g = true := by
  by_contra! hop
  have no : D.isOr g = false := Bool.eq_false_iff.mpr hop
  have all : D.parents g ⊆ S.active x := by
    have value := S.active_eq.mp on
    rw [D.gateValue _ _ gInput] at value
    intro p hp
    exact S.active_eq.mpr ((by simpa [no] using value :
      ∀ q ∈ D.parents g, D.value {x} q = true) p hp)
  have one := S.tight_parent_count hx t on
  rw [inter_eq_left.mpr all, D.parentsCard _ gInput] at one
  omega

theorem tight_onSide {x g p : Fin N} (hx : x ∈ D.input) (t : S.TightBoundary x)
    (op : D.isOr g = false) (read : p ∈ D.parents g) (active : p ∈ S.active x) :
    S.OnSide g x p := by
  refine ⟨op,read,S.active_eq.mp active,?_⟩
  intro q hq diff
  apply Bool.eq_false_iff.mpr
  intro qon
  have inputs := parent_pair_of_card read hq diff.symm
  have gInput := gate_not_input read
  have on : D.value {x} g = true := D.gate_true gInput ⟨p,read,S.active_eq.mp active⟩ (by
    intro _
    rw [inputs]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact S.active_eq.mp active
    · have eq : w = q := mem_singleton.mp hw
      subst w
      exact qon)
  exact Bool.false_ne_true (op.symm.trans (S.active_or_of_tight hx t gInput (S.active_eq.mpr on)))

theorem tight_common_boundary_two {x y z p : Fin N}
    (hx : x ∈ D.input) (hy : y ∈ D.input) (hz : z ∈ D.input)
    (tx : S.TightBoundary x) (ty : S.TightBoundary y) (tz : S.TightBoundary z)
    (px : p ∈ S.active x) (py : p ∈ S.active y) (pz : p ∈ S.active z)
    (branch : 2 ≤ D.outdeg p) :
    ∃ g h, g ≠ h ∧
      (∃ a, S.OnSide g x a ∧ S.OnSide g y a ∧ S.OnSide g z a) ∧
      (∃ a, S.OnSide h x a ∧ S.OnSide h y a ∧ S.OnSide h z a) := by
  classical
  let A := S.active x ∩ (S.active y ∩ S.active z)
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have pIn : p ∈ A := mem_inter.mpr ⟨px,mem_inter.mpr ⟨py,pz⟩⟩
  have parts {w : Fin N} (hw : w ∈ A) :
      w ∈ S.active x ∧ w ∈ S.active y ∧ w ∈ S.active z := by
    simpa only [A,mem_inter] using hw
  have f_le_one (g : Fin N) : f g ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
    have others : 0 < ((D.parents g ∩ A).erase a).card := by
      rw [card_erase_of_mem ha]
      exact Nat.sub_pos_of_lt big
    obtain ⟨b,hb⟩ := card_pos.mp others
    have hA := mem_inter.mp ha
    have hB := mem_inter.mp (mem_of_mem_erase hb)
    have pair := parent_pair_of_card hA.1 hB.1 (ne_of_mem_erase hb).symm
    have gInput := gate_not_input hA.1
    have gOn : g ∈ S.active x := S.active_eq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.active_eq.mp (parts hA.2).1⟩ (by
        intro _
        rw [pair]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact S.active_eq.mp (parts hA.2).1
        · have eq : w = b := mem_singleton.mp hw
          subst w
          exact S.active_eq.mp (parts hB.2).1))
    have small := S.tight_parent_count hx tx gOn
    have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active x := by
      intro v hv
      exact mem_inter.mpr ⟨(mem_inter.mp hv).1,(parts (mem_inter.mp hv).2).1⟩
    exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
  let least := A.min' ⟨p,pIn⟩
  have leastIn : least ∈ A := A.min'_mem _
  have zero : f least = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    have fine := mem_inter.mp hw
    have le : least ≤ w := A.min'_le _ fine.2
    exact (not_lt_of_ge le) (D.earlier fine.1)
  have dis : Disjoint (A.erase least) B := by
    rw [Finset.disjoint_left]
    intro w wa wb
    exact (leaving_parent (D := D) wb).1 (mem_of_mem_erase wa)
  have sub := subset_univ (A.erase least ∪ B)
  have sumSub : (∑ w ∈ A.erase least ∪ B, f w) = ∑ w : Fin N, f w := by
    apply sum_subset sub
    intro w _ hn
    by_cases wIn : w ∈ A
    · have eq : w = least := by
        by_contra different
        exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
      simpa [eq] using zero
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      have edge := mem_inter.mp hv
      apply hn
      exact mem_union_right _ (by
        simpa only [B,leaving,mem_filter,mem_univ,true_and] using
          (show w ∉ A ∧ ∃ y ∈ A, y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
    (fun w _ => f_le_one w)
  rw [sumSub, ← card_eq_sum_ones, card_union_of_disjoint dis, card_erase_of_mem leastIn] at upper
  have expense : 1 ≤ ∑ w ∈ A, (D.outdeg w - 1) := by
    have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
    omega
  have total := edge_count A (fun w hw => S.active_used hx  (parts hw).1)
  change (∑ g : Fin N, f g) = _ at total
  have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
  have many : 2 ≤ B.card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v : Fin N) (hv : v ∈ B) :
      ∃ a, S.OnSide v x a ∧ S.OnSide v y a ∧ S.OnSide v z a := by
    obtain ⟨out,a,inside,read⟩ := leaving_parent (D := D) hv
    obtain ⟨ax,ay,az⟩ := parts inside
    have vInput := gate_not_input read
    have isAnd : D.isOr v = false := by
      apply Bool.eq_false_iff.mpr
      intro isOr
      have orPass {k : Fin N} (kOn : a ∈ S.active k) : v ∈ S.active k := by
        apply S.active_eq.mpr
        apply D.gate_true vInput ⟨a,read,S.active_eq.mp kOn⟩
        intro conflict
        rw [isOr] at conflict
        contradiction
      exact out (mem_inter.mpr ⟨orPass ax,mem_inter.mpr ⟨orPass ay,orPass az⟩⟩)
    exact ⟨a,S.tight_onSide hx tx isAnd read ax,S.tight_onSide hy ty isAnd read ay,
      S.tight_onSide hz tz isAnd read az⟩
  exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

private def otherExcess (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
  D.outdeg w - 1 - (if w ∈ T then 1 else 0)

private theorem split_excess (A T : Finset (Fin N)) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, otherExcess D T w := by
  have split (w : Fin N) : (D.outdeg w - 1) =
      (if w ∈ T then 1 else 0) + otherExcess D T w := by
    by_cases hit : w ∈ T
    · have pos := hT w hit
      simp only [otherExcess,hit,ite_true]
      omega
    · simp [otherExcess,hit]
  simp_rw [split]
  rw [sum_add_distrib]
  simp

theorem boundary_le_active_excess {x : Fin N} (hx : x ∈ D.input) :
    (leaving D.parents (S.active x)).card ≤ 1 + S.activeExcess x := by
  have xIn : x ∈ S.active x := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  exact leaving_le D.parents (S.active x) xIn (S.active_parent hx)

theorem common_branch_of_four (T X : Finset (Fin N)) {cap : Nat} (count : T.card + 1 = cap)
    (within : S.excess ≤ cap) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    (nonempty : X.Nonempty) (input : X ⊆ D.input)
    (limited : ∀ v ∈ X, (S.active v ∩ T).card ≤ 1)
    (enough : ∀ v ∈ X, 3 ≤ (leaving D.parents (S.active v)).card) :
    ∃ p, 2 ≤ D.outdeg p ∧ ∀ v ∈ X, p ∈ S.active v ∧ S.TightBoundary v := by
  classical
  let fee := otherExcess D T
  have globalSplit := split_excess univ T hT
  rw [univ_inter] at globalSplit
  have budget : ∑ w : Fin N, fee w ≤ 1 := by
    change (∑ w : Fin N, (D.outdeg w - 1)) ≤ cap at within
    exact (by dsimp only [fee]; omega)
  have data (v : Fin N) (hv : v ∈ X) :
      S.TightBoundary v ∧ ∃ w ∈ S.active v, 0 < fee w := by
    have activeFee : ∑ w ∈ S.active v, fee w ≤ 1 :=
      (Finset.sum_le_sum_of_subset (f := fee) (subset_univ _)).trans budget
    have activeSplit : S.activeExcess v = (S.active v ∩ T).card + ∑ w ∈ S.active v, fee w :=
      split_excess (S.active v) T hT
    have under := S.boundary_le_active_excess (input hv)
    have lower := enough v hv
    have cap := limited v hv
    constructor
    · unfold TightBoundary
      omega
    · by_contra! uncharged
      have none : ∑ w ∈ S.active v, fee w = 0 := Finset.sum_eq_zero fun w hw =>
        Nat.eq_zero_of_le_zero (uncharged w hw)
      omega
  obtain ⟨a,aIn⟩ := nonempty
  obtain ⟨_,p,_,paid⟩ := data a aIn
  have big : 2 ≤ D.outdeg p := by
    dsimp [fee,otherExcess] at paid
    omega
  refine ⟨p,big,?_⟩
  intro v hv
  obtain ⟨tight,q,qIn,other⟩ := data v hv
  have same : p = q := by
    by_contra neq
    have few : fee p + fee q ≤ ∑ w : Fin N, fee w := by
      simpa [Finset.sum_insert,neq] using
        Finset.sum_le_sum_of_subset (f := fee) (subset_univ ({p,q} : Finset (Fin N)))
    omega
  exact ⟨same.symm ▸ qIn,tight⟩

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem tight_group_boundaries (X : Finset (Fin N)) (p : Fin N)
    (nonempty : X.Nonempty) (input : X ⊆ D.input)
    (branch : 2 ≤ D.outdeg p)
    (each : ∀ x ∈ X, p ∈ S.active x ∧ S.TightBoundary x) :
    ∃ g h, g ≠ h ∧
      (∃ a, ∀ x ∈ X, S.OnSide g x a) ∧
      (∃ a, ∀ x ∈ X, S.OnSide h x a) := by
  classical
  obtain ⟨seed,seedIn⟩ := nonempty
  let A : Finset (Fin N) := univ.filter fun w => ∀ x ∈ X, w ∈ S.active x
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have parts {w : Fin N} (hw : w ∈ A) (x : Fin N) (hx : x ∈ X) :
      w ∈ S.active x := (mem_filter.mp hw).2 x hx
  have pIn : p ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
  have f_le_one (g : Fin N) : f g ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
    have others : 0 < ((D.parents g ∩ A).erase a).card := by
      rw [card_erase_of_mem ha]
      exact Nat.sub_pos_of_lt big
    obtain ⟨b,hb⟩ := card_pos.mp others
    have hA := mem_inter.mp ha
    have hB := mem_inter.mp (mem_of_mem_erase hb)
    have pair := parent_pair_of_card hA.1 hB.1 (ne_of_mem_erase hb).symm
    have gInput := gate_not_input hA.1
    have gOn : g ∈ S.active seed := S.active_eq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.active_eq.mp (parts hA.2 seed seedIn)⟩ (by
        intro _
        rw [pair]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact S.active_eq.mp (parts hA.2 seed seedIn)
        · have eq : w = b := mem_singleton.mp hw
          subst w
          exact S.active_eq.mp (parts hB.2 seed seedIn)))
    have small := S.tight_parent_count (input seedIn) (each seed seedIn).2 gOn
    have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active seed := by
      intro z hz
      exact mem_inter.mpr ⟨(mem_inter.mp hz).1,parts (mem_inter.mp hz).2 seed seedIn⟩
    exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
  let least := A.min' ⟨p,pIn⟩
  have leastIn : least ∈ A := A.min'_mem _
  have zero : f least = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    have fine := mem_inter.mp hw
    have le : least ≤ w := A.min'_le _ fine.2
    exact (not_lt_of_ge le) (D.earlier fine.1)
  have dis : Disjoint (A.erase least) B := by
    rw [Finset.disjoint_left]
    intro w wa wb
    exact (leaving_parent (D := D) wb).1 (mem_of_mem_erase wa)
  have sub := subset_univ (A.erase least ∪ B)
  have sumSub : (∑ w ∈ A.erase least ∪ B, f w) = ∑ w : Fin N, f w := by
    apply sum_subset sub
    intro w _ hn
    by_cases wIn : w ∈ A
    · have eq : w = least := by
        by_contra different
        exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
      simpa [eq] using zero
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      have edge := mem_inter.mp hv
      apply hn
      exact mem_union_right _ (by
        simpa only [B,leaving,mem_filter,mem_univ,true_and] using
          (show w ∉ A ∧ ∃ y ∈ A, y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
    (fun w _ => f_le_one w)
  rw [sumSub, ← card_eq_sum_ones, card_union_of_disjoint dis, card_erase_of_mem leastIn] at upper
  have expense : 1 ≤ ∑ w ∈ A, (D.outdeg w - 1) := by
    have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
    omega
  have total := edge_count A (fun w hw => S.active_used (input seedIn)  (parts hw seed seedIn))
  change (∑ g : Fin N, f g) = _ at total
  have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
  have many : 2 ≤ B.card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v : Fin N) (hv : v ∈ B) :
      ∃ a, ∀ x ∈ X, S.OnSide v x a := by
    obtain ⟨out,a,inside,read⟩ := leaving_parent (D := D) hv
    have vInput := gate_not_input read
    have isAnd : D.isOr v = false := by
      apply Bool.eq_false_iff.mpr
      intro isOr
      apply out
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      apply S.active_eq.mpr
      apply D.gate_true vInput ⟨a,read,S.active_eq.mp (parts inside x hx)⟩
      intro conflict
      rw [isOr] at conflict
      contradiction
    exact ⟨a,fun x hx => S.tight_onSide (input hx) (each x hx).2 isAnd read (parts inside x hx)⟩
  exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩

end Group4.Fanout.OrderedCircuit.Sparse

end SparseFoundation

namespace Board124213Screen
open SparseFoundation

namespace Target

open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def certificateCap : Nat := 5

def table : Nat := 5340740645

def bitEdge (r c : Nat) : Bool := table.testBit (6*r+c)

def rowRange : List Nat := List.range 6

def colRange : List Nat := List.range 6

def range12 : List Nat := List.range 12

def matchingExtension (m : Matching) (r c : Nat) : Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))

def matchingsFrom : Nat → Nat → Matching → List Matching
  | 0, _, m => [m]
  | k+1, r, m =>
    matchingsFrom k (r+1) m ++ colRange.flatMap (fun c =>
      if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])

def matchings : List Matching := matchingsFrom 6 0 []

def classes (m : Matching) : List Nat :=
  let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (6+j)))
  let used := paired.foldl (· ||| ·) 0
  paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))

def forcedArcs (m : Matching) (label : Bool) : List (Nat × Nat) :=
  let reps := classes m
  rowRange.flatMap (fun r => colRange.filterMap (fun c =>
    if bitEdge r c == label then some (locate reps r,locate reps (6+c)) else none))

def forcedGraph (m : Matching) (label : Bool) : Graph :=
  arcMasks (classes m).length (forcedArcs m label)

def possible (cap : Nat) : List Matching :=
  matchings.filter fun m => !(passingFast (forcedGraph m true) (forcedGraph m false) cap).isEmpty

def compatiblePair (left right : Nat × Nat) : Prop :=
  right.2 ≠ left.2 ∧ bitEdge left.1 right.2 = bitEdge right.1 left.2

def ready (lo span : Nat) (past future : Matching) : Prop :=
  (∀ a ∈ future, lo ≤ a.1 ∧ a.1 < lo + span ∧ a.2 < 6 ∧ bitEdge a.1 a.2 = false) ∧
  future.Pairwise (fun a b => a.1 < b.1 ∧ compatiblePair a b) ∧
  ∀ a ∈ past, ∀ b ∈ future, compatiblePair a b

theorem matchingsFrom_complete (span lo : Nat) (past future : Matching)
    (valid : ready lo span past future) : past ++ future ∈ matchingsFrom span lo past := by
  induction span generalizing lo past future with
  | zero =>
    cases future with
    | nil => simp [matchingsFrom]
    | cons a tail =>
      have needs := valid.1 a (by simp)
      omega
  | succ span ih =>
    rcases future with _ | ⟨head, tail⟩
    · rw [matchingsFrom]
      apply List.mem_append_left
      exact ih (lo+1) past [] (by simp [ready])
    · have headSpec := valid.1 head (by simp)
      have split := List.pairwise_cons.mp valid.2.1
      by_cases atHead : head.1 = lo
      · rw [matchingsFrom]
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨head.2, List.mem_range.mpr headSpec.2.2.1,?_⟩
        have oldCompatible := fun a m => valid.2.2 a m head (by simp)
        have good : matchingExtension past lo head.2 = true := by
          simp only [matchingExtension, Bool.and_eq_true]
          refine ⟨by simpa [← atHead] using headSpec.2.2.2,?_⟩
          apply List.all_eq_true.mpr
          intro a m
          obtain ⟨ne,eq⟩ := oldCompatible a m
          simpa [Bool.and_eq_true, ← atHead] using And.intro ne eq
        rw [if_pos good]
        have entry : (lo,head.2) = head := by exact Prod.ext atHead.symm rfl
        rw [entry]
        change (past ++ ([head] ++ tail)) ∈ matchingsFrom span (lo+1) (past ++ [head])
        rw [← List.append_assoc]
        apply ih (lo+1) (past ++ [head]) tail
        refine ⟨?_,split.2,?_⟩
        · intro b hb
          have h := valid.1 b (List.mem_cons_of_mem _ hb)
          have strict := (split.1 b hb).1
          exact ⟨by omega,by omega,h.2.2⟩
        · intro a ma b mb
          rcases List.mem_append.mp ma with old | hit
          · exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
          · obtain rfl := List.mem_singleton.mp hit
            exact (split.1 b mb).2
      · rw [matchingsFrom]
        apply List.mem_append_left
        apply ih (lo+1) past (head :: tail)
        refine ⟨?_,valid.2⟩
        intro b mb
        have h := valid.1 b mb
        have bottom : lo+1 ≤ b.1 := by
          rcases List.mem_cons.mp mb with rfl | ht
          · omega
          · have strict := (split.1 b ht).1
            omega
        exact ⟨bottom,by omega,h.2.2⟩

theorem allMatchings {pairs : Matching} (valid : ready 0 6 [] pairs) : pairs ∈ matchings := by
  simpa [matchings] using matchingsFrom_complete 6 0 [] pairs valid

def representativeIndex (m : Matching) (q : Nat) : Nat :=
  (range12.find? (fun x => locate (classes m) x == q)).getD 0

def listedTogether (m : Matching) (v w : Nat) : Bool :=
  v == w || m.any fun p => (v == p.1 && w == 6+p.2) || (w == p.1 && v == 6+p.2)

private def classCheck (m : Matching) : Bool :=
  (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
  (range12.all fun v => range12.all fun w =>
    (locate (classes m) v == locate (classes m) w) == listedTogether m v w) &&
  ((List.range (classes m).length).all fun q =>
    decide (representativeIndex m q < 12) &&
      (locate (classes m) (representativeIndex m q) == q))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem classes_certified : matchings.all classCheck = true := by
  decide +kernel

private theorem checked {m : Matching} (hm : m ∈ matchings) : classCheck m = true :=
  List.all_eq_true.mp classes_certified m hm

theorem class_index_lt {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 12) :
    locate (classes m) v < (classes m).length := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))

theorem class_index_eq {m : Matching} (hm : m ∈ matchings) {v w : Nat}
    (hv : v < 12) (hw : w < 12) :
    locate (classes m) v = locate (classes m) w ↔
      v = w ∨ ∃ p ∈ m, (v = p.1 ∧ w = 6+p.2) ∨ (w = p.1 ∧ v = 6+p.2) := by
  have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
    (List.mem_range.mpr hw)
  have h := beq_iff_eq.mp h₂
  calc
    _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
    _ ↔ _ := by rw [h]; simp [listedTogether, Bool.and_eq_true]

theorem representative_index_spec {m : Matching} (hm : m ∈ matchings) {q : Nat}
    (hq : q < (classes m).length) :
    representativeIndex m q < 12 ∧ locate (classes m) (representativeIndex m q) = q := by
  have h₁ := (Bool.and_eq_true_iff.mp (checked hm)).2
  have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
  exact ⟨of_decide_eq_true h₂.1, beq_iff_eq.mp h₂.2⟩

theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
    (a,b) ∈ forcedArcs m label ↔ ∃ r < 6, ∃ c < 6, bitEdge r c = label ∧
      locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
  unfold forcedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
    have rr := List.mem_range.mp hr
    have cc := List.mem_range.mp hc
    by_cases h : bitEdge r c = label
    · have ec : locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
        simpa [h] using he
      exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
    · simp [h] at he
  · rintro ⟨r,hr,c,hc,h,hea,heb⟩
    refine ⟨r,List.mem_range.mpr hr,?_⟩
    exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩

theorem forcedGraph_length (m : Matching) (label : Bool) :
    (forcedGraph m label).length = (classes m).length := by
  simp [forcedGraph,arcMasks]

theorem forcedGraph_outside {m : Matching} (hm : m ∈ matchings) {label i j}
    (hi : i < (classes m).length) (hj : (classes m).length ≤ j) :
    (neighborhoods (forcedGraph m label) i).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨⟨a,b⟩, he, side⟩ := (arcs_testBit (forcedArcs m label) hi).mp on
  obtain ⟨r,hr,c,hc,_,ea,eb⟩ := forcedArcs_mem.mp he
  rcases side with ⟨_,x⟩ | ⟨_,x⟩
  · change b = j at x
    have idx : locate (classes m) (6+c) < (classes m).length :=
      class_index_lt hm (by omega)
    rw [eb,x] at idx
    omega
  · change a = j at x
    have idx : locate (classes m) r < (classes m).length :=
      class_index_lt hm (by omega)
    rw [ea,x] at idx
    omega

theorem forcedGraph_scope {m : Matching} (hm : m ∈ matchings) {label i j}
    (on : (neighborhoods (forcedGraph m label) i).testBit j = true) :
    i < (classes m).length ∧ j < (classes m).length := by
  have hi : i < (classes m).length := by
    by_contra! h
    unfold neighborhoods at on
    have o := List.getD_eq_default (forcedGraph m label) 0 (n := i)
      (by simpa [forcedGraph_length] using h)
    rw [o,Nat.zero_testBit] at on
    contradiction
  refine ⟨hi,?_⟩
  by_contra! hj
  rw [forcedGraph_outside hm hi hj] at on
  contradiction

section EndMatching

variable {α : Type}

noncomputable def mateInEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Fin 6) := by
  classical
  exact if h : ∃ c, left r = right c then some (Classical.choose h) else none

private noncomputable def entryFromEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Nat × Nat) :=
  (mateInEnds left right r).map fun c => (r.val,c.val)

noncomputable def matchingFromEnds (left : Fin 6 → α) (right : Fin 6 → α) : Matching :=
  (List.finRange 6).filterMap (entryFromEnds left right)

private theorem mate_sound {left : Fin 6 → α} {right : Fin 6 → α} {r c}
    (h : mateInEnds left right r = some c) : left r = right c := by
  unfold mateInEnds at h
  split_ifs at h with has
  · have eq := Option.some.inj h
    rw [←eq]
    exact Classical.choose_spec has

private theorem mate_complete {left : Fin 6 → α} {right : Fin 6 → α} {r c}
    (inj : Function.Injective right) (eq : left r = right c) :
    mateInEnds left right r = some c := by
  have has : ∃ c', left r = right c' := ⟨c,eq⟩
  unfold mateInEnds
  rw [dif_pos has]
  exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))

private theorem entry_sound {left : Fin 6 → α} {right : Fin 6 → α} {r p}
    (h : entryFromEnds left right r = some p) :
    ∃ c : Fin 6, p = (r.val,c.val) ∧ left r = right c := by
  cases eq : mateInEnds left right r with
  | none => simp [entryFromEnds, eq] at h
  | some c =>
    have pe : (r.val,c.val) = p := by simpa [entryFromEnds, eq] using h
    exact ⟨c,pe.symm,mate_sound eq⟩

theorem matching_mem_iff {left : Fin 6 → α} {right : Fin 6 → α} (inj : Function.Injective right)
    (r : Fin 6) (c : Fin 6) : (r.val,c.val) ∈ matchingFromEnds left right ↔ left r = right c := by
  constructor
  · intro h
    obtain ⟨r',_,hr⟩ := List.mem_filterMap.mp h
    obtain ⟨c',indices,eq⟩ := entry_sound hr
    have rr : r = r' := Fin.ext (congrArg Prod.fst indices)
    have cc : c = c' := Fin.ext (congrArg Prod.snd indices)
    simpa [rr,cc] using eq
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨r, by simp, ?_⟩
    simp [entryFromEnds, mate_complete inj h]

theorem matching_ready {left : Fin 6 → α} {right : Fin 6 → α}
    (rowInj : Function.Injective left)
    (zero : ∀ r c, left r = right c → bitEdge r.val c.val = false)
    (cross : ∀ r r' c c', left r = right c → left r' = right c' →
      bitEdge r.val c'.val = bitEdge r'.val c.val) :
    ready 0 6 [] (matchingFromEnds left right) := by
  refine ⟨?_,?_,by simp⟩
  · intro p hp
    obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp
    obtain ⟨c,rfl,eq⟩ := entry_sound ok
    exact ⟨Nat.zero_le _, by simpa using r.isLt, c.isLt, zero _ _ eq⟩
  · unfold matchingFromEnds
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6)
    intro r r' strict p hp p' hp'
    obtain ⟨c,rfl,eq⟩ := entry_sound hp
    obtain ⟨c',rfl,eq'⟩ := entry_sound hp'
    refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
    intro same
    have hh : c' = c := Fin.ext same
    have rr := rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm))
    exact (ne_of_lt strict) rr

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
variable {left : Fin 6 → Fin N} {right : Fin 6 → Fin N}
variable (leftInput : ∀ r, left r ∈ D.input) (rightInput : ∀ c, right c ∈ D.input)
variable (agreesPairs : ∀ r c, S.Adj (left r) (right c) ↔ bitEdge r.val c.val = true)

private theorem rows_distinct :
    ∀ r r' : Fin 6, r ≠ r' → ∃ c : Fin 6, bitEdge r.val c.val ≠ bitEdge r'.val c.val := by
  decide +kernel

private theorem cols_distinct :
    ∀ c c' : Fin 6, c ≠ c' → ∃ r : Fin 6, bitEdge r.val c.val ≠ bitEdge r.val c'.val := by
  decide +kernel

include leftInput agreesPairs in
theorem end_rows_injective : Function.Injective (D.endWire ∘ left) := by
  intro r r' same
  by_contra ne
  obtain ⟨c, bad⟩ := rows_distinct r r' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r' c]
  exact S.same_end_twins (leftInput r) (leftInput r') same (right c)

include rightInput agreesPairs in
theorem end_cols_injective : Function.Injective (D.endWire ∘ right) := by
  intro c c' same
  by_contra ne
  obtain ⟨r, bad⟩ := cols_distinct c c' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r c']
  have eq := S.same_end_twins (rightInput c) (rightInput c') same (left r)
  exact ⟨fun h => S.adj_symm (eq.mp (S.adj_symm h)),
    fun h => S.adj_symm (eq.mpr (S.adj_symm h))⟩

include leftInput rightInput agreesPairs in
theorem end_match_zero (r : Fin 6) (c : Fin 6) (eq : D.endWire (left r) = D.endWire (right c)) :
    bitEdge r.val c.val = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq

include leftInput rightInput agreesPairs in
theorem end_match_cross (r r' : Fin 6) (c c' : Fin 6)
    (eq : D.endWire (left r) = D.endWire (right c))
    (eq' : D.endWire (left r') = D.endWire (right c')) :
    bitEdge r.val c'.val = bitEdge r'.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c', ← agreesPairs r' c]
  have a := S.same_end_twins (leftInput r) (rightInput c) eq (right c')
  have b := S.same_end_twins (leftInput r') (rightInput c') eq' (right c)
  exact ⟨fun h => b.mpr (S.adj_symm (a.mp h)),
    fun h => a.mpr (S.adj_symm (b.mp h))⟩

include leftInput rightInput agreesPairs in
theorem ends_ready : ready 0 6 [] (matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right)) :=
  matching_ready (end_rows_injective S leftInput agreesPairs)
    (end_match_zero S leftInput rightInput agreesPairs)
    (end_match_cross S leftInput rightInput agreesPairs)

include rightInput agreesPairs in
theorem end_matching_mem (r : Fin 6) (c : Fin 6) :
    (r.val,c.val) ∈ matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right) ↔
      D.endWire (left r) = D.endWire (right c) :=
  matching_mem_iff (end_cols_injective S rightInput agreesPairs) r c

end EndMatching

structure Realization {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) where
  wire : Fin 12 → Fin N
  wire_input : ∀ v, wire v ∈ D.input
  table_agreement : ∀ (r : Fin 6) (c : Fin 6),
    S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 6 c)) ↔ bitEdge r.val c.val = true

namespace Realization

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

abbrev row (r : Fin 6) : Fin N := K.wire (Fin.castAdd 6 r)
abbrev col (c : Fin 6) : Fin N := K.wire (Fin.natAdd 6 c)

noncomputable def matching : Matching :=
  matchingFromEnds (D.endWire ∘ K.row) (D.endWire ∘ K.col)

theorem matching_ready : ready 0 6 [] K.matching :=
  ends_ready S (fun r => K.wire_input _) (fun c => K.wire_input _) K.table_agreement

theorem matching_mem (r : Fin 6) (c : Fin 6) :
    (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
  end_matching_mem S (fun c => K.wire_input _) K.table_agreement r c

theorem endpoints_rows_injective : Function.Injective (D.endWire ∘ K.row) :=
  end_rows_injective S (fun r => K.wire_input _) K.table_agreement

theorem endpoints_cols_injective : Function.Injective (D.endWire ∘ K.col) :=
  end_cols_injective S (fun r => K.wire_input _) K.table_agreement

theorem matching_listed : K.matching ∈ matchings := allMatchings K.matching_ready

private theorem row_of_raw (v : Fin 12) (hv : v.val < 6) :
    v = Fin.castAdd 6 (⟨v.val,hv⟩ : Fin 6) := Fin.ext rfl

private theorem col_of_raw (v : Fin 12) (hv : ¬ v.val < 6) :
    v = Fin.natAdd 6 (⟨v.val-6,by have := v.isLt; omega⟩ : Fin 6) := by
  apply Fin.ext
  simp
  omega

theorem endpoints_same_raw_iff (v w : Fin 12) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      v = w ∨ ∃ p ∈ K.matching,
        (v.val = p.1 ∧ w.val = 6+p.2) ∨ (w.val = p.1 ∧ v.val = 6+p.2) := by
  constructor
  · intro eq
    by_cases vR : v.val < 6 <;> by_cases wR : w.val < 6
    · left
      rw [row_of_raw v vR, row_of_raw w wR] at eq
      apply Fin.ext
      exact congrArg (fun q : Fin 6 => q.val) (K.endpoints_rows_injective eq)
    · right
      rw [row_of_raw v vR, col_of_raw w wR] at eq
      have hw := w.isLt
      have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq
      exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
    · right
      rw [col_of_raw v vR, row_of_raw w wR] at eq
      have hv := v.isLt
      have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm
      exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
    · left
      rw [col_of_raw v vR, col_of_raw w wR] at eq
      have h : v.val - 6 = w.val - 6 := congrArg Fin.val (K.endpoints_cols_injective eq)
      exact Fin.ext (by omega)
  · rintro (rfl | ⟨p,hp,hpair⟩)
    · rfl
    · obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
      let r : Fin 6 := ⟨p.1, by simpa using pr⟩
      let c : Fin 6 := ⟨p.2, pc⟩
      have same := (K.matching_mem r c).mp hp
      rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
      · have eq1 : v = Fin.castAdd 6 r := Fin.ext rv
        have eq2 : w = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using wv)
        simpa only [eq1,eq2] using same
      · have eq1 : w = Fin.castAdd 6 r := Fin.ext wv
        have eq2 : v = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using rv)
        simpa only [eq1,eq2] using same.symm

theorem endpoints_class_eq (v w : Fin 12) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      locate (classes K.matching) v.val = locate (classes K.matching) w.val := by
  rw [K.endpoints_same_raw_iff, class_index_eq K.matching_listed v.isLt w.isLt]
  simp only [Fin.ext_iff]

abbrev Class := Fin (classes K.matching).length

noncomputable def classIndex (v : Fin 12) : K.Class :=
  ⟨locate (classes K.matching) v.val, class_index_lt K.matching_listed v.isLt⟩

noncomputable def classRaw (q : K.Class) : Fin 12 :=
  ⟨representativeIndex K.matching q.val,
    (representative_index_spec K.matching_listed q.isLt).1⟩

theorem classIndex_raw (q : K.Class) : K.classIndex (K.classRaw q) = q :=
  Fin.ext (representative_index_spec K.matching_listed q.isLt).2

theorem classRaw_end (v : Fin 12) :
    D.endWire (K.wire (K.classRaw (K.classIndex v))) = D.endWire (K.wire v) := by
  apply (K.endpoints_class_eq _ _).mpr
  exact congrArg Fin.val (K.classIndex_raw (K.classIndex v))

noncomputable def numbered : Numbered S (classes K.matching).length where
  classWire q := K.wire (K.classRaw q)
  classWire_raw q := K.wire_input (K.classRaw q)
  classWire_end_injective := by
    intro p q eq
    have same := (K.endpoints_class_eq _ _).mp eq
    have idx : K.classIndex (K.classRaw p) = K.classIndex (K.classRaw q) := Fin.ext same
    rwa [K.classIndex_raw, K.classIndex_raw] at idx

theorem class_adj_on_original (v w : Fin 12) :
    K.numbered.classAdj (K.classIndex v) (K.classIndex w) ↔
      S.Adj (K.wire v) (K.wire w) := by
  have first := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input v) (K.classRaw_end v)
    (K.numbered.classWire (K.classIndex w))
  have second := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input w) (K.classRaw_end w)
    (K.wire v)
  exact first.trans ⟨fun h => S.adj_symm (second.mp (S.adj_symm h)),
    fun h => S.adj_symm (second.mpr (S.adj_symm h))⟩

theorem graph_sample_bit (r : Fin 6) (c : Fin 6) :
    (neighborhoods K.numbered.actualGraph (K.classIndex (Fin.castAdd 6 r)).val).testBit
        (K.classIndex (Fin.natAdd 6 c)).val = bitEdge r.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [K.numbered.graph_bit]
  exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)

theorem forced_arc_correct {label : Bool} {v w : K.Class}
    (h : (neighborhoods (forcedGraph K.matching label) v.val).testBit w.val = true) :
    (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label := by
  obtain ⟨e,he,side⟩ := (arcs_testBit (forcedArcs K.matching label) v.isLt).mp h
  rcases e with ⟨a,b⟩
  obtain ⟨r,hr,c,hc,entry,ea,eb⟩ := forcedArcs_mem.mp he
  let rr : Fin 6 := ⟨r,hr⟩
  let cc : Fin 6 := ⟨c,hc⟩
  have aidx : (K.classIndex (Fin.castAdd 6 rr)).val = a := ea
  have bidx : (K.classIndex (Fin.natAdd 6 cc)).val = b := eb
  have direct := K.graph_sample_bit rr cc
  rw [aidx,bidx] at direct
  have ev : (neighborhoods K.numbered.actualGraph a).testBit b = label := direct.trans entry
  rcases side with ⟨x,y⟩ | ⟨x,y⟩
  · change a = v.val at x
    change b = w.val at y
    rwa [x,y] at ev
  · change b = v.val at x
    change a = w.val at y
    rw [x,y] at ev
    apply Bool.eq_iff_iff.mpr
    rw [← ev, K.numbered.graph_bit, K.numbered.graph_bit]
    exact K.numbered.class_adj_symm _ _

theorem forced_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.numbered.unbranchMask ∈ passingFast (forcedGraph K.matching true) (forcedGraph K.matching false) cap := by
  have width := forcedGraph_length K.matching true
  have htrue : ∀ a b, arc (forcedGraph K.matching true) a b = true →
      arc K.numbered.actualGraph a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  have hfalse : ∀ a b, arc (forcedGraph K.matching false) a b = true →
      arc (complement K.numbered.actualGraph) a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    let v : K.Class := ⟨a,ha⟩
    let w : K.Class := ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no := K.forced_arc_correct (v := v) (w := w) h
    have yes := (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction
  have payment := pays_relax (width.trans K.numbered.graph_length.symm) htrue hfalse
    (K.numbered.actual_pays bound)
  apply K.numbered.passing_of_arcs width _ _ _ bound payment
  · intro v j hj
    rw [width] at hj
    exact forcedGraph_outside K.matching_listed v.isLt hj
  · intro v w h
    exact (K.numbered.graph_bit v w).mp (htrue _ _ h)
  · intro v w h
    exact (K.numbered.complement_graph_bit v w).mp (hfalse _ _ h)

end Realization
open Group4.Finite Group4.Fanout
private structure RowData where
  matching : Matching
  pos : Graph
  neg : Graph
  bad : Graph
  passing : List Nat
private def RowData.check (r : RowData) : Bool := decide
  (forcedGraph r.matching true = r.pos ∧ forcedGraph r.matching false = r.neg ∧
   conflictMasks r.pos r.neg = r.bad ∧
   (grow r.pos r.bad r.pos.length 0 5 0).filter (fun u => pays r.pos r.neg u 5) = r.passing)
private theorem RowData.correct {r : RowData} (checked : r.check = true) :
    passingFast (forcedGraph r.matching true) (forcedGraph r.matching false) 5 = r.passing := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true (show decide _ = true from checked)
  unfold passingFast
  rwa [a,b,c]

private def batch0 : List RowData := [
⟨[],[2368,3072,1216,1344,3968,256,13,20,57,16,30,19],[1664,960,2816,2688,64,3776,50,43,6,47,33,44],[2368,3072,1216,1344,3456,0,13,20,25,0,30,19],[]⟩,
⟨[(5,0)],[154,1153,1536,577,641,1984,40,51,32,60,38],[1893,832,449,1408,1344,1,23,12,31,3,25],[154,1153,1536,577,641,1728,40,51,0,60,38],[]⟩,
⟨[(5,1)],[168,1216,1536,577,704,1921,26,51,32,60,38],[1879,769,449,1408,1281,64,37,12,31,3,25],[168,1216,1536,577,704,1665,26,51,0,60,38],[]⟩,
⟨[(5,3)],[288,1344,1536,704,832,1921,26,40,51,60,38],[1759,641,449,1281,1153,64,37,23,12,3,25],[288,1344,1536,704,832,1921,26,40,51,60,38],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch0Passed : batch0.all RowData.check = true := by decide +kernel
private def batch1 : List RowData := [
⟨[(5,4)],[316,1344,1025,193,321,1921,26,40,51,32,38],[1731,641,960,1792,1664,64,37,23,12,31,25],[316,1344,1025,193,321,1409,26,40,51,0,38],[]⟩,
⟨[(5,5)],[294,321,1025,1216,1344,1921,26,40,51,32,60],[1753,1664,960,769,641,64,37,23,12,31,3],[294,321,1025,1216,1344,1409,26,40,51,0,60],[]⟩,
⟨[(4,0)],[2010,1153,1536,577,641,128,9,51,1,29,7],[37,832,449,1408,1344,1857,54,12,62,34,56],[1754,1153,1536,577,641,0,9,19,0,29,7],[]⟩,
⟨[(3,1)],[728,1216,1536,577,1921,128,11,51,16,29,22],[1319,769,449,1408,64,1857,52,12,47,34,41],[728,1216,1536,577,1665,0,11,19,0,29,22],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch1Passed : batch1.all RowData.check = true := by decide +kernel
private def batch2 : List RowData := [
⟨[(3,1),(5,3)],[496,160,704,768,321,899,21,39,57,44],[527,863,259,195,642,64,42,24,6,19],[496,160,704,768,321,899,21,39,57,44],[]⟩,
⟨[(3,1),(5,5)],[752,172,194,514,577,899,21,39,32,57],[271,851,769,449,386,64,42,24,31,6],[752,172,194,514,577,643,21,39,0,57],[]⟩,
⟨[(3,1),(4,0)],[338,981,578,768,259,64,39,2,27,14],[685,42,385,195,704,899,24,61,36,49],[338,853,578,768,259,0,7,0,27,14],[]⟩,
⟨[(3,3)],[848,1344,1536,704,1921,256,11,24,51,29,22],[1199,641,449,1281,64,1729,52,39,12,34,41],[848,1344,1536,704,1921,0,11,24,19,29,22],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch2Passed : batch2.all RowData.check = true := by decide +kernel
private def batch3 : List RowData := [
⟨[(3,3),(5,1)],[480,176,704,768,322,899,21,39,57,44],[543,847,259,195,641,64,42,24,6,19],[480,176,704,768,322,899,21,39,57,44],[]⟩,
⟨[(3,3),(5,5)],[864,300,322,514,704,899,21,48,39,57],[159,723,641,449,259,64,42,15,24,6],[864,300,322,514,704,899,21,48,39,57],[]⟩,
⟨[(3,3),(4,0)],[386,981,642,768,322,128,18,39,27,14],[637,42,321,195,641,835,45,24,36,49],[386,981,642,768,322,0,18,7,27,14],[]⟩,
⟨[(3,5)],[1366,321,1025,1216,1921,256,11,24,51,16,29],[681,1664,960,769,64,1729,52,39,12,47,34],[1366,321,1025,1216,1409,0,11,24,19,0,29],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch3Passed : batch3.all RowData.check = true := by decide +kernel
private def batch4 : List RowData := [
⟨[(3,5),(5,1)],[748,176,193,513,578,899,21,39,32,57],[275,847,770,450,385,64,42,24,31,6],[748,176,193,513,578,643,21,39,0,57],[]⟩,
⟨[(3,5),(5,3)],[876,288,321,513,704,899,21,48,39,57],[147,735,642,450,259,64,42,15,24,6],[876,288,321,513,704,899,21,48,39,57],[]⟩,
⟨[(3,5),(4,0)],[654,981,131,513,578,128,18,39,2,27],[369,42,832,450,385,835,45,24,61,36],[654,725,131,513,578,0,18,7,0,27],[]⟩,
⟨[(2,2)],[762,1089,1536,577,1921,1,11,17,16,29,22],[1285,896,449,1408,64,1984,52,46,47,34,41],[730,1089,1536,577,1665,0,11,17,0,29,22],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch4Passed : batch4.all RowData.check = true := by decide +kernel
private def batch5 : List RowData := [
⟨[(2,2),(5,0)],[374,21,515,768,259,961,33,32,57,44],[649,1002,448,195,704,2,30,31,6,19],[374,21,515,768,259,833,33,0,57,44],[]⟩,
⟨[(2,2),(5,1)],[374,33,577,768,321,899,21,32,57,44],[649,990,386,195,642,64,42,31,6,19],[374,33,577,768,321,771,21,0,57,44],[]⟩,
⟨[(2,2),(5,4)],[246,57,577,514,67,899,21,33,32,44],[777,966,386,449,896,64,42,30,31,19],[246,57,577,514,67,643,21,33,0,44],[]⟩,
⟨[(2,2),(4,0)],[374,981,515,768,259,1,3,2,27,14],[649,42,448,195,704,962,60,61,36,49],[342,853,515,768,259,0,3,0,27,14],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch5Passed : batch5.all RowData.check = true := by decide +kernel
private def batch6 : List RowData := [
⟨[(2,2),(3,1)],[374,337,577,768,899,1,7,16,27,28],[649,686,386,195,64,962,56,47,36,35],[342,337,577,768,771,0,7,0,27,28],[]⟩,
⟨[(2,2),(3,1),(4,0)],[174,133,459,261,384,1,4,23,28],[337,378,52,194,71,454,59,40,35],[142,133,395,261,384,0,0,23,28],[113,122,114,354,120,480]⟩,
⟨[(2,3)],[720,1344,1536,832,1921,256,11,17,58,29,22],[1327,641,449,1153,64,1729,52,46,5,34,41],[720,1344,1536,832,1921,0,11,17,26,29,22],[]⟩,
⟨[(2,3),(5,5)],[736,300,322,514,832,899,21,33,54,57],[287,723,641,449,131,64,42,30,9,6],[736,300,322,514,832,899,21,33,54,57],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch6Passed : batch6.all RowData.check = true := by decide +kernel
private def batch7 : List RowData := [
⟨[(2,3),(4,0)],[322,981,642,768,386,128,3,54,27,14],[701,42,321,195,577,835,60,9,36,49],[322,981,642,768,386,0,3,22,27,14],[]⟩,
⟨[(2,3),(3,5)],[720,860,322,514,899,256,7,17,54,27],[303,163,641,449,64,707,56,46,9,36],[720,860,322,514,899,0,7,17,22,27],[]⟩,
⟨[(2,3),(3,5),(4,0)],[324,412,459,134,258,128,5,46,23],[187,99,52,321,197,327,58,17,40],[324,412,459,134,258,0,5,14,23],[]⟩,
⟨[(2,5)],[1238,321,1025,1344,1921,256,11,17,58,16,29],[809,1664,960,641,64,1729,52,46,5,47,34],[1238,321,1025,1344,1409,0,11,17,26,0,29],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch7Passed : batch7.all RowData.check = true := by decide +kernel
private def batch8 : List RowData := [
⟨[(2,5),(5,3)],[748,288,321,513,832,899,21,33,54,57],[275,735,642,450,131,64,42,30,9,6],[748,288,321,513,832,899,21,33,54,57],[]⟩,
⟨[(2,5),(4,0)],[590,981,131,513,642,128,3,54,2,27],[433,42,832,450,321,835,60,9,61,36],[590,725,131,513,642,0,3,22,0,27],[]⟩,
⟨[(2,5),(3,3)],[732,848,321,513,899,256,7,17,54,27],[291,175,642,450,64,707,56,46,9,36],[732,848,321,513,899,0,7,17,22,27],[]⟩,
⟨[(2,5),(3,3),(4,0)],[348,388,459,133,257,128,5,46,23],[163,123,52,322,198,327,58,17,40],[348,388,459,133,257,0,5,14,23],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch8Passed : batch8.all RowData.check = true := by decide +kernel
private def batch9 : List RowData := [
⟨[(1,0)],[1550,1153,577,641,1984,128,20,58,16,29,19],[497,832,1408,1344,1,1857,43,5,47,34,44],[1550,1153,577,641,1728,0,20,26,0,29,19],[]⟩,
⟨[(1,0),(5,1)],[796,104,577,259,321,962,54,32,57,37],[227,919,386,704,642,1,9,31,6,26],[796,104,577,259,321,834,54,0,57,37],[]⟩,
⟨[(1,0),(5,3)],[796,160,641,321,385,962,40,54,57,37],[227,863,322,642,578,1,23,9,6,26],[796,160,641,321,385,962,40,54,57,37],[]⟩,
⟨[(1,0),(3,5)],[526,661,131,577,962,128,24,54,16,27],[497,362,832,386,1,835,39,9,47,36],[526,661,131,577,706,0,24,22,0,27],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch9Passed : batch9.all RowData.check = true := by decide +kernel
private def batch10 : List RowData := [
⟨[(1,0),(3,5),(5,1)],[282,361,112,67,261,454,46,32,51],[229,150,399,388,194,1,17,31,12],[282,361,112,67,261,326,46,0,51],[]⟩,
⟨[(1,0),(3,5),(5,3)],[282,425,160,131,321,454,48,46,51],[229,86,351,324,134,1,15,17,12],[282,425,160,131,321,454,48,46,51],[]⟩,
⟨[(1,0),(2,5)],[526,597,131,641,962,128,18,60,16,27],[497,426,832,322,1,835,45,3,47,36],[526,597,131,641,706,0,18,28,0,27],[]⟩,
⟨[(1,0),(2,5),(5,3)],[282,361,160,131,385,454,34,60,51],[229,150,351,324,70,1,29,3,12],[282,361,160,131,385,454,34,60,51],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch10Passed : batch10.all RowData.check = true := by decide +kernel
private def batch11 : List RowData := [
⟨[(1,1)],[1556,1216,577,704,1921,128,14,58,16,29,19],[491,769,1408,1281,64,1857,49,5,47,34,44],[1556,1216,577,704,1665,0,14,26,0,29,19],[]⟩,
⟨[(1,1),(5,0)],[808,92,578,259,322,961,54,32,57,37],[215,931,385,704,641,2,9,31,6,26],[808,92,578,259,322,833,54,0,57,37],[]⟩,
⟨[(1,1),(5,3)],[808,160,704,321,448,899,28,54,57,37],[215,863,259,642,515,64,35,9,6,26],[808,160,704,321,448,899,28,54,57,37],[]⟩,
⟨[(1,1),(3,3)],[792,464,704,321,899,128,14,54,27,21],[231,559,259,642,64,835,49,9,36,42],[792,464,704,321,899,0,14,22,27,21],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch11Passed : batch11.all RowData.check = true := by decide +kernel
private def batch12 : List RowData := [
⟨[(1,1),(2,5)],[530,597,194,704,899,128,14,60,16,27],[493,426,769,259,64,835,49,3,47,36],[530,597,194,704,643,0,14,28,0,27],[]⟩,
⟨[(1,1),(2,5),(5,3)],[290,361,160,194,448,391,26,60,51],[221,150,351,261,7,64,37,3,12],[290,361,160,194,448,391,26,60,51],[]⟩,
⟨[(1,1),(2,5),(3,3)],[274,345,464,194,391,128,14,60,23],[237,166,47,261,64,327,49,3,40],[274,345,464,194,391,0,14,28,23],[]⟩,
⟨[(1,2)],[1594,1089,704,577,1921,1,14,20,16,29,19],[453,896,1281,1408,64,1984,49,43,47,34,44],[1562,1089,704,577,1665,0,14,20,0,29,19],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch12Passed : batch12.all RowData.check = true := by decide +kernel
private def batch13 : List RowData := [
⟨[(1,2),(5,4)],[566,57,577,194,67,899,28,40,32,37],[457,966,386,769,896,64,35,23,31,26],[566,57,577,194,67,643,28,40,0,37],[]⟩,
⟨[(1,2),(5,5)],[566,37,67,704,577,899,28,40,32,57],[457,986,896,259,386,64,35,23,31,6],[566,37,67,704,577,643,28,40,0,57],[]⟩,
⟨[(1,2),(3,5)],[566,597,67,704,899,1,14,24,16,27],[457,426,896,259,64,962,49,39,47,36],[534,597,67,704,643,0,14,24,0,27],[]⟩,
⟨[(1,2),(2,3)],[828,464,577,321,899,1,14,18,27,21],[195,559,386,642,64,962,49,45,36,42],[796,464,577,321,899,0,14,18,27,21],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch13Passed : batch13.all RowData.check = true := by decide +kernel
private def batch14 : List RowData := [
⟨[(1,2),(2,3),(5,5)],[316,480,41,69,321,391,26,34,51],[195,31,470,386,134,64,37,29,12],[316,480,41,69,321,391,26,34,51],[]⟩,
⟨[(1,2),(2,3),(3,5)],[316,464,345,69,391,1,14,18,23],[195,47,166,386,64,454,49,45,40],[284,464,345,69,391,0,14,18,23],[]⟩,
⟨[(1,3)],[1552,1344,704,832,1921,256,14,20,58,29,19],[495,641,1281,1153,64,1729,49,43,5,34,44],[1552,1344,704,832,1921,0,14,20,26,29,19],[]⟩,
⟨[(1,3),(5,0)],[800,156,642,322,386,961,40,54,57,37],[223,867,321,641,577,2,23,9,6,26],[800,156,642,322,386,961,40,54,57,37],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch14Passed : batch14.all RowData.check = true := by decide +kernel
private def batch15 : List RowData := [
⟨[(1,3),(5,1)],[800,168,704,322,448,899,28,54,57,37],[223,855,259,641,515,64,35,9,6,26],[800,168,704,322,448,899,28,54,57,37],[]⟩,
⟨[(1,3),(3,1)],[784,472,704,322,899,128,14,54,27,21],[239,551,259,641,64,835,49,9,36,42],[784,472,704,322,899,0,14,22,27,21],[]⟩,
⟨[(1,3),(2,2)],[784,508,578,322,899,2,14,18,27,21],[239,515,385,641,64,961,49,45,36,42],[784,476,578,322,899,0,14,18,27,21],[]⟩,
⟨[(1,3),(2,2),(5,0)],[416,252,26,262,134,451,34,51,41],[95,259,485,193,321,4,29,12,22],[416,252,26,262,134,451,34,51,41],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch15Passed : batch15.all RowData.check = true := by decide +kernel
private def batch16 : List RowData := [
⟨[(1,3),(2,2),(5,1)],[416,252,34,322,194,391,26,51,41],[95,259,477,133,261,64,37,12,22],[416,252,34,322,194,391,26,51,41],[]⟩,
⟨[(1,3),(2,2),(3,1)],[400,252,210,322,391,2,14,23,25],[111,259,301,133,64,453,49,40,38],[400,220,210,322,391,0,14,23,25],[]⟩,
⟨[(0,1)],[1236,1536,577,704,1921,128,13,57,16,30,19],[811,449,1408,1281,64,1857,50,6,47,33,44],[1236,1536,577,704,1665,0,13,25,0,30,19],[]⟩,
⟨[(0,1),(5,3)],[744,160,768,321,448,899,25,51,60,37],[279,863,195,642,515,64,38,12,3,26],[744,160,768,321,448,899,25,51,60,37],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch16Passed : batch16.all RowData.check = true := by decide +kernel
private def batch17 : List RowData := [
⟨[(0,1),(5,4)],[744,188,514,67,194,899,25,51,32,37],[279,835,449,896,769,64,38,12,31,26],[744,188,514,67,194,643,25,51,0,37],[]⟩,
⟨[(0,1),(4,0)],[586,985,768,259,322,64,51,2,30,7],[437,38,195,704,641,899,12,61,33,56],[586,857,768,259,322,0,19,0,30,7],[]⟩,
⟨[(0,1),(3,3)],[728,464,768,321,899,128,11,51,30,21],[295,559,195,642,64,835,52,12,33,42],[728,464,768,321,899,0,11,19,30,21],[]⟩,
⟨[(0,1),(3,3),(4,0)],[340,196,467,384,133,64,39,30,13],[171,315,44,71,322,391,24,33,50],[340,196,467,384,133,0,7,30,13],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch17Passed : batch17.all RowData.check = true := by decide +kernel
private def batch18 : List RowData := [
⟨[(0,1),(2,2)],[594,377,768,322,899,2,11,16,30,21],[429,646,195,641,64,961,52,47,33,42],[594,345,768,322,771,0,11,0,30,21],[]⟩,
⟨[(0,1),(2,2),(5,4)],[354,117,58,260,70,391,19,32,41],[157,394,453,195,385,64,44,31,22],[354,117,58,260,70,263,19,0,41],[]⟩,
⟨[(0,1),(2,2),(4,0)],[262,181,467,384,134,2,4,30,13],[249,330,44,71,321,453,59,33,50],[262,149,403,384,134,0,0,30,13],[121,105,106,120,368,480]⟩,
⟨[(0,1),(2,5)],[210,597,514,704,899,128,11,57,16,30],[813,426,449,259,64,835,52,6,47,33],[210,597,514,704,643,0,11,25,0,30],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch18Passed : batch18.all RowData.check = true := by decide +kernel
private def batch19 : List RowData := [
⟨[(0,1),(2,5),(5,3)],[226,361,160,258,448,391,19,53,58],[285,150,351,197,7,64,44,10,5],[226,361,160,258,448,391,19,53,58],[]⟩,
⟨[(0,1),(2,5),(4,0)],[70,269,467,258,324,64,53,4,30],[441,242,44,197,131,391,10,59,33],[70,269,339,258,324,0,21,0,30],[185,169,178,184,232]⟩,
⟨[(0,1),(2,5),(3,3)],[210,345,464,258,391,128,7,53,30],[301,166,47,197,64,327,56,10,33],[210,345,464,258,391,0,7,21,30],[]⟩,
⟨[(0,1),(2,5),(3,3),(4,0)],[74,153,200,199,130,64,45,30],[181,102,55,56,77,143,18,33],[74,153,200,199,130,0,13,30],[53,49,38,52,112]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch19Passed : batch19.all RowData.check = true := by decide +kernel
private def batch20 : List RowData := [
⟨[(0,1),(1,3)],[724,784,321,448,899,128,13,57,30,19],[299,239,642,515,64,835,50,6,33,44],[724,784,321,448,899,0,13,25,30,19],[]⟩,
⟨[(0,1),(1,3),(2,2)],[340,400,249,196,391,4,13,30,19],[171,111,262,259,64,451,50,33,44],[340,400,217,196,391,0,13,30,19],[]⟩,
⟨[(0,3)],[1360,1536,704,832,1921,256,13,20,57,30,19],[687,449,1281,1153,64,1729,50,43,6,33,44],[1360,1536,704,832,1921,0,13,20,25,30,19],[]⟩,
⟨[(0,3),(5,1)],[736,168,768,322,448,899,25,51,60,37],[287,855,195,641,515,64,38,12,3,26],[736,168,768,322,448,899,25,51,60,37],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch20Passed : batch20.all RowData.check = true := by decide +kernel
private def batch21 : List RowData := [
⟨[(0,3),(5,4)],[864,316,514,194,322,899,25,40,51,37],[159,707,449,769,641,64,38,23,12,26],[864,316,514,194,322,899,25,40,51,37],[]⟩,
⟨[(0,3),(4,0)],[642,985,768,322,386,128,10,51,30,7],[381,38,195,641,577,835,53,12,33,56],[642,985,768,322,386,0,10,19,30,7],[]⟩,
⟨[(0,3),(3,1)],[720,472,768,322,899,128,11,51,30,21],[303,551,195,641,64,835,52,12,33,42],[720,472,768,322,899,0,11,19,30,21],[]⟩,
⟨[(0,3),(3,1),(4,0)],[324,212,467,384,134,64,39,30,13],[187,299,44,71,321,391,24,33,50],[324,212,467,384,134,0,7,30,13],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch21Passed : batch21.all RowData.check = true := by decide +kernel
private def batch22 : List RowData := [
⟨[(0,3),(1,1)],[720,788,322,448,899,128,13,57,30,19],[303,235,641,515,64,835,50,6,33,44],[720,788,322,448,899,0,13,25,30,19],[]⟩,
⟨[(0,4)],[1374,1025,193,321,1921,256,13,20,57,16,19],[673,960,1792,1664,64,1729,50,43,6,47,44],[1374,1025,193,321,1409,0,13,20,25,0,19],[]⟩,
⟨[(0,4),(5,1)],[764,168,513,67,193,899,25,51,32,37],[259,855,450,896,770,64,38,12,31,26],[764,168,513,67,193,643,25,51,0,37],[]⟩,
⟨[(0,4),(5,3)],[892,288,513,193,321,899,25,40,51,37],[131,735,450,770,642,64,38,23,12,26],[892,288,513,193,321,899,25,40,51,37],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch22Passed : batch22.all RowData.check = true := by decide +kernel
private def batch23 : List RowData := [
⟨[(0,4),(4,0)],[670,985,513,67,131,128,10,51,2,7],[353,38,450,896,832,835,53,12,61,56],[670,729,513,67,131,0,10,19,0,7],[]⟩,
⟨[(0,4),(3,5)],[350,341,3,193,899,256,11,24,51,16],[673,682,960,770,64,707,52,39,12,47],[350,341,3,193,387,0,11,24,19,0],[]⟩,
⟨[(0,4),(3,5),(5,1)],[250,233,176,3,69,391,19,39,32],[261,278,335,452,386,64,44,24,31],[250,233,176,3,69,135,19,39,0],[]⟩,
⟨[(0,4),(3,5),(5,3)],[378,361,288,3,193,391,19,48,39],[133,150,223,452,262,64,44,15,24],[378,361,288,3,193,391,19,48,39],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch23Passed : batch23.all RowData.check = true := by decide +kernel
private def batch24 : List RowData := [
⟨[(0,4),(3,5),(4,0)],[158,141,467,3,69,128,20,39,4],[353,370,44,452,386,327,43,24,59],[158,141,211,3,69,0,20,7,0],[306,354,440,312,408,488,360,456,432,480]⟩,
⟨[(0,4),(2,2)],[606,249,513,67,899,2,11,18,16,21],[417,774,450,896,64,961,52,45,47,42],[606,217,513,67,643,0,11,18,0,21],[]⟩,
⟨[(0,4),(2,2),(5,1)],[378,117,34,257,67,391,19,32,41],[133,394,477,198,388,64,44,31,22],[378,117,34,257,67,263,19,0,41],[]⟩,
⟨[(0,4),(2,2),(4,0)],[286,117,467,257,7,2,6,4,13],[225,394,44,198,448,453,57,59,50],[286,85,339,257,7,0,6,0,13],[170,418,248,184,232,496,432,480]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch24Passed : batch24.all RowData.check = true := by decide +kernel
private def batch25 : List RowData := [
⟨[(0,4),(2,5)],[350,213,3,321,899,256,11,18,57,16],[673,810,960,642,64,707,52,45,6,47],[350,213,3,321,387,0,11,18,25,0],[]⟩,
⟨[(0,4),(2,5),(5,3)],[378,233,288,3,321,391,19,34,53],[133,278,223,452,134,64,44,29,10],[378,233,288,3,321,391,19,34,53],[]⟩,
⟨[(0,4),(2,5),(4,0)],[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],[158,77,211,3,133,0,6,21,0],[306,418,376,312,344,488,360,424,456,368,480]⟩,
⟨[(0,4),(1,0)],[670,525,67,131,961,128,20,57,16,19],[353,498,896,832,2,835,43,6,47,44],[670,525,67,131,705,0,20,25,0,19],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch25Passed : batch25.all RowData.check = true := by decide +kernel
private def batch26 : List RowData := [
⟨[(0,4),(1,0),(5,1)],[378,281,104,7,67,453,53,32,35],[133,230,407,448,388,2,10,31,28],[378,281,104,7,67,325,53,0,35],[]⟩,
⟨[(0,4),(1,0),(5,3)],[442,281,160,67,131,453,40,53,35],[69,230,351,388,324,2,23,10,28],[442,281,160,67,131,453,40,53,35],[]⟩,
⟨[(0,4),(1,0),(3,5)],[158,13,147,67,453,128,24,53,16],[353,498,364,388,2,327,39,10,47],[158,13,147,67,197,0,24,21,0],[482,354,450,356,312,424,480]⟩,
⟨[(0,4),(1,0),(3,5),(5,1)],[118,21,99,112,11,205,45,32],[137,234,156,143,196,2,18,31],[118,21,99,112,11,77,45,0],[138]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch26Passed : batch26.all RowData.check = true := by decide +kernel
private def batch27 : List RowData := [
⟨[(0,4),(1,0),(3,5),(5,3)],[182,21,163,160,67,205,48,45],[73,234,92,95,140,2,15,18],[182,21,163,160,67,205,48,45],[]⟩,
⟨[(0,4),(1,0),(2,5)],[158,13,83,131,453,128,20,57,16],[353,498,428,324,2,327,43,6,47],[158,13,83,131,197,0,20,25,0],[482,354,450,420,360,480]⟩,
⟨[(0,4),(1,0),(2,5),(5,3)],[182,21,99,160,131,205,36,57],[73,234,156,95,76,2,27,6],[182,21,99,160,131,205,36,57],[]⟩,
⟨[(0,4),(1,2)],[606,569,193,67,899,2,13,20,16,19],[417,454,770,896,64,961,50,43,47,44],[606,537,193,67,643,0,13,20,0,19],[]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch27Passed : batch27.all RowData.check = true := by decide +kernel
private def batch28 : List RowData := [
⟨[(0,4),(1,2),(3,5)],[94,53,83,193,391,2,13,24,16],[417,458,428,262,64,453,50,39,47],[94,21,83,193,135,0,13,24,0],[298,482,418,450,420,312,480]⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem batch28Passed : batch28.all RowData.check = true := by decide +kernel
private def data := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++ batch20 ++ batch21 ++ batch22 ++ batch23 ++ batch24 ++ batch25 ++ batch26 ++ batch27 ++ batch28
private theorem allRows : data.all RowData.check = true := by
  simp only [data,List.all_append,batch0Passed,batch1Passed,batch2Passed,batch3Passed,batch4Passed,batch5Passed,batch6Passed,batch7Passed,batch8Passed,batch9Passed,batch10Passed,batch11Passed,batch12Passed,batch13Passed,batch14Passed,batch15Passed,batch16Passed,batch17Passed,batch18Passed,batch19Passed,batch20Passed,batch21Passed,batch22Passed,batch23Passed,batch24Passed,batch25Passed,batch26Passed,batch27Passed,batch28Passed,Bool.and_self]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem dataEnumerates : matchings = data.map RowData.matching := by decide +kernel
abbrev EndpointCase := Matching × Nat

def cases : List EndpointCase := [([(2,2),(3,1),(4,0)],113),([(2,2),(3,1),(4,0)],122),([(2,2),(3,1),(4,0)],114),([(2,2),(3,1),(4,0)],354),([(2,2),(3,1),(4,0)],120),([(2,2),(3,1),(4,0)],480),([(0,1),(2,2),(4,0)],121),([(0,1),(2,2),(4,0)],105),([(0,1),(2,2),(4,0)],106),([(0,1),(2,2),(4,0)],120),([(0,1),(2,2),(4,0)],368),([(0,1),(2,2),(4,0)],480),([(0,1),(2,5),(4,0)],185),([(0,1),(2,5),(4,0)],169),([(0,1),(2,5),(4,0)],178),([(0,1),(2,5),(4,0)],184),([(0,1),(2,5),(4,0)],232),([(0,1),(2,5),(3,3),(4,0)],53),([(0,1),(2,5),(3,3),(4,0)],49),([(0,1),(2,5),(3,3),(4,0)],38),([(0,1),(2,5),(3,3),(4,0)],52),([(0,1),(2,5),(3,3),(4,0)],112),([(0,4),(3,5),(4,0)],306),([(0,4),(3,5),(4,0)],354),([(0,4),(3,5),(4,0)],440),([(0,4),(3,5),(4,0)],312),([(0,4),(3,5),(4,0)],408),([(0,4),(3,5),(4,0)],488),([(0,4),(3,5),(4,0)],360),([(0,4),(3,5),(4,0)],456),([(0,4),(3,5),(4,0)],432),([(0,4),(3,5),(4,0)],480),([(0,4),(2,2),(4,0)],170),([(0,4),(2,2),(4,0)],418),([(0,4),(2,2),(4,0)],248),([(0,4),(2,2),(4,0)],184),([(0,4),(2,2),(4,0)],232),([(0,4),(2,2),(4,0)],496),([(0,4),(2,2),(4,0)],432),([(0,4),(2,2),(4,0)],480),([(0,4),(2,5),(4,0)],306),([(0,4),(2,5),(4,0)],418),([(0,4),(2,5),(4,0)],376),([(0,4),(2,5),(4,0)],312),([(0,4),(2,5),(4,0)],344),([(0,4),(2,5),(4,0)],488),([(0,4),(2,5),(4,0)],360),([(0,4),(2,5),(4,0)],424),([(0,4),(2,5),(4,0)],456),([(0,4),(2,5),(4,0)],368),([(0,4),(2,5),(4,0)],480),([(0,4),(1,0),(3,5)],482),([(0,4),(1,0),(3,5)],354),([(0,4),(1,0),(3,5)],450),([(0,4),(1,0),(3,5)],356),([(0,4),(1,0),(3,5)],312),([(0,4),(1,0),(3,5)],424),([(0,4),(1,0),(3,5)],480),([(0,4),(1,0),(3,5),(5,1)],138),([(0,4),(1,0),(2,5)],482),([(0,4),(1,0),(2,5)],354),([(0,4),(1,0),(2,5)],450),([(0,4),(1,0),(2,5)],420),([(0,4),(1,0),(2,5)],360),([(0,4),(1,0),(2,5)],480),([(0,4),(1,2),(3,5)],298),([(0,4),(1,2),(3,5)],482),([(0,4),(1,2),(3,5)],418),([(0,4),(1,2),(3,5)],450),([(0,4),(1,2),(3,5)],420),([(0,4),(1,2),(3,5)],312),([(0,4),(1,2),(3,5)],480)]
private theorem flatten : data.flatMap (fun r => r.passing.map fun v => (r.matching,v)) = cases := by decide +kernel

theorem coversAll {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
    (budget : S.excess ≤ 5) : (K.matching,K.numbered.unbranchMask) ∈ cases := by
  have h := K.matching_listed
  rw [dataEnumerates, List.mem_map] at h
  obtain ⟨r,hr,eqn⟩ := h
  have actual := K.forced_passing budget
  have checked := RowData.correct (List.all_eq_true.mp allRows r hr)
  have eqpass := congrArg (fun m => passingFast (forcedGraph m true) (forcedGraph m false) 5) eqn
  rw [← eqpass,checked] at actual
  rw [← flatten]
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,List.mem_map.mpr ?_⟩
  exact ⟨_,actual,by rw [eqn]⟩

end Target
end Board124213Screen

namespace Board124213ProducerOrders

abbrev Pair := Nat × Nat

inductive Closure (history : List Nat) : Nat → Prop where
  | zero : Closure history 0
  | prev {v} : v ∈ history → Closure history v
  | join {a b} : Closure history a → Closure history b → Closure history (a ||| b)
  | meet {a b} : Closure history a → Closure history b → Closure history (a &&& b)

theorem Closure.zeroAt {ws : List Nat} {w p : Nat} (g : Closure ws w)
    (empty : ∀ a ∈ ws, a.testBit p = false) : w.testBit p = false := by
  induction g with
  | zero => simp
  | prev mem => exact empty _ mem
  | join _ _ x y => simp [Nat.testBit_or,x,y]
  | meet _ _ x y => simp [Nat.testBit_and,x,y]

theorem Closure.monoAt {ws : List Nat} {w p n : Nat} (g : Closure ws w)
    (inc : ∀ a ∈ ws, a.testBit p = true → a.testBit n = true) :
    w.testBit p = true → w.testBit n = true := by
  induction g with
  | zero => simp
  | prev mem => exact inc _ mem
  | join _ _ x y => simp only [Nat.testBit_or,Bool.or_eq_true]; exact Or.imp x y
  | meet _ _ x y => simp only [Nat.testBit_and,Bool.and_eq_true]; exact And.imp x y

inductive Generated : List Pair → List Nat → Prop where
  | nil : Generated [] []
  | gate {old s a b u v} : Generated old s → Closure s u → Closure s v →
    Generated ((a,b)::old) (((a ||| u) &&& (b ||| v))::s)

def survey (p n : Nat) : List Pair → Bool × Bool
  | [] => (false,true)
  | (a,b)::more =>
    let (was,good) := survey p n more
    let possible := was || (a.testBit p && b.testBit p)
    let keeps := (!a.testBit p || a.testBit n) && (!b.testBit p || b.testBit n)
    (possible, good && (!possible || keeps))

theorem survey_sound {ss : List Pair} {words : List Nat} (g : Generated ss words) (p n : Nat) :
    ((survey p n ss).1 = false → ∀ w ∈ words, w.testBit p = false) ∧
    ((survey p n ss).2 = true → ∀ w ∈ words, w.testBit p = true → w.testBit n = true) := by
  induction g with
  | nil => simp
  | @gate old h a b u v g lu rv ih =>
    rcases e : survey p n old with ⟨was,good⟩
    simp only [e] at ih
    let z := (a ||| u) &&& (b ||| v)
    have zero (notWas : was = false) (no : (a.testBit p && b.testBit p) = false) :
        z.testBit p = false := by
      have x := lu.zeroAt (ih.1 notWas)
      have y := rv.zeroAt (ih.1 notWas)
      simpa [z,Nat.testBit_and,Nat.testBit_or,x,y] using no
    have mono (hg : good = true) (keepA : a.testBit p = true → a.testBit n = true)
        (keepB : b.testBit p = true → b.testBit n = true) :
        z.testBit p = true → z.testBit n = true := by
      have x := lu.monoAt (ih.2 hg)
      have y := rv.monoAt (ih.2 hg)
      simp only [z,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
      exact And.imp (Or.imp keepA x) (Or.imp keepB y)
    simp only [survey,e]
    constructor
    · intro impossible w hw
      have h0 : was = false ∧ (a.testBit p && b.testBit p) = false := by simpa using impossible
      rcases List.mem_cons.mp hw with rfl | rest
      · exact zero h0.1 h0.2
      · exact ih.1 h0.1 _ rest
    · intro ok w hw
      simp only [Bool.and_eq_true] at ok
      have good0 : good = true := ok.1
      rcases List.mem_cons.mp hw with rfl | rest
      · by_cases can : (was || (a.testBit p && b.testBit p)) = true
        · have keep := ok.2
          simp only [can,Bool.not_true,Bool.false_or,Bool.and_eq_true] at keep
          apply mono good0
          · cases aa : a.testBit p <;> simp_all
          · cases bb : b.testBit p <;> simp_all
        · have h0 : was = false ∧ (a.testBit p && b.testBit p) = false := by simpa using can
          intro on
          have off := zero h0.1 h0.2
          change z.testBit p = true at on
          rw [off] at on
          contradiction
      · exact ih.2 good0 _ rest

def tagCheck (rev : List Pair) (tag : Nat) : Bool :=
  let p := tag / 36
  let n := tag % 36
  Nat.testBit 5340740645 p && !Nat.testBit 5340740645 n && (survey p n rev).2

theorem tag_excludes {rev : List Pair} {tag : Nat} (checked : tagCheck rev tag = true)
    {ws : List Nat} (g : Generated rev ws) : ¬ Closure ws 5340740645 := by
  intro final
  simp only [tagCheck,Bool.and_eq_true,Bool.not_eq_true'] at checked
  obtain ⟨⟨pos,neg⟩,good⟩ := checked
  have inc := (survey_sound g (tag / 36) (tag % 36)).2 good
  have yes := final.monoAt inc pos
  simp_all

end Board124213ProducerOrders

namespace Board124213ProducerWires
open SparseFoundation.Group4.Fanout
open Board124213Screen.Target Board124213ProducerOrders Finset

def bits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => bits f n ||| (if f n then 2^n else 0)

theorem bits_test (f : Nat → Bool) (n i : Nat) :
    (bits f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,Nat.testBit_or,ih]
    rcases Nat.lt_trichotomy i n with h | h | h
    · have h1 : i < n+1 := by omega
      have h2 : n ≠ i := by omega
      cases f n <;> simp [h,h1,h2]
    · subst i
      cases f n <;> simp
    · have h1 : ¬ i < n+1 := by omega
      have h0 : ¬ i < n := by omega
      have h2 : n ≠ i := by omega
      cases f n <;> simp [h1,h0,h2]

def packed (f : Fin 6 → Fin 6 → Bool) : Nat :=
  bits (fun k => f ⟨k / 6 % 6, Nat.mod_lt _ (by decide)⟩ ⟨k % 6,Nat.mod_lt _ (by decide)⟩) 36

theorem packed_or (f g : Fin 6 → Fin 6 → Bool) :
    packed (fun r c => f r c || g r c) = packed f ||| packed g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [packed,Nat.testBit_or,bits_test]
  cases decide (i < 36) <;> simp

theorem packed_and (f g : Fin 6 → Fin 6 → Bool) :
    packed (fun r c => f r c && g r c) = packed f &&& packed g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [packed,Nat.testBit_and,bits_test]
  cases decide (i < 36) <;> simp

theorem packed_zero : packed (fun _ _ => false) = 0 := by decide +kernel

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

def reading (w : Fin N) : Nat := packed (fun r c => D.value {K.row r,K.col c} w)
def raw (w : Fin N) : Nat := packed (fun r c => D.value {K.row r} w || D.value {K.col c} w)

theorem raw_reading (w : Fin N) : raw K w ||| reading K w = reading K w := by
  rw [raw,reading,←packed_or]
  congr 1
  funext r c
  have a : D.value {K.row r} w = true → D.value {K.row r,K.col c} w = true :=
    D.value_mono (by simp) w
  have b : D.value {K.col c} w = true → D.value {K.row r,K.col c} w = true :=
    D.value_mono (by simp) w
  cases h : D.value {K.row r} w <;> cases j : D.value {K.col c} w <;> simp_all

theorem raw_input {w : Fin N} (hw : w ∈ D.input) : raw K w = reading K w := by
  unfold raw reading
  congr 1
  funext r c
  simp [D.inputValue _ _ hw]

theorem output_raw : raw K S.output = 0 := by
  unfold raw
  convert packed_zero using 2
  funext r c
  simp [S.singletonFalse _ (K.wire_input _)]

theorem output_reading : reading K S.output = 5340740645 := by
  have eqn : (fun r c => D.value {K.row r,K.col c} S.output) =
      (fun r c => bitEdge r.val c.val) := by
    funext r c
    exact Bool.eq_iff_iff.mpr (K.table_agreement r c)
  rw [reading,eqn]
  decide +kernel

noncomputable def unoriented (w : Fin N) : Fin N × Fin N :=
  if h : w ∉ D.input then
    let ex := Finset.card_eq_two.mp (D.parentsCard w h)
    (ex.choose,ex.choose_spec.choose)
  else (w,w)

theorem unoriented_parents {w : Fin N} (hw : w ∉ D.input) :
    D.parents w = {(unoriented (D:=D) w).1,(unoriented (D:=D) w).2} := by
  simpa [unoriented,hw] using ((Finset.card_eq_two.mp (D.parentsCard w hw)).choose_spec.choose_spec).2

noncomputable def sides (w : Fin N) : Fin N × Fin N :=
  let p := unoriented (D:=D) w
  if raw K p.1 ≤ raw K p.2 then p else (p.2,p.1)

theorem sides_parents {w : Fin N} (hw : w ∉ D.input) :
    D.parents w = {(sides K w).1,(sides K w).2} := by
  by_cases h : raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
  · simpa [sides,h] using unoriented_parents (D:=D) hw
  · simpa [sides,h,Finset.pair_comm] using unoriented_parents (D:=D) hw

theorem sides_sorted (w : Fin N) : raw K (sides K w).1 ≤ raw K (sides K w).2 := by
  by_cases h : raw K (unoriented (D:=D) w).1 ≤ raw K (unoriented (D:=D) w).2
  · simpa [sides,h] using h
  · simpa [sides,h] using le_of_not_ge h

noncomputable def pairWord (w : Fin N) : Pair := (raw K (sides K w).1,raw K (sides K w).2)

private theorem op_value {w : Fin N} (hw : w ∉ D.input) (P : Finset (Fin N)) :
    D.value P w = if D.isOr w then D.value P (sides K w).1 || D.value P (sides K w).2
      else D.value P (sides K w).1 && D.value P (sides K w).2 := by
  rw [D.gateValue P w hw, sides_parents K hw]
  cases D.isOr w <;> simp

theorem reading_gate {w : Fin N} (hw : w ∉ D.input) :
    reading K w = if D.isOr w then reading K (sides K w).1 ||| reading K (sides K w).2
      else reading K (sides K w).1 &&& reading K (sides K w).2 := by
  cases form : D.isOr w
  · change reading K w = reading K _ &&& reading K _
    simp only [reading,←packed_and]
    apply congrArg packed
    funext r c
    simpa only [form,Bool.false_eq_true,ite_false] using op_value K hw {K.row r,K.col c}
  · change reading K w = reading K _ ||| reading K _
    simp only [reading,←packed_or]
    apply congrArg packed
    funext r c
    simpa only [form,ite_true] using op_value K hw {K.row r,K.col c}

theorem raw_or {w : Fin N} (hw : w ∉ D.input) (isOr : D.isOr w = true) :
    raw K w = raw K (sides K w).1 ||| raw K (sides K w).2 := by
  simp only [raw,←packed_or]
  congr 1
  funext r c
  simp only [op_value K hw,isOr,ite_true]
  ac_rfl

end Board124213ProducerWires

namespace Board124213Endpoints
open SparseFoundation.Group4.Fanout
open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem exactFanout (T : Finset (Fin N)) (spends : S.excess ≤ T.card)
    (branch : ∀ w ∈ T, 2 ≤ D.outdeg w) (w : Fin N) :
    D.outdeg w - 1 = if w ∈ T then 1 else 0 := by
  classical
  have fee (v : Fin N) : (if v ∈ T then 1 else 0) ≤ D.outdeg v - 1 := by
    split_ifs with hv
    · have := branch v hv
      omega
    · omega
  apply Nat.le_antisymm _ (fee w)
  by_contra! greater
  have more := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin N)))
    (f := fun v => if v ∈ T then 1 else 0) (g := fun v => D.outdeg v - 1)
    (fun v _ => fee v) ⟨w, mem_univ w, greater⟩
  have total : (∑ v : Fin N, if v ∈ T then 1 else 0) = T.card := by simp
  rw [total] at more
  change T.card < S.excess at more
  omega

theorem excessSaturated (T : Finset (Fin N)) (spends : S.excess ≤ T.card)
    (branch : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (∀ w ∈ T, D.outdeg w = 2) ∧ (∀ w ∉ T, D.outdeg w ≤ 1) := by
  constructor
  · intro w hw
    have e := exactFanout S T spends branch w
    simp [hw] at e
    omega
  · intro w hw
    have e := exactFanout S T spends branch w
    simp [hw] at e
    omega

theorem joinsAndBoundary (T : Finset (Fin N)) (spends : S.excess ≤ T.card)
    (branch : ∀ w ∈ T, 2 ≤ D.outdeg w) {x : Fin N} (hx : x ∈ D.input)
    (J : Finset (Fin N)) (joins : ∀ w ∈ J, w ∈ (S.active x).erase x ∧
      2 ≤ (D.parents w ∩ S.active x).card) :
    (leaving D.parents (S.active x)).card + J.card ≤ 1 + (S.active x ∩ T).card := by
  classical
  let A := S.active x
  let L := leaving D.parents A
  have memL (v : Fin N) : v ∈ L ↔ v ∉ A ∧ ∃ q ∈ A, q ∈ D.parents v := by simp [L,leaving]
  have root : x ∈ A := by simp [A, OrderedCircuit.Sparse.active, D.inputValue _ _ hx]
  have tally := sum_le_sum (s := (univ : Finset (Fin N)))
    (f := fun v => (if v ∈ A.erase x then 1 else 0) + (if v ∈ J then 1 else 0) +
        (if v ∈ L then 1 else 0)) (g := fun v => (D.parents v ∩ A).card) (by
      intro v _
      by_cases hv : v ∈ A.erase x
      · have va := mem_of_mem_erase hv
        have notL : v ∉ L := fun h => ((memL v).mp h).1 va
        by_cases j : v ∈ J
        · simpa [hv,j,notL] using (joins v j).2
        · have pos := Finset.card_pos.mpr (S.active_parent hx v va (ne_of_mem_erase hv))
          simpa [hv,j,notL] using pos
      · have nj : v ∉ J := fun j => hv (joins v j).1
        by_cases lv : v ∈ L
        · obtain ⟨a,ha,hp⟩ := ((memL v).mp lv).2
          have pos : 0 < (D.parents v ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩
          simpa [hv,nj,lv] using pos
        · simp [hv,nj,lv])
  simp only [sum_add_distrib, sum_boole, filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
  rw [← sum_uses D.parents A] at tally
  change _ ≤ ∑ w ∈ A, D.outdeg w at tally
  have total : (∑ w ∈ A, D.outdeg w) ≤ A.card + (A ∩ T).card := by
    calc
      _ ≤ ∑ w ∈ A, (1 + (if w ∈ T then 1 else 0)) := by
        apply sum_le_sum
        intro w _
        have e := exactFanout S T spends branch w
        omega
      _ = _ := by simp [sum_add_distrib]
  have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
  change L.card + J.card ≤ 1 + (A ∩ T).card
  omega

theorem singletonHeredity {x y a h : Fin N} (trigger : D.value {y} (D.endWire x) = true)
    (parent : a ∈ D.parents h) (isAnd : D.isOr h = false)
    (active : D.value {x} a = true) : D.value {y} a = true := by
  classical
  by_cases path : D.orPath x a
  · rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,hb⟩
    · rwa [eq]
    · have hb' := D.unique_user hb.1 parent
      have impossible := hb.2
      rw [← hb', isAnd] at impossible
      contradiction
  · have sup : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
    have sup' : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
    have eq : D.value {x,y} (D.endWire x) = D.value {y} (D.endWire x) := by
      rw [D.value_mono sup' _ trigger, trigger]
    have same := D.stable_off_end (P := {x,y}) (Q := {y}) (D.end_spec x)
      (fun z _ ne => by simp [ne]) eq path
    exact same ▸ D.value_mono sup _ active

end Board124213Endpoints

namespace Board124213ProducerWires
open SparseFoundation.Group4.Fanout
open SparseFoundation.Group4.Finite
open Board124213Screen.Target Board124213Endpoints

def physical (m : Matching) (b : Nat) : Nat := packed (fun r c =>
  b.testBit (locate (classes m) r.val) || b.testBit (locate (classes m) (6+c.val)))

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem parent_class_value {h w : Fin N} (parent : w ∈ D.parents h) (isAnd : D.isOr h = false)
    (i : Fin 12) :
    D.value {K.wire i} w = D.value {K.numbered.classWire (K.classIndex i)} w := by
  apply Bool.eq_iff_iff.mpr
  have ends := K.classRaw_end i
  change D.endWire (K.numbered.classWire (K.classIndex i)) = D.endWire (K.wire i) at ends
  constructor
  · apply singletonHeredity (D:=D) (x:=K.wire i) (y:=K.numbered.classWire (K.classIndex i)) _ parent isAnd
    rw [←ends]
    exact S.own_end (K.numbered.classWire_raw _)
  · apply singletonHeredity (D:=D) (x:=K.numbered.classWire (K.classIndex i)) (y:=K.wire i) _ parent isAnd
    rw [ends]
    exact S.own_end (K.wire_input i)

theorem raw_of_mask {h w : Fin N} (parent : w ∈ D.parents h) (isAnd : D.isOr h = false)
    (b : Nat) (spec : ∀ v : K.Class, b.testBit v.val = D.value {K.numbered.classWire v} w) :
    raw K w = physical K.matching b := by
  unfold raw physical
  apply congrArg packed
  funext r c
  have x := (parent_class_value K parent isAnd (Fin.castAdd 6 r)).trans (spec (K.classIndex (Fin.castAdd 6 r))).symm
  have y := (parent_class_value K parent isAnd (Fin.natAdd 6 c)).trans (spec (K.classIndex (Fin.natAdd 6 c))).symm
  exact congrArg₂ (· || ·) x y

end Board124213ProducerWires

namespace Board124213ProducerOrders
inductive Shape where
  | zero | left | right | both | either
  deriving DecidableEq
def Shape.word (a b : Nat) : Shape → Nat
  | .zero => 0
  | .left => a
  | .right => b
  | .both => a &&& b
  | .either => a ||| b
def combine : Bool → Shape → Shape → Shape
  | false, .zero, .zero => .zero
  | false, .zero, .left => .zero
  | false, .zero, .right => .zero
  | false, .zero, .both => .zero
  | false, .zero, .either => .zero
  | false, .left, .zero => .zero
  | false, .left, .left => .left
  | false, .left, .right => .both
  | false, .left, .both => .both
  | false, .left, .either => .left
  | false, .right, .zero => .zero
  | false, .right, .left => .both
  | false, .right, .right => .right
  | false, .right, .both => .both
  | false, .right, .either => .right
  | false, .both, .zero => .zero
  | false, .both, .left => .both
  | false, .both, .right => .both
  | false, .both, .both => .both
  | false, .both, .either => .both
  | false, .either, .zero => .zero
  | false, .either, .left => .left
  | false, .either, .right => .right
  | false, .either, .both => .both
  | false, .either, .either => .either
  | true, .zero, .zero => .zero
  | true, .zero, .left => .left
  | true, .zero, .right => .right
  | true, .zero, .both => .both
  | true, .zero, .either => .either
  | true, .left, .zero => .left
  | true, .left, .left => .left
  | true, .left, .right => .either
  | true, .left, .both => .left
  | true, .left, .either => .either
  | true, .right, .zero => .right
  | true, .right, .left => .either
  | true, .right, .right => .right
  | true, .right, .both => .right
  | true, .right, .either => .either
  | true, .both, .zero => .both
  | true, .both, .left => .left
  | true, .both, .right => .right
  | true, .both, .both => .both
  | true, .both, .either => .either
  | true, .either, .zero => .either
  | true, .either, .left => .either
  | true, .either, .right => .either
  | true, .either, .both => .either
  | true, .either, .either => .either

theorem combine_word (op : Bool) (a b : Nat) (x y : Shape) :
    (combine op x y).word a b = if op then x.word a b ||| y.word a b
      else x.word a b &&& y.word a b := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases op <;> cases x <;> cases y <;>
    simp only [combine,Shape.word,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true,Nat.zero_testBit]
  all_goals cases a.testBit i <;> cases b.testBit i <;> decide

private theorem asShape {ws : List Nat} {a b w : Nat} (raw : ∀ v ∈ ws, v = a ∨ v = b)
    (h : Closure ws w) : ∃ k : Shape, w = k.word a b := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | prev m => rcases raw _ m with rfl | rfl
              · exact ⟨.left,rfl⟩
              · exact ⟨.right,rfl⟩
  | join _ _ u v =>
    obtain ⟨x,rfl⟩ := u
    obtain ⟨y,rfl⟩ := v
    exact ⟨combine true x y,(combine_word true a b x y).symm⟩
  | meet _ _ u v =>
    obtain ⟨x,rfl⟩ := u
    obtain ⟨y,rfl⟩ := v
    exact ⟨combine false x y,(combine_word false a b x y).symm⟩

def small : List Nat → List Nat
  | [] => [0]
  | [a] => [0,a]
  | a::b::_ => [0,a,b,a &&& b,a ||| b]

theorem in_small {ws : List Nat} (len : ws.length ≤ 2) {w : Nat} (h : Closure ws w) :
    w ∈ small ws := by
  rcases ws with _ | ⟨a,_ | ⟨b,tail⟩⟩
  · obtain ⟨k,hk⟩ := asShape (a:=0) (b:=0) (by simp) h
    cases k <;> simpa [small,Shape.word] using hk
  · obtain ⟨k,hk⟩ := asShape (a:=a) (b:=a) (by simp) h
    cases k <;> simp_all [small,Shape.word]
  · have tl : tail = [] := by simpa using len
    subst tail
    obtain ⟨k,rfl⟩ := asShape (a:=a) (b:=b) (by simp) h
    cases k <;> simp [small,Shape.word]

def completions : List Pair → List (List Nat)
  | [] => [[]]
  | (a,b)::older => (completions older).flatMap fun ws =>
      (small ws).flatMap fun u => (small ws).map fun v => (((a ||| u) &&& (b ||| v))::ws)

theorem Generated.length_eq {rs : List Pair} {ws : List Nat} (g : Generated rs ws) :
    ws.length = rs.length := by induction g <;> simp_all

theorem Generated.in_completions {rs : List Pair} {ws : List Nat} (g : Generated rs ws)
    (len : rs.length ≤ 3) : ws ∈ completions rs := by
  induction g with
  | nil => simp [completions]
  | @gate old ws a b u v h hu hv ih =>
    have prev : old.length ≤ 2 := by simp only [List.length_cons] at len; omega
    have bound : ws.length ≤ 2 := h.length_eq ▸ prev
    apply List.mem_flatMap.mpr
    refine ⟨ws,ih (by omega),List.mem_flatMap.mpr ?_⟩
    exact ⟨u,in_small bound hu,List.mem_map.mpr ⟨v,in_small bound hv,rfl⟩⟩

def flatCheck (words : List Nat) (tag : Nat) : Bool :=
  let p := tag / 36
  let n := tag % 36
  Nat.testBit 5340740645 p && !Nat.testBit 5340740645 n &&
    words.all fun w => !w.testBit p || w.testBit n

theorem flat_excludes {ws : List Nat} {tag : Nat} (h : flatCheck ws tag = true) :
    ¬ Closure ws 5340740645 := by
  intro out
  simp only [flatCheck,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨yes,no⟩,all⟩ := h
  have inc := out.monoAt (p := tag/36) (n := tag % 36) (fun x hx on => by simpa [on] using all x hx) yes
  simp_all

end Board124213ProducerOrders

namespace Board124213ProducerOrders

inductive Cert where
  | single : Nat → Cert
  | multiple : List Nat → Cert

def paired {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => test a b && paired test as bs
  | _, _ => false

theorem paired_sound {α β : Type} {test : α → β → Bool} {xs : List α} {ys : List β}
    (yes : paired test xs ys = true) {a : α} (mem : a ∈ xs) : ∃ b, test a b = true := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons x xs ih =>
    cases ys with
    | nil => simp [paired] at yes
    | cons y ys =>
      simp only [paired,Bool.and_eq_true] at yes
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨y,yes.1⟩
      · exact ih yes.2 rest

def Cert.checkRev (rev : List Pair) : Cert → Bool
  | .single k => tagCheck rev k
  | .multiple tags => decide (rev.length ≤ 3) && paired flatCheck (completions rev) tags

theorem Cert.sound {rev : List Pair} {c : Cert} (yes : c.checkRev rev = true)
    {ws : List Nat} (g : Generated rev ws) : ¬ Closure ws 5340740645 := by
  cases c with
  | single k => exact tag_excludes yes g
  | multiple tags =>
    simp only [checkRev,Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨tag,ok⟩ := paired_sound yes.2 (g.in_completions yes.1)
    exact flat_excludes ok

structure FamRow where
  family : List Pair
  certs : List Cert

def FamRow.check (r : FamRow) : Bool :=
  paired (fun order c => c.checkRev order.reverse) r.family.permutations' r.certs

theorem FamRow.excludes {r : FamRow} (yes : r.check = true) {order : List Pair}
    (perm : order.Perm r.family) {ws : List Nat} (g : Generated order.reverse ws) : ¬ Closure ws 5340740645 := by
  obtain ⟨c,h⟩ := paired_sound yes (List.mem_permutations'.mpr perm)
  exact Cert.sound h g

end Board124213ProducerOrders

namespace Board124213ProducerOrders
private def cert3 (ord : List Pair) : Cert :=
  if ord == [(0,4363141380),(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)] then .single 367 else
  if ord == [(0,4363141380),(6427246533,19634136255),(23611138047,34913257504),(13089633036,68702965825)] then .single 367 else
  if ord == [(0,4363141380),(13089633036,68702965825),(6427246533,19634136255),(23611138047,34913257504)] then .single 7 else
  if ord == [(0,4363141380),(13089633036,68702965825),(23611138047,34913257504),(6427246533,19634136255)] then .single 7 else
  if ord == [(0,4363141380),(23611138047,34913257504),(6427246533,19634136255),(13089633036,68702965825)] then .single 367 else
  if ord == [(0,4363141380),(23611138047,34913257504),(13089633036,68702965825),(6427246533,19634136255)] then .single 7 else
  if ord == [(6427246533,19634136255),(0,4363141380),(13089633036,68702965825),(23611138047,34913257504)] then .single 367 else
  if ord == [(6427246533,19634136255),(0,4363141380),(23611138047,34913257504),(13089633036,68702965825)] then .single 367 else
  if ord == [(6427246533,19634136255),(13089633036,68702965825),(0,4363141380),(23611138047,34913257504)] then .single 367 else
  if ord == [(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504),(0,4363141380)] then .single 367 else
  if ord == [(6427246533,19634136255),(23611138047,34913257504),(0,4363141380),(13089633036,68702965825)] then .single 367 else
  if ord == [(6427246533,19634136255),(23611138047,34913257504),(13089633036,68702965825),(0,4363141380)] then .single 367 else
  if ord == [(13089633036,68702965825),(0,4363141380),(6427246533,19634136255),(23611138047,34913257504)] then .single 7 else
  if ord == [(13089633036,68702965825),(0,4363141380),(23611138047,34913257504),(6427246533,19634136255)] then .single 7 else
  if ord == [(13089633036,68702965825),(6427246533,19634136255),(0,4363141380),(23611138047,34913257504)] then .single 7 else
  if ord == [(13089633036,68702965825),(6427246533,19634136255),(23611138047,34913257504),(0,4363141380)] then .single 7 else
  if ord == [(13089633036,68702965825),(23611138047,34913257504),(0,4363141380),(6427246533,19634136255)] then .single 7 else
  if ord == [(13089633036,68702965825),(23611138047,34913257504),(6427246533,19634136255),(0,4363141380)] then .single 7 else
  if ord == [(23611138047,34913257504),(0,4363141380),(6427246533,19634136255),(13089633036,68702965825)] then .single 367 else
  if ord == [(23611138047,34913257504),(0,4363141380),(13089633036,68702965825),(6427246533,19634136255)] then .single 7 else
  if ord == [(23611138047,34913257504),(6427246533,19634136255),(0,4363141380),(13089633036,68702965825)] then .single 367 else
  if ord == [(23611138047,34913257504),(6427246533,19634136255),(13089633036,68702965825),(0,4363141380)] then .single 367 else
  if ord == [(23611138047,34913257504),(13089633036,68702965825),(0,4363141380),(6427246533,19634136255)] then .single 7 else
  .single 7
private def cert4 (ord : List Pair) : Cert :=
  if ord == [(2130972737,13089633036),(4363141380,67645734912),(6427246533,19634136255),(23611138047,34913257504)] then .single 7 else
  if ord == [(2130972737,13089633036),(4363141380,67645734912),(23611138047,34913257504),(6427246533,19634136255)] then .single 7 else
  if ord == [(2130972737,13089633036),(6427246533,19634136255),(4363141380,67645734912),(23611138047,34913257504)] then .single 7 else
  if ord == [(2130972737,13089633036),(6427246533,19634136255),(23611138047,34913257504),(4363141380,67645734912)] then .single 7 else
  if ord == [(2130972737,13089633036),(23611138047,34913257504),(4363141380,67645734912),(6427246533,19634136255)] then .single 7 else
  if ord == [(2130972737,13089633036),(23611138047,34913257504),(6427246533,19634136255),(4363141380,67645734912)] then .single 7 else
  if ord == [(4363141380,67645734912),(2130972737,13089633036),(6427246533,19634136255),(23611138047,34913257504)] then .single 7 else
  if ord == [(4363141380,67645734912),(2130972737,13089633036),(23611138047,34913257504),(6427246533,19634136255)] then .single 7 else
  if ord == [(4363141380,67645734912),(6427246533,19634136255),(2130972737,13089633036),(23611138047,34913257504)] then .single 367 else
  if ord == [(4363141380,67645734912),(6427246533,19634136255),(23611138047,34913257504),(2130972737,13089633036)] then .single 367 else
  if ord == [(4363141380,67645734912),(23611138047,34913257504),(2130972737,13089633036),(6427246533,19634136255)] then .single 7 else
  if ord == [(4363141380,67645734912),(23611138047,34913257504),(6427246533,19634136255),(2130972737,13089633036)] then .single 367 else
  if ord == [(6427246533,19634136255),(2130972737,13089633036),(4363141380,67645734912),(23611138047,34913257504)] then .single 367 else
  if ord == [(6427246533,19634136255),(2130972737,13089633036),(23611138047,34913257504),(4363141380,67645734912)] then .single 367 else
  if ord == [(6427246533,19634136255),(4363141380,67645734912),(2130972737,13089633036),(23611138047,34913257504)] then .single 367 else
  if ord == [(6427246533,19634136255),(4363141380,67645734912),(23611138047,34913257504),(2130972737,13089633036)] then .single 367 else
  if ord == [(6427246533,19634136255),(23611138047,34913257504),(2130972737,13089633036),(4363141380,67645734912)] then .single 367 else
  if ord == [(6427246533,19634136255),(23611138047,34913257504),(4363141380,67645734912),(2130972737,13089633036)] then .single 367 else
  if ord == [(23611138047,34913257504),(2130972737,13089633036),(4363141380,67645734912),(6427246533,19634136255)] then .single 7 else
  if ord == [(23611138047,34913257504),(2130972737,13089633036),(6427246533,19634136255),(4363141380,67645734912)] then .single 7 else
  if ord == [(23611138047,34913257504),(4363141380,67645734912),(2130972737,13089633036),(6427246533,19634136255)] then .single 7 else
  if ord == [(23611138047,34913257504),(4363141380,67645734912),(6427246533,19634136255),(2130972737,13089633036)] then .single 367 else
  if ord == [(23611138047,34913257504),(6427246533,19634136255),(2130972737,13089633036),(4363141380,67645734912)] then .single 367 else
  .single 367
private def cert5 (ord : List Pair) : Cert :=
  if ord == [(4363141380,4363141380),(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)] then .single 367 else
  if ord == [(4363141380,4363141380),(6427246533,19634136255),(23611138047,34913257504),(13089633036,68702965825)] then .single 367 else
  if ord == [(4363141380,4363141380),(13089633036,68702965825),(6427246533,19634136255),(23611138047,34913257504)] then .single 7 else
  if ord == [(4363141380,4363141380),(13089633036,68702965825),(23611138047,34913257504),(6427246533,19634136255)] then .single 7 else
  if ord == [(4363141380,4363141380),(23611138047,34913257504),(6427246533,19634136255),(13089633036,68702965825)] then .single 367 else
  if ord == [(4363141380,4363141380),(23611138047,34913257504),(13089633036,68702965825),(6427246533,19634136255)] then .single 7 else
  if ord == [(6427246533,19634136255),(4363141380,4363141380),(13089633036,68702965825),(23611138047,34913257504)] then .single 367 else
  if ord == [(6427246533,19634136255),(4363141380,4363141380),(23611138047,34913257504),(13089633036,68702965825)] then .single 367 else
  if ord == [(6427246533,19634136255),(13089633036,68702965825),(4363141380,4363141380),(23611138047,34913257504)] then .single 367 else
  if ord == [(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504),(4363141380,4363141380)] then .single 367 else
  if ord == [(6427246533,19634136255),(23611138047,34913257504),(4363141380,4363141380),(13089633036,68702965825)] then .single 367 else
  if ord == [(6427246533,19634136255),(23611138047,34913257504),(13089633036,68702965825),(4363141380,4363141380)] then .single 367 else
  if ord == [(13089633036,68702965825),(4363141380,4363141380),(6427246533,19634136255),(23611138047,34913257504)] then .single 7 else
  if ord == [(13089633036,68702965825),(4363141380,4363141380),(23611138047,34913257504),(6427246533,19634136255)] then .single 7 else
  if ord == [(13089633036,68702965825),(6427246533,19634136255),(4363141380,4363141380),(23611138047,34913257504)] then .single 7 else
  if ord == [(13089633036,68702965825),(6427246533,19634136255),(23611138047,34913257504),(4363141380,4363141380)] then .single 7 else
  if ord == [(13089633036,68702965825),(23611138047,34913257504),(4363141380,4363141380),(6427246533,19634136255)] then .single 7 else
  if ord == [(13089633036,68702965825),(23611138047,34913257504),(6427246533,19634136255),(4363141380,4363141380)] then .single 7 else
  if ord == [(23611138047,34913257504),(4363141380,4363141380),(6427246533,19634136255),(13089633036,68702965825)] then .single 367 else
  if ord == [(23611138047,34913257504),(4363141380,4363141380),(13089633036,68702965825),(6427246533,19634136255)] then .single 7 else
  if ord == [(23611138047,34913257504),(6427246533,19634136255),(4363141380,4363141380),(13089633036,68702965825)] then .single 367 else
  if ord == [(23611138047,34913257504),(6427246533,19634136255),(13089633036,68702965825),(4363141380,4363141380)] then .single 367 else
  if ord == [(23611138047,34913257504),(13089633036,68702965825),(4363141380,4363141380),(6427246533,19634136255)] then .single 7 else
  .single 7
private def cert6 (ord : List Pair) : Cert :=
  if ord == [(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)] then .single 367 else
  if ord == [(6427246533,19634136255),(23611138047,34913257504),(13089633036,68702965825)] then .single 367 else
  if ord == [(13089633036,68702965825),(6427246533,19634136255),(23611138047,34913257504)] then .single 7 else
  if ord == [(13089633036,68702965825),(23611138047,34913257504),(6427246533,19634136255)] then .single 7 else
  if ord == [(23611138047,34913257504),(6427246533,19634136255),(13089633036,68702965825)] then .single 367 else
  .single 7
private def cert7 (ord : List Pair) : Cert :=
  if ord == [(2130976705,63266860735),(4363383044,21463119103),(21815706943,68199254048)] then .single 214 else
  if ord == [(2130976705,63266860735),(21815706943,68199254048),(4363383044,21463119103)] then .single 214 else
  if ord == [(4363383044,21463119103),(2130976705,63266860735),(21815706943,68199254048)] then .single 214 else
  if ord == [(4363383044,21463119103),(21815706943,68199254048),(2130976705,63266860735)] then .single 7 else
  if ord == [(21815706943,68199254048),(2130976705,63266860735),(4363383044,21463119103)] then .single 7 else
  .single 7
private def cert8 (ord : List Pair) : Cert :=
  if ord == [(2130976705,63266860735),(4363383044,68707759359),(21815706943,34913257504)] then .single 907 else
  if ord == [(2130976705,63266860735),(21815706943,34913257504),(4363383044,68707759359)] then .single 907 else
  if ord == [(4363383044,68707759359),(2130976705,63266860735),(21815706943,34913257504)] then .single 907 else
  if ord == [(4363383044,68707759359),(21815706943,34913257504),(2130976705,63266860735)] then .single 7 else
  if ord == [(21815706943,34913257504),(2130976705,63266860735),(4363383044,68707759359)] then .single 7 else
  .single 7
private def cert9 (ord : List Pair) : Cert :=
  if ord == [(4363383044,68707759359),(6427008965,63266860735),(17452565567,34913257504)] then .single 907 else
  if ord == [(4363383044,68707759359),(17452565567,34913257504),(6427008965,63266860735)] then .single 7 else
  if ord == [(6427008965,63266860735),(4363383044,68707759359),(17452565567,34913257504)] then .single 907 else
  if ord == [(6427008965,63266860735),(17452565567,34913257504),(4363383044,68707759359)] then .single 907 else
  if ord == [(17452565567,34913257504),(4363383044,68707759359),(6427008965,63266860735)] then .single 7 else
  .single 7
private def cert10 (ord : List Pair) : Cert :=
  if ord == [(258048,21463119103),(2130976705,63266860735),(4363141380,68719426815),(17452565567,34913257504)] then .single 907 else
  if ord == [(258048,21463119103),(2130976705,63266860735),(17452565567,34913257504),(4363141380,68719426815)] then .single 907 else
  if ord == [(258048,21463119103),(4363141380,68719426815),(2130976705,63266860735),(17452565567,34913257504)] then .single 907 else
  if ord == [(258048,21463119103),(4363141380,68719426815),(17452565567,34913257504),(2130976705,63266860735)] then .single 7 else
  if ord == [(258048,21463119103),(17452565567,34913257504),(2130976705,63266860735),(4363141380,68719426815)] then .single 7 else
  if ord == [(258048,21463119103),(17452565567,34913257504),(4363141380,68719426815),(2130976705,63266860735)] then .single 7 else
  if ord == [(2130976705,63266860735),(258048,21463119103),(4363141380,68719426815),(17452565567,34913257504)] then .single 907 else
  if ord == [(2130976705,63266860735),(258048,21463119103),(17452565567,34913257504),(4363141380,68719426815)] then .single 907 else
  if ord == [(2130976705,63266860735),(4363141380,68719426815),(258048,21463119103),(17452565567,34913257504)] then .single 907 else
  if ord == [(2130976705,63266860735),(4363141380,68719426815),(17452565567,34913257504),(258048,21463119103)] then .single 907 else
  if ord == [(2130976705,63266860735),(17452565567,34913257504),(258048,21463119103),(4363141380,68719426815)] then .single 907 else
  if ord == [(2130976705,63266860735),(17452565567,34913257504),(4363141380,68719426815),(258048,21463119103)] then .single 907 else
  if ord == [(4363141380,68719426815),(258048,21463119103),(2130976705,63266860735),(17452565567,34913257504)] then .single 907 else
  if ord == [(4363141380,68719426815),(258048,21463119103),(17452565567,34913257504),(2130976705,63266860735)] then .single 7 else
  if ord == [(4363141380,68719426815),(2130976705,63266860735),(258048,21463119103),(17452565567,34913257504)] then .single 907 else
  if ord == [(4363141380,68719426815),(2130976705,63266860735),(17452565567,34913257504),(258048,21463119103)] then .single 907 else
  if ord == [(4363141380,68719426815),(17452565567,34913257504),(258048,21463119103),(2130976705,63266860735)] then .single 7 else
  if ord == [(4363141380,68719426815),(17452565567,34913257504),(2130976705,63266860735),(258048,21463119103)] then .single 7 else
  if ord == [(17452565567,34913257504),(258048,21463119103),(2130976705,63266860735),(4363141380,68719426815)] then .single 7 else
  if ord == [(17452565567,34913257504),(258048,21463119103),(4363141380,68719426815),(2130976705,63266860735)] then .single 7 else
  if ord == [(17452565567,34913257504),(2130976705,63266860735),(258048,21463119103),(4363141380,68719426815)] then .single 7 else
  if ord == [(17452565567,34913257504),(2130976705,63266860735),(4363141380,68719426815),(258048,21463119103)] then .single 7 else
  if ord == [(17452565567,34913257504),(4363141380,68719426815),(258048,21463119103),(2130976705,63266860735)] then .single 7 else
  .single 7
private def cert12 (ord : List Pair) : Cert :=
  if ord == [(0,16515072),(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)] then .single 907 else
  if ord == [(0,16515072),(2130976705,63266860735),(17452565567,34913257504),(4363383044,68719293695)] then .single 907 else
  if ord == [(0,16515072),(4363383044,68719293695),(2130976705,63266860735),(17452565567,34913257504)] then .single 907 else
  if ord == [(0,16515072),(4363383044,68719293695),(17452565567,34913257504),(2130976705,63266860735)] then .single 7 else
  if ord == [(0,16515072),(17452565567,34913257504),(2130976705,63266860735),(4363383044,68719293695)] then .single 7 else
  if ord == [(0,16515072),(17452565567,34913257504),(4363383044,68719293695),(2130976705,63266860735)] then .single 7 else
  if ord == [(2130976705,63266860735),(0,16515072),(4363383044,68719293695),(17452565567,34913257504)] then .single 907 else
  if ord == [(2130976705,63266860735),(0,16515072),(17452565567,34913257504),(4363383044,68719293695)] then .single 907 else
  if ord == [(2130976705,63266860735),(4363383044,68719293695),(0,16515072),(17452565567,34913257504)] then .single 907 else
  if ord == [(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504),(0,16515072)] then .single 907 else
  if ord == [(2130976705,63266860735),(17452565567,34913257504),(0,16515072),(4363383044,68719293695)] then .single 907 else
  if ord == [(2130976705,63266860735),(17452565567,34913257504),(4363383044,68719293695),(0,16515072)] then .single 907 else
  if ord == [(4363383044,68719293695),(0,16515072),(2130976705,63266860735),(17452565567,34913257504)] then .single 907 else
  if ord == [(4363383044,68719293695),(0,16515072),(17452565567,34913257504),(2130976705,63266860735)] then .single 7 else
  if ord == [(4363383044,68719293695),(2130976705,63266860735),(0,16515072),(17452565567,34913257504)] then .single 907 else
  if ord == [(4363383044,68719293695),(2130976705,63266860735),(17452565567,34913257504),(0,16515072)] then .single 907 else
  if ord == [(4363383044,68719293695),(17452565567,34913257504),(0,16515072),(2130976705,63266860735)] then .single 7 else
  if ord == [(4363383044,68719293695),(17452565567,34913257504),(2130976705,63266860735),(0,16515072)] then .single 7 else
  if ord == [(17452565567,34913257504),(0,16515072),(2130976705,63266860735),(4363383044,68719293695)] then .single 7 else
  if ord == [(17452565567,34913257504),(0,16515072),(4363383044,68719293695),(2130976705,63266860735)] then .single 7 else
  if ord == [(17452565567,34913257504),(2130976705,63266860735),(0,16515072),(4363383044,68719293695)] then .single 7 else
  if ord == [(17452565567,34913257504),(2130976705,63266860735),(4363383044,68719293695),(0,16515072)] then .single 7 else
  if ord == [(17452565567,34913257504),(4363383044,68719293695),(0,16515072),(2130976705,63266860735)] then .single 7 else
  .single 7
private def cert13 (ord : List Pair) : Cert :=
  if ord == [(16515072,16515072),(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)] then .single 907 else
  if ord == [(16515072,16515072),(2130976705,63266860735),(17452565567,34913257504),(4363383044,68719293695)] then .single 907 else
  if ord == [(16515072,16515072),(4363383044,68719293695),(2130976705,63266860735),(17452565567,34913257504)] then .single 907 else
  if ord == [(16515072,16515072),(4363383044,68719293695),(17452565567,34913257504),(2130976705,63266860735)] then .single 7 else
  if ord == [(16515072,16515072),(17452565567,34913257504),(2130976705,63266860735),(4363383044,68719293695)] then .single 7 else
  if ord == [(16515072,16515072),(17452565567,34913257504),(4363383044,68719293695),(2130976705,63266860735)] then .single 7 else
  if ord == [(2130976705,63266860735),(16515072,16515072),(4363383044,68719293695),(17452565567,34913257504)] then .single 907 else
  if ord == [(2130976705,63266860735),(16515072,16515072),(17452565567,34913257504),(4363383044,68719293695)] then .single 907 else
  if ord == [(2130976705,63266860735),(4363383044,68719293695),(16515072,16515072),(17452565567,34913257504)] then .single 907 else
  if ord == [(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504),(16515072,16515072)] then .single 907 else
  if ord == [(2130976705,63266860735),(17452565567,34913257504),(16515072,16515072),(4363383044,68719293695)] then .single 907 else
  if ord == [(2130976705,63266860735),(17452565567,34913257504),(4363383044,68719293695),(16515072,16515072)] then .single 907 else
  if ord == [(4363383044,68719293695),(16515072,16515072),(2130976705,63266860735),(17452565567,34913257504)] then .single 907 else
  if ord == [(4363383044,68719293695),(16515072,16515072),(17452565567,34913257504),(2130976705,63266860735)] then .single 7 else
  if ord == [(4363383044,68719293695),(2130976705,63266860735),(16515072,16515072),(17452565567,34913257504)] then .single 907 else
  if ord == [(4363383044,68719293695),(2130976705,63266860735),(17452565567,34913257504),(16515072,16515072)] then .single 907 else
  if ord == [(4363383044,68719293695),(17452565567,34913257504),(16515072,16515072),(2130976705,63266860735)] then .single 7 else
  if ord == [(4363383044,68719293695),(17452565567,34913257504),(2130976705,63266860735),(16515072,16515072)] then .single 7 else
  if ord == [(17452565567,34913257504),(16515072,16515072),(2130976705,63266860735),(4363383044,68719293695)] then .single 7 else
  if ord == [(17452565567,34913257504),(16515072,16515072),(4363383044,68719293695),(2130976705,63266860735)] then .single 7 else
  if ord == [(17452565567,34913257504),(2130976705,63266860735),(16515072,16515072),(4363383044,68719293695)] then .single 7 else
  if ord == [(17452565567,34913257504),(2130976705,63266860735),(4363383044,68719293695),(16515072,16515072)] then .single 7 else
  if ord == [(17452565567,34913257504),(4363383044,68719293695),(16515072,16515072),(2130976705,63266860735)] then .single 7 else
  .single 7
private def cert14 (ord : List Pair) : Cert :=
  if ord == [(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)] then .single 907 else
  if ord == [(2130976705,63266860735),(17452565567,34913257504),(4363383044,68719293695)] then .single 907 else
  if ord == [(4363383044,68719293695),(2130976705,63266860735),(17452565567,34913257504)] then .single 907 else
  if ord == [(4363383044,68719293695),(17452565567,34913257504),(2130976705,63266860735)] then .single 7 else
  if ord == [(17452565567,34913257504),(2130976705,63266860735),(4363383044,68719293695)] then .single 7 else
  .single 7
private def cert18 (ord : List Pair) : Cert :=
  if ord == [(6427246533,19634136255),(13089633036,68719218753),(19315105791,34913257504)] then .single 367 else
  if ord == [(6427246533,19634136255),(19315105791,34913257504),(13089633036,68719218753)] then .single 367 else
  if ord == [(13089633036,68719218753),(6427246533,19634136255),(19315105791,34913257504)] then .single 7 else
  if ord == [(13089633036,68719218753),(19315105791,34913257504),(6427246533,19634136255)] then .single 7 else
  if ord == [(19315105791,34913257504),(6427246533,19634136255),(13089633036,68719218753)] then .single 367 else
  .single 7
private def cert19 (ord : List Pair) : Cert :=
  if ord == [(6427246533,19645932735),(13089633036,68702965825),(19315105791,34913257504)] then .single 367 else
  if ord == [(6427246533,19645932735),(19315105791,34913257504),(13089633036,68702965825)] then .single 367 else
  if ord == [(13089633036,68702965825),(6427246533,19645932735),(19315105791,34913257504)] then .single 7 else
  if ord == [(13089633036,68702965825),(19315105791,34913257504),(6427246533,19645932735)] then .single 7 else
  if ord == [(19315105791,34913257504),(6427246533,19645932735),(13089633036,68702965825)] then .single 367 else
  .single 7
private def cert21 (ord : List Pair) : Cert :=
  if ord == [(2130976705,61085843007),(4363141380,68719414335),(19634136255,35433478176)] then .single 199 else
  if ord == [(2130976705,61085843007),(19634136255,35433478176),(4363141380,68719414335)] then .single 199 else
  if ord == [(4363141380,68719414335),(2130976705,61085843007),(19634136255,35433478176)] then .single 199 else
  if ord == [(4363141380,68719414335),(19634136255,35433478176),(2130976705,61085843007)] then .single 9 else
  if ord == [(19634136255,35433478176),(2130976705,61085843007),(4363141380,68719414335)] then .single 199 else
  .single 9
private def cert22 (ord : List Pair) : Cert :=
  if ord == [(2130976705,61085843007),(4363141380,68719281215),(19634136255,35433478176)] then .single 199 else
  if ord == [(2130976705,61085843007),(19634136255,35433478176),(4363141380,68719281215)] then .single 199 else
  if ord == [(4363141380,68719281215),(2130976705,61085843007),(19634136255,35433478176)] then .single 199 else
  if ord == [(4363141380,68719281215),(19634136255,35433478176),(2130976705,61085843007)] then .single 9 else
  if ord == [(19634136255,35433478176),(2130976705,61085843007),(4363141380,68719281215)] then .single 199 else
  .single 9
private def familyBatch0 : List FamRow := [
⟨[(2130976705,28360419007),(4363383044,68707759359),(23611138047,34913257504)],([(2130976705,28360419007),(4363383044,68707759359),(23611138047,34913257504)] : List Pair).permutations'.map (fun _ => .single 7)⟩,
⟨[(4363383044,68707759359),(6427008965,28360419007),(23611138047,34913257504)],([(4363383044,68707759359),(6427008965,28360419007),(23611138047,34913257504)] : List Pair).permutations'.map (fun _ => .single 7)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch0Passed : familyBatch0.all FamRow.check = true := by decide +kernel
private def familyBatch1 : List FamRow := [
⟨[(4363383044,68707759359),(6427008965,32723560383),(23611138047,34913257504)],([(4363383044,68707759359),(6427008965,32723560383),(23611138047,34913257504)] : List Pair).permutations'.map (fun _ => .single 7)⟩,
⟨[(0,4363141380),(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)],([(0,4363141380),(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)] : List Pair).permutations'.map cert3⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch1Passed : familyBatch1.all FamRow.check = true := by decide +kernel
private def familyBatch2 : List FamRow := [
⟨[(2130972737,13089633036),(4363141380,67645734912),(6427246533,19634136255),(23611138047,34913257504)],([(2130972737,13089633036),(4363141380,67645734912),(6427246533,19634136255),(23611138047,34913257504)] : List Pair).permutations'.map cert4⟩,
⟨[(4363141380,4363141380),(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)],([(4363141380,4363141380),(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)] : List Pair).permutations'.map cert5⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch2Passed : familyBatch2.all FamRow.check = true := by decide +kernel
private def familyBatch3 : List FamRow := [
⟨[(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)],([(6427246533,19634136255),(13089633036,68702965825),(23611138047,34913257504)] : List Pair).permutations'.map cert6⟩,
⟨[(2130976705,63266860735),(4363383044,21463119103),(21815706943,68199254048)],([(2130976705,63266860735),(4363383044,21463119103),(21815706943,68199254048)] : List Pair).permutations'.map cert7⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch3Passed : familyBatch3.all FamRow.check = true := by decide +kernel
private def familyBatch4 : List FamRow := [
⟨[(2130976705,63266860735),(4363383044,68707759359),(21815706943,34913257504)],([(2130976705,63266860735),(4363383044,68707759359),(21815706943,34913257504)] : List Pair).permutations'.map cert8⟩,
⟨[(4363383044,68707759359),(6427008965,63266860735),(17452565567,34913257504)],([(4363383044,68707759359),(6427008965,63266860735),(17452565567,34913257504)] : List Pair).permutations'.map cert9⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch4Passed : familyBatch4.all FamRow.check = true := by decide +kernel
private def familyBatch5 : List FamRow := [
⟨[(258048,21463119103),(2130976705,63266860735),(4363141380,68719426815),(17452565567,34913257504)],([(258048,21463119103),(2130976705,63266860735),(4363141380,68719426815),(17452565567,34913257504)] : List Pair).permutations'.map cert10⟩,
⟨[(2130976705,61085843007),(4363141380,68719418495),(19634136255,36507220065)],([(2130976705,61085843007),(4363141380,68719418495),(19634136255,36507220065)] : List Pair).permutations'.map (fun _ => .single 199)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch5Passed : familyBatch5.all FamRow.check = true := by decide +kernel
private def familyBatch6 : List FamRow := [
⟨[(0,16515072),(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)],([(0,16515072),(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)] : List Pair).permutations'.map cert12⟩,
⟨[(16515072,16515072),(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)],([(16515072,16515072),(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)] : List Pair).permutations'.map cert13⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch6Passed : familyBatch6.all FamRow.check = true := by decide +kernel
private def familyBatch7 : List FamRow := [
⟨[(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)],([(2130976705,63266860735),(4363383044,68719293695),(17452565567,34913257504)] : List Pair).permutations'.map cert14⟩,
⟨[(2130976705,28360419007),(4363383044,68719293695),(19315105791,34913257504)],([(2130976705,28360419007),(4363383044,68719293695),(19315105791,34913257504)] : List Pair).permutations'.map (fun _ => .single 7)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch7Passed : familyBatch7.all FamRow.check = true := by decide +kernel
private def familyBatch8 : List FamRow := [
⟨[(2130976705,28370118335),(4363383044,68719293695),(19315105791,34913257504)],([(2130976705,28370118335),(4363383044,68719293695),(19315105791,34913257504)] : List Pair).permutations'.map (fun _ => .single 7)⟩,
⟨[(2147229633,28370118335),(4363383044,68719293695),(19315105791,34913257504)],([(2147229633,28370118335),(4363383044,68719293695),(19315105791,34913257504)] : List Pair).permutations'.map (fun _ => .single 7)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch8Passed : familyBatch8.all FamRow.check = true := by decide +kernel
private def familyBatch9 : List FamRow := [
⟨[(6427246533,19634136255),(13089633036,68719218753),(19315105791,34913257504)],([(6427246533,19634136255),(13089633036,68719218753),(19315105791,34913257504)] : List Pair).permutations'.map cert18⟩,
⟨[(6427246533,19645932735),(13089633036,68702965825),(19315105791,34913257504)],([(6427246533,19645932735),(13089633036,68702965825),(19315105791,34913257504)] : List Pair).permutations'.map cert19⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch9Passed : familyBatch9.all FamRow.check = true := by decide +kernel
private def familyBatch10 : List FamRow := [
⟨[(2130976705,61085843007),(4363141380,68719285375),(19634136255,36507220065)],([(2130976705,61085843007),(4363141380,68719285375),(19634136255,36507220065)] : List Pair).permutations'.map (fun _ => .single 199)⟩,
⟨[(2130976705,61085843007),(4363141380,68719414335),(19634136255,35433478176)],([(2130976705,61085843007),(4363141380,68719414335),(19634136255,35433478176)] : List Pair).permutations'.map cert21⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch10Passed : familyBatch10.all FamRow.check = true := by decide +kernel
private def familyBatch11 : List FamRow := [
⟨[(2130976705,61085843007),(4363141380,68719281215),(19634136255,35433478176)],([(2130976705,61085843007),(4363141380,68719281215),(19634136255,35433478176)] : List Pair).permutations'.map cert22⟩,
⟨[(2130972737,61085843007),(4363145156,68719414335),(19634136255,35433478176)],([(2130972737,61085843007),(4363145156,68719414335),(19634136255,35433478176)] : List Pair).permutations'.map (fun _ => .single 199)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem familyBatch11Passed : familyBatch11.all FamRow.check = true := by decide +kernel
private def allRows := familyBatch0 ++ familyBatch1 ++ familyBatch2 ++ familyBatch3 ++ familyBatch4 ++ familyBatch5 ++ familyBatch6 ++ familyBatch7 ++ familyBatch8 ++ familyBatch9 ++ familyBatch10 ++ familyBatch11
private theorem checked : allRows.all FamRow.check = true := by
  simp only [allRows,List.all_append,familyBatch0Passed,familyBatch1Passed,familyBatch2Passed,familyBatch3Passed,familyBatch4Passed,familyBatch5Passed,familyBatch6Passed,familyBatch7Passed,familyBatch8Passed,familyBatch9Passed,familyBatch10Passed,familyBatch11Passed,Bool.and_self]
def closureFamilies : List (List Pair) := allRows.map FamRow.family
def families : List (List Pair) := Case26Resources.pairFamily :: closureFamilies
theorem excludes_family {family chronological : List Pair} (hf : family ∈ closureFamilies)
    (order : chronological.Perm family) {words : List Nat} (g : Generated chronological.reverse words) :
    ¬ Closure words 5340740645 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  exact FamRow.excludes (List.all_eq_true.mp checked r hr) order g
end Board124213ProducerOrders

namespace Board124213ProducerWires
open SparseFoundation.Group4.Fanout
open Board124213Screen.Target Board124213ProducerOrders Finset

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

noncomputable def producers : Finset (Fin N) :=
  univ.filter fun w => w ∉ D.input ∧ D.isOr w = false ∧
    (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0)

noncomputable def reverseWires : List (Fin N) := (producers K).sort (· ≥ ·)

noncomputable def chronological : List Pair := ((reverseWires K).map (pairWord K)).reverse

theorem sides_earlier {w : Fin N} (hw : w ∉ D.input) :
    (sides K w).1 < w ∧ (sides K w).2 < w := by
  constructor <;> apply D.earlier <;> rw [sides_parents K hw] <;> simp

theorem enriched (w : Fin N) (history : List (Fin N))
    (covers : ∀ i ∈ producers K, i ≤ w → i ∈ history) :
    ∃ x, Closure (history.map (reading K)) x ∧ reading K w = raw K w ||| x := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases input : w ∈ D.input
    · exact ⟨0,.zero,by simp [raw_input K input]⟩
    by_cases used : w ∈ producers K
    · exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl,rfl⟩),(raw_reading K w).symm⟩
    let a := (sides K w).1
    let b := (sides K w).2
    have ea : a < w := (sides_earlier K input).1
    have eb : b < w := (sides_earlier K input).2
    obtain ⟨x,cx,ax⟩ := ih a ea (fun i hi hle => covers i hi (hle.trans ea.le))
    obtain ⟨y,cy,byy⟩ := ih b eb (fun i hi hle => covers i hi (hle.trans eb.le))
    cases op : D.isOr w
    · have empty : raw K a = 0 ∧ raw K b = 0 := by
        simpa [producers,input,op,a,b] using used
      have val : reading K w = x &&& y := by
        rw [reading_gate K input]
        simp only [op,Bool.false_eq_true,ite_false]
        change reading K a &&& reading K b = _
        rw [ax,byy,empty.1,empty.2,Nat.zero_or,Nat.zero_or]
      refine ⟨_,.meet cx cy,?_⟩
      rw [←val]
      exact (raw_reading K w).symm
    · refine ⟨_,.join cx cy,?_⟩
      rw [reading_gate K input,raw_or K input op]
      simp only [op,ite_true]
      change reading K a ||| reading K b = (raw K a ||| raw K b) ||| (x ||| y)
      rw [ax,byy]
      ac_rfl

private theorem generated_aux (ws : List (Fin N))
    (all : ∀ w ∈ ws, w ∈ producers K) (sorted : ws.Pairwise (· > ·))
    (initial : ∀ w ∈ ws, ∀ j ∈ producers K, j < w → j ∈ ws) :
    Generated (ws.map (pairWord K)) (ws.map (reading K)) := by
  induction ws with
  | nil => exact .nil
  | cons w rest ih =>
    have known := all w (by simp)
    have spec : w ∉ D.input ∧ D.isOr w = false ∧
        (raw K (sides K w).1 ≠ 0 ∨ raw K (sides K w).2 ≠ 0) := by
      simpa [producers] using known
    obtain ⟨below,ord⟩ := List.pairwise_cons.mp sorted
    have earlier (j : Fin N) (hj : j ∈ producers K) (lt : j < w) : j ∈ rest := by
      rcases List.mem_cons.mp (initial w (by simp) j hj lt) with eq | mem
      · exact (lt.ne eq).elim
      · exact mem
    have prior := ih (fun v hv => all v (by simp [hv])) ord (fun v hv j hj hlt =>
      earlier j hj (hlt.trans (below v hv)))
    have left := (sides_earlier K spec.1).1
    have right := (sides_earlier K spec.1).2
    obtain ⟨x,cx,ax⟩ := enriched K (sides K w).1 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle left))
    obtain ⟨y,cy,byy⟩ := enriched K (sides K w).2 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle right))
    have value := reading_gate K spec.1
    simp only [spec.2.1,Bool.false_eq_true,ite_false,ax,byy] at value
    simp only [List.map_cons,pairWord,value]
    exact Generated.gate prior cx cy

theorem generated : Generated (chronological K).reverse ((reverseWires K).map (reading K)) := by
  rw [chronological,List.reverse_reverse]
  apply generated_aux
  · intro w hw
    simpa [reverseWires] using hw
  · exact (producers K).sortedGT_sort.pairwise
  · intro w hw j hj lt
    simpa [reverseWires] using hj

theorem final_in_closure : Closure ((reverseWires K).map (reading K)) 5340740645 := by
  obtain ⟨x,cx,eq⟩ := enriched K S.output (reverseWires K)
    (fun j hj _ => by simpa [reverseWires] using hj)
  rw [output_raw,output_reading,Nat.zero_or] at eq
  exact eq ▸ cx

theorem impossible (family : List Pair) (listed : family ∈ closureFamilies)
    (perm : (chronological K).Perm family) : False :=
  excludes_family listed perm (generated K) (final_in_closure K)

end Board124213ProducerWires

namespace Board124213Screen
open SparseFoundation
namespace Target

open Group4.Fanout OrderedCircuit
open Group4.Finite

def Extends {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)
    (g z : Graph) : Prop :=
  g.length = n ∧ z.length = n ∧
  (∀ i j, arc g i j = true → arc K.actualGraph i j = true) ∧
  (∀ i j, arc z i j = true → arc (complement K.actualGraph) i j = true)

section PartialGraph

variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} {K : Numbered S n}
variable {g z : Graph}

theorem Extends.on (fit : Extends K g z) (v w : Fin n) (hit : arc g v.val w.val = true) :
    K.classAdj v w :=
  (K.graph_bit v w).mp (fit.2.2.1 _ _ hit)

theorem Extends.off (fit : Extends K g z) (v w : Fin n) (hit : arc z v.val w.val = true) :
    ¬ K.classAdj v w :=
  (K.complement_graph_bit v w).mp (fit.2.2.2 _ _ hit)

theorem Extends.outside (fit : Extends K g z) (v : Fin n) (j : Nat) (hj : g.length ≤ j) :
    arc g v.val j = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have h := fit.2.2.1 _ _ hit
  have out := K.graph_off_scope v j (fit.1 ▸ hj)
  rw [show arc K.actualGraph v.val j = false from out] at h
  contradiction

theorem Extends.payment (fit : Extends K g z) {cap : Nat} (bound : S.excess ≤ cap) :
    pays g z K.unbranchMask cap = true :=
  pays_relax (fit.1.trans K.graph_length.symm) fit.2.2.1 fit.2.2.2 (K.actual_pays bound)

private theorem classExit_unique (K : Numbered S n) {v w r : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r)) (hvw : K.classAdj v w) (hvr : K.classAdj v r) :
    w = r := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_, rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end (K.classWire_raw v) (K.classWire_raw w)
    (K.classWire_raw r) hvw hvr vg wg rg

private theorem classExit_cross (K : Numbered S n) {v w a b : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) (hva : K.classAdj v a) (hwb : K.classAdj w b) :
    K.classAdj a b := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w) hvw vg wg
    (K.classWire_raw a) (K.classWire_raw b) hva hwb

def singleSpill (g z : Graph) (u : Nat) : Bool :=
  let us := members g.length u
  us.all fun a => us.all fun b =>
    !pairConflict g z a b &&
      (!arc g a b || us.all fun c => !arc g a c || c == b)

theorem Extends.spill (fit : Extends K g z) : singleSpill g z K.unbranchMask = true := by
  unfold singleSpill
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨ha, ua⟩ := members_mem.mp ha
  let A : Fin n := ⟨a,fit.1 ▸ ha⟩
  have AUn := (K.unbranch_mask_bit A).mp ua
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨hb, ub⟩ := members_mem.mp hb
  let B : Fin n := ⟨b,fit.1 ▸ hb⟩
  have BUn := (K.unbranch_mask_bit B).mp ub
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [Bool.not_eq_true']
    apply pairConflict_false (fit.outside B)
    intro hit i j hi hj hai hbj
    let I : Fin n := ⟨i,fit.1 ▸ hi⟩
    let J : Fin n := ⟨j,fit.1 ▸ hj⟩
    have cross := classExit_cross K AUn BUn (fit.on A B hit) (fit.on A I hai) (fit.on B J hbj)
    constructor
    · exact Bool.eq_false_iff.mpr fun off => fit.off I J off cross
    · intro same
      have eq : I = J := Fin.ext same
      exact K.not_class_loop J (eq ▸ cross)
  · by_cases hit : arc g a b = true
    · simp only [hit,Bool.not_true,Bool.false_or]
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨hc, uc⟩ := members_mem.mp hc
      let C : Fin n := ⟨c,fit.1 ▸ hc⟩
      have CUn := (K.unbranch_mask_bit C).mp uc
      by_cases other : arc g a c = true
      · have same := classExit_unique K AUn BUn CUn (fit.on A B hit) (fit.on A C other)
        have eq : c = b := congrArg Fin.val same.symm
        simp [other, eq]
      · simp [Bool.eq_false_iff.mpr other]
    · simp [Bool.eq_false_iff.mpr hit]

def addEdge (g : Graph) (a b : Nat) : Graph :=
  g.zipWith (· ||| ·) (arcMasks g.length [(a,b)])

@[simp] theorem addEdge_length (g : Graph) (a b : Nat) :
    (addEdge g a b).length = g.length := by
  simp [addEdge,arcMasks]

private theorem arc_add_cases {a b i j : Nat} (hit : arc (addEdge g a b) i j = true) :
    arc g i j = true ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  let h := arcMasks g.length [(a,b)]
  have len : h.length = g.length := by simp [h,arcMasks]
  have domain : i < g.length := by
    by_contra! out
    unfold arc neighborhoods at hit
    rw [List.getD_eq_default _ _ (n := i) (by simpa using out),
      Nat.zero_testBit] at hit
    contradiction
  have bit : arc g i j = true ∨ arc h i j = true := by
    unfold arc neighborhoods at hit ⊢
    change ((g.zipWith (· ||| ·) h).getD i 0).testBit j = true at hit
    rw [List.getD_eq_getElem _ _ (by simp [len, domain]), List.getElem_zipWith,
      Nat.testBit_or, Bool.or_eq_true] at hit
    rwa [List.getD_eq_getElem _ _ domain, List.getD_eq_getElem _ _ (by simpa [len] using domain)]
  rcases bit with yes | added
  · exact Or.inl yes
  · have ⟨e, mem, same⟩ := (arcs_testBit [(a,b)] domain).mp added
    obtain rfl := List.mem_singleton.mp mem
    exact Or.inr (same.imp (fun p => ⟨p.1.symm,p.2.symm⟩)
      (fun p => ⟨p.1.symm,p.2.symm⟩))

theorem Extends.split (fit : Extends K g z) {a b : Nat} (ha : a < g.length) (hb : b < g.length) :
    Extends K g (addEdge z a b) ∨ Extends K (addEdge g a b) z := by
  let A : Fin n := ⟨a,fit.1 ▸ ha⟩
  let B : Fin n := ⟨b,fit.1 ▸ hb⟩
  by_cases e : K.classAdj A B
  · apply Or.inr
    refine ⟨by simp [fit.1],fit.2.1,?_,fit.2.2.2⟩
    intro i j h
    rcases arc_add_cases h with yes | ⟨hia,hjb⟩ | ⟨hib,hja⟩
    · exact fit.2.2.1 _ _ yes
    · rw [hia,hjb]
      exact (K.graph_bit A B).mpr e
    · rw [hib,hja]
      exact (K.graph_bit B A).mpr ((K.class_adj_symm _ _).mp e)
  · apply Or.inl
    refine ⟨fit.1,by simp [fit.2.1],fit.2.2.1,?_⟩
    intro i j h
    rcases arc_add_cases h with no | ⟨hia,hjb⟩ | ⟨hib,hja⟩
    · exact fit.2.2.2 _ _ no
    · rw [hia,hjb]
      exact (K.complement_graph_bit A B).mpr e
    · rw [hib,hja]
      exact (K.complement_graph_bit B A).mpr (fun h' => e ((K.class_adj_symm _ _).mp h'))

end PartialGraph

theorem Realization.extends_forced {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : Extends K.numbered (forcedGraph K.matching true)
      (forcedGraph K.matching false) := by
  refine ⟨forcedGraph_length _ _,forcedGraph_length _ _,?_,?_⟩
  · intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  · intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    let v : K.Class := ⟨a,ha⟩
    let w : K.Class := ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no := K.forced_arc_correct (v := v) (w := w) h
    have yes := (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction

end Target

namespace Target

open Group4.Fanout
open Group4.Finite Group4.CutCheck
open OrderedCircuit Finset

private theorem count_range_mask (n : Nat) (p : Nat → Bool) :
    (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
  let marks := (List.range n).filter p
  let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
  have eq : marks.toFinset = indices.image Fin.val := by
    ext j
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro h
      obtain ⟨h1,h2⟩ : j < n ∧ p j = true := by simpa [marks] using h
      exact ⟨⟨j,h1⟩, by simp [indices,h2], rfl⟩
    · rintro ⟨j,h,rfl⟩
      have k : p j.val = true := (mem_filter.mp h).2
      simp [marks,j.isLt,k]
  have unique : marks.Nodup := (List.nodup_range (n := n)).filter _
  calc
    (List.range n).countP p = marks.length := by simp [marks,List.countP_eq_length_filter]
    _ = marks.toFinset.card := (List.toFinset_card_of_nodup unique).symm
    _ = (indices.image Fin.val).card := by rw [eq]
    _ = indices.card := card_image_of_injective _ Fin.val_injective

def capOverride (n : Nat) (caps : List Nat) (v replacement : Nat) : List Nat :=
  (List.range n).map fun i => if i = v then replacement else caps.getD i 0

theorem getCapOverride {n i : Nat} (caps : List Nat) (v replacement : Nat) (inside : i < n) :
    (capOverride n caps v replacement).getD i 0 =
      if i = v then replacement else caps.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [capOverride] using inside)]
  simp [capOverride]

private noncomputable def actualModel {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) :=
  numberedRootModel S K.classWire K.classWire_raw K.classWire_end_injective neighbors
    g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within

private theorem actualFeasible {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) :
    Feasible (actualModel fit neighbors within) (rootCuts n g z K.unbranchMask) :=
  rootCuts_feasible S K.classWire K.classWire_raw K.classWire_end_injective neighbors
    g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within

private def selectCuts (board : List Cut) (mask : Nat) : List Cut :=
  board.filter (fun c => mask.testBit (board.idxOf c))

private def replayCuts (cap : List Nat) (board : List Cut) (recipe : List Nat) : Option (List Nat) :=
  let core := selectCuts board (recipe.headD 0)
  Group4.CutCheck.check cap (core.length + 1) core recipe.tail

private theorem replayCuts_excluded {cap : List Nat} {board : List Cut} {recipe : List Nat}
    (checked : replayCuts cap board recipe = some []) (M : Model cap)
    (possible : Feasible M board) : False := by
  have smaller : Feasible M (selectCuts board (recipe.headD 0)) := by
    intro c member
    exact possible c (List.mem_filter.mp member).1
  exact model_excluded checked M smaller

private theorem demand_from_cut {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b) (within : S.excess ≤ certificateCap) (v : Fin n) (trace : List Nat)
    (replay :
      let board := canonical (rootCuts n g z K.unbranchMask)
      let caps := rootCaps n certificateCap g z K.unbranchMask
      replayCuts (capOverride n caps v.val 2) board trace = some []) :
    3 ≤ (leaving D.parents (S.active (K.classWire v))).card := by
  by_contra! small
  let caps := rootCaps n certificateCap g z K.unbranchMask
  let model : Model (capOverride n caps v.val 2) := {
    side := actualSide S K.classWire
    opposite := actualSide_opposite S K.classWire
    capacity := actualSide_capacity S K.classWire _ (by
      intro w gates counted
      rw [getCapOverride caps _ _ w.isLt]
      by_cases equal : w.val = v.val
      · have same : w = v := Fin.ext equal
        subst w
        rw [if_pos rfl]
        have sub : gates ⊆ leaving D.parents (S.active (K.classWire v)) := by
          intro g hg
          obtain ⟨a, on⟩ := counted g hg
          exact S.onSide_boundary on
        exact (card_le_card sub).trans (by omega)
      · rw [if_neg equal]
        exact root_capacity S K.classWire K.classWire_raw
          K.classWire_end_injective neighbors g z K.unbranchMask
          certificateCap fit.on fit.off K.unbranch_mask_bit within w gates counted)
  }
  have possible : Feasible model (rootCuts n g z K.unbranchMask) := by
    intro cut member
    obtain ⟨bare, witness, paint⟩ := actualFeasible fit neighbors within cut member
    exact ⟨bare,witness,⟨paint.left,paint.right,paint.forbidsLeft,paint.forbidsRight⟩⟩
  exact replayCuts_excluded replay model (feasible_canonical possible)

private theorem tagged_caps {cap : List Nat} (i : Nat) :
    cap.getD i 0 ≤ (cap ++ [1]).getD i 0 := by
  by_cases h : i < cap.length
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _
      (by simp; omega : i < (cap ++ [1]).length)]
    rw [List.getElem_append_left h]
  · rw [List.getD_eq_default _ _ (by omega : cap.length ≤ i)]
    exact Nat.zero_le _

private theorem tagged_cap {cap : List Nat} :
    (cap ++ [1]).getD cap.length 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [List.getElem_append_right]

private def taggedModel {cap : List Nat} (M : Model cap) (gate : Nat) (color : Bool) :
    Model (cap ++ [1]) where
  side := fun g v b => if v = cap.length then decide (g = gate ∧ b = color) else M.side g v b
  opposite := by
    intro g v on
    by_cases h : v = cap.length
    · simp [h] at on ⊢
      simp [on.2.symm]
    · simpa [h] using M.opposite g v (by simpa [h] using on)
  capacity := by
    intro v gates unique hit
    by_cases last : v = cap.length
    · rw [last,tagged_cap]
      have subset : gates.toFinset ⊆ {gate} := by
        intro g hg
        obtain ⟨b,on⟩ := hit g (List.mem_toFinset.mp hg)
        simp [last] at on
        simpa using on.1
      simpa [List.toFinset_card_of_nodup unique] using card_le_card subset
    · exact (M.capacity v gates unique (by simpa [last] using hit)).trans (tagged_caps v)

private theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
  rw [Group4.Finite.one_shift_test] at h
  exact of_decide_eq_true h

private theorem rootCutInRange {n : Nat} {graph zeros : Graph} {u : Nat} {c : Cut}
    (h : c ∈ rootCuts n graph zeros u) (v : Nat) (out : n ≤ v) :
    c.posA.testBit v = false ∧ c.posB.testBit v = false ∧
      c.negA.testBit v = false ∧ c.negB.testBit v = false := by
  rcases rootCuts_cases h with ⟨a,b,_,rfl⟩ | ⟨a,_,rfl⟩
  · have neA : v ≠ a.val := by have := a.isLt; omega
    have neB : v ≠ b.val := by have := b.isLt; omega
    have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
    have hB : (1 <<< b.val).testBit v = false := Bool.eq_false_iff.mpr (neB ∘ oneBit_hit)
    exact ⟨hA,hB,Nat.zero_testBit v,Nat.zero_testBit v⟩
  · have neA : v ≠ a.val := by have := a.isLt; omega
    have masks (p : Nat → Bool) : (rootMask n p).testBit v = false :=
      Bool.eq_false_iff.mpr (fun yes => (not_lt_of_ge out) (rootMask_bit.mp yes).1)
    have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
    exact ⟨hA,masks _,masks _,Nat.zero_testBit v⟩

private theorem taggedFeasible {n : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
    (M : Model caps) (size : caps.length = n) (gate : Nat) (color : Bool)
    (positive : Feasible M (rootCuts n graph zeros u)) :
    Feasible (taggedModel M gate color) (rootCuts n graph zeros u) := by
  intro c hc
  obtain ⟨bare, witness, paint⟩ := positive c hc
  have noTag := rootCutInRange hc caps.length (by omega)
  refine ⟨bare,witness,⟨?_,?_,?_,?_⟩⟩
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.left v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.right v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.forbidsLeft v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.2.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.forbidsRight v h

def positiveTag (n mask : Nat) : Cut := ⟨mask ||| (1 <<< n),0,0,0,0,0⟩
def negativeTag (n mask : Nat) : Cut := ⟨mask,0,1 <<< n,0,0,0⟩

private theorem sharedCuts_feasible {n mask : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
    (M : Model caps) (size : caps.length = n)
    (scope : ∀ v, mask.testBit v = true → v < n)
    (positive : Feasible M (rootCuts n graph zeros u)) {g h : Nat} (different : g ≠ h)
    {colorG colorH : Bool}
    (sharedG : ∀ v, mask.testBit v = true → M.side g v colorG = true)
    (sharedH : ∀ v, mask.testBit v = true → M.side h v colorH = true) :
    Feasible (taggedModel M g colorG)
      (positiveTag n mask :: negativeTag n mask :: rootCuts n graph zeros u) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | tail
  · refine ⟨⟨rfl,rfl⟩,⟨g,colorG⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v bit
      rw [positiveTag,Nat.testBit_or,Bool.or_eq_true] at bit
      rcases bit with original | tag
      · have ne : v ≠ caps.length := by have := scope v original; omega
        simpa [taggedModel,ne] using sharedG v original
      · have equal : v = n := oneBit_hit tag
        simp [taggedModel,equal,size]
    · simp [positiveTag]
    · simp [positiveTag]
    · simp [positiveTag]
  · rcases List.mem_cons.mp tail with rfl | rest
    · refine ⟨⟨rfl,rfl⟩,⟨h,colorH⟩,⟨?_,?_,?_,?_⟩⟩
      · intro v bit
        have ne : v ≠ caps.length := by have := scope v bit; omega
        simpa [taggedModel,ne] using sharedH v bit
      · simp [negativeTag]
      · intro v bit
        have equal : v = n := oneBit_hit bit
        simp [taggedModel,equal,size,Ne.symm different]
      · simp [negativeTag]
    · exact taggedFeasible M size g colorG positive c rest

structure DemandTrace where
  vertex : Nat
  trace : List Nat

structure SharedCore where
  demands : List DemandTrace
  trace : List Nat

def SharedCore.mask (c : SharedCore) : Nat := maskOf (c.demands.map DemandTrace.vertex)

def SharedCore.check (g z : Graph) (u : Nat) (c : SharedCore) : Bool :=
  let n := g.length
  let board := rootCuts n g z u
  let caps := rootCaps n certificateCap g z u
  let basic := canonical board
  let tagged := canonical (positiveTag n c.mask :: negativeTag n c.mask :: board)
  decide (rootBranchCount n u + 1 = certificateCap) &&
    !c.demands.isEmpty &&
    c.demands.all (fun e => decide (e.vertex < n ∧
      (∀ j ∈ List.range n, rootEligible n g z u e.vertex j = true → j = e.vertex)) &&
      replayCuts (capOverride n caps e.vertex 2) basic e.trace == some []) &&
    replayCuts (caps ++ [1]) tagged c.trace == some []

theorem SharedCore.excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (c : SharedCore) {K : Numbered S n} {G Z : Graph} (fit : Extends K G Z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap)
    (good : c.check G Z K.unbranchMask = true) : False := by
  classical
  have width := fit.1
  subst n
  cases c with
  | mk demands trace =>
    dsimp only [SharedCore.check] at good
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at good
    obtain ⟨⟨⟨count,nonempty⟩,tests⟩,done⟩ := good
    let B : Finset (Fin G.length) := univ.filter fun a => !K.unbranchMask.testBit a.val = true
    let terminal (a : Fin G.length) := D.endWire (K.classWire a)
    let T := B.image terminal
    let mask := maskOf (demands.map DemandTrace.vertex)
    let indices : Finset (Fin G.length) := univ.filter fun a => mask.testBit a.val = true
    let X : Finset (Fin N) := indices.image K.classWire
    have cardT : T.card + 1 = certificateCap := by
      have eq : T.card = rootBranchCount G.length K.unbranchMask := by
        have inj : Function.Injective terminal := fun a b same => K.classWire_end_injective same
        change (B.image terminal).card = _
        rw [card_image_of_injective B inj]
        exact (count_range_mask G.length (fun a => !K.unbranchMask.testBit a)).symm
      omega
    have branch (q : Fin N) (hq : q ∈ T) : 2 ≤ D.outdeg q := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
      have no : !K.unbranchMask.testBit a.val = true := (mem_filter.mp ha).2
      by_contra! small
      have un : ¬ S.Branch (K.classWire a) := by
        unfold Sparse.Branch
        exact not_le.mpr small
      rw [(K.unbranch_mask_bit a).mpr un] at no
      contradiction
    have single (x : Fin G.length)
        (only : ∀ j ∈ List.range G.length,
          rootEligible G.length G Z K.unbranchMask x.val j = true → j = x.val) :
        (S.active (K.classWire x) ∩ T).card ≤ 1 := by
      have sub : S.active (K.classWire x) ∩ T ⊆ {terminal x} := by
        intro q hq
        obtain ⟨active,hit⟩ := mem_inter.mp hq
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hit
        have on := S.active_eq.mp active
        have eligible : rootEligible G.length G Z K.unbranchMask x.val a.val = true := by
          unfold rootEligible
          apply Bool.and_eq_true_iff.mpr
          refine ⟨(mem_filter.mp ha).2,List.all_eq_true.mpr ?_⟩
          intro j hj
          let y : Fin G.length := ⟨j,List.mem_range.mp hj⟩
          by_cases edge : rootEdge G a.val y.val = true
          · apply Bool.or_eq_true_iff.mpr
            right
            cases off : knownZero Z x.val y.val
            · rfl
            exfalso
            have hit := S.support_dominates (K.classWire_raw a) on _ (fit.on a y edge)
            rcases Bool.or_eq_true_iff.mp off with same | known
            · have eq : x = y := Fin.ext (beq_iff_eq.mp same)
              exact S.not_loop (K.classWire_raw y) (eq ▸ hit)
            · exact fit.off x y known hit
          · simp [show rootEdge G a.val j = false from Bool.eq_false_iff.mpr edge]
        have same : a = x := Fin.ext (only a.val (List.mem_range.mpr a.isLt) eligible)
        simp [same]
      simpa using card_le_card sub
    have demandInfo (e : DemandTrace) (he : e ∈ demands) :
        e.vertex < G.length ∧
        (∀ j ∈ List.range G.length, rootEligible G.length G Z K.unbranchMask e.vertex j = true → j = e.vertex) ∧
        let board := canonical (rootCuts G.length G Z K.unbranchMask)
        let caps := rootCaps G.length certificateCap G Z K.unbranchMask
        replayCuts (capOverride G.length caps e.vertex 2) board e.trace = some [] := by
      have he' := List.all_eq_true.mp tests e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he'
      rcases he' with ⟨⟨inside,one⟩,replay⟩
      exact ⟨inside,one,replay⟩
    have toDemand (v : Nat) (h : mask.testBit v = true) :
        ∃ e ∈ demands, e.vertex = v := by
      change (maskOf (demands.map DemandTrace.vertex)).testBit v = true at h
      rw [maskOf_bit,decide_eq_true_eq] at h
      exact List.mem_map.mp h
    have nonemptyX : X.Nonempty := by
      cases demands with
      | nil => simp at nonempty
      | cons head tail =>
        have h : head ∈ head :: tail := List.mem_cons_self
        let a : Fin G.length := ⟨head.vertex,(demandInfo head h).1⟩
        refine ⟨K.classWire a,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
        change (maskOf ((head :: tail).map DemandTrace.vertex)).testBit head.vertex = true
        rw [maskOf_bit,decide_eq_true_eq]
        exact List.mem_map_of_mem h
    have hasDemand (a : Fin G.length) (ha : a ∈ indices) :
        ∃ e ∈ demands, e.vertex = a.val := toDemand _ (mem_filter.mp ha).2
    have input : X ⊆ D.input := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact K.classWire_raw a
    have limited (x : Fin N) (hx : x ∈ X) : (S.active x ∩ T).card ≤ 1 := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨e,he,equal⟩ := hasDemand a ha
      exact single a (equal ▸ (demandInfo e he).2.1)
    have enough (x : Fin N) (hx : x ∈ X) : 3 ≤ (leaving D.parents (S.active x)).card := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨e,he,equal⟩ := hasDemand a ha
      exact demand_from_cut fit neighbors within a e.trace (equal ▸ (demandInfo e he).2.2)
    obtain ⟨shared,big,each⟩ := S.common_branch_of_four T X cardT within branch nonemptyX input limited enough
    obtain ⟨g,h,different,⟨a,onG⟩,⟨b,onH⟩⟩ :=
      S.tight_group_boundaries X shared nonemptyX input big each
    let M := actualModel fit neighbors within
    let caps := rootCaps G.length certificateCap G Z K.unbranchMask
    have size : caps.length = G.length := by simp [caps,rootCaps]
    have scope (v : Nat) (bit : mask.testBit v = true) : v < G.length := by
      obtain ⟨e,he,rfl⟩ := toDemand v bit
      exact (demandInfo e he).1
    let colorG := wireColor D g a
    let colorH := wireColor D h b
    have sharedG (v : Nat) (bit : mask.testBit v = true) : M.side g.val v colorG = true := by
      let q : Fin G.length := ⟨v,scope v bit⟩
      have hit : K.classWire q ∈ X := mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩
      exact (actualSide_iff S K.classWire g q colorG).mpr ⟨a,onG _ hit,rfl⟩
    have sharedH (v : Nat) (bit : mask.testBit v = true) : M.side h.val v colorH = true := by
      let q : Fin G.length := ⟨v,scope v bit⟩
      have hit : K.classWire q ∈ X := mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩
      exact (actualSide_iff S K.classWire h q colorH).mpr ⟨b,onH _ hit,rfl⟩
    have positive := sharedCuts_feasible M size scope (actualFeasible fit neighbors within)
      (fun eq => different (Fin.ext eq)) sharedG sharedH
    exact replayCuts_excluded done _ (feasible_canonical positive)

end Target

namespace Target

open Group4.Fanout Group4.Finite Group4.CutCheck

private theorem line_neighbors_row : ∀ r : Fin 6, ∃ c : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

private theorem line_neighbors_col : ∀ c : Fin 6, ∃ r : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

theorem Realization.neighbors {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (a : K.Class) : ∃ b : K.Class, K.numbered.classAdj a b := by
  let v := K.classRaw a
  have eq : K.classIndex v = a := K.classIndex_raw a
  by_cases isRow : v.val < 6
  · let r : Fin 6 := ⟨v.val,isRow⟩
    have vr : v = Fin.castAdd 6 r := Fin.ext rfl
    obtain ⟨c,edge⟩ := line_neighbors_row r
    refine ⟨K.classIndex (Fin.natAdd 6 c), ?_⟩
    rw [← eq, vr]
    exact (K.class_adj_on_original _ _).mpr ((K.table_agreement r c).mpr edge)
  · let c : Fin 6 := ⟨v.val-6,by have := v.isLt; omega⟩
    have vc : v = Fin.natAdd 6 c := by
      apply Fin.ext
      simp [c]
      omega
    obtain ⟨r,edge⟩ := line_neighbors_col c
    refine ⟨K.classIndex (Fin.castAdd 6 r), ?_⟩
    rw [← eq, vc]
    exact (K.class_adj_on_original _ _).mpr (S.adj_symm ((K.table_agreement r c).mpr edge))

structure CutCore where
  cuts : List Cut
  trace : List Nat

def CutCore.check (g z : Graph) (u : Nat) (c : CutCore) : Bool :=
  c.cuts.all (fun cut => (canonical (rootCuts g.length g z u)).contains cut) &&
    (Group4.CutCheck.check (rootCaps g.length certificateCap g z u)
      (c.cuts.length + 1) c.cuts c.trace == some [])

theorem CutCore.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (bound : S.excess ≤ certificateCap) {core : CutCore}
    (checked : core.check g z K.unbranchMask = true) : False := by
  have width := fit.1
  subst n
  let separate := K.classWire_end_injective
  let pos := fun a b h => fit.on a b h
  let neg := fun a b h => fit.off a b h
  let label := fun a => K.unbranch_mask_bit a
  let model := numberedRootModel S K.classWire K.classWire_raw separate neighbors g z
    K.unbranchMask certificateCap pos neg label bound
  have good : Feasible model (rootCuts g.length g z K.unbranchMask) :=
    rootCuts_feasible S K.classWire K.classWire_raw separate neighbors g z
      K.unbranchMask certificateCap pos neg label bound
  have checks := Bool.and_eq_true_iff.mp checked
  have subset (c : Cut) (hc : c ∈ core.cuts) :
      c ∈ canonical (rootCuts g.length g z K.unbranchMask) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp checks.1 c hc)
  have base := feasible_canonical good
  have reduced : Feasible model core.cuts := fun c hc => base c (subset c hc)
  exact model_excluded (beq_iff_eq.mp checks.2) model reduced

inductive Coverage where
  | blocked
  | cut (core : CutCore)
  | shared (core : SharedCore)
  | split (a b : Nat) (negative positive : Coverage)

def Coverage.check (g z : Graph) (u : Nat) : Coverage → Bool
  | .blocked => !(singleSpill g z u && pays g z u certificateCap)
  | .cut core => core.check g z u
  | .shared core => core.check g z u
  | .split a b no yes =>
    decide (a < g.length ∧ b < g.length) &&
      (no.check g (addEdge z a b) u && yes.check (addEdge g a b) z u)

theorem Coverage.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (bound : S.excess ≤ certificateCap)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (tree : Coverage) {g z : Graph} (fit : Extends K g z)
    (checked : tree.check g z K.unbranchMask = true) : False := by
  induction tree generalizing g z with
  | blocked => simp [Coverage.check,fit.spill,fit.payment bound] at checked
  | cut core => exact CutCore.excludes fit neighbors bound checked
  | shared core => exact core.excluded fit neighbors bound checked
  | split a b no yes noSound yesSound =>
    simp only [Coverage.check,Bool.and_eq_true,decide_eq_true_eq] at checked
    rcases fit.split checked.1.1 checked.1.2 with left | right
    · exact noSound left checked.2.1
    · exact yesSound right checked.2.2

structure CutRow where
  key : EndpointCase
  pos : Graph
  neg : Graph
  tree : Coverage

def CutRow.check (r : CutRow) : Bool := decide (forcedGraph r.key.1 true = r.pos ∧
    forcedGraph r.key.1 false = r.neg) && r.tree.check r.pos r.neg r.key.2

theorem CutRow.contradicts {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
    (hcap : S.excess ≤ 5) {r : CutRow} (eq : r.key = (K.matching,K.numbered.unbranchMask))
    (ok : r.check = true) : False := by
  simp only [CutRow.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have pos := ok.1.1
  have neg := ok.1.2
  rw [eq] at pos neg
  have support := K.extends_forced
  rw [pos,neg] at support
  have cert := ok.2
  rw [eq] at cert
  exact r.tree.excludes hcap K.neighbors support cert

end Target
end Board124213Screen

namespace Case26DonorAdapter

open SparseFoundation.Group4.Fanout
open Board124213Screen.Target Board124213ProducerWires
open Case26Resources

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

def singletonSupport (w : Fin N) : Finset Nat :=
  ((Finset.univ : Finset (Fin 12)).filter (fun i =>
    D.value {K.wire i} w = true)).image Fin.val

theorem singletonSupport_range (w : Fin N) :
    singletonSupport K w ⊆ Finset.range 12 := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_range.mpr i.isLt

theorem mem_singletonSupport (w : Fin N) (i : Fin 12) :
    i.val ∈ singletonSupport K w ↔ D.value {K.wire i} w = true := by
  simp only [singletonSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, e⟩
    rwa [Fin.ext e] at hj
  · exact fun yes => ⟨i, yes, rfl⟩

theorem singletonSupport_input (inj : Function.Injective K.wire) (w : Fin N) (hw : w ∈ D.input) :
    (singletonSupport K w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  have hi : w = K.wire i := by
    simpa [D.inputValue _ _ hw] using (mem_singletonSupport K w i).mp ha
  have hj : w = K.wire j := by
    simpa [D.inputValue _ _ hw] using (mem_singletonSupport K w j).mp hb
  exact congrArg Fin.val (inj (hi.symm.trans hj))

theorem singletonSupport_gate (w : Fin N) (hi : w ∉ D.input) :
    singletonSupport K w =
      if D.isOr w then singletonSupport K (sides K w).1 ∪ singletonSupport K (sides K w).2
      else singletonSupport K (sides K w).1 ∩ singletonSupport K (sides K w).2 := by
  ext k
  by_cases hk : k < 12
  · let i : Fin 12 := ⟨k, hk⟩
    have hm (v) : k ∈ singletonSupport K v ↔ D.value {K.wire i} v = true :=
      mem_singletonSupport K v i
    have value := op_value K hi {K.wire i}
    cases op : D.isOr w
    · simp [op] at value
      simp [hm, value]
    · simp [op] at value
      simp [hm, value]
  · have absent (v) : k ∉ singletonSupport K v :=
      fun h => hk (Finset.mem_range.mp (singletonSupport_range K v h))
    cases D.isOr w <;> simp [absent]

theorem raw_expand (w : Fin N) : raw K w = expand (singletonSupport K w) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 36
  · let r : Fin 6 := ⟨k / 6 % 6, Nat.mod_lt _ (by decide)⟩
    let c : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩
    have ke : 6*r.val+c.val = k := by dsimp [r,c]; omega
    have expandBit := expand_cell (singletonSupport K w) r.val c.val r.isLt c.isLt
    rw [ke] at expandBit
    rw [expandBit]
    simp only [raw, packed, bits_test, hk, decide_true, Bool.true_and]
    have hrow : r.val ∈ singletonSupport K w ↔ D.value {K.row r} w = true :=
      mem_singletonSupport K w (Fin.castAdd 6 r)
    have hcol : 6+c.val ∈ singletonSupport K w ↔ D.value {K.col c} w = true :=
      mem_singletonSupport K w (Fin.natAdd 6 c)
    change (D.value {K.row r} w || D.value {K.col c} w) =
      decide (r.val ∈ singletonSupport K w ∨ 6+c.val ∈ singletonSupport K w)
    cases hr : D.value {K.row r} w <;> cases hc : D.value {K.col c} w <;>
      simp [hrow, hcol, hr, hc]
  · simp [raw, packed, bits_test, expand, Case26Resources.packWith_bit, hk]

noncomputable def toGateData (inj : Function.Injective K.wire) : GateData N where
  input := D.input
  isOr := D.isOr
  left := fun w => (sides K w).1
  right := fun w => (sides K w).2
  support := singletonSupport K
  raw := raw K
  value := reading K
  earlier := fun _ hi => sides_earlier K hi
  input_value := fun _ hw => (raw_input K hw).symm
  input_small := singletonSupport_input K inj
  support_range := singletonSupport_range K
  raw_zero := fun w => raw_expand K w ▸ expand_zero (singletonSupport_range K w)
  or_support := fun w hi op => by simpa [op] using singletonSupport_gate K w hi
  and_support := fun w hi op => by simpa [op] using singletonSupport_gate K w hi
  or_raw := fun _ hi op => raw_or K hi op
  or_value := fun _ hi op => by simpa [op] using reading_gate K hi
  and_value := fun _ hi op => by simpa [op] using reading_gate K hi

theorem case26_option23_lower (inj : Function.Injective K.wire)
    (readOutput : reading K S.output = Case26Resources.table)
    (perm : (chronological K).Perm Case26Resources.pairFamily) :
    17 ≤ (Finset.univ \ D.input).card := by
  let G := toGateData K inj
  have isProd (w) : G.prod w ↔ w ∈ producers K := by
    simp [G, toGateData, GateData.prod, producers]
  have sets : G.producers = producers K := by
    ext w
    simpa [GateData.producers] using isProd w
  have count : (producers K).card = 4 := by
    have len := perm.length_eq
    simpa [chronological, reverseWires, Case26Resources.pairFamily] using len
  apply G.option23_family_lower S.output (output_raw K) readOutput (raw_expand K)
    (sets ▸ count)
  intro p
  have hmem : p ∈ chronological K ↔ p ∈ Case26Resources.pairFamily := perm.mem_iff
  rw [← hmem, chronological, List.mem_reverse]
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    exact ⟨w, (isProd w).mpr (by simpa [reverseWires] using hw), he⟩
  · rintro ⟨w, hw, he⟩
    exact List.mem_map.mpr ⟨w, by simpa [reverseWires] using (isProd w).mp hw, he⟩

end Case26DonorAdapter
namespace Board124213Screen.Target
open SparseFoundation.Group4.Fanout
private def cutBatch0 : List CutRow := [
⟨([(2,2),(3,1),(4,0)],113),[174,133,459,261,384,1,4,23,28],[337,378,52,194,71,454,59,40,35],(.cut ⟨[⟨1,174,510,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨2,128,0,0,0,0⟩,⟨4,128,0,0,0,0⟩],[1,2]⟩)⟩,
⟨([(2,2),(3,1),(4,0)],122),[174,133,459,261,384,1,4,23,28],[337,378,52,194,71,454,59,40,35],(.shared ⟨[⟨0,[137,0]⟩,⟨7,[268,7]⟩],[1595,0,0,0,7,7,7,7,0,0,0,7,0,7,0,7,0,7,0,7,0,7,7,7,0,0,0,7,7,7,7,0,0,0,7,0,7,0,7,0,7,0,7,0,7,7,7,0,0,0,7,7,7,0,0,7,7,7,0,0,7,7,0,0,7,7,7,0,0,7]⟩)⟩,
⟨([(2,2),(3,1),(4,0)],114),[174,133,459,261,384,1,4,23,28],[337,378,52,194,71,454,59,40,35],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,8,0,0,0,0⟩,⟨2,133,509,0,0,0⟩,⟨4,8,0,0,0,0⟩],[0,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch0Passed : cutBatch0.all CutRow.check = true := by decide +kernel
private def cutBatch1 : List CutRow := [
⟨([(2,2),(3,1),(4,0)],354),[174,133,459,261,384,1,4,23,28],[337,378,52,194,71,454,59,40,35],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,8,0,0,0,0⟩,⟨2,133,509,0,0,0⟩,⟨4,8,0,0,0,0⟩,⟨28,256,0,255,0,0⟩],[0,2]⟩)⟩,
⟨([(2,2),(3,1),(4,0)],120),[174,133,459,261,384,1,4,23,28],[337,378,52,194,71,454,59,40,35],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨8,261,375,0,0,0⟩],[0,2]⟩)⟩,
⟨([(2,2),(3,1),(4,0)],480),[174,133,459,261,384,1,4,23,28],[337,378,52,194,71,454,59,40,35],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨23,128,0,383,0,0⟩],[0,1]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch1Passed : cutBatch1.all CutRow.check = true := by decide +kernel
private def cutBatch2 : List CutRow := [
⟨([(0,1),(2,2),(4,0)],121),[262,181,467,384,134,2,4,30,13],[249,330,44,71,321,453,59,33,50],(.shared ⟨[⟨1,[259,1]⟩,⟨7,[392,7]⟩],[1591,1,1,7,1,7,7,1,7,1,7,1,7,7,1,7,1,1,7,1,7,1,7,1,7,1,7,1,7,7,1,7,1,7,1,7,7,1,7,1,1,7,1,7,1,7,1,7,1,7,1,7,1,7,7,1,7,1,7,1,7,1,7,1,7,7,1,7,1,7]⟩)⟩,
⟨([(0,1),(2,2),(4,0)],105),[262,181,467,384,134,2,4,30,13],[249,330,44,71,321,453,59,33,50],(.cut ⟨[⟨1,262,382,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨2,16,0,0,0,0⟩,⟨4,16,0,0,0,0⟩],[1,2]⟩)⟩,
⟨([(0,1),(2,2),(4,0)],106),[262,181,467,384,134,2,4,30,13],[249,330,44,71,321,453,59,33,50],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,256,0,0,0,0⟩,⟨2,181,509,0,0,0⟩,⟨4,256,0,0,0,0⟩],[0,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch2Passed : cutBatch2.all CutRow.check = true := by decide +kernel
private def cutBatch3 : List CutRow := [
⟨([(0,1),(2,2),(4,0)],120),[262,181,467,384,134,2,4,30,13],[249,330,44,71,321,453,59,33,50],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨16,134,495,0,0,0⟩],[1,2]⟩)⟩,
⟨([(0,1),(2,2),(4,0)],368),[262,181,467,384,134,2,4,30,13],[249,330,44,71,321,453,59,33,50],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨13,256,0,255,0,0⟩,⟨16,134,495,0,0,0⟩],[0,1]⟩)⟩,
⟨([(0,1),(2,2),(4,0)],480),[262,181,467,384,134,2,4,30,13],[249,330,44,71,321,453,59,33,50],(.cut ⟨[⟨2,4,0,0,0,0⟩,⟨2,16,0,0,0,0⟩,⟨4,16,0,0,0,0⟩,⟨30,128,0,383,0,0⟩],[1,4]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch3Passed : cutBatch3.all CutRow.check = true := by decide +kernel
private def cutBatch4 : List CutRow := [
⟨([(0,1),(2,5),(4,0)],185),[70,269,467,258,324,64,53,4,30],[441,242,44,197,131,391,10,59,33],(.shared ⟨[⟨1,[459,1,2,6]⟩,⟨2,[131,2]⟩],[1839,2,2,1,2,1,2,6,1,2,2,6,1,1,2,2,2,2,1,1,1,2,6,2,1,2,2,6,1,1,6,2,1,2,1,2,6,1,2,2,6,1,1,2,2,2,2,1,1,1,2,6,2,1,2,2,6,1,1,6,1,1,2,2,6,2,2,1,1,2,2,6,2,2,1,2,2,6,1,6,2,6,1,6]⟩)⟩,
⟨([(0,1),(2,5),(4,0)],169),[70,269,467,258,324,64,53,4,30],[441,242,44,197,131,391,10,59,33],(.cut ⟨[⟨1,70,254,0,0,0⟩,⟨4,16,0,0,0,0⟩,⟨4,64,0,0,0,0⟩,⟨16,64,0,0,0,0⟩],[2,6]⟩)⟩,
⟨([(0,1),(2,5),(4,0)],178),[70,269,467,258,324,64,53,4,30],[441,242,44,197,131,391,10,59,33],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,64,0,0,0,0⟩,⟨2,269,509,0,0,0⟩,⟨4,64,0,0,0,0⟩,⟨16,324,495,0,0,0⟩],[0,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch4Passed : cutBatch4.all CutRow.check = true := by decide +kernel
private def cutBatch5 : List CutRow := [
⟨([(0,1),(2,5),(4,0)],184),[70,269,467,258,324,64,53,4,30],[441,242,44,197,131,391,10,59,33],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,64,0,0,0,0⟩,⟨4,64,0,0,0,0⟩,⟨16,324,495,0,0,0⟩],[2,6]⟩)⟩,
⟨([(0,1),(2,5),(4,0)],232),[70,269,467,258,324,64,53,4,30],[441,242,44,197,131,391,10,59,33],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨53,64,0,447,0,0⟩],[0,2]⟩)⟩,
⟨([(0,1),(2,5),(3,3),(4,0)],53),[74,153,200,199,130,64,45,30],[181,102,55,56,77,143,18,33],(.shared ⟨[⟨1,[219,1,3,6]⟩,⟨3,[11,3]⟩],[879,3,3,1,3,6,1,3,1,3,3,6,1,1,3,6,3,1,3,3,6,1,1,6,1,1,3,3,3,3,1,3,1,3,6,1,3,1,3,3,6,1,1,3,6,3,1,3,3,6,1,1,6,1,1,3,3,3,3,1,1,1,3,3,6,3,3,1,1,3,3,6,3,3,1,3,3,6,1,6,3,6,1,6]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch5Passed : cutBatch5.all CutRow.check = true := by decide +kernel
private def cutBatch6 : List CutRow := [
⟨([(0,1),(2,5),(3,3),(4,0)],49),[74,153,200,199,130,64,45,30],[181,102,55,56,77,143,18,33],(.cut ⟨[⟨1,74,126,0,0,0⟩,⟨4,8,0,0,0,0⟩,⟨4,64,0,0,0,0⟩,⟨8,64,0,0,0,0⟩],[3,6]⟩)⟩,
⟨([(0,1),(2,5),(3,3),(4,0)],38),[74,153,200,199,130,64,45,30],[181,102,55,56,77,143,18,33],(.cut ⟨[⟨1,8,0,0,0,0⟩,⟨1,64,0,0,0,0⟩,⟨2,153,253,0,0,0⟩,⟨4,200,251,0,0,0⟩,⟨8,64,0,0,0,0⟩],[0,3]⟩)⟩,
⟨([(0,1),(2,5),(3,3),(4,0)],52),[74,153,200,199,130,64,45,30],[181,102,55,56,77,143,18,33],(.cut ⟨[⟨1,8,0,0,0,0⟩,⟨1,64,0,0,0,0⟩,⟨4,200,251,0,0,0⟩,⟨8,64,0,0,0,0⟩],[3,6]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch6Passed : cutBatch6.all CutRow.check = true := by decide +kernel
private def cutBatch7 : List CutRow := [
⟨([(0,1),(2,5),(3,3),(4,0)],112),[74,153,200,199,130,64,45,30],[181,102,55,56,77,143,18,33],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,8,0,0,0,0⟩,⟨2,8,0,0,0,0⟩,⟨45,64,0,191,0,0⟩],[0,3]⟩)⟩,
⟨([(0,4),(3,5),(4,0)],440),[158,141,467,3,69,128,20,39,4],[353,370,44,452,386,327,43,24,59],(.shared ⟨[⟨1,[265,1]⟩,⟨2,[322,2]⟩],[1311,2,1,2,1,2,2,2,1,2,2,1,2,1,2,1,1,1,2,2,1,2,2,1,2,2,1,2,1,2,1,2,1,2,2,2,1,2,2,1,2,1,2,1,1,1,2,2,1,2,2,1,2,2,1,2,1,2,1,2,1,2,1,2,2,1,2,1,2]⟩)⟩,
⟨([(0,4),(3,5),(4,0)],488),[158,141,467,3,69,128,20,39,4],[353,370,44,452,386,327,43,24,59],(.shared ⟨[⟨0,[529,0]⟩,⟨2,[648,2]⟩],[2671,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,2,2,0,2,0,2,0,0,0,2,0,0,2,2,0,2,2,0,2,0,2,0,0,2,2,0,0,1,0,2,0,0,2,0,0,1,2,0,1,0,2,0,2,0,0,2,2,0,0,1,2,0,0,0,1,2,0,2,0,0,2,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,2,2,0,2,0,2,0,0,0,2,0,0,2,2,0,2,2,0,2,0,2,0,0,2,2,0,0,1,0,2,0,0,2,0,0,1,2,0,1,0,2,0,2,0,0,2,2,0,0,1,2,0,0,0,1,2,0,2,0,0,2,2,0,2,0,0,0,2,0,2,0,0,0,1,0,2,0,0,0,2,0,2,0,0,0,1,0,2,0,1,0,1,2,0,1,0,1,2,0,2,0,2,2,0,2,0,2,0,0,0,2,0,2,0,0,2,0,2,0,2,2,0,2,0,2,0,0,0,2,0,2,0,0,2,0,2,0,2,0,2,2,0,2,0,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch7Passed : cutBatch7.all CutRow.check = true := by decide +kernel
private def cutBatch8 : List CutRow := [
⟨([(0,4),(3,5),(4,0)],360),[158,141,467,3,69,128,20,39,4],[353,370,44,452,386,327,43,24,59],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨1,128,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨2,128,0,0,0,0⟩,⟨3,8,0,371,0,0⟩,⟨4,128,0,0,0,0⟩,⟨20,64,0,446,0,0⟩],[0,1,2,0,1,0,1,2,2,0,1,2,0,1,2,1,2,2,0,1,2,2,0,1,2,1,2,0,1,2,0,1,2,0,1,2,1,2,0,1,1,1,2,0,1,0,0,1,2,2,0,2,0,1,0,1,2,2,1,2,0,1,0,1,2,0,1,1,2,0,2,0,0,1,2,0,1,1,2,1,2,0,0,1,2,2,0,2,0,0,1,2,0,2,0,1,2,2,1,2,2,0,1,2,0,1,2,0,2,0,1,2,0,1,1,2,1,2,0,1,2,1,2,0,1,2,0,2,0,1,0,2,0,2,2,0,1,0,1,2,1,2,2,2,0,2,2,0,1,2,1,2,1,2,0,0,0,1,2,2,0,2,0,1,2,0,0,1,1,2,0,2,0,1,2,0,1,2,2,1,2,2,0,1,2,2,0,1,2,2,0,2,0,1,2,0,1,2,0,1,1,2]⟩)⟩,
⟨([(0,4),(3,5),(4,0)],432),[158,141,467,3,69,128,20,39,4],[353,370,44,452,386,327,43,24,59],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨16,69,495,0,0,0⟩,⟨39,128,0,383,0,0⟩],[0,1]⟩)⟩,
⟨([(0,4),(3,5),(4,0)],480),[158,141,467,3,69,128,20,39,4],[353,370,44,452,386,327,43,24,59],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨39,128,0,383,0,0⟩],[0,1]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch8Passed : cutBatch8.all CutRow.check = true := by decide +kernel
private def cutBatch9 : List CutRow := [
⟨([(0,4),(2,2),(4,0)],248),[286,117,467,257,7,2,6,4,13],[225,394,44,198,448,453,57,59,50],(.shared ⟨[⟨0,[769,0]⟩,⟨1,[392,1]⟩],[3655,1,0,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,1,1,0,1,0,1,1,0,1,0,0,1,1,0,1,0,1,1,0,1]⟩)⟩,
⟨([(0,4),(2,2),(4,0)],184),[286,117,467,257,7,2,6,4,13],[225,394,44,198,448,453,57,59,50],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨7,16,0,495,0,0⟩],[1,2]⟩)⟩,
⟨([(0,4),(2,2),(4,0)],232),[286,117,467,257,7,2,6,4,13],[225,394,44,198,448,453,57,59,50],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,256,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨2,32,0,458,0,0⟩,⟨4,256,0,0,0,0⟩,⟨6,64,0,430,0,0⟩,⟨8,257,499,0,0,0⟩],[2,0,1,1,0,1,2,0,1,2,8,0,1,2,8,1,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch9Passed : cutBatch9.all CutRow.check = true := by decide +kernel
private def cutBatch10 : List CutRow := [
⟨([(0,4),(2,2),(4,0)],496),[286,117,467,257,7,2,6,4,13],[225,394,44,198,448,453,57,59,50],(.shared ⟨[⟨0,[385,0]⟩,⟨1,[200,1]⟩],[1583,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,1,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0,0,1,1,0,1,0,0,1,1,0,1,0,1,1,0,1]⟩)⟩,
⟨([(0,4),(2,2),(4,0)],432),[286,117,467,257,7,2,6,4,13],[225,394,44,198,448,453,57,59,50],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨7,16,0,495,0,0⟩,⟨13,256,0,255,0,0⟩],[0,1]⟩)⟩,
⟨([(0,4),(2,5),(4,0)],306),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,128,0,0,0,0⟩,⟨2,77,509,0,0,0⟩,⟨4,128,0,0,0,0⟩,⟨16,133,495,0,0,0⟩],[0,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch10Passed : cutBatch10.all CutRow.check = true := by decide +kernel
private def cutBatch11 : List CutRow := [
⟨([(0,4),(2,5),(4,0)],418),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,16,0,0,0,0⟩,⟨2,77,509,0,0,0⟩,⟨4,16,0,0,0,0⟩,⟨53,128,0,383,0,0⟩],[0,2]⟩)⟩,
⟨([(0,4),(2,5),(4,0)],376),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.shared ⟨[⟨0,[273,0]⟩,⟨1,[957,1,0,1,0,1,2,7,0,1,2,7]⟩],[3831,0,1,0,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,1,0,1,2,7,0,1,2,7,1,0,0,0,1,0,1,2,7,0,1,2,7,1,0,1,0,2,7,1,2,7,1,0,0,1,2,7,1,0,1,0,1,2,7,0,1,2,7,0,1,0,0,0,1,0,1,1,1,0,0,1,0,0,0,1,2,7,1,0,2,7,1,2,7,0,2,7,0,1,0,0,1,2,7,1,1,2,7,0,0,2,7,1,0,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,1,0,1,0,1,2,7,0,1,2,7,1,0,0,0,1,0,1,2,7,0,1,2,7,1,0,1,0,2,7,1,2,7,1,0,0,1,2,7,1,0,1,0,1,2,7,0,1,2,7,0,1,0,0,0,1,0,1,1,1,0,0,1,0,0,0,1,2,7,1,0,2,7,1,2,7,0,2,7,0,1,0,0,1,2,7,1,1,2,7,0,0,2,7,1,0,0,1,0,2,7,1,2,7,0,1,2,7,1,0,0,0,1,0,1,2,7,0,1,2,7,0,0,1,0,0,0,0,1,0,2,7,1,2,7,0,1,2,7,1,0,0,0,1,0,1,2,7,0,1,2,7,0,0,1,0,0,0,0,1,1,1,0,0,1,1,1,0,0,0,1,2,7,1,0,2,7,1,2,7,0,2,7,0,1,2,7,1,0,2,7,1,2,7,0,2,7,0,0,1,2,7,1,1,2,7,0,0,2,7,0,1,2,7,1,1,2,7,0,0,2,7]⟩)⟩,
⟨([(0,4),(2,5),(4,0)],312),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,128,0,0,0,0⟩,⟨4,128,0,0,0,0⟩,⟨16,133,495,0,0,0⟩],[2,7]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch11Passed : cutBatch11.all CutRow.check = true := by decide +kernel
private def cutBatch12 : List CutRow := [
⟨([(0,4),(2,5),(4,0)],344),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,128,0,0,0,0⟩,⟨3,8,0,499,0,0⟩,⟨4,128,0,0,0,0⟩,⟨6,64,0,446,0,0⟩,⟨16,133,495,0,0,0⟩],[0,1,7]⟩)⟩,
⟨([(0,4),(2,5),(4,0)],488),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.shared ⟨[⟨0,[529,0]⟩,⟨2,[648,2]⟩],[2671,0,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,2,2,0,2,0,2,0,0,0,2,0,0,2,2,0,2,2,0,2,0,2,0,0,2,2,0,0,2,0,2,0,0,2,0,0,2,2,0,2,0,2,0,2,0,0,2,2,0,0,2,2,0,0,0,2,2,0,2,0,0,2,2,0,2,0,2,0,0,2,0,2,0,0,2,0,2,0,2,2,0,2,0,2,0,0,0,2,0,0,2,2,0,2,2,0,2,0,2,0,0,2,2,0,0,2,0,2,0,0,2,0,0,2,2,0,2,0,2,0,2,0,0,2,2,0,0,2,2,0,0,0,2,2,0,2,0,0,2,2,0,2,0,0,0,2,0,2,0,0,0,2,0,2,0,0,0,2,0,2,0,0,0,2,0,2,0,2,0,2,2,0,2,0,2,2,0,2,0,2,2,0,2,0,2,0,0,0,2,0,2,0,0,2,0,2,0,2,2,0,2,0,2,0,0,0,2,0,2,0,0,2,0,2,0,2,0,2,2,0,2,0,2]⟩)⟩,
⟨([(0,4),(2,5),(4,0)],360),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,16,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨3,8,0,499,0,0⟩,⟨4,16,0,0,0,0⟩,⟨6,64,0,446,0,0⟩,⟨16,128,0,0,0,0⟩],[1,0,1,0,1,2,4,0,1,2,4]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch12Passed : cutBatch12.all CutRow.check = true := by decide +kernel
private def cutBatch13 : List CutRow := [
⟨([(0,4),(2,5),(4,0)],424),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,16,0,0,0,0⟩,⟨4,16,0,0,0,0⟩,⟨53,128,0,383,0,0⟩],[2,4]⟩)⟩,
⟨([(0,4),(2,5),(4,0)],368),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,128,0,0,0,0⟩,⟨4,128,0,0,0,0⟩,⟨16,133,495,0,0,0⟩],[0,7]⟩)⟩,
⟨([(0,4),(2,5),(4,0)],480),[158,77,467,3,133,128,6,53,4],[353,434,44,452,322,327,57,10,59],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,16,0,0,0,0⟩,⟨4,16,0,0,0,0⟩,⟨53,128,0,383,0,0⟩],[0,4]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch13Passed : cutBatch13.all CutRow.check = true := by decide +kernel
private def cutBatch14 : List CutRow := [
⟨([(0,4),(1,0),(3,5)],482),[158,13,147,67,453,128,24,53,16],[353,498,364,388,2,327,39,10,47],(.shared ⟨[⟨0,[265,0]⟩,⟨4,[336,4]⟩],[1399,0,4,0,4,0,4,0,0,4,0,4,0,0,4,0,4,0,4,4,0,4,0,4,0,0,0,4,0,0,4,4,0,4,4,0,4,0,4,0,0,4,4,0,0,2,0,4,0,0,4,0,0,2,4,0,2,0,4,0,4,0,0,4,4,0,0,2,4,0,0,0,2,4,0,4,0,0,4,4,0,4,0,4,0,0,4,0,4,0,0,4,0,4,0,4,4,0,4,0,4,0,0,0,4,0,0,4,4,0,4,4,0,4,0,4,0,0,4,4,0,0,2,0,4,0,0,4,0,0,2,4,0,2,0,4,0,4,0,0,4,4,0,0,2,4,0,0,0,2,4,0,4,0,0,4,4,0,4,0,0,0,4,0,4,0,0,0,2,0,4,0,0,0,4,0,4,0,0,0,2,0,4,0,2,0,2,4,0,2,0,2,4,0,4,0,4,4,0,4,0,4,0,0,0,4,0,4,0,0,4,0,4,0,4,4,0,4,0,4,0,0,0,4,0,4,0,0,4,0,4,0,4,0,4,4,0,4,0,4]⟩)⟩,
⟨([(0,4),(1,0),(3,5)],354),[158,13,147,67,453,128,24,53,16],[353,498,364,388,2,327,39,10,47],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,128,0,0,0,0⟩,⟨2,13,493,0,0,0⟩,⟨4,128,0,0,0,0⟩],[0,2]⟩)⟩,
⟨([(0,4),(1,0),(3,5)],356),[158,13,147,67,453,128,24,53,16],[353,498,364,388,2,327,39,10,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,8,0,0,0,0⟩,⟨2,8,0,0,0,0⟩,⟨4,147,507,0,0,0⟩],[0,1]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch14Passed : cutBatch14.all CutRow.check = true := by decide +kernel
private def cutBatch15 : List CutRow := [
⟨([(0,4),(1,0),(3,5)],312),[158,13,147,67,453,128,24,53,16],[353,498,364,388,2,327,39,10,47],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,128,0,0,0,0⟩,⟨4,128,0,0,0,0⟩,⟨16,453,495,0,0,0⟩],[2,7]⟩)⟩,
⟨([(0,4),(1,0),(3,5)],424),[158,13,147,67,453,128,24,53,16],[353,498,364,388,2,327,39,10,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨8,67,503,0,0,0⟩,⟨53,128,0,383,0,0⟩],[0,1]⟩)⟩,
⟨([(0,4),(1,0),(3,5)],480),[158,13,147,67,453,128,24,53,16],[353,498,364,388,2,327,39,10,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨53,128,0,383,0,0⟩],[0,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch15Passed : cutBatch15.all CutRow.check = true := by decide +kernel
private def cutBatch16 : List CutRow := [
⟨([(0,4),(1,0),(3,5),(5,1)],138),[118,21,99,112,11,205,45,32],[137,234,156,143,196,2,18,31],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,64,0,0,0,0⟩,⟨2,21,221,0,0,0⟩,⟨4,64,0,0,0,0⟩],[0,2]⟩)⟩,
⟨([(0,4),(1,0),(2,5)],482),[158,13,83,131,453,128,20,57,16],[353,498,428,324,2,327,43,6,47],(.shared ⟨[⟨0,[265,0]⟩,⟨4,[336,4]⟩],[1399,0,4,0,4,0,4,0,0,4,0,4,0,0,4,0,4,0,4,4,0,4,0,4,0,0,0,4,0,0,4,4,0,4,4,0,4,0,4,0,0,4,4,0,0,4,0,4,0,0,4,0,0,4,4,0,4,0,4,0,4,0,0,4,4,0,0,4,4,0,0,0,4,4,0,4,0,0,4,4,0,4,0,4,0,0,4,0,4,0,0,4,0,4,0,4,4,0,4,0,4,0,0,0,4,0,0,4,4,0,4,4,0,4,0,4,0,0,4,4,0,0,4,0,4,0,0,4,0,0,4,4,0,4,0,4,0,4,0,0,4,4,0,0,4,4,0,0,0,4,4,0,4,0,0,4,4,0,4,0,0,0,4,0,4,0,0,0,4,0,4,0,0,0,4,0,4,0,0,0,4,0,4,0,4,0,4,4,0,4,0,4,4,0,4,0,4,4,0,4,0,4,0,0,0,4,0,4,0,0,4,0,4,0,4,4,0,4,0,4,0,0,0,4,0,4,0,0,4,0,4,0,4,0,4,4,0,4,0,4]⟩)⟩,
⟨([(0,4),(1,0),(2,5)],354),[158,13,83,131,453,128,20,57,16],[353,498,428,324,2,327,43,6,47],(.cut ⟨[⟨1,8,0,0,0,0⟩,⟨1,128,0,0,0,0⟩,⟨2,13,493,0,0,0⟩,⟨8,128,0,0,0,0⟩],[0,3]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch16Passed : cutBatch16.all CutRow.check = true := by decide +kernel
private def cutBatch17 : List CutRow := [
⟨([(0,4),(1,0),(2,5)],420),[158,13,83,131,453,128,20,57,16],[353,498,428,324,2,327,43,6,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,8,0,0,0,0⟩,⟨2,8,0,0,0,0⟩,⟨4,83,507,0,0,0⟩,⟨57,128,0,383,0,0⟩],[0,1]⟩)⟩,
⟨([(0,4),(1,0),(2,5)],360),[158,13,83,131,453,128,20,57,16],[353,498,428,324,2,327,43,6,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨8,131,503,0,0,0⟩],[0,1]⟩)⟩,
⟨([(0,4),(1,0),(2,5)],480),[158,13,83,131,453,128,20,57,16],[353,498,428,324,2,327,43,6,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,8,0,0,0,0⟩,⟨2,8,0,0,0,0⟩,⟨57,128,0,383,0,0⟩],[0,3]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch17Passed : cutBatch17.all CutRow.check = true := by decide +kernel
private def cutBatch18 : List CutRow := [
⟨([(0,4),(1,2),(3,5)],298),[94,53,83,193,391,2,13,24,16],[417,458,428,262,64,453,50,39,47],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,16,0,0,0,0⟩,⟨2,53,509,0,0,0⟩,⟨4,16,0,0,0,0⟩,⟨8,193,503,0,0,0⟩],[0,2]⟩)⟩,
⟨([(0,4),(1,2),(3,5)],482),[94,53,83,193,391,2,13,24,16],[417,458,428,262,64,453,50,39,47],(.shared ⟨[⟨0,[81,0]⟩,⟨4,[304,4]⟩],[1495,0,4,4,0,4,0,0,4,0,4,0,4,0,0,0,0,4,4,4,4,0,0,0,4,0,0,0,4,4,0,4,4,0,0,4,0,4,0,0,4,4,0,0,2,4,0,0,0,2,4,0,4,0,0,4,4,4,0,0,2,0,4,0,4,0,0,4,0,4,0,0,4,0,0,2,4,2,0,4,4,0,4,0,0,4,0,4,0,4,0,0,0,0,4,4,4,4,0,0,0,4,0,0,0,4,4,0,4,4,0,0,4,0,4,0,0,4,4,0,0,2,4,0,0,0,2,4,0,4,0,0,4,4,4,0,0,2,0,4,0,4,0,0,4,0,4,0,0,4,0,0,2,4,2,0,4,4,0,0,0,2,0,0,4,0,0,0,4,4,0,0,0,2,0,0,4,0,0,0,4,0,0,2,4,2,0,0,2,4,2,0,4,4,0,4,0,0,4,0,4,0,4,4,4,0,0,4,0,0,0,4,0,4,0,0,4,0,4,0,4,4,4,0,0,4,0,0,0,0,4,4,0,0,4,4,4,0,0,4]⟩)⟩,
⟨([(0,4),(1,2),(3,5)],418),[94,53,83,193,391,2,13,24,16],[417,458,428,262,64,453,50,39,47],(.cut ⟨[⟨1,4,0,0,0,0⟩,⟨1,16,0,0,0,0⟩,⟨2,53,509,0,0,0⟩,⟨4,16,0,0,0,0⟩],[0,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch18Passed : cutBatch18.all CutRow.check = true := by decide +kernel
private def cutBatch19 : List CutRow := [
⟨([(0,4),(1,2),(3,5)],420),[94,53,83,193,391,2,13,24,16],[417,458,428,262,64,453,50,39,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,16,0,0,0,0⟩,⟨2,16,0,0,0,0⟩,⟨4,83,507,0,0,0⟩],[0,1]⟩)⟩,
⟨([(0,4),(1,2),(3,5)],312),[94,53,83,193,391,2,13,24,16],[417,458,428,262,64,453,50,39,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨16,391,495,0,0,0⟩],[1,2]⟩)⟩,
⟨([(0,4),(1,2),(3,5)],480),[94,53,83,193,391,2,13,24,16],[417,458,428,262,64,453,50,39,47],(.cut ⟨[⟨1,2,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨2,4,0,0,0,0⟩,⟨13,64,0,431,0,0⟩],[0,2]⟩)⟩]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem cutBatch19Passed : cutBatch19.all CutRow.check = true := by decide +kernel

private def cutRows := cutBatch0 ++ cutBatch1 ++ cutBatch2 ++ cutBatch3 ++ cutBatch4 ++ cutBatch5 ++ cutBatch6 ++ cutBatch7 ++ cutBatch8 ++ cutBatch9 ++ cutBatch10 ++ cutBatch11 ++ cutBatch12 ++ cutBatch13 ++ cutBatch14 ++ cutBatch15 ++ cutBatch16 ++ cutBatch17 ++ cutBatch18 ++ cutBatch19
private theorem cutsChecked : cutRows.all CutRow.check = true := by
  simp only [cutRows,List.all_append,cutBatch0Passed,cutBatch1Passed,cutBatch2Passed,cutBatch3Passed,cutBatch4Passed,cutBatch5Passed,cutBatch6Passed,cutBatch7Passed,cutBatch8Passed,cutBatch9Passed,cutBatch10Passed,cutBatch11Passed,cutBatch12Passed,cutBatch13Passed,cutBatch14Passed,cutBatch15Passed,cutBatch16Passed,cutBatch17Passed,cutBatch18Passed,cutBatch19Passed,Bool.and_self]
def residualCases : List EndpointCase := [([(0,4),(3,5),(4,0)],306),([(0,4),(3,5),(4,0)],354),([(0,4),(3,5),(4,0)],312),([(0,4),(3,5),(4,0)],408),([(0,4),(3,5),(4,0)],456),([(0,4),(2,2),(4,0)],170),([(0,4),(2,2),(4,0)],418),([(0,4),(2,2),(4,0)],480),([(0,4),(2,5),(4,0)],456),([(0,4),(1,0),(3,5)],450),([(0,4),(1,0),(2,5)],450),([(0,4),(1,2),(3,5)],450)]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem allListed : cases.all (fun k => (cutRows.map CutRow.key).contains k || residualCases.contains k) = true := by decide +kernel
theorem twelveResidual {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
    (cap : S.excess ≤ 5) : (K.matching,K.numbered.unbranchMask) ∈ residualCases := by
  have listed := List.all_eq_true.mp allListed _ (coversAll K cap)
  simp only [Bool.or_eq_true,List.contains_iff_mem] at listed
  rcases listed with covered | residual
  · obtain ⟨r,hr,e⟩ := List.mem_map.mp covered
    exact (r.contradicts K cap e (List.all_eq_true.mp cutsChecked _ hr)).elim
  · exact residual
end Board124213Screen.Target
namespace Board124213Screen
open SparseFoundation

namespace Target

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset

abbrev Table (i j : Fin 6) : Bool := Nat.testBit 5340740645 (6 * i.val + j.val)

private theorem raw_iff {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    {w : Wire 12 C} : w ∈ (toOrdered 12 C mono binary).input ↔ w.val < 12 := by
  change w ∈ univ.filter (fun x : Wire 12 C => x.val < 12) ↔ _
  simp

private theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    (v : Fin 12) : inputLift C v ∈ (toOrdered 12 C mono binary).input :=
  raw_iff.mpr v.isLt

private theorem raw_inputs_count {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C} :
    (toOrdered 12 C mono binary).input.card = 12 := by
  have e : (toOrdered 12 C mono binary).input = (univ : Finset (Fin 12)).image (inputLift C) := by
    ext w
    rw [raw_iff, mem_image]
    simp only [mem_univ, true_and]
    exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩, fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
  rw [e,card_image_of_injective]
  · simp
  · exact fun _ _ eq => Fin.ext (congrArg (fun w : Wire 12 C => w.val) eq)

private def targetWord : BitVec 36 := 5340740645

private def roots : List (BitVec 36) :=
  [63, 4032, 258048, 16515072, 1056964608, 67645734912,
    1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

private def atSample (p : Fin 36) (i : Fin 12) : Bool :=
  decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)

private def sample (r c : Fin 6) : Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩

private theorem reprBit : ∀ (r c : Fin 6),
    Group4.Sized.readBit (sample r c).val targetWord = Table r c := by decide +kernel

private theorem filters_at : ∀ (r c : Fin 6), List.ofFn (atSample (sample r c)) = oneEach r c := by
  decide +kernel

private theorem rootsRead : ∀ p : Fin 36,
    roots.map (Group4.Sized.readBit p.val) = List.ofFn (atSample p) := by decide +kernel

private theorem sampleHits (p : Fin 36) : ∃ (r c : Fin 6), sample r c = p := by
  let r : Fin 6 := ⟨p.val / 6,by omega⟩
  let c : Fin 6 := ⟨p.val % 6,by omega⟩
  refine ⟨r,c,Fin.ext ?_⟩
  change 6*(p.val/6)+p.val % 6 = p.val
  omega

private theorem exactSamples {C : Circuit} :
    Group4.Sized.represents atSample targetWord C ↔ Represents Table C := by
  constructor
  · intro good r c
    have value := good (sample r c)
    rwa [filters_at,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩ := sampleHits p
    rw [filters_at,reprBit]
    exact good r c

private theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents Table C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents Table D ∧ D.size ≤ C.size ∧
      earlierBinary 12 D ∧ D.output + 1 = 12+D.size ∧
      ∀ E : Circuit, Monotone2 E → Represents Table E → D.size ≤ E.size := by
  obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
    Group4.Sized.normalizeSamples atSample roots (by decide +kernel) rootsRead targetWord
      (by decide +kernel) h (exactSamples.mpr correct)
  exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
    fun E hm hr => best E hm (exactSamples.mpr hr)⟩

namespace InputProof

open Group4.Fanout.OrderedBridge PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents Finset

private theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
    (no : ∀ t, v ∉ D.parents t) {P Q : Finset (Fin N)}
    (same : ∀ w, w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w, w ≠ v → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h : w ∈ D.input
    · rw [D.inputValue _ _ h, D.inputValue _ _ h, decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu
      exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))

private theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12 + C.size)
    (rep : Represents A C)
    (rowOff : ∀ r, ∃ c, A r c = false) (colOff : ∀ c, ∃ r, A r c = false)
    (rowOn : ∀ r, ∃ c, A r c = true) (colOn : ∀ c, ∃ r, A r c = true)
    (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
    ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  let D := toOrdered 12 C hm hs
  let v : Wire 12 C := ⟨w,by omega⟩
  let o : Wire 12 C := ⟨C.output,ho⟩
  have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
  have one := output_singleton_false hm hs ho rep rowOff colOff
  by_contra! hn
  have no : ∀ t, v ∉ D.parents t := by
    intro t hit
    have ht : ¬ t.val < 12 := by
      intro h
      rw [D.inputParents _ (raw_mem t h)] at hit
      simp at hit
    have hit' := physical_parent (hm := hm) (hs := hs) hit
    have lim := t.isLt
    change t.val < 12 + C.gates.length at lim
    exact hn _ (by omega) hit'
  have compare (a b : Wire 12 C) (h1 : v = a) :
      D.value {a,b} o = D.value {b} o := by
    apply value_ignore D no _ o ne
    intro u hu
    have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
    simp [ux]
  by_cases r : w < 6
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift C j) (raw_mem _ (by simp [colLift,inputLift]; omega))
    have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift C i) (raw_mem _ (by simp [rowLift,inputLift]; omega))
    have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
    have same := compare (colLift C j) (rowLift C i) e
    have perm : ({colLift C j, rowLift C i} : Finset (Wire 12 C)) =
        {rowLift C i, colLift C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

end InputProof

def ResidualClassified : Prop := ∀ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
  (K : Realization S), S.excess ≤ 5 → (K.matching,K.numbered.unbranchMask) ∈ residualCases →
  ∃ fam ∈ Board124213ProducerOrders.families, (Board124213ProducerWires.chronological K).Perm fam

set_option maxHeartbeats 800000 in
theorem lower (classify : ResidualClassified) {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) : 17 ≤ C.size := by
  obtain ⟨D, legal, answer, size, binary, last, minimal⟩ := normal mono rep
  have used : ∀ w < 12 + D.size, w ≠ D.output →
      ∃ j < D.gates.length, w ∈ (gateAt D j).inputs := by
    refine NoDeadWire.all_used_of_minimal legal binary last (P := Represents Table) ?_ ?_ ?_
    · exact InputProof.every_input legal binary (by omega) answer
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro E same r c
      exact (same _ (by simp [oneEach])).symm.trans (answer r c)
    · intro E hm _ _ hE
      exact minimal E hm hE
  let S := toSparse legal binary last used answer (by decide +kernel) (by decide +kernel)
  let K : Realization S := {
    wire := inputLift D
    wire_input := lifted_input
    table_agreement := by
      intro r c
      change (toOrdered 12 D legal binary).value {rowLift D r,colLift D c}
        ⟨D.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
      rw [output_on_pair legal binary, answer r c]
      rfl
  }
  have bound : 5 < S.excess := by
    by_contra! small
    obtain ⟨fam,hf,hp⟩ := classify K small (twelveResidual K small)
    rcases List.mem_cons.mp hf with rfl | covered
    · have injective : Function.Injective K.wire :=
        fun _ _ h => Fin.ext (congrArg (fun w : Wire 12 D => w.val) h)
      have reading := Board124213ProducerWires.output_reading K
      have gates := Case26DonorAdapter.case26_option23_lower K injective reading hp
      change 17 ≤ (Finset.univ \ (toOrdered 12 D legal binary).input).card at gates
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, raw_inputs_count] at gates
      have count := S.excess_count (by omega : 0 < 12 + D.size)
      rw [raw_inputs_count] at count
      omega
    · exact Board124213ProducerWires.impossible K fam covered hp
  have count := S.excess_count (by omega : 0 < 12 + D.size)
  rw [raw_inputs_count] at count
  omega

end Target
end Board124213Screen

namespace Board124213ProducerNormalForm

open SparseFoundation.Group4.Fanout
open Finset

variable {N : Nat} (D : OrderedCircuit N)

def literal (w : Fin N) (P : Finset (Fin N)) : Prop :=
  ∃ x ∈ D.input, x ∈ P ∧ D.value {x} w = true

def readings (T P : Finset (Fin N)) : Finset (Fin N) :=
  T.filter fun v => D.value P v = true

def localMono (T : Finset (Fin N)) (w : Fin N) (f : Finset (Fin N) → Prop) : Prop :=
  ∀ A B, (∀ e ∈ T, e ≤ w → e ∈ A → e ∈ B) → f A → f B

def AllProducers (T : Finset (Fin N)) : Prop :=
  ∀ w ∉ D.input, w ∉ T → D.isOr w = false → ∀ v ∈ D.parents w,
    ∀ x ∈ D.input, D.value {x} v = false

private theorem literal_mono {w : Fin N} {P : Finset (Fin N)} (h : literal D w P) :
    D.value P w = true := by
  obtain ⟨x,_,inP,yes⟩ := h
  exact D.value_mono (singleton_subset_iff.mpr inP) w yes

private theorem literal_or {w : Fin N} (input : w ∉ D.input) (form : D.isOr w = true)
    {P : Finset (Fin N)} : literal D w P ↔ ∃ v ∈ D.parents w, literal D v P := by
  constructor
  · rintro ⟨x,hx,xP,on⟩
    rw [D.gateValue _ _ input] at on
    simp [form] at on
    obtain ⟨v,hv,yes⟩ := on
    exact ⟨v,hv,x,hx,xP,yes⟩
  · rintro ⟨v,hv,x,hx,xP,on⟩
    refine ⟨x,hx,xP,?_⟩
    rw [D.gateValue _ _ input]
    simpa [form] using (show ∃ t ∈ D.parents w, D.value {x} t = true from ⟨v,hv,on⟩)

theorem normalForm (T : Finset (Fin N)) (complete : AllProducers D T) (w : Fin N) :
    ∃ f : Finset (Fin N) → Prop, localMono T w f ∧ ¬ f ∅ ∧
      ∀ P, D.value P w = true ↔ literal D w P ∨ f (readings D T P) := by
  classical
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases inp : w ∈ D.input
    · refine ⟨fun _ => False,fun _ _ _ h => h,id,?_⟩
      intro P
      constructor
      · intro on
        have xP : w ∈ P := by simpa [D.inputValue _ _ inp] using on
        exact Or.inl ⟨w,inp,xP,by simp [D.inputValue _ _ inp]⟩
      · rintro (raw | elim)
        · exact literal_mono D raw
        · exact elim.elim
    by_cases name : w ∈ T
    · refine ⟨fun A => w ∈ A,fun _ _ h x => h w name le_rfl x,by simp,?_⟩
      intro P
      simp only [readings,mem_filter,name,true_and]
      exact ⟨Or.inr, fun h => h.elim (literal_mono D) id⟩
    let f (v : Fin N) (hv : v ∈ D.parents w) := (ih v (D.earlier hv)).choose
    have spec (v : Fin N) (hv : v ∈ D.parents w) := (ih v (D.earlier hv)).choose_spec
    have mono {A B : Finset (Fin N)} (agree : ∀ e ∈ T, e ≤ w → e ∈ A → e ∈ B)
        (v : Fin N) (hv : v ∈ D.parents w) : f v hv A → f v hv B :=
      (spec v hv).1 _ _ (fun e he bound => agree e he (bound.trans (D.earlier hv).le))
    cases form : D.isOr w
    · let G (A : Finset (Fin N)) := ∀ v, (hv : v ∈ D.parents w) → f v hv A
      refine ⟨G,fun _ _ agree all v hv => mono agree v hv (all v hv),?_,?_⟩
      · obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard w inp]; decide : 0 < (D.parents w).card)
        intro all
        exact (spec v hv).2.1 (all v hv)
      · intro P
        constructor
        · intro on
          rw [D.gateValue _ _ inp] at on
          simp [form] at on
          right
          intro v hv
          rcases ((spec v hv).2.2 P).mp (on v hv) with raw | term
          · obtain ⟨x,xin,_,yes⟩ := raw
            rw [complete w inp name form v hv x xin] at yes
            contradiction
          · exact term
        · rintro (raw | all)
          · exact literal_mono D raw
          · rw [D.gateValue _ _ inp]
            simp [form]
            exact fun v hv => ((spec v hv).2.2 P).mpr (Or.inr (all v hv))
    · let G (A : Finset (Fin N)) := ∃ v, ∃ hv : v ∈ D.parents w, f v hv A
      refine ⟨G,?_,?_,?_⟩
      · rintro A B agree ⟨v,hv,term⟩
        exact ⟨v,hv,mono agree v hv term⟩
      · rintro ⟨v,hv,h⟩
        exact (spec v hv).2.1 h
      · intro P
        constructor
        · intro on
          rw [D.gateValue _ _ inp] at on
          simp [form] at on
          obtain ⟨v,hv,yes⟩ := on
          rcases ((spec v hv).2.2 P).mp yes with raw | term
          · exact Or.inl ((literal_or D inp form).mpr ⟨v,hv,raw⟩)
          · exact Or.inr ⟨v,hv,term⟩
        · rintro (raw | ⟨v,hv,term⟩)
          · exact literal_mono D raw
          · rw [D.gateValue _ _ inp]
            simp [form]
            exact ⟨v,hv,((spec v hv).2.2 P).mpr (Or.inr term)⟩

end Board124213ProducerNormalForm

namespace Board124213Coverage
open SparseFoundation.Group4
open CutCheck

private theorem noDouble {cap : List Nat} (M : Model cap)
    {g v : Nat} {o : Bool} (a : M.side g v o = true)
    (b : M.side g v (!o) = true) : False := by
  cases o
  · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
  · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)

private theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) : Paints M (CutCheck.flip c) g (!o) := by
  refine ⟨h.right,?_,h.forbidsRight,?_⟩
  · simpa [CutCheck.flip] using h.left
  · simpa [CutCheck.flip] using h.forbidsLeft

private theorem noOverlap {p q : Nat}
    (separate : ∀ v, p.testBit v = true → q.testBit v = true → False) :
    p &&& q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)

private theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
    (pa : Bare a) (pb : Bare b) : ∃ r, merge a b = some r ∧ Bare r ∧ Paints M r g o := by
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  have all : Paints M r g o := by
    constructor
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.left v) (hb.left v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.right v) (hb.right v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
  have cross : r.posA &&& r.posB = 0 := noOverlap
    (fun v x y => noDouble M (all.left v x) (all.right v y))
  have absentA : r.posA &&& r.negA = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
  have absentB : r.posB &&& r.negB = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
        (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
      then none else some r) = some r
    simp [cross,absentA,absentB,pa.1,pa.2]
  · simp [r,Bare,pa.1,pa.2,pb.1,pb.2]

private theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (duplicated : ¬(l.map f).Nodup) :
    ∃ pre mid post a b, l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b := by
  induction l with
  | nil => exact False.elim (duplicated List.nodup_nil)
  | cons a old ih =>
    by_cases ha : f a ∈ old.map f
    · obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
      obtain ⟨mid,post,form⟩ := List.append_of_mem inB
      exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
    · have rest : ¬List.Nodup (old.map f) := by
        intro yes
        exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
      obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
      exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩

def Identified {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
  ∃ code : Cut → Nat × Bool, (board.map (fun c => (code c).1)).Nodup ∧
    ∀ c ∈ board, Bare c ∧ Paints M c (code c).1 (code c).2

def coalesce (board : List Cut) : List (List Cut) :=
  (selectPairs board).flatMap fun (a,b,tail) =>
    [b,CutCheck.flip b].filterMap (fun v => (merge a v).map fun w => canonical (w :: tail))

theorem coalesce_or_distinct {cap : List Nat} {M : Model cap} {board : List Cut}
    (possible : Feasible M board) : Identified M board ∨
    ∃ child ∈ coalesce board, child.length < board.length ∧ Feasible M child := by
  classical
  let code (c : Cut) : Nat × Bool :=
    if hc : c ∈ board then (possible c hc).2.choose else (0,false)
  have paint (c : Cut) (mem : c ∈ board) : Paints M c (code c).1 (code c).2 := by
    simpa [code,mem] using (possible c mem).2.choose_spec
  by_cases sep : (board.map (fun c => (code c).1)).Nodup
  · exact Or.inl ⟨code,sep,fun c m => ⟨(possible c m).1,paint c m⟩⟩
  right
  obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision _ _ sep
  let tail := pre ++ mid ++ post
  have ma : a ∈ board := by simp [shape]
  have mb : b ∈ board := by simp [shape]
  have rest {v : Cut} (h : v ∈ tail) : v ∈ board := by simp [tail] at h; simp [shape]; tauto
  have common : ∃ z ∈ [b,CutCheck.flip b], Bare z ∧ Paints M z (code a).1 (code a).2 := by
    by_cases eq : (code a).2 = (code b).2
    · exact ⟨b,by simp,(possible b mb).1,same.symm ▸ eq.symm ▸ paint b mb⟩
    · have opp : (!(code b).2) = (code a).2 := by cases A : (code a).2 <;> cases B : (code b).2 <;> simp_all
      exact ⟨CutCheck.flip b,by simp,⟨(possible b mb).1.2,(possible b mb).1.1⟩,
        same.symm ▸ opp ▸ paintedFlip (paint b mb)⟩
  obtain ⟨z,mz,bare,pz⟩ := common
  obtain ⟨w,mer,bw,pw⟩ := paintedMerge (paint a ma) pz (possible a ma).1 bare
  refine ⟨canonical (w::tail),List.mem_flatMap.mpr ⟨(a,b,tail),?_,?_⟩,?_,?_⟩
  · rw [shape]
    exact selectPairs_complete pre mid post a b
  · apply List.mem_filterMap.mpr
    exact ⟨z,mz,by simpa [mer]⟩
  · have ins (x : Cut) (l : List Cut) : (CutCheck.insert x l).length = l.length + 1 := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        unfold CutCheck.insert; split <;> simp [ih]
    have can (l : List Cut) : (canonical l).length = l.length := by
      induction l with
      | nil => rfl
      | cons a l ih => simpa [canonical,ins] using ih
    simp [can,shape,tail,List.length_append]
    omega
  · apply feasible_canonical
    intro c mc
    rcases List.mem_cons.mp mc with rfl|h
    · exact ⟨bw,code a,pw⟩
    · exact possible c (rest h)

def closure : Nat → List Cut → List (List Cut)
  | 0,b => [b]
  | n+1,b => b :: (coalesce b).flatMap (closure n)

theorem closure_identified {cap : List Nat} {M : Model cap} {board : List Cut} (p : Feasible M board)
    {fuel : Nat} (room : board.length ≤ fuel) : ∃ b ∈ closure fuel board, Identified M b := by
  induction fuel generalizing board with
  | zero =>
    have z : board = [] := List.length_eq_zero_iff.mp (by omega)
    subst board
    exact ⟨[],by simp [closure],fun c => (0,false),by simp,by simp⟩
  | succ n ih =>
    rcases coalesce_or_distinct p with distinct|⟨child,mc,smaller,g⟩
    · exact ⟨board,List.mem_cons_self,distinct⟩
    · obtain ⟨r,mr,codes⟩ := ih g (by omega)
      exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mc,mr⟩),codes⟩

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open CutCheck

def overloaded (cap : List Nat) (b : List Cut) : Option Nat :=
  ((List.range cap.length).filter fun v => excessAt cap b v != 0).foldl (fun best v =>
    match best with
    | none => some v
    | some w => if (CutCheck.next v b).length < (CutCheck.next w b).length then some v else best) none

def fits (cap : List Nat) : Nat → List Cut → List (List Cut)
  | 0,b => [b]
  | n+1,b =>
    match overloaded cap b with
    | none => [b]
    | some v =>
      if excessAt cap b v = 0 then [b] else
        (CutCheck.next v b).flatMap (fun c => fits cap n (canonical c))

theorem fits_cover {cap : List Nat} (M : Model cap) {b : List Cut} (p : Feasible M b)
    (n : Nat) : ∃ q ∈ fits cap n b, Feasible M q := by
  induction n generalizing b with
  | zero => exact ⟨b,by simp [fits],p⟩
  | succ n ih =>
    cases over : overloaded cap b with
    | none => exact ⟨b,by simp [fits,over],p⟩
    | some v =>
      by_cases zero : excessAt cap b v=0
      · exact ⟨b,by simp [fits,over,zero],p⟩
      obtain ⟨child,mem,possible⟩ := stepCovers M p (Nat.pos_of_ne_zero zero)
      obtain ⟨out,survives,good⟩ := ih (feasible_canonical possible)
      refine ⟨out,?_,good⟩
      simp only [fits,over,zero,if_false]
      exact List.mem_flatMap.mpr ⟨child,mem,survives⟩

def firstStep (cap : List Nat) (b : List Cut) : List (List Cut) :=
  match overloaded cap b with
  | none => [b]
  | some v => if excessAt cap b v = 0 then [b] else (CutCheck.next v b).map canonical

theorem firstStep_cover {cap : List Nat} (M : Model cap) {b : List Cut} (possible : Feasible M b) :
    ∃ c ∈ firstStep cap b, Feasible M c := by
  unfold firstStep
  split
  · exact ⟨b,by simp,possible⟩
  · split
    · exact ⟨b,by simp,possible⟩
    · rename_i x h
      obtain ⟨c,hc,feas⟩ := stepCovers M possible (Nat.pos_of_ne_zero h)
      exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,feasible_canonical feas⟩

def frontier (cap : List Nat) : Nat → List (List Cut) → List (List Cut)
  | 0,bs => bs
  | k+1,bs =>
    let next := (bs.flatMap (firstStep cap)).eraseDups
    if next == bs then bs else frontier cap k next

theorem frontier_cover {cap : List Nat} (M : Model cap) (k : Nat) {bs : List (List Cut)}
    (candidate : ∃ b ∈ bs, Feasible M b) : ∃ c ∈ frontier cap k bs, Feasible M c := by
  induction k generalizing bs with
  | zero => exact candidate
  | succ k ih =>
    unfold frontier
    dsimp only
    split
    · exact candidate
    · obtain ⟨b,hb,possible⟩ := candidate
      obtain ⟨c,hc,feas⟩ := firstStep_cover M possible
      exact ih ⟨c,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨b,hb,hc⟩),feas⟩

def seeds (cap : List Nat) (b : List Cut) : List (List Cut) :=
  ((frontier cap b.length [canonical b]).flatMap fun q => closure q.length q).eraseDups

theorem seeds_cover {cap : List Nat} (M : Model cap) {b : List Cut} (p : Feasible M b) :
    ∃ q ∈ seeds cap b, Identified M q := by
  obtain ⟨fit,first,possible⟩ := frontier_cover M b.length (bs:=[canonical b])
    ⟨canonical b,by simp,feasible_canonical p⟩
  obtain ⟨q,last,codes⟩ := closure_identified possible (le_refl _)
  exact ⟨q,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨fit,first,last⟩),codes⟩

end Board124213Coverage

namespace Board124213Coverage
open Finset
open SparseFoundation.Group4

theorem extraBound {G V : Type} [DecidableEq G] [DecidableEq V] (vertices : Finset V)
    (extra : Finset G) (seen forced : V → Finset G) (cap : V → Nat)
    (required : ∀ v ∈ vertices, forced v ⊆ seen v)
    (capacity : ∀ v ∈ vertices, (seen v).card ≤ cap v)
    (unused : ∀ v ∈ vertices, Disjoint extra (forced v))
    (active : ∀ w ∈ extra, ∃ v ∈ vertices, w ∈ seen v) :
    extra.card ≤ ∑ v ∈ vertices, (cap v - (forced v).card) := by
  have subset : extra ⊆ vertices.biUnion (fun v => seen v \ forced v) := by
    intro w hit
    obtain ⟨v,mv,on⟩ := active w hit
    exact mem_biUnion.mpr ⟨v,mv,mem_sdiff.mpr ⟨on,fun h => Finset.disjoint_left.mp (unused v mv) hit h⟩⟩
  calc
    _ ≤ _ := card_le_card subset
    _ ≤ ∑ v ∈ vertices, (seen v \ forced v).card := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro v mv
      rw [card_sdiff_of_subset (required v mv)]
      exact Nat.sub_le_sub_right (capacity v mv) _

structure Constraint where
  posL : Nat
  posR : Nat
  pureL : Nat
  pureR : Nat
  negL : Nat
  negR : Nat
deriving DecidableEq

def Constraint.empty : Constraint := ⟨0,0,0,0,0,0⟩

def allows (c : Constraint) (v x : Nat) : Bool :=
  (!c.posL.testBit v || x.testBit 0) && (!c.posR.testBit v || x.testBit 1) &&
  (!c.pureL.testBit v || x == 1) && (!c.pureR.testBit v || x == 2) &&
  (!c.negL.testBit v || x != 1) && (!c.negR.testBit v || x != 2)

def column (v : Nat) : List Constraint → Nat → List (List Nat)
  | [],_ => [[]]
  | c :: more,k =>
    (List.range 4).flatMap fun x =>
      if allows c v x && (x==0 || k>0) then
        (column v more (if x==0 then k else k-1)).map (x :: ·)
      else []

def used : List Nat → Nat
  | [] => 0
  | x::xs => (if x==0 then 0 else 1)+used xs

theorem column_complete {v k : Nat} {rows : List Constraint} {xs : List Nat}
    (fit : List.Forall₂ (fun c x => x < 4 ∧ allows c v x = true) rows xs)
    (budget : used xs ≤ k) : xs ∈ column v rows k := by
  induction fit generalizing k with
  | nil => simp [column]
  | @cons c x cs xs ok tail ih =>
    simp only [used] at budget
    have has : x=0 ∨ k>0 := by by_cases eq : x = 0 <;> simp_all <;> omega
    have rest : used xs ≤ (if x==0 then k else k-1) := by by_cases eq : x = 0 <;> simp_all <;> omega
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_range.mpr ok.1,?_⟩
    have yes : (allows c v x && (x==0 || decide (k>0))) = true := by simpa [ok.2] using has
    simp only [yes,ite_true]
    exact List.mem_map.mpr ⟨xs,ih rest,rfl⟩

def allColumns (rows : List Constraint) : List (Nat × Nat) → List (List (List Nat))
  | [] => [[]]
  | vk::others => (column vk.1 rows vk.2).flatMap fun c =>
    (allColumns rows others).map (c :: ·)

theorem columns_complete {rows : List Constraint} {caps : List (Nat × Nat)} {cs : List (List Nat)}
    (fit : List.Forall₂ (fun vk c => c ∈ column vk.1 rows vk.2) caps cs) :
    cs ∈ allColumns rows caps := by
  induction fit with
  | nil => simp [allColumns]
  | cons ok _ ih =>
    exact List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

def allowedArcs (arcs : List (Nat × Nat)) (cols : List (List Nat)) : Bool :=
  arcs.all fun (i,j) => (cols.getD j []).zip (cols.getD i []) |>.all fun (a,b) =>
    a &&& b == a

def nonemptyRows (m : Nat) (cols : List (List Nat)) : Bool :=
  (List.range m).all fun w => cols.any fun col => col.getD w 0 != 0

def completed (caps : List (Nat × Nat)) (arcs : List (Nat × Nat)) (seed : List Constraint)
    (slack : Nat) : List (List (List Nat)) :=
  (List.range (slack+1)).flatMap fun extra =>
    let rows := seed ++ List.replicate extra Constraint.empty
    (allColumns rows caps).filter (fun mat => allowedArcs arcs mat && nonemptyRows rows.length mat)

theorem completed_cover {caps arcs seed slack extra cs}
    (size : extra ≤ slack)
    (fits : List.Forall₂ (fun vk c => c ∈ column vk.1 (seed ++ List.replicate extra Constraint.empty) vk.2) caps cs)
    (arcsOk : allowedArcs arcs cs = true) (bits : nonemptyRows (seed.length+extra) cs = true) :
    cs ∈ completed caps arcs seed slack := by
  apply List.mem_flatMap.mpr
  refine ⟨extra,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨columns_complete fits,?_⟩⟩
  simpa [arcsOk] using bits

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open CutCheck
open Board124213Screen.Target
open Board124213ProducerOrders

abbrev Arcs := List (Nat × Nat)
def inheritMask (n : Nat) (arcs : Arcs) (bits : Nat) : Nat :=
  bits ||| rootMask n (fun v => arcs.any fun vw => vw.1==v && bits.testBit vw.2)

def term (n : Nat) (arcs : Arcs) (c : Cut) : Constraint :=
  ⟨inheritMask n arcs c.posA,inheritMask n arcs c.posB,c.posA,c.posB,c.negA,c.negB⟩

def actualCap (u : Nat) (arcs : Arcs) (v : Nat) :=
  (if u.testBit v then 1 else 2) + arcs.countP (fun vw=>vw.1==v)

def demand (qs : List Constraint) (v : Nat) := qs.countP (fun c => (c.posL ||| c.posR).testBit v)

def decodeRow (cols : List (List Nat)) (j : Nat) : Pair :=
  (rootMask cols.length (fun v => ((cols.getD v []).getD j 0).testBit 0),
   rootMask cols.length (fun v => ((cols.getD v []).getD j 0).testBit 1))

def knownRaw (m : Finite.Matching) (mask : Nat) : Nat :=
  rootMask 36 fun i => mask.testBit (Finite.locate (classes m) (i/6)) ||
    mask.testBit (Finite.locate (classes m) (6+(i % 6)))

def canonicalPair (p : Pair) : Pair := (min p.1 p.2,max p.1 p.2)

def insertPair (x : Pair) : List Pair → List Pair
  | [] => [x]
  | y::ys => if x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2) then x::y::ys
      else y::insertPair x ys

def sortedFamily (ps : List Pair) : List Pair := ps.foldr insertPair []

theorem insertPair_perm (x : Pair) (ps : List Pair) : (insertPair x ps).Perm (x::ps) := by
  induction ps with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertPair
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)

theorem sortedFamily_perm (ps : List Pair) : (sortedFamily ps).Perm ps := by
  induction ps with
  | nil => exact .refl _
  | cons x tail ih => exact (insertPair_perm x (sortedFamily tail)).trans (List.Perm.cons x ih)

def physical (m : Finite.Matching) (cols : List (List Nat)) : List Pair :=
  let rows := (cols.head?.getD []).length
  sortedFamily ((List.range rows).map fun j =>
    let (a,b) := decodeRow cols j
    canonicalPair (knownRaw m a,knownRaw m b))

def allSupports (m : Finite.Matching) (u : Nat) (arcs : Arcs) (qs : List Cut) : List (List Pair) :=
  let n := (classes m).length
  let tags := qs.map (term n arcs)
  let caps := (List.range n).map (fun v => (v,actualCap u arcs v))
  if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
    caps.any (fun (v,c) => demand tags v > c) then []
  else
    let spare := (caps.map (fun (v,c) => c - demand tags v)).sum
    (completed caps arcs tags spare).map (physical m)

def certifiedSeeds (m : Finite.Matching) (u : Nat) (arcs : Arcs) : List (List Cut) :=
  let n := (classes m).length
  seeds ((List.range n).map (actualCap u arcs)) (rootCuts n (forcedGraph m true) (forcedGraph m false) u)

def screen (m : Finite.Matching) (u : Nat) (arcs : Arcs) : Bool :=
  (certifiedSeeds m u arcs).all fun qs => (allSupports m u arcs qs).all families.contains

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset Board124213Endpoints
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def RawTouch (x g : Fin N) : Prop :=
  D.isOr g = false ∧ ∃ p ∈ D.parents g, D.value {x} p = true

theorem rawGate {x g : Fin N} (hit : RawTouch (D:=D) x g) : g ∉ D.input := by
  intro inp
  obtain ⟨_,p,mem,_⟩ := hit
  simp [D.inputParents g inp] at mem

theorem countsRaw (T : Finset (Fin N)) (sat : S.excess ≤ T.card)
    (forks : ∀ t ∈ T, 2 ≤ D.outdeg t) {x : Fin N} (inp : x ∈ D.input) (gates : Finset (Fin N))
    (hit : ∀ g ∈ gates, RawTouch (D:=D) x g) :
    gates.card ≤ 1+(S.active x ∩ T).card := by
  classical
  let A := S.active x
  let J := gates ∩ A
  let L := leaving D.parents A
  have meets (g : Fin N) (mem : g ∈ J) :
      g ∈ (S.active x).erase x ∧ 2 ≤ (D.parents g ∩ S.active x).card := by
    obtain ⟨mg,inside⟩ := mem_inter.mp mem
    have h := hit g mg
    have notInput := rawGate h
    have neq : g ≠ x := fun eq => notInput (eq ▸ inp)
    have on := S.active_eq.mp inside
    rw [D.gateValue _ _ notInput] at on
    have all : D.parents g ⊆ S.active x := by
      simp [h.1] at on
      intro p mp
      exact S.active_eq.mpr (on p mp)
    exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.parentsCard _ notInput]⟩
  have budget := joinsAndBoundary S T sat forks inp J meets
  have leaves : gates \ A ⊆ L := by
    intro g mg
    obtain ⟨atG,off⟩ := mem_sdiff.mp mg
    obtain ⟨_,p,mp,on⟩ := hit g atG
    simpa [L,leaving] using (show g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
  have less := card_le_card leaves
  have total := Finset.card_sdiff_add_card_inter gates A
  change L.card + (gates ∩ A).card ≤ _ at budget
  omega

theorem unbranchRaw {x g w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
    (hit : RawTouch (D:=D) x g) : g=w := by
  obtain ⟨op,p,mp,on⟩ := hit
  have path := (D.unbranch_singleton inp exit p).mp on
  rcases D.end_or_follow (D.end_spec x) p path with last|⟨q,mq⟩
  · rw [last] at mp
    exact D.unique_user exit.1 mp
  · have eq := D.unique_user mq.1 mp
    rw [eq,mq.2] at op
    contradiction

theorem countsUnbranch {x w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
    (gs : Finset (Fin N)) (h : ∀ g ∈ gs, RawTouch (D:=D) x g) : gs.card ≤ 1 := by
  have sub : gs ⊆ {w} := by intro g mem; simpa using unbranchRaw inp exit (h g mem)
  simpa using Finset.card_le_card sub

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset Board124213Endpoints
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def Trigger (x y : Fin N) : Prop := D.value {x} (D.endWire y)=true

theorem activeAfter {x : Fin N} (inp : x ∈ D.input) (w : Fin N) (on : w ∈ S.active x) :
    D.orPath x w ∨ D.endWire x ≤ w := by
  induction w using (measure (fun y : Fin N => y.val)).wf.induction with
  | h w ih =>
    by_cases eq : w=x
    · exact Or.inl (eq ▸ .refl)
    obtain ⟨p,mem⟩ := S.active_parent inp w on eq
    obtain ⟨mp,act⟩ := mem_inter.mp mem
    rcases ih p (D.earlier mp) act with path | le
    · rcases D.end_or_follow (D.end_spec x) p path with eqEnd|⟨g,hg⟩
      · exact Or.inr (eqEnd ▸ (D.earlier mp).le)
      · exact Or.inl (path.tail ((D.unique_user hg.1 mp) ▸ hg))
    · exact Or.inr (le.trans (D.earlier mp).le)

include S in
theorem triggerOrder {x y : Fin N} (inp : x ∈ D.input)
    (on : Trigger (D:=D) x y) : D.endWire x ≤ D.endWire y := by
  rcases activeAfter S inp _ (S.active_eq.mpr on) with path|le
  · exact le_of_eq (D.paths_join_at_end path (D.end_spec y).1)
  · exact le

theorem triggerTrans {x y z : Fin N} (xy : Trigger (D:=D) x y) (yz : Trigger (D:=D) y z) :
    Trigger (D:=D) x z := by
  by_cases path : D.orPath y (D.endWire z)
  · have eq := D.paths_join_at_end path (D.end_spec z).1
    simpa [Trigger,←eq] using xy
  · have xp : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
    have yp : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
    have agree : D.value {x,y} (D.endWire y) = D.value {x} (D.endWire y) :=
      (D.value_mono xp _ xy).trans xy.symm
    have eq := D.stable_off_end (P:={x,y}) (Q:={x}) (D.end_spec y)
      (fun v _ ne => by simp [ne]) agree path
    exact eq.symm.trans (D.value_mono yp _ yz)

theorem triggerPure {x y p g : Fin N} (xy : Trigger (D:=D) x y)
    (pure : S.OnSide g y p) : D.value {x} p = true :=
  singletonHeredity xy pure.2.1 pure.1 pure.2.2.1

theorem triggeredRaw {x y g : Fin N} (xy : Trigger (D:=D) x y) (hit : RawTouch (D:=D) y g) :
    RawTouch (D:=D) x g := by
  obtain ⟨op,p,mp,on⟩ := hit
  exact ⟨op,p,mp,singletonHeredity xy mp op on⟩

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target
def opportunities (n : Nat) (g z : Finite.Graph) (u : Nat) : Arcs :=
  (List.range n).flatMap fun v => (List.range n).filterMap fun w =>
    if v != w && !u.testBit v && rootEligible n g z u v w then some (v,w) else none
def consistent (arcs : Arcs) : Bool :=
  arcs.all fun (v,w) => !(arcs.contains (w,v)) && arcs.all (fun (x,y) => x != w || arcs.contains (v,y))
def options (m : Finite.Matching) (u : Nat) : List Arcs :=
  (opportunities (classes m).length (forcedGraph m true) (forcedGraph m false) u).sublists.filter consistent

theorem chance {n g z u v w} :
    (v,w) ∈ opportunities n g z u ↔ v<n ∧ w<n ∧ v ≠ w ∧ u.testBit v=false ∧
      rootEligible n g z u v w = true := by
  simp only [opportunities,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨a,ha,b,hb,entry⟩
    split at entry
    next hit =>
      obtain ⟨rfl,rfl⟩ : a=v ∧ b=w := by simpa using entry
      have good := hit
      simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good
      exact ⟨ha,hb,good.1.1,good.1.2,good.2⟩
    next => contradiction
  · rintro ⟨ha,hb,ne,un,eligible⟩
    exact ⟨v,ha,w,hb,by simp [ne,un,eligible]⟩

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
abbrev BranchClass (a : K.Class) := S.Branch (K.numbered.classWire a)
abbrev Activate (a b : K.Class) := Trigger (D:=D) (K.numbered.classWire a) (K.numbered.classWire b)
theorem branching {v : K.Class} : K.numbered.unbranchMask.testBit v.val = false ↔ BranchClass K v := by
  classical
  have bit := K.numbered.unbranch_mask_bit v
  cases h : K.numbered.unbranchMask.testBit v.val <;> simp_all [BranchClass]

theorem eligible {a b : K.Class} (branch : BranchClass K b) (act : Activate K a b) :
    rootEligible (classes K.matching).length (forcedGraph K.matching true) (forcedGraph K.matching false)
      K.numbered.unbranchMask a.val b.val = true := by
  have un : (!K.numbered.unbranchMask.testBit b.val) = true := by
    simp [(branching K).mpr branch]
  apply Bool.and_eq_true_iff.mpr ⟨un,List.all_eq_true.mpr ?_⟩
  intro j mem
  let t : K.Class := ⟨j,List.mem_range.mp mem⟩
  by_cases on : rootEdge (forcedGraph K.matching true) b.val j=true
  · have edge := (K.numbered.graph_bit b t).mp (K.forced_arc_correct (w:=t) on)
    have dom : K.numbered.classAdj a t :=
      S.support_dominates (K.numbered.classWire_raw b) act _ edge
    have ne : a.val ≠ j := by
      intro h
      have eq : a=t := Fin.ext h
      exact S.not_loop (K.numbered.classWire_raw a) (eq ▸ dom)
    have off : rootEdge (forcedGraph K.matching false) a.val j = false := by
      apply Bool.eq_false_iff.mpr
      intro z
      have h := K.forced_arc_correct (label:=false) (v:=a) (w:=t) z
      rw [(K.numbered.graph_bit a t).mpr dom] at h
      contradiction
    simp [on,knownZero,ne,off]
  · simp [on]
noncomputable def actualArcs : Arcs := by
  classical
  let n := (classes K.matching).length
  exact (opportunities n (forcedGraph K.matching true) (forcedGraph K.matching false) K.numbered.unbranchMask).filter fun (v,w) =>
    if vi : v<n then if wi : w<n then decide (Activate K ⟨v,vi⟩ ⟨w,wi⟩) else false else false

theorem actual_arc {a b : K.Class} : (a.val,b.val) ∈ actualArcs K ↔
    a≠b ∧ BranchClass K a ∧ BranchClass K b ∧ Activate K a b := by
  classical
  simp only [actualArcs,List.mem_filter,chance,dif_pos a.isLt,dif_pos b.isLt,decide_eq_true_eq]
  have ua := K.numbered.unbranch_mask_bit a
  have ub := K.numbered.unbranch_mask_bit b
  constructor
  · rintro ⟨⟨_,_,ne,un,el⟩,active⟩
    have notB := (Bool.and_eq_true_iff.mp el).1
    exact ⟨fun eq => ne (congrArg Fin.val eq),(branching K).mp un,(branching K).mp (by simpa using notB),active⟩
  · rintro ⟨ne,ba,bb,act⟩
    exact ⟨⟨a.isLt,b.isLt,fun eq => ne (Fin.ext eq),(branching K).mpr ba,eligible K bb act⟩,act⟩

theorem actual_bounds {v w : Nat} (h : (v,w) ∈ actualArcs K) :
    v < (classes K.matching).length ∧ w < (classes K.matching).length := by
  obtain ⟨ch,_⟩ := List.mem_filter.mp h
  have bounds := chance.mp ch
  exact ⟨bounds.1,bounds.2.1⟩

theorem actual_option : actualArcs K ∈ options K.matching K.numbered.unbranchMask := by
  classical
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_sublists.mpr (List.filter_sublist ..)
  · apply List.all_eq_true.mpr
    rintro ⟨v,w⟩ edge
    obtain ⟨vb,wb⟩ := actual_bounds K edge
    let a : K.Class := ⟨v,vb⟩
    let b : K.Class := ⟨w,wb⟩
    obtain ⟨ne,ba,bb,act⟩ := (actual_arc K (a:=a) (b:=b)).mp edge
    have slt {x y : K.Class} (h : Activate K x y) (diff : x ≠ y) :
        D.endWire (K.numbered.classWire x) < D.endWire (K.numbered.classWire y) :=
      lt_of_le_of_ne (triggerOrder S (K.numbered.classWire_raw x) h)
        (fun eq => diff (K.numbered.classWire_end_injective eq))
    apply Bool.and_eq_true_iff.mpr
    constructor
    · simp only [Bool.not_eq_true',Bool.eq_false_iff]

      intro mem
      obtain ⟨_,_,_,other⟩ := (actual_arc K (a:=b) (b:=a)).mp (List.contains_iff_mem.mp mem)
      exact (not_lt_of_ge (slt act ne).le) (slt other ne.symm)
    · apply List.all_eq_true.mpr
      rintro ⟨x,y⟩ elem
      by_cases eq : x=w
      · subst x
        obtain ⟨_,yb⟩ := actual_bounds K elem
        let c : K.Class := ⟨y,yb⟩
        obtain ⟨diff,_,bc,second⟩ := (actual_arc K (a:=b) (b:=c)).mp elem
        have neq : a ≠ c := by
          intro e
          exact (ne_of_lt ((slt act ne).trans (slt second diff))) (congrArg (fun t : K.Class => D.endWire (K.numbered.classWire t)) e)
        have secondHit := (actual_arc K (a:=a) (b:=c)).mpr ⟨neq,ba,bc,triggerTrans act second⟩
        simpa using (List.contains_iff_mem.mpr secondHit)
      · simp [eq]
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

noncomputable def forkClasses : Finset K.Class := by classical exact univ.filter (BranchClass K)
noncomputable def exits : Finset (Fin N) := (forkClasses K).image (D.endWire ∘ K.numbered.classWire)

theorem allExits {t : Fin N} (m : t ∈ exits K) : 2 ≤ D.outdeg t := by
  classical
  obtain ⟨v,vt,rfl⟩ := mem_image.mp m
  exact (mem_filter.mp vt).2

theorem sixBranches : residualCases.all (fun (m,u) => rootBranchCount (classes m).length u == 5) = true := by decide +kernel

theorem exits_card (bound : S.excess ≤ 5) : (exits K).card = 5 := by
  classical
  let n := (classes K.matching).length
  let p (i : Nat) := !K.numbered.unbranchMask.testBit i
  let marks := (List.range n).filter p
  have eq : marks.toFinset = (forkClasses K).image Fin.val := by
    ext i
    constructor
    · intro h
      have inR := List.mem_filter.mp (List.mem_toFinset.mp h : i ∈ marks)
      let q : K.Class := ⟨i,List.mem_range.mp inR.1⟩
      apply mem_image.mpr
      refine ⟨q,mem_filter.mpr ⟨mem_univ _,(branching K).mp ?_⟩,rfl⟩
      simpa [p,q] using inR.2
    · intro h
      obtain ⟨q,m,rfl⟩ := mem_image.mp h
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr q.isLt,by simp [p,(branching K).mpr (mem_filter.mp m).2]⟩
  have nodup : marks.Nodup := (List.nodup_range (n:=n)).filter _
  have count := beq_iff_eq.mp (List.all_eq_true.mp sixBranches _ (twelveResidual K bound))
  change (List.range n).countP p = 5 at count
  rw [List.countP_eq_length_filter] at count
  change marks.length=5 at count
  rw [←List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ Fin.val_injective] at count
  exact (card_image_of_injective _ K.numbered.classWire_end_injective).trans count

def neighborsAt (m : Finite.Matching) : Bool :=
  let n := (classes m).length
  (List.range n).all fun v => (List.range n).any (rootEdge (forcedGraph m true) v)
private theorem haveNeighbors : residualCases.all (fun p => neighborsAt p.1) = true := by decide +kernel
theorem hasNeighbor (cap : S.excess ≤ 5) (a : K.Class) : ∃ b : K.Class, K.numbered.classAdj a b := by
  have yes := List.all_eq_true.mp haveNeighbors _ (twelveResidual K cap)
  obtain ⟨i,inside,off⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes a.val (List.mem_range.mpr a.isLt))
  let b : K.Class := ⟨i,List.mem_range.mp inside⟩
  exact ⟨b,(K.numbered.graph_bit a b).mp (K.forced_arc_correct (label:=true) (v:=a) (w:=b) off)⟩

theorem rowCapacity (cap : S.excess ≤ 5) (a : K.Class) (gates : Finset (Fin N))
    (hit : ∀ g ∈ gates, RawTouch (D:=D) (K.numbered.classWire a) g) :
    gates.card ≤ actualCap K.numbered.unbranchMask (actualArcs K) a.val := by
  classical
  by_cases ba : BranchClass K a
  · let W : Finset K.Class := (forkClasses K).filter fun b => Activate K a b
    have same : S.active (K.numbered.classWire a) ∩ exits K = W.image (D.endWire ∘ K.numbered.classWire) := by
      ext w
      constructor
      · intro m
        obtain ⟨v,mv,rfl⟩ := mem_image.mp (mem_inter.mp m).2
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
      · intro m
        obtain ⟨v,hv,rfl⟩ := mem_image.mp m
        obtain ⟨f,on⟩ := mem_filter.mp hv
        exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨v,f,rfl⟩⟩
    have within := countsRaw S (exits K) ((exits_card K cap) ▸ cap) (fun _ h => allExits K h)
      (K.numbered.classWire_raw a) gates hit
    rw [same,card_image_of_injective _ K.numbered.classWire_end_injective] at within
    let ls := (actualArcs K).filter fun vw => vw.1==a.val
    have sub : (W.erase a).image (fun b => (a.val,b.val)) ⊆ ls.toFinset := by
      intro p h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨ne,inW⟩ := mem_erase.mp hb
      obtain ⟨br,active⟩ := mem_filter.mp inW
      have arc := (actual_arc K (a:=a) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,active⟩
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨arc,by simp⟩)
    have inject : Function.Injective (fun b : K.Class => (a.val,b.val)) := fun _ _ h => Fin.ext (congrArg Prod.snd h)
    have le := (card_le_card sub).trans ls.toFinset_card_le
    rw [card_image_of_injective _ inject] at le
    have compare : W.card ≤ (W.erase a).card+1 := by
      by_cases ha : a ∈ W <;> simp [ha,Finset.card_erase_of_mem] <;> omega
    unfold actualCap
    rw [(branching K).mpr ba,List.countP_eq_length_filter]
    change gates.card ≤ 2+ls.length
    omega
  · have no : K.numbered.unbranchMask.testBit a.val=true := (K.numbered.unbranch_mask_bit a).mpr ba
    have someNeighbor := hasNeighbor K cap a
    obtain ⟨b,adj⟩ := someNeighbor
    obtain ⟨e,ex⟩ := S.find_and_exit (K.numbered.classWire_raw a) ba (K.numbered.classWire_raw b) adj
    have le := countsUnbranch (K.numbered.classWire_raw a) ex gates hit
    simp [actualCap,no]
    omega

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def capList := (List.range (classes K.matching).length).map (actualCap K.numbered.unbranchMask (actualArcs K))
theorem capAt (a : K.Class) : (capList K).getD a.val 0 =
    actualCap K.numbered.unbranchMask (actualArcs K) a.val := by
  rw [List.getD_eq_getElem _ _ (by simpa [capList] using a.isLt)]
  simp [capList]
noncomputable def exactModel (bound : S.excess ≤ 5) : Model (capList K) where
  side := actualSide S K.numbered.classWire
  opposite := actualSide_opposite S K.numbered.classWire
  capacity := actualSide_capacity S K.numbered.classWire (capList K) (by
    intro v gs hit
    rw [capAt]
    apply rowCapacity K bound v gs
    intro g mem
    obtain ⟨p,h⟩ := hit g mem
    exact ⟨h.1,p,h.2.1,h.2.2.1⟩)
theorem physicalSeed (bound : S.excess ≤ 5) :
    ∃ q ∈ certifiedSeeds K.matching K.numbered.unbranchMask (actualArcs K), Identified (exactModel K bound) q := by
  let rep := K.numbered.classWire
  let neighbor (v : K.Class) := hasNeighbor K bound v
  let G := forcedGraph K.matching true
  let Z := forcedGraph K.matching false
  have on (a b : K.Class) (h : rootEdge G a.val b.val = true) : S.Adj (rep a) (rep b) :=
    (K.numbered.graph_bit a b).mp (K.forced_arc_correct (label:=true) (v:=a) (w:=b) h)
  have off (a b : K.Class) (h : rootEdge Z a.val b.val = true) : ¬ S.Adj (rep a) (rep b) := by
    intro e
    have y := (K.numbered.graph_bit a b).mpr e
    rw [K.forced_arc_correct (label:=false) (v:=a) (w:=b) h] at y
    contradiction
  have weak := rootCuts_feasible S rep K.numbered.classWire_raw K.numbered.classWire_end_injective
    neighbor G Z K.numbered.unbranchMask 5 on off K.numbered.unbranch_mask_bit bound
  apply seeds_cover (exactModel K bound)
  intro c mem
  obtain ⟨bare,code,p⟩ := weak c mem
  exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Board124213Screen.Target
open Board124213ProducerWires (packed bits raw pairWord sides sides_parents)
open Fanout

theorem physical_eq_known (m : Finite.Matching) (b : Nat) :
    Board124213ProducerWires.physical m b = knownRaw m b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [knownRaw,CutCheck.rootMask_bit]
  simp only [Board124213ProducerWires.physical,packed,Board124213ProducerWires.bits_test,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases lt : i < 36
  · have sm : i / 6 < 6 := by omega
    simp [lt,Nat.mod_eq_of_lt sm]
  · simp [lt]

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem raw_known {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false)
    (b : Nat) (bs : ∀ q : K.Class, b.testBit q.val = D.value {K.numbered.classWire q} p) :
    raw K p = knownRaw K.matching b :=
  (Board124213ProducerWires.raw_of_mask K par op b bs).trans (physical_eq_known _ _)

theorem packed_nonzero (f : Fin 6 → Fin 6 → Bool) :
    packed f ≠ 0 ↔ ∃ r c, f r c = true := by
  constructor
  · contrapose!
    intro none
    have eq : f = fun _ _ => false := by funext r c; simpa using none r c
    rw [eq]
    exact Board124213ProducerWires.packed_zero
  · rintro ⟨r,c,yes⟩ no
    let k := 6*r.val+c.val
    have bit := congrArg (fun n : Nat => n.testBit k) no
    have bound : k < 36 := by dsimp [k]; omega
    have rr : (⟨k/6 % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = r := by ext; dsimp [k]; omega
    have cc : (⟨k % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = c := by ext; dsimp [k]; omega
    simp only [packed,Board124213ProducerWires.bits_test,Nat.zero_testBit,bound,
      decide_true,Bool.true_and,rr,cc,yes] at bit
    contradiction

theorem raw_nonzero {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false) :
    raw K p ≠ 0 ↔ ∃ q : K.Class, D.value {K.numbered.classWire q} p = true := by
  rw [raw,packed_nonzero]
  constructor
  · rintro ⟨r,c,on⟩
    simp only [Bool.or_eq_true] at on
    rcases on with a | b
    · exact ⟨_,(Board124213ProducerWires.parent_class_value K par op (Fin.castAdd 6 r)).symm.trans a⟩
    · exact ⟨_,(Board124213ProducerWires.parent_class_value K par op (Fin.natAdd 6 c)).symm.trans b⟩
  · rintro ⟨q,on⟩
    let j := K.classRaw q
    have val : D.value {K.wire j} p = true := on
    by_cases lt : j.val < 6
    · let r := (⟨j.val,lt⟩ : Fin 6)
      have e : Fin.castAdd 6 r = j := Fin.ext rfl
      exact ⟨r,0, Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Realization.row,e] using val))⟩
    · let c := (⟨j.val-6,by have := j.isLt; omega⟩ : Fin 6)
      have e : Fin.natAdd 6 c = j := by apply Fin.ext; simp [c]; omega
      refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
      change D.value {K.wire (Fin.natAdd 6 c)} p = true
      rw [e]
      exact val

theorem producer_iff_touch (g : Fin N) :
    g ∈ Board124213ProducerWires.producers K ↔ ∃ q : K.Class, RawTouch (D:=D) (K.numbered.classWire q) g := by
  simp only [Board124213ProducerWires.producers,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨gate,op,h⟩
    have pr := sides_parents K gate
    rcases h with h | h
    · have hp : (sides K g).1 ∈ D.parents g := by rw [pr]; simp
      obtain ⟨q,on⟩ := (raw_nonzero K hp op).mp h
      exact ⟨q,op,_,hp,on⟩
    · have hp : (sides K g).2 ∈ D.parents g := by rw [pr]; simp
      obtain ⟨q,on⟩ := (raw_nonzero K hp op).mp h
      exact ⟨q,op,_,hp,on⟩
  · rintro ⟨q,h⟩
    have gate := rawGate h
    obtain ⟨op,p,hp,on⟩ := h
    have nz := (raw_nonzero K hp op).mpr ⟨q,on⟩
    refine ⟨gate,op,?_⟩
    rw [sides_parents K gate] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inl nz
    · exact Or.inr nz

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target Board124213ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def chosen (g : Fin N) (o : Bool) : Fin N :=
  let lr := sides K g
  if wireColor D g lr.1 = o then lr.1 else lr.2
theorem chosen_spec {g : Fin N} (inp : g ∉ D.input) (o : Bool) :
    chosen K g o ∈ D.parents g ∧ wireColor D g (chosen K g o) = o ∧
    chosen K g (!o) ≠ chosen K g o ∧ D.parents g = {chosen K g o,chosen K g (!o)} := by
  classical
  let a := (sides K g).1
  let b := (sides K g).2
  have pars : D.parents g={a,b} := sides_parents K inp
  have diff : a ≠ b := by
    intro eq
    have count := D.parentsCard g inp
    simp [pars,eq] at count
  have wa : a ∈ D.parents g := by rw [pars]; simp
  have wb : b ∈ D.parents g := by rw [pars]; simp
  have color := wireColor_other (D:=D) wa wb diff
  change (if wireColor D g a = o then a else b) ∈ D.parents g ∧ _
  cases x : wireColor D g a <;> cases o <;>
    simp [chosen,←show (sides K g).1=a from rfl,←show (sides K g).2=b from rfl] at *
  all_goals first | exact ⟨wa,(by simpa [a] using x),diff.symm,pars⟩ | skip
  all_goals simp_all [a,b,Finset.pair_comm]
  all_goals exact fun e => diff e.symm

theorem pure_eq {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
    actualSide S K.numbered.classWire g.val v.val o = true ↔
      D.value {K.numbered.classWire v} (chosen K g o)=true ∧
      D.value {K.numbered.classWire v} (chosen K g (!o))=false := by
  rw [actualSide_iff]
  have ⟨pa,ca,ne,parents⟩ := chosen_spec K inp o
  have ⟨pb,cb,_,_⟩ := chosen_spec K inp (!o)
  constructor
  · rintro ⟨p,h,code⟩
    have mem := h.2.1
    rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
    have eq : p=chosen K g o := mem.resolve_right (by intro e; rw [e,cb] at code; cases o <;> contradiction)
    subst p
    exact ⟨h.2.2.1,h.2.2.2 _ pb ne⟩
  · rintro ⟨yes,no⟩
    refine ⟨_,⟨op,pa,yes,?_⟩,ca⟩
    intro p mem diff
    rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
    exact (mem.resolve_left diff) ▸ no

def binaryLabel (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 2 else 0)
noncomputable def label (g : Fin N × Bool) (v : K.Class) : Nat :=
  binaryLabel (D.value {K.numbered.classWire v} (chosen K g.1 g.2))
    (D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)))

theorem label_bits (g : Fin N × Bool) (v : K.Class) :
    (label K g v).testBit 0 = D.value {K.numbered.classWire v} (chosen K g.1 g.2) ∧
    (label K g v).testBit 1 = D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) ∧ label K g v < 4 := by
  unfold label
  cases D.value {K.numbered.classWire v} (chosen K g.1 g.2) <;>
    cases D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> decide

theorem pureLabels {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
    (actualSide S K.numbered.classWire g.val v.val o = true ↔ label K (g,o) v = 1) ∧
    (actualSide S K.numbered.classWire g.val v.val (!o) = true ↔ label K (g,o) v = 2) := by
  rw [pure_eq K inp op v o,pure_eq K inp op v (!o)]
  simp only [Bool.not_not,label]
  cases D.value {K.numbered.classWire v} (chosen K g o) <;>
    cases D.value {K.numbered.classWire v} (chosen K g (!o)) <;> decide

theorem labelTouch {g : Fin N × Bool} (inp : g.1 ∉ D.input) (op : D.isOr g.1=false) (v : K.Class) :
    label K g v ≠ 0 ↔ RawTouch (D:=D) (K.numbered.classWire v) g.1 := by
  obtain ⟨pl,_,_,ps⟩ := chosen_spec K inp g.2
  unfold RawTouch label
  simp only [op,true_and,ps,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    by_cases l : D.value {K.numbered.classWire v} (chosen K g.1 g.2)=true
    · exact ⟨_,Or.inl rfl,l⟩
    · refine ⟨_,Or.inr rfl,?_⟩
      cases r : D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> simp_all [binaryLabel]
  · rintro ⟨p,eq,on⟩
    rcases eq with rfl|rfl <;> simp [binaryLabel,on]
    all_goals split <;> decide

theorem inherited {b : Nat} {v : K.Class} {g : Fin N} {p : Fin N}
    (par : p ∈ D.parents g) (op : D.isOr g=false)
    (base : ∀ a : K.Class, b.testBit a.val = true → D.value {K.numbered.classWire a} p = true)
    (yes : (inheritMask (classes K.matching).length (actualArcs K) b).testBit v.val=true) :
    D.value {K.numbered.classWire v} p = true := by
  rcases Bool.or_eq_true_iff.mp (by simpa only [inheritMask,Nat.testBit_or] using yes) with own|prev
  · exact base v own
  · obtain ⟨_,matchAny⟩ := rootMask_bit.mp prev
    obtain ⟨⟨i,j⟩,arc,hit⟩ := List.any_eq_true.mp matchAny
    obtain ⟨src,hitTarget⟩ := Bool.and_eq_true_iff.mp hit
    have iv : i=v.val := beq_iff_eq.mp src
    subst i
    let w : K.Class := ⟨j,(actual_bounds K arc).2⟩
    have activation := ((actual_arc K (a:=v) (b:=w)).mp arc).2.2.2
    exact Board124213Endpoints.singletonHeredity activation par op (base w hitTarget)
theorem rowAllows {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false)
    {u : Bool} {bound : S.excess ≤ 5} {c : Cut} (h : Paints (exactModel K bound) c g.val u) (v : K.Class) :
    allows (term (classes K.matching).length (actualArcs K) c) v.val (label K (g,u) v) = true := by
  let n := (classes K.matching).length
  have p1 (w : K.Class) (p : c.posA.testBit w.val = true) : label K (g,u) w=1 :=
    (pureLabels K inp op w u).1.mp (h.left _ p)
  have p2 (w : K.Class) (p : c.posB.testBit w.val = true) : label K (g,u) w=2 :=
    (pureLabels K inp op w u).2.mp (h.right _ p)
  have left (p : (inheritMask n (actualArcs K) c.posA).testBit v.val = true) :
      (label K (g,u) v).testBit 0 = true := by
    rw [(label_bits K (g,u) v).1]
    apply inherited K (chosen_spec K inp u).1 op _ p
    intro w hw
    rw [←(label_bits K (g,u) w).1,p1 w hw]
    decide
  have right (p : (inheritMask n (actualArcs K) c.posB).testBit v.val = true) :
      (label K (g,u) v).testBit 1 = true := by
    rw [(label_bits K (g,u) v).2.1]
    apply inherited K (chosen_spec K inp (!u)).1 op _ p
    intro w hw
    rw [←(label_bits K (g,u) w).2.1,p2 w hw]
    decide
  have nl (p : c.negA.testBit v.val = true) : label K (g,u) v ≠ 1 := by
    intro eq
    have y := (pureLabels K inp op v u).1.mpr eq
    exact Bool.false_ne_true ((h.forbidsLeft _ p).symm.trans y)
  have nr (p : c.negB.testBit v.val = true) : label K (g,u) v ≠ 2 := by
    intro eq
    exact Bool.false_ne_true ((h.forbidsRight _ p).symm.trans ((pureLabels K inp op v u).2.mpr eq))
  simp only [allows,term,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne]
  simp only [n] at left right
  grind
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target Board124213ProducerWires Board124213ProducerOrders
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def encode (rs : List (Fin N × Bool)) : List (List Nat) :=
  List.ofFn (fun v : K.Class => rs.map fun g => label K g v)
theorem encodeAt (rs : List (Fin N × Bool)) (v : K.Class) :
    (encode K rs).getD v.val [] = rs.map (fun g => label K g v) := by
  rw [List.getD_eq_getElem _ _ (by simpa [encode] using v.isLt)]
  simp [encode]
theorem encodeBit (rs : List (Fin N × Bool)) (v : K.Class) (j : Fin rs.length) :
    ((encode K rs).getD v.val []).getD j.val 0 = label K rs[j.val] v := by
  rw [encodeAt,List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  simp
theorem encodeHeight (rs : List (Fin N × Bool)) : ((encode K rs).head?.getD []).length = rs.length := by
  have pos := (K.classIndex 0).isLt
  have n0 : 0 < (classes K.matching).length := by omega
  have e := encodeAt K rs ⟨0,n0⟩
  simpa [List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using congrArg List.length e

theorem encodePhysical (rs : List (Fin N × Bool))
    (valid : ∀ g ∈ rs, g.1 ∈ producers K) :
    (Board124213Coverage.physical K.matching (encode K rs)).Perm (rs.map (fun g => pairWord K g.1)) := by
  let cols := encode K rs
  have same (j : Fin rs.length) :
      (let (a,b) := decodeRow cols j.val; canonicalPair (knownRaw K.matching a,knownRaw K.matching b)) =
      pairWord K rs[j.val].1 := by
    let g := rs[j.val].1
    let o := rs[j.val].2
    have isProd := valid rs[j.val] (List.getElem_mem j.isLt)
    obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp isProd).2
    let dl := (decodeRow cols j.val).1
    let dr := (decodeRow cols j.val).2
    have sz : cols.length = (classes K.matching).length := by simp [cols,encode]
    have lc : raw K (chosen K g o) = knownRaw K.matching dl := by
      apply raw_known K (chosen_spec K inp o).1 op
      intro v
      apply Bool.eq_iff_iff.mpr
      change (rootMask cols.length _).testBit v.val = true ↔ _
      rw [rootMask_bit,sz,encodeBit]
      simp [v.isLt,(label_bits K rs[j.val] v).1,g,o]
    have rc : raw K (chosen K g (!o)) = knownRaw K.matching dr := by
      apply raw_known K (chosen_spec K inp (!o)).1 op
      intro v
      apply Bool.eq_iff_iff.mpr
      change (rootMask cols.length _).testBit v.val = true ↔ _
      rw [rootMask_bit,sz,encodeBit]
      simp [v.isLt,(label_bits K rs[j.val] v).2.1,g,o]
    change canonicalPair (knownRaw K.matching dl,knownRaw K.matching dr) = pairWord K g
    rw [←lc,←rc]
    have ord := sides_sorted K g
    by_cases h : wireColor D g (sides K g).1=o
    · have ne : wireColor D g (sides K g).1 ≠ !o := by rw [h]; cases o <;> decide
      simp [canonicalPair,pairWord,chosen,h,ne,min_eq_left ord,max_eq_right ord]
    · have yes : wireColor D g (sides K g).1 = !o := by
        have gen (x y : Bool) : x ≠ y → x = !y := by cases x <;> cases y <;> decide
        exact gen _ _ h
      simp [canonicalPair,pairWord,chosen,h,yes,min_eq_right ord,max_eq_left ord]
  unfold Board124213Coverage.physical
  rw [encodeHeight]
  apply (sortedFamily_perm _).trans
  apply List.Perm.of_eq
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have inR : j<rs.length := by simpa using hj'
    simpa [List.getElem_map,cols] using same ⟨j,inR⟩
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout CutCheck Board124213Screen.Target Board124213ProducerWires Board124213Endpoints

private theorem labelSubset (a b c d : Bool) (ac : a = true → c = true) (bd : b = true → d = true) :
    binaryLabel a b &&& binaryLabel c d = binaryLabel a b := by
  revert a b c d
  decide +kernel

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem matrices_arcs (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs, g.1 ∈ producers K) :
    allowedArcs (actualArcs K) (encode K rs) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ arc
  let a : K.Class := ⟨i,(actual_bounds K arc).1⟩
  let b : K.Class := ⟨j,(actual_bounds K arc).2⟩
  have act := ((actual_arc K (a:=a) (b:=b)).mp arc).2.2.2
  change (((encode K rs).getD b.val []).zip ((encode K rs).getD a.val [])).all _ = true
  rw [encodeAt,encodeAt]
  induction rs with
  | nil => simp
  | cons gate others ih =>
    have mem := valid gate (by simp)
    obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp mem).2
    have one := singletonHeredity act (chosen_spec K inp gate.2).1 op
    have two := singletonHeredity act (chosen_spec K inp (!gate.2)).1 op
    have step : label K gate b &&& label K gate a = label K gate b := labelSubset _ _ _ _ one two
    have rest := ih (fun g hg => valid g (by simp [hg]))
    simp [step,rest]

theorem matrices_nonempty (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs, g.1 ∈ producers K) :
    nonemptyRows rs.length (encode K rs) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  let gate := rs[j]'hj'
  have mem : gate.1 ∈ producers K := valid gate (List.getElem_mem hj')
  obtain ⟨q,hq⟩ := (producer_iff_touch K gate.1).mp mem
  have inp := rawGate hq
  obtain ⟨_,p,par,yes⟩ := hq
  have pair := (chosen_spec K inp gate.2).2.2.2
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at par
  let col := rs.map fun g => label K g q
  have isin : col ∈ encode K rs := List.mem_ofFn.mpr ⟨q,rfl⟩
  apply List.any_eq_true.mpr
  refine ⟨col,isin,?_⟩
  have elem : col.getD j 0 = label K gate q := by
    rw [List.getD_eq_getElem _ _ (by simpa [col] using hj')]
    simp [col,gate]
  rw [elem]
  apply bne_iff_ne.mpr
  intro zero
  rcases par with left | right
  · rw [left] at yes
    have e := (label_bits K gate q).1
    rw [yes,zero] at e
    contradiction
  · rw [right] at yes
    have e := (label_bits K gate q).2.1
    rw [yes,zero] at e
    contradiction

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target Board124213ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem used_filter {A : Type} (f : A → Nat) (xs : List A) : used (xs.map f) = (xs.filter (fun a => f a != 0)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases zero : f a=0 <;> simp [used,zero,ih,Nat.add_comm]

theorem used_append (xs ys : List Nat) : used (xs++ys)=used xs+used ys := by
  induction xs with
  | nil => simp [used]
  | cons a xs ih => simp [used,ih,Nat.add_assoc]

theorem columnCap (bound : S.excess ≤ 5) (rs : List (Fin N × Bool))
    (nd : (rs.map Prod.fst).Nodup) (prods : ∀ g ∈ rs, g.1 ∈ producers K) (v : K.Class) :
    used (rs.map (fun g => label K g v)) ≤ actualCap K.numbered.unbranchMask (actualArcs K) v.val := by
  classical
  let ls := (rs.filter (fun g => label K g v != 0)).map Prod.fst
  have unique : ls.Nodup := nd.sublist (List.filter_sublist.map Prod.fst)
  have good (g : Fin N) (mem : g ∈ ls.toFinset) : RawTouch (D:=D) (K.numbered.classWire v) g := by
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem : g ∈ ls)
    obtain ⟨mr,on⟩ := List.mem_filter.mp hit
    obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp (prods p mr)).2
    exact (labelTouch K ni op v).mp (bne_iff_ne.mp on)
  have h := rowCapacity K bound v ls.toFinset good
  rw [List.toFinset_card_of_nodup unique] at h
  simpa [used_filter,ls] using h

def requiredAt (c : Constraint) (v : Nat) : Bool := (c.posL ||| c.posR).testBit v

theorem payment (v : Nat) {ts : List Constraint} {xs : List Nat}
    (ok : List.Forall₂ (fun t x => allows t v x = true) ts xs) :
    demand ts v ≤ used xs := by
  induction ok with
  | nil => simp [demand,used]
  | @cons a x as xs hit rest ih =>
    have claim : requiredAt a v = true → x≠0 := by
      intro att zero
      subst x
      simp [allows] at hit
      simp [requiredAt,Nat.testBit_or,hit] at att
    change (a::as).countP (fun c => requiredAt c v) ≤ _
    simp only [List.countP_cons,used]
    change as.countP (fun c => requiredAt c v) ≤ _ at ih
    by_cases empty : x=0
    · have no : requiredAt a v=false := Bool.eq_false_iff.mpr (fun h => claim h empty)
      simp [no,empty,ih]
    · cases w : requiredAt a v <;> simp [empty,w] <;> omega

theorem extraPaid (rs : List (Fin N × Bool)) (prods : ∀ g ∈ rs, g.1 ∈ producers K) :
    rs.length ≤ ((List.ofFn fun v : K.Class => used (rs.map (fun g => label K g v))) : List Nat).sum := by
  induction rs with
  | nil => simp [used]
  | cons g rs ih =>
    have pg := prods g List.mem_cons_self
    obtain ⟨v,hit⟩ := (producer_iff_touch K _).mp pg
    obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp pg).2
    have nonzero := (labelTouch K ni op v).mpr hit
    have old := ih (fun x h => prods x (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,used,List.sum_ofFn] at old ⊢
    rw [Finset.sum_add_distrib]
    have cost : (1 : Nat) ≤ ∑ i : K.Class, if label K g i==0 then 0 else 1 := by
      exact le_trans (by simp [nonzero] : 1 ≤ (if label K g v==0 then 0 else 1))
        (Finset.single_le_sum (f:=fun i => if label K g i==0 then 0 else 1) (fun _ _ => Nat.zero_le _) (mem_univ v))
    simpa [Nat.add_comm] using Nat.add_le_add cost old
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target Board124213ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
structure Roster (cuts : List Cut) where
  first : List (Fin N × Bool)
  more : List (Fin N × Bool)
  nodups : ((first ++ more).map Prod.fst).Nodup
  sameGates : ((first ++ more).map Prod.fst).Perm (reverseWires K)
  producers : ∀ g ∈ first ++ more, g.1 ∈ Board124213ProducerWires.producers K
  painted : ∀ v : K.Class,
    List.Forall₂ (fun c g => allows (term (classes K.matching).length (actualArcs K) c) v.val (label K g v)=true) cuts first

theorem roster {cap : S.excess ≤ 5} {cuts : List Cut} (ids : Identified (exactModel K cap) cuts)
    (inScope : ∀ c∈cuts, ∃ v : K.Class, touches v.val c = true) : Nonempty (Roster K cuts) := by
  classical
  obtain ⟨code,separate,paint⟩ := ids
  have inGate (c : Cut) (mc : c ∈ cuts) :
      ∃ g : Fin N, g.val=(code c).1 ∧ g∈producers K := by
    obtain ⟨v,took⟩ := inScope c mc
    have pa := (paint c mc).2
    have active : ∃ o, actualSide S K.numbered.classWire (code c).1 v.val o = true := by
      rcases Bool.or_eq_true_iff.mp (by simpa only [touches,Nat.testBit_or] using took) with l|r
      · exact ⟨_,pa.left _ l⟩
      · exact ⟨_,pa.right _ r⟩
    obtain ⟨o,h⟩ := active
    let g : Fin N := ⟨(code c).1,(actualSide_bounds S K.numbered.classWire h).1⟩
    obtain ⟨p,side,_⟩ := (actualSide_iff S K.numbered.classWire g v o).mp h
    exact ⟨g,rfl,(producer_iff_touch K _).mpr ⟨v,side.1,p,side.2.1,side.2.2.1⟩⟩
  let tag (c : Cut) : Fin N × Bool :=
    (if h : c∈cuts then (inGate c h).choose else K.wire 0,(code c).2)
  have ident (c : Cut) (h : c∈cuts) : (tag c).1.val = (code c).1 ∧ (tag c).1∈producers K := by
    simpa [tag,h] using (inGate c h).choose_spec
  let front := cuts.map tag
  let gs := front.map Prod.fst
  have distinct : gs.Nodup := by
    apply List.Nodup.of_map Fin.val
    rw [show gs.map Fin.val = cuts.map (fun c => (code c).1) by
      simp only [gs,front,List.map_map]; exact List.map_congr_left fun c h => (ident c h).1]
    exact separate
  have present {g : Fin N} (mem : g∈gs) : g∈producers K := by
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp hit
    exact (ident c mc).2
  let extras := ((producers K) \ gs.toFinset).sort (· ≤ ·)
  let longer := extras.map (fun g => (g,false))
  have allgs : (front++longer).map Prod.fst = gs++extras := by simp [gs,longer,Function.comp_def]
  have newMem (g : Fin N) : g∈extras ↔ g∈producers K ∧ g∉gs := by simp [extras]
  have nd : (gs++extras).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨distinct,Finset.sort_nodup _ _,fun x hx y hy eq => ((newMem _).mp hy).2 (eq ▸ hx)⟩
  have same : (gs++extras).Perm (reverseWires K) := by
    apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr
    intro x
    simp only [List.mem_append,reverseWires,Finset.mem_sort,newMem]
    tauto
  refine ⟨⟨front,longer,allgs ▸ nd,allgs ▸ same,?_,?_⟩⟩
  · intro g m
    have hit := (same.mem_iff).mp (show g.1∈gs++extras by rw [←allgs]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
    simpa [reverseWires] using hit
  · intro v
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [front],?_⟩
    intro i hi hr
    let c := cuts[i]
    have cm : c∈cuts := List.getElem_mem hi
    have p := (paint c cm).2
    have real := ident c cm
    obtain ⟨gate,op,_⟩ := (mem_filter.mp real.2).2
    have p' : Paints (exactModel K cap) c (tag c).1.val (tag c).2 := real.1 ▸ p
    simpa [front,c] using rowAllows K gate op p' v
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target Board124213ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

theorem noOverlapNat {a b : Nat} (h : ∀ i, a.testBit i=true → b.testBit i=true → False) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  cases l : a.testBit i <;> cases r : b.testBit i <;> first | rfl | exact (h _ l r).elim

theorem price {qs : List Cut} (bound : S.excess ≤ 5) (r : Roster K qs) (v : K.Class) :
    demand (qs.map (term (classes K.matching).length (actualArcs K))) v.val ≤
      actualCap K.numbered.unbranchMask (actualArcs K) v.val := by
  have allowed := r.painted v
  have hp := payment v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr allowed) :
    List.Forall₂ (fun t x => allows t v.val x = true) (qs.map (term _ _)) (r.first.map fun g => label K g v))
  have cap := columnCap K bound _ r.nodups r.producers v
  rw [List.map_append,used_append] at cap
  omega

theorem conflictsClear {cap : S.excess ≤ 5} {qs : List Cut} (ids : Identified (exactModel K cap) qs) :
    ((qs.map (term (classes K.matching).length (actualArcs K))).any (fun t =>
      t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0)) = false := by
  classical
  obtain ⟨code,_,paint⟩ := ids
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨t,mem,wrong⟩ := List.any_eq_true.mp bad
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  have h := (paint c hc).2
  let n := (classes K.matching).length
  have no (pos pure : Nat) (o : Bool) (co : Bool)
      (base : ∀ i, pos.testBit i=true → actualSide S K.numbered.classWire (code c).1 i o = true)
      (single : ∀ i, pure.testBit i=true → actualSide S K.numbered.classWire (code c).1 i co = true)
      (opposite : co = !o) : inheritMask n (actualArcs K) pos &&& pure = 0 := by
    apply noOverlapNat
    intro i inheritedI own
    have real := single i own
    obtain ⟨gi,vi⟩ := actualSide_bounds S K.numbered.classWire real
    let g : Fin N := ⟨(code c).1,gi⟩
    let v : K.Class := ⟨i,vi⟩
    obtain ⟨q,pureSide,_⟩ := (actualSide_iff S K.numbered.classWire g v co).mp real
    have ni := rawGate (D:=D) (x:=K.numbered.classWire v) ⟨pureSide.1,q,pureSide.2.1,pureSide.2.2.1⟩
    have conj := (pure_eq K ni pureSide.1 v co).mp real
    have refute : D.value {K.numbered.classWire v} (chosen K g o)=false := by
      simpa [opposite] using conj.2
    have yep : D.value {K.numbered.classWire v} (chosen K g o)=true := by
      apply inherited K (chosen_spec K ni o).1 pureSide.1 _ inheritedI
      intro a hit
      exact ((pure_eq K ni pureSide.1 a o).mp (base a.val hit)).1
    exact Bool.false_ne_true (refute.symm.trans yep)
  have l := no c.posA c.posB _ _ h.left h.right rfl
  have r := no c.posB c.posA _ _ h.right h.left (by simp)
  simpa [term,n,l,r] using wrong

theorem fullBudgetGuard {qs : List Cut} (bound : S.excess ≤ 5) (r : Roster K qs) :
    (((List.range (classes K.matching).length).map (fun v => (v,actualCap K.numbered.unbranchMask (actualArcs K) v))).any
      (fun (v,c) => demand (qs.map (term (classes K.matching).length (actualArcs K))) v > c)) = false := by
  apply Bool.eq_false_iff.mpr
  intro wrong
  obtain ⟨_,inR,greater⟩ := List.any_eq_true.mp wrong
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp inR
  exact Nat.not_lt_of_ge (price K bound r ⟨v,List.mem_range.mp mem⟩) (of_decide_eq_true greater)

end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout Finset CutCheck Board124213Screen.Target Board124213ProducerWires
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) {qs : List Cut}

noncomputable def rowCaps {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) :=
  (List.range (classes K.matching).length).map (fun v => (v,actualCap K.numbered.unbranchMask (actualArcs K) v))
noncomputable def rowTerms {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
  qs.map (term (classes K.matching).length (actualArcs K))
def clear {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
  ((rowTerms K qs).any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
   (rowCaps K).any (fun (v,c) => demand (rowTerms K qs) v > c)) = false

private theorem fitsFirst (R : Roster K qs) (v : K.Class) :
    List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
      (rowTerms K qs) (R.first.map (fun g => label K g v)) := by
  have p := R.painted v
  apply List.forall₂_iff_get.mpr
  refine ⟨by simpa [rowTerms] using p.length_eq,?_⟩
  intro i a b
  have iq : i < qs.length := by simpa [rowTerms] using a
  have ir : i < R.first.length := by simpa using b
  have good := p.get iq ir
  simpa [rowTerms] using And.intro (label_bits K R.first[i] v).2.2 good

private theorem fitsMore (v : K.Class) (xs : List (Fin N × Bool)) :
    List.Forall₂ (fun t x => x < 4 ∧ allows t v.val x = true)
      (List.replicate xs.length Constraint.empty) (xs.map (fun g => label K g v)) := by
  induction xs with
  | nil => exact .nil
  | cons g xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.map_cons]
    apply List.Forall₂.cons _ ih
    exact ⟨(label_bits K g v).2.2,by simp [allows,Constraint.empty]⟩

theorem roster_completed (R : Roster K qs) (bound : S.excess ≤ 5) :
    encode K (R.first++R.more) ∈ completed (rowCaps K) (actualArcs K) (rowTerms K qs)
      (((rowCaps K).map (fun (v,c) => c - demand (rowTerms K qs) v)).sum) := by
  let rs := R.first++R.more
  have lengths : qs.length = R.first.length := (R.painted (K.classIndex 0)).length_eq
  have cap (v : K.Class) := columnCap K bound rs R.nodups R.producers v
  have fee (v : K.Class) : demand (rowTerms K qs) v.val ≤ used (R.first.map (fun g => label K g v)) :=
    payment v.val ((fitsFirst K R v).imp fun _ _ ⟨_,h⟩ => h)
  have spare (v : K.Class) : used (R.more.map (fun g => label K g v)) ≤
      actualCap K.numbered.unbranchMask (actualArcs K) v.val - demand (rowTerms K qs) v.val := by
    have total := cap v
    rw [show rs = R.first ++ R.more from rfl,List.map_append,used_append] at total
    have owed := fee v
    omega
  have slack_eq : ((rowCaps K).map (fun (v,c) => c - demand (rowTerms K qs) v)) =
      List.ofFn (fun v : K.Class => actualCap K.numbered.unbranchMask (actualArcs K) v.val - demand (rowTerms K qs) v.val) := by
    apply List.ext_getElem <;> simp [rowCaps]
  have extra := extraPaid K R.more (fun g hg => R.producers g (by simp [hg]))
  apply completed_cover (extra := R.more.length)
  · rw [slack_eq,List.sum_ofFn]
    rw [List.sum_ofFn] at extra
    exact extra.trans (Finset.sum_le_sum (fun i _ => spare i))
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [encode,rowCaps],?_⟩
    intro i h₁ h₂
    have hi : i < (classes K.matching).length := by simpa [rowCaps] using h₁
    let v : K.Class := ⟨i,hi⟩
    have f := List.rel_append (fitsFirst K R v) (fitsMore K v R.more)
    have cf := column_complete f (k := actualCap K.numbered.unbranchMask (actualArcs K) v.val)
      (by simpa [rs] using cap v)
    simpa [rowCaps,encode,rs,v] using cf
  · exact matrices_arcs K rs R.producers
  · simpa [rowTerms,lengths,rs] using matrices_nonempty K rs R.producers

theorem roster_support (R : Roster K qs) (bound : S.excess ≤ 5) (good : clear K qs) :
    ∃ fam ∈ allSupports K.matching K.numbered.unbranchMask (actualArcs K) qs,
      (chronological K).Perm fam := by
  let rs := R.first ++ R.more
  refine ⟨Board124213Coverage.physical K.matching (encode K rs),?_,?_⟩
  · unfold clear rowTerms rowCaps at good
    unfold allSupports
    simp only [good,Bool.false_eq_true,ite_false]
    exact List.mem_map.mpr ⟨_,roster_completed K R bound,rfl⟩
  · have pr := encodePhysical K rs R.producers
    have pg := R.sameGates.map (pairWord K)
    simp only [List.map_map] at pg
    exact ((List.reverse_perm _).trans pg.symm).trans pr.symm
theorem roster_exhibits {cap : S.excess ≤ 5} (R : Roster K qs) (identified : Identified (exactModel K cap) qs) :
    ∃ fam ∈ allSupports K.matching K.numbered.unbranchMask (actualArcs K) qs,
      (chronological K).Perm fam := by
  apply roster_support K R cap
  unfold clear rowTerms rowCaps
  rw [conflictsClear K identified,fullBudgetGuard K cap R]
  rfl
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Board124213Screen.Target
def touchedSeeds (m : Finite.Matching) (u : Nat) (a : Arcs) : Bool :=
  (certifiedSeeds m u a).all fun q => q.all fun c =>
    (List.range (classes m).length).any fun v => CutCheck.touches v c

def replay (m : Finite.Matching) (u : Nat) (a : Arcs) : Bool :=
  screen m u a && touchedSeeds m u a
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Board124213Screen.Target Board124213ProducerOrders

def touched (m : Finite.Matching) (q : List CutCheck.Cut) := q.all fun c =>
  (List.range (classes m).length).any fun v => CutCheck.touches v c

def fastReplay (m : Finite.Matching) (u : Nat) (a : Arcs) : Bool :=
  (certifiedSeeds m u a).eraseDups.all fun q =>
    (allSupports m u a q).all families.contains && touched m q

theorem replay_fast {m : Finite.Matching} {u : Nat} {a : Arcs} (ok : fastReplay m u a = true) :
    replay m u a = true := by
  have each (q : List CutCheck.Cut) (hq : q ∈ certifiedSeeds m u a) :=
    List.all_eq_true.mp ok q (List.mem_eraseDups.mpr hq)
  simp only [Bool.and_eq_true] at each
  apply Bool.and_eq_true_iff.mpr
  exact ⟨List.all_eq_true.mpr (fun q hq => (each q hq).1),
    List.all_eq_true.mpr (fun q hq => (each q hq).2)⟩
end Board124213Coverage

namespace Board124213Coverage
open SparseFoundation.Group4
open Board124213Screen.Target
def m22 : Finite.Matching := [(0,4),(3,5),(4,0)]
def opt22 : List Arcs := [[],[(0,6)],[(2,3)],[(7,3)],[(0,6),(2,3)],[(0,6),(7,3)],[(2,3),(7,3)],[(0,6),(2,3),(7,3)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options22_subset : ∀ a, a ∈ options m22 306 → a ∈ opt22 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass22_0 : fastReplay m22 306 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass22_1 : fastReplay m22 306 [(0,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass22_2 : fastReplay m22 306 [(2,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass22_3 : fastReplay m22 306 [(7,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass22_4 : fastReplay m22 306 [(0,6),(2,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass22_5 : fastReplay m22 306 [(0,6),(7,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass22_6 : fastReplay m22 306 [(2,3),(7,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass22_7 : fastReplay m22 306 [(0,6),(2,3),(7,3)] = true := by decide +kernel
private theorem good22 {a : Arcs} (h : a ∈ options m22 306) : replay m22 306 a = true := by
  have h := options22_subset a h
  simp only [opt22,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass22_0
  · exact replay_fast pass22_1
  · exact replay_fast pass22_2
  · exact replay_fast pass22_3
  · exact replay_fast pass22_4
  · exact replay_fast pass22_5
  · exact replay_fast pass22_6
  · exact replay_fast pass22_7
def m23 : Finite.Matching := [(0,4),(3,5),(4,0)]
def opt23 : List Arcs := [[],[(2,3)],[(7,3)],[(7,4)],[(2,3),(7,3)],[(2,3),(7,4)],[(7,3),(7,4)],[(2,3),(7,3),(7,4)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options23_subset : ∀ a, a ∈ options m23 354 → a ∈ opt23 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass23_0 : fastReplay m23 354 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass23_1 : fastReplay m23 354 [(2,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass23_2 : fastReplay m23 354 [(7,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass23_3 : fastReplay m23 354 [(7,4)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass23_4 : fastReplay m23 354 [(2,3),(7,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass23_5 : fastReplay m23 354 [(2,3),(7,4)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass23_6 : fastReplay m23 354 [(7,3),(7,4)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass23_7 : fastReplay m23 354 [(2,3),(7,3),(7,4)] = true := by decide +kernel
private theorem good23 {a : Arcs} (h : a ∈ options m23 354) : replay m23 354 a = true := by
  have h := options23_subset a h
  simp only [opt23,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass23_0
  · exact replay_fast pass23_1
  · exact replay_fast pass23_2
  · exact replay_fast pass23_3
  · exact replay_fast pass23_4
  · exact replay_fast pass23_5
  · exact replay_fast pass23_6
  · exact replay_fast pass23_7
def m25 : Finite.Matching := [(0,4),(3,5),(4,0)]
def opt25 : List Arcs := [[],[(0,6)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options25_subset : ∀ a, a ∈ options m25 312 → a ∈ opt25 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass25_0 : fastReplay m25 312 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass25_1 : fastReplay m25 312 [(0,6)] = true := by decide +kernel
private theorem good25 {a : Arcs} (h : a ∈ options m25 312) : replay m25 312 a = true := by
  have h := options25_subset a h
  simp only [opt25,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact replay_fast pass25_0
  · exact replay_fast pass25_1
def m26 : Finite.Matching := [(0,4),(3,5),(4,0)]
def opt26 : List Arcs := [[],[(0,5)],[(0,6)],[(1,5)],[(2,5)],[(6,5)],[(0,5),(0,6)],[(0,5),(1,5)],[(0,5),(2,5)],[(0,5),(6,5)],[(0,6),(1,5)],[(0,6),(2,5)],[(1,5),(2,5)],[(1,5),(6,5)],[(2,5),(6,5)],[(0,5),(0,6),(1,5)],[(0,5),(0,6),(2,5)],[(0,5),(0,6),(6,5)],[(0,5),(1,5),(2,5)],[(0,5),(1,5),(6,5)],[(0,5),(2,5),(6,5)],[(0,6),(1,5),(2,5)],[(1,5),(2,5),(6,5)],[(0,5),(0,6),(1,5),(2,5)],[(0,5),(0,6),(1,5),(6,5)],[(0,5),(0,6),(2,5),(6,5)],[(0,5),(1,5),(2,5),(6,5)],[(0,5),(0,6),(1,5),(2,5),(6,5)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options26_subset : ∀ a, a ∈ options m26 408 → a ∈ opt26 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_0 : fastReplay m26 408 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_1 : fastReplay m26 408 [(0,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_2 : fastReplay m26 408 [(0,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_3 : fastReplay m26 408 [(1,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_4 : fastReplay m26 408 [(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_5 : fastReplay m26 408 [(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_6 : fastReplay m26 408 [(0,5),(0,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_7 : fastReplay m26 408 [(0,5),(1,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_8 : fastReplay m26 408 [(0,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_9 : fastReplay m26 408 [(0,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_10 : fastReplay m26 408 [(0,6),(1,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_11 : fastReplay m26 408 [(0,6),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_12 : fastReplay m26 408 [(1,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_13 : fastReplay m26 408 [(1,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_14 : fastReplay m26 408 [(2,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_15 : fastReplay m26 408 [(0,5),(0,6),(1,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_16 : fastReplay m26 408 [(0,5),(0,6),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_17 : fastReplay m26 408 [(0,5),(0,6),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_18 : fastReplay m26 408 [(0,5),(1,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_19 : fastReplay m26 408 [(0,5),(1,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_20 : fastReplay m26 408 [(0,5),(2,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_21 : fastReplay m26 408 [(0,6),(1,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_22 : fastReplay m26 408 [(1,5),(2,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_23 : fastReplay m26 408 [(0,5),(0,6),(1,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_24 : fastReplay m26 408 [(0,5),(0,6),(1,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_25 : fastReplay m26 408 [(0,5),(0,6),(2,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_26 : fastReplay m26 408 [(0,5),(1,5),(2,5),(6,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass26_27 : fastReplay m26 408 [(0,5),(0,6),(1,5),(2,5),(6,5)] = true := by decide +kernel
private theorem good26 {a : Arcs} (h : a ∈ options m26 408) : replay m26 408 a = true := by
  have h := options26_subset a h
  simp only [opt26,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass26_0
  · exact replay_fast pass26_1
  · exact replay_fast pass26_2
  · exact replay_fast pass26_3
  · exact replay_fast pass26_4
  · exact replay_fast pass26_5
  · exact replay_fast pass26_6
  · exact replay_fast pass26_7
  · exact replay_fast pass26_8
  · exact replay_fast pass26_9
  · exact replay_fast pass26_10
  · exact replay_fast pass26_11
  · exact replay_fast pass26_12
  · exact replay_fast pass26_13
  · exact replay_fast pass26_14
  · exact replay_fast pass26_15
  · exact replay_fast pass26_16
  · exact replay_fast pass26_17
  · exact replay_fast pass26_18
  · exact replay_fast pass26_19
  · exact replay_fast pass26_20
  · exact replay_fast pass26_21
  · exact replay_fast pass26_22
  · exact replay_fast pass26_23
  · exact replay_fast pass26_24
  · exact replay_fast pass26_25
  · exact replay_fast pass26_26
  · exact replay_fast pass26_27
def m29 : Finite.Matching := [(0,4),(3,5),(4,0)]
def opt29 : List Arcs := [[],[(0,5)],[(1,5)],[(2,5)],[(0,5),(1,5)],[(0,5),(2,5)],[(1,5),(2,5)],[(0,5),(1,5),(2,5)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options29_subset : ∀ a, a ∈ options m29 456 → a ∈ opt29 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass29_0 : fastReplay m29 456 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass29_1 : fastReplay m29 456 [(0,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass29_2 : fastReplay m29 456 [(1,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass29_3 : fastReplay m29 456 [(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass29_4 : fastReplay m29 456 [(0,5),(1,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass29_5 : fastReplay m29 456 [(0,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass29_6 : fastReplay m29 456 [(1,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass29_7 : fastReplay m29 456 [(0,5),(1,5),(2,5)] = true := by decide +kernel
private theorem good29 {a : Arcs} (h : a ∈ options m29 456) : replay m29 456 a = true := by
  have h := options29_subset a h
  simp only [opt29,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass29_0
  · exact replay_fast pass29_1
  · exact replay_fast pass29_2
  · exact replay_fast pass29_3
  · exact replay_fast pass29_4
  · exact replay_fast pass29_5
  · exact replay_fast pass29_6
  · exact replay_fast pass29_7
def m32 : Finite.Matching := [(0,4),(2,2),(4,0)]
def opt32 : List Arcs := [[],[(0,6)],[(4,6)],[(4,8)],[(0,6),(4,6)],[(0,6),(4,8)],[(4,6),(4,8)],[(0,6),(4,6),(4,8)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options32_subset : ∀ a, a ∈ options m32 170 → a ∈ opt32 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass32_0 : fastReplay m32 170 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass32_1 : fastReplay m32 170 [(0,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass32_2 : fastReplay m32 170 [(4,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass32_3 : fastReplay m32 170 [(4,8)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass32_4 : fastReplay m32 170 [(0,6),(4,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass32_5 : fastReplay m32 170 [(0,6),(4,8)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass32_6 : fastReplay m32 170 [(4,6),(4,8)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass32_7 : fastReplay m32 170 [(0,6),(4,6),(4,8)] = true := by decide +kernel
private theorem good32 {a : Arcs} (h : a ∈ options m32 170) : replay m32 170 a = true := by
  have h := options32_subset a h
  simp only [opt32,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass32_0
  · exact replay_fast pass32_1
  · exact replay_fast pass32_2
  · exact replay_fast pass32_3
  · exact replay_fast pass32_4
  · exact replay_fast pass32_5
  · exact replay_fast pass32_6
  · exact replay_fast pass32_7
def m33 : Finite.Matching := [(0,4),(2,2),(4,0)]
def opt33 : List Arcs := [[],[(0,6)],[(2,3)],[(4,6)],[(0,6),(2,3)],[(0,6),(4,6)],[(2,3),(4,6)],[(0,6),(2,3),(4,6)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options33_subset : ∀ a, a ∈ options m33 418 → a ∈ opt33 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass33_0 : fastReplay m33 418 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass33_1 : fastReplay m33 418 [(0,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass33_2 : fastReplay m33 418 [(2,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass33_3 : fastReplay m33 418 [(4,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass33_4 : fastReplay m33 418 [(0,6),(2,3)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass33_5 : fastReplay m33 418 [(0,6),(4,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass33_6 : fastReplay m33 418 [(2,3),(4,6)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass33_7 : fastReplay m33 418 [(0,6),(2,3),(4,6)] = true := by decide +kernel
private theorem good33 {a : Arcs} (h : a ∈ options m33 418) : replay m33 418 a = true := by
  have h := options33_subset a h
  simp only [opt33,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass33_0
  · exact replay_fast pass33_1
  · exact replay_fast pass33_2
  · exact replay_fast pass33_3
  · exact replay_fast pass33_4
  · exact replay_fast pass33_5
  · exact replay_fast pass33_6
  · exact replay_fast pass33_7
def m39 : Finite.Matching := [(0,4),(2,2),(4,0)]
def opt39 : List Arcs := [[],[(2,3)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options39_subset : ∀ a, a ∈ options m39 480 → a ∈ opt39 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass39_0 : fastReplay m39 480 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass39_1 : fastReplay m39 480 [(2,3)] = true := by decide +kernel
private theorem good39 {a : Arcs} (h : a ∈ options m39 480) : replay m39 480 a = true := by
  have h := options39_subset a h
  simp only [opt39,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact replay_fast pass39_0
  · exact replay_fast pass39_1
def m48 : Finite.Matching := [(0,4),(2,5),(4,0)]
def opt48 : List Arcs := [[],[(0,5)],[(2,5)],[(4,5)],[(0,5),(2,5)],[(0,5),(4,5)],[(2,5),(4,5)],[(0,5),(2,5),(4,5)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options48_subset : ∀ a, a ∈ options m48 456 → a ∈ opt48 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass48_0 : fastReplay m48 456 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass48_1 : fastReplay m48 456 [(0,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass48_2 : fastReplay m48 456 [(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass48_3 : fastReplay m48 456 [(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass48_4 : fastReplay m48 456 [(0,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass48_5 : fastReplay m48 456 [(0,5),(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass48_6 : fastReplay m48 456 [(2,5),(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass48_7 : fastReplay m48 456 [(0,5),(2,5),(4,5)] = true := by decide +kernel
private theorem good48 {a : Arcs} (h : a ∈ options m48 456) : replay m48 456 a = true := by
  have h := options48_subset a h
  simp only [opt48,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass48_0
  · exact replay_fast pass48_1
  · exact replay_fast pass48_2
  · exact replay_fast pass48_3
  · exact replay_fast pass48_4
  · exact replay_fast pass48_5
  · exact replay_fast pass48_6
  · exact replay_fast pass48_7
def m53 : Finite.Matching := [(0,4),(1,0),(3,5)]
def opt53 : List Arcs := [[],[(0,5)],[(2,5)],[(4,5)],[(0,5),(2,5)],[(0,5),(4,5)],[(2,5),(4,5)],[(0,5),(2,5),(4,5)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options53_subset : ∀ a, a ∈ options m53 450 → a ∈ opt53 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass53_0 : fastReplay m53 450 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass53_1 : fastReplay m53 450 [(0,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass53_2 : fastReplay m53 450 [(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass53_3 : fastReplay m53 450 [(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass53_4 : fastReplay m53 450 [(0,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass53_5 : fastReplay m53 450 [(0,5),(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass53_6 : fastReplay m53 450 [(2,5),(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass53_7 : fastReplay m53 450 [(0,5),(2,5),(4,5)] = true := by decide +kernel
private theorem good53 {a : Arcs} (h : a ∈ options m53 450) : replay m53 450 a = true := by
  have h := options53_subset a h
  simp only [opt53,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass53_0
  · exact replay_fast pass53_1
  · exact replay_fast pass53_2
  · exact replay_fast pass53_3
  · exact replay_fast pass53_4
  · exact replay_fast pass53_5
  · exact replay_fast pass53_6
  · exact replay_fast pass53_7
def m61 : Finite.Matching := [(0,4),(1,0),(2,5)]
def opt61 : List Arcs := [[],[(0,5)],[(3,5)],[(4,5)],[(0,5),(3,5)],[(0,5),(4,5)],[(3,5),(4,5)],[(0,5),(3,5),(4,5)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options61_subset : ∀ a, a ∈ options m61 450 → a ∈ opt61 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass61_0 : fastReplay m61 450 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass61_1 : fastReplay m61 450 [(0,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass61_2 : fastReplay m61 450 [(3,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass61_3 : fastReplay m61 450 [(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass61_4 : fastReplay m61 450 [(0,5),(3,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass61_5 : fastReplay m61 450 [(0,5),(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass61_6 : fastReplay m61 450 [(3,5),(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass61_7 : fastReplay m61 450 [(0,5),(3,5),(4,5)] = true := by decide +kernel
private theorem good61 {a : Arcs} (h : a ∈ options m61 450) : replay m61 450 a = true := by
  have h := options61_subset a h
  simp only [opt61,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass61_0
  · exact replay_fast pass61_1
  · exact replay_fast pass61_2
  · exact replay_fast pass61_3
  · exact replay_fast pass61_4
  · exact replay_fast pass61_5
  · exact replay_fast pass61_6
  · exact replay_fast pass61_7
def m68 : Finite.Matching := [(0,4),(1,2),(3,5)]
def opt68 : List Arcs := [[],[(0,5)],[(2,5)],[(4,5)],[(0,5),(2,5)],[(0,5),(4,5)],[(2,5),(4,5)],[(0,5),(2,5),(4,5)]]
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem options68_subset : ∀ a, a ∈ options m68 450 → a ∈ opt68 := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass68_0 : fastReplay m68 450 [] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass68_1 : fastReplay m68 450 [(0,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass68_2 : fastReplay m68 450 [(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass68_3 : fastReplay m68 450 [(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass68_4 : fastReplay m68 450 [(0,5),(2,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass68_5 : fastReplay m68 450 [(0,5),(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass68_6 : fastReplay m68 450 [(2,5),(4,5)] = true := by decide +kernel
set_option maxRecDepth 54000 in
set_option maxHeartbeats 0 in
private theorem pass68_7 : fastReplay m68 450 [(0,5),(2,5),(4,5)] = true := by decide +kernel
private theorem good68 {a : Arcs} (h : a ∈ options m68 450) : replay m68 450 a = true := by
  have h := options68_subset a h
  simp only [opt68,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact replay_fast pass68_0
  · exact replay_fast pass68_1
  · exact replay_fast pass68_2
  · exact replay_fast pass68_3
  · exact replay_fast pass68_4
  · exact replay_fast pass68_5
  · exact replay_fast pass68_6
  · exact replay_fast pass68_7
private theorem enumerated : residualCases = [(m22,306),(m23,354),(m25,312),(m26,408),(m29,456),(m32,170),(m33,418),(m39,480),(m48,456),(m53,450),(m61,450),(m68,450)] := by decide +kernel
theorem replay_all {m : Finite.Matching} {u : Nat} (hc : (m,u) ∈ residualCases)
    {a : Arcs} (opt : a ∈ options m u) : replay m u a = true := by
  rw [enumerated] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact good22 opt
  · exact good23 opt
  · exact good25 opt
  · exact good26 opt
  · exact good29 opt
  · exact good32 opt
  · exact good33 opt
  · exact good39 opt
  · exact good48 opt
  · exact good53 opt
  · exact good61 opt
  · exact good68 opt
theorem screen_all {m : Finite.Matching} {u : Nat} (hc : (m,u) ∈ residualCases)
    {a : Arcs} (opt : a ∈ options m u) : screen m u a = true := by
  have eq := replay_all hc opt
  simp only [replay,Bool.and_eq_true] at eq
  exact eq.1

theorem seed_has_vertex {m : Finite.Matching} {u : Nat} (hc : (m,u) ∈ residualCases)
    {a : Arcs} (opt : a ∈ options m u) {qs : List CutCheck.Cut} (seed : qs ∈ certifiedSeeds m u a)
    {c : CutCheck.Cut} (seen : c ∈ qs) : ∃ v < (classes m).length, CutCheck.touches v c = true := by
  have eq := replay_all hc opt
  simp only [replay,Bool.and_eq_true] at eq
  have ok := List.all_eq_true.mp (List.all_eq_true.mp eq.2 qs seed) c seen
  obtain ⟨v,inRange,on⟩ := List.any_eq_true.mp ok
  exact ⟨v,List.mem_range.mp inRange,on⟩
end Board124213Coverage
namespace Board124213Coverage
open SparseFoundation.Group4
open Fanout CutCheck Board124213Screen.Target Board124213ProducerOrders
theorem residual_classified : ResidualClassified := by
  intro N D S K cap residual
  let arcs := actualArcs K
  have opt := actual_option K
  obtain ⟨qs,seed,ids⟩ := physicalSeed K cap
  obtain ⟨R⟩ := roster K ids (fun c mc => by
    obtain ⟨v,bound,yes⟩ := seed_has_vertex residual opt seed mc
    exact ⟨⟨v,bound⟩,yes⟩)
  obtain ⟨fam,among,chron⟩ := roster_exhibits K R ids
  have tested := List.all_eq_true.mp (List.all_eq_true.mp (screen_all residual opt) qs seed) fam among
  exact ⟨fam,List.contains_iff_mem.mp tested,chron⟩
end Board124213Coverage
end PEqualNP.Outside.V_meta_124213__k17
namespace PEqualNP.Outside.V_meta_124213__k17

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5340740645 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [4, 6]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [5, 17]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [15, 19]⟩,
    ⟨.or, [3, 20]⟩,
    ⟨.or, [8, 21]⟩,
    ⟨.and, [18, 22]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [13, 24]⟩,
    ⟨.or, [23, 25]⟩,
    ⟨.and, [8, 21]⟩,
    ⟨.or, [26, 27]⟩], 28⟩, ?_, by decide, by decide, by decide +kernel⟩
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_124213__k17

theorem PEqualNP.Outside.V_meta_124213__k17 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5340740645 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5340740645 (6 * i.val + j.val)) C →
  17 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124213__k17.upper, fun _ mono _ rep => PEqualNP.Outside.V_meta_124213__k17.Board124213Screen.Target.lower PEqualNP.Outside.V_meta_124213__k17.Board124213Coverage.residual_classified mono rep⟩
