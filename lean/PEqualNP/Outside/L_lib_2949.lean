import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_lib_2949

open Finset

structure Decomp {α : Type} [DecidableEq α] (U : Finset α) where
  label : Finset α → Finset α
  low : Finset α → Nat
  label_sub : ∀ s ⊆ U, label s ⊆ U
  bounds : ∀ s ⊆ U, low (label s) ≤ s.card ∧ s.card + low (label s) ≤ U.card
  fill : ∀ s ⊆ U, ∀ j, low (label s) ≤ j → j + low (label s) ≤ U.card →
    ∃ t ⊆ U, label t = label s ∧ t.card = j
  chain : ∀ s ⊆ U, ∀ t ⊆ U, label s = label t → s ⊆ t ∨ t ⊆ s

theorem subset_of_card_le {α : Type} {s t : Finset α}
    (h : s ⊆ t ∨ t ⊆ s) (hc : s.card ≤ t.card) : s ⊆ t := by
  rcases h with h | h
  · exact h
  · exact (eq_of_subset_of_card_le h hc).ge

def Decomp.extend {α : Type} [DecidableEq α] {U : Finset α}
    (D : Decomp U) (a : α) (ha : a ∉ U) : Decomp (insert a U) := by
  let base := fun s : Finset α => s.erase a
  let old := fun s => D.label (base s)
  let short := fun s => a ∈ s ∧ (base s).card + D.low (old s) < U.card
  let label := fun s => if short s then insert a (old s) else old s
  let low := fun l : Finset α => D.low (l.erase a) + if a ∈ l then 1 else 0
  have sub : ∀ s ⊆ insert a U, base s ⊆ U := by
    intro s hs x hx
    exact (mem_insert.mp (hs (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  have oldNot (s) (hs : s ⊆ insert a U) : a ∉ old s :=
    fun h => ha (D.label_sub _ (sub s hs) h)
  have eraseLabel (s) (hs : s ⊆ insert a U) : (label s).erase a = old s := by
    by_cases h : short s
    · simp [label, h, oldNot s hs]
    · simp [label, h, oldNot s hs]
  have lowShort (s) (hs : s ⊆ insert a U) (h : short s) :
      low (label s) = D.low (old s) + 1 := by
    simp [low, eraseLabel s hs, label, h, oldNot s hs]
  have lowLong (s) (hs : s ⊆ insert a U) (h : ¬ short s) :
      low (label s) = D.low (old s) := by
    simp [low, eraseLabel s hs, label, h, oldNot s hs]
  have sizeU : (insert a U).card = U.card + 1 := card_insert_of_notMem ha
  have sizeIn (s) (h : a ∈ s) : s.card = (base s).card + 1 := by
    rw [← card_insert_of_notMem (notMem_erase a s), insert_erase h]
  have equalOut (s) (h : a ∉ s) : base s = s := erase_eq_of_notMem h
  have put (t) (ht : t ⊆ U) : insert a t ⊆ insert a U :=
    insert_subset_insert _ ht
  have putBase (t) (ht : t ⊆ U) : base (insert a t) = t := by
    simp [base, show a ∉ t from fun h => ha (ht h)]
  have outOld (t) (ht : t ⊆ U) : old t = D.label t :=
    congrArg D.label (equalOut t (fun h => ha (ht h)))
  have sizePut (t) (ht : t ⊆ U) : (insert a t).card = t.card + 1 :=
    card_insert_of_notMem (fun h => ha (ht h))
  have fromU (t) (ht : t ⊆ U) : t ⊆ insert a U :=
    ht.trans (subset_insert _ _)
  have filling (s) (hs : s ⊆ insert a U) (j : Nat) :
      D.low (old s) ≤ j → j + D.low (old s) ≤ U.card →
        ∃ t ⊆ U, D.label t = old s ∧ t.card = j :=
    D.fill _ (sub s hs) j
  refine ⟨label, low, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have h := D.label_sub _ (sub s hs)
    by_cases hh : short s
    · simpa [label, hh] using put _ h
    · simpa [label, hh] using fromU _ h
  · intro s hs
    have hb := D.bounds _ (sub s hs)
    change D.low (old s) ≤ (base s).card ∧ (base s).card + D.low (old s) ≤ U.card at hb
    by_cases hh : short s
    · have hi := hh.2
      rw [lowShort s hs hh, sizeIn s hh.1, sizeU]
      omega
    · rw [lowLong s hs hh, sizeU]
      by_cases h : a ∈ s
      · rw [sizeIn s h]
        omega
      · simpa [equalOut s h] using And.intro hb.1 (by omega :
          (base s).card + D.low (old s) ≤ U.card + 1)
  · intro s hs j hj hjU
    rw [sizeU] at hjU
    by_cases hh : short s
    · rw [lowShort s hs hh] at hj hjU
      obtain ⟨t, ht, hl, hc⟩ := filling s hs (j - 1) (by omega) (by omega)
      change D.label t = old s at hl
      have hshort : short (insert a t) := by
        change a ∈ insert a t ∧ (base (insert a t)).card +
          D.low (D.label (base (insert a t))) < U.card
        rw [putBase t ht, hl, hc]
        exact ⟨mem_insert_self _ _, by omega⟩
      refine ⟨insert a t, put _ ht, ?_, by rw [sizePut t ht, hc]; omega⟩
      simp [label, hh, hshort, old, putBase t ht, hl]
    · rw [lowLong s hs hh] at hj hjU
      by_cases hmid : j + D.low (old s) ≤ U.card
      · obtain ⟨t, ht, hl, hc⟩ := filling s hs j hj hmid
        change D.label t = old s at hl
        have hn : ¬ short t := fun h => ha (ht h.1)
        exact ⟨t, fromU _ ht, by simp [label, hh, hn, outOld t ht, hl], hc⟩
      · have hb := (D.bounds _ (sub s hs)).1
        have hb' := (D.bounds _ (sub s hs)).2
        change D.low (old s) ≤ (base s).card at hb
        change (base s).card + D.low (old s) ≤ U.card at hb'
        obtain ⟨t, ht, hl, hc⟩ := filling s hs (j - 1) (by omega) (by omega)
        change D.label t = old s at hl
        have hn : ¬ short (insert a t) := by
          intro h
          have he := h.2
          change (base (insert a t)).card + D.low (D.label (base (insert a t))) < _ at he
          rw [putBase t ht, hl, hc] at he
          omega
        refine ⟨insert a t, put _ ht, ?_, by rw [sizePut t ht, hc]; omega⟩
        simp [label, hh, hn, old, putBase t ht, hl]
  · intro s hs t ht he
    have ho : old s = old t := by
      rw [← eraseLabel s hs, ← eraseLabel t ht, he]
    have hcomp := D.chain _ (sub s hs) _ (sub t ht) ho
    have same : short s ↔ short t := by
      simp only [label] at he
      by_cases h₁ : short s <;> by_cases h₂ : short t
      · simp [h₁, h₂]
      · have hc : a ∈ old t := by
          simp only [if_pos h₁, if_neg h₂] at he
          rw [← he]
          exact mem_insert_self _ _
        exact (oldNot t ht hc).elim
      · have hc : a ∈ old s := by
          simp only [if_neg h₁, if_pos h₂] at he
          rw [he]
          exact mem_insert_self _ _
        exact (oldNot s hs hc).elim
      · simp [h₁, h₂]
    have withA (v) (hv : a ∈ v) : insert a (base v) = v := insert_erase hv
    by_cases h₁ : a ∈ s <;> by_cases h₂ : a ∈ t
    · rw [← withA s h₁, ← withA t h₂]
      exact hcomp.imp (insert_subset_insert a) (insert_subset_insert a)
    · have hsLong : ¬ short s := fun h => h₂ (same.mp h).1
      have htop : U.card ≤ (base s).card + D.low (old s) :=
        Nat.le_of_not_lt (fun h => hsLong ⟨h₁, h⟩)
      have hb := (D.bounds _ (sub t ht)).2
      change (base t).card + D.low (old t) ≤ U.card at hb
      rw [ho] at htop
      have hc : (base t).card ≤ (base s).card := by omega
      exact Or.inr (by rw [← equalOut t h₂]; exact
        (subset_of_card_le hcomp.symm hc).trans (erase_subset _ _))
    · have htLong : ¬ short t := fun h => h₁ (same.mpr h).1
      have htop : U.card ≤ (base t).card + D.low (old t) :=
        Nat.le_of_not_lt (fun h => htLong ⟨h₂, h⟩)
      have hb := (D.bounds _ (sub s hs)).2
      change (base s).card + D.low (old s) ≤ U.card at hb
      rw [ho] at hb
      have hc : (base s).card ≤ (base t).card := by omega
      exact Or.inl (by rw [← equalOut s h₁]; exact
        (subset_of_card_le hcomp hc).trans (erase_subset _ _))
    · simpa only [equalOut s h₁, equalOut t h₂] using hcomp

theorem decomposition {α : Type} [DecidableEq α] (U : Finset α) : Nonempty (Decomp U) := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ => ∅, fun _ => 0, by simp, ?_, ?_, ?_⟩⟩
    · intro s hs
      simpa [subset_empty.mp hs]
    · intro s hs j hj hj'
      exact ⟨∅, Subset.rfl, rfl, by simpa [eq_comm] using hj'⟩
    · intro s hs t ht _
      exact Or.inl (hs.trans (empty_subset _))
  | @insert a U ha ih =>
    exact ih.elim fun D => ⟨D.extend a ha⟩

theorem chooseFirst {β : Type} [DecidableEq β] (w : β → Nat) (m : Nat) (F : Finset β) :
    ∃ T ⊆ F, T.card = min m F.card ∧
      ∀ c ∈ T, ∀ d ∈ F, d ∉ T → w c ≤ w d := by
  induction m generalizing F with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ m ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨a, ha, hmin⟩ := exists_min_image F w hF
      obtain ⟨T, hT, hc, horder⟩ := ih (F.erase a)
      have hn : a ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
      refine ⟨insert a T, insert_subset ha (hT.trans (erase_subset _ _)), ?_, ?_⟩
      · rw [card_insert_of_notMem hn, hc, card_erase_of_mem ha]
        have := card_pos.mpr hF
        omega
      · intro c hc d hd hdT
        rcases mem_insert.mp hc with rfl | hc
        · exact hmin d hd
        · exact horder c hc d (mem_erase.mpr ⟨fun e => hdT (mem_insert.mpr (Or.inl e)), hd⟩)
            (fun h => hdT (mem_insert.mpr (Or.inr h)))
    · have he := not_nonempty_iff_eq_empty.mp hF
      subst F
      exact ⟨∅, Subset.rfl, by simp⟩

def height (q m : Nat) : Nat :=
  (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j))

theorem selectedFamily (q m : Nat) (hm : 0 < m) :
    ∃ (F : Finset (Finset (Fin q))) (c : Finset (Fin q) → Fin m),
      F.card = height q m ∧
      (∀ s ∈ F, s.Nonempty ∧ s ≠ (univ : Finset (Fin q))) ∧
      ∀ s ∈ F, ∀ t ∈ F, c s = c t → s ⊆ t ∨ t ⊆ s := by
  classical
  let U : Finset (Fin q) := univ
  have hU : U.card = q := by simp [U]
  obtain ⟨D⟩ := decomposition U
  let labels := U.powerset.image D.label
  obtain ⟨T, hT, hcard, horder⟩ := chooseFirst D.low m labels
  have hTm : T.card ≤ m := hcard.le.trans (min_le_left _ _)
  let emb : T → Fin m := fun t => Fin.castLE hTm (T.equivFin t)
  have hemb : Function.Injective emb := by
    intro x y h
    exact T.equivFin.injective (Fin.ext (congrArg (fun i : Fin m => i.val) h))
  let c := fun s => if hs : D.label s ∈ T then emb ⟨D.label s, hs⟩ else ⟨0, hm⟩
  let F := U.powerset.filter fun s => D.label s ∈ T ∧ s.card ∈ Ico 1 q
  have memF (s : Finset (Fin q)) : s ∈ F ↔ D.label s ∈ T ∧ s.card ∈ Ico 1 q := by
    simp [F, U]
  refine ⟨F, c, ?_, ?_, ?_⟩
  · unfold height
    rw [card_eq_sum_card_fiberwise
      (f := fun s : Finset (Fin q) => s.card) (t := Ico 1 q) (fun s hs => ((memF s).mp hs).2)]
    apply sum_congr rfl
    intro j hj
    let viable := fun l => D.low l ≤ j ∧ j + D.low l ≤ U.card
    have imageLayer (L : Finset (Finset (Fin q))) (hL : L ⊆ labels) :
        ((U.powersetCard j).filter fun s => D.label s ∈ L).image D.label =
          L.filter viable := by
      ext l
      constructor
      · intro hl
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hl
        obtain ⟨hs, hls⟩ := mem_filter.mp hs
        obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hs
        exact mem_filter.mpr ⟨hls, by simpa only [hsize] using D.bounds _ hsub⟩
      · intro hl
        obtain ⟨hl, hlow, hhigh⟩ := mem_filter.mp hl
        obtain ⟨s, hs, rfl⟩ := mem_image.mp (hL hl)
        obtain ⟨t, ht, hlabel, hsize⟩ :=
          D.fill s (mem_powerset.mp hs) j hlow hhigh
        exact mem_image.mpr ⟨t, mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨ht, hsize⟩, hlabel ▸ hl⟩, hlabel⟩
    have cardLayer (L : Finset (Finset (Fin q))) (hL : L ⊆ labels) :
        ((U.powersetCard j).filter fun s => D.label s ∈ L).card =
          (L.filter viable).card := by
      rw [← imageLayer L hL, card_image_of_injOn]
      intro s hs t ht he
      obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp (mem_filter.mp hs).1
      obtain ⟨hsub', hsize'⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
      exact eq_of_subset_of_card_le
        (subset_of_card_le (D.chain _ hsub _ hsub' he) (by omega)) (by omega)
    have whole : (labels.filter viable).card = Nat.choose q j := by
      rw [← cardLayer labels Subset.rfl]
      have he : ((U.powersetCard j).filter fun s => D.label s ∈ labels) = U.powersetCard j :=
        filter_eq_self.mpr fun s hs =>
          mem_image_of_mem _ (mem_powerset.mpr (mem_powersetCard.mp hs).1)
      rw [he, card_powersetCard, hU]
    have he : F.filter (fun s => s.card = j) =
        (U.powersetCard j).filter (fun s => D.label s ∈ T) := by
      ext s
      simp only [mem_filter, memF, mem_powersetCard]
      constructor
      · exact fun ⟨⟨h, _⟩, hs⟩ => ⟨⟨subset_univ _, hs⟩, h⟩
      · rintro ⟨⟨_, rfl⟩, h⟩
        exact ⟨⟨h, hj⟩, rfl⟩
    rw [he, cardLayer T hT, ← whole]
    by_cases hAll : labels.filter viable ⊆ T
    · have hEq : T.filter viable = labels.filter viable :=
        Subset.antisymm (filter_subset_filter _ hT) (fun l hl =>
          mem_filter.mpr ⟨hAll hl, (mem_filter.mp hl).2⟩)
      rw [hEq, min_eq_right ((card_le_card hAll).trans hTm)]
    · obtain ⟨d, hd, hdT⟩ := not_subset.mp hAll
      obtain ⟨hdL, hdv⟩ := mem_filter.mp hd
      have hFull : T.filter viable = T := filter_eq_self.mpr fun l hl => by
        have h := horder l hl d hdL hdT
        exact ⟨h.trans hdv.1, (Nat.add_le_add_left h j).trans hdv.2⟩
      have hlt : T.card < labels.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hT, fun h => hdT (h ▸ hdL)⟩)
      have hEq : T.card = m := by omega
      have hle : T.card ≤ (labels.filter viable).card := by
        rw [← hFull]
        exact card_le_card (filter_subset_filter _ hT)
      rw [hFull, hEq, min_eq_left (hEq ▸ hle)]
  · intro s hs
    obtain ⟨h1, hq⟩ := mem_Ico.mp ((memF s).mp hs).2
    exact ⟨card_pos.mp h1, (card_lt_iff_ne_univ s).mp (by simpa using hq)⟩
  · intro s hs t ht he
    have hls := ((memF s).mp hs).1
    have hlt := ((memF t).mp ht).1
    exact D.chain _ (subset_univ _) _ (subset_univ _)
      (congrArg Subtype.val (hemb (by simpa [c, hls, hlt] using he)))

def Good {q m k : Nat} (B : Fin (k+1) → Fin m → Finset (Fin q)) : Prop :=
  (∀ t i, B t i ≠ univ) ∧
  (∀ (t : Fin k) i, B t.succ i ⊆ B t.castSucc i) ∧
  ∀ t : Fin k, ∃ S, (∃ i, S ⊆ B t.castSucc i) ∧ ∀ i, ¬ S ⊆ B t.succ i

theorem upper {q m k : Nat} {B : Fin (k+1) → Fin m → Finset (Fin q)}
    (hB : Good B) : k ≤ height q m := by
  classical
  obtain ⟨hp, hb, hw⟩ := hB
  have anti (i : Fin m) : Antitone (fun t => B t i) :=
    Fin.antitone_iff_succ_le.mpr fun t => hb t i
  have witnesses (t : Fin k) : ∃ i, ∀ j, ¬ B t.castSucc i ⊆ B t.succ j := by
    obtain ⟨S, ⟨i, hi⟩, hj⟩ := hw t
    exact ⟨i, fun j h => hj j (hi.trans h)⟩
  choose idx hi using witnesses
  let point := fun t : Fin k => B t.castSucc (idx t)
  have noLater {s t : Fin k} (h : s < t) : point s ≠ point t := by
    intro he
    apply hi s (idx t)
    change point s ⊆ B s.succ (idx t)
    rw [he]
    exact anti (idx t) (show s.succ ≤ t.castSucc from h)
  have inj : Function.Injective point := by
    intro s t h
    rcases lt_trichotomy s t with h' | h' | h'
    · exact (noLater h' h).elim
    · exact h'
    · exact (noLater h' h.symm).elim
  have ranks (t : Fin k) : (point t).card ∈ Ico 1 q := by
    have hn : (point t).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      apply hi t (idx t)
      change point t ⊆ B t.succ (idx t)
      rw [he]
      exact empty_subset _
    have hq := (card_lt_iff_ne_univ (point t)).mpr (hp t.castSucc (idx t))
    exact mem_Ico.mpr ⟨card_pos.mpr hn, by simpa using hq⟩
  let R := fun j => (univ : Finset (Fin k)).filter (fun t => (point t).card = j)
  have hsum : k = (Ico 1 q).sum (fun j => (R j).card) := by
    simpa [R] using (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
      (t := Ico 1 q) (f := fun t => (point t).card) (fun t _ => ranks t))
  rw [hsum]
  apply sum_le_sum
  intro j hj
  apply le_min
  · rw [← Fintype.card_fin m]
    apply card_le_card_of_injOn idx (t := univ) (fun _ _ => mem_univ _)
    intro s hs t ht he
    apply inj
    have hs' := (mem_filter.mp hs).2
    have ht' := (mem_filter.mp ht).2
    rcases le_total s t with h | h
    · have hsub : point t ⊆ point s := by
        change B t.castSucc (idx t) ⊆ B s.castSucc (idx s)
        rw [he]
        exact anti _ h
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    · have hsub : point s ⊆ point t := by
        change B s.castSucc (idx s) ⊆ B t.castSucc (idx t)
        rw [he]
        exact anti _ h
      exact eq_of_subset_of_card_le hsub (by omega)
  · calc
      (R j).card ≤ ((univ : Finset (Fin q)).powersetCard j).card := by
        apply card_le_card_of_injOn point _ (fun _ _ _ _ h => inj h)
        intro t ht
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ht).2⟩
      _ = Nat.choose q j := by simp [card_powersetCard]

def Tops {q m : Nat} (F : Finset (Finset (Fin q))) (c : Finset (Fin q) → Fin m)
    (B : Fin m → Finset (Fin q)) : Prop :=
  ∀ i, (B i = ∅ ∨ B i ∈ F ∧ c (B i) = i) ∧
    ∀ s ∈ F, c s = i → s ⊆ B i

theorem fullRun {q m : Nat} (hq : 0 < q) (c : Finset (Fin q) → Fin m) (n : Nat)
    (F : Finset (Finset (Fin q))) (hn : F.card = n)
    (proper : ∀ s ∈ F, s.Nonempty ∧ s ≠ (univ : Finset (Fin q)))
    (chains : ∀ s ∈ F, ∀ t ∈ F, c s = c t → s ⊆ t ∨ t ⊆ s) :
    ∃ B : Fin (n+1) → Fin m → Finset (Fin q), Good B ∧ Tops F c (B 0) := by
  classical
  have hempty : (∅ : Finset (Fin q)) ≠ univ := by
    intro he
    have h := mem_univ (⟨0, hq⟩ : Fin q)
    rw [← he] at h
    exact notMem_empty _ h
  induction n generalizing F with
  | zero =>
    have hF := card_eq_zero.mp hn
    subst F
    refine ⟨fun _ _ => ∅, ⟨fun _ _ => hempty, ?_, ?_⟩, ?_⟩
    · intro t
      exact Fin.elim0 t
    · intro t
      exact Fin.elim0 t
    · simp [Tops]
  | succ n ih =>
    obtain ⟨s, hs, hmax⟩ := exists_max_image F Finset.card (card_pos.mp (by omega))
    let E := F.erase s
    have hE : E.card = n := by
      simp [E, card_erase_of_mem hs, hn]
    have memOld {t} (ht : t ∈ E) : t ∈ F := (mem_erase.mp ht).2
    obtain ⟨C, hC, htop⟩ := ih E hE (fun t ht => proper t (memOld ht))
      (fun t ht u hu => chains t (memOld ht) u (memOld hu))
    let first := fun i => if i = c s then s else C 0 i
    have first_proper (i) : first i ≠ (univ : Finset (Fin q)) := by
      by_cases h : i = c s
      · simpa [first, h] using (proper s hs).2
      · simpa [first, h] using hC.1 0 i
    have first_step (i) : C 0 i ⊆ first i := by
      by_cases h : i = c s
      · simp only [first, if_pos h]
        rcases (htop i).1 with he | ⟨ht, hc⟩
        · simp [he]
        · exact subset_of_card_le (chains _ (memOld ht) _ hs (hc.trans h)) (hmax _ (memOld ht))
      · simp [first, h]
    have first_change : ∀ i, ¬ s ⊆ C 0 i := by
      intro i h
      rcases (htop i).1 with he | ⟨ht, _⟩
      · exact (proper s hs).1.ne_empty (subset_empty.mp (he ▸ h))
      · exact (mem_erase.mp ht).1 (eq_of_subset_of_card_le h (hmax _ (memOld ht))).symm
    have first_top : Tops F c first := by
      intro i
      by_cases hi : i = c s
      · simp only [first, if_pos hi]
        exact ⟨Or.inr ⟨hs, hi.symm⟩, fun t ht he =>
          subset_of_card_le (chains _ ht _ hs (he.trans hi)) (hmax _ ht)⟩
      · simp only [first, if_neg hi]
        refine ⟨(htop i).1.imp_right (fun ⟨ht, hc⟩ => ⟨memOld ht, hc⟩), ?_⟩
        intro t ht he
        exact (htop i).2 t (mem_erase.mpr ⟨fun h => hi (h ▸ he.symm), ht⟩) he
    let B : Fin (n+1+1) → Fin m → Finset (Fin q) := Fin.cases first C
    have hzero : B 0 = first := Fin.cases_zero
    have hsucc (t : Fin (n+1)) : B t.succ = C t := Fin.cases_succ t
    have hz : (0 : Fin (n+1)).castSucc = 0 := rfl
    have hcast (t : Fin n) : t.succ.castSucc = t.castSucc.succ := by
      apply Fin.ext
      rfl
    refine ⟨B, ⟨?_, ?_, ?_⟩, hzero.symm ▸ first_top⟩
    · intro t
      refine Fin.cases ?_ (fun j => ?_) t
      · rw [hzero]
        exact first_proper
      · rw [hsucc]
        exact hC.1 j
    · intro t
      refine Fin.cases ?_ (fun j => ?_) t
      · rw [hz, hzero, hsucc]
        exact first_step
      · rw [hcast, hsucc, hsucc]
        exact hC.2.1 j
    · intro t
      refine Fin.cases ?_ (fun j => ?_) t
      · rw [hz, hzero, hsucc]
        exact ⟨s, ⟨c s, by simp [first]⟩, first_change⟩
      · rw [hcast, hsucc, hsucc]
        exact hC.2.2 j

theorem takeRun {q m k n : Nat} (hkn : k ≤ n)
    {B : Fin (n+1) → Fin m → Finset (Fin q)} (hB : Good B) :
    ∃ C : Fin (k+1) → Fin m → Finset (Fin q), Good C := by
  let cast (t : Fin (k+1)) : Fin (n+1) := ⟨t.val, by omega⟩
  let step (t : Fin k) : Fin n := ⟨t.val, by omega⟩
  have h₁ (t : Fin k) : cast t.castSucc = (step t).castSucc := rfl
  have h₂ (t : Fin k) : cast t.succ = (step t).succ := rfl
  refine ⟨B ∘ cast, ⟨fun t => hB.1 (cast t), ?_, ?_⟩⟩
  · intro t i
    simpa only [Function.comp_apply, h₁, h₂] using hB.2.1 (step t) i
  · intro t
    simpa only [Function.comp_apply, h₁, h₂] using hB.2.2 (step t)

theorem lower {q m k : Nat} (hq : 0 < q) (hm : 0 < m) (hk : k ≤ height q m) :
    ∃ B : Fin (k+1) → Fin m → Finset (Fin q), Good B := by
  obtain ⟨F, c, hcard, hproper, hchains⟩ := selectedFamily q m hm
  obtain ⟨B, hB, _⟩ := fullRun hq c _ F hcard hproper hchains
  exact takeRun hk hB

end PEqualNP.Outside.L_lib_2949

theorem PEqualNP.Outside.L_lib_2949 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q m k : Nat), 0 < q → 0 < m →
  let Q := Fin q
  let H := (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j))
  let hit := fun (A : Fin m → Finset Q) (S : Finset Q) => ∀ i, ¬ Disjoint (A i) S
  (∃ A : Fin (k+1) → Fin m → Finset Q,
    (∀ t i, (A t i).Nonempty) ∧
    (∀ (t : Fin k) i, A t.castSucc i ⊆ A t.succ i) ∧
    ∀ t : Fin k, ∃ S, ¬ hit (A t.castSucc) S ∧ hit (A t.succ) S) ↔ k ≤ H := by
  classical
  intro q m k hq hm
  dsimp only
  constructor
  · rintro ⟨A, hA, hstep, hhit⟩
    let B := fun t i => (A t i)ᶜ
    have hB : PEqualNP.Outside.L_lib_2949.Good B := by
      refine ⟨?_, fun t i => Finset.compl_subset_compl.mpr (hstep t i), ?_⟩
      · intro t i he
        have hc : (B t i)ᶜ = ∅ := (Finset.compl_eq_empty_iff _).mpr he
        exact (hA t i).ne_empty (by simpa [B] using hc)
      · intro t
        obtain ⟨S, hold, hnew⟩ := hhit t
        obtain ⟨i, hi⟩ : ∃ i, Disjoint (A t.castSucc i) S := by
          simpa only [not_forall, not_not] using hold
        exact ⟨S, ⟨i, Finset.subset_compl_iff_disjoint_left.mpr hi⟩,
          fun j h => hnew j (Finset.subset_compl_iff_disjoint_left.mp h)⟩
    exact PEqualNP.Outside.L_lib_2949.upper hB
  · intro hk
    obtain ⟨B, hp, hstep, hhit⟩ := PEqualNP.Outside.L_lib_2949.lower hq hm hk
    refine ⟨fun t i => (B t i)ᶜ, ?_, fun t i => Finset.compl_subset_compl.mpr (hstep t i), ?_⟩
    · intro t i
      exact Finset.nonempty_iff_ne_empty.mpr fun he =>
        hp t i ((Finset.compl_eq_empty_iff _).mp he)
    · intro t
      obtain ⟨S, ⟨i, hi⟩, hj⟩ := hhit t
      have equiv (C : Finset (Fin q)) : Disjoint Cᶜ S ↔ S ⊆ C := by
        rw [← Finset.subset_compl_iff_disjoint_left, compl_compl]
      exact ⟨S, fun h => h i ((equiv _).mpr hi), fun j h => hj j ((equiv _).mp h)⟩
