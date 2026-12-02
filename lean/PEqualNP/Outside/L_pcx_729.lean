import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_pcx_729

open Finset
open scoped BigOperators Classical

private noncomputable def select {ι : Type*} [Fintype ι] (P : ι → Prop) : Finset ι :=
  univ.filter P

private theorem mem_select {ι : Type*} [Fintype ι] {P : ι → Prop} {i : ι} :
    i ∈ select P ↔ P i := by
  simp [select]

private theorem select_mono {ι : Type*} [Fintype ι] {P Q : ι → Prop}
    (h : ∀ i, P i → Q i) : select P ⊆ select Q :=
  fun i hi => mem_select.mpr (h i (mem_select.mp hi))

private theorem count_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → Prop} {Q : κ → Prop} (f : ι → κ)
    (hf : Function.Injective f) (h : ∀ i, P i → Q (f i)) :
    (select P).card ≤ (select Q).card := by
  rw [← card_image_of_injective (select P) hf]
  apply card_le_card
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact mem_select.mpr (h i (mem_select.mp hi))

private theorem count_cover {ι : Type*} [Fintype ι] {P Q R : ι → Prop}
    (h : ∀ i, P i → Q i ∨ R i) :
    (select P).card ≤ (select Q).card + (select R).card := by
  calc
    _ ≤ (select Q ∪ select R).card := by
      apply card_le_card
      intro i hi
      simpa only [mem_select, mem_union] using h i (mem_select.mp hi)
    _ ≤ _ := card_union_le _ _

private theorem count_compl {ι : Type*} [Fintype ι] (P : ι → Prop) :
    (select P).card + (select fun i => ¬ P i).card = Fintype.card ι := by
  have h : (select fun i => ¬ P i) = univ \ select P := by
    ext i
    simp only [mem_select, mem_sdiff, mem_univ, true_and]
  rw [h, Nat.add_comm, card_sdiff_add_card_eq_card (subset_univ (select P))]
  rfl

private theorem count_fin_lt (m z : Nat) :
    (select fun i : Fin m => i.val < z).card ≤ z := by
  let f : (select fun i : Fin m => i.val < z) → Fin z :=
    fun i => ⟨i.val.val, (mem_select (P := fun i : Fin m => i.val < z)).mp i.property⟩
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (Fin.ext (congrArg (fun x : Fin z => x.val) h))
  simpa using Fintype.card_le_of_injective f hf

private theorem count_fin_tail (m e : Nat) :
    (select fun i : Fin m => m-e ≤ i.val).card ≤ e := by
  let f : (select fun i : Fin m => m-e ≤ i.val) → Fin e := fun i =>
    ⟨i.val.val - (m-e), by
      have := i.val.isLt
      have := mem_select.mp i.property
      omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have hi := mem_select.mp i.property
    have hj := mem_select.mp j.property
    have he : i.val.val - (m-e) = j.val.val - (m-e) := congrArg Fin.val h
    exact Subtype.ext (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective f hf

private theorem wrong_iff {r : Option Bool} {b : Bool} :
    r = some (!b) ↔ r ≠ none ∧ r ≠ some b := by
  cases r with
  | none => simp
  | some c => cases b <;> cases c <;> decide

private theorem differing {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private def history (reply : Nat → List (Option Bool) → Option Bool) :
    Nat → List (Option Bool)
  | 0 => []
  | k+1 => history reply k ++ [reply k (history reply k)]

private theorem history_length (reply : Nat → List (Option Bool) → Option Bool) (k : Nat) :
    (history reply k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [history, ih]

private theorem history_take (reply : Nat → List (Option Bool) → Option Bool)
    (m k : Nat) (hk : k ≤ m) :
    (history reply m).take k = history reply k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hk with h | h
    · subst k
      exact List.take_of_length_le (by rw [history_length])
    · rw [history, List.take_append_of_le_length]
      · exact ih (by omega)
      · simpa only [history_length] using Nat.le_of_lt_succ h

private theorem history_tabulate (reply : Nat → List (Option Bool) → Option Bool) (m : Nat) :
    List.ofFn (fun i : Fin m => reply i.val (history reply i.val)) = history reply m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, history]
    change List.ofFn (fun i : Fin m => reply i.val (history reply i.val)) ++
      [reply m (history reply m)] = _
    rw [ih]

private theorem history_congr_prefix (r s : Nat → List (Option Bool) → Option Bool)
    (k : Nat) (h : ∀ j < k, ∀ w, r j w = s j w) :
    history r k = history s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [history, ih (fun j hj => h j (by omega)), h k (by omega)]

private noncomputable def lies {m : Nat} (y : Fin m → Option Bool) (b : Fin m → Bool) :=
  select fun i => y i = some (!(b i))

private theorem mem_lies {m : Nat} {y : Fin m → Option Bool} {b : Fin m → Bool} {i : Fin m} :
    i ∈ lies y b ↔ y i ≠ none ∧ y i ≠ some (b i) :=
  mem_select.trans wrong_iff

private noncomputable def erasures {m : Nat} (y : Fin m → Option Bool) :=
  select fun i => y i = none

private noncomputable def disagreements {m : Nat} (b c : Fin m → Bool) :=
  select fun i => b i ≠ c i

private theorem distance_le {m : Nat} (y : Fin m → Option Bool) (b c : Fin m → Bool) :
    (disagreements b c).card ≤ (erasures y).card + (lies y b).card + (lies y c).card := by
  have h₁ : (disagreements b c).card ≤
      (erasures y).card + (select fun i => y i = some (!(b i)) ∨ y i = some (!(c i))).card := by
    apply count_cover
    intro i hi
    by_cases hy : y i = none
    · exact Or.inl hy
    · refine Or.inr ?_
      by_cases hb : y i = some (b i)
      · exact Or.inr (hb.trans (congrArg some (differing hi)))
      · exact Or.inl (wrong_iff.mpr ⟨hy, hb⟩)
  have h₂ : (select fun i => y i = some (!(b i)) ∨ y i = some (!(c i))).card ≤
      (lies y b).card + (lies y c).card := count_cover fun _ h => h
  omega

private theorem common_fixed {m e z : Nat} {b c : Fin m → Bool}
    (h : (disagreements b c).card ≤ 2*e+z) :
    ∃ y : Fin m → Option Bool, (erasures y).card ≤ z ∧
      (lies y b).card ≤ e ∧ (lies y c).card ≤ e := by
  let H := disagreements b c
  obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq (s := H) (min_le_left H.card z)
  let U := H \ E
  obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq (s := U) (min_le_left U.card e)
  have hUc : U.card = H.card - E.card := card_sdiff_of_subset hE
  have hrest : (U \ L).card ≤ e := by
    rw [card_sdiff_of_subset hL]
    change H.card ≤ 2*e+z at h
    omega
  let y (i : Fin m) : Option Bool := if i ∈ E then none else
    some (if i ∈ L then c i else b i)
  refine ⟨y, ?_, ?_, ?_⟩
  · calc
      (erasures y).card ≤ E.card := card_le_card (by
        intro i hi
        have he := mem_select.mp hi
        by_contra hne
        simp [y, hne] at he)
      _ ≤ z := by omega
  · calc
      (lies y b).card ≤ L.card := card_le_card (by
        intro i hi
        have hw := mem_lies.mp hi
        by_contra hn
        by_cases he : i ∈ E
        · exact hw.1 (by simp [y, he])
        · exact hw.2 (by simp [y, he, hn]))
      _ ≤ e := by omega
  · refine (card_le_card (show lies y c ⊆ U \ L from ?_)).trans hrest
    intro i hi
    have hw := mem_lies.mp hi
    have he : i ∉ E := fun hE' => hw.1 (by simp [y, hE'])
    have hl : i ∉ L := fun hL' => hw.2 (by simp [y, he, hL'])
    have hd : b i ≠ c i := fun hb => hw.2 (by simp [y, he, hl, hb])
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_select.mpr hd, he⟩, hl⟩

private def response {X A : Type*} (eval : X → A → Bool)
    (ask : Nat → List (Option Bool) → A) (adapt : Bool)
    (x : X) (w : List (Option Bool)) (i : Nat) : Bool :=
  eval x (ask i (if adapt then w.take i else []))

private def worksFor {X A : Type*} (eval : X → A → Bool) (valid : X → Prop)
    (target : X) (e z m : Nat) (adapt : Bool) : Prop :=
  ∃ (ask : Nat → List (Option Bool) → A) (answer : List (Option Bool) → Bool),
    ∀ x, valid x → ∀ y : Fin m → Option Bool,
      (erasures y).card ≤ z →
      (lies y (fun i => response eval ask adapt x (List.ofFn y) i.val)).card ≤ e →
      (answer (List.ofFn y) = true ↔ x = target)

private theorem fixed_necessary {X A : Type*} {eval : X → A → Bool} {valid : X → Prop}
    {target : X} {e z m : Nat} (hT : valid target)
    (h : worksFor eval valid target e z m false) :
    ∃ q : Fin m → A, ∀ x, valid x → x ≠ target →
      2*e+z+1 ≤ (disagreements (fun i => eval x (q i)) (fun i => eval target (q i))).card := by
  obtain ⟨ask, answer, h⟩ := h
  refine ⟨fun i => ask i.val [], ?_⟩
  intro x hx hn
  by_contra! hd
  obtain ⟨y, hE, hX, hY⟩ := common_fixed (show
    (disagreements (fun i : Fin m => eval x (ask i.val []))
      (fun i : Fin m => eval target (ask i.val []))).card ≤ 2*e+z by omega)
  have hy := (h target hT y hE (by simpa [response] using hY)).mpr rfl
  exact hn ((h x hx y hE (by simpa [response] using hX)).mp hy)

private theorem fixed_sufficient {X A : Type*} {eval : X → A → Bool} {valid : X → Prop}
    {target : X} {e z m k : Nat} (pad : A) (hk : k ≤ m) (q : Fin k → A)
    (h : ∀ x, valid x → x ≠ target →
      2*e+z+1 ≤ (disagreements (fun i => eval x (q i)) (fun i => eval target (q i))).card) :
    worksFor eval valid target e z m false := by
  let ask (i : Nat) (_ : List (Option Bool)) : A := if hi : i < k then q ⟨i, hi⟩ else pad
  let bits (x : X) (i : Fin m) := eval x (ask i.val [])
  let answer (w : List (Option Bool)) : Bool :=
    decide ((lies (fun i : Fin m => (w[i.val]?).getD none) (bits target)).card ≤ e)
  refine ⟨ask, answer, ?_⟩
  intro x hx y he hl
  change (lies y (bits x)).card ≤ e at hl
  have ha : answer (List.ofFn y) = true ↔ (lies y (bits target)).card ≤ e := by
    have ht (i : Fin m) : ((List.ofFn y)[i.val]?).getD none = y i := by
      have hi : i.val < (List.ofFn y).length := by simpa using i.isLt
      rw [List.getElem?_eq_getElem hi]
      simp
    simp only [answer, ht, decide_eq_true_eq]
  rw [ha]
  constructor
  · intro ht
    by_contra hn
    have hdist := distance_le y (bits x) (bits target)
    have hc : (disagreements (fun i => eval x (q i)) (fun i => eval target (q i))).card ≤
        (disagreements (bits x) (bits target)).card := by
      apply count_le (fun i : Fin k => Fin.castLE hk i)
      · intro i j hij
        exact Fin.ext (congrArg (fun x : Fin m => x.val) hij)
      · intro i hi
        simpa [bits, ask, i.isLt] using hi
    have hd := h x hx hn
    omega
  · rintro rfl
    exact hl

private theorem adaptive_necessary {X A : Type*} {eval : X → A → Bool} {valid : X → Prop}
    {target : X} {e z m : Nat} (hT : valid target) (hne : ∃ x, valid x ∧ x ≠ target)
    (h : worksFor eval valid target e z m true) :
    ∃ k, k + (e+z) ≤ m ∧ ∃ q : Fin k → A, ∀ x, valid x → x ≠ target →
      e+1 ≤ (disagreements (fun i => eval x (q i)) (fun i => eval target (q i))).card := by
  obtain ⟨ask, answer, hworks⟩ := h
  let k := m-e-z
  let honest (j : Nat) (w : List (Option Bool)) : Option Bool :=
    if j < z then none else some (eval target (ask j w))
  let q (i : Fin k) : A := ask (i.val+z) (history honest (i.val+z))
  have hq : ∀ x, valid x → x ≠ target →
      e+1 ≤ (disagreements (fun i => eval x (q i)) (fun i => eval target (q i))).card := by
    intro x hx hxt
    by_contra! hd
    let r (j : Nat) (w : List (Option Bool)) : Option Bool :=
      if j < z then none else
        if j < m-e then some (eval target (ask j w)) else some (eval x (ask j w))
    let y (i : Fin m) := r i.val (history r i.val)
    let B (v : X) (i : Fin m) := eval v (ask i.val (history r i.val))
    have hB (v : X) (i : Fin m) : response eval ask true v (List.ofFn y) i.val = B v i := by
      rw [response, if_pos rfl]
      change eval v (ask i.val ((List.ofFn (fun j : Fin m => r j.val (history r j.val))).take i.val)) = _
      rw [history_tabulate, history_take r m i.val (Nat.le_of_lt i.isLt)]
    have he : (erasures y).card ≤ z := by
      refine (card_le_card (select_mono (fun i hi => ?_))).trans (count_fin_lt m z)
      by_contra! hn
      by_cases ht : i.val < m-e <;> simp [y, r, hn, ht] at hi
    have hY : (lies y (B target)).card ≤ e := by
      refine (card_le_card (select_mono (fun i hi => ?_))).trans (count_fin_tail m e)
      by_contra! hn
      have hw := wrong_iff.mp hi
      by_cases hz' : i.val < z
      · exact hw.1 (by simp [y, r, hz'])
      · exact hw.2 (by simp [y, r, hz', hn, B])
    let time (i : Fin k) : Fin m := ⟨i.val+z, by have := i.isLt; dsimp [k] at this; omega⟩
    have hXsub : lies y (B x) ⊆
        (disagreements (fun i => eval x (q i)) (fun i => eval target (q i))).image time := by
      intro i hi
      have hw := mem_lies.mp hi
      have hz' : ¬ i.val < z := fun hz' => hw.1 (by simp [y, r, hz'])
      have ht : i.val < m-e := by
        by_contra hn
        exact hw.2 (by simp [y, r, hz', hn, B])
      have ht' : history r i.val = history honest i.val := by
        apply history_congr_prefix
        intro j hj w
        simp [r, honest, show j < m-e by omega]
      let j : Fin k := ⟨i.val-z, by dsimp [k]; omega⟩
      have hj : j.val+z = i.val := by dsimp [j]; omega
      have hqj : q j = ask i.val (history r i.val) := by simp only [q, hj, ht']
      refine mem_image.mpr ⟨j, mem_select.mpr ?_, Fin.ext hj⟩
      change eval x (q j) ≠ eval target (q j)
      rw [hqj]
      intro hEq
      exact hw.2 (by simp [y, r, hz', ht, B, hEq])
    have hc := (card_le_card hXsub).trans (card_image_le (f := time))
    have hX : (lies y (B x)).card ≤ e := by omega
    have hy := (hworks target hT y he (by simpa only [hB] using hY)).mpr rfl
    exact hxt ((hworks x hx y he (by simpa only [hB] using hX)).mp hy)
  have hk : 0 < k := by
    obtain ⟨x, hx, hxt⟩ := hne
    have hq' := hq x hx hxt
    have hcard : (disagreements (fun i => eval x (q i))
        (fun i => eval target (q i))).card ≤ k := by
      exact (card_le_card (subset_univ _)).trans_eq (by simp)
    omega
  refine ⟨k, ?_, q, hq⟩
  dsimp [k] at hk ⊢
  omega

private def advance {k : Nat} (expect : Fin k → Bool) (j : Nat) (r : Option Bool) : Nat :=
  if h : j < k then
    if r = some (expect ⟨j, h⟩) then j+1 else j
  else j

private def cursor {k : Nat} (expect : Fin k → Bool) (w : List (Option Bool)) : Nat :=
  w.foldl (advance expect) 0

private theorem step_hit (p : Nat → Nat) (h0 : p 0 = 0)
    (hs : ∀ i, p (i+1) ≤ p i+1) (t j : Nat) (hj : j < p t) :
    ∃ i < t, p i = j ∧ p (i+1) = j+1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : j < p t
    · obtain ⟨i, hi, hp, hp'⟩ := ih h
      exact ⟨i, by omega, hp, hp'⟩
    · specialize hs t
      exact ⟨t, by omega, by omega, by omega⟩

private theorem adaptive_sufficient {X A : Type*} {eval : X → A → Bool} {valid : X → Prop}
    {target : X} {e z m k : Nat} (pad : A) (hk : k+(e+z) ≤ m) (q : Fin k → A)
    (h : ∀ x, valid x → x ≠ target →
      e+1 ≤ (disagreements (fun i => eval x (q i)) (fun i => eval target (q i))).card) :
    worksFor eval valid target e z m true := by
  let expect (j : Fin k) := eval target (q j)
  let ask (_ : Nat) (w : List (Option Bool)) : A :=
    if hg : cursor expect w < k then q ⟨cursor expect w, hg⟩ else pad
  refine ⟨ask, fun w => decide (cursor expect w = k), ?_⟩
  intro x hx y he hl
  let reply (i : Nat) (_ : List (Option Bool)) := if hi : i < m then y ⟨i, hi⟩ else none
  let p (i : Nat) := cursor expect (history reply i)
  let B (v : X) (i : Fin m) := response eval ask true v (List.ofFn y) i.val
  have hy : List.ofFn y = history reply m := by
    convert history_tabulate reply m using 2
    funext i
    simp [reply, i.isLt]
  have hp (i : Nat) : p (i+1) = advance expect (p i) (reply i (history reply i)) := by
    simp [p, cursor, history, List.foldl_append]
  have hpFin (i : Fin m) : p (i.val+1) = advance expect (p i.val) (y i) := by
    simp [hp, reply, i.isLt]
  have h0 : p 0 = 0 := rfl
  have hstep (i : Nat) : p i ≤ p (i+1) ∧ p (i+1) ≤ p i+1 := by
    rw [hp]
    unfold advance
    split
    · split <;> omega
    · omega
  have hmono : Monotone p := monotone_nat_of_le_succ fun i => (hstep i).1
  have hbounded (i : Nat) : p i ≤ k := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [hp]
      unfold advance
      split
      · split <;> omega
      · exact ih
  have hB (v : X) (i : Fin m) (hj : p i.val < k) : B v i = eval v (q ⟨p i.val, hj⟩) := by
    change eval v (ask i.val ((List.ofFn y).take i.val)) = _
    rw [hy, history_take reply m i.val (Nat.le_of_lt i.isLt)]
    change eval v (if h : p i.val < k then q ⟨p i.val, h⟩ else pad) = _
    rw [dif_pos hj]
  change (lies y (B x)).card ≤ e at hl
  rw [decide_eq_true_eq, hy]
  change p m = k ↔ x = target
  constructor
  · intro hf
    by_contra hne
    have hit (j : Fin k) : ∃ i : Fin m, p i.val = j.val ∧ p (i.val+1) = j.val+1 := by
      obtain ⟨i, hi, hi₁, hi₂⟩ := step_hit p h0 (fun j => (hstep j).2) m j.val
        (by rw [hf]; exact j.isLt)
      exact ⟨⟨i, hi⟩, hi₁, hi₂⟩
    choose f hf using hit
    have hfi : Function.Injective f := by
      intro j j' hij
      exact Fin.ext ((hf j).1.symm.trans (hij ▸ (hf j').1))
    have hcl : (disagreements (fun i => eval x (q i)) (fun i => eval target (q i))).card ≤
        (lies y (B x)).card := by
      apply count_le f hfi
      intro j hj
      have hlt : p (f j).val < k := (hf j).1.symm ▸ j.isLt
      have hEq : (⟨p (f j).val, hlt⟩ : Fin k) = j := Fin.ext (hf j).1
      have hsucc := (hf j).2
      have hpred := (hf j).1
      rw [hpFin, advance, dif_pos hlt, hEq] at hsucc
      have hr : y (f j) = some (expect j) := by
        split at hsucc
        · assumption
        · omega
      rw [hB x (f j) hlt, hEq, hr]
      exact congrArg some (differing (Ne.symm hj))
    have hd := h x hx hne
    omega
  · intro hEq
    subst x
    by_contra hne
    have hlt : p m < k := by have := hbounded m; omega
    let good (i : Fin m) := y i = some (B target i)
    have hgood (i : Fin m) (hg : good i) : p (i.val+1) = p i.val+1 := by
      have hi : p i.val < k := (hmono (Nat.le_of_lt i.isLt)).trans_lt hlt
      have hr := hB target i hi
      rw [hpFin, advance, dif_pos hi, if_pos]
      exact hg.trans (congrArg some hr)
    let f : select good → Fin (p m) := fun i =>
      ⟨p i.val.val, by
        have hs := hgood i.val (mem_select.mp i.property)
        have hm := hmono (show i.val.val+1 ≤ m from i.val.isLt)
        omega⟩
    have hstrict {i j : select good} (hij : i.val.val < j.val.val) :
        p i.val.val < p j.val.val := by
      have hs := hgood i.val (mem_select.mp i.property)
      have hm := hmono (show i.val.val+1 ≤ j.val.val by omega)
      omega
    have hfi : Function.Injective f := by
      intro i j hij
      have hEq : p i.val.val = p j.val.val := congrArg Fin.val hij
      rcases lt_trichotomy i.val.val j.val.val with h | h | h
      · have := hstrict h
        omega
      · exact Subtype.ext (Fin.ext h)
      · have := hstrict h
        omega
    have hg : (select good).card ≤ p m := by simpa using Fintype.card_le_of_injective f hfi
    have hb : (select fun i => ¬ good i).card ≤ (erasures y).card + (lies y (B target)).card := by
      apply count_cover
      intro i hi
      by_cases hn : y i = none
      · exact Or.inl hn
      · exact Or.inr (wrong_iff.mpr ⟨hn, hi⟩)
    have ht : (select good).card + (select fun i => ¬ good i).card = m := by
      simpa using count_compl good
    omega

private abbrev Edge (n : Nat) := Fin n × Fin n

private def pm {n : Nat} (G : Finset (Edge n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ G

private theorem pm_mono {n : Nat} {A B : Finset (Edge n)} (h : A ⊆ B) :
    pm A → pm B := fun ⟨p, hp⟩ => ⟨p, fun i => h (hp i)⟩

private def nbr {n : Nat} (G : Finset (Edge n)) (I : Finset (Fin n)) : Finset (Fin n) :=
  (G.filter (fun u => u.1 ∈ I)).image Prod.snd

private theorem mem_nbr {n : Nat} {G : Finset (Edge n)} {I : Finset (Fin n)} {j : Fin n} :
    j ∈ nbr G I ↔ ∃ i ∈ I, (i,j) ∈ G := by
  unfold nbr
  constructor
  · rintro h
    obtain ⟨⟨i, j'⟩, hij, rfl⟩ := mem_image.mp h
    exact ⟨i, (mem_filter.mp hij).2, (mem_filter.mp hij).1⟩
  · rintro ⟨i, hi, hij⟩
    exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨hij, hi⟩, rfl⟩

private theorem hall {ι κ : Type*} [Fintype ι] [Fintype κ] (rel : ι → κ → Prop) :
    (∀ I : Finset ι, I.card ≤ (select fun j => ∃ i ∈ I, rel i j).card) ↔
      ∃ f : ι → κ, Function.Injective f ∧ ∀ i, rel i (f i) := by
  have h (I : Finset ι) :
      (I.biUnion fun i => select (rel i)) = select (fun j => ∃ i ∈ I, rel i j) := by
    ext j
    simp only [mem_biUnion, mem_select]
  simpa only [h, mem_select] using
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => select (rel i)))

private theorem pm_hall {n : Nat} (G : Finset (Edge n)) :
    pm G ↔ ∀ I : Finset (Fin n), I.card ≤ (nbr G I).card := by
  have h (I : Finset (Fin n)) :
      nbr G I = select (fun j => ∃ i ∈ I, (i,j) ∈ G) := by
    ext j
    rw [mem_nbr, mem_select]
  simp only [h]
  rw [hall]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, p.injective, hp⟩
  · rintro ⟨f, hfi, hf⟩
    exact ⟨Equiv.ofBijective f ⟨hfi, Finite.surjective_of_injective hfi⟩, hf⟩

private theorem blocked {n : Nat} (G : Finset (Edge n)) (R C : Finset (Fin n))
    (h : R.card + C.card = n+1) : ¬ pm (G \ R.product C) := by
  intro hp
  have hn := (pm_hall _).mp hp R
  have hs : nbr (G \ R.product C) R ⊆ univ \ C := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := mem_nbr.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _, fun hc => (mem_sdiff.mp hij).2
      (mem_product.mpr ⟨hi, hc⟩)⟩
  have hc := card_le_card hs
  rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin] at hc
  have hCn : C.card ≤ n := by simpa using card_le_card (subset_univ C)
  omega

private theorem find_block {n : Nat} {A : Finset (Edge n)} (h : ¬ pm A) :
    ∃ R C : Finset (Fin n), R.card+C.card = n+1 ∧ Disjoint A (R.product C) := by
  rw [pm_hall] at h
  push Not at h
  obtain ⟨R, hR⟩ := h
  let U := univ \ nbr A R
  have hR' : R.card ≤ n := by simpa using card_le_card (subset_univ R)
  have hU : n+1-R.card ≤ U.card := by
    dsimp [U]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨C, hC, hCn⟩ := exists_subset_card_eq hU
  refine ⟨R, C, by omega, disjoint_left.mpr ?_⟩
  intro u hu hRC
  have h' := mem_product.mp hRC
  exact (mem_sdiff.mp (hC h'.2)).2
    (mem_nbr.mpr ⟨u.1, h'.1, by simpa only [Prod.mk.eta] using hu⟩)

private noncomputable def weight {n : Nat} (Y : Finset (Edge n)) (d : Nat) (i j : Fin n) : Nat :=
  if (i,j) ∈ Y then d else 0

private theorem weight_rect {n : Nat} (Y : Finset (Edge n)) (d : Nat)
    (I J : Finset (Fin n)) :
    (∑ i ∈ I, ∑ j ∈ J, weight Y d i j) =
      d*(Y.filter (fun u => u.1 ∈ I ∧ u.2 ∈ J)).card := by
  have h (u : Edge n) : weight Y d u.1 u.2 =
      d * (if u ∈ Y then 1 else 0) := by cases u; simp [weight, mul_ite]
  have hf : ((I.product J).filter fun u => u ∈ Y) =
      Y.filter (fun u => u.1 ∈ I ∧ u.2 ∈ J) := by
    ext ⟨i,j⟩
    simp only [mem_filter]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂, mem_product.mp h₁⟩,
      fun ⟨h₁,h₂⟩ => ⟨mem_product.mpr h₂, h₁⟩⟩
  calc
    _ = ∑ u ∈ I.product J, weight Y d u.1 u.2 :=
      (Finset.sum_product I J (fun u : Edge n => weight Y d u.1 u.2)).symm
    _ = ∑ u ∈ I.product J, d * (if u ∈ Y then 1 else 0) :=
      Finset.sum_congr rfl (fun u _ => h u)
    _ = d * ((I.product J).filter (fun u => u ∈ Y)).card := by
      rw [← Finset.mul_sum]
      exact congrArg (d * ·) (Finset.sum_boole (R := Nat) (fun u => u ∈ Y) (I.product J))
    _ = _ := congrArg (fun s : Finset (Edge n) => d * s.card) hf

private theorem weight_row {n : Nat} (Y : Finset (Edge n)) (d : Nat) (i : Fin n) :
    (∑ j, weight Y d i j) = d*(Y.filter fun u => u.1 = i).card := by
  simpa only [Finset.sum_singleton, mem_singleton, mem_univ, and_true] using
    weight_rect Y d {i} univ

private theorem weight_col {n : Nat} (Y : Finset (Edge n)) (d : Nat) (j : Fin n) :
    (∑ i, weight Y d i j) = d*(Y.filter fun u => u.2 = j).card := by
  simpa only [Finset.sum_singleton, mem_singleton, mem_univ, true_and] using
    weight_rect Y d univ {j}

private theorem weight_cross {n : Nat} (Y : Finset (Edge n)) (d : Nat)
    (I J : Finset (Fin n)) :
    (∑ i ∈ univ \ I, ∑ j ∈ J, weight Y d i j) =
      d*(Y.filter fun u => u.1 ∉ I ∧ u.2 ∈ J).card := by
  simpa only [mem_sdiff, mem_univ, true_and] using weight_rect Y d (univ \ I) J

private theorem sum_cut {n : Nat} (W : Fin n → Fin n → Nat) (I J : Finset (Fin n))
    (h : ∀ i ∈ I, ∀ j ∉ J, W i j = 0) :
    (∑ i ∈ I, ∑ j, W i j) + (∑ i ∈ univ \ I, ∑ j ∈ J, W i j) =
      ∑ j ∈ J, ∑ i, W i j := by
  have hrestrict : (∑ i ∈ I, ∑ j, W i j) = ∑ i ∈ I, ∑ j ∈ J, W i j := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (Finset.sum_subset (subset_univ J) fun j _ hj => h i hi j hj).symm
  rw [hrestrict, Nat.add_comm, Finset.sum_sdiff (subset_univ I), Finset.sum_comm]

private theorem sum_fixed {ι : Type*} (I : Finset ι) (a : Nat) :
    (∑ _i ∈ I, a) = a*I.card := by
  rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]

private theorem sum_indicator_card {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∑ i, if P i then (1 : Nat) else 0) = (select P).card := by
  have h : univ.filter P = select P := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_select]
  exact (Finset.sum_boole (R := Nat) P univ).trans (congrArg Finset.card h)

private theorem count_fin_succ {a : Nat} (P : Fin (a+1) → Prop) [DecidablePred P] :
    (select P).card = (if P 0 then 1 else 0) + (select fun i : Fin a => P i.succ).card := by
  rw [← sum_indicator_card P, Fin.sum_univ_succ, sum_indicator_card (fun i : Fin a => P i.succ)]

private theorem matrix_support_pm {n a : Nat} (W : Fin n → Fin n → Nat) (ha : 0 < a)
    (hr : ∀ i, (∑ j, W i j) = a) (hc : ∀ j, (∑ i, W i j) = a) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, 0 < W i (p i) := by
  let G := select (fun u : Edge n => 0 < W u.1 u.2)
  suffices hp : pm G by
    obtain ⟨p, hp⟩ := hp
    exact ⟨p, fun i => (mem_select (P := fun u : Edge n => 0 < W u.1 u.2)).mp (hp i)⟩
  apply (pm_hall G).mpr
  intro I
  let J := nbr G I
  have hz (i) (hi : i ∈ I) (j) (hj : j ∉ J) : W i j = 0 := by
    by_contra h
    exact hj (mem_nbr.mpr ⟨i, hi, mem_select.mpr (Nat.pos_of_ne_zero h)⟩)
  have hh := sum_cut W I J hz
  simp_rw [hr, hc, sum_fixed] at hh
  exact Nat.le_of_mul_le_mul_left (by omega : a*I.card ≤ a*J.card) ha

private theorem decompose {n a : Nat} (W : Fin n → Fin n → Nat)
    (hr : ∀ i, (∑ j, W i j) = a) (hc : ∀ j, (∑ i, W i j) = a) :
    ∃ p : Fin a → Equiv.Perm (Fin n), ∀ i j,
      (select fun t => p t i = j).card = W i j := by
  induction a generalizing W with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have hW : W i j ≤ ∑ j, W i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [hr] at hW
    have hcard : (select fun t : Fin 0 => (Fin.elim0 t : Equiv.Perm (Fin n)) i = j).card ≤ 0 :=
      (card_le_card (subset_univ _)).trans_eq (by simp)
    omega
  | succ a ih =>
    obtain ⟨p, hp⟩ := matrix_support_pm W (Nat.succ_pos a) hr hc
    let U (i j : Fin n) : Nat := W i j - (if p i = j then 1 else 0)
    have hU (i j : Fin n) : U i j + (if p i = j then 1 else 0) = W i j := by
      by_cases h : p i = j
      · have hpos : 0 < W i j := h ▸ hp i
        simp only [U, if_pos h]
        omega
      · simp [U, h]
    have hur (i : Fin n) : (∑ j, U i j) = a := by
      have hsum := congrArg (fun f : Fin n → Nat => ∑ j, f j) (funext (hU i))
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true, hr] at hsum
      omega
    have huc (j : Fin n) : (∑ i, U i j) = a := by
      have hsum := congrArg (fun f : Fin n → Nat => ∑ i, f i) (funext (fun i => hU i j))
      have he (i : Fin n) : p i = j ↔ i = p.symm j := p.eq_symm_apply.symm
      simp only [Finset.sum_add_distrib, he, Finset.sum_ite_eq', mem_univ, if_true, hc] at hsum
      omega
    obtain ⟨q, hq⟩ := ih U hur huc
    let Q : Fin (a+1) → Equiv.Perm (Fin n) := Fin.cases p q
    let P (i j : Fin n) (t : Fin (a+1)) := Q t i = j
    refine ⟨Q, fun i j => ?_⟩
    change (select (P i j)).card = _
    rw [count_fin_succ (P i j)]
    have htail : (select fun t : Fin a => P i j t.succ) = select (fun t : Fin a => q t i = j) := by
      ext t
      simp only [P, Q, mem_select, Fin.cases_succ]
    have hhead : (if P i j 0 then 1 else 0 : Nat) = if p i = j then 1 else 0 := by
      have he : P i j 0 ↔ p i = j := by simp only [P, Q, Fin.cases_zero]
      split <;> simp_all
    rw [htail, hhead, hq]
    exact (Nat.add_comm _ _).trans (hU i j)

private def capacity {n : Nat} (G Y : Finset (Edge n)) (d a : Nat) : Prop :=
  (∀ i : Fin n, d*(Y.filter (fun u => u.1 = i)).card ≤ a ∧
                 d*(Y.filter (fun u => u.2 = i)).card ≤ a) ∧
  (∀ I : Finset (Fin n),
    let J := nbr G I
    a*I.card + d*(Y.filter (fun u => u.1 ∉ I ∧ u.2 ∈ J)).card ≤ a*J.card)

private noncomputable def positive {n : Nat} (G Y : Finset (Edge n)) (d a : Nat) : Prop :=
  ∃ p : Fin a → Equiv.Perm (Fin n), (∀ t i, (i, p t i) ∈ G) ∧
    ∀ u ∈ Y, d ≤ (select fun t => p t u.1 = u.2).card

private theorem capacity_necessary {n d a : Nat} {G Y : Finset (Edge n)}
    (h : positive G Y d a) : capacity G Y d a := by
  obtain ⟨p, hp, hcount⟩ := h
  let W (i j : Fin n) := (select fun t => p t i = j).card
  have hrow (i : Fin n) : (∑ j, W i j) = a := by
    calc
      (∑ j, W i j) = ∑ j, ∑ t, if p t i = j then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => (sum_indicator_card _).symm
      _ = a := by
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq]
  have hcol (j : Fin n) : (∑ i, W i j) = a := by
    calc
      (∑ i, W i j) = ∑ i, ∑ t, if p t i = j then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => (sum_indicator_card _).symm
      _ = a := by
        rw [Finset.sum_comm]
        have he (t : Fin a) (i : Fin n) : p t i = j ↔ i = (p t).symm j := (p t).eq_symm_apply.symm
        simp [he, Finset.sum_ite_eq']
  have hdom (i j : Fin n) : weight Y d i j ≤ W i j := by
    by_cases hy : (i,j) ∈ Y
    · simpa only [weight, if_pos hy, W] using hcount (i,j) hy
    · simp [weight, hy]
  constructor
  · intro i
    constructor
    · rw [← weight_row, ← hrow i]
      exact Finset.sum_le_sum (fun j _ => hdom i j)
    · rw [← weight_col, ← hcol i]
      exact Finset.sum_le_sum (fun j _ => hdom j i)
  · intro I
    let J := nbr G I
    have hz (i) (hi : i ∈ I) (j) (hj : j ∉ J) : W i j = 0 := by
      apply card_eq_zero.mpr
      ext t
      simp only [W, mem_select, notMem_empty, iff_false]
      intro he
      exact hj (mem_nbr.mpr ⟨i, hi, he ▸ hp t i⟩)
    have hh := sum_cut W I J hz
    simp_rw [hrow, hcol, sum_fixed] at hh
    have hcross : (∑ i ∈ univ \ I, ∑ j ∈ J, weight Y d i j) ≤
        ∑ i ∈ univ \ I, ∑ j ∈ J, W i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hdom i j
    change a*I.card + d*(Y.filter (fun u => u.1 ∉ I ∧ u.2 ∈ J)).card ≤ a*J.card
    rw [← weight_cross]
    omega

private theorem sigma_card {n : Nat} (r : Fin n → Nat)
    (P : (Σ i, Fin (r i)) → Prop) :
    (select P).card = ∑ i, (select fun j : Fin (r i) => P ⟨i,j⟩).card := by
  have h : select P = univ.sigma (fun i => select fun j : Fin (r i) => P ⟨i,j⟩) := by
    ext u
    rcases u with ⟨i,j⟩
    simp only [Finset.mem_sigma, mem_univ, true_and, mem_select]
  rw [h, Finset.card_sigma]

private theorem sigma_index_card {n : Nat} (r : Fin n → Nat) (I : Finset (Fin n)) :
    (select fun x : Σ i, Fin (r i) => x.1 ∈ I).card = ∑ i ∈ I, r i := by
  rw [sigma_card]
  have hI : univ.filter (fun i => i ∈ I) = I := by ext; simp
  conv_rhs => rw [← hI, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ I
  · have hs : (select fun _ : Fin (r i) => i ∈ I) = univ := by ext; simp [mem_select, hi]
    rw [hs, if_pos hi, card_univ, Fintype.card_fin]
  · have hs : (select fun _ : Fin (r i) => i ∈ I) = ∅ := by ext; simp [mem_select, hi]
    rw [hs, if_neg hi, card_empty]

private theorem residual_match {n : Nat} (G : Finset (Edge n)) (r c : Fin n → Nat)
    (hcard : (∑ i, r i) = ∑ i, c i)
    (hcut : ∀ I : Finset (Fin n), (∑ i ∈ I, r i) ≤ ∑ j ∈ nbr G I, c j) :
    ∃ f : (Σ i, Fin (r i)) ≃ (Σ j, Fin (c j)), ∀ i, (i.1, (f i).1) ∈ G := by
  let rel (i : Σ i, Fin (r i)) (j : Σ j, Fin (c j)) := (i.1, j.1) ∈ G
  obtain ⟨f, hinj, hf⟩ := (hall rel).mp (by
    intro S
    let I := S.image Sigma.fst
    have hS : S ⊆ select (fun i : Σ j, Fin (r j) => i.1 ∈ I) := by
      intro i hi
      exact mem_select.mpr (mem_image_of_mem _ hi)
    have hJ : (select fun j : Σ j, Fin (c j) => ∃ i ∈ S, rel i j) =
        select (fun j : Σ j, Fin (c j) => j.1 ∈ nbr G I) := by
      ext j
      simp only [mem_select, mem_nbr, I, mem_image, rel]
      constructor
      · rintro ⟨i, hi, hij⟩
        exact ⟨i.1, ⟨i, hi, rfl⟩, hij⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, hij⟩
        exact ⟨i, hi, hij⟩
    have hSc := card_le_card hS
    rw [sigma_index_card] at hSc
    rw [hJ, sigma_index_card]
    exact hSc.trans (hcut I))
  have hfc : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨hinj, by simpa only [Fintype.card_sigma, Fintype.card_fin] using hcard⟩
  exact ⟨Equiv.ofBijective f hfc, hf⟩

private theorem count_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : ι → Prop} {Q : κ → Prop} (f : ι ≃ κ) (h : ∀ i, P i ↔ Q (f i)) :
    (select P).card = (select Q).card := by
  apply le_antisymm
  · exact count_le f f.injective (fun i => (h i).mp)
  · apply count_le f.symm f.symm.injective
    intro i hi
    apply (h (f.symm i)).mpr
    simpa only [Equiv.apply_symm_apply] using hi

private theorem extra_matrix {n : Nat} {G : Finset (Edge n)} {r c : Fin n → Nat}
    (f : (Σ i, Fin (r i)) ≃ (Σ j, Fin (c j))) (hf : ∀ i, (i.1, (f i).1) ∈ G) :
    ∃ V : Fin n → Fin n → Nat,
      (∀ i, (∑ j, V i j) = r i) ∧ (∀ j, (∑ i, V i j) = c j) ∧
      (∀ i j, (i,j) ∉ G → V i j = 0) := by
  let V (i j : Fin n) := (select fun k : Fin (r i) => (f ⟨i,k⟩).1 = j).card
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i
    calc
      (∑ j, V i j) = ∑ j, ∑ k : Fin (r i), if (f ⟨i,k⟩).1 = j then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => (sum_indicator_card _).symm
      _ = r i := by
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq]
  · intro j
    have h := count_equiv f (P := fun i => (f i).1 = j) (Q := fun i => i.1 ∈ ({j} : Finset _))
      (fun i => by rw [mem_singleton])
    rw [sigma_card r, sigma_index_card] at h
    simpa only [V, Finset.sum_singleton] using h
  · intro i j hn
    apply card_eq_zero.mpr
    ext k
    simp only [V, mem_select, notMem_empty, iff_false]
    intro hj
    exact hn (hj ▸ hf ⟨i,k⟩)

private theorem capacity_sufficient {n d a : Nat} {G Y : Finset (Edge n)}
    (hYG : Y ⊆ G) (h : capacity G Y d a) : positive G Y d a := by
  obtain ⟨hdeg, hcut⟩ := h
  let r (i : Fin n) := a - (∑ j, weight Y d i j)
  let c (j : Fin n) := a - (∑ i, weight Y d i j)
  have hr (i : Fin n) : r i + (∑ j, weight Y d i j) = a := by
    exact Nat.sub_add_cancel (by rw [weight_row]; exact (hdeg i).1)
  have hc (j : Fin n) : c j + (∑ i, weight Y d i j) = a := by
    exact Nat.sub_add_cancel (by rw [weight_col]; exact (hdeg j).2)
  have hR (I : Finset (Fin n)) :
      (∑ i ∈ I, r i) + (∑ i ∈ I, ∑ j, weight Y d i j) = a*I.card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hr, sum_fixed]
  have hC (J : Finset (Fin n)) :
      (∑ j ∈ J, c j) + (∑ j ∈ J, ∑ i, weight Y d i j) = a*J.card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hc, sum_fixed]
  have hbalance : (∑ i, r i) = ∑ i, c i := by
    have h₁ := hR univ
    have h₂ := hC univ
    rw [Finset.sum_comm (f := fun i j => weight Y d i j)] at h₁
    omega
  have hzero (i j : Fin n) (hh : (i,j) ∉ G) : weight Y d i j = 0 :=
    if_neg (fun hy => hh (hYG hy))
  have hHall (I : Finset (Fin n)) : (∑ i ∈ I, r i) ≤ ∑ j ∈ nbr G I, c j := by
    let J := nbr G I
    have h₁ := hR I
    have h₂ := hC J
    have h₃ := sum_cut (weight Y d) I J (fun i hi j hj =>
      hzero i j (fun hh => hj (mem_nbr.mpr ⟨i,hi,hh⟩)))
    have h₄ := hcut I
    change a*I.card + d*(Y.filter (fun u => u.1 ∉ I ∧ u.2 ∈ J)).card ≤ a*J.card at h₄
    rw [weight_cross] at h₃
    change (∑ i ∈ I, r i) ≤ ∑ j ∈ J, c j
    omega
  obtain ⟨f, hf⟩ := residual_match G r c hbalance hHall
  obtain ⟨V, hVr, hVc, hVzero⟩ := extra_matrix f hf
  let W (i j : Fin n) := V i j + weight Y d i j
  have hWr (i : Fin n) : (∑ j, W i j) = a := by
    simp only [W, Finset.sum_add_distrib, hVr, hr]
  have hWc (j : Fin n) : (∑ i, W i j) = a := by
    simp only [W, Finset.sum_add_distrib, hVc, hc]
  obtain ⟨p, hp⟩ := decompose W hWr hWc
  refine ⟨p, ?_, ?_⟩
  · intro t i
    by_contra hn
    have hz : W i (p t i) = 0 := by simp [W, hVzero i _ hn, hzero i _ hn]
    have ht : 0 < (select fun t' => p t' i = p t i).card := card_pos.mpr ⟨t, mem_select.mpr rfl⟩
    rw [hp, hz] at ht
    omega
  · rintro ⟨i,j⟩ hy
    rw [hp]
    simp [W, weight, hy]

private def available {n : Nat} (F : Finset (Edge n)) := univ \ F

private noncomputable def readMask {n : Nat} (F X A : Finset (Edge n)) : Bool :=
  decide (pm ((F ∪ X) ∩ A))

private theorem read_true {n : Nat} {F X A : Finset (Edge n)} :
    readMask F X A = true ↔ pm ((F ∪ X) ∩ A) := by
  simp only [readMask, decide_eq_true_eq]

private theorem read_false {n : Nat} {F X A : Finset (Edge n)} :
    readMask F X A = false ↔ ¬ pm ((F ∪ X) ∩ A) :=
  decide_eq_false_iff_not

private theorem bit_order {a b : Bool} (h : a = true → b = true) (hd : a ≠ b) :
    a = false ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem read_mono {n : Nat} {F X Y A : Finset (Edge n)} (h : X ⊆ Y) :
    readMask F X A = true → readMask F Y A = true := by
  intro hx
  apply read_true.mpr (pm_mono ?_ (read_true.mp hx))
  intro u hu
  have ⟨hu, ha⟩ := mem_inter.mp hu
  exact mem_inter.mpr ⟨mem_union.mpr ((mem_union.mp hu).imp_right fun hy => h hy), ha⟩

private theorem insert_union_right {n : Nat} (F Y : Finset (Edge n)) (u : Edge n) :
    F ∪ insert u Y = insert u (F ∪ Y) := by
  ext x
  simp only [mem_union, mem_insert]
  tauto

private noncomputable def negative {n : Nat}
    (G D Y : Finset (Edge n)) (d b : Nat) : Prop :=
  ∃ R C : Fin b → Finset (Fin n),
    (∀ i, (R i).card + (C i).card = n+1) ∧
    ∀ u ∈ D \ Y, d ≤ (select fun i => pm (insert u (G \ (R i).product (C i)))).card

private noncomputable def separates {n k : Nat} (F Y : Finset (Edge n))
    (d : Nat) (q : Fin k → Finset (Edge n)) : Prop :=
  ∀ X ⊆ available F, X ≠ Y →
    d ≤ (disagreements (fun i => readMask F X (q i)) (fun i => readMask F Y (q i))).card

private noncomputable def enumerate {ι : Type*} (S : Finset ι) : Fin S.card ≃ S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

private theorem count_enum {ι : Type*} [Fintype ι] {S : Finset ι} {P : ι → Prop}
    {Q : Fin S.card → Prop} (hS : ∀ i, P i → i ∈ S)
    (hQ : ∀ j, P (enumerate S j).val → Q j) :
    (select P).card ≤ (select Q).card := by
  let f (j : Fin S.card) := (enumerate S j).val
  have hsub : select P ⊆ (select Q).image f := by
    intro i hi
    have hpi := mem_select.mp hi
    let j := (enumerate S).symm ⟨i, hS i hpi⟩
    have hj : f j = i := congrArg Subtype.val ((enumerate S).apply_symm_apply ⟨i, hS i hpi⟩)
    have hpj : P (enumerate S j).val := by
      change P (f j)
      rw [hj]
      exact hpi
    exact mem_image.mpr ⟨j, mem_select.mpr (hQ j hpj), hj⟩
  exact (card_le_card hsub).trans card_image_le

private theorem plan_necessary {n k d : Nat} {F Y : Finset (Edge n)}
    (hY : Y ⊆ available F) (q : Fin k → Finset (Edge n)) (hq : separates F Y d q) :
    ∃ a b, a+b = k ∧ positive (F ∪ Y) Y d a ∧ negative (F ∪ Y) (available F) Y d b := by
  let G := F ∪ Y
  let P := select fun i : Fin k => readMask F Y (q i) = true
  let N := select fun i : Fin k => ¬ readMask F Y (q i) = true
  let a := P.card
  let b := N.card
  have hab : a+b = k := by
    simpa only [a, b, P, N, Fintype.card_fin] using
      count_compl (fun i : Fin k => readMask F Y (q i) = true)
  have hpos (i : Fin a) : pm (G ∩ q (enumerate P i).val) :=
    read_true.mp ((mem_select (P := fun j : Fin k => readMask F Y (q j) = true)).mp
      (enumerate P i).property)
  have hneg (i : Fin b) : ¬ pm (G ∩ q (enumerate N i).val) :=
    fun hp => ((mem_select (P := fun j : Fin k => ¬ readMask F Y (q j) = true)).mp
      (enumerate N i).property) (read_true.mpr hp)
  choose p hp using hpos
  have hblock (i : Fin b) :
      ∃ R C : Finset (Fin n), R.card+C.card = n+1 ∧
        Disjoint (G ∩ q (enumerate N i).val) (R.product C) := find_block (hneg i)
  choose R C hRC hdisj using hblock
  refine ⟨a, b, hab, ⟨p, fun t i => (mem_inter.mp (hp t i)).1, ?_⟩, R, C, hRC, ?_⟩
  · intro u hu
    let X := Y.erase u
    have hXY : X ⊆ Y := erase_subset _ _
    have hXD : X ⊆ available F := hXY.trans hY
    have hne : X ≠ Y := by
      intro h
      have hmem : u ∈ X := by rw [h]; exact hu
      exact notMem_erase u Y hmem
    have hd := hq X hXD hne
    refine hd.trans (count_enum (S := P) ?_ ?_)
    · intro i hi
      exact mem_select.mpr (bit_order (read_mono hXY) hi).2
    · intro t ht
      have hfalse := (bit_order (read_mono hXY) ht).1
      by_contra hn
      have hp' : pm ((F ∪ X) ∩ q (enumerate P t).val) := by
        refine ⟨p t, fun i => ?_⟩
        have ⟨hg, hq'⟩ := mem_inter.mp (hp t i)
        refine mem_inter.mpr ⟨?_, hq'⟩
        apply mem_union.mpr
        rcases mem_union.mp hg with hf | hy
        · exact Or.inl hf
        · refine Or.inr (mem_erase.mpr ⟨?_, hy⟩)
          intro he
          have hi : i = u.1 := congrArg Prod.fst he
          exact hn (hi ▸ congrArg Prod.snd he)
      exact (read_false.mp hfalse) hp'
  · intro u hu
    let X := insert u Y
    have hu' := mem_sdiff.mp hu
    have hYX : Y ⊆ X := subset_insert _ _
    have hXD : X ⊆ available F := insert_subset hu'.1 hY
    have hne : X ≠ Y := fun h => hu'.2 (h ▸ mem_insert_self u Y)
    have hd := hq X hXD hne
    refine hd.trans (count_enum (S := N) ?_ ?_)
    · intro i hi
      have hy := (bit_order (read_mono hYX) (Ne.symm hi)).1
      exact mem_select.mpr (by rw [hy]; decide)
    · intro t ht
      have hx := (bit_order (read_mono hYX) (Ne.symm ht)).2
      refine pm_mono ?_ (read_true.mp hx)
      intro v hv
      have ⟨hG, hvq⟩ := mem_inter.mp hv
      change v ∈ F ∪ insert u Y at hG
      rw [insert_union_right] at hG
      rcases mem_insert.mp hG with hvu | hvG
      · exact mem_insert.mpr (Or.inl hvu)
      · exact mem_insert.mpr (Or.inr (mem_sdiff.mpr
          ⟨hvG, fun hvc => disjoint_left.mp (hdisj t) (mem_inter.mpr ⟨hvG, hvq⟩) hvc⟩))

private noncomputable def permMask {n : Nat} (p : Equiv.Perm (Fin n)) : Finset (Edge n) :=
  select fun u => p u.1 = u.2

private def blockMask {n : Nat} (G : Finset (Edge n)) (R C : Finset (Fin n)) :
    Finset (Edge n) :=
  univ \ (G ∩ R.product C)

private theorem block_at_target {n : Nat} (G : Finset (Edge n)) (R C : Finset (Fin n)) :
    G ∩ blockMask G R C = G \ R.product C := by
  ext u
  simp only [blockMask, mem_inter, mem_sdiff, mem_univ, true_and]
  tauto

private theorem plan_sufficient {n a b d : Nat} {F Y : Finset (Edge n)}
    (hY : Y ⊆ available F) (hP : positive (F ∪ Y) Y d a)
    (hN : negative (F ∪ Y) (available F) Y d b) :
    ∃ q : Fin (a+b) → Finset (Edge n), separates F Y d q := by
  let G := F ∪ Y
  obtain ⟨p, hp, hpc⟩ := hP
  obtain ⟨R,C,hRC,hnc⟩ := hN
  let q : Fin (a+b) → Finset (Edge n) :=
    Fin.addCases (fun i => permMask (p i)) (fun i => blockMask G (R i) (C i))
  have hqp (i : Fin a) : q (Fin.castAdd b i) = permMask (p i) := by
    simp [q, Fin.addCases_left]
  have hqn (i : Fin b) : q (Fin.natAdd a i) = blockMask G (R i) (C i) := by
    simp [q, Fin.addCases_right]
  have hqpY (i : Fin a) : readMask F Y (q (Fin.castAdd b i)) = true := by
    rw [hqp]
    exact read_true.mpr ⟨p i, fun j => mem_inter.mpr ⟨hp i j, mem_select.mpr rfl⟩⟩
  have hqnY (i : Fin b) : readMask F Y (q (Fin.natAdd a i)) = false := by
    rw [hqn, read_false]
    change ¬ pm (G ∩ blockMask G (R i) (C i))
    rw [block_at_target]
    exact blocked G (R i) (C i) (hRC i)
  refine ⟨q, ?_⟩
  intro X hX hne
  by_cases hYX : Y ⊆ X
  · have hex : ∃ u ∈ X, u ∉ Y := by
      by_contra! hh
      exact hne (Subset.antisymm hh hYX)
    obtain ⟨u, huX, huY⟩ := hex
    have hd := hnc u (mem_sdiff.mpr ⟨hX huX, huY⟩)
    refine hd.trans (count_le (Fin.natAdd a) ?_ ?_)
    · intro i j h
      have hh : a + i.val = a + j.val := congrArg (fun t : Fin (a+b) => t.val) h
      exact Fin.ext (by omega)
    · intro i hi
      change readMask F X (q (Fin.natAdd a i)) ≠ readMask F Y (q (Fin.natAdd a i))
      rw [hqnY, hqn]
      have hpm : pm ((F ∪ X) ∩ blockMask G (R i) (C i)) := by
        refine pm_mono ?_ hi
        intro v hv
        rcases mem_insert.mp hv with hvu | hvG
        · subst v
          have hnot : u ∉ G := fun h => (mem_union.mp h).elim
            (mem_sdiff.mp (hX huX)).2 huY
          exact mem_inter.mpr ⟨mem_union.mpr (Or.inr huX),
            mem_sdiff.mpr ⟨mem_univ _, fun h => hnot (mem_inter.mp h).1⟩⟩
        · obtain ⟨hg, hno⟩ := mem_sdiff.mp hvG
          exact mem_inter.mpr ⟨mem_union.mpr ((mem_union.mp hg).imp_right fun hh => hYX hh),
            mem_sdiff.mpr ⟨mem_univ _, fun hh => hno (mem_inter.mp hh).2⟩⟩
      rw [read_true.mpr hpm]
      decide
  · have hex : ∃ u ∈ Y, u ∉ X := by
      by_contra! hh
      exact hYX (fun u hu => hh u hu)
    obtain ⟨u, huY, huX⟩ := hex
    have huF : u ∉ F := (mem_sdiff.mp (hY huY)).2
    refine (hpc u huY).trans (count_le (Fin.castAdd b) ?_ ?_)
    · intro i j h
      exact Fin.ext (congrArg (fun t : Fin (a+b) => t.val) h)
    · intro i (hi : p i u.1 = u.2)
      change readMask F X (q (Fin.castAdd b i)) ≠ readMask F Y (q (Fin.castAdd b i))
      rw [hqpY, hqp]
      have hpm : ¬ pm ((F ∪ X) ∩ permMask (p i)) := by
        rintro ⟨s, hs⟩
        have hmem := hs u.1
        have he : p i u.1 = s u.1 :=
          (mem_select (P := fun v : Edge n => p i v.1 = v.2)).mp (mem_inter.mp hmem).2
        have heu : (u.1, s u.1) = u := Prod.ext rfl (he.symm.trans hi)
        have hbad : u ∈ F ∪ X := heu ▸ (mem_inter.mp hmem).1
        exact (mem_union.mp hbad).elim huF huX
      rw [read_false.mpr hpm]
      decide

private theorem available_distinct {n : Nat} {F Y : Finset (Edge n)}
    (hD : (available F).Nonempty) (hY : Y ⊆ available F) :
    ∃ X : Finset (Edge n), X ⊆ available F ∧ X ≠ Y := by
  obtain ⟨u, hu⟩ := hD
  by_cases hy : u ∈ Y
  · exact ⟨Y.erase u, (erase_subset _ _).trans hY, fun h => notMem_erase u Y (h.symm ▸ hy)⟩
  · exact ⟨insert u Y, insert_subset hu hY, fun h => hy (h ▸ mem_insert_self u Y)⟩

private noncomputable def specification {n : Nat} (F Y : Finset (Edge n))
    (e z m : Nat) (adapt : Bool) : Prop :=
  let d := if adapt then e+1 else 2*e+z+1
  ∃ a b, a+b+(if adapt then e+z else 0) ≤ m ∧
    capacity (F ∪ Y) Y d a ∧ negative (F ∪ Y) (available F) Y d b

private theorem characterization {n e z m : Nat} {adapt : Bool} {F Y : Finset (Edge n)}
    (hD : (available F).Nonempty) (hY : Y ⊆ available F) :
    worksFor (readMask F) (fun X => X ⊆ available F) Y e z m adapt ↔
      specification F Y e z m adapt := by
  have hYG : Y ⊆ F ∪ Y := subset_union_right
  cases adapt with
  | false =>
    change worksFor (readMask F) (fun X => X ⊆ available F) Y e z m false ↔
      ∃ a b, a+b+0 ≤ m ∧ capacity (F ∪ Y) Y (2*e+z+1) a ∧
        negative (F ∪ Y) (available F) Y (2*e+z+1) b
    constructor
    · intro hw
      obtain ⟨q, hq⟩ := fixed_necessary (valid := fun X => X ⊆ available F) (target := Y) hY hw
      obtain ⟨a,b,hab,hp,hn⟩ := plan_necessary hY q hq
      exact ⟨a,b, by omega, capacity_necessary hp, hn⟩
    · rintro ⟨a,b,hm,hc,hn⟩
      obtain ⟨q,hq⟩ := plan_sufficient hY (capacity_sufficient hYG hc) hn
      exact fixed_sufficient ∅ (by omega) q hq
  | true =>
    change worksFor (readMask F) (fun X => X ⊆ available F) Y e z m true ↔
      ∃ a b, a+b+(e+z) ≤ m ∧ capacity (F ∪ Y) Y (e+1) a ∧
        negative (F ∪ Y) (available F) Y (e+1) b
    constructor
    · intro hw
      obtain ⟨k,hk,q,hq⟩ := adaptive_necessary (valid := fun X => X ⊆ available F) (target := Y)
        hY (available_distinct hD hY) hw
      obtain ⟨a,b,hab,hp,hn⟩ := plan_necessary hY q hq
      exact ⟨a,b, by omega, capacity_necessary hp, hn⟩
    · rintro ⟨a,b,hm,hc,hn⟩
      obtain ⟨q,hq⟩ := plan_sufficient hY (capacity_sufficient hYG hc) hn
      exact adaptive_sufficient ∅ hm q hq

private theorem filter_functions_congr {α : Type*} (P Q : α → Prop)
    (dp : DecidablePred P) (dq : DecidablePred Q) (h : ∀ x, P x ↔ Q x) :
    @Finset.filter α P dp = @Finset.filter α Q dq :=
  funext fun s => @Finset.filter_congr α P Q dp dq s (fun x _ => h x)

private theorem decide_congr_explicit (P Q : Prop) (dp : Decidable P) (dq : Decidable Q)
    (h : P ↔ Q) : @decide P dp = @decide Q dq := by
  have he : P = Q := propext h
  subst Q
  exact congrArg (@decide P) (Subsingleton.elim dp dq)

end PEqualNP.Outside.L_pcx_729

theorem PEqualNP.Outside.L_pcx_729 : (
letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ (n e z m : Nat) (adapt : Bool) (F Y : Finset (Fin n × Fin n)),
  let E := Fin n × Fin n
  let D := Finset.univ \ F
  let G := F ∪ Y
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  let works : Prop :=
    ∃ (ask : Nat → List (Option Bool) → Finset E) (answer : List (Option Bool) → Bool),
      ∀ X ⊆ D, ∀ y : Fin m → Option Bool,
        let w := List.ofFn y
        let bit := fun i : Fin m =>
          decide (pm ((F ∪ X) ∩ ask i.val (if adapt then w.take i.val else [])))
        (Finset.univ.filter (fun i : Fin m => y i = none)).card ≤ z →
        (Finset.univ.filter (fun i : Fin m => y i = some (!(bit i)))).card ≤ e →
        (answer w = true ↔ X = Y)
  let d := if adapt then e+1 else 2*e+z+1
  D.Nonempty → Y ⊆ D → (works ↔ ∃ a b : Nat,
    a+b+(if adapt then e+z else 0) ≤ m ∧
    (∀ i : Fin n, d*(Y.filter (fun u => u.1 = i)).card ≤ a ∧
                   d*(Y.filter (fun u => u.2 = i)).card ≤ a) ∧
    (∀ I : Finset (Fin n),
      let J := (G.filter (fun u => u.1 ∈ I)).image Prod.snd
      a*I.card + d*(Y.filter (fun u => u.1 ∉ I ∧ u.2 ∈ J)).card ≤ a*J.card) ∧
    ∃ R C : Fin b → Finset (Fin n),
      (∀ i, (R i).card + (C i).card = n+1) ∧
      ∀ u ∈ D \ Y, d ≤ (Finset.univ.filter (fun i : Fin b =>
        pm (insert u (G \ (R i).product (C i))))).card)
) := by
  dsimp only
  intro n e z m adapt F Y hD hY
  have hD' : (PEqualNP.Outside.L_pcx_729.available F).Nonempty := by
    obtain ⟨u, hu⟩ := hD
    refine ⟨u, ?_⟩
    simpa only [PEqualNP.Outside.L_pcx_729.available, Finset.mem_sdiff, Finset.mem_univ,
      true_and] using hu
  have hY' : Y ⊆ PEqualNP.Outside.L_pcx_729.available F := by
    intro u hu
    have h := hY hu
    simpa only [PEqualNP.Outside.L_pcx_729.available, Finset.mem_sdiff, Finset.mem_univ,
      true_and] using h
  have h := PEqualNP.Outside.L_pcx_729.characterization (F := F) (Y := Y)
    (e := e) (z := z) (m := m) (adapt := adapt) hD' hY'
  simp only [PEqualNP.Outside.L_pcx_729.worksFor, PEqualNP.Outside.L_pcx_729.response,
    PEqualNP.Outside.L_pcx_729.erasures, PEqualNP.Outside.L_pcx_729.lies,
    PEqualNP.Outside.L_pcx_729.select, PEqualNP.Outside.L_pcx_729.readMask,
    PEqualNP.Outside.L_pcx_729.pm, PEqualNP.Outside.L_pcx_729.available,
    PEqualNP.Outside.L_pcx_729.specification, PEqualNP.Outside.L_pcx_729.capacity,
    PEqualNP.Outside.L_pcx_729.nbr, PEqualNP.Outside.L_pcx_729.negative, and_assoc] at h
  convert h using 1 <;> congr! 24
  all_goals
    refine PEqualNP.Outside.L_pcx_729.filter_functions_congr _ _ _ _ ?_
    intro i
    (try simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_insert]) <;> congr! 24
  refine PEqualNP.Outside.L_pcx_729.decide_congr_explicit _ _ _ _ ?_
  simp only [Finset.mem_inter, Finset.mem_union] <;> congr! 24
