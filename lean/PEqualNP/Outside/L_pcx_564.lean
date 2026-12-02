import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace PEqualNP.Outside.L_pcx_564

private def board {p q n : Nat} [DecidableEq (Fin n × Fin n)]
    (L : Fin p → Fin n × Fin n) (R : Fin q → Fin n × Fin n)
    (F : Finset (Fin n × Fin n)) (A : Finset (Fin p)) (B : Finset (Fin q)) :=
  F ∪ (A.image L ∪ B.image R)

private theorem board_inter {p q n : Nat} [DecidableEq (Fin n × Fin n)]
    [DecidableEq (Fin p)] [DecidableEq (Fin q)]
    (L : Fin p → Fin n × Fin n) (R : Fin q → Fin n × Fin n)
    (F : Finset (Fin n × Fin n))
    (hL : Function.Injective L) (hR : Function.Injective R)
    (hLR : Disjoint (Finset.univ.image L) (Finset.univ.image R))
    (X A : Finset (Fin p)) (Y B : Finset (Fin q)) :
    board L R F X Y ∩ board L R F A B = board L R F (X ∩ A) (Y ∩ B) := by
  classical
  have noCross {e : Fin n × Fin n} {S : Finset (Fin p)} {T : Finset (Fin q)}
      (hS : e ∈ S.image L) (hT : e ∈ T.image R) : False :=
    Finset.disjoint_left.mp hLR
      (Finset.image_subset_image (Finset.subset_univ S) hS)
      (Finset.image_subset_image (Finset.subset_univ T) hT)
  ext e
  simp only [board, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases h₁ with hf | hx | hy
    · exact Or.inl hf
    · rcases h₂ with hf | ha | hb
      · exact Or.inl hf
      · exact Or.inr (Or.inl (by
          exact (Finset.image_inter X A hL).symm ▸ Finset.mem_inter.mpr ⟨hx, ha⟩))
      · exact (noCross hx hb).elim
    · rcases h₂ with hf | ha | hb
      · exact Or.inl hf
      · exact (noCross ha hy).elim
      · exact Or.inr (Or.inr (by
          exact (Finset.image_inter Y B hR).symm ▸ Finset.mem_inter.mpr ⟨hy, hb⟩))
  · rintro (hf | hx | hy)
    · exact ⟨Or.inl hf, Or.inl hf⟩
    · rw [Finset.image_inter X A hL, Finset.mem_inter] at hx
      exact ⟨Or.inr (Or.inl hx.1), Or.inr (Or.inl hx.2)⟩
    · rw [Finset.image_inter Y B hR, Finset.mem_inter] at hy
      exact ⟨Or.inr (Or.inr hy.1), Or.inr (Or.inr hy.2)⟩

private abbrev Rect (α β : Type) := Finset α × Finset β

private def Plan (α β : Type) : (r : Nat) → (Fin r → Nat) → Type
  | 0, _ => Bool
  | r+1, w =>
      (Fin (w 0) → Rect α β) × ((Fin (w 0) → Bool) → Plan α β r (fun j => w j.succ))

private def readRow {m : Nat} (row : List Bool) (t : Fin m) : Bool :=
  row[t.val]?.getD false

private theorem readRow_map {m : Nat} (f : Fin m → Bool) :
    readRow ((List.finRange m).map f) = f := by
  funext t
  unfold readRow
  rw [List.getElem?_map]
  simp

private def Plan.ask {α β : Type} : {r : Nat} → {w : Fin r → Nat} →
    Plan α β r w → (j : Fin r) → List (List Bool) → Fin (w j) → Rect α β
  | 0, _, _, j, _ => Fin.elim0 j
  | r+1, w, p, j, hist =>
      Fin.cases (motive := fun j => Fin (w j) → Rect α β)
        p.1 (fun j => Plan.ask (p.2 (readRow (hist.headD []))) j hist.tail) j

private def Plan.output {α β : Type} : {r : Nat} → {w : Fin r → Nat} →
    Plan α β r w → List (List Bool) → Bool
  | 0, _, p, _ => p
  | r+1, _, p, hist => Plan.output (p.2 (readRow (hist.headD []))) hist.tail

private def Plan.execute {α β : Type} : {r : Nat} → {w : Fin r → Nat} →
    Plan α β r w → (Rect α β → Bool) → Bool
  | 0, _, p, _ => p
  | r+1, _, p, observe => Plan.execute (p.2 (fun t => observe (p.1 t))) observe

private def Plan.step {α β : Type} {r : Nat} {w : Fin r → Nat}
    (p : Plan α β r w) (observe : Rect α β → Bool)
    (hist : List (List Bool)) (j : Fin r) : List (List Bool) :=
  hist ++ [(List.finRange (w j)).map (fun t => observe (Plan.ask p j hist t))]

private theorem Plan.fold_shift {α β : Type} {r : Nat} {w : Fin (r+1) → Nat}
    (p : Plan α β (r+1) w) (observe : Rect α β → Bool) (row : List Bool)
    (js : List (Fin r)) (hist : List (List Bool)) :
    (js.map Fin.succ).foldl (Plan.step p observe) (row :: hist) =
      row :: js.foldl (Plan.step (p.2 (readRow row)) observe) hist := by
  induction js generalizing hist with
  | nil => rfl
  | cons j js ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hs : Plan.step p observe (row :: hist) j.succ =
          row :: Plan.step (p.2 (readRow row)) observe hist j := by
        simp only [Plan.step, List.cons_append, Plan.ask, Fin.cases_succ,
          List.headD_cons, List.tail_cons]
      rw [hs, ih]

private theorem Plan.output_fold {α β : Type} {r : Nat} {w : Fin r → Nat}
    (p : Plan α β r w) (observe : Rect α β → Bool) :
    Plan.output p ((List.finRange r).foldl (Plan.step p observe) []) =
      Plan.execute p observe := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [List.finRange_succ, List.foldl_cons]
      let row := (List.finRange (w 0)).map (fun t => observe (p.1 t))
      have hs : Plan.step p observe [] 0 = [row] := by
        simp only [Plan.step, List.nil_append, Plan.ask, Fin.cases_zero, row]
      rw [hs]
      change Plan.output p ((List.map Fin.succ (List.finRange r)).foldl
        (Plan.step p observe) (row :: [])) = _
      rw [Plan.fold_shift]
      change Plan.output (p.2 (readRow row))
        ((List.finRange r).foldl (Plan.step (p.2 (readRow row)) observe) []) = _
      rw [ih]
      simp only [row, readRow_map, Plan.execute]


private structure Placement (α : Type) (m s : Nat) where
  entry : Fin m → Fin s → Option α
  unique : ∀ {i i' t t' a}, entry i t = some a → entry i' t' = some a →
    i = i' ∧ t = t'

private def Placement.initial {p m s : Nat} : Placement (Fin p) m s where
  entry i t := let u := (finProdFinEquiv : Fin m × Fin s ≃ Fin (m*s)) (i,t)
    if hu : u.val < p then some ⟨u.val, hu⟩ else none
  unique := by
    intro i i' t t' a ha ha'
    dsimp only at ha ha'
    split at ha <;> try contradiction
    split at ha' <;> try contradiction
    have e : finProdFinEquiv (i,t) = finProdFinEquiv (i',t') := by
      apply Fin.ext
      exact (congrArg Fin.val (Option.some.inj ha)).trans
        (congrArg Fin.val (Option.some.inj ha')).symm
    have hp := finProdFinEquiv.injective e
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private theorem Placement.initial_covers {p m s : Nat} (hp : p ≤ m*s) (a : Fin p) :
    ∃ i t, (Placement.initial (p := p) (m := m) (s := s)).entry i t = some a := by
  let u : Fin (m*s) := Fin.castLE hp a
  obtain ⟨⟨i,t⟩, e⟩ := finProdFinEquiv.surjective u
  refine ⟨i, t, ?_⟩
  change (if hu : (finProdFinEquiv (i,t)).val < p
    then some ⟨(finProdFinEquiv (i,t)).val, hu⟩ else none) = some a
  rw [e]
  exact dif_pos a.isLt

private def Placement.split {α : Type} {m b s : Nat}
    (A : Placement α m (b*s)) : Placement α (m*b) s where
  entry i t :=
    let z := (finProdFinEquiv : Fin m × Fin b ≃ Fin (m*b)).symm i
    A.entry z.1 (finProdFinEquiv (z.2, t))
  unique := by
    intro i i' t t' a ha ha'
    let e : Fin m × Fin b ≃ Fin (m*b) := finProdFinEquiv
    have h := A.unique ha ha'
    have hd := finProdFinEquiv.injective h.2
    refine ⟨e.symm.injective ?_, congrArg Prod.snd hd⟩
    exact Prod.ext h.1 (congrArg Prod.fst hd)

private theorem Placement.split_covers {α : Type} {m b s : Nat}
    {A : Placement α m (b*s)} {a : α} (ha : ∃ i t, A.entry i t = some a) :
    ∃ i t, A.split.entry i t = some a := by
  obtain ⟨i, t, ha⟩ := ha
  obtain ⟨⟨d,u⟩, e⟩ := finProdFinEquiv.surjective t
  refine ⟨finProdFinEquiv (i,d), u, ?_⟩
  simpa only [Placement.split, Equiv.symm_apply_apply, e] using ha

private noncomputable def Placement.block {α : Type} [Fintype α] {m s : Nat}
    (A : Placement α m s) (i : Fin m) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => ∃ t, A.entry i t = some a)

private theorem Placement.mem_block {α : Type} [Fintype α] {m s : Nat}
    (A : Placement α m s) (i : Fin m) (a : α) :
    a ∈ A.block i ↔ ∃ t, A.entry i t = some a := by
  simp only [Placement.block, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def Placement.retain {α : Type} {m s : Nat}
    (A : Placement α m s) (S : Finset (Fin m)) (cap : Nat) : Placement α cap s where
  entry i t := if hi : i.val < S.card then A.entry (S.equivFin.symm ⟨i.val, hi⟩).val t
      else none
  unique := by
    intro i i' t t' a ha ha'
    split at ha <;> try contradiction
    split at ha' <;> try contradiction
    obtain ⟨hi, ht⟩ := A.unique ha ha'
    refine ⟨Fin.ext ?_, ht⟩
    exact congrArg (@Fin.val S.card) (S.equivFin.symm.injective (Subtype.ext hi))

private theorem Placement.retain_covers {α : Type} {m s cap : Nat}
    {A : Placement α m s} {S : Finset (Fin m)} (hS : S.card ≤ cap)
    {i : Fin m} (hi : i ∈ S) {t : Fin s} {a : α} (ha : A.entry i t = some a) :
    ∃ j u, (A.retain S cap).entry j u = some a := by
  let l := S.equivFin ⟨i, hi⟩
  refine ⟨Fin.castLE hS l, t, ?_⟩
  change (if hl : l.val < S.card then A.entry (S.equivFin.symm ⟨l.val, hl⟩).val t
    else none) = some a
  rw [dif_pos l.isLt]
  exact (by simpa only [l, Fin.eta, Equiv.symm_apply_apply] using ha)

private noncomputable def selected {m : Nat} (ans : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ans i = true)

private theorem mem_selected {m : Nat} (ans : Fin m → Bool) (i : Fin m) :
    i ∈ selected ans ↔ ans i = true := by
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem Placement.selected_card {α : Type} [Fintype α] [DecidableEq α]
    {m s : Nat} (A : Placement α m s) (X : Finset α) (S : Finset (Fin m))
    (hit : ∀ i ∈ S, (X ∩ A.block i).Nonempty) : S.card ≤ X.card := by
  classical
  have witness (i : S) : ∃ a : α, a ∈ X ∧ ∃ t, A.entry i.val t = some a := by
    obtain ⟨a, ha⟩ := hit i.val i.property
    obtain ⟨hx, hb⟩ := Finset.mem_inter.mp ha
    exact ⟨a, hx, (A.mem_block _ _).mp hb⟩
  let f (i : S) : X := ⟨(witness i).choose, (witness i).choose_spec.1⟩
  have hinj : Function.Injective f := by
    intro i j e
    obtain ⟨u, hu⟩ := (witness i).choose_spec.2
    obtain ⟨v, hv⟩ := (witness j).choose_spec.2
    have ev : (witness i).choose = (witness j).choose := congrArg Subtype.val e
    rw [← ev] at hv
    exact Subtype.ext (A.unique hu hv).1
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj


private abbrev Shore (α : Type) (cap s : Nat) := Option (Placement α cap s)

private def Shore.valid {α : Type} {cap s : Nat}
    (state : Shore α cap s) (X : Finset α) (other : Prop) : Prop :=
  match state with
  | none => cap < X.card
  | some A => other → ∀ a ∈ X, ∃ i t, A.entry i t = some a

private noncomputable def Shore.blocks {α : Type} [Fintype α] {cap b s : Nat}
    (state : Shore α cap (b*s)) (i : Fin (cap*b)) : Finset α :=
  match state with
  | none => ∅
  | some A => A.split.block i

private noncomputable def Shore.advance {α : Type} {cap b s : Nat}
    (state : Shore α cap (b*s)) (ans : Fin (cap*b) → Bool) : Shore α cap s :=
  match state with
  | none => none
  | some A =>
      let S := selected ans
      if S.card ≤ cap then some (A.split.retain S cap) else none

private theorem Shore.advance_valid {α : Type} [Fintype α] [DecidableEq α]
    {cap b s : Nat} (state : Shore α cap (b*s)) (X : Finset α) {other : Prop}
    (ans : Fin (cap*b) → Bool) (valid : state.valid X other)
    (observe : ∀ i, ans i = true ↔ (X ∩ state.blocks i).Nonempty ∧ other) :
    (state.advance ans).valid X other := by
  cases state with
  | none => exact valid
  | some A =>
      change ∀ i, ans i = true ↔ (X ∩ A.split.block i).Nonempty ∧ other at observe
      simp only [Shore.advance]
      split
      · rename_i hS
        intro ho a ha
        obtain ⟨i, t, hit⟩ := Placement.split_covers (valid ho a ha)
        have hmem : a ∈ A.split.block i := (A.split.mem_block i a).mpr ⟨t, hit⟩
        have htrue := (observe i).mpr ⟨⟨a, Finset.mem_inter.mpr ⟨ha, hmem⟩⟩, ho⟩
        exact Placement.retain_covers hS ((mem_selected ans i).mpr htrue) hit
      · rename_i hS
        have bound := A.split.selected_card X (selected ans) (fun i hi =>
          ((observe i).mp ((mem_selected ans i).mp hi)).1)
        exact lt_of_lt_of_le (Nat.lt_of_not_ge hS) bound

private def observeRect {α β : Type} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (A : Rect α β) : Bool :=
  decide ((X ∩ A.1).Nonempty ∧ (Y ∩ A.2).Nonempty)

private theorem observeRect_true {α β : Type} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (A : Rect α β) :
    observeRect X Y A = true ↔ (X ∩ A.1).Nonempty ∧ (Y ∩ A.2).Nonempty :=
  Iff.of_eq decide_eq_true_eq

private def span : {r : Nat} → (Fin r → Nat) → Nat
  | 0, _ => 1
  | r+1, b => b 0 * span (fun j => b j.succ)

private theorem span_eq_prod {r : Nat} (b : Fin r → Nat) :
    span b = ∏ j : Fin r, b j := by
  induction r with
  | zero => simp only [span, Finset.univ_eq_empty, Finset.prod_empty]
  | succ r ih => rw [span, Fin.prod_univ_succ, ih]

private def widths {r : Nat} (h k : Nat) (b : Fin r → Nat) (j : Fin r) : Nat :=
  (if j.val + 1 = r then max h k else h+k) * b j

private theorem widths_tail {r : Nat} (h k : Nat) (b : Fin (r+1) → Nat) :
    (fun j : Fin r => widths h k b j.succ) = widths h k (fun j => b j.succ) := by
  funext j
  have e : (j.succ.val + 1 = r+1) ↔ (j.val+1=r) := by
    simp only [Fin.val_succ]
    omega
  simp only [widths, e]

private theorem widths_last (h k : Nat) (b : Fin 1 → Nat) :
    widths h k b 0 = max h k * b 0 := rfl

private theorem widths_first {r : Nat} (h k : Nat) (b : Fin (r+2) → Nat) :
    widths h k b 0 = h * b 0 + k * b 0 := by
  have hn : ¬ (0 : Fin (r+2)).val + 1 = r+2 := by
    simp only [Fin.val_zero]
    omega
  simp only [widths, if_neg hn, Nat.add_mul]


private def leafQueries {α ρ : Type} {m w : Nat}
    (A : Placement α m 1) (query : α → ρ) (empty : ρ) (i : Fin w) : ρ :=
  if hi : i.val < m then (A.entry ⟨i.val, hi⟩ 0).elim empty query else empty

private theorem leafQueries_correct {α ρ : Type} {m w : Nat}
    (A : Placement α m 1) (hw : m ≤ w) (X : Finset α) (other : Prop)
    (cover : other → ∀ a ∈ X, ∃ i t, A.entry i t = some a)
    (P : α → Prop) (present : ∀ a, P a → other)
    (query : α → ρ) (empty : ρ) (obs : ρ → Bool)
    (query_true : ∀ a, obs (query a) = true ↔ a ∈ X ∧ P a)
    (empty_false : obs empty = false) :
    (∃ t : Fin w, obs (leafQueries A query empty t) = true) ↔ ∃ a ∈ X, P a := by
  constructor
  · rintro ⟨t, ht⟩
    unfold leafQueries at ht
    split at ht
    · rename_i hi
      cases he : A.entry ⟨t.val, hi⟩ 0 with
      | none => simp only [he, Option.elim_none, empty_false, Bool.false_eq_true] at ht
      | some a =>
        simp only [he, Option.elim_some] at ht
        exact ⟨a, ((query_true a).mp ht).1, ((query_true a).mp ht).2⟩
    · rw [empty_false] at ht
      contradiction
  · rintro ⟨a, ha, hp⟩
    obtain ⟨i, t, hit⟩ := cover (present a hp) a ha
    have e : t = 0 := Subsingleton.elim _ _
    subst t
    refine ⟨Fin.castLE hw i, ?_⟩
    change obs (if hi : i.val < m then (A.entry ⟨i.val, hi⟩ 0).elim empty query else empty) =
      true
    rw [dif_pos i.isLt]
    simpa only [Fin.eta, hit, Option.elim_some] using (query_true a).mpr ⟨ha, hp⟩

private noncomputable def star {α β : Type} [Fintype β] (E : α → β → Prop) (a : α) :
    Rect α β := by
  classical
  exact ({a}, Finset.univ.filter (E a))

private theorem star_true {α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop) (X : Finset α) (Y : Finset β) (a : α) :
    observeRect X Y (star E a) = true ↔ a ∈ X ∧ ∃ y ∈ Y, E a y := by
  rw [observeRect_true]
  simp only [star, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨x, hx, hxa⟩, ⟨y, hy, he⟩⟩ => ⟨hxa ▸ hx, y, hy, he⟩,
    fun ⟨ha, ⟨y, hy, he⟩⟩ => ⟨⟨a, ha, rfl⟩, ⟨y, hy, he⟩⟩⟩

private theorem right_star_true {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop) (X : Finset α) (Y : Finset β) (a : β) :
    observeRect X Y (star (fun y x => E x y) a).swap = true ↔
      a ∈ Y ∧ ∃ x ∈ X, E x a := by
  rw [← star_true (fun y x => E x y) Y X a, observeRect_true, observeRect_true]
  exact and_comm

private theorem observeRect_empty {α β : Type} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) : observeRect X Y (∅, ∅) = false := by
  simp [observeRect]

private noncomputable def Plan.finish {α β : Type} {w : Fin 1 → Nat}
    (queries : Fin (w 0) → Rect α β) : Plan α β 1 w := by
  classical
  exact (queries, fun ans => decide (∃ t, ans t = true))

private theorem Plan.finish_true {α β : Type} {w : Fin 1 → Nat}
    (queries : Fin (w 0) → Rect α β) (obs : Rect α β → Bool) :
    Plan.execute (Plan.finish (w := w) queries) obs = true ↔
      ∃ t, obs (queries t) = true := by
  simp only [Plan.execute, Plan.finish, decide_eq_true_eq]


private def HasEdge {α β : Type} (E : α → β → Prop) (X : Finset α) (Y : Finset β) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, E x y

private def Plan.Correct {α β : Type} [DecidableEq α] [DecidableEq β]
    {r h k s : Nat} {w : Fin r → Nat} (E : α → β → Prop)
    (u : Shore α h s) (v : Shore β k s) (p : Plan α β r w) : Prop :=
  ∀ X Y, u.valid X Y.Nonempty → v.valid Y X.Nonempty →
    (Plan.execute p (observeRect X Y) = true ↔ HasEdge E X Y)

private theorem Plan.last {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop) {h k : Nat} {b w : Fin 1 → Nat}
    (hw : max h k * b 0 ≤ w 0)
    (dense : ∀ (X : Finset α) (Y : Finset β), h < X.card → k < Y.card → HasEdge E X Y)
    (u : Shore α h (span b)) (v : Shore β k (span b)) :
    ∃ p : Plan α β 1 w, Plan.Correct E u v p := by
  cases u with
  | none =>
      cases v with
      | none =>
          refine ⟨(fun _ => (∅, ∅), fun _ => true), ?_⟩
          intro X Y hx hy
          exact ⟨fun _ => dense X Y hx hy, fun _ => rfl⟩
      | some B =>
          let A := Placement.split (b := b 0) (s := 1) B
          let queries := leafQueries (w := w 0) A (fun a => (star (fun y x => E x y) a).swap)
            (∅, ∅)
          refine ⟨Plan.finish queries, ?_⟩
          intro X Y hx hy
          have cover (ho : X.Nonempty) (a : β) (ha : a ∈ Y) :
              ∃ i t, A.entry i t = some a := Placement.split_covers (hy ho a ha)
          have bound : k*b 0 ≤ w 0 := le_trans (Nat.mul_le_mul_right _ (le_max_right h k)) hw
          rw [Plan.finish_true]
          refine (leafQueries_correct A bound Y X.Nonempty cover (fun y => ∃ x ∈ X, E x y)
            (fun _ ⟨x, hx, _⟩ => ⟨x, hx⟩) _
            (∅, ∅) (observeRect X Y) (right_star_true E X Y) (observeRect_empty X Y)).trans ?_
          exact ⟨fun ⟨y, hy, x, hx, he⟩ => ⟨x, hx, y, hy, he⟩,
            fun ⟨x, hx, y, hy, he⟩ => ⟨y, hy, x, hx, he⟩⟩
  | some B =>
      let A := Placement.split (b := b 0) (s := 1) B
      let queries := leafQueries (w := w 0) A (star E) (∅, ∅)
      refine ⟨Plan.finish queries, ?_⟩
      intro X Y hx hy
      have cover (ho : Y.Nonempty) (a : α) (ha : a ∈ X) :
          ∃ i t, A.entry i t = some a := Placement.split_covers (hx ho a ha)
      have bound : h*b 0 ≤ w 0 := le_trans (Nat.mul_le_mul_right _ (le_max_left h k)) hw
      rw [Plan.finish_true]
      exact leafQueries_correct A bound X Y.Nonempty cover (fun x => ∃ y ∈ Y, E x y)
        (fun _ ⟨y, hy, _⟩ => ⟨y, hy⟩) _ (∅, ∅) (observeRect X Y)
        (star_true E X Y) (observeRect_empty X Y)


private noncomputable def earlyQueries {α β : Type} [Fintype α] [Fintype β]
    {h k b s w : Nat} (idx : Fin (h*b) ⊕ Fin (k*b) ≃ Fin w)
    (u : Shore α h (b*s)) (v : Shore β k (b*s)) (t : Fin w) : Rect α β :=
  (idx.symm t).elim (fun i => (u.blocks i, Finset.univ)) (fun j => (Finset.univ, v.blocks j))

private theorem Plan.build {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop) {h k : Nat}
    (dense : ∀ (X : Finset α) (Y : Finset β), h < X.card → k < Y.card → HasEdge E X Y)
    {r : Nat} (hr : 0 < r) (b w : Fin r → Nat) (hw : ∀ j, w j = widths h k b j)
    (u : Shore α h (span b)) (v : Shore β k (span b)) :
    ∃ p : Plan α β r w, Plan.Correct E u v p := by
  classical
  induction r with
  | zero => omega
  | succ r ih =>
      cases r with
      | zero =>
          apply Plan.last E (b := b) _ dense u v
          rw [hw 0, widths_last]
      | succ r =>
          let bTail (j : Fin (r+1)) := b j.succ
          have hwTail (j : Fin (r+1)) : w j.succ = widths h k bTail j :=
            (hw j.succ).trans (congrFun (widths_tail h k b) j)
          let idx : Fin (h * b 0) ⊕ Fin (k * b 0) ≃ Fin (w 0) :=
            finSumFinEquiv.trans (finCongr ((hw 0).trans (widths_first h k b)).symm)
          let queries := earlyQueries (s := span bTail) idx u v
          let leftNext (ans : Fin (w 0) → Bool) :=
            Shore.advance (s := span bTail) u (fun t => ans (idx (Sum.inl t)))
          let rightNext (ans : Fin (w 0) → Bool) :=
            Shore.advance (s := span bTail) v (fun t => ans (idx (Sum.inr t)))
          have next (ans : Fin (w 0) → Bool) :=
            ih (Nat.succ_pos r) bTail (fun j => w j.succ) hwTail (leftNext ans) (rightNext ans)
          refine ⟨(queries, fun ans => (next ans).choose), ?_⟩
          intro X Y hx hy
          let ans (t : Fin (w 0)) := observeRect X Y (queries t)
          have hx' : (leftNext ans).valid X Y.Nonempty := by
            apply Shore.advance_valid _ _ _ hx
            intro i
            simp only [ans, queries, earlyQueries, Equiv.symm_apply_apply, Sum.elim_inl,
              observeRect_true, Finset.inter_univ]
          have hy' : (rightNext ans).valid Y X.Nonempty := by
            apply Shore.advance_valid _ _ _ hy
            intro i
            simp only [ans, queries, earlyQueries, Equiv.symm_apply_apply, Sum.elim_inr,
              observeRect_true, Finset.inter_univ, and_comm]
          change Plan.execute (next ans).choose (observeRect X Y) = true ↔ HasEdge E X Y
          exact (next ans).choose_spec X Y hx' hy'

end PEqualNP.Outside.L_pcx_564

theorem PEqualNP.Outside.L_pcx_564 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p q n : Nat) (L : Fin p → Fin n × Fin n) (R : Fin q → Fin n × Fin n)
  (F : Finset (Fin n × Fin n)),
  let board := fun (A : Finset (Fin p)) (B : Finset (Fin q)) =>
    F ∪ (A.image L ∪ B.image R)
  let pm := fun (W : Finset (Fin n × Fin n)) =>
    ∃ s : Equiv.Perm (Fin n), ∀ i, (i, s i) ∈ W
  Function.Injective L → Function.Injective R →
  Disjoint (Finset.univ.image L) (Finset.univ.image R) →
  Disjoint F (Finset.univ.image L ∪ Finset.univ.image R) →
  (∀ X Y, pm (board X Y) ↔ X.Nonempty ∧ Y.Nonempty) →
  ∀ (E : Fin p → Fin q → Prop) (h k r : Nat), 0 < h → 0 < k → 0 < r →
    (∀ (X : Finset (Fin p)) (Y : Finset (Fin q)), h < X.card → k < Y.card →
      ∃ i ∈ X, ∃ j ∈ Y, E i j) →
    ∀ b : Fin r → Nat, (∀ j, 0 < b j) →
      p ≤ h * ∏ j : Fin r, b j → q ≤ k * ∏ j : Fin r, b j →
      let width := fun j : Fin r =>
        (if j.val + 1 = r then max h k else h+k) * b j
      ∃ (ask : (j : Fin r) → List (List Bool) → Fin (width j) →
            Finset (Fin p) × Finset (Fin q))
        (dec : List (List Bool) → Bool),
        ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
          let tr := (List.finRange r).foldl (fun (hist : List (List Bool)) j =>
            hist ++ [(List.finRange (width j)).map (fun t =>
              let ab := ask j hist t
              decide (pm (board X Y ∩ board ab.1 ab.2)))]) []
          dec tr = true ↔ ∃ i ∈ X, ∃ j ∈ Y, E i j
) := by
  dsimp only
  intro p q n L R F
  intro hL hR hLR _ hpm E h k r _ _ hr dense b _ hp hq
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  open PEqualNP.Outside.L_pcx_564 in
  let w (j : Fin r) := (@ite Nat (j.val + 1 = r) (Classical.propDecidable _)
    (max h k) (h+k)) * b j
  have hw (j : Fin r) : w j = widths h k b j := by
    by_cases hj : j.val + 1 = r
    · simp only [w, widths, if_pos hj]
    · simp only [w, widths, if_neg hj]
  have hp' : p ≤ h * span b := by rw [span_eq_prod]; exact hp
  have hq' : q ≤ k * span b := by rw [span_eq_prod]; exact hq
  let u : Shore (Fin p) h (span b) := some Placement.initial
  let v : Shore (Fin q) k (span b) := some Placement.initial
  obtain ⟨P, good⟩ := Plan.build E dense hr b w hw u v
  refine ⟨Plan.ask P, Plan.output P, ?_⟩
  intro X Y
  let matching (W : Finset (Fin n × Fin n)) : Prop :=
    ∃ s : Equiv.Perm (Fin n), ∀ i, (i, s i) ∈ W
  let observed (A : Rect (Fin p) (Fin q)) : Bool :=
    @decide (matching (board L R F X Y ∩ board L R F A.1 A.2)) (Classical.propDecidable _)
  change Plan.output P ((List.finRange r).foldl (Plan.step P observed) []) = true ↔ _
  have obs_eq : observed = observeRect X Y := by
    funext A
    apply Bool.eq_iff_iff.mpr
    simp only [observed, decide_eq_true_eq, observeRect_true]
    rw [board_inter L R F hL hR hLR]
    exact hpm _ _
  have leftValid : u.valid X Y.Nonempty :=
    fun _ i _ => Placement.initial_covers hp' i
  have rightValid : v.valid Y X.Nonempty :=
    fun _ j _ => Placement.initial_covers hq' j
  rw [obs_eq, Plan.output_fold]
  exact good X Y leftValid rightValid
