import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2852_aux

def blockItems {n q : ℕ} (u v : Fin q → Fin n) (x : Fin n) : List (Fin n × (Fin n ⊕ Fin q)) :=
  (x, Sum.inl x) ::
    (((List.finRange q).filter (fun e => decide (u e = x))).map (fun e => (x, Sum.inr e)) ++
     ((List.finRange q).filter (fun e => decide (v e = x))).map (fun e => (x, Sum.inr e)))

def table {n q : ℕ} (u v : Fin q → Fin n) : List (Fin n × (Fin n ⊕ Fin q)) :=
  (List.finRange n).flatMap (blockItems u v)

lemma sum_filter_length {α : Type*} {n : ℕ} (f : α → Fin n) (l : List α) :
    ((List.finRange n).map (fun x => (l.filter (fun a => decide (f a = x))).length)).sum = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hstep : ∀ x : Fin n,
        ((a :: t).filter (fun b => decide (f b = x))).length =
        (if f a = x then 1 else 0) + (t.filter (fun b => decide (f b = x))).length := by
      intro x
      simp only [List.filter_cons]
      by_cases h : f a = x
      · simp [h]; omega
      · simp [h]
    have hadd : ∀ (L : List (Fin n)) (g1 g2 : Fin n → ℕ),
        (L.map (fun x => g1 x + g2 x)).sum = (L.map g1).sum + (L.map g2).sum := by
      intro L g1 g2
      induction L with
      | nil => simp
      | cons x xs ihl => simp [ihl]; omega
    have hmap : ((List.finRange n).map (fun x => ((a :: t).filter (fun b => decide (f b = x))).length)).sum =
        ((List.finRange n).map (fun x => if f a = x then 1 else 0)).sum +
        ((List.finRange n).map (fun x => (t.filter (fun b => decide (f b = x))).length)).sum := by
      rw [← hadd]
      congr 1; apply List.map_congr_left; intro x _; exact hstep x
    have hone : ∀ (L : List (Fin n)) (y : Fin n), L.Nodup → y ∈ L →
        (L.map (fun x => if y = x then 1 else 0)).sum = 1 := by
      intro L y hnd hy
      induction L with
      | nil => cases hy
      | cons x xs ihl =>
        simp only [List.nodup_cons] at hnd
        simp only [List.mem_cons] at hy
        simp only [List.map_cons, List.sum_cons]
        rcases hy with rfl | hmem
        · have hzero : (xs.map (fun z => if y = z then 1 else 0)).sum = 0 := by
            have hall : ∀ z ∈ xs, (if y = z then 1 else 0) = 0 := fun z hz => by
              simp [show y ≠ z from fun h => hnd.1 (h ▸ hz)]
            clear ihl hnd
            induction xs with
            | nil => rfl
            | cons w ws ihw =>
              simp only [List.map_cons, List.sum_cons]
              rw [hall w List.mem_cons_self, ihw (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
          simp [hzero]
        · have hne : y ≠ x := fun h => hnd.1 (h ▸ hmem)
          simp [hne, ihl hnd.2 hmem]
    rw [hmap, ih, hone (List.finRange n) (f a) (List.nodup_finRange n) (List.mem_finRange _)]
    simp [Nat.add_comm]

lemma table_length {n q : ℕ} (u v : Fin q → Fin n) :
    (table u v).length = n + 2 * q := by
  dsimp [table]
  rw [List.length_flatMap]
  have hblk : ∀ x : Fin n, (blockItems u v x).length =
      1 + ((List.finRange q).filter (fun e => decide (u e = x))).length +
          ((List.finRange q).filter (fun e => decide (v e = x))).length := by
    intro x; simp [blockItems]; omega
  have hadd : ∀ (L : List (Fin n)) (g1 g2 : Fin n → ℕ),
      (L.map (fun x => g1 x + g2 x)).sum = (L.map g1).sum + (L.map g2).sum := by
    intro L g1 g2
    induction L with
    | nil => simp
    | cons x xs ihl => simp [ihl]; omega
  have hsum : ((List.finRange n).map (fun x => (blockItems u v x).length)).sum =
      ((List.finRange n).map (fun _ => 1)).sum +
      ((List.finRange n).map (fun x => ((List.finRange q).filter (fun e => decide (u e = x))).length)).sum +
      ((List.finRange n).map (fun x => ((List.finRange q).filter (fun e => decide (v e = x))).length)).sum := by
    rw [← hadd, ← hadd]
    congr 1; apply List.map_congr_left; intro x _; exact hblk x
  rw [hsum, sum_filter_length u (List.finRange q), sum_filter_length v (List.finRange q)]
  simp [List.length_finRange]
  omega

lemma countP_eq_card_fin {α : Type*} (L : List α) (p : α → Bool) :
    (Finset.univ.filter (fun i : Fin L.length => p (L.get i) = true)).card = L.countP p := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hsplit : (Finset.univ.filter (fun i : Fin (a :: t).length => p ((a :: t).get i) = true)).card =
        (if p a = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin t.length => p (t.get i) = true)).card := by
      let S := Finset.univ.filter (fun i : Fin (t.length + 1) => p ((a :: t).get i) = true)
      let S0 := S.filter (fun i => i.val = 0)
      let S1 := S.filter (fun i => i.val ≠ 0)
      have hd : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S0, S1, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hu : S = S0 ∪ S1 := by
        ext i; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        by_cases h : i.val = 0 <;> simp [h]
      have hS0 : S0.card = if p a = true then 1 else 0 := by
        by_cases hpa : p a = true
        · rw [if_pos hpa]
          have heq : S0 = {⟨0, by omega⟩} := by
            ext i; simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hi; exact Fin.ext hi.2
            · rintro rfl; exact ⟨hpa, rfl⟩
          rw [heq, Finset.card_singleton]
        · rw [if_neg hpa]
          have heq : S0 = ∅ := by
            ext i; simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
            intro hp0 hi0
            have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi] at hp0; exact hpa hp0
          rw [heq, Finset.card_empty]
      have hS1 : S1.card = (Finset.univ.filter (fun i : Fin t.length => p (t.get i) = true)).card := by
        apply Finset.card_bij (fun i hi => ⟨i.val - 1, by
          simp only [S1, Finset.mem_filter] at hi; omega⟩)
        · intro i hi
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hget : (a :: t).get i = t.get ⟨i.val - 1, by omega⟩ := by
            cases i with | mk k hk => cases k with | zero => exact absurd rfl hi.2 | succ k' => rfl
          rw [← hget]; exact hi.1
        · intro i1 hi1 i2 hi2 h
          simp only [S1, Finset.mem_filter] at hi1 hi2
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hj, by omega⟩
      change S.card = _
      rw [hu, Finset.card_union_of_disjoint hd, hS0, hS1]
    rw [hsplit, ih, List.countP_cons]
    cases p a <;> simp [Nat.add_comm]

lemma countP_flatMap {α β : Type*} (L : List α) (f : α → List β) (p : β → Bool) :
    (L.flatMap f).countP p = (L.map (fun a => (f a).countP p)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.countP_append, ih]

lemma countP_inl {n q : ℕ} (u v : Fin q → Fin n) (x : Fin n) :
    (table u v).countP (fun p => decide (p.2 = Sum.inl x)) = 1 := by
  dsimp [table]
  rw [countP_flatMap]
  have hblk : ∀ y : Fin n, (blockItems u v y).countP (fun p => decide (p.2 = Sum.inl x)) =
      if x = y then 1 else 0 := by
    intro y
    dsimp [blockItems]
    rw [List.countP_cons, List.countP_append]
    have hz1 : (((List.finRange q).filter (fun e => decide (u e = y))).map (fun e => (y, (Sum.inr e : Fin n ⊕ Fin q)))).countP
        (fun p => decide (p.2 = Sum.inl x)) = 0 := by
      rw [List.countP_eq_zero]; intro p hp
      simp only [List.mem_map] at hp; obtain ⟨e, _, rfl⟩ := hp; simp
    have hz2 : (((List.finRange q).filter (fun e => decide (v e = y))).map (fun e => (y, (Sum.inr e : Fin n ⊕ Fin q)))).countP
        (fun p => decide (p.2 = Sum.inl x)) = 0 := by
      rw [List.countP_eq_zero]; intro p hp
      simp only [List.mem_map] at hp; obtain ⟨e, _, rfl⟩ := hp; simp
    rw [hz1, hz2]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  have heq : ((List.finRange n).map (fun y => (blockItems u v y).countP (fun p => decide (p.2 = Sum.inl x)))).sum =
      ((List.finRange n).map (fun y => if x = y then 1 else 0)).sum := by
    congr 1; apply List.map_congr_left; intro y _; exact hblk y
  rw [heq]
  have hone : ∀ (L : List (Fin n)), L.Nodup → x ∈ L → (L.map (fun y => if x = y then 1 else 0)).sum = 1 := by
    intro L hnd hx
    induction L with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_cons] at hx
      simp only [List.map_cons, List.sum_cons]
      rcases hx with rfl | hmem
      · have hz : (ys.map (fun z => if x = z then 1 else 0)).sum = 0 := by
          have hall : ∀ z ∈ ys, (if x = z then 1 else 0) = 0 := fun z hz => by
            simp [show x ≠ z from fun h => hnd.1 (h ▸ hz)]
          clear ih hnd
          induction ys with
          | nil => rfl
          | cons w ws ihw =>
            simp only [List.map_cons, List.sum_cons]
            rw [hall w List.mem_cons_self, ihw (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
        simp [hz]
      · have hne : x ≠ y := fun h => hnd.1 (h ▸ hmem)
        simp [hne, ih hnd.2 hmem]
  exact hone (List.finRange n) (List.nodup_finRange n) (List.mem_finRange x)

lemma countP_inr {n q : ℕ} (u v : Fin q → Fin n) (e : Fin q) :
    (table u v).countP (fun p => decide (p.2 = Sum.inr e)) = 2 := by
  dsimp [table]
  rw [countP_flatMap]
  have hfilt : ∀ (f : Fin q → Fin n) (y : Fin n),
      (((List.finRange q).filter (fun e' => decide (f e' = y))).map
        (fun e' => (y, (Sum.inr e' : Fin n ⊕ Fin q)))).countP
        (fun p => decide (p.2 = Sum.inr e)) = if f e = y then 1 else 0 := by
    intro f y
    rw [List.countP_map]
    have hcomp : ((fun p : Fin n × (Fin n ⊕ Fin q) => decide (p.2 = Sum.inr e)) ∘
        (fun e' : Fin q => (y, (Sum.inr e' : Fin n ⊕ Fin q)))) = fun e' => decide (e' = e) := by
      funext e'; simp
    rw [hcomp]
    have hcnt : ∀ (L : List (Fin q)), L.Nodup → e ∈ L →
        (L.filter (fun e' => decide (f e' = y))).countP (fun e' => decide (e' = e)) =
        if f e = y then 1 else 0 := by
      intro L hnd he
      induction L with
      | nil => cases he
      | cons a t ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.mem_cons] at he
        rcases he with rfl | hmem
        · have hnot : (t.filter (fun e' => decide (f e' = y))).countP (fun e' => decide (e' = e)) = 0 := by
            rw [List.countP_eq_zero]; intro e' he'
            have he't := (List.mem_filter.mp he').1
            simp [show e' ≠ e from fun h => hnd.1 (h ▸ he't)]
          simp only [List.filter_cons]
          by_cases hfa : f e = y <;> simp [hfa, hnot]
        · have hne : a ≠ e := fun h => hnd.1 (h ▸ hmem)
          simp only [List.filter_cons]
          by_cases hfa : f a = y <;> simp [hfa, hne, ih hnd.2 hmem]
    exact hcnt (List.finRange q) (List.nodup_finRange q) (List.mem_finRange e)
  have hblk : ∀ y : Fin n, (blockItems u v y).countP (fun p => decide (p.2 = Sum.inr e)) =
      (if u e = y then 1 else 0) + (if v e = y then 1 else 0) := by
    intro y
    dsimp [blockItems]
    rw [List.countP_cons, List.countP_append, hfilt u y, hfilt v y]
    simp
  have hadd : ∀ (L : List (Fin n)) (g1 g2 : Fin n → ℕ),
      (L.map (fun x => g1 x + g2 x)).sum = (L.map g1).sum + (L.map g2).sum := by
    intro L g1 g2
    induction L with
    | nil => simp
    | cons x xs ihl => simp [ihl]; omega
  have heq : ((List.finRange n).map (fun y => (blockItems u v y).countP (fun p => decide (p.2 = Sum.inr e)))).sum =
      ((List.finRange n).map (fun y => if u e = y then 1 else 0)).sum +
      ((List.finRange n).map (fun y => if v e = y then 1 else 0)).sum := by
    rw [← hadd]
    congr 1; apply List.map_congr_left; intro y _; exact hblk y
  have hone : ∀ (x : Fin n) (L : List (Fin n)), L.Nodup → x ∈ L →
      (L.map (fun y => if x = y then 1 else 0)).sum = 1 := by
    intro x L hnd hx
    induction L with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_cons] at hx
      simp only [List.map_cons, List.sum_cons]
      rcases hx with rfl | hmem
      · have hz : (ys.map (fun z => if x = z then 1 else 0)).sum = 0 := by
          have hall : ∀ z ∈ ys, (if x = z then 1 else 0) = 0 := fun z hz => by
            simp [show x ≠ z from fun h => hnd.1 (h ▸ hz)]
          clear ih hnd
          induction ys with
          | nil => rfl
          | cons w ws ihw =>
            simp only [List.map_cons, List.sum_cons]
            rw [hall w List.mem_cons_self, ihw (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
        simp [hz]
      · have hne : x ≠ y := fun h => hnd.1 (h ▸ hmem)
        simp [hne, ih hnd.2 hmem]
  rw [heq, hone (u e) _ (List.nodup_finRange n) (List.mem_finRange _),
      hone (v e) _ (List.nodup_finRange n) (List.mem_finRange _)]

lemma table_pairwise {n q : ℕ} (u v : Fin q → Fin n) :
    (table u v).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2.isRight = true)) := by
  dsimp [table]
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    dsimp [blockItems]
    rw [List.pairwise_cons]
    have htail : ∀ p ∈ (((List.finRange q).filter (fun e => decide (u e = x))).map (fun e => (x, (Sum.inr e : Fin n ⊕ Fin q))) ++
        ((List.finRange q).filter (fun e => decide (v e = x))).map (fun e => (x, (Sum.inr e : Fin n ⊕ Fin q)))),
        p.1 = x ∧ p.2.isRight = true := by
      intro p hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
    refine ⟨fun b hb => Or.inr ⟨(htail b hb).1.symm, (htail b hb).2⟩, ?_⟩
    rw [List.pairwise_iff_forall_sublist]
    intro a b hsub
    have ha := htail a (hsub.subset (by simp))
    have hb := htail b (hsub.subset (by simp))
    exact Or.inr ⟨ha.1.trans hb.1.symm, hb.2⟩
  · have hfr : (List.finRange n).Pairwise (fun x y : Fin n => x < y) := by
      rw [List.pairwise_iff_get]
      intro i j hij
      simp only [List.get_eq_getElem, List.getElem_finRange]
      exact hij
    apply hfr.imp
    intro x y hxy a ha b hb
    have hax : a.1 = x := by
      dsimp [blockItems] at ha
      simp only [List.mem_cons, List.mem_append, List.mem_map] at ha
      rcases ha with rfl | ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩ <;> rfl
    have hby : b.1 = y := by
      dsimp [blockItems] at hb
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hb
      rcases hb with rfl | ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩ <;> rfl
    exact Or.inl (by rw [hax, hby]; exact hxy)

lemma table_mem_spec {n q : ℕ} (u v : Fin q → Fin n) (p : Fin n × (Fin n ⊕ Fin q))
    (hp : p ∈ table u v) :
    (∀ x, p.2 = Sum.inl x → p.1 = x) ∧
    (∀ e, p.2 = Sum.inr e → p.1 = u e ∨ p.1 = v e) := by
  dsimp [table] at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨y, _, hpy⟩ := hp
  dsimp [blockItems] at hpy
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hpy
  rcases hpy with rfl | ⟨e, ⟨_, hue⟩, rfl⟩ | ⟨e, ⟨_, hve⟩, rfl⟩
  · exact ⟨fun x hx => by cases hx; rfl, fun e he => by cases he⟩
  · exact ⟨fun x hx => (by cases hx), fun e' he' => by cases he'; exact Or.inl hue.symm⟩
  · exact ⟨fun x hx => (by cases hx), fun e' he' => by cases he'; exact Or.inr hve.symm⟩

lemma table_has_inl {n q : ℕ} (u v : Fin q → Fin n) (x : Fin n) :
    (x, Sum.inl x) ∈ table u v := by
  dsimp [table]
  rw [List.mem_flatMap]
  exact ⟨x, List.mem_finRange x, by simp [blockItems]⟩

lemma table_has_inr_u {n q : ℕ} (u v : Fin q → Fin n) (e : Fin q) :
    (u e, Sum.inr e) ∈ table u v := by
  dsimp [table]
  rw [List.mem_flatMap]
  refine ⟨u e, List.mem_finRange (u e), ?_⟩
  simp only [blockItems, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact Or.inr (Or.inl ⟨e, ⟨List.mem_finRange e, rfl⟩, rfl⟩)

lemma table_has_inr_v {n q : ℕ} (u v : Fin q → Fin n) (e : Fin q) :
    (v e, Sum.inr e) ∈ table u v := by
  dsimp [table]
  rw [List.mem_flatMap]
  refine ⟨v e, List.mem_finRange (v e), ?_⟩
  simp only [blockItems, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact Or.inr (Or.inr ⟨e, ⟨List.mem_finRange e, rfl⟩, rfl⟩)

lemma rtg_interval {α : Type*} {R : α → α → Prop} {N : ℕ} (f : Fin N → α)
    (hstep : ∀ i : Fin N, ∀ h : i.val + 1 < N, R (f i) (f ⟨i.val + 1, h⟩) ∧ R (f ⟨i.val + 1, h⟩) (f i))
    (a b : Fin N) : Relation.ReflTransGen R (f a) (f b) := by
  have hup : ∀ d : ℕ, ∀ i : Fin N, ∀ h : i.val + d < N,
      Relation.ReflTransGen R (f i) (f ⟨i.val + d, h⟩) := by
    intro d
    induction d with
    | zero => intro i h; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro i h
      have h1 : i.val + d < N := by omega
      exact (ih i h1).tail (hstep ⟨i.val + d, h1⟩ h).1
  have hdn : ∀ d : ℕ, ∀ i : Fin N, ∀ h : i.val + d < N,
      Relation.ReflTransGen R (f ⟨i.val + d, h⟩) (f i) := by
    intro d
    induction d with
    | zero => intro i h; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro i h
      have h1 : i.val + d < N := by omega
      exact Relation.ReflTransGen.head (hstep ⟨i.val + d, h1⟩ h).2 (ih i h1)
  by_cases hab : a.val ≤ b.val
  · have h := hup (b.val - a.val) a (by omega)
    have hfin : (⟨a.val + (b.val - a.val), by omega⟩ : Fin N) = b := Fin.ext (by dsimp; omega)
    rwa [hfin] at h
  · have h := hdn (a.val - b.val) b (by omega)
    have hfin : (⟨b.val + (a.val - b.val), by omega⟩ : Fin N) = a := Fin.ext (by dsimp; omega)
    rwa [hfin] at h

def modeOf {M n : ℕ} (owner : Fin M → Fin n) (isEdge : Fin M → Bool) : Fin 2 → Fin M → Fin 3 :=
  fun r j =>
    if h : j.val + 1 < M then
      if r = 0 then
        if isEdge j = isEdge ⟨j.val + 1, h⟩ then 0 else 1
      else
        if owner j = owner ⟨j.val + 1, h⟩ then 0 else 2
    else 0

lemma solve_iff_aux {M n : ℕ} (hM : 0 < M) (owner : Fin M → Fin n) (isEdge : Fin M → Bool)
    (hmono : ∀ i j : Fin M, i ≤ j → owner i ≤ owner j) (S : Finset (Fin M)) :
    (∃ h : Fin 2 × Fin M → ℤ,
      (∀ r : Fin 2, ∀ x y : Fin M, x.val + 1 = y.val →
        let d := h (r, y) - h (r, x)
        |d| ≤ 1 ∧ (modeOf owner isEdge r x = 0 → d = 0) ∧ (modeOf owner isEdge r x = 1 → |d| = 1)) ∧
      ∀ j : Fin M, let d := h (1, j) - h (0, j)
        |d| ≤ 1 ∧ (j ∈ S → |d| = 1)) ↔
    ∀ j1 ∈ S, ∀ j2 ∈ S, owner j1 = owner j2 → isEdge j1 = isEdge j2 := by
  classical
  constructor
  · rintro ⟨h, hrow, hrung⟩
    have h0_par : ∀ m : ℕ, ∀ j : Fin M, j.val = m →
        h (0, j) % 2 = (h (0, ⟨0, hM⟩) + (if isEdge j then 1 else 0) -
          (if isEdge ⟨0, hM⟩ then 1 else 0)) % 2 := by
      intro m
      induction m with
      | zero =>
        intro j hj
        have hjeq : j = ⟨0, hM⟩ := Fin.ext hj
        rw [hjeq]; simp
      | succ m ih =>
        intro j hj
        let j' : Fin M := ⟨m, by omega⟩
        have hih := ih j' rfl
        have hstep := hrow 0 j' j (by dsimp [j']; omega)
        have hlt : j'.val + 1 < M := by dsimp [j']; omega
        have hjeq : j = ⟨j'.val + 1, hlt⟩ := Fin.ext (by dsimp [j']; omega)
        by_cases he : isEdge j' = isEdge j
        · have hm0 : modeOf owner isEdge 0 j' = 0 := by
            dsimp [modeOf]; rw [dif_pos hlt]; simp [← hjeq, he]
          have hd0 : h (0, j) - h (0, j') = 0 := hstep.2.1 hm0
          have heq : h (0, j) = h (0, j') := by omega
          rw [heq, hih, he]
        · have hm1 : modeOf owner isEdge 0 j' = 1 := by
            dsimp [modeOf]; rw [dif_pos hlt]; simp [← hjeq, he]
          have hd1 : |h (0, j) - h (0, j')| = 1 := hstep.2.2 hm1
          rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hd1
          cases he1 : isEdge j' <;> cases he2 : isEdge j <;> simp_all <;> omega
    have h1_const : ∀ i j : Fin M, owner i = owner j → h (1, i) = h (1, j) := by
      have hup : ∀ d : ℕ, ∀ i : Fin M, ∀ hi : i.val + d < M,
          owner i = owner ⟨i.val + d, hi⟩ → h (1, i) = h (1, ⟨i.val + d, hi⟩) := by
        intro d
        induction d with
        | zero => intro i hi _; rfl
        | succ d ih =>
          intro i hi how
          have h1 : i.val + d < M := by omega
          have hmid : owner i = owner ⟨i.val + d, h1⟩ := by
            have le1 : owner i ≤ owner ⟨i.val + d, h1⟩ := hmono _ _ (Fin.mk_le_mk.mpr (by omega))
            have le2 : owner ⟨i.val + d, h1⟩ ≤ owner ⟨i.val + d + 1, hi⟩ := hmono _ _ (Fin.mk_le_mk.mpr (by omega))
            exact le_antisymm le1 (le2.trans_eq how.symm)
          have hfeq : (⟨i.val + d + 1, hi⟩ : Fin M) = ⟨i.val + (d + 1), hi⟩ := Fin.ext (by dsimp; omega)
          have hstep := hrow 1 ⟨i.val + d, h1⟩ ⟨i.val + d + 1, hi⟩ rfl
          have hm0 : modeOf owner isEdge 1 ⟨i.val + d, h1⟩ = 0 := by
            dsimp [modeOf]
            rw [dif_pos (show (⟨i.val + d, h1⟩ : Fin M).val + 1 < M from hi)]
            simp [hmid.symm.trans how, hfeq]
          have hd0 := hstep.2.1 hm0
          rw [hfeq] at hd0
          have hih := ih i h1 hmid
          omega
      intro i j hij
      by_cases hle : i.val ≤ j.val
      · have hfin : (⟨i.val + (j.val - i.val), by omega⟩ : Fin M) = j := Fin.ext (by dsimp; omega)
        have h := hup (j.val - i.val) i (by omega) (by rwa [hfin])
        rwa [hfin] at h
      · have hfin : (⟨j.val + (i.val - j.val), by omega⟩ : Fin M) = i := Fin.ext (by dsimp; omega)
        have h := hup (i.val - j.val) j (by omega) (by rw [hfin]; exact hij.symm)
        rw [hfin] at h; exact h.symm
    intro j1 hj1 j2 hj2 how
    have hp1 := h0_par j1.val j1 rfl
    have hp2 := h0_par j2.val j2 rfl
    have hr1 := (hrung j1).2 hj1
    have hr2 := (hrung j2).2 hj2
    have h1eq := h1_const j1 j2 how
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hr1 hr2
    have hpar_eq : h (0, j1) % 2 = h (0, j2) % 2 := by omega
    rw [hp1, hp2] at hpar_eq
    cases he1 : isEdge j1 <;> cases he2 : isEdge j2 <;> simp only [he1, he2, Bool.false_eq_true, ↓reduceIte] at hpar_eq ⊢ <;> omega
  · intro hok
    let h : Fin 2 × Fin M → ℤ := fun w =>
      if w.1 = 0 then (if isEdge w.2 then 1 else 0)
      else (if ∃ j1 ∈ S, owner j1 = owner w.2 ∧ isEdge j1 = false then 1 else 0)
    refine ⟨h, ?_, ?_⟩
    · intro r x y hxy
      have hlt : x.val + 1 < M := by omega
      have hyeq : y = ⟨x.val + 1, hlt⟩ := Fin.ext hxy.symm
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨?_, ?_, ?_⟩
        · dsimp [h]; split_ifs <;> norm_num
        · intro hm0
          dsimp [modeOf] at hm0; rw [dif_pos hlt] at hm0; simp only [↓reduceIte, ← hyeq] at hm0
          by_cases he : isEdge x = isEdge y
          · dsimp [h]; simp [he]
          · simp [he] at hm0
        · intro hm1
          dsimp [modeOf] at hm1; rw [dif_pos hlt] at hm1; simp only [↓reduceIte, ← hyeq] at hm1
          by_cases he : isEdge x = isEdge y
          · simp [he] at hm1
          · dsimp [h]; cases hx : isEdge x <;> cases hy : isEdge y <;> simp_all
      · have hr1 : r = 1 := by omega
        subst hr1
        refine ⟨?_, ?_, ?_⟩
        · dsimp [h]; split_ifs <;> norm_num
        · intro hm0
          dsimp [modeOf] at hm0; rw [dif_pos hlt] at hm0
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ← hyeq] at hm0
          by_cases how : owner x = owner y
          · dsimp [h]; simp [how]
          · simp [how] at hm0
        · intro hm1
          dsimp [modeOf] at hm1; rw [dif_pos hlt] at hm1
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ← hyeq] at hm1
          by_cases how : owner x = owner y
          · simp [how] at hm1
          · simp [how] at hm1
    · intro j
      refine ⟨?_, ?_⟩
      · dsimp [h]; split_ifs <;> norm_num
      · intro hjS
        simp only [h, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        by_cases hej : isEdge j = false
        · have hex : ∃ j1 ∈ S, owner j1 = owner j ∧ isEdge j1 = false := ⟨j, hjS, rfl, hej⟩
          simp [hej, hex]
        · have hejt : isEdge j = true := by cases h' : isEdge j <;> simp_all
          have hno : ¬ ∃ j1 ∈ S, owner j1 = owner j ∧ isEdge j1 = false := by
            rintro ⟨j1, hj1, how, he1⟩
            have := hok j1 hj1 j hjS how
            rw [he1, hejt] at this; cases this
          simp [hejt, hno]

end PEqualNP.Outside.L_lib_2852_aux

theorem PEqualNP.Outside.L_lib_2852 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n q : ℕ, 0 < n → ∀ u v : Fin q → Fin n,
  let C := Fin (n+2*q)
  let W := Fin 2 × C
  let K := Fin n ⊕ Fin q
  let ok := fun D : Finset K => ∀ e : Fin q, Sum.inr e ∈ D →
    Sum.inl (u e) ∉ D ∧ Sum.inl (v e) ∉ D
  ∃ (tag : C → K) (mode : Fin 2 → C → Fin 3) (group : W → Option (Fin n)),
    (∀ x : Fin n, (Finset.univ.filter (fun j => tag j = Sum.inl x)).card = 1) ∧
    (∀ e : Fin q, (Finset.univ.filter (fun j => tag j = Sum.inr e)).card = 2) ∧
    (∀ j, group (0,j) = none ∧ (group (1,j)).isSome = true) ∧ Function.Surjective group ∧
    let fixed := fun a b : W => a.1 = b.1 ∧ a.2.val+1 = b.2.val ∧ mode a.1 a.2 ≠ 2
    (∀ a b, Relation.ReflTransGen (fun i j => fixed i j ∨ fixed j i) a b ↔ group a = group b) ∧
    let solve := fun S : Finset C => ∃ h : W → ℤ,
      (∀ r : Fin 2, ∀ x y : C, x.val+1 = y.val →
        let d := h (r,y)-h (r,x)
        |d| ≤ 1 ∧ (mode r x = 0 → d = 0) ∧ (mode r x = 1 → |d| = 1)) ∧
      ∀ j : C, let d := h (1,j)-h (0,j)
               |d| ≤ 1 ∧ (j ∈ S → |d| = 1)
    (∀ D : Finset K, solve (Finset.univ.filter (fun j => tag j ∈ D)) ↔ ok D) ∧
    (∀ k : ℕ, let A := Finset.univ.filter (fun j : C => j.val < k)
              (A.powerset.image (fun X => Aᶜ.powerset.filter (fun Y => solve (X ∪ Y)))).card ≤ 3) ∧
    ∀ A : Finset K,
      (A.powerset.image (fun X => Aᶜ.powerset.filter (fun Y => ok (X ∪ Y)))).card ≤ 1+3^n) := by
  classical
  intro n q hn u v C W K ok
  let tbl := PEqualNP.Outside.L_lib_2852_aux.table u v
  have hlen : tbl.length = n + 2 * q := PEqualNP.Outside.L_lib_2852_aux.table_length u v
  let item : C → Fin n × K := fun j => tbl.get (j.cast hlen.symm)
  let owner : C → Fin n := fun j => (item j).1
  let tag : C → K := fun j => (item j).2
  let isEdge : C → Bool := fun j => (tag j).isRight
  let mode : Fin 2 → C → Fin 3 := PEqualNP.Outside.L_lib_2852_aux.modeOf owner isEdge
  let group : W → Option (Fin n) := fun w => if w.1 = 0 then none else some (owner w.2)
  have hpw : ∀ i j : C, i < j → owner i < owner j ∨ (owner i = owner j ∧ isEdge j = true) := by
    intro i j hij
    exact (List.pairwise_iff_get.mp (PEqualNP.Outside.L_lib_2852_aux.table_pairwise u v))
      (i.cast hlen.symm) (j.cast hlen.symm) hij
  have hmono : ∀ i j : C, i ≤ j → owner i ≤ owner j := by
    intro i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · rcases hpw i j hlt with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
    · exact le_rfl
  have hmem_item : ∀ j : C, item j ∈ tbl := fun j => List.get_mem _ _
  have hspec_inl : ∀ j x, tag j = Sum.inl x → owner j = x := fun j x hx =>
    (PEqualNP.Outside.L_lib_2852_aux.table_mem_spec u v (item j) (hmem_item j)).1 x hx
  have hspec_inr : ∀ j e, tag j = Sum.inr e → owner j = u e ∨ owner j = v e := fun j e he =>
    (PEqualNP.Outside.L_lib_2852_aux.table_mem_spec u v (item j) (hmem_item j)).2 e he
  have hget_mem : ∀ p ∈ tbl, ∃ j : C, item j = p := by
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨k.cast hlen, by simp [item]⟩
  have hex_inl : ∀ x : Fin n, ∃ j : C, owner j = x ∧ tag j = Sum.inl x := by
    intro x
    obtain ⟨j, hj⟩ := hget_mem (x, Sum.inl x) (PEqualNP.Outside.L_lib_2852_aux.table_has_inl u v x)
    exact ⟨j, congrArg Prod.fst hj, congrArg Prod.snd hj⟩
  have hex_u : ∀ e : Fin q, ∃ j : C, owner j = u e ∧ tag j = Sum.inr e := by
    intro e
    obtain ⟨j, hj⟩ := hget_mem (u e, Sum.inr e) (PEqualNP.Outside.L_lib_2852_aux.table_has_inr_u u v e)
    exact ⟨j, congrArg Prod.fst hj, congrArg Prod.snd hj⟩
  have hex_v : ∀ e : Fin q, ∃ j : C, owner j = v e ∧ tag j = Sum.inr e := by
    intro e
    obtain ⟨j, hj⟩ := hget_mem (v e, Sum.inr e) (PEqualNP.Outside.L_lib_2852_aux.table_has_inr_v u v e)
    exact ⟨j, congrArg Prod.fst hj, congrArg Prod.snd hj⟩
  have hcard_inl : ∀ x : Fin n, (Finset.univ.filter (fun j : C => tag j = Sum.inl x)).card = 1 := by
    intro x
    have hc := PEqualNP.Outside.L_lib_2852_aux.countP_eq_card_fin tbl (fun p => decide (p.2 = Sum.inl x))
    rw [PEqualNP.Outside.L_lib_2852_aux.countP_inl u v x] at hc
    rw [← hc]
    apply Finset.card_bij (fun j _ => j.cast hlen.symm)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢; exact hj
    · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      refine ⟨i.cast hlen, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : item (i.cast hlen) = tbl.get i := by simp [item]
      dsimp [tag]; rw [this]; exact hi
  have hcard_inr : ∀ e : Fin q, (Finset.univ.filter (fun j : C => tag j = Sum.inr e)).card = 2 := by
    intro e
    have hc := PEqualNP.Outside.L_lib_2852_aux.countP_eq_card_fin tbl (fun p => decide (p.2 = Sum.inr e))
    rw [PEqualNP.Outside.L_lib_2852_aux.countP_inr u v e] at hc
    refine Eq.trans ?_ hc
    apply Finset.card_bij (fun j _ => j.cast hlen.symm)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢; exact hj
    · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      refine ⟨i.cast hlen, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : item (i.cast hlen) = tbl.get i := by simp [item]
      dsimp [tag]; rw [this]; exact hi
  have hsolve_iff := PEqualNP.Outside.L_lib_2852_aux.solve_iff_aux (show 0 < n + 2 * q by omega) owner isEdge hmono
  refine ⟨tag, mode, group, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; convert hcard_inl x
  · intro e; convert hcard_inr e
  · intro j; simp [group]
  · intro g
    cases g with
    | none => exact ⟨(0, ⟨0, by omega⟩), by simp [group]⟩
    | some x =>
      obtain ⟨j, hj, _⟩ := hex_inl x
      exact ⟨(1, j), by simp [group, hj]⟩
  · intro a b
    let fixed := fun a b : W => a.1 = b.1 ∧ a.2.val + 1 = b.2.val ∧ mode a.1 a.2 ≠ 2
    constructor
    · intro hrtg
      induction hrtg with
      | refl => rfl
      | tail _ hstep ih =>
        rw [ih]
        have hstep_eq : ∀ p q' : W, fixed p q' → group p = group q' := by
          intro p q' ⟨hr, hval, hne2⟩
          dsimp [group]
          rw [hr]
          by_cases hq0 : q'.1 = 0
          · simp [hq0]
          · simp only [hq0, ↓reduceIte]
            congr 1
            have hp0 : p.1 ≠ 0 := by rw [hr]; exact hq0
            have hlt : p.2.val + 1 < n + 2 * q := by omega
            have hq2 : q'.2 = ⟨p.2.val + 1, hlt⟩ := Fin.ext hval.symm
            dsimp [mode, PEqualNP.Outside.L_lib_2852_aux.modeOf] at hne2
            rw [dif_pos hlt, if_neg hp0] at hne2
            by_cases how : owner p.2 = owner ⟨p.2.val + 1, hlt⟩
            · rw [hq2]; exact how
            · rw [if_neg how] at hne2; exact absurd rfl hne2
        rcases hstep with h1 | h2
        · exact hstep_eq _ _ h1
        · exact (hstep_eq _ _ h2).symm
    · intro hgeq
      by_cases ha0 : a.1 = 0
      · have hb0 : b.1 = 0 := by
          by_contra hb1
          simp [group, ha0, hb1] at hgeq
        have hstep0 : ∀ i : C, ∀ h : i.val + 1 < n + 2 * q,
            (fixed (0, i) (0, ⟨i.val + 1, h⟩) ∨ fixed (0, ⟨i.val + 1, h⟩) (0, i)) ∧
            (fixed (0, ⟨i.val + 1, h⟩) (0, i) ∨ fixed (0, i) (0, ⟨i.val + 1, h⟩)) := by
          intro i h
          have hf : fixed (0, i) (0, ⟨i.val + 1, h⟩) := by
            refine ⟨rfl, rfl, ?_⟩
            dsimp [mode, PEqualNP.Outside.L_lib_2852_aux.modeOf]
            rw [dif_pos h]
            split_ifs <;> decide
          exact ⟨Or.inl hf, Or.inr hf⟩
        have hrtg := @PEqualNP.Outside.L_lib_2852_aux.rtg_interval W
          (fun i j => fixed i j ∨ fixed j i) (n + 2 * q) (fun i : C => ((0 : Fin 2), i)) hstep0 a.2 b.2
        have hae : a = (0, a.2) := Prod.ext ha0 rfl
        have hbe : b = (0, b.2) := Prod.ext hb0 rfl
        rw [hae, hbe]; exact hrtg
      · have ha1 : a.1 = 1 := by omega
        have hb0 : b.1 ≠ 0 := by
          intro hb0; simp [group, ha0, hb0] at hgeq
        have hb1 : b.1 = 1 := by omega
        have how_eq : owner a.2 = owner b.2 := by
          simp only [group, ha0, hb0, ↓reduceIte, Option.some.injEq] at hgeq
          exact hgeq
        have hstep1 : ∀ i j : C, i.val + 1 = j.val → owner i = owner j →
            fixed (1, i) (1, j) := by
          intro i j hij how
          refine ⟨rfl, hij, ?_⟩
          have hlt : i.val + 1 < n + 2 * q := by omega
          have hj : j = ⟨i.val + 1, hlt⟩ := Fin.ext hij.symm
          dsimp [mode, PEqualNP.Outside.L_lib_2852_aux.modeOf]
          rw [dif_pos hlt]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ← hj, how]
          decide
        have hup : ∀ d : ℕ, ∀ i : C, ∀ h : i.val + d < n + 2 * q,
            owner i = owner ⟨i.val + d, h⟩ →
            Relation.ReflTransGen (fun x y => fixed x y ∨ fixed y x) (1, i) (1, ⟨i.val + d, h⟩) := by
          intro d
          induction d with
          | zero => intro i h _; exact Relation.ReflTransGen.refl
          | succ d ih =>
            intro i h how
            have h1 : i.val + d < n + 2 * q := by omega
            have hmid : owner i = owner ⟨i.val + d, h1⟩ := by
              have le1 : owner i ≤ owner ⟨i.val + d, h1⟩ := hmono _ _ (Fin.mk_le_mk.mpr (by omega))
              have le2 : owner ⟨i.val + d, h1⟩ ≤ owner ⟨i.val + d + 1, h⟩ := hmono _ _ (Fin.mk_le_mk.mpr (by omega))
              exact le_antisymm le1 (le2.trans_eq how.symm)
            exact (ih i h1 hmid).tail (Or.inl (hstep1 ⟨i.val + d, h1⟩ ⟨i.val + d + 1, h⟩ rfl (hmid.symm.trans how)))
        have hdn : ∀ d : ℕ, ∀ i : C, ∀ h : i.val + d < n + 2 * q,
            owner i = owner ⟨i.val + d, h⟩ →
            Relation.ReflTransGen (fun x y => fixed x y ∨ fixed y x) (1, ⟨i.val + d, h⟩) (1, i) := by
          intro d
          induction d with
          | zero => intro i h _; exact Relation.ReflTransGen.refl
          | succ d ih =>
            intro i h how
            have h1 : i.val + d < n + 2 * q := by omega
            have hmid : owner i = owner ⟨i.val + d, h1⟩ := by
              have le1 : owner i ≤ owner ⟨i.val + d, h1⟩ := hmono _ _ (Fin.mk_le_mk.mpr (by omega))
              have le2 : owner ⟨i.val + d, h1⟩ ≤ owner ⟨i.val + d + 1, h⟩ := hmono _ _ (Fin.mk_le_mk.mpr (by omega))
              exact le_antisymm le1 (le2.trans_eq how.symm)
            exact Relation.ReflTransGen.head (Or.inr (hstep1 ⟨i.val + d, h1⟩ ⟨i.val + d + 1, h⟩ rfl (hmid.symm.trans how))) (ih i h1 hmid)
        have hae : a = (1, a.2) := Prod.ext ha1 rfl
        have hbe : b = (1, b.2) := Prod.ext hb1 rfl
        rw [hae, hbe]
        by_cases hab : a.2.val ≤ b.2.val
        · have hfin : (⟨a.2.val + (b.2.val - a.2.val), by omega⟩ : C) = b.2 := Fin.ext (by dsimp; omega)
          have h := hup (b.2.val - a.2.val) a.2 (by omega) (by rwa [hfin])
          rwa [hfin] at h
        · have hfin : (⟨b.2.val + (a.2.val - b.2.val), by omega⟩ : C) = a.2 := Fin.ext (by dsimp; omega)
          have h := hdn (a.2.val - b.2.val) b.2 (by omega) (by rw [hfin]; exact how_eq.symm)
          rwa [hfin] at h
  · intro D
    have hD_iff := hsolve_iff (Finset.univ.filter (fun j : C => tag j ∈ D))
    refine Iff.trans (b := ∀ j1 ∈ Finset.univ.filter (fun j : C => tag j ∈ D),
      ∀ j2 ∈ Finset.univ.filter (fun j : C => tag j ∈ D),
      owner j1 = owner j2 → isEdge j1 = isEdge j2) ?_ ?_
    · dsimp only; convert hD_iff
    constructor
    · intro hS e heD
      constructor
      · intro huD
        obtain ⟨j1, hj1_ow, hj1_tag⟩ := hex_inl (u e)
        obtain ⟨j2, hj2_ow, hj2_tag⟩ := hex_u e
        have hj1S : j1 ∈ Finset.univ.filter (fun j : C => tag j ∈ D) := by simp [hj1_tag, huD]
        have hj2S : j2 ∈ Finset.univ.filter (fun j : C => tag j ∈ D) := by simp [hj2_tag, heD]
        have heq := hS j1 (by convert hj1S) j2 (by convert hj2S) (hj1_ow.trans hj2_ow.symm)
        simp [isEdge, hj1_tag, hj2_tag] at heq
      · intro hvD
        obtain ⟨j1, hj1_ow, hj1_tag⟩ := hex_inl (v e)
        obtain ⟨j2, hj2_ow, hj2_tag⟩ := hex_v e
        have hj1S : j1 ∈ Finset.univ.filter (fun j : C => tag j ∈ D) := by simp [hj1_tag, hvD]
        have hj2S : j2 ∈ Finset.univ.filter (fun j : C => tag j ∈ D) := by simp [hj2_tag, heD]
        have heq := hS j1 (by convert hj1S) j2 (by convert hj2S) (hj1_ow.trans hj2_ow.symm)
        simp [isEdge, hj1_tag, hj2_tag] at heq
    · intro hok j1 hj1 j2 hj2 how
      have hj1' : tag j1 ∈ D := (Finset.mem_filter.mp hj1).2
      have hj2' : tag j2 ∈ D := (Finset.mem_filter.mp hj2).2
      cases ht1 : tag j1 with
      | inl x1 =>
        cases ht2 : tag j2 with
        | inl x2 => simp [isEdge, ht1, ht2]
        | inr e2 =>
          exfalso
          have hx1 : owner j1 = x1 := hspec_inl j1 x1 ht1
          have he2 : owner j2 = u e2 ∨ owner j2 = v e2 := hspec_inr j2 e2 ht2
          rw [ht1] at hj1'; rw [ht2] at hj2'
          have ⟨hu, hv⟩ := hok e2 hj2'
          rcases he2 with hu2 | hv2
          · exact hu (by rw [← hu2, ← how, hx1]; exact hj1')
          · exact hv (by rw [← hv2, ← how, hx1]; exact hj1')
      | inr e1 =>
        cases ht2 : tag j2 with
        | inl x2 =>
          exfalso
          have hx2 : owner j2 = x2 := hspec_inl j2 x2 ht2
          have he1 : owner j1 = u e1 ∨ owner j1 = v e1 := hspec_inr j1 e1 ht1
          rw [ht1] at hj1'; rw [ht2] at hj2'
          have ⟨hu, hv⟩ := hok e1 hj1'
          rcases he1 with hu1 | hv1
          · exact hu (by rw [← hu1, how, hx2]; exact hj2')
          · exact hv (by rw [← hv1, how, hx2]; exact hj2')
        | inr e2 => simp [isEdge, ht1, ht2]
  · intro k A
    let solve : Finset C → Prop := fun S => ∃ h : W → ℤ,
      (∀ r : Fin 2, ∀ x y : C, x.val + 1 = y.val →
        let d := h (r, y) - h (r, x)
        |d| ≤ 1 ∧ (mode r x = 0 → d = 0) ∧ (mode r x = 1 → |d| = 1)) ∧
      ∀ j : C, let d := h (1, j) - h (0, j)
        |d| ≤ 1 ∧ (j ∈ S → |d| = 1)
    let prof : Finset C → Finset (Finset C) := fun X =>
      Aᶜ.powerset.filter (fun Y => solve (X ∪ Y))
    let code : Finset C → Fin 3 := fun X =>
      if ¬ solve X then 0
      else if h : k < n + 2 * q then
        if ∃ j ∈ X, owner j = owner ⟨k, h⟩ ∧ isEdge j = false then 1 else 2
      else 2
    have hfactor_dir : ∀ X1 ∈ A.powerset, ∀ X2 ∈ A.powerset, code X1 = code X2 →
        ∀ Y ∈ Aᶜ.powerset, solve (X1 ∪ Y) → solve (X2 ∪ Y) := by
      intro X1 hX1 X2 hX2 hceq Y hY hsol
      have hX1A : X1 ⊆ A := Finset.mem_powerset.mp hX1
      have hX2A : X2 ⊆ A := Finset.mem_powerset.mp hX2
      have hYA : Y ⊆ Aᶜ := Finset.mem_powerset.mp hY
      have hsol1 : solve X1 := by
        have hs := (hsolve_iff (X1 ∪ Y)).mp hsol
        exact (hsolve_iff X1).mpr (fun j1 hj1 j2 hj2 how =>
          hs j1 (Finset.mem_union_left Y hj1) j2 (Finset.mem_union_left Y hj2) how)
      have hsol2 : solve X2 := by
        by_contra hn2
        dsimp [code] at hceq
        rw [if_neg (not_not.mpr hsol1), if_pos hn2] at hceq
        split_ifs at hceq <;> cases hceq
      have hcheck_cross : ∀ j1 ∈ X2, ∀ j2 ∈ Y, owner j1 = owner j2 → isEdge j1 = isEdge j2 := by
        intro j1 h1X j2 h2Y how
        have hj1_lt : j1.val < k := by
          have := hX2A h1X
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        have hj2_ge : k ≤ j2.val := by
          have := Finset.mem_compl.mp (hYA h2Y)
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        have hklt : k < n + 2 * q := by omega
        have h12_lt : j1 < j2 := Fin.mk_lt_mk.mpr (by omega)
        have he2 : isEdge j2 = true := by
          rcases hpw j1 j2 h12_lt with hlt' | ⟨_, he⟩
          · exact absurd (how.symm ▸ hlt') (lt_irrefl _)
          · exact he
        have how_k : owner j1 = owner ⟨k, hklt⟩ := by
          have le1 : owner j1 ≤ owner ⟨k, hklt⟩ := hmono j1 ⟨k, hklt⟩ (Fin.mk_le_mk.mpr (by omega))
          have le2 : owner ⟨k, hklt⟩ ≤ owner j2 := hmono ⟨k, hklt⟩ j2 (Fin.mk_le_mk.mpr hj2_ge)
          exact le_antisymm le1 (le2.trans_eq how.symm)
        by_cases he1 : isEdge j1 = true
        · rw [he1, he2]
        · have he1f : isEdge j1 = false := by cases h' : isEdge j1 <;> simp_all
          have hc2 : code X2 = 1 := by
            dsimp [code]; rw [if_neg (not_not.mpr hsol2), dif_pos hklt, if_pos ⟨j1, h1X, how_k, he1f⟩]
          have hc1 : code X1 = 1 := hceq.trans hc2
          dsimp [code] at hc1
          rw [if_neg (not_not.mpr hsol1), dif_pos hklt] at hc1
          have hex1 : ∃ j ∈ X1, owner j = owner ⟨k, hklt⟩ ∧ isEdge j = false := by
            by_contra hno; rw [if_neg hno] at hc1; cases hc1
          obtain ⟨j1', hj1'X, how1', he1'f⟩ := hex1
          have hsol' := (hsolve_iff (X1 ∪ Y)).mp hsol
          have heq := hsol' j1' (Finset.mem_union_left Y hj1'X) j2 (Finset.mem_union_right X1 h2Y)
            (how1'.trans (how_k.symm.trans how))
          rw [he1'f, he2] at heq; cases heq
      have hsol' := (hsolve_iff (X1 ∪ Y)).mp hsol
      have hsol2' := (hsolve_iff X2).mp hsol2
      apply (hsolve_iff (X2 ∪ Y)).mpr
      intro j1 hj1 j2 hj2 how
      rcases Finset.mem_union.mp hj1 with h1X | h1Y <;> rcases Finset.mem_union.mp hj2 with h2X | h2Y
      · exact hsol2' j1 h1X j2 h2X how
      · exact hcheck_cross j1 h1X j2 h2Y how
      · exact (hcheck_cross j2 h2X j1 h1Y how.symm).symm
      · exact hsol' j1 (Finset.mem_union_right X1 h1Y) j2 (Finset.mem_union_right X1 h2Y) how
    have hfactor : ∀ X1 ∈ A.powerset, ∀ X2 ∈ A.powerset, code X1 = code X2 → prof X1 = prof X2 := by
      intro X1 hX1 X2 hX2 hceq
      ext Y; simp only [prof, Finset.mem_filter]
      exact ⟨fun ⟨hY, hs⟩ => ⟨hY, hfactor_dir X1 hX1 X2 hX2 hceq Y hY hs⟩,
             fun ⟨hY, hs⟩ => ⟨hY, hfactor_dir X2 hX2 X1 hX1 hceq.symm Y hY hs⟩⟩
    have hcard : (A.powerset.image prof).card ≤ (A.powerset.image code).card := by
      let g : Fin 3 → Finset (Finset C) := fun c =>
        if h : ∃ X ∈ A.powerset, code X = c then prof h.choose else ∅
      have hsub : A.powerset.image prof ⊆ (A.powerset.image code).image g := by
        intro P hP
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hP
        refine Finset.mem_image.mpr ⟨code X, Finset.mem_image.mpr ⟨X, hX, rfl⟩, ?_⟩
        have hex : ∃ X' ∈ A.powerset, code X' = code X := ⟨X, hX, rfl⟩
        dsimp [g]; rw [dif_pos hex]
        exact hfactor hex.choose hex.choose_spec.1 X hX hex.choose_spec.2
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hle3 : (A.powerset.image code).card ≤ 3 := by
      calc (A.powerset.image code).card ≤ (Finset.univ : Finset (Fin 3)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 3 := by simp
    have hle_fin : (A.powerset.image prof).card ≤ 3 := le_trans hcard hle3
    refine le_trans (le_of_eq ?_) hle_fin
    congr 1
    ext P; simp only [Finset.mem_image]; constructor <;>
      (rintro ⟨X, hX, rfl⟩; refine ⟨X, hX, ?_⟩; ext Y; simp only [prof, Finset.mem_filter]; convert Iff.rfl)
  · intro A
    let prof : Finset K → Finset (Finset K) := fun X =>
      Aᶜ.powerset.filter (fun Y => ok (X ∪ Y))
    let code : Finset K → Option (Fin n → Fin 3) := fun X =>
      if ¬ ok X then none
      else some (fun x =>
        if Sum.inl x ∈ X then 0
        else if ∃ e : Fin q, Sum.inr e ∈ X ∧ (u e = x ∨ v e = x) then 1
        else 2)
    have hfactor : ∀ X1 X2 : Finset K, code X1 = code X2 → prof X1 = prof X2 := by
      intro X1 X2 hceq
      have hsym : ∀ X1 X2 : Finset K, code X1 = code X2 → ∀ Y : Finset K, ok (X1 ∪ Y) → ok (X2 ∪ Y) := by
        intro X1 X2 hceq Y hok1
        have h1 : ok X1 := fun e he => by
          have ⟨hu, hv⟩ := hok1 e (Finset.mem_union_left Y he)
          exact ⟨fun h => hu (Finset.mem_union_left Y h), fun h => hv (Finset.mem_union_left Y h)⟩
        have h2 : ok X2 := by
          by_contra hn2
          dsimp [code] at hceq
          simp [h1, hn2] at hceq
        have hfeq : ∀ x : Fin n,
            (if Sum.inl x ∈ X1 then (0 : Fin 3)
             else if ∃ e : Fin q, Sum.inr e ∈ X1 ∧ (u e = x ∨ v e = x) then 1 else 2) =
            (if Sum.inl x ∈ X2 then (0 : Fin 3)
             else if ∃ e : Fin q, Sum.inr e ∈ X2 ∧ (u e = x ∨ v e = x) then 1 else 2) := by
          intro x
          dsimp [code] at hceq
          simp only [h1, h2, not_true_eq_false, ↓reduceIte, Option.some.injEq] at hceq
          exact congrFun hceq x
        have hinl_iff : ∀ x : Fin n, Sum.inl x ∈ X1 ↔ Sum.inl x ∈ X2 := by
          intro x
          have h := hfeq x
          by_cases hx1 : Sum.inl x ∈ X1 <;> by_cases hx2 : Sum.inl x ∈ X2
          · simp [hx1, hx2]
          · simp only [hx1, hx2, ↓reduceIte] at h; split_ifs at h <;> cases h
          · simp only [hx1, hx2, ↓reduceIte] at h; split_ifs at h <;> cases h
          · simp [hx1, hx2]
        have he_iff : ∀ x : Fin n,
            (∃ e : Fin q, Sum.inr e ∈ X1 ∧ (u e = x ∨ v e = x)) ↔
            (∃ e : Fin q, Sum.inr e ∈ X2 ∧ (u e = x ∨ v e = x)) := by
          intro x
          have h := hfeq x
          by_cases hx1 : Sum.inl x ∈ X1
          · have hx2 := (hinl_iff x).mp hx1
            constructor
            · rintro ⟨e, he, huv⟩
              have ⟨hu, hv⟩ := h1 e he
              rcases huv with rfl | rfl <;> exact absurd hx1 (by assumption)
            · rintro ⟨e, he, huv⟩
              have ⟨hu, hv⟩ := h2 e he
              rcases huv with rfl | rfl <;> exact absurd hx2 (by assumption)
          · have hx2 : Sum.inl x ∉ X2 := fun h' => hx1 ((hinl_iff x).mpr h')
            simp only [hx1, hx2, ↓reduceIte] at h
            by_cases he1 : ∃ e : Fin q, Sum.inr e ∈ X1 ∧ (u e = x ∨ v e = x) <;>
            by_cases he2 : ∃ e : Fin q, Sum.inr e ∈ X2 ∧ (u e = x ∨ v e = x)
            · simp [he1, he2]
            · simp [he1, he2] at h
            · simp [he1, he2] at h
            · simp [he1, he2]
        intro e he
        rcases Finset.mem_union.mp he with heX2 | heY
        · have ⟨hu2, hv2⟩ := h2 e heX2
          constructor
          · intro hu; rcases Finset.mem_union.mp hu with h' | h'
            · exact hu2 h'
            · obtain ⟨e1, he1, huv1⟩ := (he_iff (u e)).mpr ⟨e, heX2, Or.inl rfl⟩
              have ⟨hu1, hv1⟩ := hok1 e1 (Finset.mem_union_left Y he1)
              rcases huv1 with hu1' | hv1'
              · exact hu1 (Finset.mem_union_right X1 (hu1'.symm ▸ h'))
              · exact hv1 (Finset.mem_union_right X1 (hv1'.symm ▸ h'))
          · intro hv; rcases Finset.mem_union.mp hv with h' | h'
            · exact hv2 h'
            · obtain ⟨e1, he1, huv1⟩ := (he_iff (v e)).mpr ⟨e, heX2, Or.inr rfl⟩
              have ⟨hu1, hv1⟩ := hok1 e1 (Finset.mem_union_left Y he1)
              rcases huv1 with hu1' | hv1'
              · exact hu1 (Finset.mem_union_right X1 (hu1'.symm ▸ h'))
              · exact hv1 (Finset.mem_union_right X1 (hv1'.symm ▸ h'))
        · have ⟨hu1, hv1⟩ := hok1 e (Finset.mem_union_right X1 heY)
          constructor
          · intro hu; rcases Finset.mem_union.mp hu with h' | h'
            · exact hu1 (Finset.mem_union_left Y ((hinl_iff _).mpr h'))
            · exact hu1 (Finset.mem_union_right X1 h')
          · intro hv; rcases Finset.mem_union.mp hv with h' | h'
            · exact hv1 (Finset.mem_union_left Y ((hinl_iff _).mpr h'))
            · exact hv1 (Finset.mem_union_right X1 h')
      ext Y; simp only [prof, Finset.mem_filter]
      exact ⟨fun ⟨hY, hok⟩ => ⟨hY, hsym X1 X2 hceq Y hok⟩,
             fun ⟨hY, hok⟩ => ⟨hY, hsym X2 X1 hceq.symm Y hok⟩⟩
    have hcard : (A.powerset.image prof).card ≤ (A.powerset.image code).card := by
      let g : Option (Fin n → Fin 3) → Finset (Finset K) := fun c =>
        if h : ∃ X ∈ A.powerset, code X = c then prof h.choose else ∅
      have hsub : A.powerset.image prof ⊆ (A.powerset.image code).image g := by
        intro P hP
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hP
        refine Finset.mem_image.mpr ⟨code X, Finset.mem_image.mpr ⟨X, hX, rfl⟩, ?_⟩
        have hex : ∃ X' ∈ A.powerset, code X' = code X := ⟨X, hX, rfl⟩
        dsimp [g]; rw [dif_pos hex]
        exact hfactor hex.choose X hex.choose_spec.2
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hle_opt : (A.powerset.image code).card ≤ 1 + 3 ^ n := by
      calc (A.powerset.image code).card ≤ (Finset.univ : Finset (Option (Fin n → Fin 3))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (Option (Fin n → Fin 3)) := Finset.card_univ
        _ = 3 ^ n + 1 := by simp [Fintype.card_option, Fintype.card_fun, Fintype.card_fin]
        _ = 1 + 3 ^ n := Nat.add_comm _ _
    have hle_fin : (A.powerset.image prof).card ≤ 1 + 3 ^ n := le_trans hcard hle_opt
    refine le_trans (le_of_eq ?_) hle_fin
    congr 1
    ext P; simp only [Finset.mem_image]; constructor <;>
      (rintro ⟨X, hX, rfl⟩; refine ⟨X, hX, ?_⟩; ext Y; simp only [prof, Finset.mem_filter]; convert Iff.rfl)
