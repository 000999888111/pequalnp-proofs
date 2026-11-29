import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Powerset

namespace PEqualNP.Outside.L_pcx_645_aux
-- Edge erasure detection is from King-ty, L-pcx-642, PR 66474.
-- Port traces and monotone height paths follow King-ty, L-pcx-633 (PR 66323).
-- The directed distance and signed word construction is due to flixen5, L-lib-2344, PR 66044.

namespace King633
def initD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : ℕ :=
  if u = v then 0 else if G.Adj u v then
    (if ((f u).val + 1) % 3 = (f v).val then 0 else 1) else n + 1

def fwStep {n : ℕ} (D : Fin n → Fin n → ℕ) (j : Fin n) : Fin n → Fin n → ℕ :=
  fun u v => min (D u v) (D u j + D j v)

def distD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) : Fin n → Fin n → ℕ :=
  (List.finRange n).foldl fwStep (initD n G f)

def colF {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (a : ℤ) : Fin 3 :=
  Fin.ofNat 3 (((((f v).val : ℤ) + 2 * a) % 3).toNat)

def offsetL (r : ℕ) (w : List (Fin r × Bool)) (t : ℕ) (v : Fin r) : ℤ :=
  ((w.take t).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum

def projPort {n k : ℕ} (port : Fin (k + 1) → Fin n) (e : Fin n × Bool) :
    Option (Fin (k + 1) × Bool) :=
  ((List.finRange (k + 1)).find? (fun i => port i == e.1)).map (fun i => (i, e.2))

theorem ite_congr_inst {α : Sort*} {p : Prop} (d₁ d₂ : Decidable p) (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  by_cases h : p <;> simp [h]

theorem colF_zero {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) : colF f v 0 = f v := by
  ext
  simp only [colF, Fin.val_ofNat]
  have hv := (f v).isLt
  omega

theorem colF_eq_iff {n : ℕ} (f : Fin n → Fin 3) (u v : Fin n) (a b : ℤ) :
    colF f u a = colF f v b ↔
      (((f u).val : ℤ) + 2 * a) % 3 = (((f v).val : ℤ) + 2 * b) % 3 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [colF, Fin.val_ofNat] at hv
    omega
  · intro h
    ext
    simp only [colF, Fin.val_ofNat, h]

theorem colF_ne_of_diff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    {u v : Fin n} (hadj : G.Adj u v) {x y : ℤ}
    (h1 : y - x ≤ (initD n G f u v : ℤ)) (h2 : x - y ≤ (initD n G f v u : ℤ)) :
    colF f u x ≠ colF f v y := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hvu : v ≠ u := huv.symm
  have hadj' : G.Adj v u := hadj.symm
  have hfu := (f u).isLt
  have hfv := (f v).isLt
  have hfne : (f u).val ≠ (f v).val := fun h => hf u v hadj (Fin.ext h)
  simp only [initD, huv, hvu, hadj, hadj', ↓reduceIte] at h1 h2
  intro heq
  rw [colF_eq_iff] at heq
  have hu3 : (f u).val = 0 ∨ (f u).val = 1 ∨ (f u).val = 2 := by omega
  have hv3 : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 := by omega
  rcases hu3 with hu | hu | hu <;> rcases hv3 with hv | hv | hv <;>
    simp only [hu, hv, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
      Nat.cast_zero, Nat.cast_one] at hfne h1 h2 heq <;> omega

theorem diff_step_of_colF_ne {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    {u v : Fin n} (hadj : G.Adj u v) {x y x' y' : ℤ}
    (h1 : y - x ≤ (initD n G f u v : ℤ)) (h2 : x - y ≤ (initD n G f v u : ℤ))
    (hs1 : y' - x' ≤ y - x + 1) (hs2 : y - x ≤ y' - x' + 1)
    (hne : colF f u x' ≠ colF f v y') :
    y' - x' ≤ (initD n G f u v : ℤ) ∧ x' - y' ≤ (initD n G f v u : ℤ) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hvu : v ≠ u := huv.symm
  have hadj' : G.Adj v u := hadj.symm
  have hfu := (f u).isLt
  have hfv := (f v).isLt
  have hfne : (f u).val ≠ (f v).val := fun h => hf u v hadj (Fin.ext h)
  rw [ne_eq, colF_eq_iff] at hne
  simp only [initD, huv, hvu, hadj, hadj', ↓reduceIte] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

theorem fwFold_le {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ) (u v : Fin n) :
    (L.foldl fwStep D) u v ≤ D u v := by
  induction L generalizing D with
  | nil => exact le_rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (fwStep D j)) (Nat.min_le_left _ _)

theorem distD_le_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : distD n G f u v ≤ initD n G f u v :=
  fwFold_le _ _ _ _

theorem distD_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u : Fin n) : distD n G f u u = 0 := by
  have h := distD_le_init G f u u
  simp only [initD, ↓reduceIte] at h
  omega

theorem fwStep_preserves_tri {n : ℕ} {D : Fin n → Fin n → ℕ}
    (hdiag : ∀ u, D u u = 0) (j : Fin n) :
    (∀ u, fwStep D j u u = 0) ∧
    (∀ a b, fwStep D j a b ≤ fwStep D j a j + fwStep D j j b) ∧
    (∀ i, (∀ a b, D a b ≤ D a i + D i b) → ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have h := hdiag u
    dsimp only [fwStep]
    omega
  · intro a b
    have hjj := hdiag j
    dsimp only [fwStep]
    omega
  · intro i hi a b
    have h1 := hi a b
    have h2 := hi a j
    have h3 := hi j b
    dsimp only [fwStep]
    omega

theorem fwFold_tri {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ)
    (S : List (Fin n)) (hdiag : ∀ u, D u u = 0)
    (hS : ∀ i ∈ S, ∀ a b, D a b ≤ D a i + D i b) :
    ∀ i ∈ S ++ L, ∀ a b, (L.foldl fwStep D) a b ≤ (L.foldl fwStep D) a i + (L.foldl fwStep D) i b := by
  induction L generalizing D S with
  | nil => simpa using hS
  | cons j rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hdiag', hj, hpres⟩ := fwStep_preserves_tri hdiag j
    have hS' : ∀ i ∈ S ++ [j], ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b := by
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hpres i (hS i hi)
      · exact hj
    intro i hi a b
    have hi' : i ∈ (S ++ [j]) ++ rest := by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hi ⊢
      tauto
    exact ih (fwStep D j) (S ++ [j]) hdiag' hS' i hi' a b

theorem distD_tri {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u z v : Fin n) :
    distD n G f u v ≤ distD n G f u z + distD n G f z v := by
  have hdiag : ∀ a, initD n G f a a = 0 := fun a => by simp [initD]
  exact fwFold_tri (List.finRange n) (initD n G f) [] hdiag (by simp) z
    (by simp [List.mem_finRange]) u v

theorem walk_diff_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {a b : Fin n} (p : G.Walk a b) : x b - x a ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w hadj rest ih =>
    have h1 := hx u v hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    have hinit : initD n G f u v ≤ 1 := by
      simp only [initD, huv, hadj, ↓reduceIte]
      split_ifs <;> omega
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem diff_le_init_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hconn : G.Connected) {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    (a b : Fin n) : x b - x a ≤ (initD n G f a b : ℤ) := by
  by_cases hab : a = b
  · subst hab; simp [initD]
  · by_cases hadj : G.Adj a b
    · exact hx a b hadj
    · simp only [initD, hab, hadj, ↓reduceIte]
      obtain ⟨p⟩ := hconn a b
      let q := p.toPath
      have hlen : q.1.length < n := by
        have hnd : q.1.support.Nodup := q.2.support_nodup
        have hle := hnd.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
        omega
      have hwd := walk_diff_le hx q.1
      omega

theorem diff_le_dist_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hconn : G.Connected) {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    (a b : Fin n) : x b - x a ≤ (distD n G f a b : ℤ) := by
  have hfold : ∀ (L : List (Fin n)) (D : Fin n → Fin n → ℕ),
      (∀ u v, x v - x u ≤ (D u v : ℤ)) →
      ∀ u v, x v - x u ≤ ((L.foldl fwStep D) u v : ℤ) := by
    intro L
    induction L with
    | nil => intro D hD; exact hD
    | cons j rest ih =>
      intro D hD
      simp only [List.foldl_cons]
      apply ih
      intro u v
      have h1 := hD u v
      have h2 := hD u j
      have h3 := hD j v
      dsimp only [fwStep]
      have hmin : (min (D u v) (D u j + D j v) : ℤ) = min (D u v : ℤ) ((D u j : ℤ) + (D j v : ℤ)) := by
        omega
      omega
  exact hfold (List.finRange n) (initD n G f) (diff_le_init_of_adj hconn hx) a b

theorem offsetL_zero (r : ℕ) (w : List (Fin r × Bool)) (v : Fin r) :
    offsetL r w 0 v = 0 := by
  simp [offsetL]

theorem offsetL_succ {r : ℕ} (w : List (Fin r × Bool)) {t : ℕ} (ht : t < w.length) (v : Fin r) :
    offsetL r w (t + 1) v =
      offsetL r w t v + if (w[t]).1 = v then (if (w[t]).2 then (1 : ℤ) else -1) else 0 := by
  unfold offsetL
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

theorem offsetL_append_left {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) {t : ℕ}
    (ht : t ≤ u₁.length) (v : Fin r) :
    offsetL r (u₁ ++ u₂) t v = offsetL r u₁ t v := by
  unfold offsetL
  rw [List.take_append_of_le_length ht]

theorem offsetL_append_right {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) (t : ℕ) (v : Fin r) :
    offsetL r (u₁ ++ u₂) (u₁.length + t) v = offsetL r u₁ u₁.length v + offsetL r u₂ t v := by
  unfold offsetL
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.map_append, List.sum_append]
  simp

theorem offsetL_sub {r : ℕ} (u : List (Fin r × Bool)) {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (v : Fin r) :
    offsetL r u s₂ v - offsetL r u s₁ v =
      offsetL r ((u.drop s₁).take (s₂ - s₁)) ((u.drop s₁).take (s₂ - s₁)).length v := by
  have htake : u.take s₂ = u.take s₁ ++ (u.drop s₁).take (s₂ - s₁) := by
    have := List.take_add (l := u) (i := s₁) (j := s₂ - s₁)
    rw [Nat.add_sub_of_le h12] at this
    exact this
  unfold offsetL
  rw [htake, List.map_append, List.sum_append, List.take_length]
  omega

theorem offsetL_ivt {r : ℕ} (u : List (Fin r × Bool)) (v : Fin r) :
    ∀ t ≤ u.length, ∀ j : ℤ, min 0 (offsetL r u t v) ≤ j → j ≤ max 0 (offsetL r u t v) →
      ∃ s ≤ t, offsetL r u s v = j := by
  intro t ht
  induction t with
  | zero =>
    intro j hj1 hj2
    rw [offsetL_zero] at hj1 hj2
    exact ⟨0, le_rfl, by rw [offsetL_zero]; omega⟩
  | succ t ih =>
    intro j hj1 hj2
    have hstep := offsetL_succ u (by omega : t < u.length) v
    by_cases hj : j = offsetL r u (t + 1) v
    · exact ⟨t + 1, le_rfl, hj.symm⟩
    · have h1 : min 0 (offsetL r u t v) ≤ j := by split_ifs at hstep <;> omega
      have h2 : j ≤ max 0 (offsetL r u t v) := by split_ifs at hstep <;> omega
      obtain ⟨s, hs, hval⟩ := ih (by omega) j h1 h2
      exact ⟨s, by omega, hval⟩

theorem projPort_port {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) (i : Fin (k + 1)) (b : Bool) :
    projPort port (port i, b) = some (i, b) := by
  unfold projPort
  have hfind : (List.finRange (k + 1)).find? (fun j => port j == port i) = some i := by
    rw [List.find?_eq_some_iff_append]
    have hmem : i ∈ List.finRange (k + 1) := List.mem_finRange i
    obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
    refine ⟨by simp, l₁, l₂, heq, ?_⟩
    intro j hj
    have hnd : (List.finRange (k + 1)).Nodup := List.nodup_finRange (k + 1)
    rw [heq, List.nodup_append] at hnd
    have hne : j ≠ i := fun h => hnd.2.2 j hj i (by simp) h
    simp [hinj.ne hne]
  simp [hfind]

theorem projPort_eq_some_iff {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) (e : Fin n × Bool) (p : Fin (k + 1) × Bool) :
    projPort port e = some p ↔ e.1 = port p.1 ∧ e.2 = p.2 := by
  constructor
  · intro h
    unfold projPort at h
    cases hf : (List.finRange (k + 1)).find? (fun j => port j == e.1) with
    | none => simp [hf] at h
    | some j =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hpred := List.find?_some hf
      simp only [beq_iff_eq] at hpred
      rcases p with ⟨pi, pb⟩
      cases h
      exact ⟨hpred.symm, rfl⟩
  · rintro ⟨h1, h2⟩
    rcases e with ⟨v, b⟩
    rcases p with ⟨pi, pb⟩
    dsimp only at h1 h2
    subst h1; subst h2
    exact projPort_port hinj pi b

theorem projPort_eq_none_iff {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) (e : Fin n × Bool) :
    projPort port e = none ↔ ∀ i : Fin (k + 1), port i ≠ e.1 := by
  constructor
  · intro h i hi
    have hsome : projPort port e = some (i, e.2) := by
      rw [projPort_eq_some_iff hinj]; exact ⟨hi.symm, rfl⟩
    rw [h] at hsome; cases hsome
  · intro h
    cases hp : projPort port e with
    | none => rfl
    | some p =>
      have ⟨h1, _⟩ := (projPort_eq_some_iff hinj e p).mp hp
      exact (h p.1 h1.symm).elim

theorem exists_take_filterMap {α β : Type*} (g : α → Option β) (u : List α) :
    ∃ τ : ℕ → ℕ,
      τ 0 = 0 ∧
      (∀ t < (u.filterMap g).length, τ t ≤ τ (t + 1)) ∧
      τ (u.filterMap g).length ≤ u.length ∧
      ∀ t ≤ (u.filterMap g).length, (u.take (τ t)).filterMap g = (u.filterMap g).take t := by
  induction u with
  | nil =>
    exact ⟨fun _ => 0, rfl, by simp, by simp, by simp⟩
  | cons a rest ih =>
    obtain ⟨τ, h0, hmono, hlen, htake⟩ := ih
    cases hg : g a with
    | none =>
      refine ⟨fun t => if t = 0 then 0 else τ t + 1, by simp, ?_, ?_, ?_⟩
      · intro t ht
        rw [List.filterMap_cons_none hg] at ht
        by_cases ht0 : t = 0
        · subst ht0; simp
        · simp only [ht0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have := hmono t ht; omega
      · rw [List.filterMap_cons_none hg]
        by_cases hlen0 : (rest.filterMap g).length = 0
        · simp [hlen0]
        · simp only [hlen0, ↓reduceIte, List.length_cons]; omega
      · intro t ht
        rw [List.filterMap_cons_none hg] at ht ⊢
        by_cases ht0 : t = 0
        · subst ht0; simp
        · simp only [ht0, ↓reduceIte, List.take_succ_cons, List.filterMap_cons_none hg]
          exact htake t ht
    | some b =>
      refine ⟨fun t => match t with | 0 => 0 | t + 1 => τ t + 1, rfl, ?_, ?_, ?_⟩
      · intro t ht
        rw [List.filterMap_cons_some hg, List.length_cons] at ht
        cases t with
        | zero => simp
        | succ t =>
          dsimp only
          have := hmono t (by omega)
          omega
      · rw [List.filterMap_cons_some hg, List.length_cons, List.length_cons]
        dsimp only
        omega
      · intro t ht
        rw [List.filterMap_cons_some hg] at ht ⊢
        cases t with
        | zero => simp
        | succ t =>
          simp only [List.length_cons] at ht
          simp only [List.take_succ_cons, List.filterMap_cons_some hg]
          congr 1
          exact htake t (by omega)

theorem offsetL_filterMap_port {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) (L : List (Fin n × Bool)) (i : Fin (k + 1)) :
    ((L.filterMap (projPort port)).map
      (fun e => if e.1 = i then (if e.2 then (1 : ℤ) else -1) else 0)).sum =
    (L.map (fun e => if e.1 = port i then (if e.2 then (1 : ℤ) else -1) else 0)).sum := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    cases hp : projPort port e with
    | none =>
      rw [List.filterMap_cons_none hp, ih, List.map_cons, List.sum_cons]
      have hne : e.1 ≠ port i := fun h => ((projPort_eq_none_iff hinj e).mp hp i) h.symm
      simp [hne]
    | some p =>
      rw [List.filterMap_cons_some hp, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      have ⟨h1, h2⟩ := (projPort_eq_some_iff hinj e p).mp hp
      rw [h1, h2]
      have hiff : (p.1 = i) ↔ (port p.1 = port i) := ⟨fun h => by rw [h], fun h => hinj h⟩
      by_cases hpi : p.1 = i
      · simp [hpi]
      · have hpi' : port p.1 ≠ port i := fun h => hpi (hinj h)
        simp [hpi, hpi']

theorem sum_finRange_natAbs_le_length {n : ℕ} (L : List (Fin n × Bool)) :
    ((List.finRange n).map (fun v => (offsetL n L L.length v).natAbs)).sum ≤ L.length := by
  induction L with
  | nil =>
    have : ∀ v ∈ List.finRange n, (offsetL n [] 0 v).natAbs = 0 := fun v _ => by simp [offsetL]
    simp [offsetL]
  | cons e rest ih =>
    have hstep : ∀ v : Fin n,
        (offsetL n (e :: rest) (e :: rest).length v).natAbs ≤
        (offsetL n rest rest.length v).natAbs + (if e.1 = v then 1 else 0) := by
      intro v
      unfold offsetL
      simp only [List.take_length, List.map_cons, List.sum_cons]
      split_ifs <;> omega
    have hsum_le : ((List.finRange n).map (fun v => (offsetL n (e :: rest) (e :: rest).length v).natAbs)).sum ≤
        ((List.finRange n).map (fun v => (offsetL n rest rest.length v).natAbs + (if e.1 = v then 1 else 0))).sum := by
      clear ih
      induction (List.finRange n) with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.sum_cons]
        have := hstep v
        omega
    have hsplit : ∀ (M : List (Fin n)) (f1 f2 : Fin n → ℕ),
        (M.map (fun v => f1 v + f2 v)).sum = (M.map f1).sum + (M.map f2).sum := by
      intro M f1 f2
      induction M with
      | nil => simp
      | cons v vs ihv => simp only [List.map_cons, List.sum_cons, ihv]; omega
    have hind : ((List.finRange n).map (fun v => if e.1 = v then (1 : ℕ) else 0)).sum = 1 := by
      have hmem : e.1 ∈ List.finRange n := List.mem_finRange e.1
      have hnd : (List.finRange n).Nodup := List.nodup_finRange n
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
      rw [heq] at hnd ⊢
      rw [List.nodup_append] at hnd
      have h1 : ∀ v ∈ l₁, (if e.1 = v then (1 : ℕ) else 0) = 0 := fun v hv => by
        have hne : v ≠ e.1 := fun h => hnd.2.2 v hv e.1 (by simp) h
        simp [hne.symm]
      have h2 : ∀ v ∈ l₂, (if e.1 = v then (1 : ℕ) else 0) = 0 := fun v hv => by
        have hne : e.1 ≠ v := fun h => by
          have hnd2 := (List.nodup_cons.mp hnd.2.1).1
          rw [← h] at hv
          exact hnd2 hv
        simp [hne]
      have hzero : ∀ (M : List (Fin n)), (∀ v ∈ M, (if e.1 = v then (1 : ℕ) else 0) = 0) →
          (M.map (fun v => if e.1 = v then (1 : ℕ) else 0)).sum = 0 := by
        intro M hM
        induction M with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, hM x (by simp), zero_add]
          exact ihx (fun y hy => hM y (by simp [hy]))
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hzero l₁ h1, hzero l₂ h2]
      simp
    rw [hsplit, hind] at hsum_le
    exact le_trans hsum_le (by simp only [List.length_cons]; omega)

theorem exists_minimal_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {R : Finset (Fin n)} (hRne : R.Nonempty)
    (hnf : ∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) :
    ∃ b ∈ R, ∀ a ∈ R, G.Adj a b → x b - x a < (initD n G f a b : ℤ) := by
  by_contra hno
  push Not at hno
  have hpred : ∀ b : {v // v ∈ R}, ∃ a : {v // v ∈ R},
      G.Adj a.1 b.1 ∧ x b.1 - x a.1 = (initD n G f a.1 b.1 : ℤ) := by
    intro b
    obtain ⟨a, haR, hadj, hge⟩ := hno b.1 b.2
    have hle := hx a b.1 hadj
    exact ⟨⟨a, haR⟩, hadj, by dsimp only; omega⟩
  choose pred hpred_adj hpred_eq using hpred
  obtain ⟨v0, hv0⟩ := hRne
  let seq : ℕ → {v // v ∈ R} := fun m => pred^[m] ⟨v0, hv0⟩
  have hstep : ∀ m, G.Adj (seq (m + 1)).1 (seq m).1 ∧
      x (seq m).1 - x (seq (m + 1)).1 = (initD n G f (seq (m + 1)).1 (seq m).1 : ℤ) := by
    intro m
    have heq : seq (m + 1) = pred (seq m) := Function.iterate_succ_apply' pred m ⟨v0, hv0⟩
    rw [heq]
    exact ⟨hpred_adj (seq m), hpred_eq (seq m)⟩
  have hcard : Fintype.card {v // v ∈ R} < Fintype.card (Fin (R.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (R.card + 1) => seq t.val) hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by have := Fin.val_ne_of_ne hij_ne; omega)
  let m := j.val - i.val
  have hm_pos : 0 < m := by omega
  have hsum : ∀ len : ℕ,
      ((List.range len).map (fun r => (initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 : ℤ))).sum =
      x (seq i.val).1 - x (seq (i.val + len)).1 := by
    intro len
    induction len with
    | zero => simp
    | succ len ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      have h := (hstep (i.val + len)).2
      have ha : i.val + (len + 1) = i.val + len + 1 := by omega
      rw [ha]
      omega
  have hsum_zero : ((List.range m).map (fun r => (initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 : ℤ))).sum = 0 := by
    rw [hsum m]
    have hjm : i.val + m = j.val := by omega
    rw [hjm, hij_eq]
    omega
  have hall_zero : ∀ r < m, distD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 = 0 := by
    have hnonneg : ∀ (L : List ℕ) (g : ℕ → ℕ),
        (L.map (fun r => (g r : ℤ))).sum = 0 → ∀ r ∈ L, g r = 0 := by
      intro L g
      induction L with
      | nil => simp
      | cons a rest ih =>
        intro hs r hr
        simp only [List.map_cons, List.sum_cons] at hs
        have hrest_nn : ∀ M : List ℕ, 0 ≤ (M.map (fun r => (g r : ℤ))).sum := by
          intro M; induction M with | nil => simp | cons c cs ihc => simp; omega
        have hnn := hrest_nn rest
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih (by omega) r hr
    intro r hr
    have hi0 := hnonneg (List.range m) (fun r => initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1)
      hsum_zero r (List.mem_range.mpr hr)
    have hle := distD_le_init G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1
    omega
  have hchain : ∀ len, 1 ≤ len → len ≤ m →
      distD n G f (seq (i.val + len)).1 (seq (i.val + 1)).1 = 0 := by
    intro len hge hle
    induction len with
    | zero => omega
    | succ len ih =>
      by_cases h0 : len = 0
      · subst h0; exact distD_self G f _
      · have h1 := ih (by omega) (by omega)
        have h2 := hall_zero len (by omega)
        have htri := distD_tri G f (seq (i.val + len + 1)).1 (seq (i.val + len)).1 (seq (i.val + 1)).1
        have ha : i.val + (len + 1) = i.val + len + 1 := by omega
        rw [ha]
        omega
  have hd1 : distD n G f (seq (i.val + 1)).1 (seq i.val).1 = 0 := hall_zero 0 hm_pos
  have hd2 : distD n G f (seq i.val).1 (seq (i.val + 1)).1 = 0 := by
    have h := hchain m hm_pos le_rfl
    have hjm : i.val + m = j.val := by omega
    rw [hjm, ← hij_eq] at h
    exact h
  have hne : (seq (i.val + 1)).1 ≠ (seq i.val).1 := G.ne_of_adj (hstep i.val).1
  exact hnf (seq i.val).1 (seq i.val).2 ⟨(seq (i.val + 1)).1, hne, hd2, hd1⟩

theorem exists_minimal_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {R : Finset (Fin n)} (hRne : R.Nonempty)
    (hnf : ∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) :
    ∃ a ∈ R, ∀ b ∈ R, G.Adj a b → x b - x a < (initD n G f a b : ℤ) := by
  by_contra hno
  push Not at hno
  have hsucc : ∀ a : {v // v ∈ R}, ∃ b : {v // v ∈ R},
      G.Adj a.1 b.1 ∧ x b.1 - x a.1 = (initD n G f a.1 b.1 : ℤ) := by
    intro a
    obtain ⟨b, hbR, hadj, hge⟩ := hno a.1 a.2
    have hle := hx a.1 b hadj
    exact ⟨⟨b, hbR⟩, hadj, by dsimp only; omega⟩
  choose succ hsucc_adj hsucc_eq using hsucc
  obtain ⟨v0, hv0⟩ := hRne
  let seq : ℕ → {v // v ∈ R} := fun m => succ^[m] ⟨v0, hv0⟩
  have hstep : ∀ m, G.Adj (seq m).1 (seq (m + 1)).1 ∧
      x (seq (m + 1)).1 - x (seq m).1 = (initD n G f (seq m).1 (seq (m + 1)).1 : ℤ) := by
    intro m
    have heq : seq (m + 1) = succ (seq m) := Function.iterate_succ_apply' succ m ⟨v0, hv0⟩
    rw [heq]
    exact ⟨hsucc_adj (seq m), hsucc_eq (seq m)⟩
  have hcard : Fintype.card {v // v ∈ R} < Fintype.card (Fin (R.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (R.card + 1) => seq t.val) hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by have := Fin.val_ne_of_ne hij_ne; omega)
  let m := j.val - i.val
  have hm_pos : 0 < m := by omega
  have hsum : ∀ len : ℕ,
      ((List.range len).map (fun r => (initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 : ℤ))).sum =
      x (seq (i.val + len)).1 - x (seq i.val).1 := by
    intro len
    induction len with
    | zero => simp
    | succ len ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      have h := (hstep (i.val + len)).2
      have ha : i.val + (len + 1) = i.val + len + 1 := by omega
      rw [ha]
      omega
  have hsum_zero : ((List.range m).map (fun r => (initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 : ℤ))).sum = 0 := by
    rw [hsum m]
    have hjm : i.val + m = j.val := by omega
    rw [hjm, hij_eq]
    omega
  have hall_zero : ∀ r < m, distD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 = 0 := by
    have hnonneg : ∀ (L : List ℕ) (g : ℕ → ℕ),
        (L.map (fun r => (g r : ℤ))).sum = 0 → ∀ r ∈ L, g r = 0 := by
      intro L g
      induction L with
      | nil => simp
      | cons a rest ih =>
        intro hs r hr
        simp only [List.map_cons, List.sum_cons] at hs
        have hrest_nn : ∀ M : List ℕ, 0 ≤ (M.map (fun r => (g r : ℤ))).sum := by
          intro M; induction M with | nil => simp | cons c cs ihc => simp; omega
        have hnn := hrest_nn rest
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih (by omega) r hr
    intro r hr
    have hi0 := hnonneg (List.range m) (fun r => initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1)
      hsum_zero r (List.mem_range.mpr hr)
    have hle := distD_le_init G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1
    omega
  have hchain : ∀ len, 1 ≤ len → len ≤ m →
      distD n G f (seq (i.val + 1)).1 (seq (i.val + len)).1 = 0 := by
    intro len hge hle
    induction len with
    | zero => omega
    | succ len ih =>
      by_cases h0 : len = 0
      · subst h0; exact distD_self G f _
      · have h1 := ih (by omega) (by omega)
        have h2 := hall_zero len (by omega)
        have htri := distD_tri G f (seq (i.val + 1)).1 (seq (i.val + len)).1 (seq (i.val + len + 1)).1
        have ha : i.val + (len + 1) = i.val + len + 1 := by omega
        rw [ha]
        omega
  have hd1 : distD n G f (seq i.val).1 (seq (i.val + 1)).1 = 0 := hall_zero 0 hm_pos
  have hd2 : distD n G f (seq (i.val + 1)).1 (seq i.val).1 = 0 := by
    have h := hchain m hm_pos le_rfl
    have hjm : i.val + m = j.val := by omega
    rw [hjm, ← hij_eq] at h
    exact h
  have hne : (seq (i.val + 1)).1 ≠ (seq i.val).1 := (G.ne_of_adj (hstep i.val).1).symm
  exact hnf (seq i.val).1 (seq i.val).2 ⟨(seq (i.val + 1)).1, hne, hd1, hd2⟩

theorem build_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) :
    ∀ (m : ℕ) (R : Finset (Fin n)), R.card = m →
    ∀ (x y' : Fin n → ℤ),
      (∀ v, y' v = if v ∈ R then x v + 1 else x v) →
      (∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ)) →
      (∀ a b, G.Adj a b → y' b - y' a ≤ (initD n G f a b : ℤ)) →
      (∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
      (∀ v, base v (colF f v (x v)) = true ∧ base v (colF f v (y' v)) = true) →
      ∃ seg : List (Fin n × Bool),
        seg.length = R.card ∧
        (∀ e ∈ seg, e.2 = true) ∧
        (seg.map Prod.fst).Nodup ∧
        (∀ v, v ∈ seg.map Prod.fst ↔ v ∈ R) ∧
        (∀ v, offsetL n seg seg.length v = if v ∈ R then 1 else 0) ∧
        (∀ s ≤ seg.length,
          let xv := fun v => x v + offsetL n seg s v
          (∀ v, base v (colF f v (xv v)) = true) ∧
          ∀ a b, G.Adj a b → colF f a (xv a) ≠ colF f b (xv b)) := by
  intro m
  induction m with
  | zero =>
    intro R hcard x y' hy hx _ _ hbase
    have hR : R = ∅ := Finset.card_eq_zero.mp hcard
    subst hR
    refine ⟨[], by simp, by simp, by simp, by simp, fun v => by simp [offsetL], ?_⟩
    intro s hs
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    refine ⟨fun v => by simpa [offsetL] using (hbase v).1, ?_⟩
    intro a b hadj
    simp only [offsetL_zero, add_zero]
    exact colF_ne_of_diff hf hadj (hx a b hadj) (hx b a hadj.symm)
  | succ m ih =>
    intro R hcard x y' hy hx hy_diff hnf hbase
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hbR, hbmin⟩ := exists_minimal_raise hx hRne hnf
    let x₁ : Fin n → ℤ := fun v => if v = b then x v + 1 else x v
    let R₁ : Finset (Fin n) := R.erase b
    have hcard₁ : R₁.card = m := by rw [Finset.card_erase_of_mem hbR, hcard]; omega
    have hy₁ : ∀ v, y' v = if v ∈ R₁ then x₁ v + 1 else x₁ v := by
      intro v
      rw [hy v]
      dsimp only [x₁, R₁]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · simp [hvb]
    have hx₁_diff : ∀ a c, G.Adj a c → x₁ c - x₁ a ≤ (initD n G f a c : ℤ) := by
      intro a c hadj
      dsimp only [x₁]
      by_cases hcb : c = b
      · subst hcb
        have hab : a ≠ c := G.ne_of_adj hadj
        simp only [↓reduceIte, hab]
        by_cases haR : a ∈ R
        · have hlt := hbmin a haR hadj; omega
        · have h1 := hy_diff a c hadj
          rw [hy c, hy a, if_pos hbR, if_neg haR] at h1
          exact h1
      · have h1 := hx a c hadj
        split_ifs <;> omega
    have hnf₁ : ∀ v ∈ R₁, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0 :=
      fun v hv => hnf v (Finset.mem_of_mem_erase hv)
    have hbase₁ : ∀ v, base v (colF f v (x₁ v)) = true ∧ base v (colF f v (y' v)) = true := by
      intro v
      refine ⟨?_, (hbase v).2⟩
      dsimp only [x₁]
      by_cases hvb : v = b
      · subst hvb
        have hyeq : y' v = x v + 1 := by rw [hy v, if_pos hbR]
        simp only [↓reduceIte, ← hyeq]
        exact (hbase v).2
      · simp only [hvb, ↓reduceIte]
        exact (hbase v).1
    obtain ⟨seg₁, hlen₁, htrue₁, hnd₁, hmem₁, hoff₁, hval₁⟩ :=
      ih R₁ hcard₁ x₁ y' hy₁ hx₁_diff hy_diff hnf₁ hbase₁
    refine ⟨(b, true) :: seg₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen₁, hcard₁, hcard]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact htrue₁ e he
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hbm => ?_, hnd₁⟩
      have := (hmem₁ b).mp hbm
      exact (Finset.notMem_erase b R) this
    · intro v
      simp only [List.map_cons, List.mem_cons, hmem₁]
      dsimp only [R₁]
      rw [Finset.mem_erase]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · simp [hvb]
    · intro v
      have h1 : offsetL n ((b, true) :: seg₁) ((b, true) :: seg₁).length v =
          (if b = v then (1 : ℤ) else 0) + offsetL n seg₁ seg₁.length v := by
        unfold offsetL
        simp [List.take_length]
      rw [h1, hoff₁ v]
      dsimp only [R₁]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · have hbv : b ≠ v := Ne.symm hvb
        simp [hvb, hbv]
    · intro s hs
      cases s with
      | zero =>
        simp only [offsetL_zero, add_zero]
        refine ⟨fun v => (hbase v).1, fun a c hadj => colF_ne_of_diff hf hadj (hx a c hadj) (hx c a hadj.symm)⟩
      | succ s =>
        simp only [List.length_cons] at hs
        have heq : ∀ v, x v + offsetL n ((b, true) :: seg₁) (s + 1) v = x₁ v + offsetL n seg₁ s v := by
          intro v
          have h1 : offsetL n ((b, true) :: seg₁) (s + 1) v =
              (if b = v then (1 : ℤ) else 0) + offsetL n seg₁ s v := by
            unfold offsetL
            simp [List.take_succ_cons]
          rw [h1]
          dsimp only [x₁]
          by_cases hvb : v = b
          · subst hvb; simp; omega
          · have hbv : b ≠ v := Ne.symm hvb
            simp [hvb, hbv]
        simp_rw [heq]
        exact hval₁ s (by omega)

theorem build_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) :
    ∀ (m : ℕ) (R : Finset (Fin n)), R.card = m →
    ∀ (x y' : Fin n → ℤ),
      (∀ v, y' v = if v ∈ R then x v - 1 else x v) →
      (∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ)) →
      (∀ a b, G.Adj a b → y' b - y' a ≤ (initD n G f a b : ℤ)) →
      (∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
      (∀ v, base v (colF f v (x v)) = true ∧ base v (colF f v (y' v)) = true) →
      ∃ seg : List (Fin n × Bool),
        seg.length = R.card ∧
        (∀ e ∈ seg, e.2 = false) ∧
        (seg.map Prod.fst).Nodup ∧
        (∀ v, v ∈ seg.map Prod.fst ↔ v ∈ R) ∧
        (∀ v, offsetL n seg seg.length v = if v ∈ R then -1 else 0) ∧
        (∀ s ≤ seg.length,
          let xv := fun v => x v + offsetL n seg s v
          (∀ v, base v (colF f v (xv v)) = true) ∧
          ∀ a b, G.Adj a b → colF f a (xv a) ≠ colF f b (xv b)) := by
  intro m
  induction m with
  | zero =>
    intro R hcard x y' hy hx _ _ hbase
    have hR : R = ∅ := Finset.card_eq_zero.mp hcard
    subst hR
    refine ⟨[], by simp, by simp, by simp, by simp, fun v => by simp [offsetL], ?_⟩
    intro s hs
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    refine ⟨fun v => by simpa [offsetL] using (hbase v).1, ?_⟩
    intro a b hadj
    simp only [offsetL_zero, add_zero]
    exact colF_ne_of_diff hf hadj (hx a b hadj) (hx b a hadj.symm)
  | succ m ih =>
    intro R hcard x y' hy hx hy_diff hnf hbase
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a0, ha0R, ha0min⟩ := exists_minimal_drop hx hRne hnf
    let x₁ : Fin n → ℤ := fun v => if v = a0 then x v - 1 else x v
    let R₁ : Finset (Fin n) := R.erase a0
    have hcard₁ : R₁.card = m := by rw [Finset.card_erase_of_mem ha0R, hcard]; omega
    have hy₁ : ∀ v, y' v = if v ∈ R₁ then x₁ v - 1 else x₁ v := by
      intro v
      rw [hy v]
      dsimp only [x₁, R₁]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · simp [hva]
    have hx₁_diff : ∀ a c, G.Adj a c → x₁ c - x₁ a ≤ (initD n G f a c : ℤ) := by
      intro a c hadj
      dsimp only [x₁]
      by_cases haa : a = a0
      · subst haa
        have hca : c ≠ a := (G.ne_of_adj hadj).symm
        simp only [↓reduceIte, hca]
        by_cases hcR : c ∈ R
        · have hlt := ha0min c hcR hadj; omega
        · have h1 := hy_diff a c hadj
          rw [hy c, hy a, if_pos ha0R, if_neg hcR] at h1
          exact h1
      · have h1 := hx a c hadj
        split_ifs <;> omega
    have hnf₁ : ∀ v ∈ R₁, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0 :=
      fun v hv => hnf v (Finset.mem_of_mem_erase hv)
    have hbase₁ : ∀ v, base v (colF f v (x₁ v)) = true ∧ base v (colF f v (y' v)) = true := by
      intro v
      refine ⟨?_, (hbase v).2⟩
      dsimp only [x₁]
      by_cases hva : v = a0
      · subst hva
        have hyeq : y' v = x v - 1 := by rw [hy v, if_pos ha0R]
        simp only [↓reduceIte, ← hyeq]
        exact (hbase v).2
      · simp only [hva, ↓reduceIte]
        exact (hbase v).1
    obtain ⟨seg₁, hlen₁, hfalse₁, hnd₁, hmem₁, hoff₁, hval₁⟩ :=
      ih R₁ hcard₁ x₁ y' hy₁ hx₁_diff hy_diff hnf₁ hbase₁
    refine ⟨(a0, false) :: seg₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen₁, hcard₁, hcard]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact hfalse₁ e he
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun ham => ?_, hnd₁⟩
      have := (hmem₁ a0).mp ham
      exact (Finset.notMem_erase a0 R) this
    · intro v
      simp only [List.map_cons, List.mem_cons, hmem₁]
      dsimp only [R₁]
      rw [Finset.mem_erase]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · simp [hva]
    · intro v
      have h1 : offsetL n ((a0, false) :: seg₁) ((a0, false) :: seg₁).length v =
          (if a0 = v then (-1 : ℤ) else 0) + offsetL n seg₁ seg₁.length v := by
        unfold offsetL
        simp [List.take_length]
      rw [h1, hoff₁ v]
      dsimp only [R₁]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · have hav : a0 ≠ v := Ne.symm hva
        simp [hva, hav]
    · intro s hs
      cases s with
      | zero =>
        simp only [offsetL_zero, add_zero]
        refine ⟨fun v => (hbase v).1, fun a c hadj => colF_ne_of_diff hf hadj (hx a c hadj) (hx c a hadj.symm)⟩
      | succ s =>
        simp only [List.length_cons] at hs
        have heq : ∀ v, x v + offsetL n ((a0, false) :: seg₁) (s + 1) v = x₁ v + offsetL n seg₁ s v := by
          intro v
          have h1 : offsetL n ((a0, false) :: seg₁) (s + 1) v =
              (if a0 = v then (-1 : ℤ) else 0) + offsetL n seg₁ s v := by
            unfold offsetL
            simp [List.take_succ_cons]
          rw [h1]
          dsimp only [x₁]
          by_cases hva : v = a0
          · subst hva; simp; omega
          · have hav : a0 ≠ v := Ne.symm hva
            simp [hva, hav]
        simp_rw [heq]
        exact hval₁ s (by omega)

theorem filterMap_seg_single {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) {dir : Bool} {p0 : Fin (k + 1)}
    (seg : List (Fin n × Bool))
    (hdir : ∀ e ∈ seg, e.2 = dir)
    (hnd : (seg.map Prod.fst).Nodup)
    (hports : ∀ i : Fin (k + 1), port i ∈ seg.map Prod.fst ↔ i = p0) :
    seg.filterMap (projPort port) = [(p0, dir)] := by
  have hmem : port p0 ∈ seg.map Prod.fst := (hports p0).mpr rfl
  obtain ⟨e, he_mem, he_fst⟩ := List.mem_map.mp hmem
  have he_snd : e.2 = dir := hdir e he_mem
  have he_eq : e = (port p0, dir) := Prod.ext he_fst he_snd
  subst he_eq
  obtain ⟨l₁, l₂, hseg⟩ := List.append_of_mem he_mem
  rw [hseg] at hnd hports ⊢
  rw [List.filterMap_append, List.filterMap_cons_some (projPort_port hinj p0 dir)]
  have hnone₁ : l₁.filterMap (projPort port) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rw [projPort_eq_none_iff hinj]
    intro i hi
    have hxin : port i ∈ (l₁ ++ (port p0, dir) :: l₂).map Prod.fst := by
      rw [hi]; exact List.mem_map_of_mem (List.mem_append_left _ hx)
    have hi0 : i = p0 := (hports i).mp hxin
    subst hi0
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    have := hnd.2.2 (port i) (by rw [hi]; exact List.mem_map_of_mem hx) (port i) (by simp)
    exact this rfl
  have hnone₂ : l₂.filterMap (projPort port) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rw [projPort_eq_none_iff hinj]
    intro i hi
    have hxin : port i ∈ (l₁ ++ (port p0, dir) :: l₂).map Prod.fst := by
      rw [hi]; exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hi0 : i = p0 := (hports i).mp hxin
    subst hi0
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    have hnd2 := (List.nodup_cons.mp hnd.2.1).1
    exact hnd2 (List.mem_map.mpr ⟨x, hx, hi.symm⟩)
  rw [hnone₁, hnone₂]
  simp

theorem main_proof (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (port : Fin (k + 1) → Fin n) (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
    (hconn : G.Connected) (hinj : Function.Injective port)
    (hbase0 : ∀ v, base v (f v) = true) (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    (w : List (Fin (k + 1) × Bool)) (budget : ℕ) :
    let d := distD n G f
    let frozen := fun v => ∃ z, z ≠ v ∧ d v z = 0 ∧ d z v = 0
    let ok := fun v (a : ℤ) => (frozen v → a = 0) ∧
      ∀ j : ℤ, min 0 a ≤ j → j ≤ max 0 a → base v (colF f v j) = true
    let h := offsetL (k + 1) w
    let lo := fun t v => (Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty
      (fun i => h t i - (d v (port i) : ℤ))
    let hi := fun t v => (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty
      (fun i => h t i + (d (port i) v : ℤ))
    let y := fun t v => (List.range t).foldl
      (fun a j => min (hi (j + 1) v) (max (lo (j + 1) v) a)) (0 : ℤ)
    let fit := ∀ t ≤ w.length, (∀ i j, h t j - h t i ≤ (d (port i) (port j) : ℤ)) ∧
      ∀ v, ∃ a : ℤ, lo t v ≤ a ∧ a ≤ hi t v ∧ ok v a
    let cost := ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum)).sum
    (∃ u : List (Fin n × Bool), u.length ≤ budget ∧
      u.filterMap (projPort port) = w ∧
      ∀ t ≤ u.length,
        let c := fun v => colF f v (offsetL n u t v)
        (∀ v, base v (c v) = true) ∧ ∀ v z, G.Adj v z → c v ≠ c z) ↔
      fit ∧ cost ≤ budget := by
  intro d frozen ok h lo hi y fit cost
  have hy_zero : ∀ v, y 0 v = 0 := fun v => by simp [y]
  have hy_succ : ∀ t v, y (t + 1) v = min (hi (t + 1) v) (max (lo (t + 1) v) (y t v)) := by
    intro t v
    dsimp only [y]
    rw [List.range_succ, List.foldl_append]
    simp
  constructor
  ·
    rintro ⟨u, hulen, hufm, huval⟩
    have hu_adj : ∀ t ≤ u.length, ∀ a b, G.Adj a b →
        offsetL n u t b - offsetL n u t a ≤ (initD n G f a b : ℤ) := by
      intro t ht
      induction t with
      | zero =>
        intro a b _
        simp only [offsetL_zero, sub_self, Nat.cast_nonneg]
      | succ t ih =>
        intro a b hadj
        have h1 := ih (by omega) a b hadj
        have h2 := ih (by omega) b a hadj.symm
        have hsa := offsetL_succ u (by omega : t < u.length) a
        have hsb := offsetL_succ u (by omega : t < u.length) b
        have hab : a ≠ b := G.ne_of_adj hadj
        have hs1 : offsetL n u (t + 1) b - offsetL n u (t + 1) a ≤
            offsetL n u t b - offsetL n u t a + 1 := by
          rw [hsa, hsb]
          by_cases hta : (u[t]).1 = a
          · have htb : (u[t]).1 ≠ b := by rw [hta]; exact hab
            simp only [hta, htb, ↓reduceIte]; split_ifs <;> omega
          · simp only [hta, ↓reduceIte]; split_ifs <;> omega
        have hs2 : offsetL n u t b - offsetL n u t a ≤
            offsetL n u (t + 1) b - offsetL n u (t + 1) a + 1 := by
          rw [hsa, hsb]
          by_cases hta : (u[t]).1 = a
          · have htb : (u[t]).1 ≠ b := by rw [hta]; exact hab
            simp only [hta, htb, ↓reduceIte]; split_ifs <;> omega
          · simp only [hta, ↓reduceIte]; split_ifs <;> omega
        have hne := (huval (t + 1) ht).2 a b hadj
        exact (diff_step_of_colF_ne hf hadj h1 h2 hs1 hs2 hne).1
    have hu_dist : ∀ t ≤ u.length, ∀ a b, offsetL n u t b - offsetL n u t a ≤ (d a b : ℤ) :=
      fun t ht => diff_le_dist_of_adj hconn (hu_adj t ht)
    have hu_frozen : ∀ v, frozen v → ∀ t ≤ u.length, offsetL n u t v = 0 := by
      intro v ⟨z, hzv, hdvz, hdzv⟩ t ht
      induction t with
      | zero => exact offsetL_zero n u v
      | succ t ih =>
        have h0 := ih (by omega)
        have h1 := hu_dist t (by omega) v z
        have h2 := hu_dist t (by omega) z v
        have h3 := hu_dist (t + 1) ht v z
        have h4 := hu_dist (t + 1) ht z v
        have hsv := offsetL_succ u (by omega : t < u.length) v
        have hsz := offsetL_succ u (by omega : t < u.length) z
        by_cases htv : (u[t]).1 = v
        · have htz : (u[t]).1 ≠ z := by rw [htv]; exact hzv.symm
          simp only [htv, htz, ↓reduceIte] at hsv hsz
          split_ifs at hsv <;> omega
        · simp only [htv, ↓reduceIte, add_zero] at hsv
          omega
    have hu_ok : ∀ t ≤ u.length, ∀ v, ok v (offsetL n u t v) := by
      intro t ht v
      refine ⟨fun hfr => hu_frozen v hfr t ht, ?_⟩
      intro j hj1 hj2
      obtain ⟨s, hst, hsval⟩ := offsetL_ivt u v t ht j hj1 hj2
      rw [← hsval]
      exact (huval s (by omega)).1 v
    obtain ⟨τ, hτ0, hτmono, hτlen, hτtake⟩ := exists_take_filterMap (projPort port) u
    rw [hufm] at hτmono hτlen hτtake
    let z : ℕ → Fin n → ℤ := fun t v => offsetL n u (τ t) v
    have hτle : ∀ t ≤ w.length, τ t ≤ u.length := by
      intro t ht
      have hmono_le : ∀ a b, a ≤ b → b ≤ w.length → τ a ≤ τ b := by
        intro a b hab hb
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          exact le_rfl
        | succ b ih =>
          by_cases heq : a = b + 1
          · subst heq; exact le_rfl
          · exact le_trans (ih (by omega) (by omega)) (hτmono b (by omega))
      exact le_trans (hmono_le t w.length ht le_rfl) hτlen
    have hz_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), z t (port i) = h t i := by
      intro t ht i
      dsimp only [z, h, offsetL]
      rw [← offsetL_filterMap_port hinj (u.take (τ t)) i, hτtake t ht]
    have hz_lo : ∀ t ≤ w.length, ∀ v, lo t v ≤ z t v := by
      intro t ht v
      apply Finset.sup'_le
      intro i _
      have h1 := hu_dist (τ t) (hτle t ht) v (port i)
      rw [← hz_port t ht i]
      dsimp only [z]
      omega
    have hz_hi : ∀ t ≤ w.length, ∀ v, z t v ≤ hi t v := by
      intro t ht v
      apply Finset.le_inf'
      intro i _
      have h1 := hu_dist (τ t) (hτle t ht) (port i) v
      rw [← hz_port t ht i]
      dsimp only [z]
      omega
    have hfit : fit := by
      intro t ht
      refine ⟨?_, ?_⟩
      · intro i j
        rw [← hz_port t ht i, ← hz_port t ht j]
        exact hu_dist (τ t) (hτle t ht) (port i) (port j)
      · intro v
        exact ⟨z t v, hz_lo t ht v, hz_hi t ht v, hu_ok (τ t) (hτle t ht) v⟩
    refine ⟨hfit, ?_⟩

    have hpot : ∀ T ≤ w.length,
        ((List.range T).map (fun t =>
          ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum)).sum +
        ((List.finRange n).map (fun v => (y T v - z T v).natAbs)).sum ≤
        τ T := by
      intro T hT
      induction T with
      | zero =>
        have hz0 : ∀ v, y 0 v - z 0 v = 0 := fun v => by simp [y, z, hτ0, offsetL]
        have hzero : ((List.finRange n).map (fun v => (y 0 v - z 0 v).natAbs)).sum = 0 := by
          have : ∀ L : List (Fin n), (L.map (fun v => (y 0 v - z 0 v).natAbs)).sum = 0 := by
            intro L; induction L with | nil => simp | cons a as iha => simp [hz0 a, iha]
          exact this _
        simp [hzero]
      | succ T ih =>
        have hih := ih (by omega)
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        have hstep_v : ∀ v : Fin n,
            (y (T + 1) v - y T v).natAbs + (y (T + 1) v - z (T + 1) v).natAbs ≤
            (y T v - z T v).natAbs + (z (T + 1) v - z T v).natAbs := by
          intro v
          have hlo := hz_lo (T + 1) hT v
          have hhi := hz_hi (T + 1) hT v
          rw [hy_succ T v]
          omega
        have hsum_v :
            ((List.finRange n).map (fun v => (y (T + 1) v - y T v).natAbs)).sum +
            ((List.finRange n).map (fun v => (y (T + 1) v - z (T + 1) v).natAbs)).sum ≤
            ((List.finRange n).map (fun v => (y T v - z T v).natAbs)).sum +
            ((List.finRange n).map (fun v => (z (T + 1) v - z T v).natAbs)).sum := by
          have hgen : ∀ (M : List (Fin n)) (a b c e : Fin n → ℕ),
              (∀ v, a v + b v ≤ c v + e v) →
              (M.map a).sum + (M.map b).sum ≤ (M.map c).sum + (M.map e).sum := by
            intro M a b c e hle
            induction M with
            | nil => simp
            | cons v vs ihv =>
              simp only [List.map_cons, List.sum_cons]
              have := hle v
              omega
          exact hgen _ _ _ _ _ hstep_v
        have hz_diff :
            ((List.finRange n).map (fun v => (z (T + 1) v - z T v).natAbs)).sum ≤ τ (T + 1) - τ T := by
          have hmonoT := hτmono T (by omega)
          let L := (u.drop (τ T)).take (τ (T + 1) - τ T)
          have hsub : ∀ v, z (T + 1) v - z T v = offsetL n L L.length v := fun v =>
            offsetL_sub u hmonoT v
          simp_rw [hsub]
          have hle1 := sum_finRange_natAbs_le_length L
          have hle2 : L.length ≤ τ (T + 1) - τ T := List.length_take_le _ _
          omega
        have hmonoT := hτmono T (by omega)
        omega
    have hfin := hpot w.length le_rfl
    omega
  ·
    rintro ⟨hfit, hcost⟩
    have hlo_le_hi : ∀ t ≤ w.length, ∀ v, lo t v ≤ hi t v := by
      intro t ht v
      obtain ⟨a, h1, h2, _⟩ := (hfit t ht).2 v
      omega
    have hlo_le_y_le_hi : ∀ t ≤ w.length, ∀ v, lo t v ≤ y t v ∧ y t v ≤ hi t v := by
      intro t ht v
      cases t with
      | zero =>
        rw [hy_zero]
        refine ⟨?_, ?_⟩
        · apply Finset.sup'_le; intro i _
          simp only [h, offsetL_zero, zero_sub]
          omega
        · apply Finset.le_inf'; intro i _
          simp only [h, offsetL_zero, zero_add]
          omega
      | succ t =>
        rw [hy_succ]
        have hlh := hlo_le_hi (t + 1) ht v
        omega
    have hlo_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), lo t (port i) = h t i := by
      intro t ht i
      apply le_antisymm
      · apply Finset.sup'_le; intro j _
        have h1 := (hfit t ht).1 i j
        omega
      · have h1 := Finset.le_sup' (fun j => h t j - (d (port i) (port j) : ℤ)) (Finset.mem_univ i)
        have h0 : d (port i) (port i) = 0 := distD_self G f (port i)
        change h t i - (d (port i) (port i) : ℤ) ≤ lo t (port i) at h1
        omega
    have hhi_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), hi t (port i) = h t i := by
      intro t ht i
      apply le_antisymm
      · have h1 := Finset.inf'_le (fun j => h t j + (d (port j) (port i) : ℤ)) (Finset.mem_univ i)
        have h0 : d (port i) (port i) = 0 := distD_self G f (port i)
        change hi t (port i) ≤ h t i + (d (port i) (port i) : ℤ) at h1
        omega
      · apply Finset.le_inf'; intro j _
        have h1 := (hfit t ht).1 j i
        omega
    have hy_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), y t (port i) = h t i := by
      intro t ht i
      have ⟨h1, h2⟩ := hlo_le_y_le_hi t ht (port i)
      rw [hlo_port t ht i] at h1
      rw [hhi_port t ht i] at h2
      omega
    have hlo_diff : ∀ t a b, lo t b - lo t a ≤ (d a b : ℤ) := by
      intro t a b
      have hle : lo t b ≤ lo t a + (d a b : ℤ) := by
        apply Finset.sup'_le; intro i _
        have h1 : h t i - (d a (port i) : ℤ) ≤ lo t a :=
          Finset.le_sup' (fun j => h t j - (d a (port j) : ℤ)) (Finset.mem_univ i)
        have htri : d a (port i) ≤ d a b + d b (port i) := distD_tri G f a b (port i)
        omega
      omega
    have hhi_diff : ∀ t a b, hi t b - hi t a ≤ (d a b : ℤ) := by
      intro t a b
      have hle : hi t b - (d a b : ℤ) ≤ hi t a := by
        apply Finset.le_inf'; intro i _
        have h1 : hi t b ≤ h t i + (d (port i) b : ℤ) :=
          Finset.inf'_le (fun j => h t j + (d (port j) b : ℤ)) (Finset.mem_univ i)
        have htri : d (port i) b ≤ d (port i) a + d a b := distD_tri G f (port i) a b
        omega
      omega
    have hy_diff : ∀ t a b, y t b - y t a ≤ (d a b : ℤ) := by
      intro t
      induction t with
      | zero => intro a b; simp [hy_zero]
      | succ t ih =>
        intro a b
        rw [hy_succ, hy_succ]
        have h1 := ih a b
        have h2 := hlo_diff (t + 1) a b
        have h3 := hhi_diff (t + 1) a b
        omega
    have hy_adj : ∀ t a b, G.Adj a b → y t b - y t a ≤ (initD n G f a b : ℤ) := by
      intro t a b _
      have h1 := hy_diff t a b
      have h2 : d a b ≤ initD n G f a b := distD_le_init G f a b
      omega
    have hy_ok : ∀ t ≤ w.length, ∀ v, ok v (y t v) := by
      intro t ht v
      induction t with
      | zero =>
        rw [hy_zero]
        refine ⟨fun _ => rfl, fun j h1 h2 => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        rw [colF_zero]
        exact hbase0 v
      | succ t ih =>
        have hih := ih (by omega)
        obtain ⟨a, h1, h2, ha_ok⟩ := (hfit (t + 1) ht).2 v
        rw [hy_succ]
        have hbetw1 : min (y t v) a ≤ min (hi (t + 1) v) (max (lo (t + 1) v) (y t v)) := by omega
        have hbetw2 : min (hi (t + 1) v) (max (lo (t + 1) v) (y t v)) ≤ max (y t v) a := by omega
        refine ⟨fun hfr => ?_, fun j hj1 hj2 => ?_⟩
        · have hy0 := hih.1 hfr
          have ha0 := ha_ok.1 hfr
          omega
        · by_cases hcase : min 0 (y t v) ≤ j ∧ j ≤ max 0 (y t v)
          · exact hih.2 j hcase.1 hcase.2
          · exact ha_ok.2 j (by omega) (by omega)
    have hbuild : ∀ T ≤ w.length,
        ∃ u : List (Fin n × Bool),
          u.length = ((List.range T).map (fun t =>
            ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum)).sum ∧
          u.filterMap (projPort port) = w.take T ∧
          (∀ v, offsetL n u u.length v = y T v) ∧
          ∀ s ≤ u.length,
            let c := fun v => colF f v (offsetL n u s v)
            (∀ v, base v (c v) = true) ∧ ∀ a b, G.Adj a b → c a ≠ c b := by
      intro T hT
      induction T with
      | zero =>
        refine ⟨[], by simp, by simp, fun v => by simp [offsetL, hy_zero], ?_⟩
        intro s hs
        have hs0 : s = 0 := by simpa using hs
        subst hs0
        refine ⟨fun v => by simp [offsetL, colF_zero, hbase0], ?_⟩
        intro a b hadj
        simp only [offsetL_zero, colF_zero]
        exact hf a b hadj
      | succ T ih =>
        obtain ⟨u₁, hlen₁, hfm₁, hoff₁, hval₁⟩ := ih (by omega)
        have hTlt : T < w.length := by omega
        let p0 := (w[T]).1
        let dir := (w[T]).2
        have hh_step : ∀ i : Fin (k + 1),
            h (T + 1) i = h T i + if p0 = i then (if dir then (1 : ℤ) else -1) else 0 :=
          fun i => offsetL_succ w hTlt i
        have hbase_step : ∀ v, base v (colF f v (y T v)) = true ∧ base v (colF f v (y (T + 1) v)) = true := by
          intro v
          exact ⟨(hy_ok T (by omega) v).2 (y T v) (by omega) (by omega),
                 (hy_ok (T + 1) hT v).2 (y (T + 1) v) (by omega) (by omega)⟩
        let R : Finset (Fin n) := Finset.univ.filter (fun v => y (T + 1) v ≠ y T v)
        have hR_nf : ∀ v ∈ R, ¬ frozen v := by
          intro v hv hfr
          have hne : y (T + 1) v ≠ y T v := (Finset.mem_filter.mp hv).2
          have h1 := (hy_ok T (by omega) v).1 hfr
          have h2 := (hy_ok (T + 1) hT v).1 hfr
          omega
        have hR_ports : ∀ i : Fin (k + 1), port i ∈ R ↔ i = p0 := by
          intro i
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hy_port (T + 1) hT i, hy_port T (by omega) i, hh_step i]
          by_cases hip : i = p0
          · subst hip; simp; cases dir <;> omega
          · have hpi : p0 ≠ i := Ne.symm hip
            simp [hip, hpi]
        have hseg_exists : ∃ seg : List (Fin n × Bool),
            seg.length = ((List.finRange n).map (fun v => (y (T + 1) v - y T v).natAbs)).sum ∧
            seg.filterMap (projPort port) = [w[T]] ∧
            (∀ v, y T v + offsetL n seg seg.length v = y (T + 1) v) ∧
            ∀ s ≤ seg.length,
              let xv := fun v => y T v + offsetL n seg s v
              (∀ v, base v (colF f v (xv v)) = true) ∧
              ∀ a b, G.Adj a b → colF f a (xv a) ≠ colF f b (xv b) := by
          cases hdir : dir with
          | true =>
            have hlo_step : ∀ v, lo T v ≤ lo (T + 1) v ∧ lo (T + 1) v ≤ lo T v + 1 := by
              intro v
              refine ⟨?_, ?_⟩
              · apply Finset.sup'_le; intro i _
                have h1 : h (T + 1) i - (d v (port i) : ℤ) ≤ lo (T + 1) v :=
                  Finset.le_sup' (fun j => h (T + 1) j - (d v (port j) : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
              · apply Finset.sup'_le; intro i _
                have h1 : h T i - (d v (port i) : ℤ) ≤ lo T v :=
                  Finset.le_sup' (fun j => h T j - (d v (port j) : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
            have hhi_step : ∀ v, hi T v ≤ hi (T + 1) v ∧ hi (T + 1) v ≤ hi T v + 1 := by
              intro v
              refine ⟨?_, ?_⟩
              · apply Finset.le_inf'; intro i _
                have h1 : hi T v ≤ h T i + (d (port i) v : ℤ) :=
                  Finset.inf'_le (fun j => h T j + (d (port j) v : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
              · have hsub : hi (T + 1) v - 1 ≤ hi T v := by
                  apply Finset.le_inf'; intro i _
                  have h1 : hi (T + 1) v ≤ h (T + 1) i + (d (port i) v : ℤ) :=
                    Finset.inf'_le (fun j => h (T + 1) j + (d (port j) v : ℤ)) (Finset.mem_univ i)
                  have h2 := hh_step i
                  simp only [hdir, ↓reduceIte] at h2
                  split_ifs at h2 <;> omega
                omega
            have hy_step : ∀ v, y (T + 1) v = if v ∈ R then y T v + 1 else y T v := by
              intro v
              have ⟨h1, h2⟩ := hlo_le_y_le_hi T (by omega) v
              have hlh := hlo_le_hi (T + 1) hT v
              have ⟨hlo1, hlo2⟩ := hlo_step v
              have ⟨hhi1, hhi2⟩ := hhi_step v
              have hys := hy_succ T v
              simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs <;> omega
            obtain ⟨seg, hslen, hst, hsnd, hsmem, hsoff, hsval⟩ :=
              build_raise hf R.card R rfl (y T) (y (T + 1)) hy_step (hy_adj T) (hy_adj (T + 1)) hR_nf hbase_step
            have hsum_card : ((List.finRange n).map (fun v => (y (T + 1) v - y T v).natAbs)).sum = R.card := by
              have h1 : ∀ v, (y (T + 1) v - y T v).natAbs = if v ∈ R then 1 else 0 := by
                intro v; rw [hy_step v]; split_ifs <;> omega
              simp_rw [h1]
              have hgen : ∀ (M : List (Fin n)), M.Nodup →
                  (M.map (fun v => if v ∈ R then (1 : ℕ) else 0)).sum = (M.toFinset ∩ R).card := by
                intro M hnd
                induction M with
                | nil => simp
                | cons a rest ih =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, List.sum_cons, ih hnd.2, List.toFinset_cons]
                  by_cases haR : a ∈ R
                  · have hnot : a ∉ rest.toFinset ∩ R := by simp [hnd.1]
                    have hins : insert a rest.toFinset ∩ R = insert a (rest.toFinset ∩ R) := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hxR⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨hx, hxR⟩
                      · rintro (rfl | ⟨hx, hxR⟩)
                        · exact ⟨Or.inl rfl, haR⟩
                        · exact ⟨Or.inr hx, hxR⟩
                    rw [if_pos haR, hins, Finset.card_insert_of_notMem hnot]
                    omega
                  · have hno : insert a rest.toFinset ∩ R = rest.toFinset ∩ R := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hxR⟩
                        · exact (haR hxR).elim
                        · exact ⟨hx, hxR⟩
                      · rintro ⟨hx, hxR⟩; exact ⟨Or.inr hx, hxR⟩
                    rw [if_neg haR, hno]
                    omega
              rw [hgen (List.finRange n) (List.nodup_finRange n)]
              congr 1; ext v; simp [List.mem_finRange]
            refine ⟨seg, by rw [hslen, hsum_card], ?_, ?_, hsval⟩
            · have hfm := filterMap_seg_single hinj seg hst hsnd (fun i => by rw [hsmem, hR_ports])
              rw [hfm]
              congr 1
              exact Prod.ext rfl hdir.symm
            · intro v; rw [hsoff v, hy_step v]; split_ifs <;> omega
          | false =>
            have hlo_step : ∀ v, lo T v - 1 ≤ lo (T + 1) v ∧ lo (T + 1) v ≤ lo T v := by
              intro v
              refine ⟨?_, ?_⟩
              · have hadd : lo T v ≤ lo (T + 1) v + 1 := by
                  apply Finset.sup'_le; intro i _
                  have h1 : h (T + 1) i - (d v (port i) : ℤ) ≤ lo (T + 1) v :=
                    Finset.le_sup' (fun j => h (T + 1) j - (d v (port j) : ℤ)) (Finset.mem_univ i)
                  have h2 := hh_step i
                  simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2
                  split_ifs at h2 <;> omega
                omega
              · apply Finset.sup'_le; intro i _
                have h1 : h T i - (d v (port i) : ℤ) ≤ lo T v :=
                  Finset.le_sup' (fun j => h T j - (d v (port j) : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
            have hhi_step : ∀ v, hi T v - 1 ≤ hi (T + 1) v ∧ hi (T + 1) v ≤ hi T v := by
              intro v
              refine ⟨?_, ?_⟩
              · apply Finset.le_inf'; intro i _
                have h1 : hi T v ≤ h T i + (d (port i) v : ℤ) :=
                  Finset.inf'_le (fun j => h T j + (d (port j) v : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
              · apply Finset.le_inf'; intro i _
                have h1 : hi (T + 1) v ≤ h (T + 1) i + (d (port i) v : ℤ) :=
                  Finset.inf'_le (fun j => h (T + 1) j + (d (port j) v : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
            have hy_step : ∀ v, y (T + 1) v = if v ∈ R then y T v - 1 else y T v := by
              intro v
              have ⟨h1, h2⟩ := hlo_le_y_le_hi T (by omega) v
              have hlh := hlo_le_hi (T + 1) hT v
              have ⟨hlo1, hlo2⟩ := hlo_step v
              have ⟨hhi1, hhi2⟩ := hhi_step v
              have hys := hy_succ T v
              simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs <;> omega
            obtain ⟨seg, hslen, hsf, hsnd, hsmem, hsoff, hsval⟩ :=
              build_drop hf R.card R rfl (y T) (y (T + 1)) hy_step (hy_adj T) (hy_adj (T + 1)) hR_nf hbase_step
            have hsum_card : ((List.finRange n).map (fun v => (y (T + 1) v - y T v).natAbs)).sum = R.card := by
              have h1 : ∀ v, (y (T + 1) v - y T v).natAbs = if v ∈ R then 1 else 0 := by
                intro v; rw [hy_step v]; split_ifs <;> omega
              simp_rw [h1]
              have hgen : ∀ (M : List (Fin n)), M.Nodup →
                  (M.map (fun v => if v ∈ R then (1 : ℕ) else 0)).sum = (M.toFinset ∩ R).card := by
                intro M hnd
                induction M with
                | nil => simp
                | cons a rest ih =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, List.sum_cons, ih hnd.2, List.toFinset_cons]
                  by_cases haR : a ∈ R
                  · have hnot : a ∉ rest.toFinset ∩ R := by simp [hnd.1]
                    have hins : insert a rest.toFinset ∩ R = insert a (rest.toFinset ∩ R) := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hxR⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨hx, hxR⟩
                      · rintro (rfl | ⟨hx, hxR⟩)
                        · exact ⟨Or.inl rfl, haR⟩
                        · exact ⟨Or.inr hx, hxR⟩
                    rw [if_pos haR, hins, Finset.card_insert_of_notMem hnot]
                    omega
                  · have hno : insert a rest.toFinset ∩ R = rest.toFinset ∩ R := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hxR⟩
                        · exact (haR hxR).elim
                        · exact ⟨hx, hxR⟩
                      · rintro ⟨hx, hxR⟩; exact ⟨Or.inr hx, hxR⟩
                    rw [if_neg haR, hno]
                    omega
              rw [hgen (List.finRange n) (List.nodup_finRange n)]
              congr 1; ext v; simp [List.mem_finRange]
            refine ⟨seg, by rw [hslen, hsum_card], ?_, ?_, hsval⟩
            · have hfm := filterMap_seg_single hinj seg hsf hsnd (fun i => by rw [hsmem, hR_ports])
              rw [hfm]
              congr 1
              exact Prod.ext rfl hdir.symm
            · intro v; rw [hsoff v, hy_step v]; split_ifs <;> omega
        obtain ⟨seg, hslen, hsfm, hsoff, hsval⟩ := hseg_exists
        refine ⟨u₁ ++ seg, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, hlen₁, hslen, List.range_succ, List.map_append, List.sum_append]
          simp
        · rw [List.filterMap_append, hfm₁, hsfm, List.take_succ_eq_append_getElem hTlt]
        · intro v
          rw [List.length_append, offsetL_append_right, hoff₁ v, hsoff v]
        · intro s hs
          rw [List.length_append] at hs
          by_cases hs1 : s ≤ u₁.length
          · have heq : ∀ v, offsetL n (u₁ ++ seg) s v = offsetL n u₁ s v :=
              fun v => offsetL_append_left u₁ seg hs1 v
            simp_rw [heq]
            exact hval₁ s hs1
          · let s' := s - u₁.length
            have hs_eq : s = u₁.length + s' := by omega
            have heq : ∀ v, offsetL n (u₁ ++ seg) s v = y T v + offsetL n seg s' v := by
              intro v
              rw [hs_eq, offsetL_append_right, hoff₁ v]
            simp_rw [heq]
            exact hsval s' (by omega)
    obtain ⟨u, hulen, hufm, _, huval⟩ := hbuild w.length le_rfl
    rw [List.take_length] at hufm
    exact ⟨u, by omega, hufm, huval⟩

def heightColor {n : ℕ} (H : Fin n → ℤ) (v : Fin n) : Fin 3 :=
  ⟨((H v) % 3).toNat, by omega⟩

theorem edgeInitHeight {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H : Fin n → ℤ} (hH : ∀ v z, G.Adj v z → |H v - H z| = 1)
    {a b : Fin n} (he : G.Adj a b) :
    2 * (initD n G (heightColor H) a b : ℤ) = 1 + H a - H b := by
  have h := hH a b he
  rw [abs_eq (by omega)] at h
  have hn := G.ne_of_adj he
  simp only [initD, hn, he, ↓reduceIte]
  split <;> rename_i hh <;> change _ at hh
  all_goals dsimp [heightColor] at hh
  all_goals rcases h with h | h <;> omega

theorem heightDiffWalk {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hH : ∀ v z, G.Adj v z → |H v - H z| = 1) {a b : Fin n}
    (p : G.Walk a b) : H a - H b ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w he p ih =>
    have h := hH u v he
    have := le_abs_self (H u - H v)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem heightDistance {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (cg : G.Connected) {H : Fin n → ℤ} (hH : ∀ v z, G.Adj v z → |H v - H z| = 1)
    (a b : Fin n) :
    2 * (distD n G (heightColor H) a b : ℤ) = (G.dist a b : ℤ) + H a - H b := by
  let f := heightColor H
  have hinit : ∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * (initD n G f i j : ℤ) := by
    intro i j
    by_cases hij : i = j
    · subst j; simp [initD]
    by_cases he : G.Adj i j
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr he]
      exact le_of_eq (edgeInitHeight hH he).symm
    obtain ⟨p, hp, hl⟩ := cg.exists_path_of_dist i j
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
    have hsign := heightDiffWalk hH p
    simp only [initD, hij, he, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    omega
  have hfold : ∀ (L : List (Fin n)) (D : Fin n → Fin n → ℕ),
      (∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * (D i j : ℤ)) →
      ∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * ((L.foldl fwStep D) i j : ℤ) := by
    intro L
    induction L with
    | nil => intro D h; exact h
    | cons t r ih =>
      intro D h
      apply ih
      intro i j
      have h1 := h i j
      have h2 := h i t
      have h3 := h t j
      have ht : G.dist i j ≤ G.dist i t + G.dist t j := cg.dist_triangle
      simp only [fwStep]
      omega
  have lower := hfold (List.finRange n) (initD n G f) hinit a b
  have hw : ∀ {i j} (p : G.Walk i j), 2 * (distD n G f i j : ℤ) ≤ (p.length : ℤ) + H i - H j := by
    intro i j p
    induction p with
    | nil => simp [distD_self]
    | @cons x y z he rest ih =>
      have htri := distD_tri G f x y z
      have hnear := distD_le_init G f x y
      have heq : 2 * (initD n G f x y : ℤ) = 1 + H x - H y := edgeInitHeight hH he
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  obtain ⟨pp, hlen⟩ := cg.exists_walk_length_eq_dist a b
  have upper := hw pp
  rw [hlen] at upper
  change (G.dist a b : ℤ) + H a - H b ≤ 2 * (distD n G f a b : ℤ) at lower
  exact le_antisymm upper lower
def legal {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (u : List (Fin n × Bool)) : Prop :=
  ∀ j ≤ u.length, ∀ v z, G.Adj v z →
    (H v + 2 * offsetL n u j v) % 3 ≠ (H z + 2 * offsetL n u j z) % 3

def checkpoint {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (H : Fin n → ℤ)
    (s t : Fin (k+1) → ℤ) (B : ℕ) : Prop :=
  ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal G H u ∧
    ∃ j ≤ u.length, ∀ i, s i ≤ offsetL n u j (p i) ∧ offsetL n u u.length (p i) ≤ -(t i)

def trace {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (H : Fin n → ℤ)
    (w : List (Fin (k+1) × Bool)) (B : ℕ) : Prop :=
  ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal G H u ∧ u.filterMap (projPort p) = w

theorem checkpoint_of_trace {k n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    {p₁ : Fin (k+1) → Fin n₁} {p₂ : Fin (k+1) → Fin n₂}
    (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    {H₁ : Fin n₁ → ℤ} {H₂ : Fin n₂ → ℤ}
    (htr : ∀ w B, trace G₁ p₁ H₁ w B → trace G₂ p₂ H₂ w B)
    (s t : Fin (k+1) → ℤ) (B : ℕ) :
    checkpoint G₁ p₁ H₁ s t B → checkpoint G₂ p₂ H₂ s t B := by
  rintro ⟨u, huB, huL, j, hj, hs⟩
  let w := u.filterMap (projPort p₁)
  let v := (u.take j).filterMap (projPort p₁)
  let rest := (u.drop j).filterMap (projPort p₁)
  have hwr : w = v ++ rest := by
    dsimp [w, v, rest]
    rw [← List.filterMap_append, List.take_append_drop]
  obtain ⟨z, hzB, hzL, hzw⟩ := htr w B ⟨u, huB, huL, rfl⟩
  obtain ⟨τ, _, _, _, hτ⟩ := exists_take_filterMap (projPort p₂) z
  have hvt : v.length ≤ (z.filterMap (projPort p₂)).length := by
    rw [hzw, hwr, List.length_append]
    omega
  have hτv := hτ v.length hvt
  rw [hzw, hwr, List.take_left] at hτv
  let j' := min (τ v.length) z.length
  have htake : z.take j' = z.take (τ v.length) := by
    dsimp [j']
    by_cases h : τ v.length ≤ z.length
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
  refine ⟨z, hzB, hzL, j', Nat.min_le_right _ _, ?_⟩
  intro i
  have h1 := offsetL_filterMap_port hp₁ (u.take j) i
  have h2 := offsetL_filterMap_port hp₂ (z.take j') i
  rw [htake, hτv] at h2
  have he : offsetL n₂ z j' (p₂ i) = offsetL n₁ u j (p₁ i) := by
    dsimp [offsetL]
    rw [htake]
    exact h2.symm.trans h1
  have f1 := offsetL_filterMap_port hp₁ u i
  have f2 := offsetL_filterMap_port hp₂ z i
  rw [hzw] at f2
  have hend : offsetL n₂ z z.length (p₂ i) = offsetL n₁ u u.length (p₁ i) := by
    simp only [offsetL, List.take_length]
    exact f2.symm.trans f1
  rw [he, hend]
  exact hs i

end King633

namespace King633

abbrev Sig (k : ℕ) := (Fin (k+1) → ℕ) × (Fin (k+1) → ℕ)

noncomputable def label {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n)
    (H : Fin n → ℤ) (v : Fin n) : Sig k :=
  (fun i => (((G.dist (p i) v : ℤ) + H v - H (p i)) / 2).toNat,
   fun i => (((G.dist (p i) v : ℤ) - H v + H (p i)) / 2).toNat)

theorem label_eq_dir {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (p : Fin (k+1) → Fin n) (cg : G.Connected) {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (v : Fin n) (i : Fin (k+1)) :
    (label G p H v).1 i = distD n G (heightColor H) v (p i) ∧
    (label G p H v).2 i = distD n G (heightColor H) (p i) v := by
  have hl := heightDistance cg hH v (p i)
  have hr := heightDistance cg hH (p i) v
  rw [(G.dist_comm : G.dist v (p i) = G.dist (p i) v)] at hl
  dsimp [label]
  constructor <;> omega

theorem directed_zero {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (cg : G.Connected) {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    {u v : Fin n}
    (h : distD n G (heightColor H) u v = 0) (h' : distD n G (heightColor H) v u = 0) : u=v := by
  have h1 := heightDistance cg hH u v
  have h2 := heightDistance cg hH v u
  rw [(G.dist_comm : G.dist v u = G.dist u v)] at h2
  exact cg.dist_eq_zero_iff.mp (by omega)

theorem label_zero {n k : ℕ} {G : SimpleGraph (Fin n)}
    (cg : G.Connected) {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (p : Fin (k+1) → Fin n) (v : Fin n) (i : Fin (k+1)) :
    ((label G p H v).1 i = 0 ∧ (label G p H v).2 i = 0) ↔ v = p i := by
  classical
  rcases label_eq_dir p cg hH v i with ⟨h,h'⟩
  rw [h,h']
  constructor
  · exact fun ⟨a,b⟩ => directed_zero cg hH a b
  · rintro rfl
    simp [distD_self]

def lowW {k : ℕ} (w : List (Fin (k+1) × Bool)) (t : ℕ) (sig : Sig k) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => offsetL (k+1) w t i - (sig.1 i : ℤ))
def highW {k : ℕ} (w : List (Fin (k+1) × Bool)) (t : ℕ) (sig : Sig k) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => offsetL (k+1) w t i + (sig.2 i : ℤ))
def stateW {k : ℕ} (w : List (Fin (k+1) × Bool)) (t : ℕ) (sig : Sig k) : ℤ :=
  (List.range t).foldl (fun a j => min (highW w (j+1) sig) (max (lowW w (j+1) sig) a)) 0
def stepW {k : ℕ} (w : List (Fin (k+1) × Bool)) (t : ℕ) (sig : Sig k) : ℕ :=
  (stateW w (t+1) sig - stateW w t sig).natAbs

noncomputable def fitW {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n)
    (H : Fin n → ℤ) (w : List (Fin (k+1) × Bool)) : Prop :=
  ∀ t ≤ w.length, ∀ i j,
    offsetL (k+1) w t j - offsetL (k+1) w t i ≤ ((label G p H (p i)).1 j : ℤ)
noncomputable def costW {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n)
    (H : Fin n → ℤ) (w : List (Fin (k+1) × Bool)) : ℕ :=
  ((List.range w.length).map (fun t =>
    ((List.finRange n).map (fun v => stepW w t (label G p H v))).sum)).sum

theorem trace_shape {k n : ℕ} {G : SimpleGraph (Fin n)} (p : Fin (k+1) → Fin n)
    (cg : G.Connected) (hp : Function.Injective p) {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (w : List (Fin (k+1) × Bool)) (B : ℕ) :
    trace G p H w B ↔ fitW G p H w ∧ costW G p H w ≤ B := by
  classical
  let f := heightColor H
  let d := distD n G f
  have hpi (v : Fin n) (i : Fin (k+1)) :
      (label G p H v).1 i = d v (p i) ∧ (label G p H v).2 i = d (p i) v := label_eq_dir p cg hH v i
  have hf : ∀ u v, G.Adj u v → f u ≠ f v := by
    intro u v he h
    have hr := congrArg Fin.val h
    change (H u % 3).toNat = (H v % 3).toNat at hr
    have ha := hH u v he
    rw [abs_eq (by omega)] at ha
    rcases ha with h|h <;> omega
  have hcol (v z : Fin n) (a b : ℤ) :
      colF f v a ≠ colF f z b ↔ (H v + 2*a)%3 ≠ (H z + 2*b)%3 := by
    apply not_congr
    rw [Fin.ext_iff]
    change ((((H v % 3).toNat : ℤ) + 2*a)%3).toNat % 3 =
      ((((H z % 3).toNat : ℤ) + 2*b)%3).toNat % 3 ↔ _
    omega
  have htrace : trace G p H w B ↔ ∃ u : List (Fin n × Bool), u.length ≤ B ∧
      u.filterMap (projPort p) = w ∧
      ∀ t ≤ u.length, (∀ _ : Fin n, true = true) ∧
      ∀ v z, G.Adj v z → colF f v (offsetL n u t v) ≠ colF f z (offsetL n u t z) := by
    constructor
    · rintro ⟨u,hu,hl,hm⟩
      exact ⟨u,hu,hm,fun t ht => ⟨fun _ => rfl,fun v z he => (hcol ..).2 (hl t ht v z he)⟩⟩
    · rintro ⟨u,hu,hm,hl⟩
      exact ⟨u,hu,fun t ht v z he => (hcol ..).1 ((hl t ht).2 v z he),hm⟩
  apply htrace.trans
  apply (main_proof n k G p f (fun _ _ => true) cg hp (fun _ => rfl) hf w B).trans
  dsimp only
  let X : Fin n → Sig k := label G p H
  have hlabel (v : Fin n) : X v = (fun i => d v (p i), fun i => d (p i) v) :=
    Prod.ext (funext fun i => (hpi v i).1) (funext fun i => (hpi v i).2)
  let lb := fun t v => lowW w t (X v)
  let ub := fun t v => highW w t (X v)
  have hlo (t v) : lb t v = Finset.univ.sup' Finset.univ_nonempty
      (fun i => offsetL (k+1) w t i - (d v (p i) : ℤ)) := by simp [lb,lowW,hlabel]
  have hhi (t v) : ub t v = Finset.univ.inf' Finset.univ_nonempty
      (fun i => offsetL (k+1) w t i + (d (p i) v : ℤ)) := by simp [ub,highW,hlabel]
  let S : Fin n → Sig k := fun v => (fun i => d v (p i), fun i => d (p i) v)
  have hXS : X = S := funext hlabel
  have hc : ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => stepW w t (S v))).sum)).sum = costW G p H w := by
    change _ = ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => stepW w t (X v))).sum)).sum
    rw [hXS]
  apply and_congr _ (by rw [← hc]; rfl)
  constructor
  · intro h t ht i j
    rw [(hpi (p i) j).1]
    exact (h t ht).1 i j
  · intro h t ht
    have hport (i j : Fin (k+1)) :
        offsetL (k+1) w t j - offsetL (k+1) w t i ≤ (d (p i) (p j) : ℤ) := by
      rw [← (hpi (p i) j).1]
      exact h t ht i j
    refine ⟨hport, ?_⟩
    intro v
    refine ⟨lb t v, (hlo t v).ge, ?_, ?_, fun _ _ _ => rfl⟩
    · rw [hlo]
      apply Finset.sup'_le
      intro i _
      apply Finset.le_inf'
      intro j _
      change offsetL (k+1) w t i - (d v (p i) : ℤ) ≤ offsetL (k+1) w t j + (d (p j) v : ℤ)
      have hpij := hport j i
      have hTriangle : d (p j) (p i) ≤ d (p j) v + d v (p i) := distD_tri G f _ _ _
      omega
    · rintro ⟨z,hz,ha,hb⟩
      exact (hz (directed_zero cg hH hb ha)).elim

end King633

namespace King633
theorem trace_eq_of_labels {k n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (p₁ : Fin (k+1) → Fin n₁) (p₂ : Fin (k+1) → Fin n₂)
    (cg₁ : G₁.Connected) (cg₂ : G₂.Connected)
    (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    {H₁ : Fin n₁ → ℤ} {H₂ : Fin n₂ → ℤ}
    (hu₁ : ∀ u v, G₁.Adj u v → |H₁ u - H₁ v| = 1)
    (hu₂ : ∀ u v, G₂.Adj u v → |H₂ u - H₂ v| = 1)
    (e : Fin n₁ ≃ Fin n₂) (he : ∀ v, label G₂ p₂ H₂ (e v) = label G₁ p₁ H₁ v)
    (w : List (Fin (k+1) × Bool)) (B : ℕ) :
    trace G₁ p₁ H₁ w B ↔ trace G₂ p₂ H₂ w B := by
  classical
  have hport (i : Fin (k+1)) : e (p₁ i) = p₂ i := by
    apply (label_zero cg₂ hu₂ p₂ _ i).1
    rw [he]
    exact (label_zero cg₁ hu₁ p₁ _ i).2 rfl
  have hrow (i : Fin (k+1)) : label G₂ p₂ H₂ (p₂ i) = label G₁ p₁ H₁ (p₁ i) := by
    rw [← hport i, he]
  have hcost (t : ℕ) :
      ((List.finRange n₁).map (fun v => stepW w t (label G₁ p₁ H₁ v))).sum =
      ((List.finRange n₂).map (fun v => stepW w t (label G₂ p₂ H₂ v))).sum := by
    simp only [← List.ofFn_eq_map, List.sum_ofFn]
    calc
      _ = ∑ v : Fin n₁, stepW w t (label G₂ p₂ H₂ (e v)) := by simp_rw [he]
      _ = _ := e.sum_comp (fun v : Fin n₂ => stepW w t (label G₂ p₂ H₂ v))
  rw [trace_shape p₁ cg₁ hp₁ hu₁, trace_shape p₂ cg₂ hp₂ hu₂]
  simp only [fitW, hrow, costW, hcost]

end King633

namespace PositiveHeight

def proper {V : Type} (E : V → V → Prop) (A : V → Int) : Prop :=
  ∀ v w, E v w → |A v - A w| = 1

def count {V : Type} [Fintype V] (A B : V → Int) : Nat :=
  ∑ v, ((B v-A v)/2).toNat

theorem reach {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (esymm : ∀ v w, E v w → E w v) (B : V → Int) (pB : proper E B)
    (A : V → Int) (pA : proper E A) (hab : ∀ v, A v ≤ B v)
    (hp : ∀ v, A v % 2 = B v % 2) :
    ∃ f : Nat → V → Int, f 0 = A ∧ f (count A B) = B ∧
      (∀ j, proper E (f j) ∧ ∀ v, A v ≤ f j v ∧ f j v ≤ B v) ∧
      ∀ j < count A B, ∃ v, f (j+1) v = f j v + 2 ∧ ∀ w, w ≠ v → f (j+1) w = f j w := by
  classical
  generalize hn : count A B = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases eq : A = B
    · subst A
      have hn0 : n = 0 := by simpa [count] using hn.symm
      subst n
      exact ⟨fun _ => B,rfl,rfl,fun _ => ⟨pB,fun _ => ⟨le_rfl,le_rfl⟩⟩,by omega⟩
    · let S := Finset.univ.filter fun v => A v < B v
      have hS : S.Nonempty := by
        by_contra hnS
        apply eq
        funext v
        have := hab v
        have h := fun (hh : A v < B v) =>
          hnS ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ v,hh⟩⟩
        exact le_antisymm (hab v) (le_of_not_gt h)
      obtain ⟨v,hv,hmin⟩ := S.exists_min_image A hS
      have hstrict := (Finset.mem_filter.mp hv).2
      have hgap : A v + 2 ≤ B v := by have := hp v; omega
      have hnbr (z : V) (hz : E v z) : A z = A v+1 := by
        have h₁ := pA v z hz
        have h₂ := pB v z hz
        by_contra bad
        have az : A z = A v-1 := by rw [abs_eq (by decide : (0:Int) ≤ 1)] at h₁; omega
        have bz : A z < B z := by rw [abs_eq (by decide : (0:Int) ≤ 1)] at h₂; omega
        have hminz := hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ z,bz⟩)
        omega
      let A' := Function.update A v (A v+2)
      have ne' (z : V) (hz : z ≠ v) : A' z = A z := Function.update_of_ne hz ..
      have ev : A' v = A v+2 := Function.update_self ..
      have proper' : proper E A' := by
        intro x y e
        by_cases xv : x = v
        · subst x
          have h := hnbr y e
          by_cases yv : y = v
          · subst y; omega
          rw [ev,ne' y yv,h,abs_of_nonneg (by omega)]; omega
        · by_cases yv : y = v
          · subst y
            have h := hnbr x (esymm x v e)
            rw [ev,ne' x xv,h,abs_of_nonpos (by omega)]; omega
          · rw [ne' x xv,ne' y yv]; exact pA x y e
      have between : ∀ z, A z ≤ A' z ∧ A' z ≤ B z := by
        intro z; by_cases zv : z = v
        · subst z; rw [ev]; omega
        · rw [ne' z zv]; exact ⟨le_rfl,hab z⟩
      have hp' : ∀ z, A' z % 2 = B z % 2 := by
        intro z; by_cases zv : z = v
        · subst z; rw [ev]; have := hp v; omega
        · rw [ne' z zv]; exact hp z
      have hcnt : count A' B + 1 = count A B := by
        unfold count
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
            ← Finset.sum_erase_add _ (fun z => ((B z-A z)/2).toNat) (Finset.mem_univ v)]
        have heq : ∀ z ∈ Finset.univ.erase v, ((B z-A' z)/2).toNat = ((B z-A z)/2).toNat := by
          intro z hz; rw [ne' z (Finset.mem_erase.mp hz).1]
        rw [Finset.sum_congr rfl heq,ev]; omega
      obtain ⟨g,hg0,hgB,hgood,hstep⟩ := ih (count A' B) (by omega) A'
        proper' (fun z => (between z).2) hp' rfl
      refine ⟨fun j => Nat.casesOn j A g,rfl,?_,?_,?_⟩
      · have he : n = count A' B + 1 := by omega
        rw [he]; exact hgB
      · intro j; cases j with
        | zero => exact ⟨pA,fun z => ⟨le_rfl,hab z⟩⟩
        | succ j => exact ⟨(hgood j).1,fun z => ⟨(between z).1.trans ((hgood j).2 z).1,((hgood j).2 z).2⟩⟩
      · intro j hj; cases j with
        | zero => exact ⟨v,by change g 0 v = A v + 2; rw [hg0]; exact ev,
                           fun z hz => by change g 0 z = A z; rw [hg0]; exact ne' z hz⟩
        | succ j => exact hstep j (by omega)

end PositiveHeight
namespace King633

theorem wordOfPath {n N : Nat} (G : SimpleGraph (Fin n)) (A B : Fin n → Int)
    (f : Nat → Fin n → Int) (d : Bool) (f0 : f 0=A) (fN : f N=B)
    (hp : ∀ j ≤ N, PositiveHeight.proper G.Adj (f j))
    (hs : ∀ j < N, ∃ v, f (j+1) v = f j v + (if d then 2 else -2) ∧
      ∀ z, z≠v → f (j+1) z=f j z) :
    ∃ w : List (Fin n × Bool), w.length=N ∧ legal G A w ∧
      ∀ v, A v+2*offsetL n w w.length v=B v := by
  classical
  let who (j : Fin N) := (hs j j.isLt).choose
  let w : List (Fin n × Bool) := List.ofFn (fun j : Fin N => (who j,d))
  have hw : w.length=N := by simp [w]
  have states (j : Nat) (hj : j ≤ N) (v : Fin n) :
      A v+2*offsetL n w j v=f j v := by
    induction j with
    | zero => simp [offsetL_zero,f0]
    | succ j ih =>
      have hlt : j<N := by omega
      let q : Fin N := ⟨j,hlt⟩
      have hspec : f (j+1) (who q) = f j (who q) + (if d then 2 else -2) ∧
          ∀ z, z ≠ who q → f (j+1) z=f j z := (hs j hlt).choose_spec
      have hg : w[j]'(by omega)=(who q,d) := by simp [w,q]
      have hs' := offsetL_succ w (by omega : j<w.length) v
      rw [hg] at hs'
      have hi := ih (by omega)
      by_cases hx : who q=v
      · have he := hspec.1
        rw [hx] at he
        simp only [hx,ite_true] at hs'
        cases d <;> simp at he hs' <;> omega
      · have he := hspec.2 v (Ne.symm hx)
        simp only [hx,ite_false,add_zero] at hs'
        omega
  refine ⟨w,hw,?_,?_⟩
  · intro j hj x y edge
    rw [states j (by omega),states j (by omega)]
    have h := (abs_eq (by decide : 0≤(1:Int))).mp (hp j (by omega) x y edge)
    omega
  · intro v; rw [hw,states N le_rfl v,fN]

theorem unitRunUp {n : Nat} (G : SimpleGraph (Fin n)) (A B : Fin n → Int)
    (pa : PositiveHeight.proper G.Adj A) (pb : PositiveHeight.proper G.Adj B)
    (le : ∀ v, A v ≤ B v) (par : ∀ v, A v%2=B v%2) :
    ∃ w : List (Fin n × Bool), w.length=PositiveHeight.count A B ∧ legal G A w ∧
      ∀ v, A v+2*offsetL n w w.length v=B v := by
  obtain ⟨f,h0,hN,hg,hs⟩ := PositiveHeight.reach G.Adj (fun _ _ h => h.symm) B pb A pa le par
  exact wordOfPath G A B f true h0 hN (fun j _ => (hg j).1) hs

theorem legalHeights {n} {G : SimpleGraph (Fin n)} {H : Fin n → Int}
    (hH : ∀ x y, G.Adj x y → |H x-H y| = 1) {w : List (Fin n × Bool)}
    (leg : legal G H w) {j} (hj : j ≤ w.length) :
    ∀ x y, G.Adj x y → |(H x+2*offsetL n w j x) - (H y+2*offsetL n w j y)| = 1 := by
  induction j with
  | zero => simpa [offsetL] using hH
  | succ j ih =>
    intro x y e
    have old := (abs_eq (by decide : (0:Int) ≤ 1)).mp (ih (by omega) x y e)
    have newH := leg (j+1) hj x y e
    have sx := offsetL_succ w (by omega : j < w.length) x
    have sy := offsetL_succ w (by omega : j < w.length) y
    have xy := G.ne_of_adj e
    apply (abs_eq (by decide : (0:Int) ≤ 1)).mpr
    by_cases ax : w[j].1 = x
    · have ay : w[j].1 ≠ y := fun eq => xy (ax.symm.trans eq)
      simp only [ax, ay, ite_true, ite_false] at sx sy
      cases hh : w[j].2 <;> simp_all only [hh,Bool.false_eq_true,ite_false,ite_true] <;> omega
    · by_cases ay : w[j].1 = y
      · simp only [ax, ay, ite_true, ite_false] at sx sy
        cases hh : w[j].2 <;> simp_all only [hh,Bool.false_eq_true,ite_false,ite_true] <;> omega
      · simp only [ax,ay,ite_false] at sx sy
        omega

private theorem distBound {n} {G : SimpleGraph (Fin n)} (cg : G.Connected) {F : Fin n → Int}
    (h : ∀ x y, G.Adj x y → |F x - F y| = 1) (u v : Fin n) :
    F u - F v ≤ (G.dist u v : Int) := by
  obtain ⟨w,hw⟩ := cg.exists_walk_length_eq_dist u v
  simpa only [hw] using heightDiffWalk h w

theorem physicalDisplacement {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (H : Fin n → Int) (hH : ∀ x y, G.Adj x y → |H x-H y|=1) {w : List (Fin n × Bool)}
    (leg : legal G H w) {j} (hj : j ≤ w.length) (u v : Fin n) :
    offsetL n w j v - offsetL n w j u ≤ (distD n G (heightColor H) u v : Int) := by
  have h := distBound cg (F := fun x => H x+2*offsetL n w j x) (legalHeights hH leg hj) v u
  have hD := heightDistance cg hH u v
  rw [SimpleGraph.dist_comm] at h
  omega

end King633

namespace K642

theorem geoRow {n : ℕ} {G : SimpleGraph (Fin (n+1))} (cg : G.Connected)
    {H : Fin (n+1) → ℤ} (hu : ∀ x y, G.Adj x y → |H x-H y|=1) (o x : Fin (n+1)) :
    G.dist o x < n+1 ∧ (H x-H o ≤ (G.dist o x : ℤ)) ∧
      (H o-H x ≤ (G.dist o x : ℤ)) ∧
      ((G.dist o x : ℤ)+H x-H o)%2=0 := by
  classical
  obtain ⟨w,hw,he⟩ := cg.exists_path_of_dist o x
  have len := hw.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support,Fintype.card_fin] at len
  have hl := King633.heightDiffWalk hu w
  have hr := King633.heightDiffWalk hu w.reverse
  rw [SimpleGraph.Walk.length_reverse] at hr
  have par := King633.heightDistance cg hu x o
  rw [(G.dist_comm : G.dist x o = G.dist o x)] at par
  omega

theorem geoStep {n : ℕ} {G : SimpleGraph (Fin (n+1))} (cg : G.Connected)
    {H : Fin (n+1) → ℤ} (hu : ∀ x y, G.Adj x y → |H x-H y|=1) (o x y : Fin (n+1))
    (hxy : G.Adj x y) :
    G.dist o x + 1 = G.dist o y ∨ G.dist o y + 1 = G.dist o x := by
  have tx : G.dist o y ≤ G.dist o x + G.dist x y := cg.dist_triangle
  have ty : G.dist o x ≤ G.dist o y + G.dist y x := cg.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy] at tx
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm] at ty
  have px := (geoRow cg hu o x).2.2.2
  have py := (geoRow cg hu o y).2.2.2
  have un := (abs_eq (by decide : (0:ℤ)≤1)).mp (hu x y hxy)
  omega

def entry (N : ℕ) (d : ℕ) (h a : ℤ) : ℕ := N-(((d:ℤ)+h-a)/2).toNat

theorem cheaper {n : Nat} {G F : SimpleGraph (Fin (n+1))} (cg : G.Connected)
    {H : Fin (n+1) → ℤ} (hu : ∀ x y, G.Adj x y → |H x-H y|=1) (sub : F ≤ G)
    (o v : Fin (n+1)) (ne : v ≠ o) (bad : ∀ z, F.Adj v z → G.dist o z + 1 ≠ G.dist o v) :
    ∃ w : List (Fin (n+1) × Bool),
      w.length < ∑ x : Fin (n+1), entry (n+1) (G.dist o x) (H x) (H o) ∧
      King633.legal F H w ∧ ((n+1:Nat):Int) ≤ King633.offsetL (n+1) w w.length o := by
  classical
  let d := G.dist o
  let C (x : Fin (n+1)) : Int := H o + 2*(n+1 : Nat) - (d x : Int) - (if x=v then 2 else 0)
  have row (x : Fin (n+1)) := geoRow cg hu o x
  have bound (x : Fin (n+1)) : H x ≤ C x := by
    obtain ⟨hl,hu,_,_⟩ := row x
    dsimp [C,d]
    split <;> omega
  have parity (x : Fin (n+1)) : H x % 2 = C x % 2 := by
    have h := (row x).2.2.2
    dsimp [C,d]
    split <;> omega
  have proper : PositiveHeight.proper F.Adj C := by
    intro x y adj
    have step := geoStep cg hu o x y (sub adj)
    have xy := F.ne_of_adj adj
    apply (abs_eq (by decide : (0:Int)≤1)).mpr
    by_cases hx : x=v
    · subst x
      have hy : y≠v := Ne.symm xy
      have dir := bad y adj
      simp only [C,d,if_pos rfl,if_neg hy]
      omega
    · by_cases hy : y=v
      · subst y
        have dir := bad x adj.symm
        simp only [C,d,if_pos rfl,if_neg hx]
        omega
      · simp only [C,d,if_neg hx,if_neg hy]
        omega
  obtain ⟨w,hlen,legal,ending⟩ := King633.unitRunUp F H C (fun x y e => hu x y (sub e)) proper bound parity
  refine ⟨w,?_,legal,?_⟩
  · rw [hlen]
    unfold PositiveHeight.count
    apply Finset.sum_lt_sum
    · intro x hx
      obtain ⟨hl,hlow,hhigh,hpar⟩ := row x
      dsimp [entry,C,d]
      split <;> omega
    · refine ⟨v,Finset.mem_univ v,?_⟩
      obtain ⟨hl,hlow,hhigh,hpar⟩ := row v
      simp only [entry,C,d,ite_true,eq_self]
      omega
  · have h := ending o
    simp [C,d,Ne.symm ne] at h
    omega

theorem descent_of_quiet {n k : Nat} {G F : SimpleGraph (Fin (n+1))} (p : Fin (k+1) → Fin (n+1))
    {H : Fin (n+1) → ℤ} (cg : G.Connected) (hu : ∀ x y, G.Adj x y → |H x-H y|=1) (sub : F ≤ G)
    (hq : ∀ i, ¬ ∃ w : List (Fin (n+1) × Bool),
      w.length < ∑ x : Fin (n+1), entry (n+1) (G.dist (p i) x) (H x) (H (p i)) ∧
      King633.legal F H w ∧ ((n+1:Nat):Int) ≤ King633.offsetL (n+1) w w.length (p i)) :
    ∀ (i : Fin (k+1)) (v : Fin (n+1)), v ≠ p i → ∃ z, F.Adj v z ∧ G.dist (p i) z+1=G.dist (p i) v := by
  classical
  intro i v hne
  by_contra h
  apply hq i
  apply cheaper cg hu sub _ _ hne
  intro z edge eq
  exact h ⟨z,edge,eq⟩
end K642


namespace K642
open King633

theorem trace_of_desc {n k : Nat} {G F : SimpleGraph (Fin (n+1))}
    {p : Fin (k+1) → Fin (n+1)} {H : Fin (n+1) → Int} (cg : G.Connected)
    (hp : Function.Injective p) (hH : ∀ v z, G.Adj v z → |H v-H z|=1)
    (hFG : F ≤ G)
    (hd : ∀ i v, v ≠ p i → ∃ z, F.Adj v z ∧ G.dist (p i) z + 1 = G.dist (p i) v) :
    ∀ w B, trace G p H w B ↔ trace F p H w B := by
  classical
  have walks (i : Fin (k+1)) (v : Fin (n+1)) :
      ∃ w : F.Walk v (p i), w.length = G.dist (p i) v := by
    generalize he : G.dist (p i) v = m
    induction m using Nat.strong_induction_on generalizing v with
    | ind m ih =>
      by_cases hv : v = p i
      · subst v
        exact ⟨.nil, by simpa using he⟩
      · obtain ⟨z, hz, hh⟩ := hd i v hv
        have hlt : G.dist (p i) z < m := by omega
        obtain ⟨w, hw⟩ := ih _ hlt z rfl
        exact ⟨.cons hz w, by simp [hw]; omega⟩
  have cf : F.Connected := F.connected_iff_exists_forall_reachable.mpr
    ⟨p 0,fun v => (walks 0 v).choose.reachable.symm⟩
  have same (i : Fin (k+1)) (v : Fin (n+1)) : F.dist (p i) v = G.dist (p i) v := by
    obtain ⟨w,hw⟩ := walks i v
    have h1 := F.dist_le w
    rw [hw, F.dist_comm] at h1
    exact le_antisymm h1 ((cf.preconnected (p i) v).dist_anti hFG)
  apply trace_eq_of_labels p p cg cf hp hp hH (fun v z e => hH v z (hFG e)) (Equiv.refl _)
  intro v
  simp [label,same]

theorem Gquiet {n k : Nat} {G : SimpleGraph (Fin (n+1))}
    {p : Fin (k+1) → Fin (n+1)} {H : Fin (n+1) → Int} (cg : G.Connected)
    (hH : ∀ v z, G.Adj v z → |H v-H z|=1) :
    ∀ i : Fin (k+1), ¬ ∃ u : List (Fin (n+1) × Bool),
      u.length < ∑ v, (n+1 - (label G p H v).1 i) ∧
      legal G H u ∧ ((n+1 : Nat) : Int) ≤ offsetL (n+1) u u.length (p i) := by
  classical
  rintro i ⟨u,hl,hu,hoff⟩
  have bounds (v : Fin (n+1)) : n+1 - (label G p H v).1 i ≤
      (offsetL (n+1) u u.length v).natAbs := by
    have h := physicalDisplacement cg H hH hu le_rfl v (p i)
    have he := (label_eq_dir p cg hH v i).1
    rw [←he] at h
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => bounds v)
  have bound {m} (u : List (Fin m × Bool)) : (∑ v : Fin m, (offsetL m u u.length v).natAbs) ≤ u.length := by
    simpa [← List.ofFn_id, List.map_ofFn, List.sum_ofFn] using sum_finRange_natAbs_le_length u
  have hsum : (∑ v : Fin (n+1), (offsetL (n+1) u u.length v).natAbs) ≤ u.length := by
    exact bound u
  omega

theorem quiet_of_trace {n k : Nat} {G F : SimpleGraph (Fin (n+1))}
    {p : Fin (k+1) → Fin (n+1)} {H : Fin (n+1) → Int} (cg : G.Connected)
    (hp : Function.Injective p) (hH : ∀ v z, G.Adj v z → |H v-H z|=1)
    (ht : ∀ w B, trace G p H w B ↔ trace F p H w B) :
    ∀ i : Fin (k+1), ¬ ∃ u : List (Fin (n+1) × Bool),
      u.length < ∑ v, (n+1 - (label G p H v).1 i) ∧
      legal F H u ∧ ((n+1 : Nat) : Int) ≤ offsetL (n+1) u u.length (p i) := by
  rintro i ⟨u,hl,hu,hoff⟩
  obtain ⟨z,hzB,hzL,hzW⟩ := (ht (u.filterMap (projPort p)) u.length).mpr ⟨u,le_rfl,hu,rfl⟩
  have sz := offsetL_filterMap_port hp z i
  have su := offsetL_filterMap_port hp u i
  rw [hzW] at sz
  have hz : offsetL (n+1) z z.length (p i) = offsetL (n+1) u u.length (p i) := by
    simpa only [offsetL,List.take_length] using sz.symm.trans su
  exact Gquiet cg hH i ⟨z,lt_of_le_of_lt hzB hl,hzL,hz.symm ▸ hoff⟩
end K642


-- The diameter-four clause graph follows King-ty, L-pcx-644, PR 66480.
namespace K644G
noncomputable section
open scoped Classical

def rel {Y X : Type} (S : Y → Finset X) : Y ⊕ X → Y ⊕ X → Prop
  | .inl y, .inr x => x ∈ S y
  | .inr x, .inl y => x ∈ S y
  | _, _ => False

def graph {V Y X : Type} (e : V ≃ Y ⊕ X) (S : Y → Finset X) : SimpleGraph V where
  Adj u v := rel S (e u) (e v)
  symm := ⟨by intro u v; cases e u <;> cases e v <;> simp [rel]⟩
  loopless := ⟨by intro u; cases e u <;> simp [rel]⟩

def row {Y X : Type} (S : Y → Finset X) (r : Y) : Y ⊕ X → Nat
  | .inl y => if y = r then 0 else if (S r ∩ S y).Nonempty then 2 else 4
  | .inr x => if x ∈ S r then 1 else 3

theorem row_step {Y X : Type} (S : Y → Finset X) (r : Y) (u v : Y ⊕ X)
    (h : rel S u v) : row S r u + 1 = row S r v ∨ row S r v + 1 = row S r u := by
  have lr (y : Y) (x : X) (ha : x ∈ S y) :
      row S r (.inl y) + 1 = row S r (.inr x) ∨ row S r (.inr x) + 1 = row S r (.inl y) := by
    by_cases hy : y = r
    · subst y
      simp [row,ha]
    · by_cases hx : x ∈ S r
      · have hh : (S r ∩ S y).Nonempty := ⟨x,Finset.mem_inter.mpr ⟨hx,ha⟩⟩
        simp [row,hy,hx,hh]
      · by_cases hh : (S r ∩ S y).Nonempty <;> simp [row,hy,hx,hh]
  rcases u with y|x <;> rcases v with y'|x'
  · exact False.elim h
  · exact lr y x' h
  · exact (lr y' x h).symm
  · exact False.elim h

def alive {Y X : Type} (S : Y → Finset X) : Y ⊕ X → Prop
  | .inl y => (S y).Nonempty
  | .inr _ => True

theorem pred_exists {Y X : Type} [Fintype X] (S : Y → Finset X) (hub r : Y)
    (hh : S hub = Finset.univ) (hr : (S r).Nonempty) (v : Y ⊕ X) (ha : alive S v)
    (hne : v ≠ .inl r) :
    ∃ w, alive S w ∧ rel S w v ∧ row S r w + 1 = row S r v := by
  rcases v with y|x
  · have hn : y ≠ r := fun eq => hne (congrArg Sum.inl eq)
    by_cases hi : (S r ∩ S y).Nonempty
    · obtain ⟨x,hx⟩ := hi
      obtain ⟨hxr,hxy⟩ := Finset.mem_inter.mp hx
      exact ⟨.inr x,True.intro,hxy,by simp only [row,if_neg hn,if_pos (show (S r ∩ S y).Nonempty from ⟨x,hx⟩),if_pos hxr]⟩
    · obtain ⟨x,hx⟩ := ha
      have hx' : x ∉ S r := fun h => hi ⟨x,Finset.mem_inter.mpr ⟨h,hx⟩⟩
      exact ⟨.inr x,True.intro,hx,by simp [row,hn,hi,hx']⟩
  · by_cases hx : x ∈ S r
    · exact ⟨.inl r,hr,hx,by simp [row,hx]⟩
    · have hn : hub ≠ r := by
        rintro rfl
        simp [hh] at hx
      have hi : (S r ∩ S hub).Nonempty := by simpa [hh] using hr
      exact ⟨.inl hub,show (S hub).Nonempty from ⟨x,by simp [hh]⟩,by simp [rel,hh],by simp [row,hn,hi,hx]⟩

theorem row_walk {V Y X : Type} (e : V ≃ Y ⊕ X) (S : Y → Finset X) (r : Y)
    {u v : V} (p : (graph e S).Walk u v) :
    row S r (e v) ≤ row S r (e u) + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hp := row_step S r _ _ h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem row_path {V Y X : Type} [Fintype X] (e : V ≃ Y ⊕ X)
    (S : Y → Finset X) (hub r : Y) (hh : S hub = Finset.univ) (hr : (S r).Nonempty)
    (q : Nat) (v : Y ⊕ X) (hv : alive S v) (hq : row S r v = q) :
    ∃ p : (graph e S).Walk (e.symm v) (e.symm (.inl r)), p.length = q := by
  induction q generalizing v with
  | zero =>
    have he : v = .inl r := by
      rcases v with y|x
      · by_contra hn
        have hy : y ≠ r := fun z => hn (congrArg Sum.inl z)
        simp [row,hy] at hq
        split at hq <;> omega
      · simp [row] at hq
        split at hq <;> omega
    subst v
    exact ⟨.nil,rfl⟩
  | succ q ih =>
    have he : v ≠ .inl r := by rintro rfl; simp [row] at hq
    obtain ⟨w,hw,ha,hd⟩ := pred_exists S hub r hh hr v hv he
    obtain ⟨p,hp⟩ := ih w hw (by omega)
    have hadj : (graph e S).Adj (e.symm w) (e.symm v) := by
      change rel S (e (e.symm w)) (e (e.symm v))
      simpa only [Equiv.apply_symm_apply] using ha
    exact ⟨.cons hadj.symm p,by simp [hp]⟩
theorem distance {V Y X : Type} [Fintype X] (e : V ≃ Y ⊕ X)
    (S : Y → Finset X) (hub r : Y) (hh : S hub = Finset.univ) (hr : (S r).Nonempty)
    (v : Y ⊕ X) (hv : alive S v) :
    (graph e S).Reachable (e.symm (.inl r)) (e.symm v) ∧
    (graph e S).dist (e.symm (.inl r)) (e.symm v) = row S r v := by
  obtain ⟨w,hw⟩ := row_path e S hub r hh hr _ v hv rfl
  have hrch := w.reverse.reachable
  refine ⟨hrch,le_antisymm ?_ ?_⟩
  · have hh' := SimpleGraph.dist_le w.reverse
    simpa [hw] using hh'
  · obtain ⟨z,hz⟩ := hrch.exists_walk_length_eq_dist
    have h := row_walk e S r z
    simpa [row,hz] using h

end
end K644G
namespace K644G
noncomputable section
open scoped Classical
variable {V P X : Type} [Fintype X] [Nonempty X]
abbrev U (P X : Type) := (P ⊕ Bool) ⊕ X
def port (e : V ≃ U P X) (i : P) : V := e.symm (.inl (.inl i))
def tap (e : V ≃ U P X) : V := e.symm (.inl (.inr true))
def sw (e : V ≃ U P X) (j : X) : V := e.symm (.inr j)
def sets (C : P → Finset X) (K : Finset X) : P ⊕ Bool → Finset X
  | .inl i => C i
  | .inr false => Finset.univ
  | .inr true => K
def net (e : V ≃ U P X) (C : P → Finset X) (K : Finset X) := graph e (sets C K)
def ht (e : V ≃ U P X) (v : V) : Int := (e v).elim (fun _=>0) (fun _=>1)

theorem height (e : V ≃ U P X) (C : P → Finset X) (K : Finset X) (u v : V)
    (h : (net e C K).Adj u v) : |ht e u - ht e v|=1 := by
  change rel (sets C K) (e u) (e v) at h
  unfold ht
  cases hu : e u <;> cases hv : e v <;> simp_all [rel]

theorem cut_eq (e : V ≃ U P X) (C : P → Finset X) (K : Finset X) :
    (net e C Finset.univ).deleteEdges {a | ∃ j : X, j ∉ K ∧ a=Sym2.mk (tap e) (sw e j)} =
    net e C K := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj]
  change (rel (sets C Finset.univ) (e u) (e v) ∧ ¬ ∃ j : X, j ∉ K ∧
    Sym2.mk u v=Sym2.mk (tap e) (sw e j)) ↔ rel (sets C K) (e u) (e v)
  have he (a b : V) : a=b ↔ e a=e b := e.injective.eq_iff.symm
  simp only [Sym2.eq_iff,he u,he v,tap,sw,Equiv.apply_symm_apply]
  rcases e u with (i|b)|j <;> rcases e v with (i'|b')|j'
  all_goals try cases b
  all_goals try cases b'
  all_goals simp [rel,sets]

theorem full_alive (C : P → Finset X) (hC : ∀ i,(C i).Nonempty) (w : U P X) :
    alive (sets C Finset.univ) w := by
  rcases w with (i|b)|j
  · exact hC i
  · cases b <;> exact Finset.univ_nonempty
  · trivial

theorem hub_dist (e : V ≃ U P X) (C : P → Finset X) (hC : ∀ i,(C i).Nonempty) (v : V) :
    (net e C Finset.univ).Reachable (e.symm (.inl (.inr false))) v ∧
    (net e C Finset.univ).dist (e.symm (.inl (.inr false))) v ≤ 2 := by
  obtain ⟨w,rfl⟩ := e.symm.surjective v
  obtain ⟨hr,hd⟩ := distance e (sets C Finset.univ) (.inr false) (.inr false) rfl
    Finset.univ_nonempty w (full_alive C hC w)
  refine ⟨hr,?_⟩
  change (graph e (sets C Finset.univ)).dist _ _ ≤ 2
  rw [hd]
  rcases w with (i|b)|j
  · simp [row,sets,hC]
  · cases b <;> simp [row,sets]
  · simp [row,sets]

theorem connected_full (e : V ≃ U P X) (C : P → Finset X) (hC : ∀ i,(C i).Nonempty) [Nonempty V] :
    (net e C Finset.univ).Connected :=
  ⟨fun u v => (hub_dist e C hC u).1.symm.trans (hub_dist e C hC v).1⟩

theorem diam_full (e : V ≃ U P X) (C : P → Finset X) (hC : ∀ i,(C i).Nonempty)
    (u v : V) : (net e C Finset.univ).dist u v ≤ 4 := by
  have a := hub_dist e C hC u
  have b := hub_dist e C hC v
  have t := b.1.dist_triangle_right u
  have a' := a.2
  rw [SimpleGraph.dist_comm] at a'
  omega

theorem other_dist (e : V ≃ U P X) (C : P → Finset X) (hC : ∀ i,(C i).Nonempty)
    (K : Finset X) (i : P) (v : V) (ne : v ≠ tap e) :
    (net e C K).Reachable (port e i) v ∧
    (net e C K).dist (port e i) v = (net e C Finset.univ).dist (port e i) v := by
  obtain ⟨w,rfl⟩ := e.symm.surjective v
  have val : alive (sets C K) w ∧
      row (sets C K) (.inl i) w = row (sets C Finset.univ) (.inl i) w := by
    rcases w with (j|b)|j
    · exact ⟨hC j,rfl⟩
    · cases b
      · exact ⟨Finset.univ_nonempty,rfl⟩
      · exact False.elim (ne rfl)
    · exact ⟨True.intro,rfl⟩
  have a := distance e (sets C K) (.inr false) (.inl i) rfl (hC i) w val.1
  have b := distance e (sets C Finset.univ) (.inr false) (.inl i) rfl (hC i) w (full_alive C hC w)
  exact ⟨a.1,a.2.trans (val.2.trans b.2.symm)⟩

theorem tap_dist (e : V ≃ U P X) (C : P → Finset X) (hC : ∀ i,(C i).Nonempty)
    (K : Finset X) (hK : K.Nonempty) (i : P) :
    (net e C K).Reachable (port e i) (tap e) ∧
    (net e C K).dist (port e i) (tap e) = if (C i ∩ K).Nonempty then 2 else 4 := by
  exact distance e (sets C K) (.inr false) (.inl i) rfl (hC i) (.inl (.inr true)) hK |>.imp_right fun h => by
    by_cases hi : (C i ∩ K).Nonempty <;> simpa [row,sets,net,port,tap,hi] using h

theorem tap_full (e : V ≃ U P X) (C : P → Finset X) (hC : ∀ i,(C i).Nonempty) (i : P) :
    (net e C Finset.univ).dist (port e i) (tap e) = 2 := by
  simpa [hC] using (tap_dist e C hC Finset.univ Finset.univ_nonempty i).2

theorem tap_dead (e : V ≃ U P X) (C : P → Finset X) (i : P) :
    ¬ (net e C ∅).Reachable (port e i) (tap e) := by
  intro h
  have isolated (v : V) : ¬ (net e C ∅).Adj (tap e) v := by
    change ¬rel (sets C ∅) (e (e.symm (.inl (.inr true)))) (e v)
    rw [Equiv.apply_symm_apply]
    cases e v <;> simp [rel,sets]
  obtain ⟨w⟩ := h.symm
  have hn : tap e ≠ port e i := fun eq => by simpa [tap,port] using eq
  have first := w.adj_snd (fun hnil => hn hnil.eq)
  exact isolated _ first
end
end K644G

-- Minimal failed masks determine all downward edges at one vertex for one port.

namespace K645
theorem shared_unique {V : Type*} {e f : Sym2 V} {x y : V} (ne : e ≠ f)
    (hxe : x ∈ e) (hxf : x ∈ f) (hye : y ∈ e) (hyf : y ∈ f) : x = y := by
  by_contra hn
  exact ne (Sym2.eq_of_ne_mem hn hxe hye hxf hyf)

theorem common_star {V I : Type*} {G : SimpleGraph V} {sw : I → Sym2 V} {H : V → Int}
    (hedge : ∀ i, sw i ∈ G.edgeSet) (hH : ∀ x y, G.Adj x y → |H x-H y|=1)
    (pair : ∀ i j, ∃ v : V, v∈sw i ∧ v∈sw j) (two : ∃ i j, sw i ≠ sw j) :
    ∃ t, ∀ i, t∈sw i := by
  classical
  obtain ⟨i,j,hij⟩ := two
  obtain ⟨t,hti,htj⟩ := pair i j
  obtain ⟨u,eu⟩ := Sym2.mem_iff_exists.mp hti
  obtain ⟨v,ev⟩ := Sym2.mem_iff_exists.mp htj
  have huv : u ≠ v := by
    rintro rfl
    exact hij (eu.trans ev.symm)
  have ha := hedge i
  have hb := hedge j
  rw [eu] at ha
  rw [ev] at hb
  have htu := hH t u ha
  have htv := hH t v hb
  refine ⟨t,fun k => ?_⟩
  by_contra htk
  obtain ⟨a,hai,hak⟩ := pair i k
  obtain ⟨b,hbj,hbk⟩ := pair j k
  rw [eu,Sym2.mem_iff] at hai
  rw [ev,Sym2.mem_iff] at hbj
  rcases hai with rfl | rfl
  · exact htk hak
  rcases hbj with rfl | rfl
  · exact htk hbk
  have hk := hedge k
  rw [(Sym2.mem_and_mem_iff huv).1 ⟨hak,hbk⟩] at hk
  have hc := hH a b hk
  rcases abs_choice (H t-H a) with h|h <;> rcases abs_choice (H t-H b) with h'|h' <;>
    rcases abs_choice (H a-H b) with h''|h'' <;> omega
end K645

namespace K645Star
theorem bound {m r k n : ℕ} (sw : Fin m → Sym2 (Fin n)) (hi : Function.Injective sw)
    (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (hedge : ∀ j, sw j ∈ G.edgeSet)
    (hH : ∀ x y, G.Adj x y → |H x - H y| = 1)
    (hr : 2 ≤ r) (hm : r ≤ m) (A : Fin k → Fin n → Finset (Fin m))
    (hinc : ∀ i v j, j ∈ A i v → v ∈ sw j)
    (hall : ∀ D : Finset (Fin m), D.card = r → ∃ i v, A i v = D) : m.choose r ≤ k := by
  classical
  have pair (i j : Fin m) : ∃ v, v ∈ sw i ∧ v ∈ sw j := by
    let S : Finset (Fin m) := {i, j}
    have hs : S.card ≤ r := by
      dsimp [S]
      calc
        _ ≤ ({j} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
        _ ≤ r := by simpa using hr
    obtain ⟨D,hSD,_,hD⟩ := Finset.exists_subsuperset_card_eq (t := (Finset.univ : Finset (Fin m)))
      (Finset.subset_univ S) hs (by simpa using hm)
    obtain ⟨p,v,ha⟩ := hall D hD
    exact ⟨v,hinc p v i (ha ▸ hSD (by simp [S])),hinc p v j (ha ▸ hSD (by simp [S]))⟩
  obtain ⟨center,hcenter⟩ := K645.common_star hedge hH pair (by
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    exact ⟨a,b,fun h => by have := congrArg Fin.val (hi h); simp [a,b] at this⟩)
  have subs : (Finset.univ : Finset (Fin m)).powersetCard r ⊆ Finset.univ.image (fun i => A i center) := by
    intro D hD
    have hcard := (Finset.mem_powersetCard.mp hD).2
    obtain ⟨i,v,hiv⟩ := hall D hcard
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < D.card by omega)
    have hv := K645.shared_unique (fun h => hxy (hi h)) (hinc i v x (hiv ▸ hx))
      (hinc i v y (hiv ▸ hy)) (hcenter x) (hcenter y)
    subst v
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hiv⟩
  simpa using (Finset.card_le_card subs).trans Finset.card_image_le
end K645Star

namespace K645

def erased {m n : ℕ} (G : SimpleGraph (Fin n)) (sw : Fin m → Sym2 (Fin n)) (D : Finset (Fin m)) :=
  G.deleteEdges {e | ∃j ∈ D,e=sw j}

def Des {m n a} (G : SimpleGraph (Fin n)) (p : Fin (a+1) → Fin n) (sw : Fin m→Sym2 (Fin n))
    (D : Finset (Fin m)) : Prop :=
  ∀ i v, v ≠ p i → ∃z, (erased G sw D).Adj v z ∧ G.dist (p i) z+1 = G.dist (p i) v

theorem detect {m n a} (G : SimpleGraph (Fin n)) (H : Fin n→ℤ)
    (p : Fin (a+1) → Fin n) (sw : Fin m→Sym2 (Fin n)) (cg : G.Connected)
    (hp : Function.Injective p) (hu : ∀ x y, G.Adj x y → |H x-H y|=1) (D : Finset (Fin m)) :
    (∀ w B, King633.trace G p H w B ↔ King633.trace (erased G sw D) p H w B) ↔ Des G p sw D := by
  cases n with
  | zero => exact Fin.elim0 (p 0)
  | succ n =>
    have sub : erased G sw D ≤ G := fun x y e => (SimpleGraph.deleteEdges_adj.mp e).1
    constructor
    · intro tr
      exact K642.descent_of_quiet p cg hu sub (K642.quiet_of_trace cg hp hu tr)
    · exact K642.trace_of_desc cg hp hu sub

noncomputable def aPred {m n a} (G : SimpleGraph (Fin n)) (p : Fin (a+1) → Fin n)
    (sw : Fin m→Sym2 (Fin n)) (i : Fin (a+1)) (v : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => ∃ z : Fin n, sw j = s(v,z) ∧
    G.Adj v z ∧ G.dist (p i) z+1 = G.dist (p i) v

theorem aPred_inc {m n a} (G : SimpleGraph (Fin n)) (p : Fin (a+1) → Fin n)
    (sw : Fin m→Sym2 (Fin n)) {i v j} (h : j∈aPred G p sw i v) : v ∈ sw j := by
  classical
  obtain ⟨z,hz,_,_⟩ := (Finset.mem_filter.mp h).2
  rw [hz]
  exact Sym2.mem_mk_left _ _

theorem aPred_all {m n a r} (G : SimpleGraph (Fin n)) (p : Fin (a+1) → Fin n)
    (sw : Fin m→Sym2 (Fin n)) (hi : Function.Injective sw)
    (test : ∀ D : Finset (Fin m), Des G p sw D ↔ D.card < r)
    (D : Finset (Fin m)) (hD : D.card = r) :
    ∃ i v, aPred G p sw i v = D := by
  classical
  have hd : ¬Des G p sw D := fun h => (Nat.lt_irrefl _ (hD ▸ (test D).mp h))
  unfold Des at hd
  push Not at hd
  obtain ⟨i,v,hv,no⟩ := hd
  refine ⟨i,v,Finset.ext fun j => ?_⟩
  constructor
  · intro hj
    obtain ⟨z,eq,hadj,dd⟩ := (Finset.mem_filter.mp hj).2
    by_contra nj
    apply no z _ dd
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hadj,?_⟩
    rintro ⟨j',mem,h⟩
    exact nj ((hi (eq.trans h)) ▸ mem)
  · intro hj
    have sm : (D.erase j).card < r := by
      rw [←hD]
      exact Finset.card_erase_lt_of_mem hj
    obtain ⟨z,hz,dd⟩ := (test (D.erase j)).mpr sm i v hv
    obtain ⟨base,avoid⟩ := SimpleGraph.deleteEdges_adj.mp hz
    have gone : ∃ j' ∈ D,s(v,z)=sw j' := by
      by_contra h
      exact no z (SimpleGraph.deleteEdges_adj.mpr ⟨base,h⟩) dd
    obtain ⟨j',mem,eq⟩ := gone
    have same : j'=j := by
      by_contra h
      exact avoid ⟨j', Finset.mem_erase.mpr ⟨h,mem⟩, eq⟩
    subst j'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z,eq.symm,base,dd⟩

end K645

namespace K645

theorem lower {m n a r : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ)
    (p : Fin (a+1) → Fin n) (sw : Fin m→Sym2 (Fin n))
    (cg : G.Connected) (hp : Function.Injective p) (hi : Function.Injective sw)
    (hs : ∀ j, sw j ∈ G.edgeSet) (hu : ∀ x y, G.Adj x y → |H x-H y|=1)
    (hr : 1≤r) (hm : r≤m)
    (test : ∀ D : Finset (Fin m),
      (∀ w B, King633.trace G p H w B ↔ King633.trace (erased G sw D) p H w B) ↔ D.card < r) :
    (if r=1 then 1 else m.choose r) ≤ a+1 := by
  classical
  by_cases h : r=1
  · simp [h]
  rw [if_neg h]
  apply K645Star.bound sw hi G H hs hu (by omega : 2≤r) hm (aPred G p sw)
  · intro i v j hj
    exact aPred_inc G p sw hj
  · exact aPred_all G p sw hi fun D => (detect G H p sw cg hp hu D).symm.trans (test D)

end K645


namespace K645
noncomputable section
open scoped Classical


def hit {m r a n : Nat} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (p : Fin (a+1) → Fin n)
    (sw : Fin m → Sym2 (Fin n)) : Prop := ∀ D : Finset (Fin m),
  (∀ w b, King633.trace G p H w b ↔ King633.trace (erased G sw D) p H w b) ↔ D.card < r

def realizable (m r b : Nat) : Prop :=
  ∃ (n a : Nat), a+1 ≤ b ∧ ∃ (G : SimpleGraph (Fin n)) (H : Fin n → Int) (p : Fin (a+1) → Fin n)
      (sw : Fin m → Sym2 (Fin n)), G.Connected ∧ Function.Injective p ∧ Function.Injective sw ∧
      (∀ j,sw j∈G.edgeSet) ∧ (∀ x y,G.Adj x y → |H x-H y|=1) ∧ hit (r:=r) G H p sw

theorem upper_one (m b : Nat) (hb : 1≤b) : realizable m 1 b := by
  let G : SimpleGraph (Fin (m+1)) := SimpleGraph.fromRel fun v _ => v=0
  have adj (x y) : G.Adj x y ↔ x≠y ∧ (x=0 ∨ y=0) := Iff.rfl
  let p : Fin 1 → Fin (m+1) := fun _ => 0
  let H : Fin (m+1) → Int := fun x => if x=0 then 0 else 1
  let sw : Fin m → Sym2 (Fin (m+1)) := fun j => Sym2.mk 0 j.succ
  have cg : G.Connected := G.connected_iff_exists_forall_reachable.mpr ⟨0, fun v => by
    by_cases hv : v=0
    · subst v; exact .refl _
    · exact ((adj 0 v).mpr ⟨Ne.symm hv,Or.inl rfl⟩).reachable⟩
  have hp : Function.Injective p := fun _ _ _ => Subsingleton.elim _ _
  have hs : Function.Injective sw := by
    intro i j h
    simpa [sw,Sym2.eq_iff,Fin.succ_ne_zero] using h
  have hu : ∀ x y, G.Adj x y → |H x-H y|=1 := by
    intro x y h
    obtain ⟨hne, hx|hy⟩ := (adj _ _).mp h
    · subst x
      simp [H,Ne.symm hne]
    · subst y
      simp [H,hne]
  refine ⟨m+1,0,hb,G,H,p,sw,cg,hp,hs,fun j => ?_,hu,?_⟩
  · exact (adj 0 j.succ).mpr ⟨Ne.symm (Fin.succ_ne_zero j),Or.inl rfl⟩
  · intro D
    by_cases he : D=∅
    · subst D
      simp [erased]
    · have hn := Finset.nonempty_iff_ne_empty.mpr he
      have hd := Finset.card_pos.mpr hn
      obtain ⟨j,hj⟩ := hn
      have sub : erased G sw D ≤ G := G.deleteEdges_le _
      constructor
      · intro heq
        have desc := K642.descent_of_quiet p cg hu sub (K642.quiet_of_trace cg hp hu heq)
        obtain ⟨z,hz,_⟩ := desc 0 j.succ (Fin.succ_ne_zero j)
        obtain ⟨hz,hrem⟩ := SimpleGraph.deleteEdges_adj.mp hz
        have z0 : z=0 := ((adj _ _).mp hz).2.resolve_left (Fin.succ_ne_zero j)
        subst z
        exact False.elim (hrem ⟨j,hj,Sym2.eq_swap⟩)
      · omega

theorem net_hit {m a n : Nat} (e : Fin (n+1) ≃ K644G.U (Fin (a+1)) (Fin m))
    [Nonempty (Fin m)] (C : Fin (a+1) → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty)
    (K : Finset (Fin m)) :
    let G := K644G.net e C Finset.univ
    let F := K644G.net e C K
    let p := K644G.port e
    let H := K644G.ht e
    (∀ w B,King633.trace G p H w B ↔ King633.trace F p H w B) ↔ ∀ i,(C i∩K).Nonempty := by
  intro G F p H
  have cg : G.Connected := K644G.connected_full e C hC
  have hp : Function.Injective p := by intro i j h; simpa [p,K644G.port] using h
  have hu : ∀ u v,G.Adj u v → |H u-H v|=1 := K644G.height e C Finset.univ
  have hf : ∀ u v,F.Adj u v → |H u-H v|=1 := K644G.height e C K
  have sub : F ≤ G := by
    change K644G.net e C K ≤ K644G.net e C Finset.univ
    rw [← K644G.cut_eq e C K]
    exact G.deleteEdges_le _
  constructor
  · intro eq i
    have q := K642.descent_of_quiet p cg hu sub (K642.quiet_of_trace cg hp hu eq)
    have ne : K644G.tap e ≠ p i := by simp [p,K644G.port,K644G.tap]
    obtain ⟨z,hz,hd⟩ := q i _ ne
    have ht := K644G.tap_full e C hC i
    change G.dist (p i) (K644G.tap e)=2 at ht
    have adj : G.Adj (p i) z := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
    change K644G.rel (K644G.sets C K) (e (e.symm _)) (e z) at hz
    change K644G.rel (K644G.sets C Finset.univ) (e (e.symm _)) (e z) at adj
    rw [Equiv.apply_symm_apply] at hz adj
    cases h : e z with
    | inl y => simp [h,K644G.rel] at hz
    | inr j => exact ⟨j,Finset.mem_inter.mpr ⟨by simpa [h,K644G.rel,K644G.sets] using adj,by simpa [h,K644G.rel,K644G.sets] using hz⟩⟩
  · intro hits
    have both (i : Fin (a+1)) (v : Fin (n+1)) : F.Reachable (p i) v ∧ F.dist (p i) v=G.dist (p i) v := by
      by_cases hv : v=K644G.tap e
      · subst v
        have hk : K.Nonempty := (hits i).mono Finset.inter_subset_right
        have hd := K644G.tap_dist e C hC K hk i
        refine ⟨hd.1,?_⟩
        have hi := hits i
        simp only [Finset.Nonempty,Finset.mem_inter] at hi
        have h2 := hd.2
        simp only [Finset.Nonempty,Finset.mem_inter,if_pos hi] at h2
        exact h2.trans (K644G.tap_full e C hC i).symm
      · exact K644G.other_dist e C hC K i v hv
    have cf := F.connected_iff_exists_forall_reachable.mpr ⟨p 0,fun v=>(both 0 v).1⟩
    apply King633.trace_eq_of_labels p p cg cf hp hp hu hf (Equiv.refl _)
    intro v
    simp [King633.label, fun i v=>(both i v).2]

theorem upper_many {m r b : Nat} (hr : 1≤r) (hm : r≤m) (hb : m.choose r≤b) :
    realizable m r b := by
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let fam := (Finset.univ : Finset (Fin m)).powersetCard r
  let a := m.choose r - 1
  have ha : a+1=m.choose r := by have h := Nat.choose_pos hm; dsimp [a]; omega
  let ix : Fin (a+1) ≃ ↥fam := Fintype.equivOfCardEq (by simp [fam,Finset.card_powersetCard,ha])
  let C : Fin (a+1) → Finset (Fin m) := fun i => (ix i).1
  have hcard (i) : (C i).card=r := (Finset.mem_powersetCard.mp (ix i).2).2
  have hC (i) : (C i).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  let n := m+(a+1)+1
  let e : Fin (n+1) ≃ K644G.U (Fin (a+1)) (Fin m) := Fintype.equivOfCardEq (by
    simp [n,K644G.U,Fintype.card_sum]
    omega)
  let G := K644G.net e C Finset.univ
  let sw := fun j : Fin m => Sym2.mk (K644G.tap e) (K644G.sw e j)
  refine ⟨n+1,a,ha ▸ hb,G,K644G.ht e,K644G.port e,sw,K644G.connected_full e C hC,?_,?_,?_,K644G.height e C Finset.univ,?_⟩
  · intro i j eq
    simpa [K644G.port] using eq
  · intro i j eq
    simpa [sw,Sym2.eq_iff,K644G.sw,K644G.tap] using eq
  · intro j
    change K644G.rel (K644G.sets C Finset.univ) (e (e.symm _)) (e (e.symm _))
    simp [K644G.rel,K644G.sets]
  · intro D
    let K := Finset.univ \ D
    have cut : erased G sw D=K644G.net e C K := by
      rw [← K644G.cut_eq]
      dsimp [G,sw,erased]
      congr 1
      ext s
      simp [K]
    rw [cut]
    apply (net_hit e C hC K).trans
    constructor
    · intro hits
      by_contra! h
      obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq h
      have sm : S∈fam := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩
      let i := ix.symm ⟨S,sm⟩
      have hCi : C i=S := by simp [C,i]
      obtain ⟨j,hj⟩ := hits i
      obtain ⟨inC,inK⟩ := Finset.mem_inter.mp hj
      rw [hCi] at inC
      exact (Finset.mem_sdiff.mp inK).2 (hS inC)
    · intro ht i
      obtain ⟨j,hj⟩ := Finset.sdiff_nonempty_of_card_lt_card (s:=D) (t:=C i) (by rw [hcard]; exact ht)
      obtain ⟨inC,outD⟩ := Finset.mem_sdiff.mp hj
      exact ⟨j,Finset.mem_inter.mpr ⟨inC,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outD⟩⟩⟩
end
end K645

namespace K645
def rawTrace {n a : Nat} (G : SimpleGraph (Fin n)) (p : Fin (a+1) → Fin n) (H : Fin n → ℤ)
    (w : List (Fin (a+1) × Bool)) (B : Nat) : Prop :=
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  let off := fun (u : List (Fin n × Bool)) (j : ℕ) (v : Fin n) =>
    ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
  let legal := fun (u : List (Fin n × Bool)) =>
    ∀ j ≤ u.length, ∀ v z, G.Adj v z →
      (H v + 2 * off u j v) % 3 ≠ (H z + 2 * off u j z) % 3
  ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal u ∧
    u.filterMap (fun e => ((List.finRange (a+1)).find? (fun i => p i == e.1)).map
      (fun i => (i,e.2))) = w

theorem raw_iff {n a : Nat} (G : SimpleGraph (Fin n)) (p : Fin (a+1) → Fin n) (H : Fin n → ℤ)
    (w : List (Fin (a+1) × Bool)) (B : Nat) :
    rawTrace G p H w B ↔ King633.trace G p H w B := by
  classical
  unfold rawTrace
  extract_lets off legal
  have eo (u : List (Fin n × Bool)) (j : ℕ) (v : Fin n) : off u j v = King633.offsetL n u j v := by
    unfold off King633.offsetL
    congr 1
    apply List.map_congr_left
    intro q _
    by_cases hv : q.1=v <;> simp [hv]
  simp only [legal,eo,King633.trace,King633.legal,King633.projPort]
  rfl
end K645

end PEqualNP.Outside.L_pcx_645_aux

open PEqualNP.Outside.L_pcx_645_aux

theorem PEqualNP.Outside.L_pcx_645 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ (m r b : ℕ), 1 ≤ r → r ≤ m →
  let X := Fin m
  (∃ (n a : ℕ), a+1 ≤ b ∧
    let V := Fin n
    let P := Fin (a+1)
    ∃ (G : SimpleGraph V) (H : V → ℤ) (p : P → V) (switch : X → Sym2 V),
      G.Connected ∧ Function.Injective p ∧ Function.Injective switch ∧
      (∀ j, switch j ∈ G.edgeSet) ∧ (∀ u v, G.Adj u v → |H u - H v| = 1) ∧
      let off := fun (u : List (V × Bool)) (j : ℕ) (v : V) =>
        ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
      let legal := fun (F : SimpleGraph V) (u : List (V × Bool)) =>
        ∀ j ≤ u.length, ∀ v z, F.Adj v z →
          (H v + 2 * off u j v) % 3 ≠ (H z + 2 * off u j z) % 3
      let trace := fun (F : SimpleGraph V) (w : List (P × Bool)) (B : ℕ) =>
        ∃ u : List (V × Bool), u.length ≤ B ∧ legal F u ∧
          u.filterMap (fun e => ((List.finRange (a+1)).find? (fun i => p i == e.1)).map
            (fun i => (i,e.2))) = w
      ∀ D : Finset X,
        let F := G.deleteEdges {s | ∃ j ∈ D, s = switch j}
        (∀ w B, trace G w B ↔ trace F w B) ↔ D.card < r) ↔
    (if r = 1 then 1 else m.choose r) ≤ b) := by
  classical
  intro m r b hr hm X
  change (∃ (n a : ℕ), a+1≤b ∧ ∃ (G : SimpleGraph (Fin n)) (H : Fin n → Int)
    (p : Fin (a+1) → Fin n) (sw : Fin m → Sym2 (Fin n)), G.Connected ∧ Function.Injective p ∧
    Function.Injective sw ∧ (∀ j,sw j∈G.edgeSet) ∧ (∀ u v,G.Adj u v → |H u-H v|=1) ∧
    ∀ D, (∀ w B,K645.rawTrace G p H w B ↔ K645.rawTrace (K645.erased G sw D) p H w B) ↔ D.card<r) ↔ _
  simp only [K645.raw_iff]
  change K645.realizable m r b ↔ _
  constructor
  · rintro ⟨n,a,hab,G,H,p,sw,cg,hp,hi,hs,hu,test⟩
    have le := (K645.lower G H p sw cg hp hi hs hu hr hm test).trans hab
    by_cases he : r=1 <;> simpa [he] using le
  · intro h
    by_cases he : r=1
    · subst r
      exact K645.upper_one m b (by simpa using h)
    · exact K645.upper_many hr hm (by simpa [he] using h)
