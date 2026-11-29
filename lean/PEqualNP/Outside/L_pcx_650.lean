import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_pcx_650_aux
-- Port trace invariance and the monotone height path are from King-ty, L-pcx-633, PR 66323.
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

end King633

-- The height-cone probe price follows King-ty, L-pcx-644, PR 66480.
namespace K644P

theorem walkParity {n : Nat} {F : SimpleGraph (Fin n)} {H : Fin n → Int}
    (hH : ∀ x y, F.Adj x y → |H x-H y|=1) {p q : Fin n} (w : F.Walk p q) :
    ((w.length : Int) + H q - H p)%2=0 := by
  induction w with
  | nil => simp
  | @cons x y z he w ih =>
    have h := (abs_eq (by decide : (0:Int)≤1)).mp (hH x y he)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem geo {n : Nat} {F : SimpleGraph (Fin n)} {H : Fin n → Int}
    (hH : ∀ x y, F.Adj x y → |H x-H y|=1) {o v} (h : F.Reachable o v) :
    F.dist o v < n ∧ H v - H o ≤ F.dist o v ∧ H o - H v ≤ F.dist o v ∧
      ((F.dist o v : Int) + H v-H o)%2=0 := by
  obtain ⟨w,hp,hd⟩ := h.exists_path_of_dist
  have hn := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support,Fintype.card_fin,hd] at hn
  have h1 := King633.heightDiffWalk hH w
  have h2 := King633.heightDiffWalk hH w.reverse
  rw [SimpleGraph.Walk.length_reverse] at h2
  have parity := walkParity hH w
  omega

noncomputable def wt {n : Nat} (F : SimpleGraph (Fin n)) (H : Fin n→Int) (o x : Fin n) : Nat := by
  classical
  exact if F.Reachable o x then n-(((F.dist o x : Int)+H x-H o)/2).toNat else 0

theorem ht {n : Nat} {F : SimpleGraph (Fin n)} {H : Fin n→Int} (hu : ∀ x y, F.Adj x y → |H x-H y|=1)
    {o x : Fin n} (hx : F.Reachable o x) :
    H x+2*(wt F H o x : Int) = H o + 2*n - F.dist o x := by
  classical
  obtain ⟨h1,h2,h3,h4⟩ := geo hu hx
  simp only [wt,if_pos hx]
  omega

theorem hu' {n : Nat} {F : SimpleGraph (Fin n)} {H : Fin n→Int} (hu : ∀ x y, F.Adj x y → |H x-H y|=1)
    (o : Fin n) : ∀ x y, F.Adj x y →
      |(H x+2*(wt F H o x:Int))-(H y+2*(wt F H o y:Int))|=1 := by
  classical
  intro x y he
  by_cases hx : F.Reachable o x
  · have hy := hx.trans he.reachable
    rw [ht hu hx,ht hu hy]
    have gx := geo hu hx
    have gy := geo hu hy
    have d1 := he.reachable.dist_triangle_right o
    have d2 := he.symm.reachable.dist_triangle_right o
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at d1
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr he.symm] at d2
    have exh := (abs_eq (by decide : (0:Int)≤1)).mp (hu x y he)
    apply (abs_eq (by decide : (0:Int)≤1)).mpr
    omega
  · have hy : ¬ F.Reachable o y := fun hy => hx (hy.trans he.symm.reachable)
    simpa [wt,hx,hy] using hu x y he

theorem probe_iff {n : Nat} (F : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n) (B : Nat)
    (hu : ∀ x y, F.Adj x y → |H x-H y|=1) :
    (∃ u : List (Fin n × Bool), u.length ≤ B ∧ King633.legal F H u ∧
       (n:Int) ≤ King633.offsetL n u u.length o) ↔ (∑ x, wt F H o x) ≤ B := by
  classical
  have hroot : wt F H o o = n := by simp [wt,SimpleGraph.Reachable.refl]
  constructor
  · rintro ⟨u,hB,hl,ho⟩
    have hs : (∑ x : Fin n, (King633.offsetL n u u.length x).natAbs) ≤ u.length := by
      have h := King633.sum_finRange_natAbs_le_length u
      simpa [← List.ofFn_id, List.map_ofFn, List.sum_ofFn] using h
    refine le_trans (Finset.sum_le_sum (g:=fun x=> (King633.offsetL n u u.length x).natAbs) ?_) (hs.trans hB)
    intro x hx
    by_cases hr : F.Reachable o x
    · obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
      let Z := fun y => H y+2*King633.offsetL n u u.length y
      have hZ : ∀ x y, F.Adj x y → |Z x-Z y|=1 := King633.legalHeights hu hl le_rfl
      have h := King633.heightDiffWalk hZ w
      change H o+2*King633.offsetL n u u.length o - (H x+2*King633.offsetL n u u.length x) ≤ _ at h
      rw [hw] at h
      have c := ht hu hr
      omega
    · simp [wt,hr]
  · intro hB
    let Z := fun x => H x+2*(wt F H o x : Int)
    obtain ⟨u,hlen,hl,hend⟩ := King633.unitRunUp F H Z hu (hu' hu o)
      (fun x=>by dsimp [Z];omega) (fun x=>by dsimp [Z]; omega)
    have hc : PositiveHeight.count H Z = ∑ x,wt F H o x := by
      unfold PositiveHeight.count
      apply Finset.sum_congr rfl
      intro x hx
      dsimp [Z]
      omega
    have last := hend o
    change H o + 2*King633.offsetL n u u.length o = H o+2*(wt F H o o : Int) at last
    exact ⟨u,by omega,hl,by omega⟩
end K644P
namespace K646
open King633
def oneTrace {n} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (root : Fin n)
    (w : List Bool) (B : Nat) : Prop := ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal G H u ∧
      (u.filter (fun a => a.1 == root)).map Prod.snd = w

private theorem proj_one {n} (root : Fin n) (u : List (Fin n × Bool)) :
    (u.filterMap (projPort (fun _ : Fin 1 => root))).map Prod.snd =
    (u.filter (fun a => a.1 == root)).map Prod.snd := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    have hr : List.finRange 1 = [0] := rfl
    by_cases he : root = e.1
    · subst root
      simpa [projPort,hr] using ih
    · simp [List.filterMap_cons,projPort,hr,he,Ne.symm he,ih,List.filter_cons]

theorem one_trace {n} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (root : Fin n)
    (w : List (Fin 1 × Bool)) (B : Nat) :
    trace G (fun _ : Fin 1 => root) H w B ↔ oneTrace G H root (w.map Prod.snd) B := by
  have inj : Function.Injective (Prod.snd : Fin 1 × Bool → Bool) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (Subsingleton.elim _ _) h
  constructor
  · rintro ⟨u,hu,hl,hp⟩
    exact ⟨u,hu,hl,(proj_one root u).symm.trans (congrArg (List.map Prod.snd) hp)⟩
  · rintro ⟨u,hu,hl,hp⟩
    exact ⟨u,hu,hl,List.map_injective_iff.mpr inj ((proj_one root u).trans hp)⟩

end K646
namespace K650E

def trace := @K646.oneTrace
def reach {n} (A : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n) (b : ℕ) : Prop :=
    ∃ u : List (Fin n × Bool), u.length ≤ b ∧ King633.legal A H u ∧
      (n:Int)≤King633.offsetL n u u.length o

theorem conclude {n : ℕ} (A B : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o leaf : Fin n)
    (ac : A.Connected) (bc : B.Connected)
    (ha : ∀x y, A.Adj x y → |H x-H y|=1) (hb : ∀x y, B.Adj x y → |H x-H y|=1)
    (hit : Prop) [Decidable hit] (distance : ∀x, A.dist o x=B.dist o x+if hit ∧ x=leaf then 2 else 0) :
    ((∀ w b, K646.oneTrace A H o w b ↔ K646.oneTrace B H o w b) ↔ ¬hit) ∧
    (∀ b, reach A H o b ↔ reach B H o (b+if hit then 1 else 0)) := by
  classical
  have point (x : Fin n) : K644P.wt A H o x+(if hit ∧ x=leaf then 1 else 0) = K644P.wt B H o x := by
    have gA := K644P.geo ha (ac o x)
    have gB := K644P.geo hb (bc o x)
    have dx := distance x
    simp only [K644P.wt,if_pos (ac o x),if_pos (bc o x)]
    rcases gA with ⟨dA,HA,HA',ptA⟩
    rcases gB with ⟨dB,HB,HB',ptB⟩
    by_cases yes : hit ∧ x=leaf
    · simp only [if_pos yes] at dx ⊢
      omega
    · simp only [if_neg yes, Nat.add_zero] at dx ⊢
      rw [dx]
  have total : (∑x,K644P.wt A H o x)+(if hit then 1 else 0) = ∑x,K644P.wt B H o x := by
    have eq : (∑x : Fin n,if hit ∧ x=leaf then 1 else 0)=(if hit then 1 else 0) := by by_cases h:hit <;> simp [h]
    rw [←eq,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => point x)
  constructor
  · constructor
    · intro tr h
      have bound := (K644P.probe_iff A H o _ ha).mpr (le_rfl : (∑x,K644P.wt A H o x) ≤ _)
      obtain ⟨u,hb',hl,ho⟩ := bound
      let p := fun _ : Fin 1 => o
      have hp : Function.Injective p := fun a b _ => Subsingleton.elim a b
      let w := u.filterMap (King633.projPort p)
      have trA : King633.trace A p H w (∑x,K644P.wt A H o x) := ⟨u,hb',hl,rfl⟩
      have trB := (K646.one_trace B H o w _).mpr ((tr _ _).mp ((K646.one_trace A H o w _).mp trA))
      obtain ⟨z,hz,hL,hW⟩ := trB
      have sz := King633.offsetL_filterMap_port hp z 0
      have su := King633.offsetL_filterMap_port hp u 0
      rw [hW] at sz
      have equal : King633.offsetL n z z.length o = King633.offsetL n u u.length o := by
        simpa only [King633.offsetL,List.take_length,p,w] using sz.symm.trans su
      have b' := (K644P.probe_iff B H o _ hb).mp ⟨z,hz,hL,equal.symm ▸ ho⟩
      simp only [if_pos h] at total
      omega
    · intro h w b
      let p := fun _ : Fin 1 => o
      have hp : Function.Injective p := fun a b _ => Subsingleton.elim a b
      have tr := King633.trace_eq_of_labels p p ac bc hp hp ha hb (Equiv.refl _) (fun v => by
        simp [King633.label,p,fun x => show A.dist o x=B.dist o x by simpa [h] using distance x])
      let joined := w.map (fun s => ((0 : Fin 1),s))
      have eq : joined.map Prod.snd=w := by simp [joined,List.map_map,Function.comp_def]
      rw [←eq,← K646.one_trace,← K646.one_trace]
      exact tr joined b
  · intro b
    unfold reach
    rw [K644P.probe_iff _ _ _ _ ha,K644P.probe_iff _ _ _ _ hb,←total]
    omega
end K650E

-- The two tracks share their first detour. At each later block the upper track carries its switch exactly for the target indices. The spare first-block sites form the two attachment choices at the far ends.

namespace K650G
abbrev I (n : ℕ) := Fin (n+1)
abbrev W (n : ℕ) := (I n × Fin 8) ⊕ Bool
def v {n} (i : I n) (j : Fin 8) : W n := .inl (i,j)
def root {n} : W n := .inr false
def leaf {n} : W n := .inr true
def entry {n} (T : Finset (I n)) (i : I n) (u : Bool) : W n :=
  if u = decide (i ∈ T) then v i 0 else v i 4
def out {n} (T : Finset (I n)) (i : I n) (u : Bool) : W n :=
  if u = decide (i ∈ T) then v i 1 else v i 5
def H {n} : W n → ℤ
  | .inr b => if b then 1 else 0
  | .inl (_,j) => if j = 0 ∨ j = 3 ∨ j = 4 ∨ j = 7 then 1 else 0

inductive Edge {n} (T D : Finset (I n)) (alt : Bool) : W n → W n → Prop
  | sw (i : I n) (hi : i ∉ D) : Edge T D alt (v i 0) (v i 1)
  | sz (i : I n) : Edge T D alt (v i 0) (v i 2)
  | zw (i : I n) : Edge T D alt (v i 2) (v i 3)
  | we (i : I n) : Edge T D alt (v i 3) (v i 1)
  | ac (i : I n) (hi : i ≠ 0) : Edge T D alt (v i 4) (v i 6)
  | cd (i : I n) (hi : i ≠ 0) : Edge T D alt (v i 6) (v i 7)
  | db (i : I n) (hi : i ≠ 0) (ht : i ∈ T) : Edge T D alt (v i 7) (v i 5)
  | ab (i : I n) (hi : i ≠ 0) (ht : i ∉ T) : Edge T D alt (v i 4) (v i 5)
  | next (i : Fin n) (u : Bool) : Edge T D alt (out T i.castSucc u) (entry T i.succ u)
  | rs : Edge T D alt root (v 0 0)
  | rd : Edge T D alt root (v 0 7)
  | wb : Edge T D alt (v 0 3) (v 0 5)
  | top : Edge T D alt (out T (Fin.last n) true) (v 0 4)
  | qa : Edge T D alt (v 0 4) (v 0 6)
  | bot : Edge T D alt (v 0 4) (out T (Fin.last n) false)
  | gl (h : alt = false) : Edge T D alt (v 0 6) leaf
  | jl (h : alt = true) : Edge T D alt (out T (Fin.last n) false) leaf

@[simp] theorem h_entry {n} (T : Finset (I n)) (i : I n) (u : Bool) : H (entry T i u) = 1 := by
  unfold entry; split <;> rfl
@[simp] theorem h_out {n} (T : Finset (I n)) (i : I n) (u : Bool) : H (out T i u) = 0 := by
  unfold out; split <;> rfl
theorem edge_height {n} {T D : Finset (I n)} {alt : Bool} {x y : W n} (h : Edge T D alt x y) :
    |H x - H y| = 1 := by
  cases h <;> (try simp only [h_out, h_entry]) <;> norm_num [H, v, root, leaf]
def net {n} (T D : Finset (I n)) (alt : Bool) : SimpleGraph (W n) where
  Adj x y := Edge T D alt x y ∨ Edge T D alt y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by intro x h; rcases h with h|h <;> simpa using edge_height h⟩
def switch {n} (i : I n) : Sym2 (W n) := s(v i 0,v i 1)
end K650G

namespace K650G
theorem sw_inj {n} : Function.Injective (@switch n) := by
  intro i j h
  simpa [switch, Sym2.eq_iff, v] using h
theorem sw_disj {n} {i j : I n} (hij : i ≠ j) (x : W n) (hx : x ∈ switch i) : x ∉ switch j := by
  simp only [switch, Sym2.mem_iff] at hx ⊢
  rcases hx with rfl | rfl <;> simp [v, hij]
theorem edge_sw_iff {n} (T D : Finset (I n)) (alt : Bool) {x y : W n} (h : Edge T D alt x y)
    (j : I n) (hxy : switch j = s(x,y)) : j ∉ D := by
  have hdiff (i : Fin n) : (i.castSucc : I n) ≠ i.succ := by
    intro hh
    have := congrArg Fin.val hh
    simp at this
  cases h
  case sw i hi =>
    exact sw_inj hxy ▸ hi
  all_goals
    try simp only [out, entry] at hxy
    try split_ifs at hxy
    all_goals simp [switch, Sym2.eq_iff, v, root, leaf, hdiff] at hxy
  all_goals grind
theorem edge_change {n} {T D E : Finset (I n)} {alt : Bool} {x y : W n}
    (h : Edge T D alt x y) (hn : ∀ j ∈ E, switch j ≠ s(x,y)) : Edge T E alt x y := by
  cases h
  case sw i hi => exact .sw i (fun hj => hn i hj rfl)
  case sz => exact .sz _
  case zw => exact .zw _
  case we => exact .we _
  case ac => apply Edge.ac; assumption
  case cd => apply Edge.cd; assumption
  case db => apply Edge.db <;> assumption
  case ab => apply Edge.ab <;> assumption
  case next => exact .next _ _
  case rs => exact .rs
  case rd => exact .rd
  case wb => exact .wb
  case top => exact .top
  case qa => exact .qa
  case bot => exact .bot
  case gl => apply Edge.gl; assumption
  case jl => apply Edge.jl; assumption
theorem erased {n} (T D : Finset (I n)) (alt : Bool) :
    (net T ∅ alt).deleteEdges {a | ∃ i ∈ D, switch i = a} = net T D alt := by
  ext x y
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨h,hm⟩
    have hn : ∀ j ∈ D, switch j ≠ s(x,y) := fun j hj he => hm ⟨j,hj,he⟩
    rcases h with h | h
    · exact Or.inl (edge_change h hn)
    · exact Or.inr (edge_change h (fun j hj he => hn j hj (he.trans Sym2.eq_swap)))
  · intro h
    obtain h | h := h
    · exact ⟨Or.inl (edge_change h (by simp)), fun ⟨i, hi, he⟩ => edge_sw_iff T D alt h i he hi⟩
    · exact ⟨Or.inr (edge_change h (by simp)), fun ⟨i, hi, he⟩ => edge_sw_iff T D alt h i (he.trans Sym2.eq_swap) hi⟩
theorem sw_mem {n} (T : Finset (I n)) (alt : Bool) (i : I n) : switch i ∈ (net T ∅ alt).edgeSet :=
  Or.inl (.sw i (by simp))
theorem net_H {n} (T D : Finset (I n)) (alt : Bool) {x y : W n} (h : (net T D alt).Adj x y) :
    |H x-H y|=1 := by
  rcases h with h|h
  · exact edge_height h
  · rw [abs_sub_comm]; exact edge_height h
theorem zero_one {n} (x : W n) : H x = 0 ∨ H x = 1 := by
  rcases x with ⟨i,j⟩|b
  · simp only [H]; split <;> simp
  · cases b <;> simp [H]
end K650G

namespace K650G
namespace Bounds
variable {n : ℕ}
def prevV (T : Finset (I n)) (i : I n) (u : Bool) : W n :=
  if i.val=0 then root else out T ⟨i.val-1, by have := i.isLt; omega⟩ u
def nextV (T : Finset (I n)) (i : I n) (u : Bool) : W n :=
  if i.val=n then v 0 4 else entry T ⟨(i.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩ u
def localFive (T : Finset (I n)) (i : I n) : W n :=
  if i=0 then v 0 3 else if i ∈ T then v i 7 else v i 4
def near (T : Finset (I n)) : W n → List (W n)
  | .inr false => [v 0 0,v 0 7]
  | .inr true => [v 0 6,out T (Fin.last n) false]
  | .inl (i,j) =>
    let t := decide (i ∈ T)
    ![[v i 1,v i 2,prevV T i t],
      [v i 0,v i 3,nextV T i t,leaf],
      [v i 0,v i 3],
      [v i 2,v i 1,v 0 5],
      (if i=0 then [out T (Fin.last n) true,out T (Fin.last n) false,v 0 6]
        else [v i 6,v i 5,prevV T i (!t)]),
      [localFive T i,nextV T i (!t),leaf],
      [v i 4,v i 7,leaf],
      [v i 6,v i 5,root]] j

theorem near_len (T : Finset (I n)) (x : W n) : (near T x).length ≤ 4 := by
  rcases x with ⟨i,j⟩|b
  · fin_cases j <;> simp [near] <;> split <;> simp
  · cases b <;> simp [near]

theorem prev_succ (T : Finset (I n)) (i : Fin n) (u : Bool) :
    prevV T i.succ u = out T i.castSucc u := by
  simp [prevV,Fin.val_succ,Fin.castSucc]
  rfl
theorem next_cast (T : Finset (I n)) (i : Fin n) (u : Bool) :
    nextV T i.castSucc u = entry T i.succ u := by
  have hn : i.val ≠ n := Nat.ne_of_lt i.isLt
  have hh : i.val+1<n+1 := by have := i.isLt; omega
  simp [nextV,hn,Nat.mod_eq_of_lt hh,Fin.succ]
theorem hop (T : Finset (I n)) (i : Fin n) (u : Bool) :
    entry T i.succ u ∈ near T (out T i.castSucc u) ∧
      out T i.castSucc u ∈ near T (entry T i.succ u) := by
  have hp := prev_succ T i u
  have hn := next_cast T i u
  by_cases h1 : i.castSucc ∈ T <;> by_cases h2 : i.succ ∈ T <;> cases u <;>
    simp [entry,out,h1,h2] at hp hn ⊢ <;>
    simp [near,v,h1,h2,Fin.succ_ne_zero,hp,hn]

theorem edge_near {T D : Finset (I n)} {alt : Bool} {x y : W n} (h : Edge T D alt x y) :
    y ∈ near T x ∧ x ∈ near T y := by
  cases h with
  | next i u => exact hop T i u
  | top | bot | jl =>
    by_cases ht : Fin.last n ∈ T <;>
      simp [entry,out,ht,v,near,nextV,Fin.val_last,leaf,localFive]
  | sw i _ | sz i | zw i | we i => simp [near,v]
  | ac i hi | cd i hi => simp [near,v,hi]
  | db i hi ht | ab i hi ht => simp [near,localFive,v,hi,ht]
  | rs => simp [near,v,root,prevV]
  | rd => simp [near,v,root]
  | wb => simp [near,localFive,v]
  | qa => simp [near,v]
  | gl => simp [near,leaf,v]

open scoped Classical in
theorem degree (T D : Finset (I n)) (alt : Bool) (x : W n) :
    (Finset.univ.filter ((net T D alt).Adj x)).card ≤ 4 := by
  classical
  have h : Finset.univ.filter ((net T D alt).Adj x) ⊆ (near T x).toFinset := by
    intro y hy
    apply List.mem_toFinset.mpr
    rcases (Finset.mem_filter.mp hy).2 with h|h
    · exact (edge_near h).1
    · exact (edge_near h).2
  exact (Finset.card_le_card h).trans ((List.toFinset_card_le (l:=near T x)).trans (near_len T x))

end Bounds
end K650G

namespace K650G
namespace Bounds
variable {n : ℕ}

theorem out_ne_leaf (T : Finset (I n)) (i : I n) (u : Bool) :
    out T i u ≠ leaf := by unfold out; split <;> simp [v,leaf]
theorem entry_ne_leaf (T : Finset (I n)) (i : I n) (u : Bool) :
    entry T i u ≠ leaf := by unfold entry; split <;> simp [v,leaf]
def pendant (T : Finset (I n)) (alt : Bool) : W n :=
  if alt then out T (Fin.last n) false else v 0 6

theorem leaf_ne_first {T D : Finset (I n)} {alt : Bool} {x y : W n}
    (he : Edge T D alt x y) : x ≠ leaf := by
  cases he <;> first | exact out_ne_leaf _ _ _ | simp [v,leaf,root]

theorem leaf_second {T D : Finset (I n)} {alt : Bool} {x y : W n}
    (he : Edge T D alt x y) (hy : y = leaf) : x = pendant T alt := by
  cases he <;> first | exact False.elim (entry_ne_leaf _ _ _ hy) |
    exact False.elim (out_ne_leaf _ _ _ hy) | simp_all [pendant,v,leaf,root]
theorem leaf_adj_iff (T D : Finset (I n)) (alt : Bool) (x : W n) :
    (net T D alt).Adj leaf x ↔ x = pendant T alt := by
  constructor
  · rintro (he|he)
    · exact (leaf_ne_first he rfl).elim
    · exact leaf_second he rfl
  · rintro rfl
    cases alt
    · exact Or.inr (.gl rfl)
    · exact Or.inr (.jl rfl)

theorem uniqueLeaf (T D : Finset (I n)) (alt : Bool) :
    ∃! v, (net T D alt).Adj leaf v :=
  ⟨pendant T alt,(leaf_adj_iff T D alt _).mpr rfl,fun x hx => (leaf_adj_iff T D alt x).mp hx⟩

theorem edge_swap_alt {T D : Finset (I n)} {alt : Bool} (alt' : Bool) {x y : W n}
    (h : Edge T D alt x y) (hy : y ≠ leaf) : Edge T D alt' x y := by
  cases h with
  | sw i h => exact .sw i h
  | sz i => exact .sz i
  | zw i => exact .zw i
  | we i => exact .we i
  | ac i hi => exact .ac i hi
  | cd i hi => exact .cd i hi
  | db i hi ht => exact .db i hi ht
  | ab i hi ht => exact .ab i hi ht
  | next i u => exact .next i u
  | rs => exact .rs
  | rd => exact .rd
  | wb => exact .wb
  | top => exact .top
  | qa => exact .qa
  | bot => exact .bot
  | gl h => exact (hy rfl).elim
  | jl h => exact (hy rfl).elim

theorem agrees (T D : Finset (I n)) (a b : Bool) (x y : W n)
    (hx : x ≠ leaf) (hy : y ≠ leaf) : (net T D a).Adj x y ↔ (net T D b).Adj x y :=
  ⟨fun h => Or.imp (fun h => edge_swap_alt b h hy) (fun h => edge_swap_alt b h hx) h,
    fun h => Or.imp (fun h => edge_swap_alt a h hy) (fun h => edge_swap_alt a h hx) h⟩
end Bounds
end K650G

-- A variable contributes two steps to the upper track, plus two more if it lies in both masks. On the lower track the extra two steps are charged if it lies in either mask.

namespace K650M

def inc {n} (T D : Finset (Fin (n+1))) (u : Bool) (i : Fin (n+1)) : Nat :=
  if u then if i∈T ∧ i∈D then 4 else 2 else if i∈T ∨ i∈D then 4 else 2

def pre {n} (T D : Finset (Fin (n+1))) (u : Bool) (k : Nat) : Nat :=
  ∑ i, if i.val < k then inc T D u i else 0

theorem zero {n} (T D : Finset (Fin (n+1))) (u) : pre T D u 0=0 := by simp [pre]
theorem succ {n} (T D : Finset (Fin (n+1))) (u) (i : Fin (n+1)) :
    pre T D u (i.val+1) = pre T D u i.val + inc T D u i := by
  classical
  have point (j : Fin (n+1)) : (if j.val < i.val+1 then inc T D u j else 0) =
      (if j.val < i.val then inc T D u j else 0)+(if j=i then inc T D u i else 0) := by
    by_cases h : j=i
    · subst j; simp
    · have hh : j.val≠i.val := fun e=>h (Fin.ext e)
      by_cases h' : j.val < i.val <;> simp [h,h',show (j.val < i.val+1) ↔ j.val < i.val by omega]
  simp only [pre,point,Finset.sum_add_distrib]; simp

theorem full {n} (T D : Finset (Fin (n+1))) (u) : pre T D u (n+1)=∑i,inc T D u i := by
  unfold pre; apply Finset.sum_congr rfl; intro i _; exact if_pos i.isLt
theorem total_le {n} (T D : Finset (Fin (n+1))) :
    pre T D true (n+1) ≤ pre T D false (n+1) := by
  simp only [full]
  apply Finset.sum_le_sum
  intro i _
  by_cases ht : i∈T <;> by_cases hd : i∈D <;> simp [inc,ht,hd]

theorem total_ge {n} (T D : Finset (Fin (n+1))) (u) : 2 ≤ pre T D u (n+1) := by
  rw [full]
  apply le_trans (b:=inc T D u 0) _ (Finset.single_le_sum (f:=inc T D u) (fun _ _=>Nat.zero_le _) (Finset.mem_univ (0:Fin (n+1))))
  cases u <;> simp [inc] <;> split <;> decide

theorem terminal {n} (T D : Finset (Fin (n+1))) : pre T D true (n+1)+2 =
    min (pre T D false (n+1)) (pre T D true (n+1)+2) + if D=T then 2 else 0 := by
  classical
  by_cases he : D=T
  · subst D
    have eq : pre T T false (n+1) = pre T T true (n+1) := by simp [pre,inc]
    simp [eq]
  · simp only [if_neg he,Nat.add_zero]
    have diff : ∃ j : Fin (n+1), ¬ (j ∈ D ↔ j ∈ T) := by
      by_contra! h
      exact he (Finset.ext h)
    obtain ⟨j,hj⟩ := diff
    have gap : inc T D true j+2 ≤ inc T D false j := by
      by_cases a : j∈T <;> by_cases b : j∈D <;> simp_all [inc]
    have others := Finset.sum_le_sum (s:=Finset.univ.erase j) (f:=inc T D true) (g:=inc T D false)
      (fun i _ => by by_cases a : i∈T <;> by_cases b : i∈D <;> simp [inc,a,b])
    have ha := Finset.sum_erase_add (s:=Finset.univ) (inc T D true) (Finset.mem_univ j)
    have hb := Finset.sum_erase_add (s:=Finset.univ) (inc T D false) (Finset.mem_univ j)
    rw [full,full]
    omega
end K650M

-- For the lower bound, truncate the lower-track distances at the upper-track total plus two. Adjacent potentials differ by at most one, including at the junction.

namespace K650M
open K650G

def cap {n} (T D : Finset (I n)) (u : Bool) (x : Nat) := if u then x else min x (pre T D true (n+1)+2)
def row {n} (T D : Finset (I n)) (u : Bool) (i : I n) (p : Nat) := cap T D u (pre T D u i.val+p)
def pot {n} (T D : Finset (I n)) (alt : Bool) : W n → Nat
  | .inr false => 0
  | .inr true => (if alt then cap T D false (pre T D false (n+1)) else pre T D true (n+1)+2)+1
  | .inl (i,j) =>
    let b := decide (i∈T)
    if j=0 then row T D b i 1
    else if j=1 then row T D b i (if i∈D then 4 else 2)
    else if j=2 then row T D b i 2
    else if j=3 then row T D b i 3
    else if j=4 then if i=0 then pre T D true (n+1)+1 else row T D (!b) i 1
    else if j=5 then row T D (!b) i (if i∈T then 4 else 2)
    else if j=6 then if i=0 then pre T D true (n+1)+2 else row T D (!b) i 2
    else if i=0 then 1 else row T D (!b) i 3

def close (a b : Nat) := a ≤ b+1 ∧ b ≤ a+1

theorem cap_close {n} (T D : Finset (I n)) (u : Bool) {x y} (h : close x y) :
    close (cap T D u x) (cap T D u y) := by cases u <;> simp [close,cap] at * <;> omega

theorem row_close {n} (T D : Finset (I n)) (u) (i) {x y : Nat} (h : close x y) :
    close (row T D u i x) (row T D u i y) := by
  apply cap_close
  simp only [close] at *
  omega

theorem pot_entry {n} (T D : Finset (I n)) (alt : Bool) (i : I n) (hi : i≠0) (u : Bool) :
    pot T D alt (entry T i u) = row T D u i 1 := by
  by_cases ht:i∈T <;> cases u <;> simp [entry,pot,v,hi,ht]
theorem pot_out {n} (T D : Finset (I n)) (alt : Bool) (i : I n) (u : Bool) :
    pot T D alt (out T i u) = cap T D u (pre T D u (i.val+1)) := by
  rw [succ]
  by_cases ht:i∈T <;> by_cases hd:i∈D <;> cases u <;> simp [out,pot,v,ht,hd,inc,row]

theorem smooth {n} (T D : Finset (I n)) (h0 : 0∈T) (alt : Bool)
    {x y : W n} (e : Edge T D alt x y) : close (pot T D alt x) (pot T D alt y) := by
  have hle := total_le T D
  have hge := total_ge T D true
  cases e with
  | sw i hi => simpa [pot,v,hi] using row_close T D (decide (i∈T)) i (by unfold close; decide : close 1 2)
  | sz i => simpa [pot,v] using row_close T D (decide (i∈T)) i (by unfold close; decide : close 1 2)
  | zw i => simpa [pot,v] using row_close T D (decide (i∈T)) i (by unfold close; decide : close 2 3)
  | we i =>
    by_cases hd : i∈D
    · simpa [pot,v,hd] using row_close T D (decide (i∈T)) i (by unfold close; decide : close 3 4)
    · simpa [pot,v,hd] using row_close T D (decide (i∈T)) i (by unfold close; decide : close 3 2)
  | ac i hi => simpa [pot,v,hi] using row_close T D (!decide (i∈T)) i (by unfold close; decide : close 1 2)
  | cd i hi => simpa [pot,v,hi] using row_close T D (!decide (i∈T)) i (by unfold close; decide : close 2 3)
  | db i hi ht => simpa [pot,v,hi,ht] using row_close T D false i (by unfold close; decide : close 3 4)
  | ab i hi ht => simpa [pot,v,hi,ht] using row_close T D true i (by unfold close; decide : close 1 2)
  | next i u =>
    rw [pot_out,pot_entry _ _ _ _ (Fin.succ_ne_zero i)]
    apply cap_close
    simp [close,Fin.val_succ,Fin.val_castSucc] <;> omega
  | rs =>
    simp [root,pot,v,h0,cap,row,zero,close]
  | rd => simp [root,pot,v,close]
  | wb => simp [pot,v,cap,row,zero,h0,close] <;> omega
  | top => rw [pot_out]; simp [pot,v,cap,Fin.val_last,close] <;> omega
  | qa => simp [pot,v,close]
  | bot => rw [pot_out]; simp [pot,v,cap,Fin.val_last,close] <;> omega
  | gl ha => subst alt; simp [pot,v,leaf,close]
  | jl ha => subst alt; rw [pot_out]; simp [pot,leaf,close] <;> omega

theorem walking {n} (T D : Finset (I n)) (h0 : 0∈T) (alt : Bool) {x y}
    (p : (net T D alt).Walk x y) : pot T D alt y ≤ pot T D alt x+p.length := by
  induction p with
  | nil => simp
  | @cons r s t h p ih =>
    have adj : pot T D alt s ≤ pot T D alt r+1 := by
      rcases h with h|h
      · exact (smooth T D h0 alt h).2
      · exact (smooth T D h0 alt h).1
    simp only [SimpleGraph.Walk.length_cons]
    omega
end K650M

-- Following each track gives its full cost. The shortcut through the final junction gives the other upper bound on the distance to the movable leaf.

namespace K650M
open K650G
variable {n : Nat} {T D : Finset (I n)} {alt : Bool}

def Via (T D : Finset (I n)) (alt : Bool) (y : W n) (d : Nat) : Prop :=
  ∃ p : (net T D alt).Walk root y, p.length=d

theorem Via.go {x y : W n} {d : Nat} (h : Via T D alt x d) (e : Edge T D alt x y) :
    Via T D alt y (d+1) := by
  obtain ⟨w,hw⟩ := h
  have adj : (net T D alt).Adj x y := Or.inl e
  exact ⟨w.concat adj,by rw [SimpleGraph.Walk.length_concat,hw]⟩

theorem Via.reach {x : W n} {d : Nat} (h : Via T D alt x d) : (net T D alt).Reachable root x :=
  h.choose.reachable
theorem Via.upper {x : W n} {d : Nat} (h : Via T D alt x d) : (net T D alt).dist root x ≤ d :=
  h.choose_spec ▸ SimpleGraph.dist_le h.choose

theorem vroot (T D : Finset (I n)) (alt : Bool) : Via T D alt root 0 := ⟨.nil,rfl⟩

theorem active {d : Nat} (i : I n) (h : Via T D alt (v i 0) (d+1)) :
    Via T D alt (v i 1) (d+(if i∈D then 4 else 2)) := by
  by_cases hi : i∈D
  · simpa only [if_pos hi, Nat.add_assoc] using (((h.go (.sz i)).go (.zw i)).go (.we i))
  · simpa only [if_neg hi, Nat.add_assoc] using h.go (.sw i hi)

theorem dummy {d : Nat} (i : I n) (hi : i≠0) (h : Via T D alt (v i 4) (d+1)) :
    Via T D alt (v i 5) (d+(if i∈T then 4 else 2)) := by
  by_cases ht : i∈T
  · simpa only [if_pos ht,Nat.add_assoc] using (((h.go (.ac i hi)).go (.cd i hi)).go (.db i hi ht))
  · simpa only [if_neg ht,Nat.add_assoc] using h.go (.ab i hi ht)

theorem deliver (T D : Finset (I n)) (h0 : 0∈T) (alt : Bool) (i : I n) (u : Bool) :
    Via T D alt (out T i u) (pre T D u (i.val+1)) := by
  induction i using Fin.induction with
  | zero =>
    rw [succ]
    have s := (vroot T D alt).go .rs
    cases u
    · simpa [out,h0,inc,zero] using (((s.go (.sz 0)).go (.zw 0)).go .wb)
    · simpa [out,h0,inc,zero] using active (d:=0) 0 s
  | succ i ih =>
    rw [succ]
    have h := ih.go (.next i u)
    have enter : Via T D alt (entry T i.succ u) (pre T D u i.succ.val+1) := h
    by_cases hi : i.succ ∈ T <;> cases u
    · simp [entry,hi] at enter
      simpa [out,inc,hi] using dummy (d:=pre T D false i.succ.val) i.succ (Fin.succ_ne_zero i) enter
    · simp [entry,hi] at enter
      simpa [out,inc,hi] using active (d:=pre T D true i.succ.val) i.succ enter
    · simp [entry,hi] at enter
      simpa [out,inc,hi] using active (d:=pre T D false i.succ.val) i.succ enter
    · simp [entry,hi] at enter
      simpa [out,inc,hi] using dummy (d:=pre T D true i.succ.val) i.succ (Fin.succ_ne_zero i) enter

theorem connected (T D : Finset (I n)) (h0 : 0∈T) (alt : Bool) : (net T D alt).Connected := by
  let S := net T D alt
  have back {x y : W n} (h : S.Reachable root y) (e : Edge T D alt x y) : S.Reachable root x :=
    h.trans ((show S.Adj x y from Or.inl e).symm.reachable)
  have fwd {x y : W n} (h : S.Reachable root x) (e : Edge T D alt x y) : S.Reachable root y :=
    h.trans ((show S.Adj x y from Or.inl e).reachable)
  have ex (i) (u) : S.Reachable root (out T i u) := (deliver T D h0 alt i u).reach
  have ends (i : I n) : S.Reachable root (v i 1) ∧ S.Reachable root (v i 5) := by
    by_cases h : i∈T
    · simpa [out,h] using And.intro (ex i true) (ex i false)
    · simpa [out,h] using And.intro (ex i false) (ex i true)
  have topR := fwd (ex (Fin.last n) true) .top
  have aR := fwd topR .qa
  apply S.connected_iff_exists_forall_reachable.mpr
  refine ⟨root,?_⟩
  rintro (⟨i,j⟩|b)
  · change S.Reachable root (v i j)
    obtain ⟨u,vv⟩ := ends i
    have w := back u (.we i)
    have z := back w (.zw i)
    have s := back z (.sz i)
    by_cases hi : i=0
    · subst i
      have rd := fwd (SimpleGraph.Reachable.refl (G:=S) root) .rd
      fin_cases j <;> assumption
    · have a : S.Reachable root (v i 4) := by
        by_cases ht:i∈T
        · exact back (back (back vv (.db i hi ht)) (.cd i hi)) (.ac i hi)
        · exact back vv (.ab i hi ht)
      have c := fwd a (.ac i hi)
      have d := fwd c (.cd i hi)
      fin_cases j <;> assumption
  · cases b
    · exact .refl _
    · cases alt
      · exact fwd aR (.gl rfl)
      · exact fwd (ex (Fin.last n) false) (.jl rfl)

theorem leaf_upper (T D : Finset (I n)) (h0 : 0∈T) (alt : Bool) :
    (net T D alt).dist root leaf ≤
    (if alt then min (pre T D false (n+1)) (pre T D true (n+1)+2) else pre T D true (n+1)+2)+1 := by
  have hq := (deliver T D h0 alt (Fin.last n) true).go .top
  cases alt
  · exact ((hq.go .qa).go (.gl rfl)).upper
  · have x1 := ((hq.go .bot).go (.jl rfl)).upper
    have x2 := ((deliver T D h0 true (Fin.last n) false).go (.jl rfl)).upper
    simp only [Fin.val_last] at x1 x2
    simp only [Bool.true_eq,ite_true]
    omega
end K650M

-- A walk between non-leaves can drop any excursion to the leaf and back. Its upper and lower distance bounds therefore affect only the leaf.

namespace K650M
open K650G

theorem leaf_detour {V : Type*} {A B : SimpleGraph V} {l : V}
    (unique : ∀ x y, A.Adj l x → A.Adj l y → x=y)
    (same : ∀ x y, x≠l → y≠l → A.Adj x y → B.Adj x y)
    {x y : V} (p : A.Walk x y) (hx : x≠l) (hy : y≠l) :
    ∃ q : B.Walk x y, q.length ≤ p.length := by
  generalize hd : p.length = d
  induction d using Nat.strong_induction_on generalizing x y with
  | ind d ih =>
    cases p with
    | nil => exact ⟨.nil,by simp⟩
    | @cons x z y h tail =>
      simp only [SimpleGraph.Walk.length_cons] at hd
      by_cases hz : z=l
      · subst z
        cases tail with
        | nil => exact False.elim (hy rfl)
        | @cons z w y h' rest =>
          have hw := unique x w h.symm h'
          subst w
          simp only [SimpleGraph.Walk.length_cons] at hd
          obtain ⟨q,hq⟩ := ih rest.length (by omega) rest hx hy rfl
          exact ⟨q,by omega⟩
      · obtain ⟨q,hq⟩ := ih tail.length (by omega) tail hz hy rfl
        exact ⟨.cons (same _ _ hx hz h) q,by simp; omega⟩

theorem away {n} (T D : Finset (I n)) (h0 : 0∈T) (a b : Bool) (v : W n) (hv : v≠leaf) :
    (net T D b).dist root v ≤ (net T D a).dist root v := by
  obtain ⟨w,hw⟩ := (connected T D h0 a).exists_walk_length_eq_dist root v
  have u : ∀ x y, (net T D a).Adj leaf x → (net T D a).Adj leaf y → x=y := by
    intro x y h1 h2
    exact ((Bounds.leaf_adj_iff T D a x).mp h1).trans ((Bounds.leaf_adj_iff T D a y).mp h2).symm
  obtain ⟨q,hq⟩ := leaf_detour u (fun x y hx hy => (Bounds.agrees T D a b x y hx hy).mp)
    w (by simp [root,leaf]) hv
  exact (SimpleGraph.dist_le q).trans (hw ▸ hq)

theorem leaf_dist {n} (T D : Finset (I n)) (h0 : 0∈T) (a : Bool) :
    (net T D a).dist root leaf =
    (if a then min (pre T D false (n+1)) (pre T D true (n+1)+2) else pre T D true (n+1)+2)+1 := by
  refine le_antisymm (leaf_upper T D h0 a) ?_
  obtain ⟨w,hw⟩ := (connected T D h0 a).exists_walk_length_eq_dist root leaf
  have hl := walking T D h0 a w
  rw [hw] at hl
  simpa [pot,root,leaf,cap] using hl

theorem geometry {n} (T D : Finset (I n)) (h0 : 0∈T) :
    (net T D false).Connected ∧ (net T D true).Connected ∧ ∀ x,
    (net T D false).dist root x=(net T D true).dist root x+if D=T ∧ x=leaf then 2 else 0 := by
  refine ⟨connected T D h0 false,connected T D h0 true,?_⟩
  intro x
  by_cases hx : x=leaf
  · subst x
    rw [leaf_dist T D h0 false,leaf_dist T D h0 true]
    simp only [Bool.false_eq_true,if_false,Bool.true_eq,ite_true,and_true,eq_self]
    have h := terminal T D
    omega
  · simpa [hx] using le_antisymm (away T D h0 true false x hx) (away T D h0 false true x hx)
end K650M

-- To ensure a shared first detour, put any selected variable first. Transporting the track order preserves the physical switch labels and all heights.

open scoped Classical
namespace K650G
noncomputable def E (n : ℕ) : W n ≃ Fin (8*(n+1)+2) :=
  Fintype.equivFinOfCardEq (by simp [W, I, Nat.mul_comm])
def perm {n} (p : I n ≃ I n) : W n ≃ W n :=
  Equiv.sumCongr (Equiv.prodCongr p (Equiv.refl _)) (Equiv.refl _)
noncomputable def relab {n} (p : I n ≃ I n) := (perm p).trans (E n)
def pull {n} (p : I n ≃ I n) (S : Finset (I n)) := Finset.univ.filter (fun i => p i ∈ S)
@[simp] theorem mem_pull {n} (p : I n ≃ I n) (S : Finset (I n)) (i : I n) :
    i ∈ pull p S ↔ p i ∈ S := by simp [pull]
theorem pull_inj {n} (p : I n ≃ I n) : Function.Injective (pull p) := by
  intro A B h; ext i
  simpa using Finset.ext_iff.mp h (p.symm i)
noncomputable def swF {n} (i : I n) := s(E n (v i 0), E n (v i 1))
@[simp] theorem relab_v {n} (p : I n ≃ I n) (i : I n) (j : Fin 8) :
    relab p (v i j) = E n (v (p i) j) := rfl
@[simp] theorem relab_root {n} (p : I n ≃ I n) : relab p root = E n root := rfl
@[simp] theorem relab_leaf {n} (p : I n ≃ I n) : relab p leaf = E n leaf := rfl
theorem relab_H {n} (p : I n ≃ I n) (x : W n) :
    H ((E n).symm (relab p x)) = H x := by
  change H ((E n).symm (E n (perm p x))) = H x
  rw [Equiv.symm_apply_apply]
  rcases x with ⟨i,j⟩|b <;> rfl
theorem swF_iff {n} (p : I n ≃ I n) (j : I n) (u w : W n) :
    swF (p j) = s(relab p u, relab p w) ↔ switch j = s(u,w) := by
  simp only [swF, switch, ← relab_v p, Sym2.eq_iff, Equiv.apply_eq_iff_eq]
theorem switchInj {n} : Function.Injective (@swF n) := by
  intro a b h; simpa [swF, Sym2.eq_iff, v] using h
theorem switchDisjoint {n} {i j : I n} (hij : i ≠ j) (x) (hx : x ∈ swF i) : x ∉ swF j := by
  simp only [swF, Sym2.mem_iff] at hx ⊢
  rcases hx with rfl|rfl <;> simp [v,hij]
noncomputable def moved {n} (p : I n ≃ I n) (T D : Finset (I n)) (alt : Bool) :=
  (net (pull p T) (pull p D) alt).comap (relab p).symm
@[simp] theorem moved_adj {n} (p : I n ≃ I n) (T D : Finset (I n)) (alt : Bool) (x y : W n) :
    (moved p T D alt).Adj (relab p x) (relab p y) ↔ (net (pull p T) (pull p D) alt).Adj x y := by
  simp [moved]
theorem moved_erase {n} (p : I n ≃ I n) (T D : Finset (I n)) (alt : Bool) :
    (moved p T ∅ alt).deleteEdges {a | ∃ i ∈ D, swF i = a} = moved p T D alt := by
  ext x y
  obtain ⟨x,rfl⟩ := (relab p).surjective x
  obtain ⟨y,rfl⟩ := (relab p).surjective y
  simp only [SimpleGraph.deleteEdges_adj,moved_adj]
  have hem : pull p ∅ = ∅ := by ext; simp
  rw [hem, ← erased (pull p T) (pull p D) alt, SimpleGraph.deleteEdges_adj]
  apply and_congr_right'
  apply not_congr
  change (∃ i ∈ D, _) ↔ ∃ j ∈ pull p D, _
  constructor
  · rintro ⟨i,hi,hw⟩
    refine ⟨p.symm i, by simpa, (swF_iff p _ _ _).mp (by simpa using hw)⟩
  · rintro ⟨i,hi,hw⟩
    exact ⟨p i, by simpa using hi, (swF_iff p _ _ _).mpr hw⟩
theorem moved_connected {n} (p : I n ≃ I n) (T D : Finset (I n)) (alt : Bool)
    (h : (net (pull p T) (pull p D) alt).Connected) :
    (moved p T D alt).Connected := by
  exact (SimpleGraph.Iso.comap (relab p).symm _).connected_iff.mpr h
theorem moved_dist {n} (p : I n ≃ I n) (T D : Finset (I n)) (alt : Bool) (x y : W n) :
    (moved p T D alt).dist (relab p x) (relab p y) = (net (pull p T) (pull p D) alt).dist x y := by
  simpa [moved] using ((SimpleGraph.Iso.comap (relab p).symm (net (pull p T) (pull p D) alt)).dist_eq (relab p x) (relab p y)).symm
theorem moved_card {n} (p : I n ≃ I n) (T D : Finset (I n)) (alt : Bool) (x : W n) :
    (Finset.univ.filter ((moved p T D alt).Adj (relab p x))).card =
    (Finset.univ.filter ((net (pull p T) (pull p D) alt).Adj x)).card := by
  classical
  apply Finset.card_bij' (fun z _ => (relab p).symm z) (fun z _ => relab p z)
  · intro z hz; obtain ⟨z,rfl⟩ := (relab p).surjective z
    simpa using hz
  · intro z hz; simpa using hz
  · simp
  · simp
end K650G

namespace K650G
theorem rawOff {n} (u : List (Fin n × Bool)) (j : ℕ) (v : Fin n) :
    (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
     ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1:ℤ) else -1) else 0)).sum) =
      King633.offsetL n u j v := by
  unfold King633.offsetL
  congr 1
  apply List.map_congr_left
  intro q _
  by_cases h : q.1=v <;> simp [h]
theorem topProof
    (geom : ∀ {n} (T D : Finset (I n)), 0 ∈ T →
      (net T D false).Connected ∧ (net T D true).Connected ∧
      ∀ x, (net T D false).dist root x = (net T D true).dist root x + if D=T ∧ x=leaf then 2 else 0) :
(letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ m : ℕ, 1 ≤ m →
  let N := 8 * m + 2
  let X := Fin m
  let V := Fin N
  let off := fun (u : List (V × Bool)) (j : ℕ) (v : V) =>
    ((u.take j).map (fun move => if move.1 = v then (if move.2 then (1 : ℤ) else -1) else 0)).sum
  let legal := fun (F : SimpleGraph V) (H : V → ℤ) (u : List (V × Bool)) =>
    ∀ j ≤ u.length, ∀ v z, F.Adj v z →
      (H v + 2 * off u j v) % 3 ≠ (H z + 2 * off u j z) % 3
  let trace := fun (F : SimpleGraph V) (H : V → ℤ) (o : V) (w : List Bool) (b : ℕ) =>
    ∃ u : List (V × Bool), u.length ≤ b ∧ legal F H u ∧
      (u.filter (fun move => move.1 == o)).map Prod.snd = w
  let reach := fun (F : SimpleGraph V) (H : V → ℤ) (o : V) (b : ℕ) =>
    ∃ u : List (V × Bool), u.length ≤ b ∧ legal F H u ∧ (N : ℤ) ≤ off u u.length o
  let erase := fun (F : SimpleGraph V) (e : X → Sym2 V) (D : Finset X) =>
    F.deleteEdges {a | ∃ i ∈ D, e i = a}
  ∃ (H : V → ℤ) (o leaf : V) (e : X → Sym2 V),
    H o = 0 ∧ o ≠ leaf ∧ (∀ v, H v = 0 ∨ H v = 1) ∧ Function.Injective e ∧
    (∀ i j, i ≠ j → ∀ v : V, v ∈ e i → v ∉ e j) ∧
    ∀ T : Finset X, T.Nonempty → ∃ G J : SimpleGraph V,
    (∀ i, e i ∈ G.edgeSet ∧ e i ∈ J.edgeSet) ∧
    (∃! v, G.Adj leaf v) ∧ (∃! v, J.Adj leaf v) ∧
    (∀ v z, v ≠ leaf → z ≠ leaf → (G.Adj v z ↔ J.Adj v z)) ∧
    (∀ v z, G.Adj v z ∨ J.Adj v z → |H v - H z| = 1) ∧
    (∀ v, (Finset.univ.filter (fun z => G.Adj v z)).card ≤ 4 ∧
      (Finset.univ.filter (fun z => J.Adj v z)).card ≤ 4) ∧
    ∀ D : Finset X, let A := erase G e D
      let B := erase J e D
      A.Connected ∧ B.Connected ∧
      (∀ v, A.dist o v = B.dist o v + if D = T ∧ v = leaf then 2 else 0) ∧
      ((∀ w b, trace A H o w b ↔ trace B H o w b) ↔ D ≠ T) ∧
      ∀ b, reach A H o b ↔ reach B H o (b + if D = T then 1 else 0)) := by
  classical
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    let hf : Fin (8*(n+1)+2) → ℤ := fun x => H ((E n).symm x)
    refine ⟨hf, E n root, E n leaf, swF, ?_, ?_, ?_, switchInj, ?_, ?_⟩
    · simp [hf,H,root]
    · exact (E n).injective.ne (by simp [root,leaf])
    · exact fun x => zero_one _
    · intro i j hij x; exact switchDisjoint hij x
    intro T ht
    obtain ⟨t,ht⟩ := ht
    let p : I n ≃ I n := Equiv.swap 0 t
    have h0 : 0 ∈ pull p T := by simpa [p] using ht
    have hem : pull p ∅ = ∅ := by ext; simp
    let a := moved p T ∅
    refine ⟨a false,a true,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      have sw (alt) : swF i ∈ (a alt).edgeSet := by
        change (a alt).Adj (E n (v i 0)) (E n (v i 1))
        have he := sw_mem (pull p T) alt (p.symm i)
        change (net (pull p T) ∅ alt).Adj _ _ at he
        have he' := (moved_adj p T ∅ alt (v (p.symm i) 0) (v (p.symm i) 1)).mpr (by simpa [hem] using he)
        simpa [a] using he'
      exact ⟨sw false,sw true⟩
    · obtain ⟨y,hy,hu⟩ := Bounds.uniqueLeaf (pull p T) (pull p ∅) false
      refine ⟨relab p y,?_,?_⟩
      · exact (moved_adj p T ∅ false leaf y).mpr hy
      · intro z hz
        obtain ⟨z,rfl⟩ := (relab p).surjective z
        exact congrArg (relab p) (hu z ((moved_adj p T ∅ false leaf z).mp hz))
    · obtain ⟨y,hy,hu⟩ := Bounds.uniqueLeaf (pull p T) (pull p ∅) true
      refine ⟨relab p y,?_,?_⟩
      · exact (moved_adj p T ∅ true leaf y).mpr hy
      · intro z hz
        obtain ⟨z,rfl⟩ := (relab p).surjective z
        exact congrArg (relab p) (hu z ((moved_adj p T ∅ true leaf z).mp hz))
    · intro x y hx hy
      obtain ⟨x,rfl⟩ := (relab p).surjective x
      obtain ⟨y,rfl⟩ := (relab p).surjective y
      change (moved p T ∅ false).Adj _ _ ↔ (moved p T ∅ true).Adj _ _
      rw [moved_adj, moved_adj]
      exact Bounds.agrees _ _ _ _ _ _ (fun e => hx ((congrArg (relab p) e).trans (relab_leaf p))) (fun e => hy ((congrArg (relab p) e).trans (relab_leaf p)))
    · intro x y h
      obtain ⟨x,rfl⟩ := (relab p).surjective x
      obtain ⟨y,rfl⟩ := (relab p).surjective y
      change |H ((E n).symm (relab p x))-H ((E n).symm (relab p y))|=1
      rw [relab_H, relab_H]
      rcases h with h|h
      · exact net_H _ _ _ ((moved_adj p T ∅ false x y).mp h)
      · exact net_H _ _ _ ((moved_adj p T ∅ true x y).mp h)
    · intro x
      obtain ⟨x,rfl⟩ := (relab p).surjective x
      exact ⟨(moved_card p T ∅ false x) ▸ Bounds.degree _ _ false x,
        (moved_card p T ∅ true x) ▸ Bounds.degree _ _ true x⟩
    · intro D
      dsimp only
      change ((moved p T ∅ false).deleteEdges _).Connected ∧ _
      rw [moved_erase p T D false, moved_erase p T D true]
      obtain ⟨hc,hc',hd⟩ := geom (pull p T) (pull p D) h0
      have hA := moved_connected p T D false hc
      have hB := moved_connected p T D true hc'
      have hh (alt) (x y) (h:(moved p T D alt).Adj x y) : |hf x - hf y|=1 := by
        obtain ⟨x,rfl⟩ := (relab p).surjective x
        obtain ⟨y,rfl⟩ := (relab p).surjective y
        simpa only [hf, relab_H] using net_H _ _ _ ((moved_adj p T D alt x y).mp h)
      have dist (x : Fin (8*(n+1)+2)) :
          (moved p T D false).dist (E n root) x =
          (moved p T D true).dist (E n root) x + if D=T ∧ x=E n leaf then 2 else 0 := by
        obtain ⟨x,rfl⟩ := (relab p).surjective x
        change (moved p T D false).dist (relab p root) (relab p x) =
          (moved p T D true).dist (relab p root) (relab p x) + if D=T ∧ relab p x=relab p leaf then 2 else 0
        simpa only [moved_dist,Equiv.apply_eq_iff_eq,(pull_inj p).eq_iff] using hd x
      have hend := K650E.conclude _ _ hf (E n root) (E n leaf) hA hB (hh false) (hh true) (D=T) dist
      refine ⟨hA,hB,?_,?_,?_⟩
      · intro x
        by_cases h : D=T ∧ x=E n leaf <;> simpa [h] using dist x
      · simpa only [K646.oneTrace, King633.legal,rawOff] using hend.1
      · intro b
        simp only [rawOff]
        by_cases h : D=T <;> simpa [K650E.reach,King633.legal,h] using hend.2 b
end K650G

end PEqualNP.Outside.L_pcx_650_aux

open PEqualNP.Outside.L_pcx_650_aux

theorem PEqualNP.Outside.L_pcx_650 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ m : ℕ, 1 ≤ m →
  let N := 8 * m + 2
  let X := Fin m
  let V := Fin N
  let off := fun (u : List (V × Bool)) (j : ℕ) (v : V) =>
    ((u.take j).map (fun move => if move.1 = v then (if move.2 then (1 : ℤ) else -1) else 0)).sum
  let legal := fun (F : SimpleGraph V) (H : V → ℤ) (u : List (V × Bool)) =>
    ∀ j ≤ u.length, ∀ v z, F.Adj v z →
      (H v + 2 * off u j v) % 3 ≠ (H z + 2 * off u j z) % 3
  let trace := fun (F : SimpleGraph V) (H : V → ℤ) (o : V) (w : List Bool) (b : ℕ) =>
    ∃ u : List (V × Bool), u.length ≤ b ∧ legal F H u ∧
      (u.filter (fun move => move.1 == o)).map Prod.snd = w
  let reach := fun (F : SimpleGraph V) (H : V → ℤ) (o : V) (b : ℕ) =>
    ∃ u : List (V × Bool), u.length ≤ b ∧ legal F H u ∧ (N : ℤ) ≤ off u u.length o
  let erase := fun (F : SimpleGraph V) (e : X → Sym2 V) (D : Finset X) =>
    F.deleteEdges {a | ∃ i ∈ D, e i = a}
  ∃ (H : V → ℤ) (o leaf : V) (e : X → Sym2 V),
    H o = 0 ∧ o ≠ leaf ∧ (∀ v, H v = 0 ∨ H v = 1) ∧ Function.Injective e ∧
    (∀ i j, i ≠ j → ∀ v : V, v ∈ e i → v ∉ e j) ∧
    ∀ T : Finset X, T.Nonempty → ∃ G J : SimpleGraph V,
    (∀ i, e i ∈ G.edgeSet ∧ e i ∈ J.edgeSet) ∧
    (∃! v, G.Adj leaf v) ∧ (∃! v, J.Adj leaf v) ∧
    (∀ v z, v ≠ leaf → z ≠ leaf → (G.Adj v z ↔ J.Adj v z)) ∧
    (∀ v z, G.Adj v z ∨ J.Adj v z → |H v - H z| = 1) ∧
    (∀ v, (Finset.univ.filter (fun z => G.Adj v z)).card ≤ 4 ∧
      (Finset.univ.filter (fun z => J.Adj v z)).card ≤ 4) ∧
    ∀ D : Finset X, let A := erase G e D
      let B := erase J e D
      A.Connected ∧ B.Connected ∧
      (∀ v, A.dist o v = B.dist o v + if D = T ∧ v = leaf then 2 else 0) ∧
      ((∀ w b, trace A H o w b ↔ trace B H o w b) ↔ D ≠ T) ∧
      ∀ b, reach A H o b ↔ reach B H o (b + if D = T then 1 else 0)) := K650G.topProof (fun T D h => K650M.geometry T D h)
