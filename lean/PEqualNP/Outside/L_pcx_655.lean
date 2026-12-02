import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/- This section adapts the tree construction, trace price, and linear algebra from L-pcx-654 by ckdejr12, PR 67066, under Apache 2.0. -/
namespace PEqualNP.Outside.L_pcx_655.Library

namespace L_pcx_649_aux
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

def trace {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (H : Fin n → ℤ)
    (w : List (Fin (k+1) × Bool)) (B : ℕ) : Prop :=
  ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal G H u ∧ u.filterMap (projPort p) = w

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

namespace K649H
open King633
def rootWord {n} (o : Fin n) (u : List (Fin n × Bool)) : List Bool :=
  (u.filter (fun a => a.1 == o)).map Prod.snd
def net (w : List Bool) : Int := (w.map (fun b => if b then (1:Int) else -1)).sum
theorem net_eq {n} (o : Fin n) (u : List (Fin n × Bool)) : net (rootWord o u) = offsetL n u u.length o := by
  unfold offsetL
  simp only [List.take_length]
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases h : a.1=o <;> simpa [net,rootWord,h] using ih
def probe {n} (F : SimpleGraph (Fin n)) (H : Fin n→Int) (o : Fin n) (b : Nat) : Prop :=
  ∃ u : List (Fin n × Bool) , u.length ≤ b ∧ legal F H u ∧ (n:Int) ≤ offsetL n u u.length o
theorem probe_iff_word {n} (F : SimpleGraph (Fin n)) (H : Fin n→Int) (o : Fin n) (b : Nat) :
    probe F H o b ↔ ∃ w, K646.oneTrace F H o w b ∧ (n:Int) ≤ net w := by
  constructor
  · rintro ⟨u,hu,hl,ho⟩
    exact ⟨_,⟨u,hu,hl,rfl⟩,by rw [show (List.map Prod.snd (List.filter (fun a => a.1 == o) u))=rootWord o u by rfl,net_eq];exact ho⟩
  · rintro ⟨w,⟨u,hu,hl,he⟩,hn⟩
    exact ⟨u,hu,hl,by rw [←net_eq,show rootWord o u=w from he];exact hn⟩
end K649H

namespace K649C
open scoped Classical
open King633

variable {q n : ℕ} (F : SimpleGraph (Fin n)) (o : Fin n)
    (e : Fin q ≃ {v : Fin n // F.Reachable o v})
abbrev ins (x : Fin q) : Fin n := (e x).val
abbrev subgr := F.comap (ins F o e)
abbrev origin : Fin q := e.symm ⟨o,.refl _⟩
theorem ins_o : ins F o e (origin F o e) = o := by simp [ins,origin]

theorem lifted {u v : Fin n} (walk : F.Walk u v) (ru : F.Reachable o u) (rv : F.Reachable o v) :
    ∃ z : (subgr F o e).Walk (e.symm ⟨u,ru⟩) (e.symm ⟨v,rv⟩), z.length=walk.length := by
  induction walk with
  | nil => exact ⟨.nil,rfl⟩
  | @cons u x v h w ih =>
    obtain ⟨z,hz⟩ := ih (ru.trans h.reachable) rv
    have ha : (subgr F o e).Adj (e.symm ⟨u,ru⟩) (e.symm ⟨x,ru.trans h.reachable⟩) := by
      simpa [subgr,SimpleGraph.comap,ins] using h
    exact ⟨.cons ha z,by simp [hz]⟩

theorem comp_geo (i : Fin q) :
    (subgr F o e).Reachable (origin F o e) i ∧ (subgr F o e).dist (origin F o e) i=F.dist o (ins F o e i) := by
  obtain ⟨w,hw⟩ := (e i).2.exists_walk_length_eq_dist
  obtain ⟨z,hz⟩ := lifted F o e w (.refl _) (e i).2
  have endeq : e.symm ⟨ins F o e i,(e i).2⟩ = i := e.symm_apply_apply i
  have z0 : (subgr F o e).Reachable (origin F o e) i := by simpa [origin] using z.reachable
  refine ⟨z0,le_antisymm ?_ ?_⟩
  · have hbound := ((subgr F o e).dist_le z).trans_eq (hz.trans hw)
    simpa only [endeq] using hbound
  · let f : (subgr F o e) →g F := ⟨ins F o e,fun h=>h⟩
    have hh := f.dist_le z0
    change F.dist (ins F o e (origin F o e)) (ins F o e i) ≤ _ at hh
    rwa [ins_o] at hh

private theorem listsum (d : ℕ) (f : ℕ→ℕ) : ((List.range d).map f).sum = ∑t ∈ Finset.range d,f t := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.range_succ,Finset.sum_range_succ,ih]

noncomputable def unitCost {n : Nat} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n)
    (w : List Bool) (v : Fin n) : Nat :=
  let word := w.map (fun s => ((0 : Fin 1),s))
  ∑ t ∈ Finset.range w.length, stepW word t (label G (fun _ : Fin 1 => o) H v)

theorem trace_connected {n} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n)
    (cg : G.Connected) (hg : ∀ x y, G.Adj x y → |H x-H y|=1) (w : List Bool) (b : Nat) :
    K646.oneTrace G H o w b ↔ (∑ v, unitCost G H o w v)≤b := by
  classical
  let p := fun _ : Fin 1 => o
  let word := w.map (fun s => ((0 : Fin 1),s))
  have hp : Function.Injective p := fun _ _ _ => Subsingleton.elim _ _
  have fe : fitW G p H word := by
    intro t ht i j
    obtain rfl : i=j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    simp
  have mapw : word.map Prod.snd=w := by simp [word,List.map_map,Function.comp_def]
  have shape := ((K646.one_trace G H o word b).symm.trans (trace_shape p cg hp hg word b))
  rw [mapw,and_iff_right fe] at shape
  apply shape.trans
  have cd : costW G p H word = ∑ v,unitCost G H o w v := by
    unfold costW
    rw [← List.ofFn_id]
    simp only [List.map_ofFn,List.sum_ofFn,listsum, Function.comp_apply,id_eq,List.length_map,word,unitCost,p]
    rw [Finset.sum_comm]
  rw [cd]
end K649C

namespace K649C
open scoped Classical
open King633

theorem filtered_cost {n q : Nat} (F G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n)
    (e : Fin q ≃ {v : Fin n // F.Reachable o v})
    (hg : ∀x y,F.Adj x y → |H x-H y|=1) (same : ∀v,F.Reachable o v → F.dist o v=G.dist o v)
    (w : List Bool) (b : Nat) :
    K646.oneTrace (subgr F o e) (H ∘ ins F o e) (origin F o e) w b ↔
    (∑v ∈ Finset.univ.filter (fun v => F.Reachable o v), unitCost G H o w v) ≤ b := by
  classical
  have cc : (subgr F o e).Connected := by
    letI : Nonempty (Fin q) := ⟨origin F o e⟩
    exact ⟨fun x y => (comp_geo F o e x).1.symm.trans (comp_geo F o e y).1⟩
  apply (trace_connected (subgr F o e) (H ∘ ins F o e) (origin F o e) cc (fun x y h => hg _ _ h) w b).trans
  suffices eq : (∑ v, unitCost (subgr F o e) (H ∘ ins F o e) (origin F o e) w v) =
      ∑v ∈ Finset.univ.filter (fun v => F.Reachable o v),unitCost G H o w v by rw [eq]
  have label_eq (v : Fin q) :
      label (subgr F o e) (fun _ : Fin 1 => origin F o e) (H ∘ ins F o e) v =
      label G (fun _ : Fin 1 => o) H (ins F o e v) := by
    simp only [label,Function.comp_apply,ins_o,(comp_geo F o e v).2,same _ (e v).2]
  have cod (v : Fin q) : unitCost (subgr F o e) (H ∘ ins F o e) (origin F o e) w v =
      unitCost G H o w (ins F o e v) := by simp only [unitCost,label_eq]
  rw [Finset.sum_congr rfl (fun v _ => cod v), Finset.sum_subtype _
    (show ∀v, v∈Finset.univ.filter (fun v => F.Reachable o v) ↔ F.Reachable o v by simp)]
  exact Equiv.sum_comp e (fun v => unitCost G H o w v.val)

def reach {n : Nat} (F : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n) (b : Nat) : Prop :=
    ∃ u : List (Fin n × Bool), u.length ≤ b ∧ legal F H u ∧ (n : Int) ≤ offsetL n u u.length o

theorem reach_price {n} (F G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n) (cg : G.Connected)
    (hF : ∀ x y,F.Adj x y → |H x-H y|=1) (same : ∀ v,F.Reachable o v → F.dist o v=G.dist o v)
    (b : Nat) : reach F H o b ↔ (∑ v ∈ Finset.univ.filter (fun v=>F.Reachable o v),K644P.wt G H o v) ≤ b := by
  classical
  unfold reach
  apply (K644P.probe_iff F H o b hF).trans
  rw [Finset.sum_filter]
  suffices eq : ∀v,K644P.wt F H o v = if F.Reachable o v then K644P.wt G H o v else 0 by
    rw [Finset.sum_congr rfl (fun v _=>eq v)]
  intro v
  by_cases h : F.Reachable o v
  · simp [K644P.wt,h,cg o v,same v h]
  · simp [K644P.wt,h]

end K649C

namespace K649C
open King633
private def observed {n} (u : List (Fin n×Bool)) (o : Fin n) := (u.filter (fun x=>x.1==o)).map Prod.snd
private theorem observe_proj {n k} {p : Fin (k+1) → Fin n} (hp : Function.Injective p)
    (u : List (Fin n×Bool)) (i : Fin (k+1)) :
    observed (u.filterMap (projPort p)) i = observed u (p i) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases h : projPort p a with
    | none =>
      have ha : a.1 ≠ p i := fun z => (projPort_eq_none_iff hp a).mp h i z.symm
      rw [List.filterMap_cons_none h]
      simpa [observed,ha] using ih
    | some b =>
      obtain ⟨h1,h2⟩ := (projPort_eq_some_iff hp a b).mp h
      rw [List.filterMap_cons_some h]
      by_cases hh : b.1=i
      · simp [observed,h1,h2,hh] at *; exact ih
      · have nh := hp.ne hh
        simpa [observed,h1,h2,hh,nh] using ih

theorem restrict_word {n q : Nat} (F : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n)
    (e : Fin q ≃ {v : Fin n // F.Reachable o v}) (hH : ∀ x y,F.Adj x y → |H x-H y|=1)
    (w : List Bool) (b : Nat) :
    K646.oneTrace F H o w b ↔ K646.oneTrace (F.comap (fun j => (e j).1)) (fun j => H (e j).1)
      (e.symm ⟨o,SimpleGraph.Reachable.refl o⟩) w b := by
  classical
  cases q with
  | zero => exact Fin.elim0 (e.symm ⟨o,SimpleGraph.Reachable.refl o⟩)
  | succ k =>
    let p := fun j : Fin (k+1) => (e j).val
    let i := e.symm ⟨o,SimpleGraph.Reachable.refl o⟩
    have hp : Function.Injective p := Subtype.val_injective.comp e.injective
    have hi : p i=o := by simp [p,i]
    constructor
    · rintro ⟨u,ub,ul,uw⟩
      let v := u.filterMap (projPort p)
      refine ⟨v,(List.length_filterMap_le _ _).trans ub,?_,?_⟩
      · obtain ⟨τ,_,mono,hlen,htake⟩ := exists_take_filterMap (projPort p) u
        intro t h x y adj
        have ht (j z) (h1 : j ≤ z) (h2 : z ≤ v.length) : τ j ≤ τ z := by
          induction z with
          | zero =>
            have he : j=0 := by omega
            rw [he]
          | succ z ih =>
            by_cases heq : j=z+1
            · subst j; rfl
            · exact (ih (by omega) (by omega)).trans (mono _ (by change _ < v.length; omega))
        have off (j : Fin (k+1)) : offsetL (k+1) v t j = offsetL n u (τ t) (p j) := by
          unfold offsetL; rw [← offsetL_filterMap_port hp,htake t h]
        change (H (p x)+2*offsetL _ v t x)%3 ≠ (H (p y)+2*offsetL _ v t y)%3
        rw [off,off]; exact ul _ ((ht t v.length h le_rfl).trans hlen) _ _ adj
      · change observed v i=w
        exact (observe_proj hp u i).trans (hi ▸ uw)
    · rintro ⟨v,vb,vl,vw⟩
      let embed := fun a : Fin (k+1) × Bool => (p a.1,a.2)
      let u := v.map embed
      have inv (v : List (Fin (k+1) × Bool)) : (v.map embed).filterMap (projPort p) = v := by
        induction v with
        | nil => rfl
        | cons a vs ih =>
          obtain ⟨j,b'⟩ := a
          rw [List.map_cons,List.filterMap_cons_some (projPort_port hp j b'),ih]
      have back : u.filterMap (projPort p) = v := inv v
      refine ⟨u,by simpa [u] using vb,?_,?_⟩
      · intro t ht x y adj
        have off (j : Fin (k+1)) : offsetL n u t (p j)=offsetL (k+1) v t j := by
          simp [offsetL,u,embed,← List.map_take,List.map_map,Function.comp_def,hp.eq_iff]
        by_cases hr : F.Reachable o x
        · have hs := hr.trans adj.reachable
          let j := e.symm ⟨x,hr⟩; let j' := e.symm ⟨y,hs⟩
          have hj : p j=x := by simp [j,p]
          have hj' : p j'=y := by simp [j',p]
          have adj' : (F.comap p).Adj j j' := by change F.Adj (p j) (p j'); simpa [hj,hj'] using adj
          rw [←hj,←hj',off,off]
          exact vl _ (by simpa [u] using ht) _ _ adj'
        · have hs : ¬ F.Reachable o y := fun h => hr (h.trans adj.symm.reachable)
          have outside (z : Fin n) (hz : ¬F.Reachable o z) : offsetL n u t z=0 := by
            have neq (j : Fin (k+1)) : p j≠z := fun he => hz (he ▸ (e j).property)
            simp [offsetL,u,embed,←List.map_take,List.map_map,Function.comp_def,neq]
          rw [outside x hr,outside y hs]
          have ha := (abs_eq (by decide : (0:Int)≤1)).mp (hH x y adj)
          omega
      · change observed u o=w
        rw [←hi,←observe_proj hp,back]
        exact vw
end K649C

namespace K649C
open scoped Classical
theorem word_price {n} (F G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n)
    (hF : ∀x y,F.Adj x y → |H x-H y|=1) (same : ∀v,F.Reachable o v → F.dist o v=G.dist o v)
    (w : List Bool) (b : Nat) :
    K646.oneTrace F H o w b ↔ (∑v ∈ Finset.univ.filter (fun v => F.Reachable o v),unitCost G H o w v)≤b := by
  classical
  let e := (Fintype.equivFin {v : Fin n // F.Reachable o v}).symm
  exact (restrict_word F H o e hF w b).trans (filtered_cost F G H o e hF same w b)
end K649C

end L_pcx_649_aux

namespace L_lib_2671
open Matrix

lemma exists_cols_det_ne_zero {α β : Type*} [Fintype α] [DecidableEq α]
    (M : α → β → ℚ) (hM : LinearIndependent ℚ M) :
    ∃ cols : α → β, (Matrix.of (fun a b : α => M a (cols b))).det ≠ 0 := by
  let col : β → (α → ℚ) := fun p a => M a p
  have hspan_top : Submodule.span ℚ (Set.range col) = ⊤ := by
    by_contra hne
    let W := Submodule.span ℚ (Set.range col)
    rcases Submodule.exists_isCompl W with ⟨V, hcompl⟩
    have hVne : V ≠ ⊥ := by
      intro hVbot
      apply hne
      rw [← hcompl.sup_eq_top, hVbot, sup_bot_eq]
    have hVex : ∃ u : α → ℚ, u ∈ V ∧ u ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hVne
      ext u
      simp only [Submodule.mem_bot]
      exact ⟨hall u, fun h => h ▸ V.zero_mem⟩
    rcases hVex with ⟨u, huV, hune⟩
    have hex_coord : ∃ a₀ : α, u a₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hune (funext hall)
    rcases hex_coord with ⟨a₀, hua₀⟩
    let projV : (α → ℚ) →ₗ[ℚ] V := Submodule.linearProjOfIsCompl V W hcompl.symm
    let φ : (α → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj a₀).comp (V.subtype.comp projV)
    let γ : α → ℚ := fun a => φ (Pi.single a 1)
    have hφ_eval : ∀ x : α → ℚ, φ x = ∑ a : α, γ a * x a := by
      intro x
      have hx : x = ∑ a : α, x a • Pi.single a (1 : ℚ) := by
        ext b
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    have hγ_ne : ∃ a : α, γ a ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hφu : φ u = u a₀ := by
        change (projV u : α → ℚ) a₀ = u a₀
        have : projV u = ⟨u, huV⟩ := Submodule.linearProjOfIsCompl_apply_left hcompl.symm ⟨u, huV⟩
        rw [this]
      rw [hφ_eval u] at hφu
      have hzero : ∑ a : α, γ a * u a = 0 := Finset.sum_eq_zero fun a _ => by rw [hall a, zero_mul]
      exact hua₀ (hφu.symm.trans hzero)
    have hlin : ∑ a : α, γ a • M a = 0 := by
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcolW : col p ∈ W := Submodule.subset_span ⟨p, rfl⟩
      have hφ0 : φ (col p) = 0 := by
        change (projV (col p) : α → ℚ) a₀ = 0
        have : projV (col p) = 0 := Submodule.linearProjOfIsCompl_apply_right hcompl.symm ⟨col p, hcolW⟩
        rw [this]
        rfl
      rw [← hφ_eval (col p)]
      exact hφ0
    have hγ0 := Fintype.linearIndependent_iff.mp hM γ hlin
    rcases hγ_ne with ⟨a, ha⟩
    exact ha (hγ0 a)
  rcases exists_linearIndependent ℚ (Set.range col) with ⟨s, hs_sub, hs_span, hs_li⟩
  have hs_top : Submodule.span ℚ s = ⊤ := hs_span.trans hspan_top
  let b : Module.Basis s ℚ (α → ℚ) := Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_top])
  haveI : Finite s := Module.Finite.finite_basis b
  letI : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = Fintype.card α := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℚ (α → ℚ) = Fintype.card α := Module.finrank_fintype_fun_eq_card ℚ
    omega
  let e : α ≃ s := (Fintype.equivOfCardEq hcard).symm
  have hmem : ∀ j : α, ∃ p : β, col p = (e j : α → ℚ) := fun j => hs_sub (e j).2
  let cols : α → β := fun j => Classical.choose (hmem j)
  have hcols : ∀ j : α, col (cols j) = (e j : α → ℚ) := fun j => Classical.choose_spec (hmem j)
  refine ⟨cols, ?_⟩
  let P : Matrix α α ℚ := Matrix.of (fun a b => M a (cols b))
  intro hdet0
  rcases (Matrix.exists_mulVec_eq_zero_iff (M := P)).mpr hdet0 with ⟨x, hx_ne, hPx⟩
  have hli_cols : LinearIndependent ℚ (fun j : α => col (cols j)) := by
    have heq : (fun j : α => col (cols j)) = ((↑) : s → (α → ℚ)) ∘ e := funext hcols
    rw [heq]
    exact hs_li.comp e e.injective
  have hsum0 : ∑ j : α, x j • col (cols j) = 0 := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hPa := congrFun hPx a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, P] at hPa
    calc ∑ j : α, x j * col (cols j) a = ∑ j : α, M a (cols j) * x j :=
          Finset.sum_congr rfl fun j _ => by dsimp only [col]; ring
      _ = 0 := hPa
  have hx0 := Fintype.linearIndependent_iff.mp hli_cols x hsum0
  exact hx_ne (funext hx0)

lemma abs_det_le_factorial {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℤ) (hQ : ∀ i j, |Q i j| ≤ 1) :
    |Q.det| ≤ ((Fintype.card α).factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm α, Equiv.Perm.sign σ • ∏ i : α, Q (σ i) i|
      ≤ ∑ σ : Equiv.Perm α, |Equiv.Perm.sign σ • ∏ i : α, Q (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm α, (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, Int.cast_id, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hQ (σ i) i)
    _ = ((Fintype.card α).factorial : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_perm]

lemma exists_bounded_int_dep {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hlt : Fintype.card ι < m) (v : Fin m → ι → ℤ) (hv : ∀ a p, |v a p| ≤ 1) :
    ∃ α : Fin m → ℤ, (∃ a, α a ≠ 0) ∧
      (∀ a, |α a| ≤ ((m - 1).factorial : ℤ)) ∧
      (∀ p : ι, ∑ a : Fin m, α a * v a p = 0) := by
  classical
  let vQ : Fin m → (ι → ℚ) := fun a p => (v a p : ℚ)
  have hnot_univ : ¬ LinearIndependent ℚ (fun a : (Finset.univ : Finset (Fin m)) => vQ a.1) := by
    intro hli
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    rw [Fintype.card_coe, Finset.card_univ, Fintype.card_fin,
        Module.finrank_fintype_fun_eq_card ℚ] at hcard
    omega
  let depSets : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun I => ¬ LinearIndependent ℚ (fun a : I => vQ a.1))
  have hdep_ne : depSets.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_univ⟩⟩
  rcases Finset.exists_min_image depSets Finset.card hdep_ne with ⟨I, hI_mem, hI_min⟩
  have hI_dep : ¬ LinearIndependent ℚ (fun a : I => vQ a.1) := (Finset.mem_filter.mp hI_mem).2
  have hI_ne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hI_dep (linearIndependent_empty_type)
  rcases hI_ne with ⟨a₀, ha₀⟩
  let I' := I.erase a₀
  have hI'_card : I'.card < I.card := Finset.card_erase_lt_of_mem ha₀
  have hI'_li : LinearIndependent ℚ (fun a : I' => vQ a.1) := by
    by_contra hdep'
    have hmem' : I' ∈ depSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep'⟩
    have hle := hI_min I' hmem'
    omega
  have hv_mem_span : vQ a₀ ∈ Submodule.span ℚ (Set.range (fun a : I' => vQ a.1)) := by
    by_contra hnot_mem
    apply hI_dep
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have ha₀_eq : g ⟨a₀, ha₀⟩ = 0 := by
      by_contra hg0
      apply hnot_mem
      have hsplit : ∑ a : I, g a • vQ a.1 =
          g ⟨a₀, ha₀⟩ • vQ a₀ + ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1 := by
        rw [Finset.univ_eq_attach, Finset.univ_eq_attach]
        have h1 : ∀ f : I → (ι → ℚ), ∑ a ∈ I.attach, f a =
            f ⟨a₀, ha₀⟩ + ∑ a ∈ I'.attach, f ⟨a.1, Finset.mem_of_mem_erase a.2⟩ := by
          intro f
          rw [← Finset.add_sum_erase I.attach f (Finset.mem_attach I ⟨a₀, ha₀⟩)]
          congr 1
          symm
          refine Finset.sum_bij (fun a _ => ⟨a.1, Finset.mem_of_mem_erase a.2⟩) ?_ ?_ ?_ ?_
          · intro a _
            rw [Finset.mem_erase]
            exact ⟨fun h => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩
          · intro a1 _ a2 _ h
            have h' := congrArg (fun x : I => x.1) h
            exact Subtype.ext h'
          · intro b hb
            rw [Finset.mem_erase] at hb
            have hne : b.1 ≠ a₀ := fun h => hb.1 (Subtype.ext h)
            exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hne, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩
          · intro _ _
            rfl
        exact h1 (fun a => g a • vQ a.1)
      rw [hsplit] at hg
      have hcomb : vQ a₀ = ∑ a : I', (-(g ⟨a₀, ha₀⟩)⁻¹ * g ⟨a.1, Finset.mem_of_mem_erase a.2⟩) • vQ a.1 := by
        have hneg : g ⟨a₀, ha₀⟩ • vQ a₀ =
            - ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1 :=
          eq_neg_of_add_eq_zero_left hg
        calc vQ a₀ = (g ⟨a₀, ha₀⟩)⁻¹ • (g ⟨a₀, ha₀⟩ • vQ a₀) := by
              rw [inv_smul_smul₀ hg0]
          _ = (g ⟨a₀, ha₀⟩)⁻¹ • (- ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1) := by
              rw [hneg]
          _ = ∑ a : I', (-(g ⟨a₀, ha₀⟩)⁻¹ * g ⟨a.1, Finset.mem_of_mem_erase a.2⟩) • vQ a.1 := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [smul_smul, neg_mul, neg_smul]
      rw [hcomb]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hg' : ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1 = 0 := by
      have hsplit : ∑ a : I, g a • vQ a.1 =
          g ⟨a₀, ha₀⟩ • vQ a₀ + ∑ a : I', g ⟨a.1, Finset.mem_of_mem_erase a.2⟩ • vQ a.1 := by
        rw [Finset.univ_eq_attach, Finset.univ_eq_attach]
        rw [← Finset.add_sum_erase I.attach _ (Finset.mem_attach I ⟨a₀, ha₀⟩)]
        congr 1
        symm
        refine Finset.sum_bij (fun a _ => ⟨a.1, Finset.mem_of_mem_erase a.2⟩) ?_ ?_ ?_ ?_
        · intro a _
          rw [Finset.mem_erase]
          exact ⟨fun h => (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩
        · intro a1 _ a2 _ h
          have h' := congrArg (fun x : I => x.1) h
          exact Subtype.ext h'
        · intro b hb
          rw [Finset.mem_erase] at hb
          have hne : b.1 ≠ a₀ := fun h => hb.1 (Subtype.ext h)
          exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hne, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩
        · intro _ _
          rfl
      rw [hsplit, ha₀_eq, zero_smul, zero_add] at hg
      exact hg
    have hall' := Fintype.linearIndependent_iff.mp hI'_li (fun a => g ⟨a.1, Finset.mem_of_mem_erase a.2⟩) hg'
    intro a
    by_cases h : a.1 = a₀
    · have : a = ⟨a₀, ha₀⟩ := Subtype.ext h
      rw [this, ha₀_eq]
    · exact hall' ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem_span
  rcases hv_mem_span with ⟨c, hc_eq⟩
  rcases exists_cols_det_ne_zero (fun a : I' => vQ a.1) hI'_li with ⟨cols, hPQ_det⟩
  let P : Matrix I' I' ℤ := Matrix.of (fun a b => v a.1 (cols b))
  let PQ : Matrix I' I' ℚ := Matrix.of (fun a b => vQ a.1 (cols b))
  have hPQ_map : P.map (Int.castRingHom ℚ) = PQ := by
    ext a b
    rfl
  have hP_det_cast : (P.det : ℚ) = PQ.det := by
    rw [← hPQ_map]
    exact RingHom.map_det (Int.castRingHom ℚ) P
  have hP_det_ne : P.det ≠ 0 := by
    intro h0
    apply hPQ_det
    rw [← hP_det_cast, h0, Int.cast_zero]
  let rhs : I' → ℤ := fun b => v a₀ (cols b)
  let rhsQ : I' → ℚ := fun b => (rhs b : ℚ)
  let d : I' → ℤ := fun a => (Pᵀ.cramer rhs) a
  have hd_eq : ∀ a : I', (d a : ℚ) = (P.det : ℚ) * c a := by
    have hvec : c ᵥ* PQ = rhsQ := by
      ext b
      have hb := congrFun hc_eq (cols b)
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        PQ, Matrix.of_apply, rhsQ, rhs, vQ] at hb ⊢
      exact hb
    have hmul : rhsQ ᵥ* PQ.adjugate = PQ.det • c := by
      calc rhsQ ᵥ* PQ.adjugate = (c ᵥ* PQ) ᵥ* PQ.adjugate := by rw [hvec]
        _ = c ᵥ* (PQ * PQ.adjugate) := Matrix.vecMul_vecMul _ _ _
        _ = c ᵥ* (PQ.det • (1 : Matrix I' I' ℚ)) := by rw [Matrix.mul_adjugate]
        _ = PQ.det • (c ᵥ* 1) := Matrix.vecMul_smul _ _ _
        _ = PQ.det • c := by rw [Matrix.vecMul_one]
    intro a
    have ha := congrFun hmul a
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at ha
    rw [hP_det_cast, ← ha]
    have hd_adj : d a = ∑ b : I', rhs b * P.adjugate b a := by
      dsimp only [d]
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Matrix.adjugate_transpose, Matrix.transpose_apply, mul_comm]
    rw [hd_adj, Int.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Int.cast_mul]
    congr 1
    have hadj_map : P.adjugate.map (Int.castRingHom ℚ) = PQ.adjugate := by
      rw [← hPQ_map]
      exact RingHom.map_adjugate (Int.castRingHom ℚ) P
    have := congrFun (congrFun hadj_map b) a
    simpa [Matrix.map_apply] using this
  have hI'_le : I'.card ≤ m - 1 := by
    have hsub : I' ⊆ Finset.univ.erase a₀ := Finset.erase_subset_erase a₀ (Finset.subset_univ I)
    calc I'.card ≤ (Finset.univ.erase a₀).card := Finset.card_le_card hsub
      _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
  have hfac_le : ((Fintype.card I').factorial : ℤ) ≤ ((m - 1).factorial : ℤ) := by
    rw [Fintype.card_coe]
    exact_mod_cast Nat.factorial_le hI'_le
  let α : Fin m → ℤ := fun a =>
    if a = a₀ then P.det else if h : a ∈ I' then - d ⟨a, h⟩ else 0
  refine ⟨α, ⟨a₀, by simp [α, hP_det_ne]⟩, ?_, ?_⟩
  · intro a
    dsimp only [α]
    split_ifs with h1 h2
    · exact le_trans (abs_det_le_factorial P (fun i j => hv i.1 (cols j))) hfac_le
    · rw [abs_neg]
      dsimp only [d]
      rw [Matrix.cramer_apply]
      have hupd : ∀ i j : I', |(Pᵀ.updateCol ⟨a, h2⟩ rhs) i j| ≤ 1 := by
        intro i j
        by_cases hj : j = ⟨a, h2⟩
        · subst hj
          rw [Matrix.updateCol_self]
          exact hv a₀ (cols i)
        · rw [Matrix.updateCol_ne hj]
          exact hv j.1 (cols i)
      exact le_trans (abs_det_le_factorial _ hupd) hfac_le
    · rw [abs_zero]
      exact Nat.cast_nonneg _
  · intro p
    have hsplit : ∑ a : Fin m, α a * v a p =
        P.det * v a₀ p + ∑ a : I', (- d a) * v a.1 p := by
      have h1 : ∑ a : Fin m, α a * v a p = ∑ a ∈ I, α a * v a p := by
        refine (Finset.sum_subset (Finset.subset_univ I) ?_).symm
        intro a _ haI
        have hne0 : a ≠ a₀ := fun h => haI (h ▸ ha₀)
        have hne' : a ∉ I' := fun h => haI (Finset.mem_of_mem_erase h)
        simp [α, hne0, hne']
      rw [h1, ← Finset.add_sum_erase I _ ha₀]
      congr 1
      · simp [α]
      · rw [← Finset.sum_attach (s := I')]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hne0 : a.1 ≠ a₀ := (Finset.mem_erase.mp a.2).1
        simp [α, hne0, a.2]
    rw [hsplit]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, Int.cast_add, Int.cast_mul, Int.cast_sum]
    have hsum_cast : ∑ a : I', (((- d a) * v a.1 p : ℤ) : ℚ) =
        ∑ a : I', -((P.det : ℚ) * c a) * (v a.1 p : ℚ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Int.cast_mul, Int.cast_neg, hd_eq a]
    rw [hsum_cast]
    have hp := congrFun hc_eq p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vQ] at hp
    calc (P.det : ℚ) * (v a₀ p : ℚ) + ∑ a : I', -((P.det : ℚ) * c a) * (v a.1 p : ℚ)
        = (P.det : ℚ) * ((v a₀ p : ℚ) - ∑ a : I', c a * (v a.1 p : ℚ)) := by
          rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [hp, sub_self, mul_zero]

end L_lib_2671

end PEqualNP.Outside.L_pcx_655.Library

namespace PEqualNP.Outside.L_pcx_655.Library

open SimpleGraph Finset
open L_pcx_649_aux
open scoped BigOperators Classical

def erased {V X : Type*} (G : SimpleGraph V) (e : X → Finset (Sym2 V)) (D : Finset X) :=
  G.deleteEdges {a | ∃ i ∈ D, a ∈ e i}

noncomputable def signature {V X : Type*} [Fintype X]
    (G : SimpleGraph V) (e : X → Finset (Sym2 V)) (o v : V) : Finset X :=
  univ.filter fun i => ¬ (erased G e {i}).Reachable o v

theorem path_survives {V : Type*} {G : SimpleGraph V} (t : G.IsTree)
    {o v : V} (p : G.Walk o v) (hp : p.IsPath) (B : Set (Sym2 V)) :
    (G.deleteEdges B).Reachable o v ↔ ∀ a ∈ p.edges, a ∉ B := by
  classical
  constructor
  · intro hr
    obtain ⟨q,hq,_⟩ := hr.exists_path_of_dist
    have inc := G.deleteEdges_le B
    have heq := (t.existsUnique_path o v).unique (hq.mapLe inc) hp
    intro a ha
    have hqa : a ∈ q.edges := by
      rw [← heq, Walk.edges_mapLe_eq_edges] at ha
      exact ha
    have h := q.edges_subset_edgeSet hqa
    rw [SimpleGraph.edgeSet_deleteEdges] at h
    exact h.2
  · intro ha
    exact (p.toDeleteEdges B ha).reachable

theorem erased_reach {V X : Type*} [Fintype X] {G : SimpleGraph V} (t : G.IsTree)
    (e : X → Finset (Sym2 V)) (o v : V) (D : Finset X) :
    (erased G e D).Reachable o v ↔ Disjoint (signature G e o v) D := by
  classical
  obtain ⟨p,hp,_⟩ := t.connected.exists_path_of_dist o v
  have char (S : Finset X) : (erased G e S).Reachable o v ↔
      ∀ a ∈ p.edges, ¬ ∃ i ∈ S, a ∈ e i := path_survives t p hp _
  simp only [char, Finset.disjoint_left,signature,mem_filter,mem_univ,true_and,mem_singleton]
  aesop

theorem erased_dist {V X : Type*} {G : SimpleGraph V} (t : G.IsTree)
    (e : X → Finset (Sym2 V)) (D : Finset X) {o v : V} (r : (erased G e D).Reachable o v) :
    (erased G e D).dist o v = G.dist o v := by
  obtain ⟨p,hp,len⟩ := t.connected.exists_path_of_dist o v
  obtain ⟨q,hq,lq⟩ := r.exists_path_of_dist
  have inc : erased G e D ≤ G := G.deleteEdges_le _
  have eq := (t.existsUnique_path o v).unique (hq.mapLe inc) hp
  calc
    _ = q.length := lq.symm
    _ = (q.mapLe inc).length := (q.length_mapLe inc).symm
    _ = _ := by rw [eq,len]

def Fits {n : ℕ} {X : Type*} [Fintype X] (d : ℕ) (H : Fin n → ℤ) (o : Fin n)
    (e : X → Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) : Prop :=
  G.IsTree ∧ (∀ i, e i ⊆ G.edgeFinset) ∧ (∀ v z, G.Adj v z → |H v - H z| = 1) ∧
    ∀ v, (signature G e o v).card ≤ d

def lang {n : ℕ} {X : Type*} (H : Fin n → ℤ) (o : Fin n)
    (e : X → Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) (D : Finset X) :=
  K646.oneTrace (erased G e D) H o

noncomputable def weighted {V X : Type*} [Fintype V]
    (s : V → Finset X) (f : V → ℕ) (D : Finset X) : ℕ :=
  (univ.filter fun v => Disjoint (s v) D).sum f

theorem word_formula {n : ℕ} {X : Type*} [Fintype X] {d H o e}
    {G : SimpleGraph (Fin n)} (h : Fits (X := X) d H o e G) (D : Finset X) (w : List Bool) (b : ℕ) :
    lang H o e G D w b ↔ weighted (signature G e o) (K649C.unitCost G H o w) D ≤ b := by
  apply (K649C.word_price (erased G e D) G H o (fun x y a => h.2.2.1 x y (SimpleGraph.deleteEdges_adj.mp a).1)
    (fun _ r => erased_dist h.1 e D r) w b).trans
  simp only [weighted,erased_reach h.1 e]

theorem cost_eq {n : ℕ} {G J : SimpleGraph (Fin n)} {H : Fin n → ℤ} {o v z : Fin n}
    (w : List Bool) (hd : G.dist o v = J.dist o z) (hh : H v = H z) :
    K649C.unitCost G H o w v = K649C.unitCost J H o w z := by
  simp only [K649C.unitCost,King633.label,hd,hh]

noncomputable def columns (X : Type*) [Fintype X] (d : ℕ) : Finset (Finset X) :=
  univ.filter fun S => S.card ≤ d

def Spans {X : Type*} [Fintype X] (d : ℕ) (Q : Finset (Finset X)) : Prop :=
  ∀ c : Finset X → ℤ, (∀ D ∈ insert (∅ : Finset X) Q,
    ((columns X d).filter fun S => Disjoint S D).sum c = 0) → ∀ S ∈ columns X d, c S = 0

noncomputable def mass {V X : Type*} [Fintype V] (s : V → Finset X)
    (f : V → ℕ) (S : Finset X) : ℕ := (univ.filter fun v => s v = S).sum f

theorem group_sum {V X : Type*} [Fintype V] [Fintype X] {d : ℕ}
    (s : V → Finset X) (hs : ∀ v, (s v).card ≤ d) (f : V → ℕ) (D : Finset X) :
    ((columns X d).filter fun S => Disjoint S D).sum (mass s f) = weighted s f D := by
  classical
  let kept := univ.filter fun v => Disjoint (s v) D
  let good := (columns X d).filter fun S => Disjoint S D
  have maps : ∀ v ∈ kept, s v ∈ good := by
    intro v hv
    exact mem_filter.mpr ⟨by simp [columns,hs],(mem_filter.mp hv).2⟩
  change good.sum (mass s f) = kept.sum f
  rw [← Finset.sum_fiberwise_of_maps_to maps f]
  apply Finset.sum_congr rfl
  intro S hS
  unfold mass
  congr 1
  ext v
  simp only [kept,mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hS).2,h⟩,And.right⟩

theorem sufficient {n : ℕ} {X : Type*} [Fintype X] {d H o e} {G J : SimpleGraph (Fin n)}
    (g : Fits (X := X) d H o e G) (j : Fits d H o e J)
    (dist : ∀ v, G.dist o v = J.dist o v) {Q : Finset (Finset X)} (hq : Spans d Q)
    (panel : ∀ D ∈ Q, lang H o e G D = lang H o e J D) (D : Finset X) :
    lang H o e G D = lang H o e J D := by
  classical
  funext w b
  apply propext
  rw [word_formula g, word_formula j]
  let f := K649C.unitCost G H o w
  have fj : K649C.unitCost J H o w = f := funext fun v => cost_eq w (dist v).symm rfl
  rw [fj]
  let s := signature G e o
  let t := signature J e o
  let c := fun S => (mass s f S : ℤ) - mass t f S
  have kernel (D' : Finset X) : (((columns X d).filter fun S => Disjoint S D').sum c = 0) ↔
      weighted s f D' = weighted t f D' := by
    simp only [c,Finset.sum_sub_distrib,← Nat.cast_sum,group_sum s g.2.2.2,group_sum t j.2.2.2,
      sub_eq_zero,Nat.cast_inj]
  have zero := hq c (by
    intro D' hD
    apply (kernel D').mpr
    rcases mem_insert.mp hD with rfl | hD
    · simp [weighted]
    · have agree (a : ℕ) := congrFun (congrFun (panel D' hD) w) a
      have test (a : ℕ) : weighted s f D' ≤ a ↔ weighted t f D' ≤ a := by
        simpa only [fj] using
          (word_formula g D' w a).symm.trans ((iff_of_eq (agree a)).trans (word_formula j D' w a))
      exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl))
  rw [(kernel D).mp (Finset.sum_eq_zero fun S hS => zero S (mem_filter.mp hS).1)]

section Rooted

variable {V Y : Type*} [Fintype V] [Fintype Y] (E : Unit ⊕ Y ≃ V)

def origin := E (Sum.inl ())
def child (y : Y) := E (Sum.inr y)
def edge (p : Y → V) (y : Y) := Sym2.mk (child E y) (p y)
def graph (p : Y → V) := SimpleGraph.fromEdgeSet (Set.range (edge E p))

variable {p : Y → V} {r : V → ℕ}

theorem edge_inj (up : ∀ y, r (child E y) = r (p y) + 1) : Function.Injective (edge E p) := by
  intro a b hab
  rcases Sym2.eq_iff.mp hab with ⟨ha,_⟩ | ⟨ha,hb⟩
  · exact Sum.inr.inj (E.injective ha)
  · have u := up a
    have v := up b
    rw [ha,hb] at u
    omega

theorem parent_adj (up : ∀ y, r (child E y) = r (p y) + 1) (y : Y) :
    (graph E p).Adj (child E y) (p y) := by
  refine (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨y,rfl⟩,?_⟩
  intro eq
  have h := up y
  rw [eq] at h
  omega

theorem adj_cases {x z : V} (adj : (graph E p).Adj x z) :
    ∃ y, (child E y = x ∧ p y = z) ∨ (child E y = z ∧ p y = x) := by
  obtain ⟨y,h⟩ := ((SimpleGraph.fromEdgeSet_adj _).mp adj).1
  exact ⟨y,Sym2.eq_iff.mp h⟩

theorem rooted_geom (r0 : r (origin E) = 0) (up : ∀ y, r (child E y) = r (p y) + 1) :
    (graph E p).IsTree ∧ ∀ v, (graph E p).dist (origin E) v = r v := by
  classical
  have path (v : V) : ∃ w : (graph E p).Walk (origin E) v, w.length = r v := by
    induction hk0 : r v using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      obtain ⟨a,rfl⟩ := E.surjective v
      rcases a with u | y
      · cases u
        exact ⟨.nil,r0.symm.trans hk0⟩
      · change r (child E y) = k at hk0
        have hk : r (p y) < k := by have := up y; omega
        obtain ⟨w,hw⟩ := ih _ hk (p y) rfl
        have adj : (graph E p).Adj (p y) (child E y) := (parent_adj E up y).symm
        exact ⟨w.concat adj,(w.length_concat adj).trans ((congrArg (·+1) hw).trans ((up y).symm.trans hk0))⟩
  have connected : (graph E p).Connected := by
    letI : Nonempty V := ⟨origin E⟩
    exact ⟨fun x z => (path x).choose.reachable.symm.trans (path z).choose.reachable⟩
  constructor
  · apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨connected,?_⟩
    have allEdges : (graph E p).edgeFinset = univ.image (edge E p) := by
      ext a
      obtain ⟨x,z⟩ := a
      rw [mem_edgeFinset,mem_edgeSet,mem_image]
      constructor
      · intro a
        obtain ⟨y,hy⟩ := ((fromEdgeSet_adj _).mp a).1
        exact ⟨y,mem_univ _,hy⟩
      · rintro ⟨y,_,hy⟩
        rcases Sym2.eq_iff.mp hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact parent_adj E up y
        · exact (parent_adj E up y).symm
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,allEdges,card_image_of_injective _ (edge_inj E up)]
    simpa [Nat.card_eq_fintype_card,Nat.add_comm] using Fintype.card_congr E
  · intro v
    have bound {x z : V} (w : (graph E p).Walk x z) : r z ≤ r x + w.length := by
      induction w with
      | nil => simp
      | @cons x y z adj w ih =>
        have step : r y ≤ r x + 1 := by
          obtain ⟨a,⟨ha,hb⟩ | ⟨ha,hb⟩⟩ := adj_cases E adj
          · rw [← ha,← hb,up]; omega
          · rw [← ha,← hb,up]
        simp only [Walk.length_cons]
        omega
    obtain ⟨w,h⟩ := path v
    obtain ⟨q,_,hq⟩ := connected.exists_path_of_dist (origin E) v
    exact le_antisymm ((graph E p).dist_le w |>.trans_eq h) (by simpa [r0,hq] using bound q)

theorem rooted_reach {X : Type*} (e : X → Finset (Sym2 V)) (s : V → Finset X)
    (s0 : s (origin E) = ∅) (up : ∀ y, r (child E y) = r (p y) + 1)
    (step : ∀ y i, i ∈ s (child E y) ↔ i ∈ s (p y) ∨ edge E p y ∈ e i)
    (D : Finset X) (v : V) :
    (erased (graph E p) e D).Reachable (origin E) v ↔ Disjoint (s v) D := by
  classical
  have go (y : Y) (a : (erased (graph E p) e D).Adj (child E y) (p y)) :
      Disjoint (s (child E y)) D ↔ Disjoint (s (p y)) D := by
    have free := (SimpleGraph.deleteEdges_adj.mp a).2
    simp only [Finset.disjoint_left]
    constructor
    · exact fun h i hi => h ((step y i).mpr (Or.inl hi))
    · intro h i hi hd
      rcases (step y i).mp hi with hp | he
      · exact h hp hd
      · exact free ⟨i,hd,he⟩
  constructor
  · rintro ⟨w⟩
    have along {a b : V} (q : (erased (graph E p) e D).Walk a b) :
        Disjoint (s a) D → Disjoint (s b) D := by
      induction q with
      | nil => exact id
      | cons adj _ ih =>
        obtain ⟨y,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := adj_cases E (SimpleGraph.deleteEdges_adj.mp adj).1
        · exact fun h => ih ((go y adj).mp h)
        · exact fun h => ih ((go y adj.symm).mpr h)
    exact along w (by simp [s0])
  · intro hv
    induction hk0 : r v using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      obtain ⟨a,rfl⟩ := E.surjective v
      rcases a with u | y
      · cases u; exact .rfl
      · change Disjoint (s (child E y)) D at hv
        have parentOK : Disjoint (s (p y)) D :=
          disjoint_left.mpr fun i hi => disjoint_left.mp hv ((step y i).mpr (Or.inl hi))
        have hk : r (p y) < k := by change r (child E y) = k at hk0; have := up y; omega
        apply (ih _ hk (p y) parentOK rfl).trans
        apply SimpleGraph.Adj.reachable
        apply SimpleGraph.Adj.symm
        apply SimpleGraph.deleteEdges_adj.mpr
        refine ⟨parent_adj E up y,?_⟩
        rintro ⟨i,hi,he⟩
        exact disjoint_left.mp hv ((step y i).mpr (Or.inr he)) hi

end Rooted

abbrev Col (X : Type*) [Fintype X] (d : ℕ) := ↥(columns X d)
abbrev Pieces (A : Type*) (d : ℕ) (L : Type*) := (A × Fin d) ⊕ L

section Arms

variable {X V L : Type*} [Fintype X] [Fintype L] [Fintype V] {d : ℕ}

theorem col_size (S : Col X d) : S.val.card ≤ d := (mem_filter.mp S.property).2

noncomputable def key (hd : 0 < d) (S : Col X d) (i : X) : Fin d :=
  if hi : i ∈ S.val then
    Fin.castLE (show Fintype.card ↥S.val ≤ d by simpa using col_size S) (Fintype.equivFin ↥S.val ⟨i,hi⟩)
  else ⟨0,hd⟩

theorem key_inj (hd : 0 < d) {S : Col X d} {i j : X} (hi : i ∈ S.val) (hj : j ∈ S.val)
    (h : key hd S i = key hd S j) : i = j := by
  simp only [key,dif_pos hi,dif_pos hj,Fin.castLE_inj] at h
  exact congrArg Subtype.val ((Fintype.equivFin ↥S.val).injective h)

variable (E : Unit ⊕ Pieces (Col X d) d L ≃ V)

def atLevel (S : Col X d) : Fin (d+1) → V :=
  Fin.cases (origin E) fun j => child E (.inl (S,j))

def parent (f : L → Col X d) : Pieces (Col X d) d L → V :=
  Sum.elim (fun a => atLevel E a.1 a.2.castSucc) (fun l => atLevel E (f l) (Fin.last d))

def depth (v : V) : ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun a => a.2.val + 1) (fun _ => d+1)) (E.symm v)

def height (v : V) : ℤ := (depth E v % 2 : ℕ)

theorem depth_level (S : Col X d) (k : Fin (d+1)) : depth E (atLevel E S k) = k.val := by
  cases k using Fin.cases with
  | zero => simp [atLevel,depth,origin]
  | succ j => simp [atLevel,depth,child]

theorem growth (f : L → Col X d) (y : Pieces (Col X d) d L) :
    depth E (child E y) = depth E (parent E f y) + 1 := by
  rcases y with ⟨S,j⟩ | l <;> simp only [parent,Sum.elim_inl,Sum.elim_inr,depth_level] <;>
    simp [depth,child]

noncomputable def profile (hd : 0 < d) (f : L → Col X d) (v : V) : Finset X :=
  Sum.elim (fun _ => ∅)
    (Sum.elim (fun a => a.1.val.filter fun i => (key hd a.1 i).val < a.2.val+1)
      (fun l => (f l).val)) (E.symm v)

theorem profile_level (hd : 0 < d) (f : L → Col X d) (S : Col X d) (k : Fin (d+1)) :
    profile E hd f (atLevel E S k) = S.val.filter (fun i => (key hd S i).val < k.val) := by
  cases k using Fin.cases with
  | zero => simp [profile,atLevel,origin]
  | succ j => simp [profile,atLevel,child]

def gate (S : Col X d) (j : Fin d) :=
  Sym2.mk (child E (.inl (S,j))) (atLevel E S j.castSucc)

noncomputable def bundle (hd : 0 < d) (i : X) : Finset (Sym2 V) :=
  (univ.filter (fun S : Col X d => i ∈ S.val)).image (fun S => gate E S (key hd S i))

theorem mem_bundle (hd : 0 < d) (f : L → Col X d) (y : Pieces (Col X d) d L) (i : X) :
    edge E (parent E f) y ∈ bundle E hd i ↔
      ∃ S : Col X d, i ∈ S.val ∧ y = Sum.inl (S,key hd S i) := by
  constructor
  · intro h
    obtain ⟨S,hS,he⟩ := mem_image.mp h
    exact ⟨S,(mem_filter.mp hS).2,(edge_inj E (growth E f) (a₁ := .inl (S,key hd S i)) he).symm⟩
  · rintro ⟨S,hi,rfl⟩
    exact mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem profile_step (hd : 0 < d) (f : L → Col X d) (y : Pieces (Col X d) d L) (i : X) :
    i ∈ profile E hd f (child E y) ↔
    i ∈ profile E hd f (parent E f y) ∨ edge E (parent E f) y ∈ bundle E hd i := by
  rw [mem_bundle E hd f]
  rcases y with ⟨S,j⟩ | l
  · simp only [parent,Sum.elim_inl,profile_level]
    simp only [profile,child,Equiv.symm_apply_apply,Sum.elim_inl,
      Sum.elim_inr,mem_filter,Fin.val_castSucc,Sum.inl.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨hi,hk⟩
      by_cases eq : j = key hd S i
      · exact Or.inr ⟨S,hi,rfl,eq⟩
      · exact Or.inl ⟨hi,by have := Fin.val_injective.ne eq; omega⟩
    · rintro (⟨hi,hk⟩ | ⟨_,hi,rfl,rfl⟩)
      · exact ⟨hi,by omega⟩
      · exact ⟨hi,by omega⟩
  · simp only [parent,Sum.elim_inr,profile_level]
    simp [profile,child,(key hd (f l) i).isLt]

theorem induced_profile (hd : 0 < d) (f : L → Col X d) (v : V) :
    signature (graph E (parent E f)) (bundle E hd) (origin E) v = profile E hd f v := by
  ext i
  simp only [signature,mem_filter,mem_univ,true_and,rooted_reach E (bundle E hd) (profile E hd f)
    (by simp [profile,origin]) (growth E f) (profile_step E hd f),Finset.disjoint_singleton_right,not_not]

theorem geometry (f : L → Col X d) :
    (graph E (parent E f)).IsTree ∧ ∀ v, (graph E (parent E f)).dist (origin E) v = depth E v :=
  rooted_geom E (by simp [depth,origin]) (growth E f)

theorem model_fits {n : ℕ} (T : Unit ⊕ Pieces (Col X d) d L ≃ Fin n)
    (hd : 0 < d) (f : L → Col X d) :
    Fits d (height T) (origin T) (bundle T hd) (graph T (parent T f)) := by
  classical
  refine ⟨(geometry T f).1,?_,?_,?_⟩
  · intro i a ha
    simp only [bundle,Finset.mem_image] at ha
    obtain ⟨S,_,rfl⟩ := ha
    exact mem_edgeFinset.mpr (parent_adj T (growth T f) (.inl (S,key hd S i)))
  · intro v z adj
    obtain ⟨y,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := adj_cases T adj <;>
      unfold height <;> rw [growth T f y, abs_eq (by decide : (0 : ℤ) ≤ 1)] <;> omega
  · intro v
    rw [induced_profile T hd f]
    obtain ⟨a,rfl⟩ := T.surjective v
    rcases a with u | ⟨S,j⟩ | l
    · simp [profile]
    · simp only [profile,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
      exact (card_le_card (filter_subset _ _)).trans (col_size S)
    · simpa [profile] using col_size (f l)

theorem bundle_properties (hd : 0 < d) (f : L → Col X d) :
    (∀ i j, i ≠ j → Disjoint (bundle E hd i) (bundle E hd j)) ∧
    ∀ i, (bundle E hd i).card = ((columns X d).filter fun S => i ∈ S).card := by
  have inj := edge_inj E (growth E f)
  constructor
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro a hi hj
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
    obtain ⟨P,hp,eq⟩ := mem_image.mp hj
    have eq' := Sum.inl.inj (inj (a₁ := .inl (P,key hd P j)) (a₂ := .inl (S,key hd S i)) eq)
    obtain ⟨rfl,hk⟩ := Prod.mk.inj eq'
    exact ne (key_inj hd (mem_filter.mp hs).2 (mem_filter.mp hp).2 hk.symm)
  · intro i
    have one : Function.Injective (fun S : Col X d => gate E S (key hd S i)) := by
      intro S P he
      exact congrArg Prod.fst (Sum.inl.inj (inj (a₁ := .inl (S,key hd S i)) (a₂ := .inl (P,key hd P i)) he))
    rw [bundle,card_image_of_injective _ one]
    apply card_bij (fun S _ => S.val)
    · intro S hS
      exact mem_filter.mpr ⟨S.property,(mem_filter.mp hS).2⟩
    · exact fun _ _ _ _ => Subtype.ext
    · intro S hS
      exact ⟨⟨S,(mem_filter.mp hS).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hS).2⟩,rfl⟩

end Arms

section Algebra

variable {A R : Type*} [Fintype A] [Fintype R]

noncomputable def pairing (c : A → ℤ) : (A → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ a, (c a : ℚ) * x a
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' k x := by simp [Finset.mul_sum,mul_left_comm]

theorem bounded_kernel (M : R → A → ℤ) (hm : ∀ j a, |M j a| ≤ 1)
    (c : A → ℤ) (hne : ∃ a, c a ≠ 0) (hc : ∀ j, ∑ a, c a * M j a = 0) :
    ∃ g : A → ℤ, (∃ a, g a ≠ 0) ∧ (∀ a, |g a| ≤ ((Fintype.card A).factorial : ℤ)) ∧
      ∀ j, ∑ a, g a * M j a = 0 := by
  classical
  let row (j : R) (a : A) : ℚ := M j a
  have eval (z : A → ℤ) (j : R) :
      pairing z (row j) = ((∑ a, z a * M j a : ℤ) : ℚ) := by
    simp [pairing,row]
  have inker : Submodule.span ℚ (Set.range row) ≤ LinearMap.ker (pairing c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change pairing c (row j) = 0
    rw [eval,hc,Int.cast_zero]
  have proper : Submodule.span ℚ (Set.range row) ≠ ⊤ := by
    intro top
    obtain ⟨a,ha⟩ := hne
    have inside : Pi.single a (1 : ℚ) ∈ Submodule.span ℚ (Set.range row) := by rw [top]; trivial
    have test := LinearMap.mem_ker.mp (inker inside)
    have reduced : pairing c (Pi.single a (1 : ℚ)) = (c a : ℚ) := by
      change (∑ i, (c i : ℚ) * (Pi.single a (1 : ℚ) : A → ℚ) i) = _
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    rw [reduced] at test
    exact ha (by exact_mod_cast test)
  obtain ⟨K,sel,inj,hs,li⟩ := exists_linearIndependent' ℚ row
  letI : Finite K := Finite.of_injective sel inj
  letI : Fintype K := Fintype.ofFinite K
  have small : Fintype.card K < Fintype.card A := by
    rw [← finrank_span_eq_card li,hs]
    simpa using Submodule.finrank_lt proper
  let e := Fintype.equivFin A
  obtain ⟨b,nonzero,bound,ann⟩ := L_lib_2671.exists_bounded_int_dep
    small (fun i k => M (sel k) (e.symm i)) (fun _ _ => hm _ _)
  let g := fun a => b (e a)
  obtain ⟨i,hi⟩ := nonzero
  refine ⟨g,⟨e.symm i,by simpa [g] using hi⟩,?_,?_⟩
  · intro a
    apply (bound (e a)).trans
    exact_mod_cast Nat.factorial_le (Nat.sub_le (Fintype.card A) 1)
  · have ker : Submodule.span ℚ (Set.range row) ≤ LinearMap.ker (pairing g) := by
      rw [← hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change pairing g (row (sel k)) = 0
      rw [eval]
      have tot : ∑ a, g a * M (sel k) a = 0 := by
        rw [← Equiv.sum_comp e.symm _]
        simpa [g] using ann k
      simp [tot]
    intro j
    have h := LinearMap.mem_ker.mp (ker (Submodule.subset_span (Set.mem_range_self j)))
    rw [eval] at h
    exact_mod_cast h

end Algebra

noncomputable def rowSum {X : Type*} [Fintype X] {d : ℕ} {T : Type*} [AddCommMonoid T]
    (v : Col X d → T) (D : Finset X) : T := (univ.filter fun S : Col X d => Disjoint S.val D).sum v

theorem rowSum_raw {X : Type*} [Fintype X] {d : ℕ} (v : Finset X → ℤ) (D : Finset X) :
    rowSum (fun S : Col X d => v S.val) D = ((columns X d).filter fun S => Disjoint S D).sum v := by
  classical
  apply Finset.sum_bij (fun S _ => S.val)
  · intro S h
    exact mem_filter.mpr ⟨S.property,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro S h
    exact ⟨⟨S,(mem_filter.mp h).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
  · exact fun _ _ => rfl

theorem make_kernel {X : Type*} [Fintype X] {d : ℕ} {Q : Finset (Finset X)} (no : ¬ Spans d Q) :
    ∃ g : Col X d → ℤ, (∃ S, g S ≠ 0) ∧
      (∀ S, |g S| ≤ ((columns X d).card.factorial : ℤ)) ∧
      ∀ D ∈ insert (∅ : Finset X) Q, rowSum g D = 0 := by
  classical
  unfold Spans at no
  push_neg at no
  obtain ⟨c,kill,S,hS,ne⟩ := no
  let R := ↥(insert (∅ : Finset X) Q)
  let M (j : R) (a : Col X d) : ℤ := if Disjoint a.val j.val then 1 else 0
  have eval (z : Col X d → ℤ) (j : R) : ∑ a, z a * M j a = rowSum z j.val := by
    simp only [rowSum,Finset.sum_filter,M,mul_ite,mul_one,mul_zero]
  obtain ⟨g,nonzero,bound,ann⟩ := bounded_kernel M (by intro j a; simp only [M]; split <;> norm_num)
    (fun a => c a.val) ⟨⟨S,hS⟩,ne⟩ (fun j => (eval _ j).trans ((rowSum_raw c j.val).trans (kill _ j.property)))
  refine ⟨g,nonzero,?_,fun D hD => (eval g ⟨D,hD⟩).symm.trans (ann ⟨D,hD⟩)⟩
  simpa [Col] using bound

theorem all_rows {X : Type*} [Fintype X] {d : ℕ} {c : Col X d → ℤ} (h : ∀ D, rowSum c D = 0) :
    ∀ S, c S = 0 := by
  classical
  intro S
  induction hk : S.val.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    let keep := univ.filter (fun a : Col X d => Disjoint a.val (univ \ S.val))
    have sub (a : Col X d) : a ∈ keep ↔ a.val ⊆ S.val := by
      simp only [keep,mem_filter,mem_univ,true_and,Finset.disjoint_left,mem_sdiff,not_and,
        forall_const,not_not]
      rfl
    have z : keep.sum c = 0 := h (univ \ S.val)
    rw [Finset.sum_eq_single S] at z
    · exact z
    · intro a ha ne
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(sub a).mp ha,fun eq => ne (Subtype.ext eq)⟩)
      exact ih _ (lt.trans_eq hk) a rfl
    · exact fun hn => (hn ((sub S).mpr (fun _ hi => hi))).elim

section Reports

variable {X L : Type*} [Fintype X] [Fintype L] {d n : ℕ}
variable (T : Unit ⊕ Pieces (Col X d) d L ≃ Fin n)

noncomputable def leaves (f : L → Col X d) (D : Finset X) : ℕ :=
  (univ.filter fun l => Disjoint (f l).val D).card

theorem split_cost (hd : 0 < d) (f : L → Col X d) (a : Fin n → ℕ) (z : ℕ)
    (const : ∀ l, a (child T (.inr l)) = z) (D : Finset X) :
    weighted (profile T hd f) a D =
      (a (origin T) + ∑ b : Col X d × Fin d,
        if Disjoint (b.1.val.filter fun i => (key hd b.1 i).val < b.2.val+1) D
        then a (child T (.inl b)) else 0) + leaves f D * z := by
  classical
  let P (v : Fin n) := if Disjoint (profile T hd f v) D then a v else 0
  have whole : weighted (profile T hd f) a D = ∑ x : Unit ⊕ Pieces (Col X d) d L, P (T x) := by
    rw [weighted,Finset.sum_filter]
    exact (Equiv.sum_comp T P).symm
  have tail : (∑ l : L, P (child T (.inr l))) = leaves f D * z := by
    simp only [P,const]
    simp only [profile,child,Equiv.symm_apply_apply,Sum.elim_inr]
    rw [← Finset.sum_filter]
    simp [leaves]
  rw [whole,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique]
  change P (origin T) + ((∑ b : Col X d × Fin d, P (child T (.inl b))) +
    ∑ l : L, P (child T (.inr l))) = _
  rw [tail,Nat.add_assoc]
  simp [P,profile,origin,child]

theorem same_leaf_cost (hd : 0 < d) (f g : L → Col X d) (a : Fin n → ℕ) (z : ℕ)
    (const : ∀ l, a (child T (.inr l)) = z) (D : Finset X) :
    weighted (profile T hd f) a D = weighted (profile T hd g) a D ↔
      leaves f D * z = leaves g D * z := by
  rw [split_cost T hd f a z const,split_cost T hd g a z const,Nat.add_left_cancel_iff]

theorem probe_formula {d0 H o e} {G : SimpleGraph (Fin n)}
    (h : Fits (X := X) d0 H o e G) (D : Finset X) (b : ℕ) :
    K649H.probe (erased G e D) H o b ↔ weighted (signature G e o) (K644P.wt G H o) D ≤ b := by
  apply (K649C.reach_price (erased G e D) G H o h.1.connected
    (fun x y adj => h.2.2.1 x y (SimpleGraph.deleteEdges_adj.mp adj).1)
    (fun _ r => erased_dist h.1 e D r) b).trans
  simp only [weighted,erased_reach h.1 e]

theorem reports_iff (hd : 0 < d) (l0 : L) (f g : L → Col X d) (D : Finset X) :
    lang (height T) (origin T) (bundle T hd) (graph T (parent T f)) D =
      lang (height T) (origin T) (bundle T hd) (graph T (parent T g)) D ↔
    leaves f D = leaves g D := by
  classical
  let G (u : L → Col X d) := graph T (parent T u)
  let H := height T
  let o := origin T
  let e := bundle T hd
  have fit (u : L → Col X d) : Fits d H o e (G u) := model_fits T hd u
  have dep (u : L → Col X d) (v : Fin n) : (G u).dist o v = depth T v := (geometry T u).2 v
  have sig (u : L → Col X d) : signature (G u) e o = profile T hd u :=
    funext (induced_profile T hd u)
  have leafDep (l : L) : depth T (child T (.inr l)) = d+1 := by simp [depth,child]
  have leafH (l : L) : H (child T (.inr l)) = H (child T (.inr l0)) := by simp [H,height,leafDep]
  have weights (u : L → Col X d) (v : Fin n) :
      K644P.wt (G u) H o v = n - (((depth T v : ℤ) + H v - H o) / 2).toNat := by
    simp only [K644P.wt,if_pos ((fit u).1.connected o v),dep]
  constructor
  · intro words
    have prob (b : ℕ) : K649H.probe (erased (G f) e D) H o b ↔
        K649H.probe (erased (G g) e D) H o b := by
      rw [K649H.probe_iff_word,K649H.probe_iff_word]
      change (∃ w, lang H o e (G f) D w b ∧ _) ↔ (∃ w, lang H o e (G g) D w b ∧ _)
      rw [words]
    let a := K644P.wt (G f) H o
    have eqg : K644P.wt (G g) H o = a := funext fun v => (weights g v).trans (weights f v).symm
    have test (b : ℕ) : weighted (profile T hd f) a D ≤ b ↔ weighted (profile T hd g) a D ≤ b := by
      have t := (probe_formula (fit f) D b).symm.trans ((prob b).trans (probe_formula (fit g) D b))
      rw [sig f,sig g,eqg] at t
      exact t
    have const (l : L) : a (child T (.inr l)) = a (child T (.inr l0)) := by
      simp only [a,weights,leafDep,leafH l]
    have eq := (same_leaf_cost T hd f g a _ const D).mp
      (le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl))
    have pos : 0 < a (child T (.inr l0)) := by
      let v := child T (.inr l0)
      have gg := K644P.geo (fit f).2.2.1 ((fit f).1.connected o v)
      change 0 < K644P.wt (G f) H o v
      simp only [K644P.wt,if_pos ((fit f).1.connected o v)]
      omega
    exact Nat.mul_right_cancel pos eq
  · intro eq
    funext w b
    apply propext
    let a := K649C.unitCost (G f) H o w
    have same : K649C.unitCost (G g) H o w = a :=
      funext fun v => cost_eq w ((dep g v).trans (dep f v).symm) rfl
    have const (l : L) : a (child T (.inr l)) = a (child T (.inr l0)) :=
      cost_eq w (by rw [dep,dep,leafDep,leafDep]) (leafH l)
    have prices := (same_leaf_cost T hd f g a _ const D).mpr (congrArg (· * _) eq)
    have wf := word_formula (fit f) D w b
    have wg := word_formula (fit g) D w b
    rw [same] at wg
    change lang H o e (G f) D w b ↔ lang H o e (G g) D w b
    apply wf.trans
    apply Iff.trans _ wg.symm
    change weighted (signature (G f) e o) a D ≤ b ↔ weighted (signature (G g) e o) a D ≤ b
    rw [sig f,sig g,prices]

theorem leaves_enum (k : Col X d → ℕ) (E : L ≃ Σ S, Fin (k S)) (D : Finset X) :
    leaves (fun l => (E l).1) D = rowSum k D := by
  classical
  simp only [leaves,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Equiv.sum_comp E.symm _]
  simp only [Equiv.apply_symm_apply,Fintype.sum_sigma]
  simp [rowSum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : Disjoint S.val D <;> simp [h]

end Reports

theorem redistribute {X : Type*} [Fintype X] {d : ℕ} {Q : Finset (Finset X)} (h : ¬ Spans d Q) :
    let F := (columns X d).card.factorial
    ∃ k : Col X d → ℕ, (∑ S, k S) = (columns X d).card * F ∧
      (∀ D ∈ Q, rowSum (fun _ : Col X d => F) D = rowSum k D) ∧
      ¬ ∀ D, rowSum (fun _ : Col X d => F) D = rowSum k D := by
  classical
  let F := (columns X d).card.factorial
  obtain ⟨g,nonzero,bound,ann⟩ := make_kernel h
  let k := fun S => ((F : ℤ) + g S).toNat
  have value (S : Col X d) : (k S : ℤ) = (F : ℤ) + g S := by
    have low : -(F : ℤ) ≤ g S := (abs_le.mp (bound S)).1
    exact Int.toNat_of_nonneg (by omega)
  have rows (D : Finset X) : rowSum (fun _ : Col X d => F) D = rowSum k D ↔ rowSum g D = 0 := by
    have dif : ((rowSum k D : ℕ) : ℤ) = ((rowSum (fun _ : Col X d => F) D : ℕ) : ℤ) + rowSum g D := by
      simp only [rowSum,Nat.cast_sum,value,Finset.sum_add_distrib]
    omega
  refine ⟨k,?_,fun D hD => (rows D).mpr (ann D (mem_insert_of_mem hD)),?_⟩
  · have total := (rows ∅).mpr (ann ∅ (mem_insert_self _ _))
    simpa [rowSum,Col] using total.symm
  · intro every
    obtain ⟨S,hs⟩ := nonzero
    exact hs (all_rows (fun D => (rows D).mp (every D)) S)

end PEqualNP.Outside.L_pcx_655.Library

namespace PEqualNP.Outside.L_pcx_655
open Finset
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def evalRow (c : Finset X → ℤ) (D : Finset X) : ℤ :=
  ∑ S : Finset X, if Disjoint S D then c S else 0

theorem avoid_sum (T S : Finset X) :
    (∑ K ∈ T.powerset, if Disjoint S K then (-1 : ℤ)^K.card else 0) =
    if T ⊆ S then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have sets : T.powerset.filter (fun K => Disjoint S K) = (T \ S).powerset := by
    ext K
    simp only [mem_filter,mem_powerset,Finset.disjoint_left]
    constructor
    · rintro ⟨sub,dis⟩ a ha
      exact mem_sdiff.mpr ⟨sub ha,fun h => dis h ha⟩
    · intro sub
      exact ⟨fun a ha => (mem_sdiff.mp (sub ha)).1,fun a ha hk => (mem_sdiff.mp (sub hk)).2 ha⟩
  rw [sets,Finset.sum_powerset_neg_one_pow_card]
  simp

theorem difference (c : Finset X → ℤ) (T U : Finset X) :
    (∑ K ∈ T.powerset, (-1 : ℤ)^K.card * evalRow c (U ∪ K)) =
      ∑ S : Finset X, if Disjoint S U ∧ T ⊆ S then c S else 0 := by
  classical
  simp only [evalRow,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : Disjoint S U
  · simp only [Finset.disjoint_union_right,h,true_and]
    calc
      _ = (∑ K ∈ T.powerset, if Disjoint S K then (-1 : ℤ)^K.card else 0) * c S := by
        rw [Finset.sum_mul]; apply sum_congr rfl; intro K _; by_cases hk : Disjoint S K <;> simp [hk]
      _ = _ := by rw [avoid_sum]; split <;> simp
  · simp [h]

theorem detection (c : Finset X → ℤ) {T U : Finset X} (hT : c T ≠ 0)
    (hm : ∀ S, T ⊆ S → c S ≠ 0 → S=T) (hu : Disjoint T U) :
    ∃ K ⊆ T, evalRow c (U ∪ K) ≠ 0 := by
  classical
  by_contra! all
  have h := difference c T U
  have lhs : (∑ K ∈ T.powerset, (-1 : ℤ)^K.card * evalRow c (U ∪ K)) = 0 := by
    apply sum_eq_zero; intro K hk; rw [all K (mem_powerset.mp hk),mul_zero]
  rw [lhs,Finset.sum_eq_single T] at h
  · simp [hu] at h; exact hT h.symm
  · intro S _ hne
    by_cases hsub : T ⊆ S
    · have hz : c S = 0 := by by_contra hh; exact hne (hm S hsub hh)
      simp [hz]
    · simp [hsub]
  · simp

theorem distance (F : Finset (Finset X)) (down : ∀ D∈F,∀ C : Finset X, C ⊆ D → C ∈ F)
    (c : Finset X → ℤ) (nonzero : ∃ S, c S ≠ 0) (d : ℕ)
    (deg : ∀ S, c S ≠ 0 → S.card ≤ d) (hd : d ≤ Fintype.card X) :
    ∃ T : Finset X, T.card = d ∧ (F.filter (fun D => T ⊆ D)).card ≤
      (F.filter (fun D => evalRow c D ≠ 0)).card := by
  classical
  let nz := Finset.univ.filter (fun S => c S ≠ 0)
  obtain ⟨A,ha⟩ := nonzero
  obtain ⟨T,ht,hmax⟩ := nz.exists_max_image Finset.card ⟨A,by simpa [nz] using ha⟩
  have hT : c T ≠ 0 := (mem_filter.mp ht).2
  have hm (S) (hs : T ⊆ S) (hc : c S ≠ 0) : S=T :=
    (eq_of_subset_of_card_le hs (hmax S (by simp [nz,hc]))).symm
  have extn : ∃ T' : Finset X, T ⊆ T' ∧ T'.card = d := by
    obtain ⟨T',h1,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) (deg T hT) (by simpa using hd)
    exact ⟨T',h1,hc⟩
  obtain ⟨T',sub,card⟩ := extn
  refine ⟨T',card,?_⟩
  have existsK (D : Finset X) := detection c (U := D \ T) hT hm (Finset.disjoint_left.mpr fun _ hi hd => (mem_sdiff.mp hd).2 hi)
  choose pick small visible using existsK
  let f (D : Finset X) := (D \ T) ∪ pick D
  apply Finset.card_le_card_of_injOn f
  · intro D hD
    obtain ⟨hF,hsub⟩ := mem_filter.mp hD
    exact mem_filter.mpr ⟨down D hF _ (union_subset (sdiff_subset) ((small D).trans (sub.trans hsub))),visible D⟩
  · intro D hD E hE h
    have dT := sub.trans (mem_filter.mp hD).2
    have eT := sub.trans (mem_filter.mp hE).2
    ext i
    by_cases hi : i∈T
    · simp [dT hi,eT hi]
    · have hp (A : Finset X) : i ∉ pick A := fun hh => hi (small A hh)
      have hh : i ∈ f D ↔ i ∈ f E := by rw [h]
      simpa [f,hi,hp] using hh

end PEqualNP.Outside.L_pcx_655

namespace PEqualNP.Outside.L_pcx_655
open SimpleGraph Finset
open PEqualNP.Outside.L_pcx_655.Library PEqualNP.Outside.L_pcx_655.Library.L_pcx_649_aux
open scoped Classical BigOperators

theorem force_bridge {V : Type*} {G : SimpleGraph V} {u v} (p : G.Walk u v)
    (hp : p.IsTrail) (a : Sym2 V) (hb : G.IsBridge a) (ha : a ∈ p.edges) :
    ¬(G.deleteEdges {a}).Reachable u v := by
  induction p with
  | nil => simp at ha
  | @cons x y z adj p ih =>
    obtain ⟨ht,hskip⟩ := (Walk.isTrail_cons adj p).mp hp
    rcases List.mem_cons.mp ha with rfl|ha
    · intro hr; apply (isBridge_iff.mp hb)
      have hq : (G.deleteEdges {s(x,y)}).Reachable y z :=
        (p.toDeleteEdges {s(x,y)} (by intro e he eq; exact hskip ((Set.mem_singleton_iff.mp eq) ▸ he))).reachable
      exact hr.trans hq.symm
    · intro hr
      have diff : s(x,y) ≠ a := fun h => hskip (h ▸ ha)
      have adj' : (G.deleteEdges {a}).Adj x y := deleteEdges_adj.mpr ⟨adj,diff⟩
      exact ih ht ha (adj'.reachable.symm.trans hr)

theorem survives {V : Type*} {G : SimpleGraph V} {u v} (p : G.Walk u v) (hp : p.IsPath)
    (D : Set (Sym2 V)) (hd : ∀ a∈D,G.IsBridge a) :
    (G.deleteEdges D).Reachable u v ↔ ∀ a∈p.edges,a ∉ D := by
  constructor
  · intro h a ha had
    have inc : G.deleteEdges D ≤ G.deleteEdges {a} := by
      intro x y adj
      obtain ⟨hg,hn⟩ := deleteEdges_adj.mp adj
      exact deleteEdges_adj.mpr ⟨hg,fun hs => hn ((Set.mem_singleton_iff.mp hs).symm ▸ had)⟩
    exact force_bridge p hp.isTrail a (hd a had) ha (h.mono inc)
  · intro h; exact (p.toDeleteEdges D h).reachable

theorem marked_reach {V X : Type*} [Fintype X] {G : SimpleGraph V} (hc : G.Connected)
    (e : X → Finset (Sym2 V)) (he : ∀ i, ∀ a∈e i,G.IsBridge a) (o v : V) (D : Finset X) :
    (erased G e D).Reachable o v ↔ Disjoint (signature G e o v) D := by
  classical
  obtain ⟨p,hp,_⟩ := (hc o v).exists_path_of_dist
  have r (S : Finset X) : (erased G e S).Reachable o v ↔ ∀ a∈p.edges, ¬∃ i∈S,a∈e i :=
    survives p hp _ (by rintro a ⟨i,_,hi⟩; exact he i a hi)
  simp only [r,Finset.disjoint_left,signature,mem_filter,mem_univ,true_and,mem_singleton]
  aesop

theorem marked_dist {V X : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (e : X → Finset (Sym2 V)) (he : ∀ i, ∀ a∈e i,G.IsBridge a) (o v : V) (D : Finset X)
    (hv : (erased G e D).Reachable o v) : (erased G e D).dist o v = G.dist o v := by
  obtain ⟨p,hp,hlen⟩ := (hc o v).exists_path_of_dist
  obtain ⟨q,hq,hqlen⟩ := hv.exists_path_of_dist
  let S : Set (Sym2 V) := {a | ∃ i ∈ D, a ∈ e i}
  have keep := (survives p hp S (by rintro a ⟨i,_,hi⟩; exact he i a hi)).mp hv
  have h1 := (G.deleteEdges S).dist_le (p.toDeleteEdges S keep)
  have h2 := G.dist_le (q.mapLe (G.deleteEdges_le S))
  change (erased G e D).dist o v ≤ (p.transfer _ _).length at h1
  rw [Walk.length_transfer,hlen] at h1
  exact le_antisymm h1 (h2.trans_eq ((q.length_mapLe (G.deleteEdges_le S)).trans hqlen))

theorem bridge_price {X : Type*} [Fintype X] {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ)
    (o : Fin n) (e : X → Finset (Sym2 (Fin n))) (hc : G.Connected)
    (hh : ∀ v z, G.Adj v z → |H v - H z| = 1)
    (he : ∀ i, ∀ a∈e i,G.IsBridge a) (D : Finset X) (w : List Bool) (b : ℕ) :
    lang H o e G D w b ↔ weighted (signature G e o) (K649C.unitCost G H o w) D ≤ b := by
  apply (K649C.word_price (erased G e D) G H o (fun x y h => hh x y (SimpleGraph.deleteEdges_adj.mp h).1)
    (fun v r => marked_dist hc e he o v D r) w b).trans
  simp only [weighted,marked_reach hc e he]

end PEqualNP.Outside.L_pcx_655

namespace PEqualNP.Outside.L_pcx_655
open SimpleGraph Finset
open PEqualNP.Outside.L_pcx_655.Library PEqualNP.Outside.L_pcx_655.Library.L_pcx_649_aux
open scoped BigOperators Classical

abbrev Table (X : Type*) := Finset X → List Bool → ℕ → Prop

def Physical {X : Type*} [Fintype X] (d : ℕ) (A : Table X) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n)
    (e : X → Finset (Sym2 (Fin n))),
    G.Connected ∧ (∀ v z,G.Adj v z → |H v-H z|=1) ∧
    (∀ i j, i≠j → Disjoint (e i) (e j)) ∧
    (∀ i,(e i).Nonempty ∧ ∀ a∈e i,a∈G.edgeSet ∧ ¬(G.deleteEdges {a}).Connected) ∧
    (∀ v,(signature G e o v).card ≤ d) ∧ ∀ D w b, A D w b ↔ lang H o e G D w b

theorem cost_data {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} {A : Table X}
    (hp : Physical d A) (w : List Bool) :
    ∃ (c : Finset X → ℤ) (price : Finset X → ℕ),
      (∀ S, c S ≠ 0 → S.card ≤ d) ∧ (∀ D,evalRow c D = (price D : ℤ)) ∧
      ∀ D b, A D w b ↔ price D ≤ b := by
  classical
  obtain ⟨n,G,H,o,e,hc,hh,_,he,hd,desc⟩ := hp
  let sig := signature G e o
  let f := K649C.unitCost G H o w
  let c (S : Finset X) : ℤ := if S.card ≤ d then (mass sig f S : ℤ) else 0
  refine ⟨c,weighted sig f,?_,?_,?_⟩
  · intro S nh; by_contra notle; exact nh (by simp [c,notle])
  · intro D; rw [← group_sum sig hd f D]
    simp only [evalRow,Nat.cast_sum,columns,Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _; dsimp [c]; split_ifs <;> rfl
  · intro D b
    exact (desc D w b).trans (bridge_price G H o e hc hh (fun i a ha => by
      by_contra hn; exact ((he i).2 a ha).2 (hc.preconnected.connected_deleteEdges_of_not_isBridge hn)) D w b)

theorem sub_eval {X : Type*} [Fintype X] [DecidableEq X] (a b : Finset X → ℤ) (D : Finset X) :
    evalRow (a-b) D = evalRow a D - evalRow b D := by
  classical
  simp only [evalRow,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro S _; by_cases h : Disjoint S D <;> simp [h]

noncomputable def delta {X : Type*} [Fintype X] [DecidableEq X] (d : ℕ) (F : Finset (Finset X)) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset X,T.card=d ∧ n=(F.filter (fun D => T ⊆ D)).card}

theorem lower {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} {A B : Table X}
    (hd : d ≤ Fintype.card X) (ha : Physical d A) (hb : Physical d B) (hne : A≠B)
    (F : Finset (Finset X)) (down : ∀ D∈F, ∀ C : Finset X, C ⊆ D → C∈F) :
    delta d F ≤ (F.filter (fun D => A D ≠ B D)).card := by
  classical
  have existsDiff : ∃ U w b, ¬ (A U w b ↔ B U w b) := by
    by_contra! h; apply hne; funext U w b; exact propext (h U w b)
  obtain ⟨U,w,b,hu⟩ := existsDiff
  obtain ⟨a,pa,da,va,ca⟩ := cost_data ha w
  obtain ⟨b',pb,db,vb,cb⟩ := cost_data hb w
  let c := a - b'
  have val (D) : evalRow c D = (pa D : ℤ) - pb D := by change evalRow (a-b') D = _; rw [sub_eval,va,vb]
  have deg (S) (hc : c S ≠ 0) : S.card ≤ d := by
    by_contra hh
    have z1 := not_imp_comm.mp (da S) hh
    have z2 := not_imp_comm.mp (db S) hh
    simp_all [c]
  have non : evalRow c U ≠ 0 := by
    intro h; rw [val] at h
    have eq : pa U=pb U := by omega
    exact hu ((ca U b).trans (eq ▸ (cb U b).symm))
  have ex : ∃ S, c S ≠ 0 := by
    by_contra! h; apply non; simp [evalRow,h]
  obtain ⟨T,ht,hh⟩ := distance F down c ex d deg hd
  have base : delta d F ≤ (F.filter (fun D => T ⊆ D)).card := Nat.sInf_le ⟨T,ht,rfl⟩
  apply base.trans
  apply hh.trans (Finset.card_le_card _)
  intro D hD
  obtain ⟨hf,nh⟩ := Finset.mem_filter.mp hD
  refine Finset.mem_filter.mpr ⟨hf,?_⟩
  intro eq
  have same (b : ℕ) : pa D ≤ b ↔ pb D ≤ b := by rw [← ca D b,← cb D b,eq]
  have h1 := (same (pa D)).mp (le_refl _)
  have h2 := (same (pb D)).mpr (le_refl _)
  exact nh (by rw [val]; omega)

end PEqualNP.Outside.L_pcx_655

namespace PEqualNP.Outside.L_pcx_655
open SimpleGraph Finset
open PEqualNP.Outside.L_pcx_655.Library PEqualNP.Outside.L_pcx_655.Library.L_pcx_649_aux
open scoped BigOperators Classical

theorem notspanning {X : Type*} [Fintype X] {d} (T : Finset X)
    (hd : 0<d) (ht : T.card=d) :
    ¬ Spans d (Finset.univ.filter fun D : Finset X => ¬ T ⊆ D) := by
  classical
  let c (S : Finset X) : ℤ := if S ⊆ T then (-1)^S.card else 0
  have row (D : Finset X) :
      ((columns X d).filter (fun S => Disjoint S D)).sum c = if T ⊆ D then 1 else 0 := by
    let s := (columns X d).filter (fun S => Disjoint S D)
    change s.sum (fun S => if S ⊆ T then (-1:ℤ)^S.card else 0) = _
    rw [← Finset.sum_filter]
    have sets : s.filter (fun S => S⊆T) = T.powerset.filter (fun S => Disjoint D S) := by
      ext S
      simp only [s,columns,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_,dis⟩,sub⟩; exact ⟨sub,dis.symm⟩
      · rintro ⟨sub,dis⟩; exact ⟨⟨ht ▸ Finset.card_le_card sub,dis.symm⟩,sub⟩
    rw [sets,Finset.sum_filter,avoid_sum]
  intro h
  have zero := h c (by
    intro D hD
    have rhs : (if T ⊆ D then (1:ℤ) else 0) = 0 := by
      rcases Finset.mem_insert.mp hD with rfl|hD
      · have hn : T ≠ ∅ := by intro h; simp [h] at ht; omega
        simp [hn]
      · simp [(Finset.mem_filter.mp hD).2]
    exact (row D).trans rhs) T (by simp [columns,ht])
  simp [c] at zero

theorem treePhysical {X : Type*} [Fintype X] {d n} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    {o : Fin n} {e : X → Finset (Sym2 (Fin n))} (hf : Fits d H o e G)
    (dis : ∀ i j,i ≠ j → Disjoint (e i) (e j)) (used : ∀ i, (e i).Nonempty) :
    Physical d (lang H o e G) := by
  classical
  refine ⟨n,G,H,o,e,hf.1.connected,hf.2.2.1,dis,?_,hf.2.2.2,fun _ _ _ => Iff.rfl⟩
  intro i; refine ⟨used i,?_⟩
  intro a ha
  have inEdge := mem_edgeFinset.mp (hf.2.1 i ha)
  refine ⟨inEdge,?_⟩
  have br := (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hf.1.isAcyclic) inEdge
  obtain ⟨v,w⟩ := a
  exact fun connected => (SimpleGraph.isBridge_iff.mp br) (connected v w)

theorem tight {X : Type*} [Fintype X] {d : ℕ} (hd : 0<d)
    (T : Finset X) (ht : T.card=d) :
    ∃ A B : Table X, Physical d A ∧ Physical d B ∧ A ∅ = B ∅ ∧ A ≠ B ∧
      ∀ D, ¬T⊆D → A D = B D := by
  classical
  let Q := univ.filter (fun D : Finset X => ¬T⊆D)
  let A := Col X d
  let p := (columns X d).card
  let c := p.factorial
  let L := Σ _ : A, Fin c
  let n := 1 + p*(d+c)
  let E : Unit ⊕ Pieces A d L ≃ Fin n := Fintype.equivFinOfCardEq (by simp [A,L,c,p,n,Pieces,Col,Nat.mul_add])
  let f : L → A := fun l => l.1
  let l0 : L := ⟨⟨∅, by simp [columns]⟩,⟨0,Nat.factorial_pos _⟩⟩
  obtain ⟨k,total,panel,diff⟩ := redistribute (notspanning T hd ht)
  let U : L ≃ Σ S, Fin (k S) := Fintype.equivOfCardEq (by
    simp only [L,Fintype.card_sigma,Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    simpa [A,Col,c,p] using total.symm)
  let g : L → A := fun l => (U l).1
  let gab (u : L → A) := lang (height E) (origin E) (bundle E hd) (graph E (parent E u))
  have physical (u : L → A) : Physical d (gab u) := by
    apply treePhysical (model_fits E hd u) (bundle_properties E hd u).1
    intro i; apply Finset.card_pos.mp
    rw [(bundle_properties E hd u).2 i]
    apply Finset.card_pos.mpr
    exact ⟨{i},by simp [columns]; omega⟩
  have eqRow (D : Finset X) : gab f D = gab g D ↔ rowSum (fun _ : A => c) D = rowSum k D := by
    apply (reports_iff E hd l0 f g D).trans
    rw [show leaves f D = rowSum (fun _ : A => c) D from leaves_enum (fun _ : A => c) (Equiv.refl L) D,
        show leaves g D = rowSum k D from leaves_enum k U D]
  have equal (D : Finset X) (hD : ¬T⊆D) : gab f D = gab g D :=
    (eqRow D).mpr (panel D (mem_filter.mpr ⟨mem_univ _,hD⟩))
  have hn : ¬ T ⊆ ∅ := by intro h; have := Finset.card_le_card h; simp [ht] at this; omega
  exact ⟨gab f,gab g,physical f,physical g,equal ∅ hn,
    fun h => diff (fun D => (eqRow D).mp (congrFun h D)),equal⟩

end PEqualNP.Outside.L_pcx_655

open PEqualNP.Outside.L_pcx_655 Finset in
theorem PEqualNP.Outside.L_pcx_655 : letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ m d : ℕ, 1 ≤ d → d ≤ m →
  let X := Fin m
  let Table := Finset X → List Bool → ℕ → Prop
  let physical := fun table : Table =>
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (H : Fin N → ℤ) (o : Fin N)
      (e : X → Finset (Sym2 (Fin N))),
      let erase := fun D : Finset X => G.deleteEdges {a | ∃ i ∈ D, a ∈ e i}
      let off := fun (u : List (Fin N × Bool)) (j : ℕ) (v : Fin N) =>
        ((u.take j).map (fun a => if a.1 = v then (if a.2 then (1 : ℤ) else -1) else 0)).sum
      G.Connected ∧ (∀ v z, G.Adj v z → |H v - H z| = 1) ∧
      (∀ i j, i ≠ j → Disjoint (e i) (e j)) ∧
      (∀ i, (e i).Nonempty ∧ ∀ a ∈ e i, a ∈ G.edgeSet ∧ ¬ (G.deleteEdges {a}).Connected) ∧
      (∀ v, (Finset.univ.filter (fun i : X => ¬ (erase {i}).Reachable o v)).card ≤ d) ∧
      ∀ D w b, table D w b ↔ ∃ u : List (Fin N × Bool), u.length ≤ b ∧
        (∀ j ≤ u.length, ∀ v z, (erase D).Adj v z →
          (H v + 2 * off u j v) % 3 ≠ (H z + 2 * off u j z) % 3) ∧
        (u.filter (fun a => a.1 == o)).map Prod.snd = w
  ∀ F : Finset (Finset X), (∀ D ∈ F, ∀ C : Finset X, C ⊆ D → C ∈ F) →
    let delta := sInf {n : ℕ | ∃ T : Finset X,
      T.card = d ∧ n = (F.filter (fun D => T ⊆ D)).card}
    IsLeast {n : ℕ | ∃ A B : Table, physical A ∧ physical B ∧
      A ∅ = B ∅ ∧ A ≠ B ∧ n = (F.filter (fun D => A D ≠ B D)).card} delta := by
  classical
  intro m d hd hdm X R phys F down del
  have cardX : Fintype.card X=m := Fintype.card_fin m
  have hp (A : Table X) : phys A ↔ Physical d A := by
    simp only [phys,Physical,Library.signature,Library.erased,Library.lang,
      Library.L_pcx_649_aux.K646.oneTrace,Library.L_pcx_649_aux.King633.legal,
      Library.L_pcx_649_aux.King633.offsetL]
    congr!
  have hdelta : del = delta d F := by
    dsimp [del,delta]
    congr!
  rw [hdelta]
  have hdX : d ≤ Fintype.card X := by simpa only [cardX] using hdm
  let s : Set ℕ := {k | ∃ T : Finset X,T.card=d ∧ k=(F.filter (fun D => T ⊆ D)).card}
  have ne : s.Nonempty := by
    obtain ⟨T,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset X)) (by simpa using hdX)
    exact ⟨_,T,ht,rfl⟩
  obtain ⟨T,ht,atT⟩ := show delta d F ∈ s from Nat.sInf_mem ne
  obtain ⟨A,B,pA,pB,h0,diff,same⟩ := tight hd T ht
  have ub : (F.filter (fun D => A D ≠ B D)).card ≤ (F.filter (fun D => T ⊆ D)).card := by
    apply Finset.card_le_card
    intro D h
    obtain ⟨hf,neq⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hf,by by_contra ht; exact neq (same D ht)⟩
  refine ⟨?_,?_⟩
  · refine ⟨A,B,(hp A).mpr pA,(hp B).mpr pB,h0,diff,?_⟩
    have ans := le_antisymm (lower hdX pA pB diff F down) (ub.trans_eq atT.symm)
    convert ans using 1; congr!
  · rintro k ⟨A,B,pa,pb,_,hne,rfl⟩
    convert lower hdX ((hp A).mp pa) ((hp B).mp pb) hne F down using 1; congr!

