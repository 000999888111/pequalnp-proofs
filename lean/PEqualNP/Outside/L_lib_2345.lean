import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_2345_aux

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

private lemma ite_congr_inst {α : Sort*} {p : Prop} (d₁ d₂ : Decidable p) (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  by_cases h : p <;> simp [h]

/-! ### Section 1: Colour arithmetic -/

lemma colF_zero {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) : colF f v 0 = f v := by
  ext
  simp only [colF, Fin.val_ofNat]
  have hv := (f v).isLt
  omega

lemma colF_eq_iff {n : ℕ} (f : Fin n → Fin 3) (u v : Fin n) (a b : ℤ) :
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

lemma colF_ne_of_diff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

private lemma diff_step_of_colF_ne {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

/-! ### Section 2: Floyd-Warshall properties of `distD` -/

private lemma fwFold_le {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ) (u v : Fin n) :
    (L.foldl fwStep D) u v ≤ D u v := by
  induction L generalizing D with
  | nil => exact le_rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (fwStep D j)) (Nat.min_le_left _ _)

lemma distD_le_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : distD n G f u v ≤ initD n G f u v :=
  fwFold_le _ _ _ _

lemma distD_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u : Fin n) : distD n G f u u = 0 := by
  have h := distD_le_init G f u u
  simp only [initD, ↓reduceIte] at h
  omega

lemma fwStep_preserves_tri {n : ℕ} {D : Fin n → Fin n → ℕ}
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

private lemma fwFold_tri {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ)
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

lemma distD_tri {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u z v : Fin n) :
    distD n G f u v ≤ distD n G f u z + distD n G f z v := by
  have hdiag : ∀ a, initD n G f a a = 0 := fun a => by simp [initD]
  exact fwFold_tri (List.finRange n) (initD n G f) [] hdiag (by simp) z
    (by simp [List.mem_finRange]) u v

private lemma walk_diff_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

private lemma diff_le_init_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

private lemma diff_le_dist_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

/-! ### Section 3: `offsetL` and `projPort` lemmas -/

lemma offsetL_zero (r : ℕ) (w : List (Fin r × Bool)) (v : Fin r) :
    offsetL r w 0 v = 0 := by
  simp [offsetL]

lemma offsetL_succ {r : ℕ} (w : List (Fin r × Bool)) {t : ℕ} (ht : t < w.length) (v : Fin r) :
    offsetL r w (t + 1) v =
      offsetL r w t v + if (w[t]).1 = v then (if (w[t]).2 then (1 : ℤ) else -1) else 0 := by
  unfold offsetL
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

lemma offsetL_append_left {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) {t : ℕ}
    (ht : t ≤ u₁.length) (v : Fin r) :
    offsetL r (u₁ ++ u₂) t v = offsetL r u₁ t v := by
  unfold offsetL
  rw [List.take_append_of_le_length ht]

lemma offsetL_append_right {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) (t : ℕ) (v : Fin r) :
    offsetL r (u₁ ++ u₂) (u₁.length + t) v = offsetL r u₁ u₁.length v + offsetL r u₂ t v := by
  unfold offsetL
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.map_append, List.sum_append]
  simp

lemma offsetL_sub {r : ℕ} (u : List (Fin r × Bool)) {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (v : Fin r) :
    offsetL r u s₂ v - offsetL r u s₁ v =
      offsetL r ((u.drop s₁).take (s₂ - s₁)) ((u.drop s₁).take (s₂ - s₁)).length v := by
  have htake : u.take s₂ = u.take s₁ ++ (u.drop s₁).take (s₂ - s₁) := by
    have := List.take_add (l := u) (i := s₁) (j := s₂ - s₁)
    rw [Nat.add_sub_of_le h12] at this
    exact this
  unfold offsetL
  rw [htake, List.map_append, List.sum_append, List.take_length]
  omega

lemma offsetL_ivt {r : ℕ} (u : List (Fin r × Bool)) (v : Fin r) :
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

lemma projPort_port {n k : ℕ} {port : Fin (k + 1) → Fin n}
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

lemma projPort_eq_some_iff {n k : ℕ} {port : Fin (k + 1) → Fin n}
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

lemma projPort_eq_none_iff {n k : ℕ} {port : Fin (k + 1) → Fin n}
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

private lemma exists_take_filterMap {α β : Type*} (g : α → Option β) (u : List α) :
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

lemma offsetL_filterMap_port {n k : ℕ} {port : Fin (k + 1) → Fin n}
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

private lemma sum_finRange_natAbs_le_length {n : ℕ} (L : List (Fin n × Bool)) :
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

/-! ### Section 4: Acyclicity & single-step topological execution -/

private lemma exists_minimal_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

private lemma exists_minimal_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

private lemma build_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

private lemma build_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

private lemma filterMap_seg_single {n k : ℕ} {port : Fin (k + 1) → Fin n}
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

/-! ### Section 5: Main proof -/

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
  · -- Forward direction: valid u → fit ∧ cost ≤ budget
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
    -- Prove cost ≤ budget via greedy clamp potential!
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
  · -- Backward direction: fit ∧ cost ≤ budget → ∃ u, ...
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

end PEqualNP.Outside.L_lib_2345_aux

namespace PEqualNP.Outside.L_lib_2345.Main

open PEqualNP.Outside.L_lib_2345_aux

private lemma distD_le_walk_length {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {a b : Fin n} (p : G.Walk a b) :
    distD n G f a b ≤ p.length := by
  induction p with
  | nil => simp [distD_self]
  | @cons u v w hadj rest ih =>
    have huv : u ≠ v := G.ne_of_adj hadj
    have hinit : initD n G f u v ≤ 1 := by
      simp only [initD, huv, hadj, ↓reduceIte]
      split_ifs <;> omega
    have hle1 : distD n G f u v ≤ 1 := le_trans (distD_le_init G f u v) hinit
    have htri := distD_tri G f u v w
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma distD_lt_n {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hconn : G.Connected) (a b : Fin n) :
    distD n G f a b < n := by
  obtain ⟨p⟩ := hconn a b
  let q := p.toPath
  have hnd : q.1.support.Nodup := q.2.support_nodup
  have hle := hnd.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
  have hd := distD_le_walk_length (f := f) q.1
  omega

private lemma distD_adj_diff_le_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {u v : Fin n} (hadj : G.Adj u v) (w : Fin n) :
    (distD n G f v w : ℤ) - (distD n G f u w : ℤ) ≤ 1 ∧
    (distD n G f u w : ℤ) - (distD n G f v w : ℤ) ≤ 1 ∧
    (distD n G f w v : ℤ) - (distD n G f w u : ℤ) ≤ 1 ∧
    (distD n G f w u : ℤ) - (distD n G f w v : ℤ) ≤ 1 := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hvu : v ≠ u := huv.symm
  have hadj' : G.Adj v u := hadj.symm
  have h1 : distD n G f u v ≤ 1 := le_trans (distD_le_init G f u v) (by simp only [initD, huv, hadj, ↓reduceIte]; split_ifs <;> omega)
  have h2 : distD n G f v u ≤ 1 := le_trans (distD_le_init G f v u) (by simp only [initD, hvu, hadj', ↓reduceIte]; split_ifs <;> omega)
  have t1 := distD_tri G f v u w
  have t2 := distD_tri G f u v w
  have t3 := distD_tri G f w u v
  have t4 := distD_tri G f w v u
  omega

private lemma exists_boundary_edge {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n)) {u w : Fin n} (hu : u ∈ S) (hw : w ∉ S) (p : G.Walk u w) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons x y z hadj rest ih =>
    by_cases hy : y ∈ S
    · exact ih hy hw
    · exact ⟨x, hu, y, hy, hadj⟩

private def adjChain {n : ℕ} (G : SimpleGraph (Fin n)) (L : List (Fin n)) : Prop :=
  ∀ r (hr : r + 1 < L.length), G.Adj (L[r]'(by omega)) (L[r + 1]'hr)

private lemma adjChain_insert_loop {n : ℕ} {G : SimpleGraph (Fin n)}
    (l₁ l₂ : List (Fin n)) (a b : Fin n)
    (hchain : adjChain G (l₁ ++ a :: l₂)) (hab : G.Adj a b) :
    adjChain G (l₁ ++ a :: b :: a :: l₂) := by
  intro r hr
  simp only [List.length_append, List.length_cons] at hr
  by_cases h1 : r + 1 < l₁.length
  · have hstep := hchain r (by simp only [List.length_append, List.length_cons]; omega)
    simpa only [List.getElem_append_left (by omega : r < l₁.length),
      List.getElem_append_left h1] using hstep
  · by_cases h2 : r + 1 = l₁.length
    · have hstep := hchain r (by simp only [List.length_append, List.length_cons]; omega)
      have hl : (l₁ ++ a :: l₂)[r]'(by simp; omega) = l₁[r]'(by omega) :=
        List.getElem_append_left (by omega)
      have hr1 : (l₁ ++ a :: l₂)[r + 1]'(by simp; omega) = a := by
        simp only [List.getElem_append_right (by omega : l₁.length ≤ r + 1), show r + 1 - l₁.length = 0 by omega]; rfl
      have hl' : (l₁ ++ a :: b :: a :: l₂)[r]'(by simp; omega) = l₁[r]'(by omega) :=
        List.getElem_append_left (by omega)
      have hr1' : (l₁ ++ a :: b :: a :: l₂)[r + 1]'(by simp; omega) = a := by
        simp only [List.getElem_append_right (by omega : l₁.length ≤ r + 1), show r + 1 - l₁.length = 0 by omega]; rfl
      rw [hl, hr1] at hstep
      rw [hl', hr1']
      exact hstep
    · by_cases h3 : r = l₁.length
      · have hl' : (l₁ ++ a :: b :: a :: l₂)[r]'(by simp; omega) = a := by
          simp only [List.getElem_append_right (by omega : l₁.length ≤ r), show r - l₁.length = 0 by omega]; rfl
        have hr1' : (l₁ ++ a :: b :: a :: l₂)[r + 1]'(by simp; omega) = b := by
          simp only [List.getElem_append_right (by omega : l₁.length ≤ r + 1), show r + 1 - l₁.length = 1 by omega]; rfl
        rw [hl', hr1']; exact hab
      · by_cases h4 : r = l₁.length + 1
        · have hl' : (l₁ ++ a :: b :: a :: l₂)[r]'(by simp; omega) = b := by
            simp only [List.getElem_append_right (by omega : l₁.length ≤ r), show r - l₁.length = 1 by omega]; rfl
          have hr1' : (l₁ ++ a :: b :: a :: l₂)[r + 1]'(by simp; omega) = a := by
            simp only [List.getElem_append_right (by omega : l₁.length ≤ r + 1), show r + 1 - l₁.length = 2 by omega]; rfl
          rw [hl', hr1']; exact hab.symm
        · have hstep := hchain (r - 2) (by simp only [List.length_append, List.length_cons]; omega)
          have hsub1 : r - 2 - l₁.length = r - l₁.length - 2 := by omega
          have hsub2 : r - 2 + 1 - l₁.length = r + 1 - l₁.length - 2 := by omega
          have hl' : (l₁ ++ a :: b :: a :: l₂)[r]'(by simp; omega) =
              (l₁ ++ a :: l₂)[r - 2]'(by simp; omega) := by
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hk : r - l₁.length = (r - 2 - l₁.length) + 1 + 1 := by omega
            simp only [hk, List.getElem_cons_succ]
          have hr1' : (l₁ ++ a :: b :: a :: l₂)[r + 1]'(by simp; omega) =
              (l₁ ++ a :: l₂)[r - 2 + 1]'(by simp; omega) := by
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hk : r + 1 - l₁.length = (r - 2 + 1 - l₁.length) + 1 + 1 := by omega
            simp only [hk, List.getElem_cons_succ]
          rw [hl', hr1']
          exact hstep

private lemma exists_spanning_tour {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) :
    ∃ tour : List (Fin n),
      tour.length = 2 * n - 1 ∧
      adjChain G tour ∧
      ∀ v : Fin n, v ∈ tour := by
  have haux : ∀ m, 1 ≤ m → m ≤ n →
      ∃ S : Finset (Fin n), S.card = m ∧
      ∃ tour : List (Fin n), tour.length = 2 * m - 1 ∧ adjChain G tour ∧
        ∀ v, v ∈ tour ↔ v ∈ S := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        let v0 : Fin n := ⟨0, hn⟩
        exact ⟨{v0}, by simp, [v0], by simp, fun r hr => by simp at hr, fun v => by simp⟩
      · obtain ⟨S, hScard, tour, htlen, htchain, htmem⟩ := ih (by omega) (by omega)
        have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨w, _, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨p⟩ := hconn u0 w
        obtain ⟨a, haS, b, hbS, hadj⟩ := exists_boundary_edge S hu0 hwS p
        have ha_mem : a ∈ tour := (htmem a).mpr haS
        obtain ⟨l₁, l₂, htour⟩ := List.append_of_mem ha_mem
        rw [htour] at htlen htchain htmem
        refine ⟨insert b S, by rw [Finset.card_insert_of_notMem hbS, hScard],
          l₁ ++ a :: b :: a :: l₂, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons] at htlen ⊢; omega
        · exact adjChain_insert_loop l₁ l₂ a b htchain hadj
        · intro v
          simp only [List.mem_append, List.mem_cons, Finset.mem_insert]
          have hv := htmem v
          simp only [List.mem_append, List.mem_cons] at hv
          tauto
  obtain ⟨S, hScard, tour, htlen, htchain, htmem⟩ := haux n hn le_rfl
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hScard)
  refine ⟨tour, htlen, htchain, fun v => (htmem v).mpr (by rw [hSuniv]; exact Finset.mem_univ v)⟩

private abbrev Summary (n k : ℕ) :=
  (Fin (2 * n - 1) → Bool) ×
  (Fin k → Fin n) ×
  (Fin k → Fin n) ×
  (Fin (2 * (n - 1)) → Fin k → Fin 3) ×
  (Fin (2 * (n - 1)) → Fin k → Fin 3) ×
  (Fin (2 * n - 1) → Fin 4) ×
  (Fin k → Fin (2 * n - 1))

private lemma card_summary_le (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    Fintype.card (Summary n k) ≤ Fintype.card (Fin (20 * n * k) → Bool) := by
  simp only [Summary, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ]
  have h1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h2 : 2 * n - 1 ≤ 2 ^ (2 * n) := le_trans (by omega) Nat.lt_two_pow_self.le
  have hnk1 : n ^ k ≤ 2 ^ (n * k) := by
    calc n ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ (n * k) := (Nat.pow_mul 2 n k).symm
  have h2nk : (2 * n - 1) ^ k ≤ 2 ^ (2 * n * k) := by
    calc (2 * n - 1) ^ k ≤ (2 ^ (2 * n)) ^ k := Nat.pow_le_pow_left h2 k
      _ = 2 ^ (2 * n * k) := (Nat.pow_mul 2 (2 * n) k).symm
  have h3step : (3 ^ k) ^ (2 * (n - 1)) ≤ 2 ^ (4 * k * (n - 1)) := by
    have h3 : 3 ^ k ≤ 2 ^ (2 * k) := by
      calc 3 ^ k ≤ (2 ^ 2) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 2 ^ (2 * k) := (Nat.pow_mul 2 2 k).symm
    calc (3 ^ k) ^ (2 * (n - 1)) ≤ (2 ^ (2 * k)) ^ (2 * (n - 1)) := Nat.pow_le_pow_left h3 _
      _ = 2 ^ (2 * k * (2 * (n - 1))) := (Nat.pow_mul 2 (2 * k) (2 * (n - 1))).symm
      _ = 2 ^ (4 * k * (n - 1)) := by congr 1; ring
  have h4ok : 4 ^ (2 * n - 1) = 2 ^ (2 * (2 * n - 1)) := by
    calc (4 : ℕ) ^ (2 * n - 1) = (2 ^ 2) ^ (2 * n - 1) := by norm_num
      _ = 2 ^ (2 * (2 * n - 1)) := (Nat.pow_mul 2 2 _).symm
  have hmul :
      2 ^ (2 * n - 1) * (n ^ k * (n ^ k * ((3 ^ k) ^ (2 * (n - 1)) *
        ((3 ^ k) ^ (2 * (n - 1)) * (4 ^ (2 * n - 1) * (2 * n - 1) ^ k))))) ≤
      2 ^ (2 * n - 1) * (2 ^ (n * k) * (2 ^ (n * k) * (2 ^ (4 * k * (n - 1)) *
        (2 ^ (4 * k * (n - 1)) * (2 ^ (2 * (2 * n - 1)) * 2 ^ (2 * n * k)))))) := by
    rw [h4ok]
    gcongr
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at hmul
  refine le_trans hmul (Nat.pow_le_pow_right (by omega) ?_)
  have hk1 : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  have hkn1 : 4 * k * (n - 1) ≤ 4 * (n * k) := by
    calc 4 * k * (n - 1) = 4 * (k * (n - 1)) := by ring
      _ ≤ 4 * (k * n) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left k (by omega))
      _ = 4 * (n * k) := by ring
  have h2a : 2 * n * k = 2 * (n * k) := by ring
  have h20a : 20 * n * k = 20 * (n * k) := by ring
  omega

private def dToS {n k : ℕ} (S : Summary n k) (s : Fin (2 * n - 1)) (i : Fin k) : ℤ :=
  ((S.2.1 i).val : ℤ) +
    ((List.range s.val).map (fun r =>
      if hr : r < 2 * (n - 1) then ((S.2.2.2.1 ⟨r, hr⟩ i).val : ℤ) - 1 else 0)).sum

private def dFromS {n k : ℕ} (S : Summary n k) (s : Fin (2 * n - 1)) (i : Fin k) : ℤ :=
  ((S.2.2.1 i).val : ℤ) +
    ((List.range s.val).map (fun r =>
      if hr : r < 2 * (n - 1) then ((S.2.2.2.2.1 ⟨r, hr⟩ i).val : ℤ) - 1 else 0)).sum

private def okS {n k : ℕ} (S : Summary n k) (s : Fin (2 * n - 1)) (a : ℤ) : Prop :=
  match (S.2.2.2.2.2.1 s).val with
  | 0 => a = 0
  | 1 => 0 ≤ a ∧ a ≤ 1
  | 2 => -1 ≤ a ∧ a ≤ 0
  | _ => True

private def evalSummary (n k' : ℕ) (S : Summary n (k' + 1))
    (w : List (Fin (k' + 1) × Bool)) (budget : ℕ) : Prop :=
  let h := offsetL (k' + 1) w
  let lo := fun t s => (Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty
    (fun i => h t i - dToS S s i)
  let hi := fun t s => (Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty
    (fun i => h t i + dFromS S s i)
  let y := fun t s => (List.range t).foldl
    (fun a j => min (hi (j + 1) s) (max (lo (j + 1) s) a)) (0 : ℤ)
  let fit := ∀ t ≤ w.length,
    (∀ i j, h t j - h t i ≤ dFromS S (S.2.2.2.2.2.2 j) i) ∧
    ∀ s : Fin (2 * n - 1), S.1 s = true → ∃ a : ℤ, lo t s ≤ a ∧ a ≤ hi t s ∧ okS S s a
  let cost := ((List.range w.length).map (fun t =>
    ((List.finRange (2 * n - 1)).map (fun s =>
      if S.1 s then (y (t + 1) s - y t s).natAbs else 0)).sum)).sum
  fit ∧ cost ≤ budget

private lemma colF_mod3 {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (a b : ℤ)
    (h : a % 3 = b % 3) : colF f v a = colF f v b := by
  rw [colF_eq_iff]
  omega

private lemma ok_iff_okType {n : ℕ} (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
    (hbase0 : ∀ v, base v (f v) = true) (frozen : Fin n → Prop) [DecidablePred frozen]
    (v : Fin n) (a : ℤ) :
    let ok := fun (a : ℤ) => (frozen v → a = 0) ∧
      ∀ j : ℤ, min 0 a ≤ j → j ≤ max 0 a → base v (colF f v j) = true
    let tp : Fin 4 :=
      if frozen v then 0
      else if base v (colF f v 1) = true ∧ base v (colF f v (-1)) = true then 3
      else if base v (colF f v 1) = true then 1
      else if base v (colF f v (-1)) = true then 2
      else 0
    ok a ↔ match tp.val with
      | 0 => a = 0
      | 1 => 0 ≤ a ∧ a ≤ 1
      | 2 => -1 ≤ a ∧ a ≤ 0
      | _ => True := by
  intro ok tp
  have hb0 : base v (colF f v 0) = true := by rw [colF_zero]; exact hbase0 v
  have h2m1 : colF f v 2 = colF f v (-1) := colF_mod3 f v 2 (-1) (by omega)
  have hm21 : colF f v (-2) = colF f v 1 := colF_mod3 f v (-2) 1 (by omega)
  by_cases hfr : frozen v
  · have htp : tp.val = 0 := by simp [tp, hfr]
    rw [htp]
    constructor
    · intro h; exact h.1 hfr
    · rintro rfl
      refine ⟨fun _ => rfl, fun j h1 h2 => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact hb0
  · cases hb1 : base v (colF f v 1) <;> cases hbm1 : base v (colF f v (-1))
    · have htp : tp.val = 0 := by simp [tp, hfr, hb1, hbm1]
      rw [htp]
      change ok a ↔ a = 0
      constructor
      · intro h
        by_contra hne
        by_cases hpos : 1 ≤ a
        · have := h.2 1 (by omega) (by omega); rw [hb1] at this; cases this
        · have := h.2 (-1) (by omega) (by omega); rw [hbm1] at this; cases this
      · rintro rfl
        refine ⟨fun h => (hfr h).elim, fun j h1 h2 => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0; exact hb0
    · have htp : tp.val = 2 := by simp [tp, hfr, hb1, hbm1]
      rw [htp]
      constructor
      · intro h
        constructor
        · by_contra hlt
          have := h.2 (-2) (by omega) (by omega)
          rw [hm21, hb1] at this; cases this
        · by_contra hgt
          have := h.2 1 (by omega) (by omega)
          rw [hb1] at this; cases this
      · rintro ⟨h1, h2⟩
        refine ⟨fun h => (hfr h).elim, fun j hj1 hj2 => ?_⟩
        have : j = 0 ∨ j = -1 := by omega
        rcases this with rfl | rfl
        · exact hb0
        · exact hbm1
    · have htp : tp.val = 1 := by simp [tp, hfr, hb1, hbm1]
      rw [htp]
      constructor
      · intro h
        constructor
        · by_contra hlt
          have := h.2 (-1) (by omega) (by omega)
          rw [hbm1] at this; cases this
        · by_contra hgt
          have := h.2 2 (by omega) (by omega)
          rw [h2m1, hbm1] at this; cases this
      · rintro ⟨h1, h2⟩
        refine ⟨fun h => (hfr h).elim, fun j hj1 hj2 => ?_⟩
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact hb0
        · exact hb1
    · have htp : tp.val = 3 := by simp [tp, hfr, hb1, hbm1]
      rw [htp]
      constructor
      · intro _; trivial
      · intro _
        refine ⟨fun h => (hfr h).elim, fun j _ _ => ?_⟩
        have hm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hm with h | h | h
        · rw [colF_mod3 f v j 0 (by omega)]; exact hb0
        · rw [colF_mod3 f v j 1 (by omega)]; exact hb1
        · rw [colF_mod3 f v j (-1) (by omega)]; exact hbm1

private lemma sum_finRange_eq_sum_filter_bij
    {m n : ℕ} (isNew : Fin m → Bool) (φ : Fin m → Fin n)
    (hbij : ∀ v : Fin n, ∃! s : Fin m, isNew s = true ∧ φ s = v)
    (g : Fin n → ℕ) :
    ((List.finRange m).map (fun s => if isNew s then g (φ s) else 0)).sum =
    ((List.finRange n).map g).sum := by
  have hlist_eq : ∀ {r : ℕ} (h : Fin r → ℕ),
      ((List.finRange r).map h).sum = ∑ x : Fin r, h x := by
    intro r h
    have hperm : (Finset.univ : Finset (Fin r)).toList.Perm (List.finRange r) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange r)]
      intro x; simp
    rw [← (hperm.map h).sum_eq]
    have hgen : ∀ (s : Finset (Fin r)), (s.toList.map h).sum = ∑ x ∈ s, h x := fun s => by
      change (Multiset.ofList (s.toList.map h)).sum = (s.val.map h).sum
      rw [← Multiset.map_coe, Finset.coe_toList]
    exact hgen Finset.univ
  rw [hlist_eq, hlist_eq]
  rw [← Finset.sum_filter (p := fun s => isNew s = true)]
  refine Finset.sum_bij (fun s _ => φ s) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    obtain ⟨s0, _, huniq⟩ := hbij (φ s₁)
    rw [huniq s₁ ⟨h1, rfl⟩, huniq s₂ ⟨h2, heq.symm⟩]
  · intro v _
    obtain ⟨s, ⟨hs, hφ⟩, _⟩ := hbij v
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, hφ⟩

theorem main_2345 (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    let V := Fin n
    let P := Fin k
    let Code := Fin (20 * n * k) → Bool
    let Word := List (P × Bool)
    ∃ decode : Code → Word → ℕ → Bool,
      ∀ (G : SimpleGraph V) (port : P → V) (f : V → Fin 3) (base : V → Fin 3 → Bool),
        G.Connected → Function.Injective port → (∀ v, base v (f v) = true) →
        (∀ v z, G.Adj v z → f v ≠ f z) →
        ∃ code : Code, ∀ (w : Word) (budget : ℕ),
          decode code w budget = true ↔
          ∃ u : List (V × Bool), u.length ≤ budget ∧
            u.filterMap (fun e => ((List.finRange k).find? (fun i => port i == e.1)).map
              (fun i => (i, e.2))) = w ∧
            ∀ t ≤ u.length,
              let c := fun v : V =>
                let a := ((u.take t).map (fun e =>
                  if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
                Fin.ofNat 3 (((((f v).val : ℤ) + 2 * a) % 3).toNat)
              (∀ v, base v (c v) = true) ∧ ∀ v z, G.Adj v z → c v ≠ c z := by
  classical
  cases k with
  | zero => omega
  | succ k' =>
    intro V P Code Word
    have hn : 0 < n := by omega
    have hcard := card_summary_le n (k' + 1) (by omega) hkn
    have hemb_ne : Nonempty (Summary n (k' + 1) ↪ Code) :=
      Function.Embedding.nonempty_of_card_le hcard
    let enc : Summary n (k' + 1) ↪ Code := Classical.choice hemb_ne
    let decode : Code → Word → ℕ → Bool := fun c w budget =>
      if h : ∃ S : Summary n (k' + 1), enc S = c then
        decide (evalSummary n k' (Classical.choose h) w budget)
      else false
    refine ⟨decode, ?_⟩
    intro G port f base hconn hinj hbase0 hf
    obtain ⟨tour, htlen, htchain, htall⟩ := exists_spanning_tour hn hconn
    let φ : Fin (2 * n - 1) → Fin n := fun s => tour[s.val]'(by omega)
    have hφ_adj : ∀ (r : ℕ) (hr : r < 2 * (n - 1)),
        G.Adj (φ ⟨r, by omega⟩) (φ ⟨r + 1, by omega⟩) := by
      intro r hr
      exact htchain r (by omega)
    let isNew : Fin (2 * n - 1) → Bool := fun s =>
      decide (∀ s' : Fin (2 * n - 1), s'.val < s.val → φ s' ≠ φ s)
    have hbij : ∀ v : Fin n, ∃! s : Fin (2 * n - 1), isNew s = true ∧ φ s = v := by
      intro v
      have hex : ∃ idx : ℕ, ∃ h : idx < 2 * n - 1, φ ⟨idx, h⟩ = v := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (htall v)
        exact ⟨idx, by omega, hget⟩
      let idx0 := Nat.find hex
      have hspec := Nat.find_spec hex
      obtain ⟨hidx0, hφ0⟩ := hspec
      refine ⟨⟨idx0, hidx0⟩, ⟨?_, hφ0⟩, ?_⟩
      · simp only [isNew, decide_eq_true_eq]
        intro s' hs' hEq
        have hmin := Nat.find_min hex hs'
        exact hmin ⟨s'.isLt, hEq.trans hφ0⟩
      · rintro s ⟨hsnew, hsφ⟩
        simp only [isNew, decide_eq_true_eq] at hsnew
        ext
        dsimp only
        by_contra hne
        have hlt_or : s.val < idx0 ∨ idx0 < s.val := by omega
        rcases hlt_or with h1 | h2
        · exact Nat.find_min hex h1 ⟨s.isLt, hsφ⟩
        · exact hsnew ⟨idx0, hidx0⟩ h2 (hφ0.trans hsφ.symm)
    let d := distD n G f
    let frozen : Fin n → Prop := fun v => ∃ z, z ≠ v ∧ d v z = 0 ∧ d z v = 0
    let rootTo : Fin (k' + 1) → Fin n := fun i => ⟨d (φ ⟨0, by omega⟩) (port i), distD_lt_n hconn _ _⟩
    let rootFrom : Fin (k' + 1) → Fin n := fun i => ⟨d (port i) (φ ⟨0, by omega⟩), distD_lt_n hconn _ _⟩
    let stepTo : Fin (2 * (n - 1)) → Fin (k' + 1) → Fin 3 := fun r i =>
      ⟨((d (φ ⟨r.val + 1, by omega⟩) (port i) + 1) - d (φ ⟨r.val, by omega⟩) (port i)), by
        have hd := distD_adj_diff_le_one (f := f) (hφ_adj r.val r.isLt) (port i)
        dsimp only [d]; omega⟩
    let stepFrom : Fin (2 * (n - 1)) → Fin (k' + 1) → Fin 3 := fun r i =>
      ⟨((d (port i) (φ ⟨r.val + 1, by omega⟩) + 1) - d (port i) (φ ⟨r.val, by omega⟩)), by
        have hd := distD_adj_diff_le_one (f := f) (hφ_adj r.val r.isLt) (port i)
        dsimp only [d]; omega⟩
    let okType : Fin (2 * n - 1) → Fin 4 := fun s =>
      let v := φ s
      if frozen v then 0
      else if base v (colF f v 1) = true ∧ base v (colF f v (-1)) = true then 3
      else if base v (colF f v 1) = true then 1
      else if base v (colF f v (-1)) = true then 2
      else 0
    let portPos : Fin (k' + 1) → Fin (2 * n - 1) := fun i =>
      Classical.choose (hbij (port i)).exists
    have hportPos_φ : ∀ i : Fin (k' + 1), φ (portPos i) = port i := fun i =>
      (Classical.choose_spec (hbij (port i)).exists).2
    let S : Summary n (k' + 1) := (isNew, rootTo, rootFrom, stepTo, stepFrom, okType, portPos)
    have hdToS : ∀ (s : Fin (2 * n - 1)) (i : Fin (k' + 1)), dToS S s i = (d (φ s) (port i) : ℤ) := by
      intro s i
      rcases s with ⟨m, hm⟩
      induction m with
      | zero =>
        simp [dToS, S, rootTo]
      | succ m ih =>
        have hm' : m < 2 * n - 1 := by omega
        have hm2 : m < 2 * (n - 1) := by omega
        have hih := ih hm'
        dsimp only [dToS] at hih ⊢
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton, dif_pos hm2]
        have hst : ((S.2.2.2.1 ⟨m, hm2⟩ i).val : ℤ) - 1 =
            (d (φ ⟨m + 1, hm⟩) (port i) : ℤ) - (d (φ ⟨m, hm'⟩) (port i) : ℤ) := by
          have hd := distD_adj_diff_le_one (f := f) (hφ_adj m hm2) (port i)
          dsimp only [S, stepTo, d] at hd ⊢
          omega
        omega
    have hdFromS : ∀ (s : Fin (2 * n - 1)) (i : Fin (k' + 1)), dFromS S s i = (d (port i) (φ s) : ℤ) := by
      intro s i
      rcases s with ⟨m, hm⟩
      induction m with
      | zero =>
        simp [dFromS, S, rootFrom]
      | succ m ih =>
        have hm' : m < 2 * n - 1 := by omega
        have hm2 : m < 2 * (n - 1) := by omega
        have hih := ih hm'
        dsimp only [dFromS] at hih ⊢
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton, dif_pos hm2]
        have hst : ((S.2.2.2.2.1 ⟨m, hm2⟩ i).val : ℤ) - 1 =
            (d (port i) (φ ⟨m + 1, hm⟩) : ℤ) - (d (port i) (φ ⟨m, hm'⟩) : ℤ) := by
          have hd := distD_adj_diff_le_one (f := f) (hφ_adj m hm2) (port i)
          dsimp only [S, stepFrom, d] at hd ⊢
          omega
        omega
    refine ⟨enc S, ?_⟩
    intro w budget
    have hdec : decode (enc S) w budget = decide (evalSummary n k' S w budget) := by
      dsimp only [decode]
      have hex : ∃ S' : Summary n (k' + 1), enc S' = enc S := ⟨S, rfl⟩
      rw [dif_pos hex]
      have huniq : Classical.choose hex = S := enc.injective (Classical.choose_spec hex)
      rw [huniq]
    rw [hdec, decide_eq_true_eq]
    have hmain := main_proof n k' G port f base hconn hinj hbase0 hf w budget
    have heval_iff : evalSummary n k' S w budget ↔
        (∀ t ≤ w.length,
          (∀ i j, offsetL (k' + 1) w t j - offsetL (k' + 1) w t i ≤ (d (port i) (port j) : ℤ)) ∧
          ∀ v : Fin n, ∃ a : ℤ,
            (Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w t i - (d v (port i) : ℤ)) ≤ a ∧
            a ≤ (Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w t i + (d (port i) v : ℤ)) ∧
            ((frozen v → a = 0) ∧ ∀ j : ℤ, min 0 a ≤ j → j ≤ max 0 a → base v (colF f v j) = true)) ∧
        ((List.range w.length).map (fun t =>
          ((List.finRange n).map (fun v =>
            ((List.range (t + 1)).foldl (fun a j => min
              ((Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i + (d (port i) v : ℤ)))
              (max ((Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i - (d v (port i) : ℤ))) a)) 0 -
             (List.range t).foldl (fun a j => min
              ((Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i + (d (port i) v : ℤ)))
              (max ((Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i - (d v (port i) : ℤ))) a)) 0).natAbs)).sum)).sum ≤ budget := by
      unfold evalSummary
      dsimp only
      have hlo_eq : ∀ t s,
          (Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w t i - dToS S s i) =
          (Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w t i - (d (φ s) (port i) : ℤ)) := by
        intro t s; congr 1; funext i; rw [hdToS s i]
      have hhi_eq : ∀ t s,
          (Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w t i + dFromS S s i) =
          (Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w t i + (d (port i) (φ s) : ℤ)) := by
        intro t s; congr 1; funext i; rw [hdFromS s i]
      have hport_eq : ∀ i j, dFromS S (S.2.2.2.2.2.2 j) i = (d (port i) (port j) : ℤ) := by
        intro i j
        change dFromS S (portPos j) i = _
        rw [hdFromS (portPos j) i, hportPos_φ j]
      have hok_eq : ∀ s a, okS S s a ↔
          ((frozen (φ s) → a = 0) ∧ ∀ j : ℤ, min 0 a ≤ j → j ≤ max 0 a → base (φ s) (colF f (φ s) j) = true) := by
        intro s a
        exact (ok_iff_okType f base hbase0 frozen (φ s) a).symm
      have hcost_eq :
          ((List.range w.length).map (fun t =>
            ((List.finRange (2 * n - 1)).map (fun s =>
              if S.1 s then
                ((List.range (t + 1)).foldl (fun a j => min
                  ((Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i + dFromS S s i))
                  (max ((Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i - dToS S s i)) a)) 0 -
                 (List.range t).foldl (fun a j => min
                  ((Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i + dFromS S s i))
                  (max ((Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i - dToS S s i)) a)) 0).natAbs
              else 0)).sum)).sum =
          ((List.range w.length).map (fun t =>
            ((List.finRange n).map (fun v =>
              ((List.range (t + 1)).foldl (fun a j => min
                ((Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i + (d (port i) v : ℤ)))
                (max ((Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i - (d v (port i) : ℤ))) a)) 0 -
               (List.range t).foldl (fun a j => min
                ((Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i + (d (port i) v : ℤ)))
                (max ((Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i - (d v (port i) : ℤ))) a)) 0).natAbs)).sum)).sum := by
        congr 1
        apply List.map_congr_left
        intro t _
        simp_rw [hlo_eq, hhi_eq]
        let g : Fin n → ℕ := fun v =>
          ((List.range (t + 1)).foldl (fun a j => min
            ((Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i + (d (port i) v : ℤ)))
            (max ((Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i - (d v (port i) : ℤ))) a)) 0 -
           (List.range t).foldl (fun a j => min
            ((Finset.univ : Finset (Fin (k' + 1))).inf' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i + (d (port i) v : ℤ)))
            (max ((Finset.univ : Finset (Fin (k' + 1))).sup' Finset.univ_nonempty (fun i => offsetL (k' + 1) w (j + 1) i - (d v (port i) : ℤ))) a)) 0).natAbs
        exact sum_finRange_eq_sum_filter_bij isNew φ hbij g
      rw [hcost_eq]
      apply and_congr_left'
      apply forall_congr'; intro t
      apply imp_congr_right; intro _
      simp_rw [hport_eq, hlo_eq, hhi_eq, hok_eq]
      apply and_congr_right; intro _
      constructor
      · intro hs v
        obtain ⟨s, ⟨hsnew, hφs⟩, _⟩ := hbij v
        rw [← hφs]
        exact hs s hsnew
      · intro hv s _
        exact hv (φ s)
    dsimp only at hmain
    rw [heval_iff, ← hmain]
    rfl

end PEqualNP.Outside.L_lib_2345.Main


theorem PEqualNP.Outside.L_lib_2345 : (∀ n k : ℕ, 0 < k → k ≤ n →
  let V := Fin n
  let P := Fin k
  let Code := Fin (20*n*k) → Bool
  let Word := List (P × Bool)
  ∃ decode : Code → Word → ℕ → Bool,
    ∀ (G : SimpleGraph V) (port : P → V) (f : V → Fin 3) (base : V → Fin 3 → Bool),
      G.Connected → Function.Injective port → (∀ v, base v (f v) = true) →
      (∀ v z, G.Adj v z → f v ≠ f z) →
      ∃ code : Code, ∀ (w : Word) (budget : ℕ),
        decode code w budget = true ↔
        ∃ u : List (V × Bool), u.length ≤ budget ∧
          u.filterMap (fun e => ((List.finRange k).find? (fun i => port i == e.1)).map
            (fun i => (i,e.2))) = w ∧
          ∀ t ≤ u.length,
            let c := fun v : V =>
              let a := ((u.take t).map (fun e =>
                if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
              Fin.ofNat 3 (((((f v).val : ℤ) + 2*a) % 3).toNat)
            (∀ v, base v (c v) = true) ∧ ∀ v z, G.Adj v z → c v ≠ c z) :=
  PEqualNP.Outside.L_lib_2345.Main.main_2345
