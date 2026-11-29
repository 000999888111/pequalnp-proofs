import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PEqualNP.Outside.L_pcx_638_aux
-- The rooted tree enumeration specializes the local paired-histogram proof from L-pcx-633.
namespace Foundation638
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

namespace K633

theorem card_fiber {n : Nat} {α : Type*} (f : Fin n → α) (x : α) [DecidableEq α] :
    Fintype.card {v // f v = x} = (List.finRange n).countP (fun v => decide (f v=x)) := by
  rw [Fintype.card_subtype, List.countP_eq_length_filter]
  have hd := (List.nodup_finRange n).filter (fun v => decide (f v=x))
  rw [← List.toFinset_card_of_nodup hd]
  congr 1
  ext v
  simp

theorem labels_equiv {n m : Nat} {α : Type*} [DecidableEq α] (A : Fin n → α) (B : Fin m → α)
    (hh : ∀ x, (List.finRange n).countP (fun v => decide (A v=x)) =
      (List.finRange m).countP (fun v => decide (B v=x))) :
    ∃ e : Fin n ≃ Fin m, ∀ v, B (e v) = A v := by
  classical
  let E (x : α) : {v // A v=x} ≃ {v // B v=x} := Fintype.equivOfCardEq (by
    rw [card_fiber A x,card_fiber B x,hh x])
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

theorem slacks_equiv {k n m : Nat}
    (A : Fin n → (Fin (k+1) → Nat) × (Fin (k+1) → Nat))
    (B : Fin m → (Fin (k+1) → Nat) × (Fin (k+1) → Nat))
    (hh : ∀ a b : Fin (k+1) → Nat, (List.finRange n).countP (fun v => decide (∀ i, (A v).1 i = a i ∧ (A v).2 i = b i)) =
      (List.finRange m).countP (fun v => decide (∀ i, (B v).1 i = a i ∧ (B v).2 i = b i))) :
    ∃ e : Fin n ≃ Fin m, ∀ v, B (e v) = A v := by
  classical
  apply labels_equiv
  rintro ⟨a,b⟩
  have h {r} (C : Fin r → (Fin (k+1) → Nat) × (Fin (k+1) → Nat)) (v : Fin r) :
      C v = (a,b) ↔ ∀ i, (C v).1 i = a i ∧ (C v).2 i = b i := by
    constructor
    · intro he; simp [he]
    · intro he; exact Prod.ext (funext (fun i => (he i).1)) (funext (fun i => (he i).2))
  simpa only [h] using hh a b

end K633

namespace King633

theorem trace_eq_of_hist {k n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (p₁ : Fin (k+1) → Fin n₁) (p₂ : Fin (k+1) → Fin n₂)
    (cg₁ : G₁.Connected) (cg₂ : G₂.Connected)
    (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    {H₁ : Fin n₁ → ℤ} {H₂ : Fin n₂ → ℤ}
    (hu₁ : ∀ u v, G₁.Adj u v → |H₁ u - H₁ v| = 1)
    (hu₂ : ∀ u v, G₂.Adj u v → |H₂ u - H₂ v| = 1)
    (hh : ∀ a b : Fin (k+1) → ℕ, (List.finRange n₁).countP (fun v =>
      decide (∀ i, (label G₁ p₁ H₁ v).1 i = a i ∧ (label G₁ p₁ H₁ v).2 i = b i)) =
      (List.finRange n₂).countP (fun v =>
      decide (∀ i, (label G₂ p₂ H₂ v).1 i = a i ∧ (label G₂ p₂ H₂ v).2 i = b i)))
    (w : List (Fin (k+1) × Bool)) (B : ℕ) :
    trace G₁ p₁ H₁ w B ↔ trace G₂ p₂ H₂ w B := by
  obtain ⟨e,he⟩ := K633.slacks_equiv (label G₁ p₁ H₁) (label G₂ p₂ H₂) hh
  exact trace_eq_of_labels p₁ p₂ cg₁ cg₂ hp₁ hp₂ hu₁ hu₂ e he w B

end King633
namespace K633
noncomputable section

variable {k n : Nat}
abbrev P (k : Nat) := Fin (k+1)
def peak (s : P k → Int) (a : P k → Nat) : Int :=
  Finset.univ.sup' Finset.univ_nonempty fun i => s i - a i
def piece (x y : Int) : Int := max 0 x + max 0 (max 0 x + y)
def cost (a b : Fin n → P k → Nat) (s t : P k → Int) : Int :=
  ∑ v, piece (peak s (a v)) (peak t (b v))
def down (s : P k → Int) : P k → Int := fun i => s i-1

theorem peak_le {s : P k → Int} {a : P k → Nat} {j : Int} :
    peak s a ≤ j ↔ ∀ i, s i - a i ≤ j := by
  simp [peak,Finset.sup'_le_iff]
theorem in_peak (s : P k → Int) (a : P k → Nat) (i : P k) :
    s i - a i ≤ peak s a := Finset.le_sup' (fun j => s j - (a j : Int)) (Finset.mem_univ i)
theorem peak_down (s : P k → Int) (a : P k → Nat) : peak (down s) a = peak s a-1 := by
  apply le_antisymm
  · apply peak_le.mpr
    intro i
    have := in_peak s a i
    dsimp [down]; omega
  · have : peak s a ≤ peak (down s) a + 1 := by
      apply peak_le.mpr
      intro i
      have := in_peak (down s) a i
      dsimp [down] at this; omega
    omega

theorem joint_formula (M x y z : Int) (hm : 0 ≤ M) (hx : x ≤ M) (hz : z ≤ -M) :
    (if x ≤ 0 ∧ y ≤ 0 then (1:Int) else 0) =
    1 - 2*(piece x z - piece (x-1) z) + piece x (y-1) - piece (x-1) y := by
  unfold piece
  split <;> omega

theorem joint_sum {k n M : Nat} (a b : Fin n → P k → Nat) (s t : P k → Int)
    (hs : ∀ i, s i ≤ (M:Int)) :
    (∑ v, if (∀ i, s i ≤ a v i) ∧ (∀ i, t i ≤ b v i) then (1:Int) else 0) =
    n - 2*(cost a b s (fun _ => -(M:Int)) - cost a b (down s) (fun _ => -(M:Int))) +
      cost a b s (down t) - cost a b (down s) t := by
  classical
  calc
    _ = ∑ v, (if peak s (a v) ≤ 0 ∧ peak t (b v) ≤ 0 then (1:Int) else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [peak_le, sub_nonpos]
    _ = ∑ v, (1-2*(piece (peak s (a v)) (peak (fun _ => -(M:Int)) (b v)) -
        piece (peak (down s) (a v)) (peak (fun _ => -(M:Int)) (b v))) +
        piece (peak s (a v)) (peak (down t) (b v)) -
        piece (peak (down s) (a v)) (peak t (b v))) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [peak_down]
      apply joint_formula (M:Int) _ _ _ (by omega)
      · apply peak_le.mpr; intro i; have := hs i; omega
      · apply peak_le.mpr; intro i; omega
    _ = _ := by
      simp [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]

theorem measure_n {k n M : Nat} (a b : Fin n → P k → Nat)
    (hb : ∀ v i, b v i < M) :
    cost a b (fun _ => 0) (fun _ => (M:Int)) -
      cost a b (fun _ => 0) (fun _ => (M:Int)-1) = n := by
  classical
  unfold cost
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ _v : Fin n, (1:Int) := by
      apply Finset.sum_congr rfl
      intro v _
      have hx : peak (fun _ : P k => (0:Int)) (a v) ≤ 0 :=
        peak_le.mpr (fun i => by simp)
      have hy := in_peak (fun _ : P k => (M:Int)) (b v) 0
      have hz : peak (fun _ : P k => (M:Int)-1) (b v) =
          peak (fun _ : P k => (M:Int)) (b v)-1 := peak_down _ _
      have hb' := hb v 0
      rw [hz]; unfold piece; omega
    _ = n := by simp

def upperCount {ι α : Type*} [Fintype α] [Fintype ι] (f : α → ι → Nat) (t : ι → Nat) : Int := by
  classical exact ∑ v, if ∀ i, t i ≤ f v i then 1 else 0

def fixedCount {ι α : Type*} [Fintype α] [Fintype ι] (f : α → ι → Nat) (s : Finset ι) (t : ι → Nat) : Int := by
  classical exact ∑ v, if (∀ i, t i ≤ f v i) ∧ (∀ i ∈ s, t i=f v i) then 1 else 0

theorem split_fixed {ι α : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : α → ι → Nat) (s : Finset ι) (t : ι → Nat) (i : ι) (hi : i ∉ s) :
    fixedCount f (insert i s) t =
      fixedCount f s t - fixedCount f s (Function.update t i (t i+1)) := by
  classical
  unfold fixedCount
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hu : (∀ j, Function.update t i (t i+1) j ≤ f v j) ↔
      (∀ j, t j ≤ f v j) ∧ t i < f v i := by
    constructor
    · intro h
      have h' := h i
      simp at h'
      refine ⟨?_,by omega⟩
      intro j; by_cases e : j=i
      · subst j; omega
      · simpa [Function.update_of_ne e] using h j
    · rintro ⟨h,h'⟩ j
      by_cases e : j=i
      · subst j; simpa using h'
      · simpa [Function.update_of_ne e] using h j
  have hf : (∀ j ∈ s, Function.update t i (t i+1) j = f v j) ↔
      ∀ j ∈ s, t j = f v j := by
    apply forall_congr'; intro j; apply forall_congr'; intro hj
    have e : j≠i := by rintro rfl; contradiction
    simp [Function.update_of_ne e]
  simp only [Finset.forall_mem_insert, hu, hf]
  by_cases h : ∀ j, t j ≤ f v j
  · have h' := h i
    by_cases hs : ∀ j ∈ s, t j = f v j <;> by_cases he : t i = f v i <;>
      by_cases hlt : t i < f v i <;> simp [h,hs,he,hlt] <;> omega
  · simp [h]

theorem fixed_all {δ ι : Type*} [Fintype δ] [Fintype ι] (v : δ → ι → Nat) (x : ι → Nat) :
      fixedCount v Finset.univ x = ∑ j, if v j=x then (1:Int) else 0 := by
    classical
    unfold fixedCount
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : v j=x
    · simp [he]
    · have h' : ¬ ∀ i, x i = v j i := fun h => he (funext (fun i => (h i).symm))
      simp [he,h']

theorem upper_identifies {ι α β : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (f : α → ι → Nat) (g : β → ι → Nat) (h : ∀ t, upperCount f t = upperCount g t)
    (x : ι → Nat) :
    (∑ v, if f v = x then (1:Int) else 0) = ∑ v, if g v = x then (1:Int) else 0 := by
  classical
  have aux (s : Finset ι) : ∀ t, fixedCount f s t = fixedCount g s t := by
    induction s using Finset.induction with
    | empty => intro t; simpa [fixedCount,upperCount] using h t
    | @insert i s hi ih =>
      intro t
      rw [split_fixed _ s t i hi,split_fixed _ s t i hi,ih t,ih _]
  exact (fixed_all f x).symm.trans ((aux _ x).trans (fixed_all g x))

theorem bounds_cost {k n M : Nat} (a b : Fin n → P k → Nat)
    (hn : n ≤ M) (s t : P k → Int) (h : ∀ i, |s i| ≤ (M:Int) ∧ |t i| ≤ (M:Int)) :
    0 ≤ cost a b s t ∧ cost a b s t ≤ 3*(M:Int)*M := by
  classical
  have hu (v) : peak s (a v) ≤ M := peak_le.mpr (fun i => by have := (abs_le.mp (h i).1).2; omega)
  have ht (v) : peak t (b v) ≤ M := peak_le.mpr (fun i => by have := (abs_le.mp (h i).2).2; omega)
  constructor
  · apply Finset.sum_nonneg; intro x _; unfold piece; omega
  · calc
      _ ≤ ∑ _v : Fin n, 3 * (M:Int) := by
        apply Finset.sum_le_sum
        intro v _
        have h1 := hu v; have h2 := ht v; unfold piece; omega
      _ = (n:Int) * (3*M) := by simp
      _ ≤ 3*(M:Int)*M := by exact_mod_cast (by nlinarith : n*(3*M) ≤ 3*M*M)

def both {α : Type*} (a b : α → P k → Nat) (v : α) : P k ⊕ P k → Nat :=
  Sum.elim (a v) (b v)

theorem both_upper {n k : Nat} (a b : Fin n → P k → Nat) (x : P k ⊕ P k → Nat) :
    upperCount (both a b) x =
    ∑ v, if (∀ i, (x (.inl i) : Int) ≤ a v i) ∧ (∀ i, (x (.inr i) : Int) ≤ b v i)
      then (1:Int) else 0 := by
  classical
  unfold upperCount
  apply Finset.sum_congr rfl
  intro v _
  simp [both,Sum.forall]

theorem cost_identifies {k n m M : Nat} (hM : 0<M)
    (a b : Fin n → P k → Nat) (c d : Fin m → P k → Nat)
    (hab : ∀ v i, a v i < M ∧ b v i < M) (hcd : ∀ v i, c v i < M ∧ d v i < M)
    (eq : ∀ s t, (∀ i, |s i| ≤ (M:Int) ∧ |t i| ≤ (M:Int)) → cost a b s t = cost c d s t)
    (x : P k ⊕ P k → Nat) :
    (∑ v, if both a b v = x then (1:Int) else 0) =
      ∑ v, if both c d v = x then (1:Int) else 0 := by
  classical
  have hn : (n:Int) = m := by
    rw [← measure_n a b (fun v i => (hab v i).2),
        ← measure_n c d (fun v i => (hcd v i).2)]
    rw [eq _ _ (by intro i; simp [abs_le] <;> omega),eq _ _ (by intro i; simp [abs_le] <;> omega)]
  apply upper_identifies (both a b) (both c d) _ x
  intro q
  by_cases hq : ∀ i, q i ≤ M
  · let s (i : P k) : Int := q (.inl i)
    let t (i : P k) : Int := q (.inr i)
    have hs (i) : 0 ≤ s i ∧ s i ≤ M := by dsimp [s]; exact ⟨by omega, by exact_mod_cast hq (.inl i)⟩
    have ht (i) : 0 ≤ t i ∧ t i ≤ M := by dsimp [t]; exact ⟨by omega, by exact_mod_cast hq (.inr i)⟩
    have h1 := eq s (fun _ => -(M:Int)) (by intro i; have := hs i; simp [abs_le]; omega)
    have h2 := eq (down s) (fun _ => -(M:Int)) (by intro i; have := hs i; simp [down,abs_le]; omega)
    have h3 := eq s (down t) (by intro i; have := hs i; have := ht i; simp [down,abs_le]; omega)
    have h4 := eq (down s) t (by intro i; have := hs i; have := ht i; simp [down,abs_le]; omega)
    rw [both_upper,both_upper]
    change (∑ v, if (∀ i, s i ≤ a v i) ∧ (∀ i, t i ≤ b v i) then (1:Int) else 0) =
      (∑ v, if (∀ i, s i ≤ c v i) ∧ (∀ i, t i ≤ d v i) then (1:Int) else 0)
    rw [joint_sum (M:=M) a b s t (fun i => (hs i).2),joint_sum (M:=M) c d s t (fun i => (hs i).2),
      h1,h2,h3,h4,hn]
  · push_neg at hq
    obtain ⟨i,hi⟩ := hq
    have hp {p : Nat} (e f : Fin p → P k → Nat) (h : ∀ v j, e v j < M ∧ f v j < M) :
        upperCount (both e f) q = 0 := by
      unfold upperCount; apply Finset.sum_eq_zero; intro v _
      have h' : ¬ ∀ j, q j ≤ both e f v j := by
        intro hv; have hg := hv i
        cases i with
        | inl j => have := (h v j).1; change q _ ≤ e v j at hg; omega
        | inr j => have := (h v j).2; change q _ ≤ f v j at hg; omega
      exact if_neg h'
    rw [hp a b hab,hp c d hcd]

theorem count_univ {n : Nat} (Q : Fin n → Prop) [DecidablePred Q] :
    ((List.finRange n).countP (fun i => decide (Q i)) : Int) =
    ∑ v, if Q v then (1:Int) else 0 := by
  rw [← List.toFinset_finRange n, List.sum_toFinset _ (List.nodup_finRange _)]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons v l ih =>
    by_cases hv : Q v <;> simp [List.countP_cons,hv,ih] <;> omega

theorem hist_eq_of_cost {k n m M : Nat} (hM : 0<M)
    (a b : Fin n → P k → Nat) (c d : Fin m → P k → Nat)
    (hab : ∀ v i, a v i < M ∧ b v i < M) (hcd : ∀ v i, c v i < M ∧ d v i < M)
    (eq : ∀ s t, (∀ i, |s i| ≤ (M:Int) ∧ |t i| ≤ (M:Int)) → cost a b s t = cost c d s t)
    (z y : P k → Nat) :
    (List.finRange n).countP (fun v => decide (∀ i, a v i=z i ∧ b v i=y i)) =
    (List.finRange m).countP (fun v => decide (∀ i, c v i=z i ∧ d v i=y i)) := by
  let x : P k ⊕ P k → Nat := Sum.elim z y
  have aux {r : Nat} (A B : Fin r → P k → Nat) :
      ((List.finRange r).countP (fun v => decide (∀ i, A v i=z i ∧ B v i=y i)) : Int) =
        ∑ v, if both A B v = x then (1:Int) else 0 := by
    rw [count_univ (Q:=fun v => ∀ i, A v i=z i ∧ B v i=y i)]
    apply Finset.sum_congr rfl; intro v _
    have h : (∀ i, A v i=z i ∧ B v i=y i) ↔ both A B v = x := by
      constructor
      · intro h; funext j; cases j with
        | inl i => exact (h i).1
        | inr i => exact (h i).2
      · intro h i; exact ⟨congrFun h (.inl i),congrFun h (.inr i)⟩
    simp only [h]
  exact_mod_cast (aux a b).trans ((cost_identifies hM a b c d hab hcd eq x).trans (aux c d).symm)

theorem equal_cost_of_budgets {k n m M : Nat} (hn : n≤M) (hm : m≤M)
    (a b : Fin n → P k → Nat) (c d : Fin m → P k → Nat)
    (he : ∀ s t, (∀ i, |s i| ≤ (M:Int) ∧ |t i| ≤ (M:Int)) → ∀ B : Nat, B≤3*M*M →
      (cost a b s t ≤ B ↔ cost c d s t ≤ B)) :
    ∀ s t, (∀ i, |s i| ≤ (M:Int) ∧ |t i| ≤ (M:Int)) → cost a b s t = cost c d s t := by
  intro s t h
  have ha := bounds_cost a b hn s t h
  have hc := bounds_cost c d hm s t h
  have hTop : ((3*M*M : Nat) : Int) = 3*(M:Int)*M := by push_cast; rfl
  have ea : (cost a b s t).toNat ≤ 3*M*M := by
    exact_mod_cast (show ((cost a b s t).toNat : Int) ≤ ((3*M*M : Nat):Int) by rw [hTop]; omega)
  have ec : (cost c d s t).toNat ≤ 3*M*M := by
    exact_mod_cast (show ((cost c d s t).toNat : Int) ≤ ((3*M*M : Nat):Int) by rw [hTop]; omega)
  have h1 := (he s t h (cost a b s t).toNat ea).mp (by omega)
  have h2 := (he s t h (cost c d s t).toNat ec).mpr (by omega)
  omega

end
end K633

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

theorem unitRunDown {n : Nat} (G : SimpleGraph (Fin n)) (A B : Fin n → Int)
    (pa : PositiveHeight.proper G.Adj A) (pb : PositiveHeight.proper G.Adj B)
    (le : ∀ v, B v ≤ A v) (par : ∀ v, A v%2=B v%2) :
    ∃ w : List (Fin n × Bool), w.length=PositiveHeight.count B A ∧ legal G A w ∧
      ∀ v, A v+2*offsetL n w w.length v=B v := by
  have negProper {X : Fin n → Int} (proper : PositiveHeight.proper G.Adj X) :
      PositiveHeight.proper G.Adj (fun v => -X v) := by
    intro x y e; have hh := proper x y e
    rwa [show -X x - -X y = -(X x-X y) by omega,abs_neg]
  have hc : PositiveHeight.count (fun v => -A v) (fun v => -B v) = PositiveHeight.count B A := by
    unfold PositiveHeight.count; apply Finset.sum_congr rfl; intro v _; rw [show -B v - -A v = A v-B v by omega]
  obtain ⟨f,h0,hN,hg,hs⟩ := PositiveHeight.reach G.Adj (fun _ _ h => h.symm) (fun v => -B v) (negProper pb)
    (fun v => -A v) (negProper pa) (fun v => by have := le v; omega) (fun v => by have := par v; omega)
  rw [hc] at hN hs
  apply wordOfPath G A B (fun j v => -f j v) false
  · funext v; simp [h0]
  · funext v; simp [hN]
  · intro j _; exact negProper (hg j).1
  · intro j hj
    obtain ⟨v,hv,ho⟩ := hs j hj
    exact ⟨v,by dsimp; omega,fun z hz => by rw [ho z hz]⟩

theorem join_runs {n : Nat} (G : SimpleGraph (Fin n)) (A B : Fin n → Int)
    (u v : List (Fin n × Bool)) (hu : legal G A u) (hv : legal G B v)
    (hB : ∀ x, A x+2*offsetL n u u.length x=B x) :
    legal G A (u++v) := by
  intro j hj x y e
  by_cases h : j ≤ u.length
  · simpa only [offsetL_append_left u v h] using hu j h x y e
  · have he : j=u.length+(j-u.length) := by omega
    rw [he,offsetL_append_right,offsetL_append_right]
    have hm : j-u.length ≤ v.length := by rw [List.length_append] at hj; omega
    have h1 := hv (j-u.length) hm x y e
    rw [mul_add,mul_add,← add_assoc,← add_assoc,hB x,hB y]
    exact h1

end King633
namespace King633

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

private theorem sumAbs {n} (L : List (Fin n × Bool)) :
    (∑ v : Fin n, (offsetL n L L.length v).natAbs) ≤ L.length := by
  have h := sum_finRange_natAbs_le_length L
  simpa [← List.ofFn_id, List.map_ofFn, List.sum_ofFn] using h

private theorem segNorm {n} (L : List (Fin n × Bool)) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ L.length) :
    (∑ v : Fin n, (offsetL n L t v-offsetL n L s v).natAbs) ≤ t-s := by
  simp_rw [offsetL_sub L hst]
  exact (sumAbs _).trans <| by simp

theorem physLower {k n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (p : Fin (k+1) → Fin n) (H : Fin n → Int) (hH : ∀ x y, G.Adj x y → |H x-H y|=1)
    (s t : Fin (k+1) → Int) (B : Nat) (hc : checkpoint G p H s t B) :
    K633.cost (fun v i => distD n G (heightColor H) v (p i))
      (fun v i => distD n G (heightColor H) (p i) v) s t ≤ B := by
  obtain ⟨w,hB,leg,j,hj,ports⟩ := hc
  have hj0 := segNorm w (s:=0) (t:=j) (by omega) hj
  simp only [offsetL_zero,sub_zero,Nat.sub_zero] at hj0
  have hj1 := segNorm w (s:=j) (t:=w.length) hj le_rfl
  have total : (∑ v : Fin n, ((offsetL n w j v).natAbs +
          (offsetL n w w.length v-offsetL n w j v).natAbs)) ≤ B := by
    rw [Finset.sum_add_distrib]
    omega
  unfold K633.cost
  calc
    _ ≤ ∑ v : Fin n, (((offsetL n w j v).natAbs +
          (offsetL n w w.length v-offsetL n w j v).natAbs : Nat) : Int) := by
      apply Finset.sum_le_sum
      intro v _
      have x : K633.peak s (fun i => distD n G (heightColor H) v (p i)) ≤ offsetL n w j v := by
        apply Finset.sup'_le; intro i _; dsimp only
        have := physicalDisplacement cg H hH leg hj v (p i)
        have := (ports i).1
        omega
      have y : K633.peak t (fun i => distD n G (heightColor H) (p i) v) ≤ -offsetL n w w.length v := by
        apply Finset.sup'_le; intro i _; dsimp only
        have := physicalDisplacement cg H hH leg le_rfl (p i) v
        have := (ports i).2
        omega
      change K633.piece _ _ ≤ _
      have numeric (q r z w : Int) (hq : q ≤ z) (hr : r ≤ -w) :
          K633.piece q r ≤ ((z.natAbs+(w-z).natAbs:Nat):Int) := by
        unfold K633.piece
        rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs]
        have a := le_abs_self z
        have b := neg_le_abs z
        have c := le_abs_self (w-z)
        have d := neg_le_abs (w-z)
        omega
      exact numeric _ _ _ _ x y
    _ ≤ _ := by exact_mod_cast total

private theorem validOffsets {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    {H : Fin n → Int} (hH : ∀ x y, G.Adj x y → |H x-H y|=1) (f : Fin n → Int)
    (hf : ∀ u v, f v - f u ≤ (distD n G (heightColor H) u v : Int)) :
    ∀ u v, G.Adj u v → |(H u+2*f u)-(H v+2*f v)|=1 := by
  intro u v e
  have h₁ := hf u v
  have h₂ := hf v u
  have d₁ := heightDistance cg hH u v
  have d₂ := heightDistance cg hH v u
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at d₁
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at d₂
  have old := (abs_eq (by decide : (0:Int) ≤ 1)).mp (hH u v e)
  apply (abs_eq (by decide : (0:Int) ≤ 1)).mpr
  omega

private theorem twoCones {k n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (p : Fin (k+1) → Fin n) (H : Fin n → Int) (hH : ∀ x y, G.Adj x y → |H x-H y|=1)
    (s t : Fin (k+1) → Int) :
    let d := distD n G (heightColor H)
    let rise := fun v => max 0 (K633.peak s (fun i => d v (p i)))
    let fin  := fun v => min (rise v) (-K633.peak t (fun i => d (p i) v))
    (∀ u v, G.Adj u v → |(H u+2*rise u)-(H v+2*rise v)|=1) ∧
    (∀ u v, G.Adj u v → |(H u+2*fin u)-(H v+2*fin v)|=1) ∧
    ∀ i, s i ≤ rise (p i) ∧ fin (p i) ≤ - t i := by
  intro d rise fin
  have inpk (S : Fin (k+1) → Int) (a : Fin (k+1) → Nat) (i) :
      S i-a i ≤ K633.peak S a := Finset.le_sup' (fun j => S j - (a j : Int)) (Finset.mem_univ i)
  have dir (u v : Fin n) : rise v-rise u ≤ d u v := by
    have hmax : K633.peak s (fun i => d v (p i)) ≤ rise u + d u v := by
      apply Finset.sup'_le; intro i _
      have h := inpk s (fun i => d u (p i)) i
      have tri := distD_tri G (heightColor H) u v (p i)
      change d u (p i) ≤ d u v + d v (p i) at tri
      change s i-(d u (p i):Int) ≤ _ at h
      change s i-(d v (p i):Int) ≤ _
      have hlow : s i - (d v (p i) : Int) ≤ (s i - (d u (p i):Int)) + (d u v : Int) := by omega
      exact hlow.trans (add_le_add_left (h.trans (le_max_right 0 _)) _)
    dsimp only [rise] at *
    omega
  have rev (u v : Fin n) :
      K633.peak t (fun i => d (p i) u) - K633.peak t (fun i => d (p i) v) ≤ d u v := by
    suffices h : K633.peak t (fun i => d (p i) u) ≤
        K633.peak t (fun i => d (p i) v) + d u v by omega
    apply Finset.sup'_le; intro i _
    have h := inpk t (fun i => d (p i) v) i
    have tri := distD_tri G (heightColor H) (p i) u v
    change d (p i) v ≤ d (p i) u + d u v at tri
    change t i-(d (p i) v:Int) ≤ _ at h
    change t i-(d (p i) u:Int) ≤ _
    have hlow : t i - (d (p i) u : Int) ≤ (t i - (d (p i) v:Int)) + (d u v : Int) := by omega
    exact hlow.trans (add_le_add_left h _)
  refine ⟨validOffsets cg hH rise dir, validOffsets cg hH fin ?_, ?_⟩
  · intro u v
    have := dir u v
    have := rev u v
    change fin v - fin u ≤ d u v
    dsimp only [fin]
    omega
  · intro i
    have h := inpk s (fun j => d (p i) (p j)) i
    have h' := inpk t (fun j => d (p j) (p i)) i
    have zero : d (p i) (p i) = 0 := distD_self G (heightColor H) _
    change s i - (d (p i) (p i):Int) ≤ _ at h
    change t i - (d (p i) (p i):Int) ≤ _ at h'
    simp only [zero, Nat.cast_zero, sub_zero] at h h'
    exact ⟨h.trans (le_max_right 0 _), (min_le_right _ _).trans (neg_le_neg h')⟩

theorem physicalCost {k n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (cg : G.Connected)
    (p : Fin (k+1) → Fin n) (H : Fin n → Int) (hH : ∀ x y, G.Adj x y → |H x-H y|=1)
    (s t : Fin (k+1) → Int) (B : Nat) :
    checkpoint G p H s t B ↔ K633.cost (fun v i => distD n G (heightColor H) v (p i))
      (fun v i => distD n G (heightColor H) (p i) v) s t ≤ (B : Int) := by
  constructor
  · exact physLower cg p H hH s t B
  intro budget
  let d := distD n G (heightColor H)
  let pos (v : Fin n) := K633.peak s (fun i => d v (p i))
  let neg (v : Fin n) := K633.peak t (fun i => d (p i) v)
  let rise (v : Fin n) := max 0 (pos v)
  let last (v : Fin n) := min (rise v) (-neg v)
  let mid (v : Fin n) := H v+2*rise v
  let fin (v : Fin n) := H v+2*last v
  obtain ⟨hmid,hfin,hport⟩ := twoCones cg p H hH s t
  change PositiveHeight.proper G.Adj mid at hmid
  change PositiveHeight.proper G.Adj fin at hfin
  change ∀ i, s i ≤ rise (p i) ∧ last (p i) ≤ -t i at hport
  obtain ⟨w,hw,wleg,wends⟩ := unitRunUp G H mid hH hmid
    (by intro v; dsimp only [mid,rise]; omega) (by intro v; dsimp only [mid]; omega)
  obtain ⟨z,hz,zleg,zends⟩ := unitRunDown G mid fin hmid hfin
    (by intro v; dsimp only [mid,fin,last]; omega) (by intro v; dsimp only [mid,fin]; omega)
  refine ⟨w++z,?_,join_runs G H mid w z wleg zleg wends,w.length, by simp, ?_⟩
  · rw [List.length_append,hw,hz]
    unfold PositiveHeight.count
    rw [← Finset.sum_add_distrib]
    change (∑ v : Fin n, K633.piece (pos v) (neg v)) ≤ (B:Int) at budget
    have eq : ((∑ v : Fin n, ((((mid v-H v)/2).toNat)+(((mid v-fin v)/2).toNat))) : Int) =
        ∑ v : Fin n, K633.piece (pos v) (neg v) := by
      push_cast
      apply Finset.sum_congr rfl
      intro v _
      unfold mid fin last rise K633.piece
      omega
    exact_mod_cast eq.le.trans budget
  · intro i
    have h1 := wends (p i)
    have h2 := zends (p i)
    have h3 := hport i
    rw [offsetL_append_left w z le_rfl,List.length_append,offsetL_append_right]
    dsimp only [mid,fin] at h1 h2
    omega

end King633
namespace King633

theorem label_lt_card {k n : ℕ} {G : SimpleGraph (Fin n)} (cg : G.Connected)
    {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (p : Fin (k+1) → Fin n)
    (v : Fin n) (i : Fin (k+1)) : (label G p H v).1 i < n ∧ (label G p H v).2 i < n := by
  classical
  rcases cg.exists_path_of_dist (p i) v with ⟨walk, hp, hlen⟩
  have hc := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin, hlen] at hc
  have hpos := heightDistance cg hH v (p i)
  have hneg := heightDistance cg hH (p i) v
  rw [(G.dist_comm : G.dist v (p i) = G.dist (p i) v)] at hpos
  rcases label_eq_dir p cg hH v i with ⟨h,h'⟩
  rw [h,h']
  constructor <;> omega

noncomputable def Hist {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (H : Fin n → ℤ)
    (a b : Fin (k+1) → ℕ) : ℕ := by
  classical
  exact (List.finRange n).countP (fun v => decide (∀ i,
    (label G p H v).1 i=a i ∧ (label G p H v).2 i=b i))

theorem from_checkpoint_cost
    (hc : ∀ {k n : ℕ} {G : SimpleGraph (Fin n)} (p : Fin (k+1) → Fin n)
      {H : Fin n → ℤ}, G.Connected → Function.Injective p →
      (∀ u v, G.Adj u v → |H u - H v| = 1) →
      ∀ (s t : Fin (k+1) → ℤ) (B : ℕ), checkpoint G p H s t B ↔
        K633.cost (fun v => (label G p H v).1) (fun v => (label G p H v).2) s t ≤ (B : ℤ))
    {k n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (p₁ : Fin (k+1) → Fin n₁) (p₂ : Fin (k+1) → Fin n₂)
    (cg₁ : G₁.Connected) (cg₂ : G₂.Connected)
    (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    {H₁ : Fin n₁ → ℤ} {H₂ : Fin n₂ → ℤ}
    (hu₁ : ∀ u v, G₁.Adj u v → |H₁ u - H₁ v| = 1)
    (hu₂ : ∀ u v, G₂.Adj u v → |H₂ u - H₂ v| = 1) :
    let M := max n₁ n₂
    let bounded := ∀ (s t : Fin (k+1) → ℤ),
      (∀ i, |s i| ≤ (M : ℤ) ∧ |t i| ≤ (M : ℤ)) → ∀ B ≤ 3*M*M,
      (checkpoint G₁ p₁ H₁ s t B ↔ checkpoint G₂ p₂ H₂ s t B)
    ((∀ a b, Hist G₁ p₁ H₁ a b = Hist G₂ p₂ H₂ a b) ↔ bounded) ∧
      (bounded ↔ ∀ w B, (trace G₁ p₁ H₁ w B ↔ trace G₂ p₂ H₂ w B)) := by
  classical
  intro M bounded
  let A := label G₁ p₁ H₁
  let C := label G₂ p₂ H₂
  have ht (hh : ∀ a b, Hist G₁ p₁ H₁ a b = Hist G₂ p₂ H₂ a b) :
      ∀ w B, trace G₁ p₁ H₁ w B ↔ trace G₂ p₂ H₂ w B :=
    trace_eq_of_hist p₁ p₂ cg₁ cg₂ hp₁ hp₂ hu₁ hu₂ hh
  have hb (tr : ∀ w B, trace G₁ p₁ H₁ w B ↔ trace G₂ p₂ H₂ w B) : bounded := by
    intro s t _ B _
    exact ⟨checkpoint_of_trace hp₁ hp₂ (fun w B => (tr w B).mp) s t B,
      checkpoint_of_trace hp₂ hp₁ (fun w B => (tr w B).mpr) s t B⟩
  have hi (bb : bounded) : ∀ a b, Hist G₁ p₁ H₁ a b = Hist G₂ p₂ H₂ a b := by
    have hn₁ : n₁ ≤ M := Nat.le_max_left ..
    have hn₂ : n₂ ≤ M := Nat.le_max_right ..
    have hM : 0 < M := by have h := (p₁ 0).isLt; omega
    apply K633.hist_eq_of_cost hM (fun v => (A v).1) (fun v => (A v).2)
      (fun v => (C v).1) (fun v => (C v).2)
    · intro v i
      rcases label_lt_card cg₁ hu₁ p₁ v i with ⟨a,b⟩
      exact ⟨a.trans_le hn₁,b.trans_le hn₁⟩
    · intro v i
      rcases label_lt_card cg₂ hu₂ p₂ v i with ⟨a,b⟩
      exact ⟨a.trans_le hn₂,b.trans_le hn₂⟩
    · apply K633.equal_cost_of_budgets hn₁ hn₂
      intro s t hh B hB
      exact (hc p₁ cg₁ hp₁ hu₁ s t B).symm.trans ((bb s t hh B hB).trans (hc p₂ cg₂ hp₂ hu₂ s t B))
  exact ⟨⟨fun hh => hb (ht hh),hi⟩,⟨fun bb => ht (hi bb),hb⟩⟩

end King633
end Foundation638

open Foundation638

theorem paired_histogram_criterion : (
∀ (k n₁ n₂ : ℕ) (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (p₁ : Fin (k+1) → Fin n₁) (p₂ : Fin (k+1) → Fin n₂)
    (H₁ : Fin n₁ → ℤ) (H₂ : Fin n₂ → ℤ),
  G₁.Connected → G₂.Connected → Function.Injective p₁ → Function.Injective p₂ →
  (∀ v z, G₁.Adj v z → |H₁ v - H₁ z| = 1) →
  (∀ v z, G₂.Adj v z → |H₂ v - H₂ z| = 1) →
  let P := Fin (k+1)
  let offset := fun (r : ℕ) (u : List (Fin r × Bool)) (j : ℕ) (v : Fin r) =>
    ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
  let legal := fun (n : ℕ) (G : SimpleGraph (Fin n)) (H : Fin n → ℤ)
      (u : List (Fin n × Bool)) =>
    ∀ j ≤ u.length, ∀ v z, G.Adj v z →
      (H v + 2 * offset n u j v) % 3 ≠ (H z + 2 * offset n u j z) % 3
  let checkpoint := fun (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n)
      (H : Fin n → ℤ) (s t : P → ℤ) (B : ℕ) =>
    ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal n G H u ∧
      ∃ j ≤ u.length, ∀ i, s i ≤ offset n u j (p i) ∧ offset n u u.length (p i) ≤ -(t i)
  let trace := fun (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n)
      (H : Fin n → ℤ) (w : List (P × Bool)) (B : ℕ) =>
    ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal n G H u ∧
      u.filterMap (fun e => ((List.finRange (k+1)).find? (fun i => p i == e.1)).map
        (fun i => (i,e.2))) = w
  let hist := fun (n : ℕ) (G : SimpleGraph (Fin n)) (p : P → Fin n)
      (H : Fin n → ℤ) (a b : P → ℕ) =>
    (List.finRange n).countP (fun v => decide (∀ i,
      (((G.dist (p i) v : ℤ) + H v - H (p i)) / 2).toNat = a i ∧
      (((G.dist (p i) v : ℤ) - H v + H (p i)) / 2).toNat = b i))
  let M := max n₁ n₂
  let bounded := ∀ (s t : P → ℤ), (∀ i, |s i| ≤ (M : ℤ) ∧ |t i| ≤ (M : ℤ)) →
    ∀ B ≤ 3*M*M, (checkpoint n₁ G₁ p₁ H₁ s t B ↔ checkpoint n₂ G₂ p₂ H₂ s t B)
  ((∀ a b, hist n₁ G₁ p₁ H₁ a b = hist n₂ G₂ p₂ H₂ a b) ↔ bounded) ∧
    (bounded ↔ ∀ w B, (trace n₁ G₁ p₁ H₁ w B ↔ trace n₂ G₂ p₂ H₂ w B))
) := by
  classical
  intro k n₁ n₂ G₁ G₂ p₁ p₂ H₁ H₂ c₁ c₂ hp₁ hp₂ hh₁ hh₂
  apply King633.from_checkpoint_cost _ p₁ p₂ c₁ c₂ hp₁ hp₂ hh₁ hh₂
  intro k n G p H cg _ hh s t B
  have hA : (fun v => (King633.label G p H v).1) =
      (fun v i => King633.distD n G (King633.heightColor H) v (p i)) :=
    funext fun v => funext fun i => (King633.label_eq_dir p cg hh v i).1
  have hB : (fun v => (King633.label G p H v).2) =
      (fun v i => King633.distD n G (King633.heightColor H) (p i) v) :=
    funext fun v => funext fun i => (King633.label_eq_dir p cg hh v i).2
  rw [hA,hB]
  exact King633.physicalCost cg p H hh s t B

namespace K638
abbrev V (n : ℕ) := Fin (n+1)
abbrev P (k : ℕ) := Fin (k+1)
abbrev Row (k : ℕ) := (P k→ℕ) × ℤ
abbrev Config (n : ℕ) := SimpleGraph (V n) × (V n→Fin (2*(n+1)+1))
def decodeH {n} (c : Config n) (v : V n) : ℤ := ((c.2 v).val : ℤ)-(n+1:ℕ)
noncomputable def label {n k} (F : SimpleGraph (V n)) (p : P k→V n) (H : V n→ℤ) (v : V n) : Row k :=
  (fun i=>F.dist (p i) v,H v)
end K638

namespace K638Arr
noncomputable section
variable {n k : Nat} {α : Type} [DecidableEq α]
abbrev Fix (p : Fin (k+1) → Fin (n+1)) := {σ : Equiv.Perm (Fin (n+1)) // ∀ i, σ (p i) = p i}
def arrs (p : Fin (k+1) → Fin (n+1)) (l : Fin (n+1) → α) : Finset (Fin (n+1) → α) := by
  classical exact Finset.univ.image (fun σ : Fix p => l ∘ σ.val)

theorem mem_arrs_perm {p : Fin (k+1) → Fin (n+1)} {l f : Fin (n+1) → α} :
    f ∈ arrs p l ↔ ∃ σ : Equiv.Perm (Fin (n+1)), (∀ i,σ (p i)=p i) ∧ f=l ∘ σ := by
  classical
  constructor
  · rintro h
    obtain ⟨σ,_,e⟩ := Finset.mem_image.mp h
    exact ⟨σ.val,σ.property,e.symm⟩
  · rintro ⟨σ,hσ,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨σ,hσ⟩,Finset.mem_univ _,rfl⟩

theorem mem_arrs_iff {p : Fin (k+1) → Fin (n+1)} {l f : Fin (n+1) → α} :
    f ∈ arrs p l ↔ (∀ i, f (p i) = l (p i)) ∧
      ∀ x,(Finset.univ.filter (fun v=>f v=x)).card=(Finset.univ.filter (fun v=>l v=x)).card := by
  classical
  rw [mem_arrs_perm]
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    refine ⟨fun i=>by simp [hσ],fun x=>?_⟩
    simp only [Finset.card_filter]
    exact Equiv.sum_comp σ (fun v=>if l v=x then 1 else 0)
  · rintro ⟨hport,hrow⟩
    let P := Finset.univ.image p
    have heq (v : {v // v ∈ P}) : f v = l v := by
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp v.property
      simpa only [← e] using hport i
    let D := {v // v ∉ P}
    have hsum (g : Fin (n+1)→α) (x : α) :
        (Finset.univ.filter (fun v=>g v=x)).card =
        (∑ v : {v // v ∈ P}, if g v=x then 1 else 0) +
        (∑ v : D, if g v=x then 1 else 0) := by
      rw [Finset.card_filter,← Equiv.sum_comp (Equiv.sumCompl (fun v=>v∈P))
        (fun v=>if g v=x then (1:Nat) else 0), Fintype.sum_sum_type]
      rfl
    have hfib (x : α) : Fintype.card {v : D // f v=x} = Fintype.card {v : D // l v=x} := by
      have hh := hrow x
      rw [hsum,hsum] at hh
      simp_rw [heq] at hh
      simpa only [Fintype.card_subtype,Finset.card_filter] using Nat.add_left_cancel hh
    let e (x : α) : {v : D // f v=x} ≃ {v : D // l v=x} := Fintype.equivOfCardEq (hfib x)
    let τ : Equiv.Perm D := Equiv.ofFiberEquiv e
    let σ := Equiv.Perm.ofSubtype τ
    refine ⟨σ, fun i=>Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [P]), ?_⟩
    funext v
    change f v = l (Equiv.Perm.ofSubtype τ v)
    by_cases hv : v ∈ P
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using hv)]
      exact heq ⟨v,hv⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hv]
      exact (Equiv.ofFiberEquiv_map e ⟨v,hv⟩).symm

theorem card_fix (p : Fin (k+1) → Fin (n+1)) (hp : Function.Injective p) :
    Fintype.card (Fix p) = ((n+1)-(k+1)).factorial := by
  classical
  let P := Finset.univ.image p
  let D := {v // v ∉ P}
  have hpfix (σ : Fix p) {v} (hv : v ∈ P) : σ.val v = v := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact σ.property i
  have hmem (σ : Fix p) (v) : σ.val v ∉ P ↔ v ∉ P := by
    constructor
    · intro hn hv
      apply hn
      rw [hpfix σ hv]
      exact hv
    · intro hn hv
      have he := σ.val.injective (hpfix σ hv)
      exact hn (he ▸ hv)
  let e : Fix p ≃ Equiv.Perm D := {
    toFun := fun σ => σ.val.subtypePerm (hmem σ)
    invFun := fun τ => ⟨Equiv.Perm.ofSubtype τ,
      fun i => Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [P])⟩
    left_inv := fun σ => Subtype.ext (Equiv.Perm.ofSubtype_subtypePerm _ (fun _ h hv => h (hpfix σ hv)))
    right_inv := fun τ => by
      apply Equiv.ext
      intro v
      apply Subtype.ext
      exact Equiv.Perm.ofSubtype_apply_of_mem τ v.property }
  rw [Fintype.card_congr e,Fintype.card_perm]
  change (Fintype.card {v // ¬v∈P}).factorial = _
  rw [Fintype.card_subtype_compl,Fintype.card_coe,Finset.card_image_of_injective _ hp]
  simp

def onto (p : Fin (k+1) → Fin (n+1)) (l : Fin (n+1) → α) (σ : Fix p) : arrs p l :=
  ⟨l ∘ σ.val,mem_arrs_perm.mpr ⟨σ.val,σ.property,rfl⟩⟩

theorem card_arrs_mul {p : Fin (k+1) → Fin (n+1)} (l : Fin (n+1) → α) (hp : Function.Injective p)
    (uniq : ∀ i v,l v=l (p i) ↔ v=p i) :
    (arrs p l).card * (Finset.univ.image l).prod
      (fun x=>(Finset.univ.filter (fun v=>l v=x)).card.factorial) = ((n+1)-(k+1)).factorial := by
  classical
  let S := {σ : Equiv.Perm (Fin (n+1)) // l ∘ σ = l}
  have hfiber (f : arrs p l) : Fintype.card {σ : Fix p // onto p l σ = f} = Fintype.card S := by
    obtain ⟨b,hb,hbf⟩ := mem_arrs_perm.mp f.property
    let e : {σ : Fix p // onto p l σ = f} ≃ S := {
      toFun := fun σ => ⟨b.symm.trans σ.val.val,by
        funext v
        have h := congrFun (congrArg Subtype.val σ.property) (b.symm v)
        change l (σ.val.val (b.symm v)) = f.val (b.symm v) at h
        change l (σ.val.val (b.symm v)) = l v
        simpa only [hbf,Function.comp_apply,Equiv.apply_symm_apply] using h⟩
      invFun := fun τ => ⟨⟨b.trans τ.val,fun i=>by
        rw [Equiv.trans_apply,hb]
        exact (uniq i _).mp (congrFun τ.property (p i))⟩,by
        apply Subtype.ext
        funext v
        change l (τ.val (b v))=f.val v
        simpa only [hbf,Function.comp_apply] using congrFun τ.property (b v)⟩
      left_inv := fun σ=>by
        apply Subtype.ext
        apply Subtype.ext
        ext v
        simp
      right_inv := fun τ=>by
        apply Subtype.ext
        ext v
        simp }
    exact Fintype.card_congr e
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (onto p l))
  rw [Fintype.card_sigma] at hc
  simp_rw [hfiber] at hc
  have hs : Fintype.card S = (Finset.univ.image l).prod
      (fun x=>(Finset.univ.filter (fun v=>l v=x)).card.factorial) := by
    rw [DomMulAct.stabilizer_card' l]
    simp only [Fintype.card_subtype]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id, hs, card_fix p hp] using hc

end
end K638Arr

namespace K638
noncomputable section
open scoped Classical
variable {n k : Nat}
def on (p : P k → V n) (l : V n → Row k) (i : P k) (v : V n) : Prop :=
  (l v).1 0 + (l v).1 i = (l (p i)).1 0
def uniqueLevels (p : P k → V n) (l : V n → Row k) : Prop :=
  ∀ i u v, on p l i u → on p l i v → (l u).1 0=(l v).1 0 → u=v
def parents (p : P k → V n) (l : V n → Row k) (v : V n) : Finset (V n) :=
  Finset.univ.filter fun u =>
    (l u).1 0+1=(l v).1 0 ∧ |(l u).2-(l v).2|=1 ∧ ∀ i,
      if on p l i v then (l u).1 i=(l v).1 i+1 else (l u).1 i+1=(l v).1 i
def Fixed (p : P k → V n) (l : V n → Row k) (c : Config n) : Prop :=
  c.1.IsTree ∧ decodeH c (p 0)=0 ∧
    (∀ x y,c.1.Adj x y → |decodeH c x-decodeH c y|=1) ∧ label c.1 p (decodeH c)=l
abbrev Cut (p : P k → V n) := ↥((Finset.univ : Finset (V n)).erase (p 0))
abbrev Choice (p : P k → V n) (l : V n → Row k) := (v : Cut p) → ↥(parents p l v.val)
end
end K638

namespace K638
noncomputable section
open scoped Classical
variable {n k : Nat} {p : P k → V n} {l : V n → Row k}

theorem chosen (s : Choice p l) (y : Cut p) :
    (l (s y).val).1 0+1=(l y.val).1 0 ∧ |(l (s y).val).2-(l y.val).2|=1 ∧
      ∀i, if on p l i y.val then (l (s y).val).1 i=(l y.val).1 i+1
        else (l (s y).val).1 i+1=(l y.val).1 i := (Finset.mem_filter.mp (s y).property).2

def arc (s : Choice p l) (x y : V n) := ∃ v : Cut p, y=v.val ∧ x=(s v).val

theorem arc_props {s : Choice p l} {x y} (e : arc s x y) :
    (l x).1 0+1 = (l y).1 0 ∧ |(l x).2-(l y).2|=1 ∧ ∀i,
      if on p l i y then (l x).1 i=(l y).1 i+1 else (l x).1 i+1=(l y).1 i := by
  obtain ⟨v,rfl,rfl⟩ := e; exact chosen s v

def treeFrom (s : Choice p l) : SimpleGraph (V n) where
  Adj x y := arc s x y ∨ arc s y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x h; rcases h with h|h <;> have := (arc_props h).1 <;> omega⟩

theorem down_arc (s : Choice p l) (v : V n) (hv : v≠p 0) : ∃u,arc s u v := by
  let y : Cut p := ⟨v,Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩⟩
  exact ⟨(s y).val,y,rfl,rfl⟩

theorem edge_shift {s : Choice p l} {x y} (e : (treeFrom s).Adj x y) (i : P k) :
    (l x).1 i+1=(l y).1 i ∨ (l y).1 i+1=(l x).1 i := by
  rcases e with e|e
  · specialize e; have t := (arc_props e).2.2 i
    split at t <;> omega
  · have t := (arc_props e).2.2 i
    split at t <;> omega

theorem path_lower {s : Choice p l} {x y} (w : (treeFrom s).Walk x y) (i : P k) :
    (l x).1 i≤(l y).1 i+w.length := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have b := edge_shift e i
    simp only [SimpleGraph.Walk.length_cons]; omega

theorem root_walk (s : Choice p l) (hz : ∀v,(l v).1 0=0 ↔ v=p 0) (x : V n) :
    ∃w : (treeFrom s).Walk x (p 0), w.length=(l x).1 0 := by
  suffices gen : ∀ d v, (l v).1 0=d → ∃ w : (treeFrom s).Walk v (p 0), w.length=d by
    exact gen _ x rfl
  intro d; induction d with
  | zero =>
    intro v hv
    rw [(hz v).mp hv]
    exact ⟨.nil,rfl⟩
  | succ d ih =>
    intro v hv
    have ne : v≠p 0 := by intro e; have := (hz v).mpr e; omega
    obtain ⟨u,hu⟩ := down_arc s v ne
    have hd := (arc_props hu).1
    obtain ⟨w,hw⟩ := ih u (by omega)
    have adj : (treeFrom s).Adj v u := Or.inr hu
    exact ⟨.cons adj w,by rw [SimpleGraph.Walk.length_cons,hw]⟩

theorem tree_connected (s : Choice p l) (hz : ∀v,(l v).1 0=0 ↔ v=p 0) :
    (treeFrom s).Connected := by
  constructor
  intro x y
  obtain ⟨a,-⟩ := root_walk s hz x
  obtain ⟨b,-⟩ := root_walk s hz y
  exact a.reachable.trans b.reachable.symm

def indexEdge (s : Choice p l) (v : Cut p) : (treeFrom s).edgeSet :=
  ⟨s((s v).val,v.val),((treeFrom s).mem_edgeSet).mpr (Or.inl ⟨v,rfl,rfl⟩)⟩

theorem indexEdge_bij (s : Choice p l) : Function.Bijective (indexEdge s) := by
  constructor
  · intro u v h
    have e : s((s u).val,u.val)=s((s v).val,v.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp e with h|⟨h1,h2⟩
    · exact Subtype.ext h.2
    · have hu := (chosen s u).1
      have hv := (chosen s v).1
      rw [h1,h2] at hu; omega
  · rintro ⟨x,ex⟩
    induction x using Sym2.inductionOn with
    | _ u v =>
      rcases ((treeFrom s).mem_edgeSet.mp ex) with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
      · exact ⟨i,rfl⟩
      · exact ⟨i,Subtype.ext Sym2.eq_swap⟩

theorem is_treeFrom (s : Choice p l) (hz : ∀v,(l v).1 0=0 ↔ v=p 0) :
    (treeFrom s).IsTree := by
  classical
  apply (treeFrom s).isTree_iff_connected_and_card.mpr
  refine ⟨tree_connected s hz,?_⟩
  let e := Equiv.ofBijective (indexEdge s) (indexEdge_bij s)
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp [Cut]

theorem to_level (s : Choice p l) (hz : ∀v,(l v).1 0=0 ↔ v=p 0) (i : P k)
    (d : Nat) (x : V n) (hx : on p l i x) (hd : d≤(l x).1 0) :
    ∃ y, (l y).1 0=d ∧ on p l i y ∧
      ∃ w : (treeFrom s).Walk x y, w.length=(l x).1 0-d := by
  suffices gen : ∀ (t : Nat) (v : V n), (l v).1 0=d+t → on p l i v →
      ∃ y, (l y).1 0=d ∧ on p l i y ∧ ∃ w : (treeFrom s).Walk v y,w.length=t by
    exact gen ((l x).1 0-d) x (by omega) hx
  intro t; induction t with
  | zero =>
    intro v hv ho
    exact ⟨v,by omega,ho,.nil,rfl⟩
  | succ t ih =>
    intro v hv ho
    have ne : v≠p 0 := by intro e; have := (hz v).mpr e; omega
    obtain ⟨u,hu⟩ := down_arc s v ne
    have hd0 := (arc_props hu).1
    have hd1 := (arc_props hu).2.2 i
    rw [if_pos ho] at hd1
    have hou : on p l i u := by unfold on at ho ⊢; omega
    obtain ⟨y,hy,hy',w,hw⟩ := ih u (by omega) hou
    have adj : (treeFrom s).Adj v u := Or.inr hu
    exact ⟨y,hy,hy',.cons adj w,by rw [SimpleGraph.Walk.length_cons,hw]⟩

theorem onpath_walk (s : Choice p l) (hz : ∀v,(l v).1 0=0 ↔ v=p 0)
    (hp : ∀i, (l (p i)).1 i=0) (unq : uniqueLevels p l) (i : P k) {x : V n}
    (hx : on p l i x) : ∃ w : (treeFrom s).Walk x (p i),w.length=(l x).1 i := by
  have hport : on p l i (p i) := by simp [on,hp]
  have hdist := hx
  unfold on at hdist
  obtain ⟨y,hy,hiy,w,hw⟩ := to_level s hz i ((l x).1 0) (p i) hport (by omega)
  have eq := unq i y x hiy hx hy
  subst y
  exact ⟨w.reverse, by rw [SimpleGraph.Walk.length_reverse,hw]; omega⟩

theorem port_walk (s : Choice p l) (hz : ∀v,(l v).1 0=0 ↔ v=p 0)
    (hp : ∀i,(l (p i)).1 i=0) (hr : ∀i,(l (p 0)).1 i=(l (p i)).1 0)
    (unq : uniqueLevels p l) (i : P k) (x : V n) :
    ∃w : (treeFrom s).Walk x (p i),w.length=(l x).1 i := by
  suffices gen : ∀ d v, (l v).1 0=d →
        ∃w : (treeFrom s).Walk v (p i), w.length=(l v).1 i by exact gen _ x rfl
  intro d; induction d with
  | zero =>
    intro v hv
    rw [(hz v).mp hv]
    exact onpath_walk s hz hp unq i (by simp [on,hp,hr])
  | succ d ih =>
    intro v hv
    by_cases ho : on p l i v
    · exact onpath_walk s hz hp unq i ho
    have ne : v≠p 0 := by intro e; have := (hz v).mpr e; omega
    obtain ⟨u,hu⟩ := down_arc s v ne
    have hd0 := (arc_props hu).1
    have hd1 := (arc_props hu).2.2 i
    rw [if_neg ho] at hd1
    obtain ⟨w,hw⟩ := ih u (by omega)
    have adj : (treeFrom s).Adj v u := Or.inr hu
    exact ⟨.cons adj w, by rw [SimpleGraph.Walk.length_cons,hw,hd1]⟩

theorem tree_dist (s : Choice p l) (hz : ∀v,(l v).1 0=0 ↔ v=p 0)
    (hp : ∀i,(l (p i)).1 i=0) (hr : ∀i,(l (p 0)).1 i=(l (p i)).1 0)
    (unq : uniqueLevels p l) (i : P k) (x : V n) :
    (treeFrom s).dist (p i) x=(l x).1 i := by
  rw [SimpleGraph.dist_comm]
  obtain ⟨w,hw⟩ := port_walk s hz hp hr unq i x
  obtain ⟨q,hq⟩ := (tree_connected s hz).exists_walk_length_eq_dist x (p i)
  have hh := path_lower q i
  rw [hp,zero_add,hq] at hh
  have lo := (treeFrom s).dist_le w
  omega
end
end K638

namespace K638
noncomputable section
open scoped Classical
variable {n k : Nat} {p : P k → V n} {l : V n → Row k}

def valFor (l : V n → Row k) (hb : ∀v,|(l v).2|≤(n+1:Int)) (v : V n) :
    Fin (2*(n+1)+1) :=
  ⟨((l v).2+(n+1:Nat)).toNat,by have := abs_le.mp (hb v); omega⟩

def treeConfig (s : Choice p l) (hb : ∀v,|(l v).2|≤(n+1:Int)) :
    Config n := (treeFrom s,valFor l hb)

theorem treeConfig_val (s : Choice p l) (hb : ∀v,|(l v).2|≤(n+1:Int)) (v) :
    decodeH (treeConfig s hb) v=(l v).2 := by
  have := abs_le.mp (hb v); unfold decodeH treeConfig valFor; dsimp; omega

theorem treeConfig_fixed (s : Choice p l) (hz : ∀v,(l v).1 0=0 ↔ v=p 0)
    (hp : ∀i,(l (p i)).1 i=0) (hr : ∀i,(l (p 0)).1 i=(l (p i)).1 0)
    (hH : (l (p 0)).2=0) (hb : ∀v,|(l v).2|≤(n+1:Int)) (unq : uniqueLevels p l) :
    Fixed p l (treeConfig s hb) := by
  refine ⟨is_treeFrom s hz, (treeConfig_val s hb _).trans hH,?_,?_⟩
  · intro x y h
    rw [treeConfig_val,treeConfig_val]
    rcases (show arc s x y ∨ arc s y x from h) with h|h
    · exact (arc_props h).2.1
    · rw [abs_sub_comm]; exact (arc_props h).2.1
  · funext x
    apply Prod.ext
    · funext i; exact tree_dist s hz hp hr unq i x
    · exact treeConfig_val s hb x

def rootStep (F : SimpleGraph (V n)) (r u v : V n) :=
  F.Adj u v ∧ F.dist r u+1=F.dist r v

def ParentFacts (F : SimpleGraph (V n)) (p : P k → V n) :=
  (∀v, v≠p 0 → ∃! u, rootStep F (p 0) u v) ∧
  ∀ u v, rootStep F (p 0) u v → ∀i,
    if F.dist (p 0) v+F.dist (p i) v=F.dist (p 0) (p i) then F.dist (p i) u=F.dist (p i) v+1
      else F.dist (p i) u+1=F.dist (p i) v

def parentPick {c : Config n} (h : Fixed p l c) (facts : ParentFacts c.1 p) :
    Choice p l := fun v => by
  let z := facts.1 v.val (Finset.mem_erase.mp v.property).1
  refine ⟨z.choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [← h.2.2.2]
  have hh := z.choose_spec.1
  refine ⟨hh.2,h.2.2.1 _ _ hh.1,fun i=>?_⟩
  have t := facts.2 _ _ hh i
  by_cases e : c.1.dist (p 0) v.val+c.1.dist (p i) v.val=c.1.dist (p 0) (p i)
  · simpa [on,label,e] using t
  · simpa [on,label,e] using t

theorem pick_spec {c : Config n} (h : Fixed p l c) (facts : ParentFacts c.1 p) (v : Cut p) :
    rootStep c.1 (p 0) ((parentPick h facts v).val) v.val :=
  (facts.1 v.val (Finset.mem_erase.mp v.property).1).choose_spec.1

theorem pick_iff {c : Config n} (h : Fixed p l c) (facts : ParentFacts c.1 p) (x y : V n) :
    arc (parentPick h facts) x y ↔ rootStep c.1 (p 0) x y := by
  constructor
  · rintro ⟨v,rfl,rfl⟩; exact pick_spec h facts v
  · intro e
    have ne : y≠p 0 := by
      rintro rfl; have hd := e.2; rw [SimpleGraph.dist_self] at hd; omega
    let v : Cut p := ⟨y, Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
    have pk := pick_spec h facts v
    exact ⟨v,rfl,(facts.1 y ne).unique e pk⟩

theorem tr_walk_par {F : SimpleGraph (V n)} {J : V n → Int}
    (hh : ∀x y,F.Adj x y→|J x-J y|=1) {x y} (w : F.Walk x y) :
    (J x-J y)%2=(w.length:Int)%2 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have h := (abs_eq (by decide : (0:Int)≤1)).mp (hh _ _ e)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem step_sides {F : SimpleGraph (V n)} {J : V n → Int} (cn : F.Connected)
    (hh : ∀x y,F.Adj x y→|J x-J y|=1) (r : V n) {x y} (e : F.Adj x y) :
    rootStep F r x y ∨ rootStep F r y x := by
  have l1 := cn.dist_triangle (u:=r) (v:=x) (w:=y)
  have l2 := cn.dist_triangle (u:=r) (v:=y) (w:=x)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at l1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at l2
  obtain ⟨a,ha⟩ := cn.exists_walk_length_eq_dist r x
  obtain ⟨b,hb⟩ := cn.exists_walk_length_eq_dist r y
  have ax := tr_walk_par hh a
  have ay := tr_walk_par hh b
  rw [ha] at ax; rw [hb] at ay
  have exy := (abs_eq (by decide : (0:Int)≤1)).mp (hh x y e)
  unfold rootStep
  by_cases h : F.dist r x+1=F.dist r y
  · exact Or.inl ⟨e,h⟩
  · exact Or.inr ⟨e.symm,by omega⟩

theorem pick_graph {c : Config n} (h : Fixed p l c) (facts : ParentFacts c.1 p) :
    treeFrom (parentPick h facts)=c.1 := by
  ext x y
  change (arc _ x y ∨ arc _ y x) ↔ _
  rw [pick_iff, pick_iff]
  constructor
  · rintro (h|h)
    · exact h.1
    · exact h.1.symm
  · exact step_sides h.1.connected h.2.2.1 (p 0)

def treeEquiv (geom : ∀F : SimpleGraph (V n), F.IsTree → ParentFacts F p)
    (hz : ∀v,(l v).1 0=0 ↔ v=p 0)
    (hp : ∀i,(l (p i)).1 i=0) (hr : ∀i,(l (p 0)).1 i=(l (p i)).1 0)
    (hH : (l (p 0)).2=0) (hb : ∀v,|(l v).2|≤(n+1:Int)) (unq : uniqueLevels p l) :
    {c : Config n // Fixed p l c} ≃ Choice p l where
  toFun c := parentPick c.property (geom _ c.property.1)
  invFun s := ⟨treeConfig s hb,treeConfig_fixed s hz hp hr hH hb unq⟩
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · exact pick_graph c.property (geom _ c.property.1)
    · funext x; apply Fin.ext
      have h := congrArg (fun f : V n → Row k => (f x).2) c.property.2.2.2
      change decodeH c.val x=(l x).2 at h
      change ((l x).2+(n+1:Nat)).toNat=_
      unfold decodeH at h; omega
  right_inv s := by
    funext v; apply Subtype.ext
    let c := treeConfig s hb
    have hc := treeConfig_fixed s hz hp hr hH hb unq
    have h1 := pick_spec hc (geom _ hc.1) v
    let u := (parentPick hc (geom _ hc.1) v).val
    have h2 : rootStep c.1 (p 0) (s v).val v.val := by
      refine ⟨Or.inl ⟨v,rfl,rfl⟩,?_⟩
      change (treeFrom s).dist (p 0) (s v).val+1=(treeFrom s).dist (p 0) v.val
      rw [tree_dist s hz hp hr unq,tree_dist s hz hp hr unq]
      exact (chosen s v).1
    exact ((geom _ hc.1).1 v.val (Finset.mem_erase.mp v.property).1).unique h1 h2

theorem fixed_count_aux (p : P k → V n) (l : V n → Row k)
    (geom : ∀F : SimpleGraph (V n), F.IsTree → ParentFacts F p)
    (uniq : ∀c : Config n, Fixed p l c → uniqueLevels p l)
    (hz : ∀v,(l v).1 0=0 ↔ v=p 0)
    (hp : ∀i,(l (p i)).1 i=0) (hr : ∀i,(l (p 0)).1 i=(l (p i)).1 0)
    (hH : (l (p 0)).2=0) (hb : ∀v,|(l v).2|≤(n+1:Int)) :
    Fintype.card {c : Config n // Fixed p l c} =
    if uniqueLevels p l then ∏v∈(Finset.univ.erase (p 0)),(parents p l v).card else 0 := by
  classical
  split
  · rename_i h
    rw [Fintype.card_congr (treeEquiv geom hz hp hr hH hb h)]
    unfold Choice
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact Finset.prod_attach (Finset.univ.erase (p 0)) (fun v => (parents p l v).card)
  · rename_i h
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun x => h (uniq x.val x.property)⟩

end
end K638

namespace K638
open SimpleGraph
section
variable {U : Type*} {F : SimpleGraph U}

theorem tree_unique (h : F.IsTree) (r t u v : U)
    (hu : F.dist r u + F.dist t u = F.dist r t)
    (hv : F.dist r v + F.dist t v = F.dist r t)
    (he : F.dist r u = F.dist r v) : u = v := by
  classical
  obtain ⟨pu, _, hpu⟩ := h.connected.exists_path_of_dist r u
  obtain ⟨qu, _, hqu⟩ := h.connected.exists_path_of_dist u t
  obtain ⟨pv, _, hpv⟩ := h.connected.exists_path_of_dist r v
  obtain ⟨qv, _, hqv⟩ := h.connected.exists_path_of_dist v t
  have eu : (pu.append qu).length = F.dist r t := by
    rw [Walk.length_append, hpu, hqu, F.dist_comm (u:=u) (v:=t)]
    exact hu
  have ev : (pv.append qv).length = F.dist r t := by
    rw [Walk.length_append, hpv, hqv, F.dist_comm (u:=v) (v:=t)]
    exact hv
  have em := (h.existsUnique_path r t).unique
    ((pu.append qu).isPath_of_length_eq_dist eu)
    ((pv.append qv).isPath_of_length_eq_dist ev)
  have gl : pu.length = pv.length := hpu.trans (he.trans hpv.symm)
  have gu : (pu.append qu).getVert pu.length = u := by simp [Walk.getVert_append']
  have gv : (pv.append qv).getVert pv.length = v := by simp [Walk.getVert_append']
  calc u = (pu.append qu).getVert pu.length := gu.symm
       _ = (pv.append qv).getVert pv.length := by rw [em, gl]
       _ = v := gv

theorem tree_parent (h : F.IsTree) (r v : U) (hvr : v ≠ r) :
    ∃! u, F.Adj u v ∧ F.dist r u + 1 = F.dist r v := by
  classical
  obtain ⟨p, _, hp⟩ := h.connected.exists_path_of_dist r v
  have hp0 : p.length ≠ 0 := by
    intro hz
    apply Ne.symm hvr
    exact h.connected.dist_eq_zero_iff.mp (hp.symm.trans hz)
  have e := p.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (Nat.pos_of_ne_zero hp0))
  have hd := F.dist_le p.dropLast
  rw [Walk.length_dropLast, hp] at hd
  have hdepth : F.dist r p.penultimate + 1 = F.dist r v := by
    rcases h.dist_eq_dist_add_one_of_adj r e with ha | ha <;> omega
  refine ⟨p.penultimate, ⟨e,hdepth⟩, ?_⟩
  rintro w ⟨hw,hdw⟩
  apply tree_unique h r v w p.penultimate
  · rwa [dist_eq_one_iff_adj.mpr hw.symm]
  · rwa [dist_eq_one_iff_adj.mpr e.symm]
  · omega

private theorem geomOnOfMem (h : F.IsTree) {r t v : U} (p : F.Walk r t)
    (hp : p.length = F.dist r t) (hv : v ∈ p.support) :
    F.dist r v + F.dist t v = F.dist r t := by
  obtain ⟨x,y,hxy⟩ := Walk.mem_support_iff_exists_append.mp hv
  rw [hxy, Walk.length_append] at hp
  have hx := F.dist_le x
  have hy := F.dist_le y
  have hh := h.connected.dist_triangle (u:=r) (v:=v) (w:=t)
  rw [F.dist_comm (u:=t) (v:=v)]
  omega

theorem tree_parent_dist (h : F.IsTree) (r t u v : U)
    (e : F.Adj u v) (hd : F.dist r u + 1 = F.dist r v) :
    if F.dist r v + F.dist t v = F.dist r t then F.dist t u = F.dist t v + 1
    else F.dist t u + 1 = F.dist t v := by
  classical
  have hs := h.dist_eq_dist_add_one_of_adj t e
  split
  next hon =>
    have hh := h.connected.dist_triangle (u:=r) (v:=u) (w:=t)
    rw [F.dist_comm (u:=u) (v:=t)] at hh
    omega
  next hoff =>
    rcases hs with hs | hs
    · exfalso
      obtain ⟨a, _, ha⟩ := h.connected.exists_path_of_dist r u
      obtain ⟨b, _, hb⟩ := h.connected.exists_path_of_dist r t
      obtain ⟨c, _, hc⟩ := h.connected.exists_path_of_dist t v
      have hv : v ∉ a.support := by
        intro hh
        have ll := (F.dist_le (a.takeUntil v hh)).trans (a.length_takeUntil_le_length hh)
        omega
      have hu : u ∉ c.support := by
        intro hh
        have ll := (F.dist_le (c.takeUntil u hh)).trans (c.length_takeUntil_le_length hh)
        omega
      have hbri := isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic e
      have hed := isBridge_iff_forall_walk_mem_edges.mp hbri ((a.reverse.append b).append c)
      simp only [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at hed
      rcases hed with (he | he) | he
      · exact hv (a.snd_mem_support_of_mem_edges he)
      · exact hoff (geomOnOfMem h b hb (b.snd_mem_support_of_mem_edges he))
      · exact hu (c.fst_mem_support_of_mem_edges he)
    · exact hs.symm

end
end K638

namespace K638
noncomputable section
open scoped Classical
variable {n k : Nat}

theorem fixed_count (p : P k → V n) (l : V n → Row k)
    (hz : ∀v,(l v).1 0=0 ↔ v=p 0)
    (hp : ∀i,(l (p i)).1 i=0) (hr : ∀i,(l (p 0)).1 i=(l (p i)).1 0)
    (hH : (l (p 0)).2=0) (hb : ∀v,|(l v).2|≤(n+1:Int)) :
    Fintype.card {c : Config n // Fixed p l c} =
    if uniqueLevels p l then ∏v∈(Finset.univ.erase (p 0)),(parents p l v).card else 0 := by
  apply fixed_count_aux p l _ _ hz hp hr hH hb
  · intro F h
    exact ⟨fun v hv => tree_parent h (p 0) v hv,fun u v e i =>
      tree_parent_dist h (p 0) (p i) u v e.1 e.2⟩
  · intro c hc
    rw [← hc.2.2.2]
    exact fun i u v hu hv he => tree_unique hc.1 (p 0) (p i) u v hu hv he

end
end K638

namespace K638

noncomputable section
open scoped Classical

variable {n k : Nat} (p : P k → V n) (l : V n → Row k) (σ : Equiv.Perm (V n))

theorem on_relabel (fix : ∀ i, σ (p i)=p i) (i : P k) (v : V n) :
    on p (l ∘ σ) i v ↔ on p l i (σ v) := by
  simp [on,fix]

theorem unique_relabel (fix : ∀ i, σ (p i)=p i) :
    uniqueLevels p (l ∘ σ) ↔ uniqueLevels p l := by
  constructor
  · intro h i u v hu hv hlev
    obtain ⟨u, rfl⟩ := σ.surjective u
    obtain ⟨v, rfl⟩ := σ.surjective v
    exact congrArg σ (h i u v ((on_relabel p l σ fix i u).mpr hu)
      ((on_relabel p l σ fix i v).mpr hv) hlev)
  · intro h i u v hu hv hlev
    exact σ.injective (h i (σ u) (σ v) ((on_relabel p l σ fix i u).mp hu)
      ((on_relabel p l σ fix i v).mp hv) hlev)

theorem parent_relabel (fix : ∀ i, σ (p i)=p i) (u v : V n) :
    u ∈ parents p (l ∘ σ) v ↔ σ u ∈ parents p l (σ v) := by
  simp only [parents,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,
    on_relabel p l σ fix]

theorem parent_card_relabel (fix : ∀ i, σ (p i)=p i) (v : V n) :
    (parents p (l ∘ σ) v).card=(parents p l (σ v)).card := by
  have h : (parents p (l ∘ σ) v).map σ.toEmbedding = parents p l (σ v) := by
    ext u
    obtain ⟨w,rfl⟩ := σ.surjective u
    rw [←parent_relabel p l σ fix w v]
    exact Finset.mem_map' σ.toEmbedding
  rw [←h,Finset.card_map]

theorem relabel (fix : ∀ i, σ (p i)=p i) :
    (if uniqueLevels p (l ∘ σ) then
      ∏ v ∈ Finset.univ.erase (p 0), (parents p (l ∘ σ) v).card else 0) =
    (if uniqueLevels p l then
      ∏ v ∈ Finset.univ.erase (p 0), (parents p l v).card else 0) := by
  apply if_congr (unique_relabel p l σ fix) _ rfl
  simp only [parent_card_relabel p l σ fix]
  have hm : (Finset.univ.erase (p 0)).map σ.toEmbedding=Finset.univ.erase (p 0) := by
    rw [Finset.map_erase]; simp [fix]
  have eq := Finset.prod_map (Finset.univ.erase (p 0)) σ.toEmbedding (fun v=>(parents p l v).card)
  rw [hm] at eq
  exact eq.symm

end
end K638

open Foundation638
namespace K638

def agrees {n k} (p : P k→V n) (G : SimpleGraph (V n)) (H : V n→ℤ)
    (F : SimpleGraph (V n)) (J : V n→ℤ) : Prop :=
  ∀ s t : P k→ℤ, (∀i, |s i|≤(n+1:ℕ) ∧ |t i|≤(n+1:ℕ)) → ∀ B ≤ 3*(n+1)*(n+1),
    (King633.checkpoint G p H s t B ↔ King633.checkpoint F p J s t B)

theorem coord {n k} {G : SimpleGraph (V n)} (cg : G.Connected) (p : P k → V n) (H : V n → ℤ)
    (hg : ∀x y,G.Adj x y→|H x-H y|=1) (v : V n) (i : P k) :
    (King633.label G p H v).1 i+(King633.label G p H v).2 i=G.dist (p i) v ∧
    ((King633.label G p H v).1 i : ℤ)-(King633.label G p H v).2 i=H v-H (p i) := by
  classical
  obtain ⟨e,e'⟩ := King633.label_eq_dir p cg hg v i
  have u := King633.heightDistance cg hg v (p i)
  have d := King633.heightDistance cg hg (p i) v
  rw [(G.dist_comm : G.dist v (p i) = G.dist (p i) v)] at u
  rw [e,e']
  omega

theorem hist_fiber {n k} (F : SimpleGraph (V n)) (p : P k→V n) (J : V n→ℤ) (x : King633.Sig k) :
    King633.Hist F p J x.1 x.2 = (Finset.univ.filter (fun v => King633.label F p J v=x)).card := by
  classical
  unfold King633.Hist
  have e : (fun v => decide (∀i, (King633.label F p J v).1 i=x.1 i ∧ (King633.label F p J v).2 i=x.2 i)) =
      (fun v => decide (King633.label F p J v = x)) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro ht
      exact Prod.ext (funext fun i=>(ht i).1) (funext fun i=>(ht i).2)
    · intro h i
      rw [h]
      exact ⟨rfl,rfl⟩
  rw [e,List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext v
  simp

theorem sig_perm {n k} (p : P k→V n) (hp : Function.Injective p) (G F : SimpleGraph (V n))
    (H J : V n→ℤ) (cg : G.Connected) (cf : F.Connected)
    (hg : ∀x y,G.Adj x y → |H x-H y|=1) (hf : ∀x y,F.Adj x y → |J x-J y|=1) :
    agrees p G H F J ↔ ∃ σ : Equiv.Perm (V n),∀ v,King633.label G p H (σ v)=King633.label F p J v := by
  classical
  have th := (paired_histogram_criterion k (n+1) (n+1) G F p p H J cg cf hp hp hg hf).1
  change ((∀a b, King633.Hist G p H a b = King633.Hist F p J a b) ↔ ∀s t : P k→ℤ,
    (∀i,|s i| ≤ (max (n+1) (n+1):ℕ) ∧ |t i| ≤ (max (n+1) (n+1):ℕ)) →
    ∀ B ≤ 3*(max (n+1) (n+1))*(max (n+1) (n+1)),
    (King633.checkpoint G p H s t B ↔ King633.checkpoint F p J s t B)) at th
  simp only [max_self] at th
  constructor
  · intro hh
    have hc (x : King633.Sig k) : (Finset.univ.filter (fun v=>King633.label F p J v=x)).card =
        (Finset.univ.filter (fun v=>King633.label G p H v=x)).card := by
      rw [←hist_fiber,←hist_fiber]
      exact (th.mpr hh x.1 x.2).symm
    let e (x:King633.Sig k) : {v // King633.label F p J v=x} ≃ {v // King633.label G p H v=x} :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hc x)
    exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  · rintro ⟨σ,hs⟩
    apply th.mp
    intro a b
    let x : King633.Sig k := (a,b)
    change King633.Hist G p H x.1 x.2 = King633.Hist F p J x.1 x.2
    rw [hist_fiber,hist_fiber]
    simp only [Finset.card_filter]
    have he := Equiv.sum_comp σ (fun v=>if King633.label G p H v=x then (1:Nat) else 0)
    simpa only [hs] using he.symm

theorem row_perm {n k} (p : P k→V n) (hp : Function.Injective p) (G : SimpleGraph (V n))
    (H : V n→ℤ) (F : SimpleGraph (V n)) (J : V n→ℤ) (cg : G.Connected) (cf : F.Connected)
    (hg : ∀x y,G.Adj x y → |H x-H y|=1) (hf : ∀x y,F.Adj x y → |J x-J y|=1)
    (h0 : H (p 0)=0) (j0 : J (p 0)=0) :
    agrees p G H F J ↔ ∃ σ : Equiv.Perm (V n), (∀i,σ (p i)=p i) ∧ label F p J=label G p H ∘ σ := by
  rw [sig_perm p hp G F H J cg cf hg hf]
  constructor
  · rintro ⟨σ,h⟩
    have dst (v : V n) (i : P k) : G.dist (p i) (σ v)= F.dist (p i) v := by
      rw [← (coord cg p H hg (σ v) i).1, ← (coord cf p J hf v i).1,h v]
    have ht (v : V n) : H (σ v)=J v := by
      have x := (coord cg p H hg (σ v) 0).2
      rw [h v] at x
      have y := (coord cf p J hf v 0).2
      rw [h0] at x
      rw [j0] at y
      omega
    refine ⟨σ,fun i=> (cg.dist_eq_zero_iff.mp ((dst (p i) i).trans F.dist_self)).symm,?_⟩
    funext v
    exact Prod.ext (funext fun i=>(dst v i).symm) (ht v).symm
  · rintro ⟨σ,fix,h⟩
    have eqv (v) := congrFun h v
    have eqd (v i) : F.dist (p i) v = G.dist (p i) (σ v) := congrFun (congrArg Prod.fst (eqv v)) i
    have eqh (v) : J v = H (σ v) := congrArg Prod.snd (eqv v)
    refine ⟨σ,fun v=>?_⟩
    apply Prod.ext <;> funext i <;> simp only [King633.label, ← eqd, eqh,fix]

end K638

namespace K638
noncomputable section
open scoped Classical

def hostSet {n k} (p : P k → V n) (G : SimpleGraph (V n)) (H : V n→ℤ) : Finset (Config n) :=
  Finset.univ.filter fun c=>c.1.IsTree ∧ decodeH c (p 0)=0 ∧
    (∀x y,c.1.Adj x y → |decodeH c x-decodeH c y|=1) ∧ agrees p G H c.1 (decodeH c)

def ways {n k} (p : P k→V n) (l : V n→Row k) : ℕ :=
  if uniqueLevels p l then ∏v∈Finset.univ.erase (p 0),(parents p l v).card else 0

theorem height_bound {n k} (p : P k→V n) (G : SimpleGraph (V n)) (H : V n→ℤ)
    (cg : G.Connected) (zH : H (p 0)=0) (hh : ∀x y,G.Adj x y → |H x-H y|=1) (v : V n) :
    |H v| ≤ (n+1:ℕ) := by
  obtain ⟨a,b⟩ := coord cg p H hh v 0
  obtain ⟨w,hw,hlen⟩ := cg.exists_path_of_dist (p 0) v
  have le := hw.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support,Fintype.card_fin,hlen] at le
  rw [zH,sub_zero] at b
  apply abs_le.mpr
  constructor <;> omega

theorem geometry_total {n k} (p : P k→V n) (hp : Function.Injective p) (G : SimpleGraph (V n)) (H : V n→ℤ)
    (cg : G.Connected) (zH : H (p 0)=0) (hh : ∀x y,G.Adj x y → |H x-H y|=1)
    (closed : ∀ (l : V n→Row k), (∀v,(l v).1 0=0 ↔ v=p 0) → (∀i,(l (p i)).1 i=0) →
      (∀i,(l (p 0)).1 i=(l (p i)).1 0) → (l (p 0)).2=0 → (∀v,|(l v).2|≤(n+1:ℕ)) →
      Fintype.card {c : Config n // Fixed p l c} = ways p l) :
    (hostSet p G H).card * ((Finset.univ.image (label G p H)).prod (fun x=>
      ((Finset.univ.filter fun v=>label G p H v=x).card).factorial)) =
      if uniqueLevels p (label G p H) then ((n+1)-(k+1)).factorial *
        ∏v∈Finset.univ.erase (p 0),(parents p (label G p H) v).card else 0 := by
  classical
  let ref := label G p H
  let obs (c : Config n) := label c.1 p (decodeH c)
  have mc (c : Config n) : c∈hostSet p G H ↔ c.1.IsTree ∧ decodeH c (p 0)=0 ∧
      (∀x y,c.1.Adj x y → |decodeH c x-decodeH c y|=1) ∧ obs c∈K638Arr.arrs p ref := by
    simp only [hostSet,Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨tr,z,u,q⟩
      exact ⟨tr,z,u,K638Arr.mem_arrs_perm.mpr ((row_perm p hp G H _ _ cg tr.connected hh u zH z).mp q)⟩
    · rintro ⟨tr,z,u,m⟩
      exact ⟨tr,z,u,(row_perm p hp G H _ _ cg tr.connected hh u zH z).mpr (K638Arr.mem_arrs_perm.mp m)⟩
  have fbr (l : V n→Row k) (hm : l∈K638Arr.arrs p ref) :
      ((hostSet p G H).filter fun c=>obs c=l).card=ways p ref := by
    have ms (c : Config n) : c∈(hostSet p G H).filter (fun c=>obs c=l) ↔ Fixed p l c := by
      rw [Finset.mem_filter,mc]
      constructor
      · rintro ⟨⟨tr,z,u,_⟩,e⟩
        exact ⟨tr,z,u,e⟩
      · rintro ⟨tr,z,u,e⟩
        have eqv : obs c=l := e
        exact ⟨⟨tr,z,u,eqv ▸ hm⟩,eqv⟩
    rw [← Fintype.card_coe]
    let e : ↥((hostSet p G H).filter fun c=>obs c=l) ≃ {c // Fixed p l c} :=
      Equiv.subtypeEquiv (Equiv.refl _) ms
    rw [Fintype.card_congr e]
    obtain ⟨σ,fix,rfl⟩ := K638Arr.mem_arrs_perm.mp hm
    rw [closed, show ways p (ref ∘ σ)=ways p ref from relabel p ref σ fix]
    · intro v
      change G.dist (p 0) (σ v)=0 ↔ v=p 0
      rw [cg.dist_eq_zero_iff,←fix 0,σ.injective.eq_iff,eq_comm,fix 0]
    · intro i
      change G.dist (p i) (σ (p i))=0
      rw [fix,G.dist_self]
    · intro i
      change G.dist (p i) (σ (p 0))=G.dist (p 0) (σ (p i))
      rw [fix,fix,G.dist_comm]
    · change H (σ (p 0))=0
      simpa only [fix] using zH
    · intro v
      exact height_bound p G H cg zH hh (σ v)
  have split := Finset.sum_fiberwise_of_maps_to (g:=obs)
    (fun c (mc' : c∈hostSet p G H) => ((mc c).mp mc').2.2.2) (fun _=>1:Config n→ℕ)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at split
  rw [Finset.sum_congr rfl fbr,Finset.sum_const,smul_eq_mul] at split
  have uniq (i : P k) (v : V n) : ref v=ref (p i) ↔ v=p i := by
    constructor
    · intro eqv
      have a := congrFun (congrArg Prod.fst eqv) i
      change G.dist (p i) v=G.dist (p i) (p i) at a
      exact (cg.dist_eq_zero_iff.mp (a.trans G.dist_self)).symm
    · rintro rfl
      rfl
  have orders := K638Arr.card_arrs_mul ref hp uniq
  rw [←split,Nat.mul_right_comm,orders]
  change ((n+1)-(k+1)).factorial * ways p ref = if uniqueLevels p ref then ((n+1)-(k+1)).factorial * ∏ v∈Finset.univ.erase (p 0),(parents p ref v).card else 0
  unfold ways
  split <;> simp
end
end K638
end PEqualNP.Outside.L_pcx_638_aux

open PEqualNP.Outside.L_pcx_638_aux

theorem PEqualNP.Outside.L_pcx_638 :
letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ (n k : ℕ), let N := n+1
  let V := Fin (n+1)
  let P := Fin (k+1)
  ∀ (G : SimpleGraph V) (p : P → V) (H : V → ℤ), Function.Injective p →
    G.Connected → H (p 0) = 0 → (∀ x y, G.Adj x y → |H x - H y| = 1) →
    let off := fun (u : List (V × Bool)) (j : ℕ) (v : V) =>
      ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
    let test := fun (F : SimpleGraph V) (J : V → ℤ) (s t : P → ℤ) (B : ℕ) =>
      ∃ u : List (V × Bool), u.length ≤ B ∧
        (∀ j ≤ u.length, ∀ x y, F.Adj x y →
          (J x + 2 * off u j x) % 3 ≠ (J y + 2 * off u j y) % 3) ∧
        ∃ j ≤ u.length, ∀ i, s i ≤ off u j (p i) ∧ off u u.length (p i) ≤ -(t i)
    let same := fun (F : SimpleGraph V) (J : V → ℤ) =>
      ∀ (s t : P → ℤ), (∀ i, |s i| ≤ (N : ℤ) ∧ |t i| ≤ (N : ℤ)) →
        ∀ B ≤ 3*N*N, (test G H s t B ↔ test F J s t B)
    let root := p 0
    let d := fun i : P => G.dist (p i)
    let onPath := fun (i : P) (v : V) => d 0 v + d i v = d 0 (p i)
    let uniqueLevels := ∀ (i : P) (u v : V),
      onPath i u → onPath i v → d 0 u = d 0 v → u = v
    let parents := fun v : V => Finset.univ.filter (fun u : V =>
      d 0 u + 1 = d 0 v ∧ |H u - H v| = 1 ∧ ∀ i : P,
        if onPath i v then d i u = d i v + 1 else d i u + 1 = d i v)
    let row := fun v : V => ((fun i : P => d i v), H v)
    let mult := fun r : (P → ℕ) × ℤ => (Finset.univ.filter (fun v : V => row v = r)).card
    let trees := (Finset.univ : Finset (SimpleGraph V × (V → Fin (2*N+1)))).filter (fun c =>
      let J := fun v : V => ((c.2 v).val : ℤ) - (N : ℤ)
      c.1.IsTree ∧ J root = 0 ∧ (∀ x y, c.1.Adj x y → |J x - J y| = 1) ∧ same c.1 J)
    trees.card * ((Finset.univ.image row).prod (fun r => (mult r).factorial)) =
      (if uniqueLevels then (N-(k+1)).factorial *
        ((Finset.univ.erase root).prod (fun v : V => (parents v).card)) else 0) := by
  classical
  intro n k N V P G p H hp cg h0 hu off test same root d onPath uniqueLevels parents row mult trees
  have er : row=K638.label G p H := rfl
  have eu : uniqueLevels ↔ K638.uniqueLevels p (K638.label G p H) := Iff.rfl
  have ep (v : V) : parents v=K638.parents p (K638.label G p H) v := by
    ext u
    simp only [parents,K638.parents,Finset.mem_filter,Finset.mem_univ,true_and]
    apply and_congr_right'
    apply and_congr_right'
    apply forall_congr'
    intro i
    by_cases hv : onPath i v
    · have hV : K638.on p (K638.label G p H) i v := hv
      simp only [if_pos hv,if_pos hV]; rfl
    · have hV : ¬K638.on p (K638.label G p H) i v := hv
      simp only [if_neg hv,if_neg hV]; rfl
  have em (r : (P→ℕ)×ℤ) : mult r = (Finset.univ.filter (fun v=>K638.label G p H v=r)).card := by
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,er]
  have et : trees=K638.hostSet p G H := by
    ext c
    simp only [trees,K638.hostSet,Finset.mem_filter,Finset.mem_univ,true_and]
    have eo (u : List (V×Bool)) (j : ℕ) (v : V) :
        off u j v = PEqualNP.Outside.L_pcx_638_aux.Foundation638.King633.offsetL (n+1) u j v := by
      unfold off PEqualNP.Outside.L_pcx_638_aux.Foundation638.King633.offsetL
      congr 1
      apply List.map_congr_left
      intro e _
      by_cases hv : e.1=v <;> simp [hv]
    simp only [same,test,eo,K638.agrees,K638.decodeH,PEqualNP.Outside.L_pcx_638_aux.Foundation638.King633.checkpoint,
      PEqualNP.Outside.L_pcx_638_aux.Foundation638.King633.legal]
    rfl
  rw [et]
  have tt := K638.geometry_total p hp G H cg h0 hu (K638.fixed_count p)
  refine Eq.trans ?_ (tt.trans ?_)
  · apply congrArg ((K638.hostSet p G H).card * ·)
    apply Finset.prod_congr ?_ (fun x _=>congrArg Nat.factorial (em x))
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,er]
    constructor <;> rintro ⟨v,hv⟩ <;> exact ⟨v,hv⟩
  · by_cases h : uniqueLevels
    · simp only [if_pos h,if_pos (eu.mp h)]
      apply congrArg (((n+1)-(k+1)).factorial * ·)
      apply Finset.prod_congr ?_ (fun x _=>congrArg Finset.card (ep x).symm)
      ext x
      simp [root]
    · simp only [if_neg h,if_neg (eu.not.mp h)]
