import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_653_aux


-- Single-port costs and signed traces use King-ty, L-pcx-633 (PR 66323), L-pcx-644 (PR 66480), and L-pcx-646.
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

-- A geodesic in a surviving component crosses none of the removed bridges.


namespace K649
open SimpleGraph
noncomputable section
def side {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (e : Sym2 V) : Finset V := by
  classical exact Finset.univ.filter (fun v => ¬(G.deleteEdges {e}).Reachable o v)
def erase {X V : Type*} (G : SimpleGraph V) (f : X → Sym2 V) (D : Finset X) :=
    G.deleteEdges {e | ∃ i ∈ D, f i=e}
theorem side_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {o v : V} {e : Sym2 V} :
    v ∈ side G o e ↔ ¬(G.deleteEdges {e}).Reachable o v := by classical simp [side]

private theorem trail_avoids {V : Type*} {G : SimpleGraph V} {o v : V} {e : Sym2 V}
    {p : G.Walk o v} (ht : p.IsTrail) (hb : G.IsBridge e) (hr : (G.deleteEdges {e}).Reachable o v) :
    e ∉ p.edges := by
  obtain ⟨a,b⟩ := e
  change (G.deleteEdges {s(a,b)}).Reachable o v at hr
  change s(a,b) ∉ p.edges
  by_cases h : (G.deleteEdges {s(a,b)}).Reachable o b
  · have hna : ¬(G.deleteEdges {s(b,a)}).Reachable o a := by
      rw [(show s(b,a)=s(a,b) from Sym2.eq_swap)]
      intro ha
      exact isBridge_iff.mp hb (ha.symm.trans h)
    rw [(show s(a,b)=s(b,a) from Sym2.eq_swap)] at hr ⊢
    exact ht.notMem_edges_of_not_reachable hna (fun h => hna (hr.trans h))
  · exact ht.notMem_edges_of_not_reachable h (fun hv => h (hr.trans hv))

theorem reachable_erase {V X : Type*} [Fintype V] {G : SimpleGraph V} (cg : G.Connected)
    {f : X → Sym2 V} (br : ∀ i, ¬(G.deleteEdges {f i}).Connected) (o v : V) (D : Finset X) :
    (erase G f D).Reachable o v ↔ ∀ i ∈ D, v ∉ side G o (f i) := by
  classical
  constructor
  · intro r i hi hmem
    apply side_mem.mp hmem
    apply r.mono
    intro x y xy
    obtain ⟨adj,free⟩ := SimpleGraph.deleteEdges_adj.mp xy
    exact SimpleGraph.deleteEdges_adj.mpr ⟨adj,fun eq => free ⟨i,hi,(Set.mem_singleton_iff.mp eq).symm⟩⟩
  · intro hs
    obtain ⟨q,hq,_⟩ := cg.exists_path_of_dist o v
    apply Walk.reachable (q.toDeleteEdges _ ?_)
    intro e he
    rintro ⟨i,hi,rfl⟩
    exact trail_avoids hq.isTrail (not_not.mp (fun hn => br i (cg.preconnected.connected_deleteEdges_of_not_isBridge hn)))
      (not_not.mp (fun hn => hs i hi (side_mem.mpr hn))) he

theorem dist_erase {V X : Type*} [Fintype V] {G : SimpleGraph V} (cg : G.Connected)
    {f : X → Sym2 V} (br : ∀ i, ¬(G.deleteEdges {f i}).Connected) {o v : V} {D : Finset X}
    (hr : (erase G f D).Reachable o v) : (erase G f D).dist o v = G.dist o v := by
  classical
  refine le_antisymm ?_ (hr.dist_anti (G.deleteEdges_le _))
  obtain ⟨q,hq,hlen⟩ := cg.exists_path_of_dist o v
  have hfree : ∀ e ∈ q.edges, e ∉ {e | ∃ i∈D, f i=e} := by
    intro e he
    rintro ⟨i,hi,rfl⟩
    have r := (reachable_erase cg br o v D).1 hr i hi
    exact trail_avoids hq.isTrail (not_not.mp (fun hn => br i (cg.preconnected.connected_deleteEdges_of_not_isBridge hn)))
      (not_not.mp (fun hn => r (side_mem.mpr hn))) he
  have hd := SimpleGraph.dist_le (q.toDeleteEdges _ hfree)
  simpa [erase,← hlen] using hd

private theorem to_endpoints {V : Type*} {G : SimpleGraph V} (a b : V) {u v : V} (w : G.Walk u v)
    (h : (G.deleteEdges {s(a,b)}).Reachable u a ∨ (G.deleteEdges {s(a,b)}).Reachable u b) :
    (G.deleteEdges {s(a,b)}).Reachable v a ∨ (G.deleteEdges {s(a,b)}).Reachable v b := by
  induction w with
  | nil => exact h
  | @cons u v _ edge tail ih =>
    apply ih
    by_cases he : s(u,v)=s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact Or.inr SimpleGraph.Reachable.rfl
      · exact Or.inl SimpleGraph.Reachable.rfl
    · have rr : (G.deleteEdges {s(a,b)}).Reachable v u :=
        (SimpleGraph.deleteEdges_adj.mpr ⟨edge,fun eq=> he (Set.mem_singleton_iff.mp eq)⟩).reachable.symm
      exact h.imp (rr.trans ·) (rr.trans ·)

private theorem side_connected {V : Type*} {G : SimpleGraph V} (cg : G.Connected) (e : Sym2 V)
    {o v z : V} (hv : ¬(G.deleteEdges {e}).Reachable o v) (hz : ¬(G.deleteEdges {e}).Reachable o z) :
    (G.deleteEdges {e}).Reachable v z := by
  obtain ⟨a,b⟩ := e
  have either (x : V) := to_endpoints a b (cg a x).some (Or.inl SimpleGraph.Reachable.rfl)
  rcases either o with oa|ob <;> rcases either v with va|vb <;> rcases either z with za|zb
  all_goals first | exact va.trans za.symm | exact vb.trans zb.symm | exact False.elim (hv (oa.trans va.symm)) |
    exact False.elim (hv (ob.trans vb.symm)) | exact False.elim (hz (oa.trans za.symm)) | exact False.elim (hz (ob.trans zb.symm))

private theorem switch_reach {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {x y u v : V}
    (r : (G.deleteEdges {e}).Reachable x y) (hu : ¬(G.deleteEdges {e}).Reachable x u) :
    (G.deleteEdges {s(u,v)}).Reachable x y := by
  classical
  obtain ⟨p⟩ := r
  have avoid : s(u,v) ∉ p.edges := by
    intro hy
    exact hu (p.takeUntil u (p.fst_mem_support_of_mem_edges hy)).reachable
  have rr : ((G.deleteEdges {e}).deleteEdges {s(u,v)}).Reachable x y :=
    SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p,avoid⟩
  exact rr.mono (by
    intro a b ab
    obtain ⟨adj,ha⟩ := SimpleGraph.deleteEdges_adj.mp ab
    exact SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.deleteEdges_adj.mp adj).1,ha⟩)

theorem side_laminar {V : Type*} [Fintype V] {G : SimpleGraph V} (cg : G.Connected) (o : V) (e f : Sym2 V) :
    side G o e ⊆ side G o f ∨ side G o f ⊆ side G o e ∨ Disjoint (side G o e) (side G o f) := by
  classical
  obtain ⟨u,v⟩ := f
  by_cases h : (G.deleteEdges {e}).Reachable o u
  · by_cases sep : Disjoint (side G o e) (side G o s(u,v))
    · exact Or.inr (Or.inr sep)
    · obtain ⟨z,hze,hzf⟩ := Finset.not_disjoint_iff.mp sep
      left
      intro x hx
      apply side_mem.mpr
      intro rx
      have xu : ¬(G.deleteEdges {e}).Reachable x u := fun r => side_mem.mp hx (h.trans r.symm)
      exact side_mem.mp hzf (rx.trans (switch_reach (v:=v) (side_connected cg e (side_mem.mp hx) (side_mem.mp hze)) xu))
  · right; left
    intro x hx
    apply side_mem.mpr
    intro rx
    exact side_mem.mp hx (switch_reach rx h)

end
end K649

-- The empty mask and singletons recover the total and the individual cut costs.


namespace K649H

def kept {X : Type*} [Fintype X] [DecidableEq X] {m} (A : Fin m → Finset X) (x : X → Nat)
    (D : Finset (Fin m)) : Nat := (Finset.univ \ D.biUnion A).sum x

theorem kept_add {X : Type*} [Fintype X] [DecidableEq X] {m} (A : Fin m → Finset X)
    (x : X → Nat) (D : Finset (Fin m)) : kept A x D + (D.biUnion A).sum x = ∑ i, x i :=
  Finset.sum_sdiff (Finset.subset_univ _) 

theorem panel {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : Nat} (A : Fin m→Finset X) (B : Fin m→Finset Y) (u : X→Nat) (v : Y→Nat)
    (x : List Bool→X→Nat) (y : List Bool→Y→Nat)
    (tests : Finset (Finset (Fin m)))
    (cert : (∀ i,(A i).sum u=(B i).sum v) →
      (∀ D∈tests,(D.biUnion A).sum u=(D.biUnion B).sum v) →
      ∀ (f:X→Nat)(g:Y→Nat), (∀ i,(A i).sum f=(B i).sum g) → ∀ D : Finset (Fin m),(D.biUnion A).sum f=(D.biUnion B).sum g)
    (same price : Finset (Fin m) → Prop)
    (sp : ∀ D,same D → price D) (fs : ∀ D, same D ↔ ∀ w, kept A (x w) D=kept B (y w) D)
    (fp : ∀ D,price D ↔ kept A u D=kept B v D) :
    (∀ D, same D) ↔ (∀ D, D.card ≤ 1 → same D) ∧ ∀ D∈tests,price D := by
  classical
  refine ⟨fun h => ⟨fun D _ => h D,fun D _ => sp D (h D)⟩,?_⟩
  rintro ⟨small,pr⟩
  have origin := small ∅ (by simp)
  have single (i : Fin m) := small {i} (by simp)
  have puv : (∑ i,u i) = ∑ i,v i := by simpa [kept] using (fp ∅).1 (sp ∅ origin)
  have sx (w : List Bool) : (∑ i,x w i) = ∑ i,y w i := by simpa [kept] using (fs ∅).1 origin w
  have cancel (D : Finset (Fin m)) (f : X→Nat) (g : Y→Nat) (ht : (∑ i,f i)=∑ i,g i) :
      kept A f D = kept B g D ↔ (D.biUnion A).sum f=(D.biUnion B).sum g := by
    have ha := kept_add A f D
    have hb := kept_add B g D
    omega
  have ca := cert (fun i => by
    simpa using (cancel {i} u v puv).1 ((fp _).1 (sp _ (single i)))) (fun D h=>
      (cancel D u v puv).1 ((fp D).1 (pr D h)))
  intro D
  apply (fs D).2
  intro w
  apply (cancel D _ _ (sx w)).2
  apply ca (x w) (y w) _ D
  intro i
  simpa using (cancel {i} _ _ (sx w)).1 ((fs _).1 (single i) w)
end K649H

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
theorem filter_erase {n m} (G : SimpleGraph (Fin n)) (r : Fin n) (f : Fin m → Sym2 (Fin n))
    (cg : G.Connected) (br : ∀ i, ¬(G.deleteEdges {f i}).Connected) (D : Finset (Fin m)) :
    (by classical exact Finset.univ.filter (fun v => (K649.erase G f D).Reachable r v) : Finset (Fin n))
      = Finset.univ \ D.biUnion (fun i => K649.side G r (f i)) := by
  classical
  ext v
  simpa [K649.reachable_erase cg br]
theorem le_equiv (a b : Nat) : (∀ t, (a≤t ↔ b≤t)) ↔ a=b := by
  exact ⟨fun h=>Nat.le_antisymm ((h b).2 le_rfl) ((h a).1 le_rfl),fun e t=>e ▸ Iff.rfl⟩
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

theorem weight_pos {n} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n) (cg : G.Connected)
    (hG : ∀ x y,G.Adj x y → |H x-H y|=1) (v : Fin n) : 0<K644P.wt G H o v := by
  classical
  have ⟨lt,bnd,bnd',par⟩ := K644P.geo hG (cg o v)
  simp only [K644P.wt,if_pos (cg o v)]
  omega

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

namespace K649H
theorem formulas {n m} (G : SimpleGraph (Fin n)) (H : Fin n→Int) (o : Fin n) (f : Fin m→Sym2 (Fin n))
    (cg : G.Connected) (hg : ∀ x y,G.Adj x y → |H x-H y|=1) (br : ∀i, ¬(G.deleteEdges {f i}).Connected)
    (D : Finset (Fin m)) :
    (∀ w b,K646.oneTrace (K649.erase G f D) H o w b ↔ kept (fun i => K649.side G o (f i)) (K649C.unitCost G H o w) D ≤ b) ∧
    (∀ b,probe (K649.erase G f D) H o b ↔ kept (fun i => K649.side G o (f i)) (K644P.wt G H o) D ≤ b) := by
  classical
  let F := K649.erase G f D
  have hu (x y) (adj : F.Adj x y) := hg x y (SimpleGraph.deleteEdges_adj.mp adj).1
  have hd (v) (r : F.Reachable o v) := K649.dist_erase cg br r
  have hf := filter_erase G o f cg br D
  constructor
  · intro w b
    apply (K649C.word_price F G H o hu hd w b).trans
    unfold kept
    dsimp [F]
    convert (Iff.rfl : ((Finset.univ \ D.biUnion (fun i=>K649.side G o (f i))).sum (K649C.unitCost G H o w) ≤ b) ↔ _) using 1
    rw [←hf]
  · intro b
    apply (K649C.reach_price F G H o cg hu hd b).trans
    unfold kept
    dsimp [F]
    convert (Iff.rfl : ((Finset.univ \ D.biUnion (fun i=>K649.side G o (f i))).sum (K644P.wt G H o) ≤ b) ↔ _) using 1
    rw [←hf]
end K649H

-- Necessary trace-price implementation ported from the accepted pin
-- b686d557e39290398d215cb70a1a234b1181b66e, L_pcx_649.lean.
-- Adaptation: the helper namespace is changed for this independent target.

namespace Transfer653

lemma unitCost_congr {n : Nat} (G J : SimpleGraph (Fin n))
    (H : Fin n → ℤ) (o : Fin n) (w : List Bool)
    (h : ∀ v, G.dist o v = J.dist o v) (v : Fin n) :
    K649C.unitCost G H o w v = K649C.unitCost J H o w v := by
  unfold K649C.unitCost
  simp only [King633.label, h]

lemma weight_congr {n : Nat} (G J : SimpleGraph (Fin n))
    (H : Fin n → ℤ) (o : Fin n) (cg : G.Connected) (cj : J.Connected)
    (h : ∀ v, G.dist o v = J.dist o v) (v : Fin n) :
    K644P.wt G H o v = K644P.wt J H o v := by
  simp only [K644P.wt, if_pos (cg o v), if_pos (cj o v), h]

end Transfer653



open scoped BigOperators

/-- The exponent vector of the word `f` records its fiber cardinalities. -/
lemma assignment_exponent_apply {k r : ℕ} (f : Fin r → Fin k) (i : Fin k) :
    (∑ j, Finsupp.single (f j) 1 : Fin k →₀ ℕ) i =
      (Finset.univ.filter (fun j => f j = i)).card := by
  classical
  simp [Finsupp.single_apply, Finset.sum_boole, eq_comm]

/-- Fixed-histogram words are counted by a multinomial coefficient. -/
lemma card_assignments_eq_multinomial (k r : ℕ) (load : Fin k → ℕ)
    (hs : ∑ i, load i = r) :
    Fintype.card {f : Fin r → Fin k //
      ∀ i, (Finset.univ.filter (fun j => f j = i)).card = load i} =
      Nat.multinomial Finset.univ load := by
  classical
  let d : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm load
  have hd (i : Fin k) : d i = load i := by simp [d]
  have hsum : d.sum (fun _ n => n) = r := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa only [hd] using hs
  have hexp (f : Fin r → Fin k) :
      (∑ j, Finsupp.single (f j) 1 : Fin k →₀ ℕ) = d ↔
        ∀ i, (Finset.univ.filter (fun j => f j = i)).card = load i := by
    constructor
    · intro h i
      have := congrArg (fun a : Fin k →₀ ℕ => a i) h
      simpa only [assignment_exponent_apply, hd] using this
    · intro h
      ext i
      rw [assignment_exponent_apply, hd, h i]
  have hprod (f : Fin r → Fin k) :
      (∏ j, MvPolynomial.X (f j) : MvPolynomial (Fin k) ℕ) =
        MvPolynomial.monomial (∑ j, Finsupp.single (f j) 1) 1 := by
    simpa [MvPolynomial.X] using
      (MvPolynomial.monomial_sum_prod (R := ℕ) Finset.univ
        (fun j => Finsupp.single (f j) 1) (fun _ => 1)).symm
  have hc := MvPolynomial.coeff_sum_X_pow_of_fintype
    (R := ℕ) d r
  rw [Fintype.sum_pow, MvPolynomial.coeff_sum] at hc
  simp only [hprod, MvPolynomial.coeff_monomial, hexp, hsum, if_true] at hc
  have hcard :
      (∑ f : Fin r → Fin k,
        if ∀ i, (Finset.univ.filter (fun j => f j = i)).card = load i
        then (1 : ℕ) else 0) =
      Fintype.card {f : Fin r → Fin k //
        ∀ i, (Finset.univ.filter (fun j => f j = i)).card = load i} := by
    simp [Fintype.card_subtype, Finset.sum_boole]
  rw [hcard] at hc
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)] at hc
  have hd_fun : (fun i => d i) = load := funext hd
  simpa only [hd_fun, Nat.cast_id] using hc

/-- The factorial form avoids division and also covers zero loads. -/
lemma card_assignments_mul_factorials (k r : ℕ) (_hk : 0 < k)
    (load : Fin k → ℕ) (hs : ∑ i, load i = r) :
    Fintype.card {f : Fin r → Fin k //
      ∀ i, (Finset.univ.filter (fun j => f j = i)).card = load i} *
      (∏ i, (load i).factorial) = r.factorial := by
  classical
  rw [card_assignments_eq_multinomial k r load hs, mul_comm]
  simpa only [hs] using Nat.multinomial_spec Finset.univ load



abbrev Switch (k r : ℕ) := Fin k ⊕ Fin r
abbrev Vertex (k r : ℕ) := Option (Switch k r × Bool)

def A {k r : ℕ} (i : Switch k r) : Vertex k r := some (i, false)
def B {k r : ℕ} (i : Switch k r) : Vertex k r := some (i, true)

def depth {k r : ℕ} : Vertex k r → ℕ
  | none => 0
  | some (.inl _, false) => 1
  | some (.inl _, true) => 2
  | some (.inr _, false) => 3
  | some (.inr _, true) => 4

def parent {k r : ℕ} (f : Fin r → Fin k) : Vertex k r → Vertex k r
  | none => none
  | some (.inl _, false) => none
  | some (.inl i, true) => A (.inl i)
  | some (.inr j, false) => B (.inl (f j))
  | some (.inr j, true) => A (.inr j)

lemma depth_parent {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) (hv : v ≠ none) :
    depth (parent f v) + 1 = depth v := by
  cases v with
  | none => contradiction
  | some p => rcases p with ⟨i, b⟩; cases i <;> cases b <;> rfl

lemma parent_ne {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) (hv : v ≠ none) :
    parent f v ≠ v := by
  intro h
  have := depth_parent f v hv
  rw [h] at this
  omega

def graph {k r : ℕ} (f : Fin r → Fin k) : SimpleGraph (Vertex k r) where
  Adj u v := (u ≠ none ∧ parent f u = v) ∨ (v ≠ none ∧ parent f v = u)
  symm := ⟨by intro u v; exact Or.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with ⟨hv, h⟩ | ⟨hv, h⟩ <;> exact parent_ne f v hv h⟩

lemma adj_parent {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) (hv : v ≠ none) :
    (graph f).Adj v (parent f v) := Or.inl ⟨hv, rfl⟩

lemma adj_depth {k r : ℕ} (f : Fin r → Fin k) {u v : Vertex k r}
    (h : (graph f).Adj u v) : depth u + 1 = depth v ∨ depth v + 1 = depth u := by
  rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact Or.inr (depth_parent f u hu)
  · exact Or.inl (depth_parent f v hv)

def H {k r : ℕ} : Vertex k r → ℤ
  | none => 0
  | some (_, false) => 1
  | some (_, true) => 0

lemma H_binary {k r : ℕ} (v : Vertex k r) : H v = 0 ∨ H v = 1 := by
  cases v with
  | none => exact Or.inl rfl
  | some p => rcases p with ⟨i, b⟩; cases b <;> simp [H]

lemma H_parent {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) (hv : v ≠ none) :
    |H v - H (parent f v)| = 1 := by
  cases v with
  | none => contradiction
  | some p => rcases p with ⟨i, b⟩; cases i <;> cases b <;> norm_num [H, parent, A, B]

lemma H_adj {k r : ℕ} (f : Fin r → Fin k) {u v : Vertex k r}
    (h : (graph f).Adj u v) : |H u - H v| = 1 := by
  rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact H_parent f u hu
  · rw [abs_sub_comm]; exact H_parent f v hv

def switchEdge {k r : ℕ} (i : Switch k r) : Sym2 (Vertex k r) := s(A i, B i)

lemma switchEdge_injective {k r : ℕ} : Function.Injective (@switchEdge k r) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
  · simpa [A] using h
  · simp [A, B] at h

lemma switchEdge_disjoint {k r : ℕ} {i j : Switch k r} (hij : i ≠ j)
    (v : Vertex k r) (hi : v ∈ switchEdge i) : v ∉ switchEdge j := by
  simp only [switchEdge, Sym2.mem_iff] at hi ⊢
  rcases hi with rfl | rfl <;> simp [A, B, hij]

lemma switchEdge_mem {k r : ℕ} (f : Fin r → Fin k) (i : Switch k r) :
    switchEdge i ∈ (graph f).edgeSet := by
  change (graph f).Adj (A i) (B i)
  exact Or.inr ⟨by simp [B], by cases i <;> rfl⟩

noncomputable def rootWalk {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) :
    (graph f).Walk none v :=
  match v with
  | none => .nil
  | some (.inl i, false) => .cons (adj_parent f (A (.inl i)) (by simp [A])).symm .nil
  | some (.inl i, true) =>
    (rootWalk f (A (.inl i))).append
      (.cons (adj_parent f (B (.inl i)) (by simp [B])).symm .nil)
  | some (.inr j, false) =>
    (rootWalk f (B (.inl (f j)))).append
      (.cons (adj_parent f (A (.inr j)) (by simp [A])).symm .nil)
  | some (.inr j, true) =>
    (rootWalk f (A (.inr j))).append
      (.cons (adj_parent f (B (.inr j)) (by simp [B])).symm .nil)
termination_by depth v
decreasing_by all_goals simp [depth, A, B]

lemma rootWalk_length {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) :
    (rootWalk f v).length = depth v := by
  cases v with
  | none => simp [rootWalk, depth]
  | some p => rcases p with ⟨i, b⟩; cases i <;> cases b <;>
      simp [rootWalk, depth, A, B, SimpleGraph.Walk.length_cons] <;> rfl

lemma graph_connected {k r : ℕ} (f : Fin r → Fin k) : (graph f).Connected := by
  constructor
  intro u v
  exact ⟨(rootWalk f u).reverse.append (rootWalk f v)⟩

lemma depth_le_walk {k r : ℕ} (f : Fin r → Fin k) {u v : Vertex k r}
    (p : (graph f).Walk u v) : depth v ≤ depth u + p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have hh := adj_depth f h
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma root_dist {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) :
    (graph f).dist none v = depth v := by
  apply Nat.le_antisymm
  · simpa [rootWalk_length] using (graph f).dist_le (rootWalk f v)
  · obtain ⟨p, hp⟩ := (graph_connected f none v).exists_walk_length_eq_dist
    simpa [depth, hp] using depth_le_walk f p

lemma root_dist_le_four {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) :
    (graph f).dist none v ≤ 4 := by
  rw [root_dist]
  cases v with
  | none => simp [depth]
  | some p => rcases p with ⟨i, b⟩; cases i <;> cases b <;> simp [depth]

def parentEdge {k r : ℕ} (f : Fin r → Fin k) (p : Switch k r × Bool) :
    (graph f).edgeSet :=
  ⟨s(some p, parent f (some p)), adj_parent f (some p) (by simp)⟩

lemma parentEdge_injective {k r : ℕ} (f : Fin r → Fin k) :
    Function.Injective (parentEdge f) := by
  intro p q h
  have he := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h₁, h₂⟩
  · exact Option.some.inj h
  · have hp := depth_parent f (some p) (by simp)
    have hq := depth_parent f (some q) (by simp)
    have hh₁ := congrArg depth h₁
    have hh₂ := congrArg depth h₂
    omega

lemma parentEdge_surjective {k r : ℕ} (f : Fin r → Fin k) :
    Function.Surjective (parentEdge f) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change (graph f).Adj u v at he
    rcases he with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · cases u with
      | none => contradiction
      | some p => exact ⟨p, rfl⟩
    · cases v with
      | none => contradiction
      | some p =>
        refine ⟨p, Subtype.ext ?_⟩
        exact Sym2.eq_swap

noncomputable def parentEdgeEquiv {k r : ℕ} (f : Fin r → Fin k) :
    (Switch k r × Bool) ≃ (graph f).edgeSet :=
  Equiv.ofBijective (parentEdge f) ⟨parentEdge_injective f, parentEdge_surjective f⟩

lemma graph_isTree {k r : ℕ} (f : Fin r → Fin k) : (graph f).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨graph_connected f, ?_⟩
  rw [← Nat.card_congr (parentEdgeEquiv f)]
  simp [Vertex, Switch, Nat.card_eq_fintype_card]

def signature {k r : ℕ} (f : Fin r → Fin k) : Vertex k r → Finset (Switch k r)
  | none => ∅
  | some (.inl _, false) => ∅
  | some (.inl i, true) => {Sum.inl i}
  | some (.inr j, false) => {Sum.inl (f j)}
  | some (.inr j, true) => {Sum.inl (f j), Sum.inr j}

def erased {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Switch k r)) :
    SimpleGraph (Vertex k r) :=
  (graph f).deleteEdges {a | ∃ i ∈ D, switchEdge i = a}

lemma signature_step {k r : ℕ} (f : Fin r → Fin k)
    (p : Switch k r × Bool) (i : Switch k r) :
    i ∈ signature f (some p) ↔
      i ∈ signature f (parent f (some p)) ∨
        switchEdge i = s(some p, parent f (some p)) := by
  rcases p with ⟨j, b⟩
  cases j <;> cases b <;> cases i <;>
    simp [signature, parent, switchEdge, Sym2.eq_iff, A, B, eq_comm]

-- The rank/signature argument is adapted from the checked Rooted.rooted_reach
-- helper in L_pcx_654.lean at b686d557e39290398d215cb70a1a234b1181b66e.
lemma erased_reachable {k r : ℕ} (f : Fin r → Fin k)
    (D : Finset (Switch k r)) (v : Vertex k r) :
    (erased f D).Reachable none v ↔ Disjoint (signature f v) D := by
  classical
  have go (p : Switch k r × Bool)
      (a : (erased f D).Adj (some p) (parent f (some p))) :
      Disjoint (signature f (some p)) D ↔ Disjoint (signature f (parent f (some p))) D := by
    have free := (SimpleGraph.deleteEdges_adj.mp a).2
    simp only [Finset.disjoint_left]
    constructor
    · exact fun h i hi => h ((signature_step f p i).mpr (Or.inl hi))
    · intro h i hi hd
      rcases (signature_step f p i).mp hi with hp | he
      · exact h hp hd
      · exact free ⟨i, hd, he⟩
  constructor
  · rintro ⟨w⟩
    have along {a b : Vertex k r} (q : (erased f D).Walk a b) :
        Disjoint (signature f a) D → Disjoint (signature f b) D := by
      induction q with
      | nil => exact id
      | @cons a b c adj q ih =>
        have base := (SimpleGraph.deleteEdges_adj.mp adj).1
        change (a ≠ none ∧ parent f a = b) ∨ (b ≠ none ∧ parent f b = a) at base
        rcases base with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · cases a with
          | none => contradiction
          | some p => exact fun h => ih ((go p adj).mp h)
        · cases b with
          | none => contradiction
          | some p => exact fun h => ih ((go p adj.symm).mpr h)
    exact along w (by simp [signature])
  · intro hv
    induction hk : depth v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      cases v with
      | none => exact .rfl
      | some p =>
        have parentOK : Disjoint (signature f (parent f (some p))) D :=
          Finset.disjoint_left.mpr fun i hi =>
            Finset.disjoint_left.mp hv ((signature_step f p i).mpr (Or.inl hi))
        have hn : depth (parent f (some p)) < n := by
          have := depth_parent f (some p) (by simp)
          omega
        apply (ih _ hn (parent f (some p)) parentOK rfl).trans
        apply SimpleGraph.Adj.reachable
        apply SimpleGraph.Adj.symm
        apply SimpleGraph.deleteEdges_adj.mpr
        refine ⟨adj_parent f (some p) (by simp), ?_⟩
        rintro ⟨i, hi, he⟩
        exact Finset.disjoint_left.mp hv ((signature_step f p i).mpr (Or.inr he)) hi

lemma erased_upperA {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Switch k r)) (i : Fin k) :
    (erased f D).Reachable none (A (.inl i)) := by
  rw [erased_reachable]
  simp [A, signature]

lemma erased_upperB {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Switch k r)) (i : Fin k) :
    (erased f D).Reachable none (B (.inl i)) ↔ Sum.inl i ∉ D := by
  rw [erased_reachable]
  simp [B, signature]

lemma erased_lowerA {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Switch k r)) (j : Fin r) :
    (erased f D).Reachable none (A (.inr j)) ↔ Sum.inl (f j) ∉ D := by
  rw [erased_reachable]
  simp [A, signature]

lemma erased_lowerB {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Switch k r)) (j : Fin r) :
    (erased f D).Reachable none (B (.inr j)) ↔ Sum.inl (f j) ∉ D ∧ Sum.inr j ∉ D := by
  rw [erased_reachable]
  simp [B, signature]


namespace Masks653

noncomputable def lowerSum {k r : ℕ} (f : Fin r → Fin k)
    (D : Finset (Fin k ⊕ Fin r)) (a b : ℕ) : ℕ := by
  classical
  exact ∑ j, if Sum.inl (f j) ∈ D then 0 else a + if Sum.inr j ∈ D then 0 else b

lemma fiberSum {k r : ℕ} (f : Fin r → Fin k) (i : Fin k) (a : ℕ) :
    (∑ j, if f j = i then 0 else a) =
      (r - (Finset.univ.filter (fun j => f j = i)).card) * a := by
  classical
  have he : (∑ j, if f j = i then 0 else a) =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ f j = i), a := by
    rw [Finset.sum_filter]
    congr 1
    funext j
    by_cases h : f j = i <;> simp [h]
  rw [he]
  simp only [Finset.sum_const, smul_eq_mul]
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j => f j = i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

lemma singletonUpper {k r : ℕ} (f g : Fin r → Fin k)
    (h : ∀ i, (Finset.univ.filter (fun j => f j = i)).card =
      (Finset.univ.filter (fun j => g j = i)).card)
    (i : Fin k) (a b : ℕ) :
    lowerSum f {Sum.inl i} a b = lowerSum g {Sum.inl i} a b := by
  classical
  simp only [lowerSum, Finset.mem_singleton, Sum.inl.injEq, Sum.inr_ne_inl, ↓reduceIte]
  rw [fiberSum, fiberSum, h]

lemma singletonLower {k r : ℕ} (f g : Fin r → Fin k)
    (i : Fin r) (a b : ℕ) :
    lowerSum f {Sum.inr i} a b = lowerSum g {Sum.inr i} a b := by
  classical
  simp only [lowerSum, Finset.mem_singleton, Sum.inl_ne_inr, ↓reduceIte]

lemma empty {k r : ℕ} (f g : Fin r → Fin k) (a b : ℕ) :
    lowerSum f ∅ a b = lowerSum g ∅ a b := by
  classical
  simp [lowerSum]

lemma small {k r : ℕ} (f g : Fin r → Fin k)
    (h : ∀ i, (Finset.univ.filter (fun j => f j = i)).card =
      (Finset.univ.filter (fun j => g j = i)).card)
    (D : Finset (Fin k ⊕ Fin r)) (hD : D.card ≤ 1) (a b : ℕ) :
    lowerSum f D a b = lowerSum g D a b := by
  classical
  by_cases he : D = ∅
  · subst D; exact empty f g a b
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hsingle : D = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj => Finset.card_le_one.mp hD j hj i hi, fun h => h ▸ hi⟩
    rw [hsingle]
    cases i with
    | inl i => exact singletonUpper f g h i a b
    | inr i => exact singletonLower f g i a b

lemma pair_decompose {k r : ℕ} (f : Fin r → Fin k)
    (i : Fin k) (j : Fin r) (a b : ℕ) :
    lowerSum f {Sum.inl i, Sum.inr j} a b + (if f j = i then 0 else b) =
      lowerSum f {Sum.inl i} a b := by
  classical
  unfold lowerSum
  have hp : ∀ l : Fin r,
      (if Sum.inl (f l) ∈ ({Sum.inl i, Sum.inr j} : Finset (Fin k ⊕ Fin r))
        then 0 else a + if Sum.inr l ∈ ({Sum.inl i, Sum.inr j} : Finset (Fin k ⊕ Fin r)) then 0 else b) +
      (if l = j then (if f j = i then 0 else b) else 0) =
      (if Sum.inl (f l) ∈ ({Sum.inl i} : Finset (Fin k ⊕ Fin r))
        then 0 else a + if Sum.inr l ∈ ({Sum.inl i} : Finset (Fin k ⊕ Fin r)) then 0 else b) := by
    intro l
    by_cases he : l = j
    · subst l
      by_cases hf : f j = i <;> simp [hf]
    · by_cases hf : f l = i <;> simp [he,hf]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => hp l)
  simpa [Finset.sum_add_distrib] using hs

lemma separates {k r : ℕ} (f g : Fin r → Fin k)
    (h : ∀ i, (Finset.univ.filter (fun j => f j = i)).card =
      (Finset.univ.filter (fun j => g j = i)).card)
    (j : Fin r) (hj : f j ≠ g j) (a b : ℕ) (hb : 0 < b) :
    lowerSum f {Sum.inl (f j), Sum.inr j} a b ≠
      lowerSum g {Sum.inl (f j), Sum.inr j} a b := by
  classical
  intro he
  have hf := pair_decompose f (f j) j a b
  have hg := pair_decompose g (f j) j a b
  have hs := singletonUpper f g h (f j) a b
  simp at hf
  simp [Ne.symm hj] at hg
  omega

end Masks653

namespace Finite653

noncomputable def E (k r : ℕ) : Vertex k r ≃ Fin (2*(k+r)+1) :=
  Fintype.equivOfCardEq (by simp [Vertex, Switch]; omega)

abbrev S (k r : ℕ) : Switch k r ≃ Fin (k+r) := finSumFinEquiv

noncomputable def net {k r : ℕ} (f : Fin r → Fin k) : SimpleGraph (Fin (2*(k+r)+1)) :=
  (graph f).comap (E k r).symm

noncomputable def color (k r : ℕ) : Fin (2*(k+r)+1) → ℤ := H ∘ (E k r).symm
noncomputable def root (k r : ℕ) : Fin (2*(k+r)+1) := E k r none
noncomputable def gate (k r : ℕ) (i : Fin (k+r)) : Sym2 (Fin (2*(k+r)+1)) :=
  s(E k r (A ((S k r).symm i)), E k r (B ((S k r).symm i)))

noncomputable def iso {k r : ℕ} (f : Fin r → Fin k) : net f ≃g graph f :=
  SimpleGraph.Iso.comap (E k r).symm (graph f)

lemma net_dist {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) :
    (net f).dist (root k r) (E k r v) = depth v := by
  have he := (iso f).edist_eq (root k r) (E k r v)
  have hn := congrArg ENat.toNat he
  change (graph f).dist ((E k r).symm (root k r)) ((E k r).symm (E k r v)) =
    (net f).dist (root k r) (E k r v) at hn
  simpa only [root,Equiv.symm_apply_apply,root_dist] using hn.symm

lemma net_tree {k r : ℕ} (f : Fin r → Fin k) : (net f).IsTree :=
  (iso f).isTree_iff.mpr (graph_isTree f)

lemma net_H {k r : ℕ} (f : Fin r → Fin k) {u v}
    (h : (net f).Adj u v) : |color k r u - color k r v| = 1 := by
  exact H_adj f ((iso f).map_adj_iff.mp h)

lemma gate_inj (k r : ℕ) : Function.Injective (gate k r) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h,_⟩ | ⟨h,_⟩
  · exact (S k r).symm.injective (by simpa [A] using (E k r).injective h)
  · have he := (E k r).injective h
    simp [A,B] at he

lemma gate_apart (k r : ℕ) {i j : Fin (k+r)} (hij : i ≠ j)
    (v : Fin (2*(k+r)+1)) (hi : v ∈ gate k r i) : v ∉ gate k r j := by
  obtain ⟨w,rfl⟩ := (E k r).surjective v
  have hne : (S k r).symm i ≠ (S k r).symm j := (S k r).symm.injective.ne hij
  simp only [gate, Sym2.mem_iff, Equiv.apply_eq_iff_eq] at hi ⊢
  simpa only [switchEdge,Sym2.mem_iff] using
    (switchEdge_disjoint hne w (by simpa only [switchEdge,Sym2.mem_iff] using hi))

lemma gate_mem {k r : ℕ} (f : Fin r → Fin k) (i : Fin (k+r)) :
    gate k r i ∈ (net f).edgeSet := by
  change (graph f).Adj ((E k r).symm (E k r (A ((S k r).symm i))))
    ((E k r).symm (E k r (B ((S k r).symm i))))
  simpa only [Equiv.symm_apply_apply] using
    (show (graph f).Adj (A ((S k r).symm i)) (B ((S k r).symm i)) from switchEdge_mem f _)

noncomputable def deletedIso {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Fin (k+r))) :
    K649.erase (net f) (gate k r) D ≃g erased f (D.image (S k r).symm) where
  toEquiv := (E k r).symm
  map_rel_iff' := by
    intro u v
    simp only [K649.erase, erased, SimpleGraph.deleteEdges_adj, net, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨huv, hfree⟩
      refine ⟨huv,?_⟩
      rintro ⟨j,hj,he⟩
      apply hfree
      refine ⟨(S k r).symm j,Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨by simpa [gate,switchEdge] using congrArg (E k r).symm h₁, by simpa [gate,switchEdge] using congrArg (E k r).symm h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨by simpa [gate,switchEdge] using congrArg (E k r).symm h₁, by simpa [gate,switchEdge] using congrArg (E k r).symm h₂⟩)
    · rintro ⟨huv, hfree⟩
      refine ⟨huv,?_⟩
      rintro ⟨i,hi,he⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      apply hfree
      refine ⟨j,hj,?_⟩
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨by simpa [gate,switchEdge] using congrArg (E k r) h₁, by simpa [gate,switchEdge] using congrArg (E k r) h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨by simpa [gate,switchEdge] using congrArg (E k r) h₁, by simpa [gate,switchEdge] using congrArg (E k r) h₂⟩)

lemma deleted_reach {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Fin (k+r))) (v : Vertex k r) :
    (K649.erase (net f) (gate k r) D).Reachable (root k r) (E k r v) ↔
      Disjoint (signature f v) (D.image (S k r).symm) := by
  have h := (SimpleGraph.Iso.reachable_iff (φ := deletedIso f D)
    (u := root k r) (v := E k r v))
  change (erased f (D.image (S k r).symm)).Reachable
    ((E k r).symm (root k r)) ((E k r).symm (E k r v)) ↔ _ at h
  simpa only [root,Equiv.symm_apply_apply,erased_reachable] using h.symm

end Finite653

namespace Prices653

noncomputable def total {k r : ℕ} (f : Fin r → Fin k)
    (D : Finset (Switch k r)) (c : ℕ → ℕ) : ℕ := by
  classical
  exact ∑ v : Vertex k r, if Disjoint (signature f v) D then c (depth v) else 0

lemma total_formula {k r : ℕ} (f : Fin r → Fin k)
    (D : Finset (Switch k r)) (c : ℕ → ℕ) :
    total f D c = c 0 + Finset.univ.sum (fun i : Fin k => c 1 + if (Sum.inl i : Switch k r) ∈ D then 0 else c 2) +
      Masks653.lowerSum f D (c 3) (c 4) := by
  classical
  have hl (j : Fin r) :
      (if (Sum.inl (f j) : Switch k r) ∈ D then 0 else c 3 + if Sum.inr j ∈ D then 0 else c 4) =
      (if (Sum.inl (f j) : Switch k r) ∈ D then 0 else c 3) +
      (if (Sum.inl (f j) : Switch k r) ∉ D ∧ Sum.inr j ∉ D then c 4 else 0) := by
    by_cases hu : (Sum.inl (f j) : Switch k r) ∈ D <;>
      by_cases hv : (Sum.inr j : Switch k r) ∈ D <;> simp [hu,hv]
  simp [total, Vertex, Switch, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_sum_type, signature, depth, Masks653.lowerSum, hl,
    Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.sum_add_distrib, add_comm, add_left_comm, add_assoc]

lemma total_small {k r : ℕ} (f g : Fin r → Fin k)
    (h : ∀ i, (Finset.univ.filter (fun j => f j = i)).card =
      (Finset.univ.filter (fun j => g j = i)).card)
    (D : Finset (Switch k r)) (hD : D.card ≤ 1) (c : ℕ → ℕ) :
    total f D c = total g D c := by
  rw [total_formula,total_formula,Masks653.small f g h D hD]

lemma total_separates {k r : ℕ} (f g : Fin r → Fin k)
    (h : ∀ i, (Finset.univ.filter (fun j => f j = i)).card =
      (Finset.univ.filter (fun j => g j = i)).card)
    (j : Fin r) (hj : f j ≠ g j) (c : ℕ → ℕ) (hc : 0 < c 4) :
    total f {Sum.inl (f j),Sum.inr j} c ≠ total g {Sum.inl (f j),Sum.inr j} c := by
  rw [total_formula,total_formula]
  exact fun hEq => Masks653.separates f g h j hj (c 3) (c 4) hc (Nat.add_left_cancel hEq)

noncomputable def roleCost (w : List Bool) (d : ℕ) : ℕ :=
  ∑ t ∈ Finset.range w.length,
    King633.stepW (w.map (fun s => ((0 : Fin 1),s))) t
      ((fun _ => (((d : ℤ) + (d % 2 : ℕ)) / 2).toNat),
       (fun _ => (((d : ℤ) - (d % 2 : ℕ)) / 2).toNat))

lemma H_depth {k r : ℕ} (v : Vertex k r) : H v = (depth v % 2 : ℕ) := by
  cases v with
  | none => rfl
  | some p => rcases p with ⟨i,b⟩; cases i <;> cases b <;> norm_num [H,depth]

lemma cost_role {k r : ℕ} (f : Fin r → Fin k) (w : List Bool) (v : Vertex k r) :
    K649C.unitCost (Finite653.net f) (Finite653.color k r) (Finite653.root k r) w (Finite653.E k r v) =
      roleCost w (depth v) := by
  have hc : Finite653.color k r (Finite653.E k r v) = H v := by simp [Finite653.color]
  have hr : Finite653.color k r (Finite653.root k r) = 0 := by simp [Finite653.color,Finite653.root,H]
  simp only [K649C.unitCost,King633.label]
  simp only [Finite653.net_dist, hc, hr, H_depth, sub_zero, add_zero, roleCost]

end Prices653

namespace Bridge653
open Finite653 Prices653
open scoped Classical

lemma bridges {k r : ℕ} (f : Fin r → Fin k) (i : Fin (k+r)) :
    ¬ ((net f).deleteEdges {gate k r i}).Connected := by
  have hb := SimpleGraph.isAcyclic_iff_forall_isBridge.mp (net_tree f).isAcyclic (gate_mem f i)
  intro hc
  exact (show ¬ ((net f).deleteEdges {gate k r i}).Reachable
    (E k r (A ((S k r).symm i))) (E k r (B ((S k r).symm i))) from hb) (hc _ _)

lemma component_sum {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Fin (k+r)))
    (weight : Fin (2*(k+r)+1) → ℕ) (c : ℕ → ℕ)
    (hw : ∀ v : Vertex k r, weight (E k r v) = c (depth v)) :
    (∑ v ∈ Finset.univ.filter (fun v => (K649.erase (net f) (gate k r) D).Reachable (root k r) v), weight v) =
      total f (D.image (S k r).symm) c := by
  classical
  rw [Finset.sum_filter]
  rw [← (E k r).sum_comp]
  simp only [deleted_reach, hw, total]

lemma word_formula {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Fin (k+r)))
    (w : List Bool) (b : ℕ) :
    K646.oneTrace (K649.erase (net f) (gate k r) D) (color k r) (root k r) w b ↔
      total f (D.image (S k r).symm) (roleCost w) ≤ b := by
  classical
  have hh (x y) (h : (K649.erase (net f) (gate k r) D).Adj x y) := net_H f (SimpleGraph.deleteEdges_adj.mp h).1
  have hd (v) (h : (K649.erase (net f) (gate k r) D).Reachable (root k r) v) :=
    K649.dist_erase (net_tree f).connected (bridges f) h
  rw [K649C.word_price _ (net f) _ _ hh hd,
    component_sum f D _ (roleCost w) (cost_role f w)]

noncomputable def roleWeight (k r : ℕ) (d : ℕ) : ℕ :=
  2*(k+r)+1 - (((d : ℤ) + (d % 2 : ℕ)) / 2).toNat

lemma weight_role {k r : ℕ} (f : Fin r → Fin k) (v : Vertex k r) :
    K644P.wt (net f) (color k r) (root k r) (E k r v) = roleWeight k r (depth v) := by
  have hc : color k r (E k r v) = H v := by simp [color]
  have hr : color k r (root k r) = 0 := by simp [color,root,H]
  simp only [K644P.wt,if_pos ((net_tree f).connected _ _),net_dist,hc,hr,H_depth,sub_zero,roleWeight]

lemma probe_formula {k r : ℕ} (f : Fin r → Fin k) (D : Finset (Fin (k+r))) (b : ℕ) :
    K649H.probe (K649.erase (net f) (gate k r) D) (color k r) (root k r) b ↔
      total f (D.image (S k r).symm) (roleWeight k r) ≤ b := by
  classical
  have hh (x y) (h : (K649.erase (net f) (gate k r) D).Adj x y) := net_H f (SimpleGraph.deleteEdges_adj.mp h).1
  have hd (v) (h : (K649.erase (net f) (gate k r) D).Reachable (root k r) v) :=
    K649.dist_erase (net_tree f).connected (bridges f) h
  change K649C.reach _ _ _ _ ↔ _
  rw [K649C.reach_price _ (net f) _ _ (net_tree f).connected hh hd,
    component_sum f D _ (roleWeight k r) (weight_role f)]

lemma small {k r : ℕ} (f g : Fin r → Fin k)
    (h : ∀ i, (Finset.univ.filter (fun j => f j = i)).card =
      (Finset.univ.filter (fun j => g j = i)).card)
    (D : Finset (Fin (k+r))) (hD : D.card ≤ 1) (w : List Bool) (b : ℕ) :
    K646.oneTrace (K649.erase (net f) (gate k r) D) (color k r) (root k r) w b ↔
    K646.oneTrace (K649.erase (net g) (gate k r) D) (color k r) (root k r) w b := by
  rw [word_formula,word_formula,total_small f g h _ ((Finset.card_image_le).trans hD)]

lemma separate {k r : ℕ} (hk : 0 < k) (f g : Fin r → Fin k)
    (h : ∀ i, (Finset.univ.filter (fun j => f j = i)).card =
      (Finset.univ.filter (fun j => g j = i)).card)
    (j : Fin r) (hj : f j ≠ g j) :
    ∃ D : Finset (Fin (k+r)), D.card = 2 ∧ ¬ ∀ w b,
      K646.oneTrace (K649.erase (net f) (gate k r) D) (color k r) (root k r) w b ↔
      K646.oneTrace (K649.erase (net g) (gate k r) D) (color k r) (root k r) w b := by
  classical
  let D : Finset (Fin (k+r)) := {S k r (Sum.inl (f j)), S k r (Sum.inr j)}
  have hd : D.image (S k r).symm = {Sum.inl (f j),Sum.inr j} := by simp [D]
  refine ⟨D,?_,?_⟩
  · have hn : S k r (Sum.inl (f j)) ≠ S k r (Sum.inr j) :=
      (S k r).injective.ne (by simp)
    exact Finset.card_pair hn
  intro hs
  have hp (b : ℕ) :
      K649H.probe (K649.erase (net f) (gate k r) D) (color k r) (root k r) b ↔
      K649H.probe (K649.erase (net g) (gate k r) D) (color k r) (root k r) b := by
    rw [K649H.probe_iff_word,K649H.probe_iff_word]
    exact exists_congr fun w => and_congr_left fun _ => hs w b
  have he : total f (D.image (S k r).symm) (roleWeight k r) =
      total g (D.image (S k r).symm) (roleWeight k r) := by
    have ht (b : ℕ) := (probe_formula f D b).symm.trans ((hp b).trans (probe_formula g D b))
    exact le_antisymm ((ht _).mpr le_rfl) ((ht _).mp le_rfl)
  rw [hd] at he
  exact total_separates f g h j hj (roleWeight k r) (by simp [roleWeight]; omega) he

lemma net_injective {k r : ℕ} : Function.Injective (@net k r) := by
  intro f g he
  funext j
  have h : (net f).Adj (E k r (A (Sum.inr j))) (E k r (B (Sum.inl (f j)))) := by
    change (graph f).Adj ((E k r).symm (E k r (A (Sum.inr j)))) ((E k r).symm (E k r (B (Sum.inl (f j)))))
    simpa only [Equiv.symm_apply_apply,parent,A] using adj_parent f (A (Sum.inr j)) (by simp [A])
  rw [he] at h
  change (graph g).Adj ((E k r).symm (E k r (A (Sum.inr j)))) ((E k r).symm (E k r (B (Sum.inl (f j))))) at h
  have hh : g j = f j := by simpa [graph,parent,A,B] using h
  exact hh.symm

end Bridge653
end PEqualNP.Outside.L_pcx_653_aux

open PEqualNP.Outside.L_pcx_653_aux

theorem PEqualNP.Outside.L_pcx_653 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ k r : ℕ, 0 < k → ∀ load : Fin k → ℕ, Finset.univ.sum load = r →
  let m := k + r
  let N := 2*m + 1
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
  let erase := fun (F : SimpleGraph V) (e : X → Sym2 V) (D : Finset X) =>
    F.deleteEdges {a | ∃ i ∈ D, e i = a}
  ∃ (H : V → ℤ) (o : V) (e : X → Sym2 V) (family : Finset (SimpleGraph V)),
    H o = 0 ∧ (∀ v, H v = 0 ∨ H v = 1) ∧ Function.Injective e ∧
    (∀ i j, i ≠ j → ∀ v : V, v ∈ e i → v ∉ e j) ∧
    family.card * (Finset.univ.prod (fun i => (load i).factorial)) = r.factorial ∧
    (∀ G ∈ family, G.IsTree ∧ (∀ i, e i ∈ G.edgeSet) ∧
      (∀ v z, G.Adj v z → |H v - H z| = 1) ∧ ∀ v, G.dist o v ≤ 4) ∧
    ∀ G ∈ family, ∀ J ∈ family,
      (∀ v, G.dist o v = J.dist o v) ∧
      let same := fun D : Finset X =>
        ∀ w b, trace (erase G e D) H o w b ↔ trace (erase J e D) H o w b
      (∀ D : Finset X, D.card ≤ 1 → same D) ∧
      (G ≠ J → ∃ D : Finset X, D.card = 2 ∧ ¬ same D)) := by
  classical
  intro k r hk load hs m N X V off legal trace erase
  let Assign := {f : Fin r → Fin k // ∀ i, (Finset.univ.filter (fun j => f j = i)).card = load i}
  let family : Finset (SimpleGraph V) := Finset.univ.image (fun f : Assign => Finite653.net f.val)
  have ho (u : List (V × Bool)) (j : ℕ) (v : V) :
      off u j v = King633.offsetL N u j v := by
    unfold off King633.offsetL
    congr 1
    apply List.map_congr_left
    intro z _
    by_cases h : z.1 = v <;> simp [h]
  have hl (F : SimpleGraph V) (H : V → ℤ) (u) :
      legal F H u ↔ King633.legal F H u := by
    simp only [legal,King633.legal,ho]
    rfl
  have ht (F : SimpleGraph V) (H : V → ℤ) (o : V) (w b) :
      trace F H o w b ↔ K646.oneTrace F H o w b := by
    simp only [trace,K646.oneTrace,hl]
    rfl
  refine ⟨Finite653.color k r, Finite653.root k r, Finite653.gate k r, family,
    ?_, ?_, Finite653.gate_inj k r, ?_, ?_, ?_, ?_⟩
  · simp [Finite653.color, Finite653.root, H]
  · intro v; exact H_binary ((Finite653.E k r).symm v)
  · intro i j hij v hv
    exact Finite653.gate_apart k r hij v hv
  · have hinj : Function.Injective (fun f : Assign => Finite653.net f.val) := by
      intro f g h
      exact Subtype.ext (Bridge653.net_injective h)
    have hc : family.card = Fintype.card Assign := by
      simp only [family,Finset.card_image_of_injective _ hinj,Finset.card_univ]
    rw [hc]
    exact card_assignments_mul_factorials k r hk load hs
  · intro G hG
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hG
    refine ⟨Finite653.net_tree f.val,Finite653.gate_mem f.val,?_,?_⟩
    · intro v z h; exact Finite653.net_H f.val h
    · intro v
      obtain ⟨v,rfl⟩ := (Finite653.E k r).surjective v
      rw [Finite653.net_dist]
      cases v with
      | none => simp [depth]
      | some p => rcases p with ⟨i,b⟩; cases i <;> cases b <;> simp [depth]
  intro G hG J hJ
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hG
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hJ
  have hfib (i) : (Finset.univ.filter (fun j => f.val j = i)).card =
      (Finset.univ.filter (fun j => g.val j = i)).card := (f.property i).trans (g.property i).symm
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨v,rfl⟩ := (Finite653.E k r).surjective v
    rw [Finite653.net_dist,Finite653.net_dist]
  · intro D hD w b
    exact (ht _ _ _ _ _).trans ((Bridge653.small f.val g.val hfib D hD w b).trans (ht _ _ _ _ _).symm)
  · intro hne
    have hfg : f.val ≠ g.val := by intro h; exact hne (congrArg Finite653.net h)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hfg
    obtain ⟨D,hD,hsep⟩ := Bridge653.separate hk f.val g.val hfib j hj
    refine ⟨D,hD,?_⟩
    intro hsame
    apply hsep
    intro w b
    exact (ht _ _ _ _ _).symm.trans ((hsame w b).trans (ht _ _ _ _ _))
