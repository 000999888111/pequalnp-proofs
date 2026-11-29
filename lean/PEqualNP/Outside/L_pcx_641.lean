import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_641

namespace Foundation636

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
end Foundation636

open Foundation636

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

namespace K636

abbrev V (n : ℕ) := Fin (n+1)
abbrev Cell := ℕ × ℕ

noncomputable def label {n : ℕ} (G : SimpleGraph (V n)) (H : V n → ℤ) (v : V n) : Cell :=
  ((((G.dist 0 v : ℤ) + H v)/2).toNat, (((G.dist 0 v : ℤ)-H v)/2).toNat)

def multiplicity {n : ℕ} (r : V n → Cell) (x : Cell) : ℕ :=
  (Finset.univ.filter (fun v => r v = x)).card

def IsParent (x y : Cell) : Prop :=
  (x.1+1=y.1 ∧ x.2=y.2) ∨ (x.1=y.1 ∧ x.2+1=y.2)

instance instDecidableIsParent (x y : Cell) : Decidable (IsParent x y) := by
  unfold IsParent
  infer_instance

def parentPool {n : ℕ} (l : V n → Cell) (i : Fin n) : Finset (V n) :=
  Finset.univ.filter fun v => IsParent (l v) (l i.succ)

abbrev ParentChoices {n : ℕ} (l : V n → Cell) :=
  ∀ i : Fin n, {s : Finset (V n) // s ∈ (parentPool l i).powerset.erase ∅}

end K636
namespace K636
noncomputable section
open scoped Classical

variable {n : Nat}

abbrev Config (n : Nat) := SimpleGraph (V n) × (V n → Fin (2*(n+1)+1))
def decodeH (c : Config n) (v : V n) : Int := ((c.2 v).val : Int)-(n+1:Nat)
def Realizes (l : V n → Cell) (c : Config n) :=
  c.1.Connected ∧ decodeH c 0=0 ∧
  (∀ v z, c.1.Adj v z → |decodeH c v-decodeH c z|=1) ∧ label c.1 (decodeH c)=l

def level (l : V n → Cell) (v : V n) := (l v).1+(l v).2
def hdiff (l : V n → Cell) (v : V n) : Int := ((l v).1:Int)-(l v).2

theorem parent_level {l : V n → Cell} {x y : V n} (p : IsParent (l x) (l y)) :
    level l y = level l x+1 := by
  unfold IsParent at p
  unfold level
  rcases p with ⟨h,h'⟩|⟨h,h'⟩ <;> omega

theorem parent_height {l : V n → Cell} {x y : V n} (p : IsParent (l x) (l y)) :
    |hdiff l x-hdiff l y|=1 := by
  unfold IsParent at p
  unfold hdiff
  rw [abs_eq (by decide : (0:Int)≤1)]
  rcases p with ⟨h,h'⟩|⟨h,h'⟩ <;> omega

theorem enc_walk {G : SimpleGraph (V n)} {J : V n → Int}
    (step : ∀x y,G.Adj x y → |J x-J y|=1) {x y : V n} (p : G.Walk x y) :
    -(p.length:Int) ≤ J x-J y ∧ J x-J y ≤ p.length ∧ (J x-J y)%2=(p.length:Int)%2 := by
  induction p with
  | nil => simp
  | @cons x y z e p ih =>
    have h := (abs_eq (by decide : (0:Int) ≤ 1)).mp (step x y e)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem enc_dims {l : V n → Cell} {c : Config n} (h : Realizes l c) (x : V n) :
    level l x = c.1.dist 0 x ∧ hdiff l x = decodeH c x := by
  obtain ⟨p,hp⟩ := h.1.exists_walk_length_eq_dist 0 x
  have hh := enc_walk h.2.2.1 p
  rw [hp,h.2.1] at hh
  rw [← h.2.2.2]
  unfold label level hdiff
  dsimp
  omega

theorem enc_edge {l : V n → Cell} {c : Config n} (h : Realizes l c) {x y : V n}
    (e : c.1.Adj x y) : IsParent (l x) (l y) ∨ IsParent (l y) (l x) := by
  have u := enc_dims h x
  have v := enc_dims h y
  have sx := h.1.dist_triangle (u:=0) (v:=x) (w:=y)
  have sy := h.1.dist_triangle (u:=0) (v:=y) (w:=x)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at sx
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at sy
  have d := (abs_eq (by decide : (0:Int)≤1)).mp (h.2.2.1 x y e)
  unfold level hdiff at u v
  unfold IsParent
  omega

theorem enc_pred {l : V n → Cell} {c : Config n} (h : Realizes l c) (i : Fin n) :
    ∃ v, c.1.Adj v i.succ ∧ IsParent (l v) (l i.succ) := by
  let x := i.succ
  have hn : x≠0 := Fin.succ_ne_zero i
  obtain ⟨p,hp⟩ := h.1.exists_walk_length_eq_dist x 0
  have general {x z : V n} (p : c.1.Walk x z) (h0 : z=0) (hn : x≠0)
      (hp : p.length=c.1.dist x 0) : ∃ v, c.1.Adj v x ∧ IsParent (l v) (l x) := by
    cases p with
    | nil => exact (hn h0).elim
    | @cons x y z e p =>
      subst z
      have hle := c.1.dist_le p
      rw [SimpleGraph.dist_comm] at hle
      rw [SimpleGraph.dist_comm,SimpleGraph.Walk.length_cons] at hp
      refine ⟨y,e.symm,?_⟩
      rcases enc_edge h e with bad|good
      · have hl := parent_level bad
        rw [(enc_dims h x).1,(enc_dims h y).1] at hl
        omega
      · exact good
  exact general p rfl hn hp

theorem member_parent_pool {l : V n → Cell} {i : Fin n} {s : Finset (V n)} :
    s ∈ (parentPool l i).powerset.erase ∅ ↔ s.Nonempty ∧ ∀v∈s, IsParent (l v) (l i.succ) := by
  classical
  simp [Finset.mem_erase,Finset.nonempty_iff_ne_empty,parentPool,Finset.subset_iff]

def enc_choices {l : V n → Cell} {c : Config n} (h : Realizes l c) : ParentChoices l :=
  fun i => ⟨Finset.univ.filter (fun v => c.1.Adj v i.succ ∧ IsParent (l v) (l i.succ)),
    member_parent_pool.mpr ⟨by
      obtain ⟨v,e,he⟩ := enc_pred h i
      exact ⟨v,by simp [e,he]⟩,by intro v hv; exact (Finset.mem_filter.mp hv).2.2⟩⟩

def memberDown {l : V n → Cell} (s : ParentChoices l) (x y : V n) :=
  ∃ i : Fin n, y=i.succ ∧ x∈(s i).val

theorem down_parent {l : V n → Cell} {s : ParentChoices l} {x y} (h : memberDown s x y) :
    IsParent (l x) (l y) := by
  obtain ⟨i,rfl,hi⟩ := h
  exact (member_parent_pool.mp (s i).property).2 x hi

def parentGraph {l : V n → Cell} (s : ParentChoices l) : SimpleGraph (V n) where
  Adj x y := memberDown s x y ∨ memberDown s y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x h; rcases h with h|h <;> have e := parent_level (down_parent h) <;> omega⟩

theorem graph_lev {l : V n → Cell} {s : ParentChoices l} {x y}
    (h : (parentGraph s).Adj x y) : level l y=level l x+1 ∨ level l x=level l y+1 := by
  rcases h with h|h
  · exact Or.inl (parent_level (down_parent h))
  · exact Or.inr (parent_level (down_parent h))

theorem lvl_walk {l : V n → Cell} {s : ParentChoices l} {x y}
    (p : (parentGraph s).Walk x y) : level l x ≤ level l y+p.length := by
  induction p with
  | nil => simp
  | cons e p ih =>
    have h := graph_lev e
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem built_walk {l : V n → Cell} (hz : ∀v,l v=(0,0) ↔ v=0) (s : ParentChoices l) (x : V n) :
    ∃ p : (parentGraph s).Walk x 0, p.length=level l x := by
  have hzero : level l 0=0 := by simp [level,(hz 0).mpr rfl]
  suffices gen : ∀ (d : Nat) (v : V n), level l v=d →
      ∃ p : (parentGraph s).Walk v 0, p.length=d by exact gen _ x rfl
  intro d; induction d with
  | zero =>
    intro v hv
    have eq : l v=(0,0) := by
      apply Prod.ext <;> dsimp <;> unfold level at hv <;> omega
    have vv := (hz v).mp eq
    subst v
    exact ⟨.nil,rfl⟩
  | succ d ih =>
    intro v hv
    obtain rfl|⟨i,rfl⟩ := Fin.eq_zero_or_eq_succ v
    · omega
    obtain ⟨u,hu⟩ := (member_parent_pool.mp (s i).property).1
    have hd : memberDown s u i.succ := ⟨i,rfl,hu⟩
    have hl := parent_level (down_parent hd)
    obtain ⟨p,hp⟩ := ih u (by omega)
    have adj : (parentGraph s).Adj i.succ u := Or.inr hd
    exact ⟨.cons adj p,by rw [SimpleGraph.Walk.length_cons,hp]⟩

theorem built_connected {l : V n → Cell} (hz : ∀v,l v=(0,0) ↔ v=0) (s : ParentChoices l) :
    (parentGraph s).Connected := by
  constructor
  intro x y
  obtain ⟨p,-⟩ := built_walk hz s x
  obtain ⟨q,-⟩ := built_walk hz s y
  exact p.reachable.trans q.reachable.symm

theorem built_dist {l : V n → Cell} (hz : ∀v,l v=(0,0) ↔ v=0) (s : ParentChoices l) (x) :
    (parentGraph s).dist 0 x=level l x := by
  obtain ⟨p,hp⟩ := built_walk hz s x
  have h1 := (parentGraph s).dist_le p
  rw [SimpleGraph.dist_comm,hp] at h1
  obtain ⟨q,hq⟩ := (built_connected hz s).exists_walk_length_eq_dist x 0
  have h2 := lvl_walk q
  rw [show level l 0=0 by simp [level,(hz 0).mpr rfl], zero_add,hq,SimpleGraph.dist_comm] at h2
  exact Nat.le_antisymm h1 h2

def encodeVal (l : V n → Cell) (hb : ∀v, (l v).1+(l v).2 ≤ n+1) (v : V n) :
    Fin (2*(n+1)+1) :=
  ⟨(hdiff l v + (n+1:Nat)).toNat,by have := hb v; unfold hdiff; omega⟩

def builtConfig {l : V n → Cell} (hb : ∀v, (l v).1+(l v).2 ≤ n+1) (s : ParentChoices l) :
    Config n := (parentGraph s,encodeVal l hb)

theorem dec_built {l : V n → Cell} (hb : ∀v, (l v).1+(l v).2 ≤ n+1) (s : ParentChoices l) (v) :
    decodeH (builtConfig hb s) v=hdiff l v := by
  have := hb v
  unfold builtConfig decodeH encodeVal hdiff
  dsimp; omega

theorem built_good {l : V n → Cell} (hz : ∀v,l v=(0,0) ↔ v=0)
    (hb : ∀v, (l v).1+(l v).2 ≤ n+1) (s : ParentChoices l) :
    Realizes l (builtConfig hb s) := by
  refine ⟨built_connected hz s,?_,?_,?_⟩
  · rw [dec_built]; simp [hdiff,(hz 0).mpr rfl]
  · intro x y h
    rw [dec_built,dec_built]
    rcases (show memberDown s x y ∨ memberDown s y x from h) with h|h
    · exact parent_height (down_parent h)
    · rw [abs_sub_comm]
      exact parent_height (down_parent h)
  · funext v
    unfold label
    rw [dec_built]
    change (((((parentGraph s).dist 0 v:Int)+hdiff l v)/2).toNat,
      ((((parentGraph s).dist 0 v:Int)-hdiff l v)/2).toNat)=l v
    rw [built_dist hz]
    apply Prod.ext <;> dsimp [level,hdiff] <;> omega

end
end K636

namespace K636
variable {n : Nat}

theorem label_props {G : SimpleGraph (V n)} {J : V n → Int}
    (conn : G.Connected) (zJ : J 0=0) (step : ∀x y,G.Adj x y → |J x-J y|=1) :
    (∀v,label G J v=(0,0) ↔ v=0) ∧
    (∀v,(label G J v).1+(label G J v).2≤n+1) := by
  have hl (v : V n) : (label G J v).1+(label G J v).2=G.dist 0 v := by
    obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist 0 v
    have hh := enc_walk step p
    rw [hp,zJ] at hh
    unfold label; dsimp
    omega
  constructor
  · intro v
    constructor
    · intro h
      have hh := hl v
      rw [h] at hh
      exact ((conn.dist_eq_zero_iff).mp (by simpa using hh.symm)).symm
    · rintro rfl
      simp [label,zJ]
  · intro v
    obtain ⟨p,hp,hlen⟩ := conn.exists_path_of_dist 0 v
    have h := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support,Fintype.card_fin,hlen] at h
    rw [hl]
    omega

end K636
open Foundation636
namespace K636

def query {n} (G : SimpleGraph (V n)) (H : V n→ℤ) (s t : ℤ) (B : ℕ) : Prop :=
  ∃ u : List (V n × Bool), u.length ≤ B ∧ King633.legal G H u ∧
    (∃j ≤ u.length, s ≤ King633.offsetL (n+1) u j 0) ∧ King633.offsetL (n+1) u u.length 0 ≤ -t

def agrees {n} (G : SimpleGraph (V n)) (H : V n→ℤ) (F : SimpleGraph (V n)) (J : V n→ℤ) : Prop :=
  ∀ (s t : ℤ), |s| ≤ (n+1:ℕ) → |t| ≤ (n+1:ℕ) → ∀ B ≤ 3*(n+1)*(n+1), (query G H s t B ↔ query F J s t B)

theorem one_check {n} (G : SimpleGraph (V n)) (H : V n→ℤ) (s t : Fin 1→ℤ) (B : ℕ) :
    King633.checkpoint (k:=0) G (fun _=>0) H s t B ↔ query G H (s 0) (t 0) B := by
  constructor
  · rintro ⟨u,hu,hw,j,hj,h⟩
    exact ⟨u,hu,hw,⟨j,hj,(h 0).1⟩,(h 0).2⟩
  · rintro ⟨u,hu,hw,⟨j,hj,hs⟩,ht⟩
    exact ⟨u,hu,hw,j,hj,fun i=>by have e : i=0 := Fin.ext (by omega); subst i; exact ⟨hs,ht⟩⟩

theorem one_hist {n} (G : SimpleGraph (V n)) (H : V n→ℤ) (h0 : H 0=0) (a b : Fin 1→ℕ) :
    King633.Hist (k:=0) G (fun _=>0) H a b = multiplicity (label G H) (a 0,b 0) := by
  classical
  unfold King633.Hist
  have ep : (fun v => decide (∀ i : Fin 1,
      (King633.label (k:=0) G (fun _=>0) H v).1 i=a i ∧ (King633.label (k:=0) G (fun _=>0) H v).2 i=b i)) =
      (fun v => decide (label G H v = (a 0,b 0))) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change (∀ i : Fin 1, _ ∧ _) ↔ (_,_) = (_, _)
    simp [King633.label, h0, Prod.mk.injEq, Fin.forall_fin_succ]
  rw [ep,List.countP_eq_length_filter,
    ←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  unfold multiplicity
  congr 1
  ext v
  simp

theorem one_criterion {n} (G : SimpleGraph (V n)) (H : V n→ℤ) (F : SimpleGraph (V n)) (J : V n→ℤ)
    (cg : G.Connected) (cf : F.Connected) (zH : H 0=0) (zJ : J 0=0)
    (uH : ∀x y,G.Adj x y → |H x-H y|=1) (uJ : ∀x y,F.Adj x y → |J x-J y|=1) :
    agrees G H F J ↔ ∀ x, multiplicity (label F J) x = multiplicity (label G H) x := by
  classical
  let p : Fin (0+1) → V n := fun _=>0
  have ip : Function.Injective p := fun a b _=> Fin.ext (by omega)
  have th := (paired_histogram_criterion 0 (n+1) (n+1) G F p p H J cg cf ip ip uH uJ).1
  change ((∀a b, King633.Hist G p H a b = King633.Hist F p J a b) ↔ ∀s t : Fin (0+1)→ℤ,
    (∀i,|s i| ≤ (max (n+1) (n+1):ℕ) ∧ |t i| ≤ (max (n+1) (n+1):ℕ)) →
    ∀ B ≤ 3*(max (n+1) (n+1))*(max (n+1) (n+1)),
    (King633.checkpoint G p H s t B ↔ King633.checkpoint F p J s t B)) at th
  simp only [max_self, p, one_hist G H zH, one_hist F J zJ, one_check] at th
  constructor
  · intro eqv x
    exact (th.mpr (fun s t hs B hB=>eqv (s 0) (t 0) (hs 0).1 (hs 0).2 B hB)
      (fun _=>x.1) (fun _=>x.2)).symm
  · intro reg s t hs ht B hB
    exact th.mp (fun a b=>(reg (a 0,b 0)).symm) (fun _=>s) (fun _=>t) (fun _=>⟨hs,ht⟩) B hB

end K636

end PEqualNP.Outside.L_pcx_641

namespace PEqualNP.Outside.L_pcx_641
namespace Animals
noncomputable section
abbrev Cell := ℕ × ℕ
def dep (x : Cell) := x.1+x.2
def col (x : Cell) : ℤ := (x.1 : ℤ)-x.2
def kids (I : Finset ℤ) (x : Cell) : Finset Cell :=
  ({(x.1+1,x.2),(x.1,x.2+1)} : Finset Cell).filter (fun y : Cell => col y ∈ I)
def Good (I : Finset ℤ) (B : Finset Cell) (s : Multiset Cell) :=
  ∀ y ∈ s, y ∈ B ∨ ∃ x ∈ s,y ∈ kids I x
theorem kid_dep {I x y} (h : y∈kids I x) : dep y = dep x+1 := by
  simp only [kids,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h.1 with rfl|rfl <;> simp [dep] <;> omega
theorem kid_col {I x y} (h : y∈kids I x) : col y ∈ I := by
  unfold kids at h; exact (Finset.mem_filter.mp h).2
theorem good_bound {I B} (K : ℕ) (bound : ∀x ∈ B,dep x ≤ K) (s : Multiset Cell)
    (hs : Good I B s) : ∀y∈s,dep y+1 ≤ K+s.card := by
  classical
  generalize eq : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro y hy
    obtain ⟨x,hx,top⟩ := Finset.exists_max_image s.toFinset dep ⟨y,by simpa using hy⟩
    have hx' : x∈s := by simpa using hx
    let t := s.erase x
    have small : t.card+1=n := by
      dsimp [t]; rw [Multiset.card_erase_of_mem hx', Nat.pred_eq_sub_one]; have := Multiset.card_pos_iff_exists_mem.mpr ⟨x,hx'⟩; omega
    have ht : Good I B t := by
      intro z hz
      have mem := Multiset.mem_of_mem_erase hz
      rcases hs z mem with h|⟨u,hm,hkid⟩
      · exact Or.inl h
      · have ne : u ≠ x := by
          rintro rfl
          have := top z (by simpa using mem)
          have := kid_dep hkid
          omega
        exact Or.inr ⟨u,(Multiset.mem_erase_of_ne ne).mpr hm,hkid⟩
    have byTop : dep x+1 ≤ K+n := by
      rcases hs x hx' with h|⟨u,hm,hkid⟩
      · have := bound x h; omega
      · have hd := kid_dep hkid
        have ne : u ≠ x := by rintro rfl; omega
        have hu : u∈t := (Multiset.mem_erase_of_ne ne).mpr hm
        have := ih t.card (by omega) t ht rfl u hu
        omega
    have := top y (by simpa using hy)
    omega

def box (m : ℕ) := (Finset.range (m+1)).product (Finset.range (m+1))
def shapes (I : Finset ℤ) (B : Finset Cell) (n : ℕ) : Finset (Multiset Cell) := by
  classical
  exact (((box (B.sup dep+n)).sym n).image (fun s : Sym Cell n => s.val)).filter (Good I B)
theorem mem_shapes {I B n s} : s ∈ shapes I B n ↔ s.card=n ∧ Good I B s := by
  classical
  simp only [shapes,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨a,_,rfl⟩,h⟩; exact ⟨a.property,h⟩
  · rintro ⟨hc,hs⟩
    refine ⟨⟨⟨s,hc⟩,Finset.mem_sym_iff.mpr ?_,rfl⟩,hs⟩
    intro x hx
    have hb := good_bound (B.sup dep) (fun t ht => Finset.le_sup (f:=dep) ht) s hs x hx
    apply Finset.mem_product.mpr
    simp only [Finset.mem_range]
    change x.1+x.2+1 ≤ B.sup dep+s.card at hb
    omega

theorem lower_bound {I B s} (hs : Good I B s) (k : ℕ) (hB : ∀x∈B,k≤dep x) :
    ∀x∈s,k≤dep x := by
  intro x hx
  generalize eq : dep x=d
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    rcases hs x hx with h|⟨y,hy,hkid⟩
    · simpa only [← eq] using hB x h
    · have hd := kid_dep hkid
      have := ih (dep y) (by omega) y hy rfl
      omega

def weight (w : ℤ→ℕ) (s : Multiset Cell) : ℕ := (s.map (w ∘ col)).prod
def total (I : Finset ℤ) (w : ℤ→ℕ) (B : Finset Cell) (n : ℕ) : ℕ :=
  (shapes I B n).sum (weight w)

theorem insert_good {I B x s} (hx : x∈B) :
    Good I B (x ::ₘ s) ↔ Good I (B ∪ kids I x) s := by
  constructor
  · intro h z hz
    rcases h z (Multiset.mem_cons_of_mem hz) with b|⟨y,hy,par⟩
    · exact Or.inl (Finset.mem_union_left _ b)
    · rcases Multiset.mem_cons.mp hy with eq|m
      · subst y; exact Or.inl (Finset.mem_union_right _ par)
      · exact Or.inr ⟨y,m,par⟩
  · intro h z hz
    rcases Multiset.mem_cons.mp hz with eq|m
    · subst z; exact Or.inl hx
    · rcases h z m with b|⟨y,hy,par⟩
      · rcases Finset.mem_union.mp b with a|a
        · exact Or.inl a
        · exact Or.inr ⟨x,Multiset.mem_cons_self ..,a⟩
      · exact Or.inr ⟨y,Multiset.mem_cons_of_mem hy,par⟩

theorem erase_good {I B x s} (hx : ∀y∈B,dep x ≤ dep y) :
    Good I (B.erase x) s ↔ Good I B s ∧ x∉s := by
  constructor
  · intro h
    refine ⟨fun z hz => (h z hz).imp_left (fun mem => (Finset.mem_erase.mp mem).2),?_⟩
    intro m
    rcases h x m with bad|⟨y,hy,par⟩
    · exact (Finset.mem_erase.mp bad).1 rfl
    · have := lower_bound h (dep x) (fun z hz => hx z (Finset.mem_erase.mp hz).2) y hy
      have := kid_dep par; omega
  · rintro ⟨h,ne⟩ z hz
    exact (h z hz).imp_left (fun hb => Finset.mem_erase.mpr ⟨fun eq => ne (eq ▸ hz),hb⟩)

theorem shapes_zero (I B) : shapes I B 0 = {0} := by
  ext s; simp [mem_shapes,Good]; aesop

theorem shapes_empty (I) (n : ℕ) : shapes I ∅ (n+1) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hc,h⟩ := mem_shapes.mp hs
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0<s.card)
  have := lower_bound h (dep x+1) (by simp) x hx
  omega

theorem total_zero (I w B) : total I w B 0 = 1 := by simp [total,shapes_zero,weight]
theorem total_empty (I w n) : total I w ∅ (n+1) = 0 := by simp [total,shapes_empty]

theorem split_total {I B x} (w) (hx : x∈B) (lo : ∀y∈B,dep x ≤ dep y) (n) :
    total I w B (n+1) = total I w (B.erase x) (n+1) + w (col x) * total I w (B ∪ kids I x) n := by
  classical
  let f (s : Multiset Cell) := x ::ₘ s
  let A := shapes I (B.erase x) (n+1)
  let C := shapes I (B ∪ kids I x) n
  have memA (s : Multiset Cell) : s∈A ↔ s.card=n+1 ∧ Good I B s ∧ x∉s := by
    rw [show A=shapes I (B.erase x) (n+1) from rfl,mem_shapes,erase_good lo]
  have dec : shapes I B (n+1) = A ∪ C.image f := by
    ext s
    rw [mem_shapes,Finset.mem_union,memA,Finset.mem_image]
    constructor
    · rintro ⟨hc,h⟩
      by_cases m : x∈s
      · right; refine ⟨s.erase x,mem_shapes.mpr ⟨?_,?_⟩,Multiset.cons_erase m⟩
        · rw [Multiset.card_erase_of_mem m,hc]; rfl
        · apply (insert_good hx).mp; rwa [Multiset.cons_erase m]
      · exact Or.inl ⟨hc,h,m⟩
    · rintro (⟨hc,h,_⟩|⟨s,hs,rfl⟩)
      · exact ⟨hc,h⟩
      · obtain ⟨hc,h⟩ := mem_shapes.mp hs
        exact ⟨by simp [f,hc],(insert_good hx).mpr h⟩
  have dis : Disjoint A (C.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro s ha hb
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
    exact (memA _ |>.mp ha).2.2 (Multiset.mem_cons_self ..)
  unfold total
  rw [dec,Finset.sum_union dis,Finset.sum_image (fun a _ b _ eq => (Multiset.cons_inj_right x).mp eq),
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp [f,weight,Function.comp_def]
end
end Animals
end PEqualNP.Outside.L_pcx_641

namespace PEqualNP.Outside.L_pcx_641
namespace Animals
noncomputable section
def independent (S : Finset ℤ) := ∀h∈S,h+1∉S
def farSites (I : Finset ℤ) (a : ℤ) := I.filter (fun t => 1 < |t-a|)
def inds (I : Finset ℤ) (k : ℕ) : Finset (Finset ℤ) := by
  classical exact (I.powersetCard k).filter independent
theorem inds_mem {I k S} : S∈inds I k ↔ S⊆I ∧ S.card=k ∧ independent S := by
  classical simp [inds,Finset.mem_powersetCard,and_assoc]
def raw (I : Finset ℤ) (w : ℤ→ℕ) (k : ℕ) := (inds I k).sum (fun S => S.prod w)
def co (I : Finset ℤ) (w : ℤ→ℕ) (k : ℕ) := (-1 : ℤ)^k*(raw I w k : ℤ)
theorem co_zero (I w) : co I w 0 = 1 := by
  have e : inds I 0 = {∅} := by ext S; simp [inds_mem,independent]; aesop
  simp [co,raw,e]
theorem insert_ind {a : ℤ} {S : Finset ℤ} (h : independent S) (sep : ∀x∈S,1 < |x-a|) :
    independent (insert a S) := by
  intro z hz hmem
  rcases Finset.mem_insert.mp hz with rfl|hz <;> rcases Finset.mem_insert.mp hmem with eq|hmem
  · omega
  · have p := sep _ hmem; simp at p
  · have p := sep _ hz; rw [abs_of_nonpos (by omega)] at p; omega
  · exact h z hz hmem

theorem co_step {I : Finset ℤ} {a : ℤ} (ha : a∈I) (w) (n) :
    co (I.erase a) w (n+1) = co I w (n+1) + (w a : ℤ)*co (farSites I a) w n := by
  classical
  let L := inds (I.erase a) (n+1)
  let R := inds (farSites I a) n
  have clean {s} (hs : s∈R) : a∉s := by
    intro h
    have m := (inds_mem.mp hs).1 h
    simpa [farSites] using m
  have eqn : inds I (n+1) = L ∪ R.image (insert a) := by
    ext s
    constructor
    · intro h
      obtain ⟨si,hc,hh⟩ := inds_mem.mp h
      by_cases mem : a∈s
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨s.erase a,inds_mem.mpr ⟨?_,?_,?_⟩,Finset.insert_erase mem⟩
        · intro x hx
          obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hx
          apply Finset.mem_filter.mpr
          refine ⟨si hm,?_⟩
          have nx : x+1≠a := fun eq => hh x hm (eq.symm ▸ mem)
          have na : a+1≠x := fun eq => hh a mem (eq.symm ▸ hm)
          rw [lt_abs]
          omega
        · rw [Finset.card_erase_of_mem mem,hc]; omega
        · intro x hx hn
          exact hh x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hn).2
      · apply Finset.mem_union_left
        exact inds_mem.mpr ⟨fun x hx => Finset.mem_erase.mpr ⟨fun e => mem (e ▸ hx),si hx⟩,hc,hh⟩
    · intro h
      rcases Finset.mem_union.mp h with hl|hr
      · obtain ⟨sI,hc,hh⟩ := inds_mem.mp hl
        exact inds_mem.mpr ⟨sI.trans (Finset.erase_subset _ _),hc,hh⟩
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨st,hc,hi⟩ := inds_mem.mp ht
        refine inds_mem.mpr ⟨Finset.insert_subset ha (st.trans (Finset.filter_subset _ _)),?_,
          insert_ind hi (fun x hx => (Finset.mem_filter.mp (st hx)).2)⟩
        rw [Finset.card_insert_of_notMem (clean ht),hc]
  have dis : Disjoint L (R.image (insert a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro s hl hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    have bad := (inds_mem.mp hl).1 (Finset.mem_insert_self a x)
    exact (Finset.mem_erase.mp bad).1 rfl
  have r : raw I w (n+1) = raw (I.erase a) w (n+1) + w a * raw (farSites I a) w n := by
    unfold raw
    rw [eqn,Finset.sum_union dis,Finset.sum_image,Finset.mul_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro t ht
      exact Finset.prod_insert (clean ht)
    · intro s hs t ht e
      simpa only [Finset.erase_insert (clean hs),Finset.erase_insert (clean ht)] using congrArg (fun u : Finset ℤ => u.erase a) e
  simp only [co,r,Nat.cast_add,Nat.cast_mul,pow_succ]
  ring

end
end Animals
end PEqualNP.Outside.L_pcx_641

namespace PEqualNP.Outside.L_pcx_641.Animals
noncomputable section

def thin (B : Finset Cell) := ∀ x∈B, ∀y∈B,dep x ≤ dep y+1
def remain (I : Finset ℤ) (B : Finset Cell) := I \ B.image col

theorem thin_inj {B} (thinB : thin B) : Set.InjOn col (B : Set Cell) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb eq
  have u := thinB _ ha _ hb
  have v := thinB _ hb _ ha
  dsimp [dep,col] at eq u v
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem kids_cols (I x) : (kids I x).image col = I.filter (fun h => |h-col x|=1) := by
  ext h
  simp only [kids,Finset.mem_image,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨t,⟨(rfl|rfl),hm⟩,rfl⟩ <;> refine ⟨hm,?_⟩ <;> rw [abs_eq (by decide : (0:ℤ) ≤ 1)] <;> dsimp [col] <;> omega
  · rintro ⟨hm,he⟩
    rcases (abs_eq (by decide : (0:ℤ)≤1)).mp he with e|e
    · have v : col (x.1+1,x.2)=h := by dsimp [col] at *; omega
      exact ⟨_,⟨Or.inl rfl,v.symm ▸ hm⟩,v⟩
    · have v : col (x.1,x.2+1)=h := by dsimp [col] at *; omega
      exact ⟨_,⟨Or.inr rfl,v.symm ▸ hm⟩,v⟩

theorem thin_extend {B x} (unit : thin B) (hx : x∈B) (lo : ∀y∈B,dep x≤dep y) (I) :
    thin (B ∪ kids I x) := by
  intro a ha b hb
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact unit _ ha _ hb
  · have := unit _ ha _ hx; rw [kid_dep hb]; omega
  · rw [kid_dep ha]; have := lo _ hb; omega
  · rw [kid_dep ha,kid_dep hb]; omega

theorem remain_erase {I B x} (th : thin B) (hx : x∈B) (hi : col x ∈ I) :
    col x ∈ remain I (B.erase x) ∧ (remain I (B.erase x)).erase (col x) = remain I B := by
  have inject := thin_inj th
  have none : col x ∉ (B.erase x).image col := by
    intro m
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp m
    exact (Finset.mem_erase.mp hy).1 (inject (Finset.mem_erase.mp hy).2 hx eq)
  refine ⟨Finset.mem_sdiff.mpr ⟨hi,none⟩,?_⟩
  have h : B.image col = insert (col x) ((B.erase x).image col) := by
    rw [← Finset.image_insert, Finset.insert_erase hx]
  ext z
  simp only [remain,Finset.mem_erase,Finset.mem_sdiff,h,Finset.mem_insert]
  tauto

theorem remain_expand {I B x} (th : thin B) (hx : x∈B) (hi : col x ∈ I) :
    farSites (remain I (B.erase x)) (col x) = remain I (B ∪ kids I x) := by
  have eq := (remain_erase th hx hi).2
  have same : remain I (B ∪ kids I x) = (remain I B) \ (kids I x).image col := by
    ext z; simp only [remain,Finset.image_union,Finset.mem_union,Finset.mem_sdiff]; tauto
  rw [same,← eq,kids_cols]
  ext z
  simp only [farSites,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_erase]
  have inc : z∈ remain I (B.erase x) → z∈I := fun h=> (Finset.mem_sdiff.mp h).1
  constructor
  · rintro ⟨h,d⟩
    exact ⟨⟨fun e => by simp [e] at d,h⟩,fun m => (ne_of_gt d) m.2⟩
  · rintro ⟨⟨ne,h⟩,no⟩
    have one : |z-col x| ≠ 1 := fun e => no ⟨inc h,e⟩
    have pos : 0 < |z-col x| := abs_pos.mpr (sub_ne_zero.mpr ne)
    exact ⟨h,by omega⟩

def conv (f : ℕ→ℤ) (g : ℕ→ℤ) (n : ℕ) := ∑ k ∈ Finset.range (n+1), f k * g (n-k)

theorem conv_rec (f g u v : ℕ→ℤ) (a : ℤ) (base : g 0=u 0)
    (rec : ∀i,g (i+1)=u (i+1)+a*v i) (n) :
    conv f g (n+1) = conv f u (n+1) + a * conv f v n := by
  unfold conv
  rw [Finset.sum_range_succ, Finset.sum_range_succ (f:=fun k => f k * u (n+1-k))]
  simp only [Nat.sub_self,base,Finset.mul_sum]
  rw [add_right_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  rw [show n+1-k=(n-k)+1 by omega,rec]
  ring

theorem conv_empty (I w n) : conv (co I w) (fun k => (total I w ∅ k : ℤ)) n = co I w n := by
  unfold conv; rw [Finset.sum_eq_single n]
  · simp [total_zero]
  · intro k hk ne
    have h := Finset.mem_range.mp hk
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-k ≠ 0)
    rw [hj]; change co I w k * (total I w ∅ (j+1) : ℤ) = 0; rw [total_empty]; simp
  · simp

theorem layer_identity (I : Finset ℤ) (w : ℤ→ℕ) (n : ℕ) (B : Finset Cell)
    (th : thin B) (inside : ∀x∈B,col x ∈ I) :
    conv (co I w) (fun k => (total I w B k : ℤ)) n = co (remain I B) w n := by
  induction n generalizing B with
  | zero => simp [conv,co_zero,total_zero]
  | succ n ih =>
    generalize bc : B.card = m
    induction m using Nat.strong_induction_on generalizing B with
    | ind m small =>
      by_cases emp : B=∅
      · subst B; simpa [remain] using conv_empty I w (n+1)
      obtain ⟨x,hx,lo⟩ := Finset.exists_min_image B dep (Finset.nonempty_iff_ne_empty.mpr emp)
      let E := B.erase x
      let Z := B ∪ kids I x
      have em : E.card < m := bc ▸ Finset.card_erase_lt_of_mem hx
      have sE : E ⊆ B := Finset.erase_subset _ _
      have eh := small E.card em E (fun a ha b hb => th _ (sE ha) _ (sE hb))
        (fun a ha => inside _ (sE ha)) rfl
      have zh := ih Z (thin_extend th hx lo I) (by
        intro a ha
        rcases Finset.mem_union.mp ha with h|h
        · exact inside a h
        · exact kid_col h)
      have step := conv_rec (co I w) (fun k => (total I w B k : ℤ))
        (fun k => (total I w E k : ℤ)) (fun k => (total I w Z k : ℤ)) (w (col x))
        (by simp [total_zero]) (fun i => by exact_mod_cast split_total w hx lo i) n
      rw [step,eh,zh]
      have pair := remain_erase th hx (inside _ hx)
      have expand := remain_expand th hx (inside _ hx)
      simpa only [pair.2,expand,E,Z] using (co_step pair.1 w n).symm
end
end PEqualNP.Outside.L_pcx_641.Animals

namespace PEqualNP.Outside.L_pcx_641
namespace Physical
open Animals K636
noncomputable section
open scoped Classical
abbrev O : Animals.Cell := (0,0)
def bag {m : ℕ} (f : Fin m → Animals.Cell) : Multiset Animals.Cell := ↑(List.ofFn f)
theorem bag_card {m} (f : Fin m → Animals.Cell) : (bag f).card = m := by simp [bag]
theorem bag_mem {m} {f : Fin m → Animals.Cell} {x} : x ∈ bag f ↔ ∃i, f i=x := by simp [bag]
theorem bag_succ {m} (f : V m → Animals.Cell) :
    bag f = f 0 ::ₘ bag (fun i => f i.succ) := by simp [bag,List.ofFn_succ]
theorem bag_exists (s : Multiset Animals.Cell) (m : ℕ) (h : s.card=m) :
    ∃f : Fin m → Animals.Cell, bag f=s := by
  have gen (l : List Animals.Cell) : ∃f : Fin l.length → Animals.Cell,bag f=↑l :=
    ⟨l.get, by simp [bag]⟩
  have len : s.toList.length=m := by simpa using h
  rw [← len]
  simpa using gen s.toList
theorem bag_count {m} (f : Fin m → Animals.Cell) (x) :
    (bag f).count x = (Finset.univ.filter (fun i => f i=x)).card := by
  induction m with
  | zero => simp [bag]
  | succ m ih =>
    rw [bag_succ,Multiset.count_cons,Finset.card_filter,Fin.sum_univ_succ]
    rw [ih,Finset.card_filter]
    by_cases h : f 0=x <;> simp_all [eq_comm,add_comm]
theorem bag_weight {m} (w : ℤ→ℕ) (f : Fin m → Animals.Cell) :
    weight w (bag f) = ∏i,w (col (f i)) := by
  induction m with
  | zero => simp [bag,weight]
  | succ m ih =>
    rw [bag_succ, Fin.prod_univ_succ]
    simpa [weight,Function.comp_def] using congrArg (fun v=>w (col (f 0))*v) (ih (fun i=>f i.succ))
def lab {m} (c : Config m) := label c.1 (decodeH c)
def tail {m} (c : Config m) := bag (fun i : Fin m => lab c i.succ)
def valid {m} (I : Finset ℤ) (c : Config m) :=
  c.1.Connected ∧ decodeH c 0=0 ∧ (∀v z,c.1.Adj v z → |decodeH c v-decodeH c z|=1) ∧
    ∀v,decodeH c v ∈ I
theorem realizes_lab {m I} {c : Config m} (h : valid I c) : Realizes (lab c) c :=
  ⟨h.1,h.2.1,h.2.2.1,rfl⟩
theorem lab_zero {m I} {c : Config m} (h : valid I c) : lab c 0 = O :=
  ((label_props h.1 h.2.1 h.2.2.1).1 0).mpr rfl
theorem kids_iff {I : Finset ℤ} {x y : Animals.Cell} :
    y∈kids I x ↔ IsParent x y ∧ col y ∈ I := by
  rcases x with ⟨a,b⟩; rcases y with ⟨u,v⟩
  simp [kids,IsParent,Prod.mk.injEq,eq_comm]
theorem tail_good {m I} {c : Config m} (h : valid I c) : tail c ∈ shapes I (kids I O) m := by
  refine mem_shapes.mpr ⟨bag_card _,?_⟩
  intro y hy
  obtain ⟨i,rfl⟩ := bag_mem.mp hy
  have hr := realizes_lab h
  have hc : col (lab c i.succ) ∈ I := by
    change hdiff (lab c) i.succ ∈ I
    rw [(enc_dims hr _).2]; exact h.2.2.2 _
  obtain ⟨v,_,p⟩ := enc_pred hr i
  revert p
  refine Fin.cases ?_ (fun j hp => Or.inr ⟨lab c j.succ,bag_mem.mpr ⟨j,rfl⟩,kids_iff.mpr ⟨hp,hc⟩⟩) v
  intro hp
  rw [lab_zero h] at hp
  exact Or.inl (kids_iff.mpr ⟨hp,hc⟩)
theorem realize_shape {m I} (hzI : 0∈I) {s} (hs : s∈shapes I (kids I O) m) :
    ∃c : Config m, valid I c ∧ tail c=s := by
  obtain ⟨hc,good⟩ := mem_shapes.mp hs
  obtain ⟨f,ef⟩ := bag_exists s m hc
  let l : V m → Animals.Cell := Fin.cons O f
  have e0 : l 0=O := rfl
  have es (i : Fin m) : l i.succ=f i := by simp [l]
  have mem (i : Fin m) : f i∈s := ef ▸ bag_mem.mpr ⟨i,rfl⟩
  have one (x) (hx : x∈kids I O) : dep x=1 := kid_dep hx
  have low := lower_bound good 1 (fun x hx=>le_of_eq (one x hx).symm)
  have high := good_bound 1 (fun x hx=>le_of_eq (one x hx)) s good
  have hz : ∀v,l v=O ↔ v=0 := by
    refine Fin.cases (by simp [e0]) (fun i => ?_)
    rw [es]; simp only [Fin.succ_ne_zero,iff_false]
    intro eq
    have hi := low _ (mem i)
    simp [eq,dep,O] at hi
  have hb : ∀v,(l v).1+(l v).2 ≤ m+1 := by
    refine Fin.cases (by simp [e0,O]) (fun i => ?_)
    rw [es]
    have hi := high _ (mem i)
    change (f i).1+(f i).2+1 ≤ 1+s.card at hi
    omega
  have parent (i : Fin m) : ∃v,IsParent (l v) (l i.succ) := by
    rw [es]
    rcases good _ (mem i) with h|⟨x,hx,h⟩
    · exact ⟨0,e0 ▸ (kids_iff.mp h).1⟩
    · obtain ⟨j,rfl⟩ := bag_mem.mp (ef.symm ▸ hx)
      exact ⟨j.succ,es j ▸ (kids_iff.mp h).1⟩
  let choices : ParentChoices l := fun i =>
    ⟨{(parent i).choose},member_parent_pool.mpr ⟨Finset.singleton_nonempty _,by
      intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact (parent i).choose_spec⟩⟩
  let c : Config m := builtConfig hb choices
  have hr : Realizes l c := built_good hz hb choices
  refine ⟨c,⟨hr.1,hr.2.1,hr.2.2.1,?_⟩,?_⟩
  · intro v
    rw [← (enc_dims hr v).2]
    refine Fin.cases (by simpa [hdiff,e0,O] using hzI) (fun i => ?_) v
    change col (l i.succ)∈I
    rw [es]
    rcases good _ (mem i) with h|⟨_,_,h⟩ <;> exact kid_col h
  · unfold tail lab; rw [hr.2.2.2]; simpa only [es] using ef
end
end Physical
end PEqualNP.Outside.L_pcx_641

namespace PEqualNP.Outside.L_pcx_641
namespace Physical
open Animals K636
noncomputable section
open scoped Classical
abbrev Q (m : ℕ) := Fin (2*(m+1)+1) × Fin (2*(m+1)+1) × Fin (3*(m+1)*(m+1)+1)
def coord {m : ℕ} (a : Fin (2*(m+1)+1)) : ℤ := (a.val : ℤ) - (m+1:ℕ)
def table {m} (c : Config m) (q : Q m) : Bool :=
  decide (query c.1 (decodeH c) (coord q.1) (coord q.2.1) q.2.2.val)
theorem coord_bound {m} (a : Fin (2*(m+1)+1)) : |coord a| ≤ (m+1:ℕ) := by
  have := a.isLt
  rw [abs_le]; dsimp [coord]; omega
theorem coord_surj {m : ℕ} (s : ℤ) (hs : |s| ≤ (m+1:ℕ)) :
    ∃a : Fin (2*(m+1)+1), coord a=s := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  refine ⟨⟨(s+(m+1:ℕ)).toNat,by omega⟩,?_⟩
  dsimp [coord]; omega
theorem table_agree {m} (c d : Config m) :
    table c=table d ↔ agrees c.1 (decodeH c) d.1 (decodeH d) := by
  constructor
  · intro h s t hs ht B hb
    obtain ⟨a,rfl⟩ := coord_surj s hs
    obtain ⟨b,rfl⟩ := coord_surj t ht
    have eq := congrFun h (a,b,⟨B,by omega⟩)
    simpa only [table,decide_eq_decide] using eq
  · intro h
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [table,decide_eq_true_eq]
    exact h _ _ (coord_bound _) (coord_bound _) _ (by have := q.2.2.isLt; omega)
theorem table_tail {m I} {c d : Config m} (hc : valid I c) (hd : valid I d) :
    table c=table d ↔ tail c=tail d := by
  rw [table_agree,one_criterion _ _ _ _ hc.1 hd.1 hc.2.1 hd.2.1 hc.2.2.1 hd.2.2.1]
  have counts (e : Config m) (x : Animals.Cell) :
      multiplicity (label e.1 (decodeH e)) x = (bag (lab e)).count x := (bag_count _ _).symm
  simp only [counts,← Multiset.ext,bag_succ,lab_zero hc,lab_zero hd,Multiset.cons_inj_right]
  exact eq_comm
def product {m} (w : ℤ→ℕ) (c : Config m) := ∏v,w (decodeH c v)
theorem product_weight {m I} (w : ℤ→ℕ) {c : Config m} (h : valid I c) :
    product w c = w 0 * weight w (tail c) := by
  rw [product,Fin.prod_univ_succ,h.2.1,tail,bag_weight]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => congrArg w (enc_dims (realizes_lab h) i.succ).2.symm)
def hosts (m : ℕ) (I : Finset ℤ) : Finset (Config m) := Finset.univ.filter (valid I)
theorem mem_hosts {m I} {c : Config m} : c∈hosts m I ↔ valid I c := by simp [hosts]
def record {m} (w : ℤ→ℕ) (c : Config m) := (table c, product w c)
def mass (I : Finset ℤ) (w : ℤ→ℕ) (m : ℕ) := ((hosts m I).image (record w)).sum Prod.snd
theorem mass_eq (I : Finset ℤ) (hz : 0∈I) (w : ℤ→ℕ) (m : ℕ) :
    mass I w m = w 0 * total I w (kids I O) m := by
  classical
  let R := (hosts m I).image (record w)
  have pre (a) (ha : a∈R) : ∃c : Config m, valid I c ∧ record w c=a := by
    obtain ⟨c,h,e⟩ := Finset.mem_image.mp ha
    exact ⟨c,mem_hosts.mp h,e⟩
  let get := fun a ha => (pre a ha).choose
  have ok (a) (ha : a∈R) : valid I (get a ha) := (pre a ha).choose_spec.1
  have eq (a) (ha : a∈R) : record w (get a ha)=a := (pre a ha).choose_spec.2
  change R.sum Prod.snd = _
  rw [total, Finset.mul_sum]
  apply Finset.sum_bij (fun a ha => tail (get a ha))
  · exact fun a ha => tail_good (ok a ha)
  · intro a ha b hb he
    rw [← eq a ha,← eq b hb]
    apply Prod.ext
    · exact (table_tail (ok a ha) (ok b hb)).mpr he
    · simp only [record,product_weight w (ok a ha),product_weight w (ok b hb),he]
  · intro s hs
    obtain ⟨c,h,hc⟩ := realize_shape hz hs
    have hr : record w c ∈ R := Finset.mem_image_of_mem _ (mem_hosts.mpr h)
    refine ⟨_,hr,?_⟩
    exact ((table_tail (ok _ hr) h).mp (congrArg Prod.fst (eq _ hr))).trans hc
  · intro a ha
    exact (congrArg Prod.snd (eq a ha)).symm.trans (product_weight w (ok a ha))
end
end Physical
end PEqualNP.Outside.L_pcx_641

namespace PEqualNP.Outside.L_pcx_641.Animals
noncomputable section
theorem origin_identity (I : Finset ℤ) (zI : (0:ℤ)∈I) (w : ℤ→ℕ) (n : ℕ) :
    let B := kids I (0,0)
    let R := I.filter (fun h => 1 < |h|)
    ∑k ∈ Finset.range (n+1), co I w k * ((w 0 * total I w B (n-k) : ℕ) : ℤ) =
      (w 0 : ℤ)*co R w n - (if n=0 then 0 else (w 0 : ℤ)^2*co R w (n-1)) := by
  intro B R
  let J := remain I B
  have mem (z : ℤ) : z∈J ↔ z∈I ∧ |z|≠1 := by
    simp only [J,remain,B,kids_cols,col,Nat.cast_zero,sub_zero,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  have jz : (0:ℤ)∈J := (mem 0).mpr ⟨zI,by decide⟩
  have erase : J.erase 0 = R := by
    ext z
    simp only [Finset.mem_erase,mem,R,Finset.mem_filter]
    constructor
    · rintro ⟨ne,h,one⟩
      have p := abs_pos.mpr ne
      exact ⟨h,by omega⟩
    · rintro ⟨h,big⟩
      exact ⟨fun eq=>by simp [eq] at big,h,by omega⟩
  have far : farSites J 0=R := by
    ext z
    simp only [farSites,Finset.mem_filter,sub_zero,mem,R]
    constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · exact fun h=>⟨⟨h.1,ne_of_gt h.2⟩,h.2⟩
  have lay := layer_identity I w n B
    (fun x hx y hy=>by rw [kid_dep hx,kid_dep hy]; omega)
    (fun _ hx=>kid_col hx)
  calc
    _ = (w 0 : ℤ)*conv (co I w) (fun k => (total I w B k : ℤ)) n := by
      rw [conv,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by push_cast; ring)
    _ = (w 0 : ℤ)*co J w n := by rw [lay]
    _ = _ := by
      cases n with
      | zero => simp [co_zero]
      | succ n =>
        have e := co_step jz w n
        rw [erase,far] at e
        simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
        linear_combination -(w 0 : ℤ)*e
end
end PEqualNP.Outside.L_pcx_641.Animals

open PEqualNP.Outside.L_pcx_641
theorem PEqualNP.Outside.L_pcx_641 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (L U : ℕ) (w : ℤ → ℕ),
  let band := Finset.Icc (-(L : ℤ)) (U : ℤ)
  let remote := band.filter (fun h => 1 < |h|)
  let coeff := fun (sites : Finset ℤ) (k : ℕ) =>
    (-1 : ℤ)^k * (((sites.powersetCard k).filter (fun S =>
      ∀ h ∈ S, h+1 ∉ S)).sum (fun S => S.prod w) : ℕ)
  let mass := fun m : ℕ =>
    let N := m+1
    let V := Fin (m+1)
    let offset := fun (u : List (V × Bool)) (j : ℕ) (v : V) =>
      ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
    let Q := Fin (2*N+1) × Fin (2*N+1) × Fin (3*N*N+1)
    let J := fun (h : V → Fin (2*N+1)) (v : V) => ((h v).val : ℤ) - (N : ℤ)
    let table := fun (c : SimpleGraph V × (V → Fin (2*N+1))) (q : Q) =>
      decide (∃ u : List (V × Bool), u.length ≤ q.2.2.val ∧
        (∀ j ≤ u.length, ∀ v z, c.1.Adj v z →
          (J c.2 v + 2 * offset u j v) % 3 ≠ (J c.2 z + 2 * offset u j z) % 3) ∧
        (∃ j ≤ u.length, (q.1.val : ℤ) - (N : ℤ) ≤ offset u j 0) ∧
        offset u u.length 0 ≤ -((q.2.1.val : ℤ) - (N : ℤ)))
    let hosts := (Finset.univ : Finset (SimpleGraph V × (V → Fin (2*N+1)))).filter (fun c =>
      c.1.Connected ∧ J c.2 0 = 0 ∧
      (∀ v z, c.1.Adj v z → |J c.2 v - J c.2 z| = 1) ∧
      (∀ v, J c.2 v ∈ band))
    let records := hosts.image (fun c => (table c, Finset.univ.prod (fun v => w (J c.2 v))))
    records.sum (fun r => r.2)
  ∀ n : ℕ, (Finset.range (n+1)).sum (fun k => coeff band k * (mass (n-k) : ℤ)) =
    (w 0 : ℤ) * coeff remote n -
      (if n = 0 then 0 else (w 0 : ℤ)^2 * coeff remote (n-1))) := by
  classical
  intro L U w band remote coeff mass n
  have zI : (0:ℤ)∈band := by simp [band]
  have ec (I : Finset ℤ) (k : ℕ) : coeff I k=Animals.co I w k := by
    rfl
  have em (m : ℕ) : mass m=Physical.mass band w m := by
    dsimp only [mass, Physical.mass, Physical.hosts, Physical.valid, Physical.record, Physical.table,
      Physical.product, Physical.coord, K636.query, K636.decodeH, Foundation636.King633.legal,
      Foundation636.King633.offsetL]
    congr!
    rename_i c q
    change decide _ = Physical.table c q
    unfold Physical.table
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold K636.query Foundation636.King633.legal
    dsimp only [Physical.coord,K636.decodeH,Foundation636.King633.offsetL]
    congr!
  simp only [ec,em,Physical.mass_eq band zI w]
  have hi := Animals.origin_identity band zI w n
  dsimp only at hi
  have er : remote = band.filter (fun h => 1 < |h|) := by
    ext h; simp [remote]
  rw [er]
  split_ifs at hi ⊢ <;> exact hi
