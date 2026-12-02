import Mathlib
import PEqualNP.Defs
-- Adapted from def93d03fd0fbf3653608f395df9d35d97f5147f, lean/PEqualNP/Outside/L_pcx_615.lean.
-- Helpers moved to this namespace; private qualifiers removed; separator bridges added.
namespace PEqualNP.Outside.L_pcx_616_aux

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

lemma ite_congr_inst {α : Sort*} {p : Prop} (d₁ d₂ : Decidable p) (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  by_cases h : p <;> simp [h]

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

lemma diff_step_of_colF_ne {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma fwFold_le {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ) (u v : Fin n) :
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

lemma fwFold_tri {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ)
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

lemma walk_diff_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma diff_le_init_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma diff_le_dist_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma exists_take_filterMap {α β : Type*} (g : α → Option β) (u : List α) :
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

lemma sum_finRange_natAbs_le_length {n : ℕ} (L : List (Fin n × Bool)) :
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

lemma exists_minimal_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma exists_minimal_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma build_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma build_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma filterMap_seg_single {n k : ℕ} {port : Fin (k + 1) → Fin n}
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

lemma distD_le_walk_length {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

lemma distD_lt_n {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hconn : G.Connected) (a b : Fin n) :
    distD n G f a b < n := by
  obtain ⟨p⟩ := hconn a b
  let q := p.toPath
  have hnd : q.1.support.Nodup := q.2.support_nodup
  have hle := hnd.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
  have hd := distD_le_walk_length (f := f) q.1
  omega

lemma colF_mod3 {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (a b : ℤ)
    (h : a % 3 = b % 3) : colF f v a = colF f v b := by
  rw [colF_eq_iff]
  omega

lemma ok_iff_okType {n : ℕ} (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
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

def cap (n : ℕ) (s : Finset ℕ) : ℕ :=
  (insert (n+1) s).min' (Finset.insert_nonempty _ _)

theorem cap_spec (n : ℕ) (s : Finset ℕ) (x : ℤ)
    (small : ∀ b ∈ s, b ≤ n) :
    (cap n s ≤ n → x ≤ (cap n s : ℤ)) ↔ ∀ b ∈ s, x ≤ (b : ℤ) := by
  constructor
  · intro h b hb
    have e : cap n s ≤ b := Finset.min'_le _ _ (Finset.mem_insert_of_mem hb)
    exact le_trans (h (e.trans (small b hb))) (by exact_mod_cast e)
  · intro h hc
    have hm : cap n s ∈ insert (n+1) s := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with e | e
    · omega
    · exact h _ e

section
variable {V P : Type} [Fintype V] [Fintype P] [Nonempty P]
noncomputable def collected (cost : V → ℕ) (active : V → Bool) : Finset ℕ :=
  (Finset.univ.filter fun v => active v = true).image cost

theorem anchoredRaw (D : V → V → ℕ) (p : P → V)
    (active : V → Bool) (L U : V → ℕ)
    (triangle : ∀ a b c, D a c ≤ D a b + D b c)
    (h : P → ℤ) :
    ((∀ i j, h j - h i ≤ (D (p i) (p j) : ℤ)) ∧
      ∀ v, ∃ z : ℤ, (∀ i, h i - (D v (p i) : ℤ) ≤ z) ∧
        (∀ i, z ≤ h i + (D (p i) v : ℤ)) ∧
        (active v = true → -(L v : ℤ) ≤ z ∧ z ≤ (U v : ℤ))) ↔
    ((∀ i j, h j - h i ≤ (D (p i) (p j) : ℤ)) ∧ ∀ i,
      (∀ v, active v = true → h i ≤ ((U v + D v (p i) : ℕ) : ℤ)) ∧
      (∀ v, active v = true → -h i ≤ ((L v + D (p i) v : ℕ) : ℤ))) := by
  classical
  constructor
  · rintro ⟨hp,hv⟩
    refine ⟨hp, fun i => ⟨?_, ?_⟩⟩
    · intro v act
      obtain ⟨z,lo,_,hz⟩ := hv v
      have := lo i
      have := (hz act).2
      push_cast
      omega
    · intro v act
      obtain ⟨z,_,hi,hz⟩ := hv v
      have := hi i
      have := (hz act).1
      push_cast
      omega
  · rintro ⟨hp,ha⟩
    refine ⟨hp, fun v => ?_⟩
    let lo (i : P) := h i - (D v (p i) : ℤ)
    let hi (i : P) := h i + (D (p i) v : ℤ)
    let m := Finset.univ.sup' Finset.univ_nonempty lo
    have leM (i : P) : lo i ≤ m := Finset.le_sup' _ (Finset.mem_univ i)
    have mHi (i : P) : m ≤ hi i := by
      apply Finset.sup'_le
      intro j _
      have := hp i j
      have := triangle (p i) v (p j)
      dsimp [lo, hi]
      omega
    by_cases act : active v = true
    · have lower (i : P) : -(L v : ℤ) ≤ hi i := by
        have := (ha i).2 v act
        dsimp [hi]; omega
      have upper : m ≤ (U v : ℤ) := by
        apply Finset.sup'_le
        intro i _
        have := (ha i).1 v act
        dsimp [lo]; omega
      refine ⟨max m (-(L v : ℤ)), fun i => (leM i).trans (le_max_left _ _),
        fun i => max_le (mHi i) (lower i), fun _ => ⟨le_max_right _ _, max_le upper ?_⟩⟩
      omega
    · exact ⟨m, leM, mHi, fun hv => (act hv).elim⟩

theorem anchored (n : ℕ) (D : V → V → ℕ) (p : P → V)
    (active : V → Bool) (L U : V → ℕ)
    (small : ∀ a b, D a b < n)
    (triangle : ∀ a b c, D a c ≤ D a b + D b c)
    (ends : ∀ v, L v ≤ 1 ∧ U v ≤ 1) (h : P → ℤ) :
    ((∀ i j, h j - h i ≤ (D (p i) (p j) : ℤ)) ∧
      ∀ v, ∃ z : ℤ, (∀ i, h i - (D v (p i) : ℤ) ≤ z) ∧
        (∀ i, z ≤ h i + (D (p i) v : ℤ)) ∧
        (active v = true → -(L v : ℤ) ≤ z ∧ z ≤ (U v : ℤ))) ↔
    ((∀ i j, h j - h i ≤ (D (p i) (p j) : ℤ)) ∧
      ∀ i, (let u := cap n (collected (fun v => U v + D v (p i)) active)
            u ≤ n → h i ≤ (u : ℤ)) ∧
           (let l := cap n (collected (fun v => L v + D (p i) v) active)
            l ≤ n → -h i ≤ (l : ℤ))) := by
  classical
  have capAt (a : V → ℕ) (x : ℤ) (ha : ∀ v, a v ≤ n) :
      (cap n (collected a active) ≤ n → x ≤ (cap n (collected a active) : ℤ)) ↔
        ∀ v, active v = true → x ≤ (a v : ℤ) := by
    rw [cap_spec]
    · simp [collected]
    · simp only [collected, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro _ ⟨v, _, rfl⟩
      exact ha v
  have up (i : P) := capAt (fun v => U v + D v (p i)) (h i)
    (fun v => by have := (ends v).2; have := small v (p i); omega)
  have dn (i : P) := capAt (fun v => L v + D (p i) v) (-h i)
    (fun v => by have := (ends v).1; have := small (p i) v; omega)
  constructor
  · rintro ⟨hp,hv⟩
    refine ⟨hp, fun i => ⟨(up i).2 ?_, (dn i).2 ?_⟩⟩
    · intro v act
      obtain ⟨z,lo,_,hz⟩ := hv v
      have := lo i
      have := (hz act).2
      push_cast
      omega
    · intro v act
      obtain ⟨z,_,hi,hz⟩ := hv v
      have := hi i
      have := (hz act).1
      push_cast
      omega
  · rintro ⟨hp,ha⟩
    refine ⟨hp, fun v => ?_⟩
    let lo (i : P) := h i - (D v (p i) : ℤ)
    let hi (i : P) := h i + (D (p i) v : ℤ)
    let m := Finset.univ.sup' Finset.univ_nonempty lo
    have leM (i : P) : lo i ≤ m := Finset.le_sup' _ (Finset.mem_univ i)
    have mHi (i : P) : m ≤ hi i := by
      apply Finset.sup'_le
      intro j _
      have := hp i j
      have := triangle (p i) v (p j)
      dsimp [lo, hi]
      omega
    by_cases act : active v = true
    · have lower (i : P) : -(L v : ℤ) ≤ hi i := by
        have := (dn i).1 (ha i).2 v act
        dsimp [hi]; omega
      have upper : m ≤ (U v : ℤ) := by
        apply Finset.sup'_le
        intro i _
        have := (up i).1 (ha i).1 v act
        dsimp [lo]; omega
      refine ⟨max m (-(L v : ℤ)), fun i => (leM i).trans (le_max_left _ _),
        fun i => max_le (mHi i) (lower i), fun _ => ⟨le_max_right _ _, max_le upper ?_⟩⟩
      omega
    · exact ⟨m, leM, mHi, fun hv => (act hv).elim⟩

end
theorem closedFold {n : ℕ} (x : Fin n → ℤ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (hx : ∀ a b, x b - x a ≤ (initD n G f a b : ℤ)) :
    ∀ a b, x b - x a ≤ (distD n G f a b : ℤ) := by
  have H (l : List (Fin n)) (D : Fin n → Fin n → ℕ)
      (h : ∀ a b, x b - x a ≤ (D a b : ℤ)) : ∀ a b, x b - x a ≤ ((l.foldl fwStep D a b : ℕ) : ℤ) := by
    induction l generalizing D with
    | nil => exact h
    | cons i l ih =>
      apply ih
      intro a b
      have := h a b
      have := h a i
      have := h i b
      simp only [fwStep, Nat.cast_min, Nat.cast_add]
      omega
  exact H _ _ hx

theorem pathSmall {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {a b} (h : G.Reachable a b) : distD n G f a b < n := by
  obtain ⟨p⟩ := h
  let q := p.toPath
  have hn := q.2.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hn
  have := distD_le_walk_length (f := f) q.1
  omega

theorem unreachablePos {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {a b} (h : ¬G.Reachable a b) : distD n G f a b ≠ 0 := by
  classical
  let x (v : Fin n) : ℤ := if G.Reachable a v then 0 else 1
  have hx : ∀ i j, x j - x i ≤ (initD n G f i j : ℤ) := by
    intro i j
    by_cases he : i = j
    · subst j; simp
    by_cases adj : G.Adj i j
    · have eqr : G.Reachable a i ↔ G.Reachable a j :=
        ⟨fun r => r.trans adj.reachable, fun r => r.trans adj.symm.reachable⟩
      simp [x, eqr]
    · simp only [initD, he, adj, ↓reduceIte, x]
      split_ifs <;> omega
  have hh := closedFold x G f hx a b
  simp [x,h,SimpleGraph.Reachable.refl] at hh
  omega

theorem localDiff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {a b} (ab : G.Reachable a b) : x b - x a ≤ (distD n G f a b : ℤ) := by
  classical
  have bd {i j} (r : G.Reachable i j) : x j - x i ≤ (n : ℤ) := by
    obtain ⟨p⟩ := r
    let q := p.toPath
    have hn := q.2.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hn
    have := walk_diff_le hx q.1
    omega
  let y (v) := if G.Reachable a v then x v else x a
  have hy : ∀ i j, y j - y i ≤ (initD n G f i j : ℤ) := by
    intro i j
    by_cases eq : i = j
    · subst j; simp
    by_cases adj : G.Adj i j
    · have eqr : G.Reachable a i ↔ G.Reachable a j :=
        ⟨fun r => r.trans adj.reachable, fun r => r.trans adj.symm.reachable⟩
      by_cases r : G.Reachable a j
      · simpa [y,eqr,r] using hx i j adj
      · simp [y,eqr,r]
    · simp only [initD,eq,adj,↓reduceIte,y]
      split_ifs with hj hi hi
      · have := bd (hi.symm.trans hj); omega
      · have := bd hj; omega
      · have := bd hi.symm; omega
      · omega
  simpa [y, ab, SimpleGraph.Reachable.refl] using closedFold y G f hy a b

theorem offsetBound {r} (w : List (Fin r × Bool)) {t} (ht : t ≤ w.length) (v : Fin r) :
    -(t : ℤ) ≤ offsetL r w t v ∧ offsetL r w t v ≤ (t : ℤ) := by
  induction t with
  | zero => simp [offsetL]
  | succ t ih =>
    have := ih (by omega)
    rw [offsetL_succ w (by omega)]
    split_ifs <;> omega

noncomputable def wide {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (B : ℕ) (a b : Fin n) : ℕ := by
  classical
  exact if G.Reachable a b then distD n G f a b else B

theorem wideTri {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → Fin 3)
    (B : ℕ) (hn : n ≤ B) (a z b : Fin n) :
    wide G f B a b ≤ wide G f B a z + wide G f B z b := by
  classical
  have tr := distD_tri G f a z b
  dsimp [wide]
  split_ifs with ab az zb zb az zb zb
  all_goals first | omega | exact False.elim (ab (az.trans zb)) |
    (have := pathSmall (f := f) ab; omega)

theorem main_proof (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (port : Fin (k + 1) → Fin n) (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
    (B : ℕ) (hBn : n < B) (hinj : Function.Injective port)
    (hbase0 : ∀ v, base v (f v) = true) (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    (w : List (Fin (k + 1) × Bool)) (budget : ℕ) (hBw : 2*(n*w.length+budget) ≤ B) :
    let d := wide G f B
    let frozen := fun v => ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0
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
    (∃ u : List (Fin n × Bool), u.length ≤ n * w.length + budget ∧
      u.filterMap (projPort port) = w ∧
      ∀ t ≤ u.length,
        let c := fun v => colF f v (offsetL n u t v)
        (∀ v, base v (c v) = true) ∧ ∀ v z, G.Adj v z → c v ≠ c z) ↔
      fit := by
  intro d frozen ok h lo hi y fit cost
  have dz (a b) : d a b = 0 ↔ distD n G f a b = 0 := by
    classical
    by_cases r : G.Reachable a b
    · simp [d,wide,r]
    · simp [d,wide,r,unreachablePos (f := f) r,show B ≠ 0 by omega]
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
      by
        intro t ht a b
        classical
        by_cases r : G.Reachable a b
        · simpa [d,wide,r] using localDiff (hu_adj t ht) r
        · have := offsetBound u ht a
          have := offsetBound u ht b
          simp only [d,wide,r,↓reduceIte]
          omega
    have hu_frozen : ∀ v, frozen v → ∀ t ≤ u.length, offsetL n u t v = 0 := by
      intro v ⟨z, hzv, h1, h2⟩ t ht
      have hdvz := (dz _ _).2 h1
      have hdzv := (dz _ _).2 h2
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
    exact hfit
  · intro hfit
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
        have h0 : d (port i) (port i) = 0 := (dz _ _).2 (distD_self G f _)
        change h t i - (d (port i) (port i) : ℤ) ≤ lo t (port i) at h1
        omega
    have hhi_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), hi t (port i) = h t i := by
      intro t ht i
      apply le_antisymm
      · have h1 := Finset.inf'_le (fun j => h t j + (d (port j) (port i) : ℤ)) (Finset.mem_univ i)
        have h0 : d (port i) (port i) = 0 := (dz _ _).2 (distD_self G f _)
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
        have htri : d a (port i) ≤ d a b + d b (port i) := wideTri G f B (by omega) a b (port i)
        omega
      omega
    have hhi_diff : ∀ t a b, hi t b - hi t a ≤ (d a b : ℤ) := by
      intro t a b
      have hle : hi t b - (d a b : ℤ) ≤ hi t a := by
        apply Finset.le_inf'; intro i _
        have h1 : hi t b ≤ h t i + (d (port i) b : ℤ) :=
          Finset.inf'_le (fun j => h t j + (d (port j) b : ℤ)) (Finset.mem_univ i)
        have htri : d (port i) b ≤ d (port i) a + d a b := wideTri G f B (by omega) (port i) a b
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
      intro t a b hab
      have h1 := hy_diff t a b
      have h2 : d a b ≤ initD n G f a b := by simpa [d,wide,hab.reachable] using distD_le_init G f a b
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
          u.length ≤ n*T ∧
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
            seg.length ≤ n ∧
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
            refine ⟨seg, by rw [hslen]; simpa using (Finset.card_le_univ R), ?_, ?_, hsval⟩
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
            refine ⟨seg, by rw [hslen]; simpa using (Finset.card_le_univ R), ?_, ?_, hsval⟩
            · have hfm := filterMap_seg_single hinj seg hsf hsnd (fun i => by rw [hsmem, hR_ports])
              rw [hfm]
              congr 1
              exact Prod.ext rfl hdir.symm
            · intro v; rw [hsoff v, hy_step v]; split_ifs <;> omega
        obtain ⟨seg, hslen, hsfm, hsoff, hsval⟩ := hseg_exists
        refine ⟨u₁ ++ seg, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, Nat.mul_succ]; omega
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

section
variable {V : Type} [Fintype V] {k n : ℕ}
noncomputable def anchorTable (D : V → V → ℕ) (p : Fin k → V)
    (small : ∀ a b, D a b < n) (active : V → Bool) (L U : V → ℕ) :
    Fin (k+1) → Fin (k+1) → Fin (n+2) := by
  have mk (s : Finset ℕ) : cap n s < n+2 := by
    have e : cap n s ≤ n+1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    omega
  exact Fin.cases
    (Fin.cases 0 (fun i => ⟨_, mk (collected (fun v => U v + D v (p i)) active)⟩))
    (fun i => Fin.cases ⟨_, mk (collected (fun v => L v + D (p i) v) active)⟩
      (fun j => ⟨D (p i) (p j), by have := small (p i) (p j); omega⟩))

theorem tableFit [Nonempty (Fin k)] (D : V → V → ℕ) (p : Fin k → V)
    (small : ∀ a b, D a b < n) (triangle : ∀ a b c, D a c ≤ D a b + D b c)
    (active : V → Bool) (L U : V → ℕ) (ends : ∀ v, L v ≤ 1 ∧ U v ≤ 1)
    (h : Fin k → ℤ) :
    ((∀ i j, h j - h i ≤ (D (p i) (p j) : ℤ)) ∧
      ∀ v, ∃ z : ℤ, (∀ i, h i - (D v (p i) : ℤ) ≤ z) ∧
        (∀ i, z ≤ h i + (D (p i) v : ℤ)) ∧
        (active v = true → -(L v : ℤ) ≤ z ∧ z ≤ (U v : ℤ))) ↔
     (let d := anchorTable D p small active L U
      let a := Fin.cases (motive := fun _ => ℤ) 0 h
      ∀ i j, (d i j).val ≤ n → a j - a i ≤ ((d i j).val : ℤ)) := by
  rw [anchored n D p active L U small triangle ends h]
  dsimp only
  constructor
  · rintro ⟨hp, ha⟩ i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [anchorTable]
      · simpa [anchorTable] using (ha j).1
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [anchorTable] using (ha i).2
      · intro _
        exact hp i j
  · intro H
    refine ⟨fun i j => H i.succ j.succ (Nat.le_of_lt (small _ _)), fun i => ⟨?_, ?_⟩⟩
    · simpa [anchorTable] using H 0 i.succ
    · simpa [anchorTable] using H i.succ 0
end

noncomputable def connCap {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) (active : Fin n → Bool) (cost : Fin n → ℕ) : Fin (n+2) := by
  classical
  let s := collected cost (fun v => active v && decide (G.Reachable v a))
  refine ⟨cap n s, ?_⟩
  have := Finset.min'_le (insert (n+1) s) (n+1) (Finset.mem_insert_self _ _)
  change (insert (n+1) s).min' _ < n+2
  omega

theorem connCap_spec {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n) (active : Fin n → Bool) (cost : Fin n → ℕ) (x : ℤ)
    (small : ∀ v, G.Reachable v a → cost v ≤ n) :
    ((connCap G a active cost).val ≤ n → x ≤ ((connCap G a active cost).val : ℤ)) ↔
      ∀ v, active v = true → G.Reachable v a → x ≤ (cost v : ℤ) := by
  classical
  unfold connCap
  dsimp only
  rw [cap_spec]
  · simp [collected]; grind
  · simp only [collected,Finset.mem_image, Finset.mem_filter, Finset.mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq]
    rintro _ ⟨v,⟨_,r⟩,rfl⟩
    exact small _ r

noncomputable def portTable {n k} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (p : Fin k → Fin n) (act : Fin n → Bool) (L U : Fin n → ℕ) :
    Fin (k+1) → Fin (k+1) → Fin (n+2) := by
  classical
  exact Fin.cases
    (Fin.cases 0 (fun j => connCap G (p j) act (fun v => U v + distD n G f v (p j))))
    (fun i => Fin.cases (connCap G (p i) act (fun v => L v + distD n G f (p i) v))
      (fun j => if r : G.Reachable (p i) (p j) then ⟨distD n G f (p i) (p j), by have := pathSmall (f := f) r; omega⟩ else ⟨n+1, by omega⟩))

theorem wideTableFit {n k} [Nonempty (Fin k)] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (p : Fin k → Fin n) (B : ℕ) (hn : n < B)
    (act : Fin n → Bool) (L U : Fin n → ℕ) (ends : ∀ v, L v ≤ 1 ∧ U v ≤ 1)
    (h : Fin k → ℤ) (hb : ∀ i, -(B : ℤ) ≤ h i ∧ h i ≤ (B : ℤ))
    (hd : ∀ i j, h j - h i ≤ (B : ℤ)) :
    (let D := wide G f B
     (∀ i j, h j - h i ≤ (D (p i) (p j) : ℤ)) ∧
       ∀ v, ∃ z : ℤ, (∀ i, h i - (D v (p i) : ℤ) ≤ z) ∧
        (∀ i, z ≤ h i + (D (p i) v : ℤ)) ∧ (act v = true → -(L v : ℤ) ≤ z ∧ z ≤ (U v : ℤ))) ↔
     (let d := portTable G f p act L U
      let a := Fin.cases (motive := fun _ => ℤ) 0 h
      ∀ i j, (d i j).val ≤ n → a j - a i ≤ ((d i j).val : ℤ)) := by
  classical
  dsimp only
  rw [anchoredRaw (wide G f B) p act L U (wideTri G f B (by omega)) h]
  have up i := connCap_spec G (p i) act (fun v => U v + distD n G f v (p i)) (h i)
    (fun v r => by have := pathSmall (f := f) r; have := (ends v).2; omega)
  have dn i := connCap_spec G (p i) act (fun v => L v + distD n G f (p i) v) (-h i)
    (fun v r => by have := pathSmall (f := f) r.symm; have := (ends v).1; omega)
  constructor
  · rintro ⟨hp,ha⟩ i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [portTable]
      · simpa [portTable] using (up j).2 (fun v av r => by simpa [wide,r] using (ha j).1 v av)
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [portTable] using (dn i).2 (fun v av r => by simpa [wide,r.symm] using (ha i).2 v av)
      · by_cases r : G.Reachable (p i) (p j)
        · simpa [portTable,r,wide] using (fun (_ : distD n G f (p i) (p j) ≤ n) => hp i j)
        · simp [portTable,r]
  · intro H
    constructor
    · intro i j
      by_cases r : G.Reachable (p i) (p j)
      · have s := pathSmall (f := f) r
        simpa [portTable,r,wide] using H i.succ j.succ (by simpa [portTable,r] using s.le)
      · simpa [wide,r] using hd i j
    · intro i
      constructor
      · intro v av
        by_cases r : G.Reachable v (p i)
        · simpa [wide,r] using (up i).1 (by simpa [portTable] using H 0 i.succ) v av r
        · have := hb i
          simp [wide,r]; omega
      · intro v av
        by_cases r : G.Reachable (p i) v
        · simpa [wide,r] using (dn i).1 (by simpa [portTable] using H i.succ 0) v av r.symm
        · have := hb i
          simp [wide,r]; omega
theorem allTable (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin (k+1) → Fin n) (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
    (hinj : Function.Injective p) (hb : ∀ v, base v (f v) = true)
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) :
    ∃ d : Fin (k+2) → Fin (k+2) → Fin (n+2), ∀ (w : List (Fin (k+1) × Bool)) (budget : ℕ),
      (∃ u : List (Fin n × Bool), u.length ≤ n*w.length + budget ∧ u.filterMap (projPort p) = w ∧
        ∀ t ≤ u.length, (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
          ∀ v z, G.Adj v z → colF f v (offsetL n u t v) ≠ colF f z (offsetL n u t z)) ↔
      ∀ t ≤ w.length, ∀ i j, (d i j).val ≤ n →
        (Fin.cases (motive := fun _ => ℤ) 0 (offsetL (k+1) w t) j) -
          (Fin.cases (motive := fun _ => ℤ) 0 (offsetL (k+1) w t) i) ≤ ((d i j).val : ℤ) := by
  classical
  let D := distD n G f
  let fr := fun v => ∃ z, z ≠ v ∧ D v z = 0 ∧ D z v = 0
  let ok := fun v (a : ℤ) => (fr v → a = 0) ∧
      ∀ j : ℤ, min 0 a ≤ j → j ≤ max 0 a → base v (colF f v j) = true
  let tp (v : Fin n) : Fin 4 := if fr v then 0
      else if base v (colF f v 1) = true ∧ base v (colF f v (-1)) = true then 3
      else if base v (colF f v 1) = true then 1 else if base v (colF f v (-1)) = true then 2 else 0
  let act := fun v => decide (tp v ≠ 3)
  let L := fun v => if tp v = 2 then 1 else 0
  let U := fun v => if tp v = 1 then 1 else 0
  have ends : ∀ v, L v ≤ 1 ∧ U v ≤ 1 := by intro v; simp [L,U]; split_ifs <;> omega
  have convertOK (v) (a : ℤ) : ok v a ↔ (act v = true → -(L v : ℤ) ≤ a ∧ a ≤ (U v : ℤ)) := by
    have H := ok_iff_okType f base hb fr v a
    change ok v a ↔ (match (tp v).val with | 0 => a = 0 | 1 => 0 ≤ a ∧ a ≤ 1 | 2 => -1 ≤ a ∧ a ≤ 0 | _ => True) at H
    rw [H]
    dsimp only [act,L,U]
    generalize tp v = j
    fin_cases j <;> simp <;> omega
  refine ⟨portTable G f p act L U, fun w budget => ?_⟩
  let B := n + 1 + 2*(n*w.length+budget+w.length)
  have hn : n < B := by dsimp [B]; omega
  refine Iff.trans (main_proof n k G p f base B hn hinj hb hf w budget (by dsimp [B]; omega)) ?_
  dsimp only
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  have hbds (i : Fin (k+1)) := offsetBound w ht i
  rw [← wideTableFit G f p B hn act L U ends (offsetL (k+1) w t)
    (fun i => by have := hbds i; dsimp [B]; omega)
    (fun i j => by have := hbds i; have := hbds j; dsimp [B]; omega)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  apply exists_congr
  intro z
  simp only [Finset.sup'_le_iff, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
  exact and_congr_right (fun _ => and_congr_right (fun _ => convertOK v z))




lemma legal_invariants {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) (u : List (Fin n × Bool))
    (huval : ∀ t ≤ u.length,
      (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
      ∀ a b, G.Adj a b → colF f a (offsetL n u t a) ≠ colF f b (offsetL n u t b)) :
    ∀ t ≤ u.length,
      (∀ a b, G.Adj a b → offsetL n u t b - offsetL n u t a ≤ (initD n G f a b : ℤ)) ∧
      (∀ v, (∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) → offsetL n u t v = 0) ∧
      ∀ v j, min 0 (offsetL n u t v) ≤ j → j ≤ max 0 (offsetL n u t v) →
        base v (colF f v j) = true := by
  classical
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
  have hu_frozen : ∀ v, (∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
      ∀ t ≤ u.length, offsetL n u t v = 0 := by
    intro v ⟨z, hzv, hvz, hzv'⟩ t ht
    have rvz : G.Reachable v z := by
      by_contra h
      exact unreachablePos h hvz
    have hdist : ∀ s ≤ u.length, offsetL n u s z = offsetL n u s v := by
      intro s hs
      have h1 := localDiff (hu_adj s hs) rvz
      have h2 := localDiff (hu_adj s hs) rvz.symm
      rw [hvz] at h1
      rw [hzv'] at h2
      omega
    induction t with
    | zero => exact offsetL_zero n u v
    | succ t ih =>
      have h0 := ih (by omega)
      have h1 := hdist t (by omega)
      have h2 := hdist (t+1) ht
      have hsv := offsetL_succ u (by omega : t < u.length) v
      have hsz := offsetL_succ u (by omega : t < u.length) z
      by_cases htv : (u[t]).1 = v
      · have htz : (u[t]).1 ≠ z := by rw [htv]; exact hzv.symm
        simp only [htv, htz, ↓reduceIte] at hsv hsz
        split_ifs at hsv <;> omega
      · simp only [htv, ↓reduceIte, add_zero] at hsv
        omega
  intro t ht
  refine ⟨hu_adj t ht, fun v h => hu_frozen v h t ht, ?_⟩
  intro v j hj1 hj2
  obtain ⟨s, hst, hsval⟩ := offsetL_ivt u v t ht j hj1 hj2
  rw [← hsval]
  exact (huval s (by omega)).1 v

lemma runTable (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin (k+1) → Fin n) (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
    (hinj : Function.Injective p) (hb : ∀ v, base v (f v) = true)
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) :
    ∃ d : Fin (k+2) → Fin (k+2) → Fin (n+2), ∀ w : List (Fin (k+1) × Bool),
      (∃ u : List (Fin n × Bool), u.filterMap (projPort p) = w ∧
        ∀ t ≤ u.length, (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
          ∀ v z, G.Adj v z → colF f v (offsetL n u t v) ≠ colF f z (offsetL n u t z)) ↔
      ∀ t ≤ w.length, ∀ i j, (d i j).val ≤ n →
        (Fin.cases (motive := fun _ => ℤ) 0 (offsetL (k+1) w t) j) -
          (Fin.cases (motive := fun _ => ℤ) 0 (offsetL (k+1) w t) i) ≤ ((d i j).val : ℤ) := by
  obtain ⟨d, hd⟩ := allTable n k G p f base hinj hb hf
  refine ⟨d, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hp, hu⟩
    exact (hd w u.length).1 ⟨u, by omega, hp, hu⟩
  · intro h
    obtain ⟨u, _, hp, hu⟩ := (hd w 0).2 h
    exact ⟨u, hp, hu⟩

lemma prefix_projection {α β : Type*} (g : α → Option β) (u : List α) (t : ℕ)
    (ht : t ≤ (u.filterMap g).length) :
    ∃ q ≤ u.length, (u.take q).filterMap g = (u.filterMap g).take t := by
  obtain ⟨τ, _, hm, hl, hp⟩ := exists_take_filterMap g u
  have mono : ∀ a b, a ≤ b → b ≤ (u.filterMap g).length → τ a ≤ τ b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst a
      exact le_rfl
    | succ b ih =>
      by_cases h : a = b+1
      · subst a; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hm b (by omega))
  exact ⟨τ t, (mono t _ ht le_rfl).trans hl, hp t ht⟩

lemma projected_count {n k : ℕ} {p : Fin (k+1) → Fin n}
    (hinj : Function.Injective p) (u : List (Fin n × Bool)) (i : Fin (k+1)) :
    ((u.filterMap (projPort p)).filter (fun e => e.1 == i)).length =
      (u.filter (fun e => e.1 == p i)).length := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    cases hp : projPort p e with
    | none =>
      have hn : e.1 ≠ p i := fun h => ((projPort_eq_none_iff hinj e).1 hp i) h.symm
      simp [List.filterMap_cons_none hp, hn, ih]
    | some z =>
      obtain ⟨hfst, _⟩ := (projPort_eq_some_iff hinj e z).1 hp
      have hi : (z.1 == i) = (e.1 == p i) := by
        by_cases h : z.1 = i
        · simp [h, hfst]
        · have h' : e.1 ≠ p i := by rw [hfst]; exact fun he => h (hinj he)
          simp [h, h']
      simp only [List.filterMap_cons_some hp, List.filter_cons]
      rw [hi]
      split <;> simp_all

lemma finite_word_count {k : ℕ} (w : List (Fin k × Bool)) :
    ∑ i : Fin k, (w.filter (fun e => e.1 == i)).length = w.length := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have hc (i : Fin k) :
        ((e :: w).filter (fun z => z.1 == i)).length =
          (w.filter (fun z => z.1 == i)).length + (if i = e.1 then 1 else 0) := by
      by_cases h : i = e.1
      · subst i; simp
      · have h' : e.1 ≠ i := Ne.symm h
        simp [h, h']
    simp_rw [hc]
    rw [Finset.sum_add_distrib, ih]
    simp

lemma projection_length_bound {n k N : ℕ} {p : Fin (k+1) → Fin n}
    (hinj : Function.Injective p) (u : List (Fin n × Bool))
    (hb : ∀ v, (u.filter (fun e => e.1 == v)).length ≤ N) :
    (u.filterMap (projPort p)).length ≤ (k+1)*N := by
  rw [← finite_word_count]
  calc
    _ ≤ ∑ _i : Fin (k+1), N := by
      apply Finset.sum_le_sum
      intro i _
      rw [projected_count hinj]
      exact hb (p i)
    _ = _ := by simp




def scalarClip (L U s z : ℤ) : ℤ := max L (min U (z - s))

theorem scalarClip_monotone (L U s : ℤ) : Monotone (scalarClip L U s) := by
  intro a c hac
  simp only [scalarClip, max_def, min_def]
  split_ifs <;> omega


theorem scalarClip_nonexpansive (L U s : ℤ) :
    ∀ a c D : ℤ, 0 ≤ D → c - a ≤ D →
      scalarClip L U s c - scalarClip L U s a ≤ D := by
  intro a c D hD hac
  simp only [scalarClip, max_def, min_def]
  split_ifs <;> omega

theorem scalarClip_properties (B L U s : ℤ)
    (hL : -B ≤ L) (hL0 : L ≤ 0) (hU0 : 0 ≤ U) (hU : U ≤ B)
    (hs : (0 ≤ s ∧ L = 0) ∨ (s ≤ 0 ∧ U = 0) ∨ s = 0) :
    scalarClip L U s 0 = 0 ∧
      Monotone (scalarClip L U s) ∧
      (∀ a c D : ℤ, 0 ≤ D → c - a ≤ D →
        scalarClip L U s c - scalarClip L U s a ≤ D) ∧
      (∀ z : ℤ, min 0 z ≤ scalarClip L U s z ∧
        scalarClip L U s z ≤ max 0 z) ∧
      (∀ z : ℤ, |scalarClip L U s z| ≤ B) := by
  refine ⟨?_, scalarClip_monotone L U s,
    scalarClip_nonexpansive L U s, ?_, ?_⟩
  · rcases hs with ⟨hs, hLzero⟩ | ⟨hs, hUzero⟩ | hs
    all_goals
      simp only [scalarClip, max_def, min_def]
      split_ifs <;> omega
  · intro z
    rcases hs with ⟨hs, hLzero⟩ | ⟨hs, hUzero⟩ | hs
    all_goals
      simp only [scalarClip, max_def, min_def]
      split_ifs <;> omega
  · intro z
    apply abs_le.mpr
    simp only [scalarClip, max_def, min_def]
    split_ifs <;> omega


theorem scalar_clipping_bridge (b d xi xj : ℤ)
    (hd : 0 ≤ d) (hdb : d ≤ b) (hgap : d < xj - xi) :
    ∃ g : ℤ → ℤ,
      g 0 = 0 ∧ Monotone g ∧
      (∀ a c D : ℤ, 0 ≤ D → c - a ≤ D → g c - g a ≤ D) ∧
      (∀ z : ℤ, min 0 z ≤ g z ∧ g z ≤ max 0 z) ∧
      (∀ z : ℤ, |g z| ≤ b + 1) ∧ d < g xj - g xi := by
  by_cases hi : 0 ≤ xi
  · refine ⟨scalarClip 0 (b + 1) xi, ?_⟩
    obtain ⟨h0, hm, hn, hr, hb⟩ :=
      scalarClip_properties (b + 1) 0 (b + 1) xi
        (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨hi, rfl⟩)
    refine ⟨h0, hm, hn, hr, hb, ?_⟩
    simp only [scalarClip, max_def, min_def]
    split_ifs <;> omega
  · by_cases hj : xj ≤ 0
    · refine ⟨scalarClip (-(b + 1)) 0 xj, ?_⟩
      obtain ⟨h0, hm, hn, hr, hb⟩ :=
        scalarClip_properties (b + 1) (-(b + 1)) 0 xj
          (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inl ⟨hj, rfl⟩))
      refine ⟨h0, hm, hn, hr, hb, ?_⟩
      simp only [scalarClip, max_def, min_def]
      split_ifs <;> omega
    · let L : ℤ := max xi (-(b + 1))
      have hLlo : -(b + 1) ≤ L := le_max_right _ _
      have hLhi : xi ≤ L := le_max_left _ _
      have hL0 : L ≤ 0 := by
        simp only [L, max_def]
        split_ifs <;> omega
      have hLcases : L = xi ∨ L = -(b + 1) := by
        simp only [L, max_def]
        split_ifs <;> omega
      refine ⟨scalarClip L (L + (b + 1)) 0, ?_⟩
      obtain ⟨h0, hm, hn, hr, hb⟩ :=
        scalarClip_properties (b + 1) L (L + (b + 1)) 0
          hLlo hL0 (by omega) (by omega) (Or.inr (Or.inr rfl))
      refine ⟨h0, hm, hn, hr, hb, ?_⟩
      rcases hLcases with hLcases | hLcases
      all_goals
        simp only [scalarClip, max_def, min_def]
        split_ifs <;> omega



private lemma endpoint_signed_count {n : ℕ} (u : List (Fin n × Bool))
    (v : Fin n) (s : Bool)
    (hs : ∀ e ∈ u, e.1 = v → e.2 = s) :
    offsetL n u u.length v =
      if s then ((u.filter (fun e => e.1 == v)).length : ℤ)
      else -((u.filter (fun e => e.1 == v)).length : ℤ) := by
  revert hs
  induction u with
  | nil => intro hs; simp [offsetL]
  | cons e u ih =>
    intro hs
    have hi := ih (fun a ha => hs a (List.mem_cons_of_mem e ha))
    have ho : offsetL n (e :: u) (e :: u).length v =
        (if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0) +
          offsetL n u u.length v := by
      simp [offsetL]
    rw [ho, hi]
    by_cases hv : e.1 = v
    · have he := hs e (by simp) hv
      cases s <;> simp [List.filter_cons, hv, he] <;> omega
    · simp [List.filter_cons, hv]

private lemma endpoint_filter_bound {n : ℕ} (u : List (Fin n × Bool))
    (v : Fin n) (s : Bool) (N : ℕ)
    (hs : ∀ e ∈ u, e.1 = v → e.2 = s)
    (hb : |offsetL n u u.length v| ≤ (N : ℤ)) :
    (u.filter (fun e => e.1 == v)).length ≤ N := by
  rw [endpoint_signed_count u v s hs] at hb
  cases s <;> simp [abs_of_nonneg (Int.natCast_nonneg _)] at hb <;> exact_mod_cast hb

private lemma endpoint_sum_filters {n : ℕ} (u : List (Fin n × Bool)) :
    ∑ v : Fin n, (u.filter (fun e => e.1 == v)).length = u.length := by
  classical
  induction u with
  | nil => simp
  | cons e u ih =>
    have h : ∀ v : Fin n,
        ((e :: u).filter (fun a => a.1 == v)).length =
          (if e.1 = v then 1 else 0) +
            (u.filter (fun a => a.1 == v)).length := by
      intro v
      by_cases hv : e.1 = v <;> simp [List.filter_cons, hv, Nat.add_comm]
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih]
    simp [Nat.add_comm]

private lemma endpoint_clip_diff {a b c q : ℤ} (hc : 0 ≤ c) (hab : b - a ≤ c) :
    min q b - min q a ≤ c ∧ max q b - max q a ≤ c := by
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> omega

private lemma endpoint_append {n : ℕ} {G : SimpleGraph (Fin n)}
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (u s : List (Fin n × Bool)) (x : Fin n → ℤ)
    (hu : ∀ t ≤ u.length,
      (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
      ∀ a b, G.Adj a b →
        colF f a (offsetL n u t a) ≠ colF f b (offsetL n u t b))
    (hx : ∀ v, offsetL n u u.length v = x v)
    (hs : ∀ t ≤ s.length,
      (∀ v, base v (colF f v (x v + offsetL n s t v)) = true) ∧
      ∀ a b, G.Adj a b →
        colF f a (x a + offsetL n s t a) ≠
          colF f b (x b + offsetL n s t b)) :
    ∀ t ≤ (u ++ s).length,
      (∀ v, base v (colF f v (offsetL n (u ++ s) t v)) = true) ∧
      ∀ a b, G.Adj a b →
        colF f a (offsetL n (u ++ s) t a) ≠
          colF f b (offsetL n (u ++ s) t b) := by
  intro t ht
  by_cases h : t ≤ u.length
  · simpa only [offsetL_append_left u s h] using hu t h
  · have heq : t = u.length + (t - u.length) := by omega
    rw [heq]
    simp_rw [offsetL_append_right, hx]
    exact hs (t - u.length) (by simp only [List.length_append] at ht; omega)

private lemma endpoint_realize_layers {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ a b, G.Adj a b → f a ≠ f b) :
    ∀ (N : ℕ) (y : Fin n → ℤ),
      (∀ a b, G.Adj a b → y b - y a ≤ (initD n G f a b : ℤ)) →
      (∀ v, (∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
        y v = 0) →
      (∀ v j, min 0 (y v) ≤ j → j ≤ max 0 (y v) →
        base v (colF f v j) = true) →
      (∀ v, |y v| ≤ (N : ℤ)) →
      ∃ u : List (Fin n × Bool),
        (∀ v, offsetL n u u.length v = y v) ∧
        (∀ e ∈ u, e.2 = decide (0 < y e.1)) ∧
        (∀ t ≤ u.length,
          (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
          ∀ a b, G.Adj a b →
            colF f a (offsetL n u t a) ≠ colF f b (offsetL n u t b)) := by
  classical
  intro N
  induction N with
  | zero =>
    intro y hy hfreeze hbase hbound
    have hy0 : ∀ v, y v = 0 := by
      intro v
      have := hbound v
      have := neg_abs_le (y v)
      have := le_abs_self (y v)
      norm_num at *
      omega
    refine ⟨[], ?_, by simp, ?_⟩
    · intro v; simp [offsetL, hy0 v]
    · intro t ht
      have ht0 : t = 0 := by simpa using ht
      subst t
      simp only [offsetL_zero]
      refine ⟨fun v => hbase v 0 (by simp [hy0 v]) (by simp [hy0 v]), ?_⟩
      simpa only [colF_zero] using hf
  | succ N ih =>
    intro y hy hfreeze hbase hbound
    let x : Fin n → ℤ := fun v => max (-(N : ℤ)) (min (N : ℤ) (y v))
    let z : Fin n → ℤ := fun v => max (-(N : ℤ)) (y v)
    let R : Finset (Fin n) := Finset.univ.filter (fun v => (N : ℤ) < y v)
    let D : Finset (Fin n) := Finset.univ.filter (fun v => y v < -(N : ℤ))
    have hR : ∀ v, v ∈ R ↔ (N : ℤ) < y v := by simp [R]
    have hD : ∀ v, v ∈ D ↔ y v < -(N : ℤ) := by simp [D]
    have hxb : ∀ v, min 0 (y v) ≤ x v ∧ x v ≤ max 0 (y v) := by
      intro v
      dsimp [x]
      simp only [min_def, max_def]
      split_ifs <;> omega
    have hzb : ∀ v, min 0 (y v) ≤ z v ∧ z v ≤ max 0 (y v) := by
      intro v
      dsimp [z]
      simp only [min_def, max_def]
      split_ifs <;> omega
    have hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ) := by
      intro a b hab
      exact (endpoint_clip_diff (Int.natCast_nonneg _) ((endpoint_clip_diff
        (Int.natCast_nonneg _) (hy a b hab)).1)).2
    have hz : ∀ a b, G.Adj a b → z b - z a ≤ (initD n G f a b : ℤ) := by
      intro a b hab
      exact (endpoint_clip_diff (Int.natCast_nonneg _) (hy a b hab)).2
    have hxf : ∀ v, (∃ w, w ≠ v ∧ distD n G f v w = 0 ∧
        distD n G f w v = 0) → x v = 0 := by
      intro v hv
      simp [x, hfreeze v hv]
    have hxn : ∀ v, |x v| ≤ (N : ℤ) := by
      intro v
      dsimp [x]
      rw [abs_le]
      constructor <;> simp only [min_def, max_def] <;> split_ifs <;> omega
    have hxl : ∀ v j, min 0 (x v) ≤ j → j ≤ max 0 (x v) →
        base v (colF f v j) = true := by
      intro v j hj hj'
      apply hbase v j
      · exact (le_min (min_le_left _ _) (hxb v).1).trans hj
      · exact hj'.trans (max_le (le_max_left _ _) (hxb v).2)
    obtain ⟨u, huoff, husign, hulegal⟩ := ih x hx hxf hxl hxn
    have hraise : ∀ v, z v = if v ∈ R then x v + 1 else x v := by
      intro v
      have hv := hbound v
      have hvlo := neg_abs_le (y v)
      have hvhi := le_abs_self (y v)
      simp only [hR]
      dsimp [x, z]
      simp only [min_def, max_def]
      push_cast at hv
      split_ifs <;> omega
    have hdrop : ∀ v, y v = if v ∈ D then z v - 1 else z v := by
      intro v
      have hv := hbound v
      have hvlo := neg_abs_le (y v)
      have hvhi := le_abs_self (y v)
      simp only [hD]
      dsimp [z]
      simp only [max_def]
      push_cast at hv
      split_ifs <;> omega
    have hRnf : ∀ v ∈ R, ¬ ∃ w, w ≠ v ∧ distD n G f v w = 0 ∧
        distD n G f w v = 0 := by
      intro v hv hfrozen
      have := (hR v).mp hv
      have := hfreeze v hfrozen
      omega
    have hDnf : ∀ v ∈ D, ¬ ∃ w, w ≠ v ∧ distD n G f v w = 0 ∧
        distD n G f w v = 0 := by
      intro v hv hfrozen
      have := (hD v).mp hv
      have := hfreeze v hfrozen
      omega
    obtain ⟨r, hrlen, hrsgn, hrnd, hrmem, hroff, hrlegal⟩ :=
      build_raise hf R.card R rfl x z hraise hx hz hRnf
        (fun v => ⟨hbase v (x v) (hxb v).1 (hxb v).2,
          hbase v (z v) (hzb v).1 (hzb v).2⟩)
    obtain ⟨d, hdlen, hdsgn, hdnd, hdmem, hdoff, hdlegal⟩ :=
      build_drop hf D.card D rfl z y hdrop hz hy hDnf
        (fun v => ⟨hbase v (z v) (hzb v).1 (hzb v).2,
          hbase v (y v) (min_le_right _ _) (le_max_right _ _)⟩)
    have hur : ∀ v, offsetL n (u ++ r) (u ++ r).length v = z v := by
      intro v
      rw [List.length_append, offsetL_append_right, huoff, hroff, hraise]
      split_ifs <;> omega
    refine ⟨(u ++ r) ++ d, ?_, ?_,
      endpoint_append (u ++ r) d z
        (endpoint_append u r x hulegal huoff hrlegal) hur hdlegal⟩
    · intro v
      rw [List.length_append, offsetL_append_right, hur, hdoff, hdrop]
      split_ifs <;> omega
    · intro e he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · by_cases hN : N = 0
        · subst N
          exfalso
          have hzero : ∀ v, x v = 0 := by simp [x]
          have hno : (u.filter (fun a => a.1 == e.1)).length = 0 := by
            have hb := endpoint_filter_bound u e.1 (decide (0 < x e.1)) 0
              (fun a ha hav => by simpa only [hav] using husign a ha)
              (by rw [huoff, hzero]; simp)
            omega
          have hmem : e ∈ u.filter (fun a => a.1 == e.1) :=
            List.mem_filter.mpr ⟨he, by simp⟩
          cases hfilter : u.filter (fun a => a.1 == e.1) with
          | nil => simpa only [hfilter, List.not_mem_nil] using hmem
          | cons a l =>
            simp only [hfilter, List.length_cons] at hno
            omega
        · have hpos : (0 < x e.1) ↔ 0 < y e.1 := by
            dsimp [x]
            simp only [min_def, max_def]
            split_ifs <;> omega
          simpa only [hpos] using husign e he
      · have hv : (N : ℤ) < y e.1 := (hR e.1).mp
          ((hrmem e.1).mp (List.mem_map.mpr ⟨e, he, rfl⟩))
        rw [hrsgn e he]
        simp [show 0 < y e.1 by omega]
      · have hv : y e.1 < -(N : ℤ) := (hD e.1).mp
          ((hdmem e.1).mp (List.mem_map.mpr ⟨e, he, rfl⟩))
        rw [hdsgn e he]
        simp [show ¬ 0 < y e.1 by omega]


theorem endpoint_realize {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ a b, G.Adj a b → f a ≠ f b)
    (N : ℕ) (y : Fin n → ℤ)
    (hy : ∀ a b, G.Adj a b → y b - y a ≤ (initD n G f a b : ℤ))
    (hfreeze : ∀ v, (∃ z, z ≠ v ∧ distD n G f v z = 0 ∧
      distD n G f z v = 0) → y v = 0)
    (hbase : ∀ v j, min 0 (y v) ≤ j → j ≤ max 0 (y v) →
      base v (colF f v j) = true)
    (hbound : ∀ v, |y v| ≤ (N : ℤ)) :
    ∃ u : List (Fin n × Bool),
      (∀ t ≤ u.length,
        (∀ v, base v (colF f v (offsetL n u t v)) = true) ∧
        ∀ a b, G.Adj a b →
          colF f a (offsetL n u t a) ≠ colF f b (offsetL n u t b)) ∧
      (∀ v, offsetL n u u.length v = y v) ∧
      u.length ≤ n * N ∧
      ∀ v : Fin n, (u.filter (fun e => e.1 == v)).length ≤ N ∧
        ∃ sign : Bool, ∀ e ∈ u, e.1 = v → e.2 = sign := by
  classical
  obtain ⟨u, huoff, husign, hulegal⟩ :=
    endpoint_realize_layers hf N y hy hfreeze hbase hbound
  have hvbound : ∀ v, (u.filter (fun e => e.1 == v)).length ≤ N := by
    intro v
    apply endpoint_filter_bound u v (decide (0 < y v)) N
    · intro e he hev
      simpa only [hev] using husign e he
    · rw [huoff]
      exact hbound v
  refine ⟨u, hulegal, huoff, ?_, ?_⟩
  · rw [← endpoint_sum_filters u]
    calc
      (∑ v : Fin n, (u.filter (fun e => e.1 == v)).length) ≤
          ∑ _v : Fin n, N := Finset.sum_le_sum (fun v _ => hvbound v)
      _ = n * N := by simp
  · intro v
    refine ⟨hvbound v, decide (0 < y v), ?_⟩
    intro e he hev
    simpa only [hev] using husign e he



lemma separate {a b k : ℕ} (GA : SimpleGraph (Fin a)) (GB : SimpleGraph (Fin b))
    [DecidableRel GA.Adj] [DecidableRel GB.Adj]
    (pA : Fin (k+1) → Fin a) (pB : Fin (k+1) → Fin b)
    (fA : Fin a → Fin 3) (fB : Fin b → Fin 3)
    (LA : Fin a → Fin 3 → Bool) (LB : Fin b → Fin 3 → Bool)
    (hinjA : Function.Injective pA) (hinjB : Function.Injective pB)
    (hfA : ∀ v z, GA.Adj v z → fA v ≠ fA z)
    (hfB : ∀ v z, GB.Adj v z → fB v ≠ fB z)
    (hbB : ∀ v, LB v (fB v) = true)
    (u : List (Fin a × Bool)) (w : List (Fin (k+1) × Bool))
    (hp : u.filterMap (projPort pA) = w)
    (hu : ∀ t ≤ u.length, (∀ v, LA v (colF fA v (offsetL a u t v)) = true) ∧
      ∀ v z, GA.Adj v z → colF fA v (offsetL a u t v) ≠ colF fA z (offsetL a u t z))
    (hno : ¬ ∃ s : List (Fin b × Bool), s.filterMap (projPort pB) = w ∧
      ∀ t ≤ s.length, (∀ v, LB v (colF fB v (offsetL b s t v)) = true) ∧
        ∀ v z, GB.Adj v z → colF fB v (offsetL b s t v) ≠ colF fB z (offsetL b s t z)) :
    ∃ w' u', (u'.filterMap (projPort pA) = w' ∧
      ∀ t ≤ u'.length, (∀ v, LA v (colF fA v (offsetL a u' t v)) = true) ∧
        ∀ v z, GA.Adj v z → colF fA v (offsetL a u' t v) ≠ colF fA z (offsetL a u' t z)) ∧
      (¬ ∃ s : List (Fin b × Bool), s.filterMap (projPort pB) = w' ∧
        ∀ t ≤ s.length, (∀ v, LB v (colF fB v (offsetL b s t v)) = true) ∧
          ∀ v z, GB.Adj v z → colF fB v (offsetL b s t v) ≠ colF fB z (offsetL b s t z)) ∧
      w'.length ≤ (k+1)*(b+1) ∧ u'.length ≤ a*(b+1) ∧
      ∀ v : Fin a, (u'.filter (fun e => e.1 == v)).length ≤ b+1 ∧
        ∃ sign : Bool, ∀ e ∈ u', e.1 = v → e.2 = sign := by
  classical
  obtain ⟨d, hd⟩ := runTable b k GB pB fB LB hinjB hbB hfB
  have hbad : ¬ ∀ t ≤ w.length, ∀ i j, (d i j).val ≤ b →
      (Fin.cases (motive := fun _ => ℤ) 0 (offsetL (k+1) w t) j) -
        (Fin.cases (motive := fun _ => ℤ) 0 (offsetL (k+1) w t) i) ≤ ((d i j).val : ℤ) :=
    fun h => hno ((hd w).2 h)
  push_neg at hbad
  obtain ⟨t, ht, i, j, hij, hgap⟩ := hbad
  obtain ⟨q, hq, hqp⟩ := prefix_projection (projPort pA) u t (by simpa [hp] using ht)
  rw [hp] at hqp
  let x : Fin a → ℤ := offsetL a u q
  have hports (l : Fin (k+1)) : x (pA l) = offsetL (k+1) w t l := by
    have H := offsetL_filterMap_port hinjA (u.take q) l
    rw [hqp] at H
    exact H.symm
  let X : Fin (k+2) → ℤ := Fin.cases 0 (fun l => x (pA l))
  have hX (l : Fin (k+2)) : X l = Fin.cases 0 (offsetL (k+1) w t) l := by
    cases l using Fin.cases with
    | zero => rfl
    | succ l => exact hports l
  rw [← hX j, ← hX i] at hgap
  obtain ⟨g, hg0, _, hgdiff, hgbetween, hgbound, hgsep⟩ :=
    scalar_clipping_bridge (b : ℤ) ((d i j).val : ℤ) (X i) (X j)
      (by omega) (by exact_mod_cast hij) hgap
  obtain ⟨hxadj, hxfr, hxbase⟩ := legal_invariants hfA u hu q hq
  let y : Fin a → ℤ := fun v => g (x v)
  have hyadj : ∀ v z, GA.Adj v z → y z - y v ≤ (initD a GA fA v z : ℤ) := by
    intro v z hvz
    exact hgdiff _ _ _ (by omega) (hxadj v z hvz)
  have hyfr : ∀ v, (∃ z, z ≠ v ∧ distD a GA fA v z = 0 ∧ distD a GA fA z v = 0) → y v = 0 := by
    intro v hv
    change g (offsetL a u q v) = 0
    rw [hxfr v hv, hg0]
  have hybase : ∀ v z, min 0 (y v) ≤ z → z ≤ max 0 (y v) → LA v (colF fA v z) = true := by
    intro v z hlo hhi
    have hg := hgbetween (x v)
    apply hxbase v z
    · exact (le_min (min_le_left _ _) hg.1).trans hlo
    · exact hhi.trans (max_le (le_max_left _ _) hg.2)
  have hybound : ∀ v, |y v| ≤ ((b+1 : ℕ) : ℤ) := by
    intro v
    simpa only [Nat.cast_add, Nat.cast_one] using hgbound (x v)
  obtain ⟨u', hu', hend, hlen, hcount⟩ := endpoint_realize hfA (b+1) y hyadj hyfr hybase hybound
  let w' := u'.filterMap (projPort pA)
  have hwport (l : Fin (k+1)) : offsetL (k+1) w' w'.length l = y (pA l) := by
    have H := offsetL_filterMap_port hinjA u' l
    have H' : offsetL (k+1) w' w'.length l = offsetL a u' u'.length (pA l) := by
      simpa only [offsetL, List.take_length] using H
    exact H'.trans (hend (pA l))
  have hY (l : Fin (k+2)) :
      Fin.cases (motive := fun _ => ℤ) 0 (offsetL (k+1) w' w'.length) l = g (X l) := by
    cases l using Fin.cases with
    | zero => exact hg0.symm
    | succ l => exact hwport l
  refine ⟨w', u', ⟨rfl, hu'⟩, ?_, projection_length_bound hinjA u' (fun v => (hcount v).1), hlen, hcount⟩
  intro hs
  have H := (hd w').1 hs w'.length le_rfl i j hij
  rw [hY j, hY i] at H
  omega

end PEqualNP.Outside.L_pcx_616_aux

theorem PEqualNP.Outside.L_pcx_616 : ∀ k : ℕ,
  let offset := fun (r : ℕ) (moves : List (Fin r × Bool)) (t : ℕ) (v : Fin r) =>
    ((moves.take t).map (fun e =>
      if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum
  let valid := fun (n : ℕ) (E : Fin n → Fin n → Prop) (port : Fin k → Fin n)
      (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool) =>
    Function.Injective port ∧ (∀ u v, E u v ↔ E v u) ∧ (∀ u, ¬ E u u) ∧
    (∀ u v, E u v → f u ≠ f v) ∧ ∀ v, base v (f v) = true
  let run := fun (n : ℕ) (E : Fin n → Fin n → Prop) (port : Fin k → Fin n)
      (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
      (moves : List (Fin n × Bool)) (w : List (Fin k × Bool)) =>
    (moves.filterMap (fun e => ((List.finRange k).find? (fun i => port i == e.1)).map
      (fun i => (i, e.2)))) = w ∧
    ∀ t ≤ moves.length,
      let c := fun v : Fin n =>
        Fin.ofNat 3 (((((f v).val : ℤ) + 2 * offset n moves t v) % 3).toNat)
      (∀ v, base v (c v) = true) ∧ ∀ u v, E u v → c u ≠ c v
  ∀ (a b : ℕ) (EA : Fin a → Fin a → Prop) (EB : Fin b → Fin b → Prop)
    (pA : Fin k → Fin a) (pB : Fin k → Fin b) (fA : Fin a → Fin 3) (fB : Fin b → Fin 3)
    (LA : Fin a → Fin 3 → Bool) (LB : Fin b → Fin 3 → Bool),
    valid a EA pA fA LA → valid b EB pB fB LB → (∀ i, fA (pA i) = fB (pB i)) →
    let A := run a EA pA fA LA
    let B := run b EB pB fB LB
    (∃ w, (∃ u, A u w) ∧ ¬ ∃ s, B s w) →
    ∃ w u, A u w ∧ (¬ ∃ s, B s w) ∧ w.length ≤ k*(b+1) ∧ u.length ≤ a*(b+1) ∧
      ∀ v : Fin a, (u.filter (fun e => e.1 == v)).length ≤ b+1 ∧
        ∃ sign : Bool, ∀ e ∈ u, e.1 = v → e.2 = sign := by
  classical
  intro k
  cases k with
  | zero =>
    intro offset valid run a b EA EB pA pB fA fB LA LB hvA hvB hmatch
    dsimp only
    rintro ⟨w, ⟨u, hu⟩, hno⟩
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons e _ => exact Fin.elim0 e.1
    subst w
    apply False.elim
    apply hno
    refine ⟨[], rfl, fun t ht => ?_⟩
    change (∀ v, LB v (PEqualNP.Outside.L_pcx_616_aux.colF fB v
      (PEqualNP.Outside.L_pcx_616_aux.offsetL b [] t v)) = true) ∧
      ∀ v z, EB v z → PEqualNP.Outside.L_pcx_616_aux.colF fB v
        (PEqualNP.Outside.L_pcx_616_aux.offsetL b [] t v) ≠
        PEqualNP.Outside.L_pcx_616_aux.colF fB z
          (PEqualNP.Outside.L_pcx_616_aux.offsetL b [] t z)
    simp only [PEqualNP.Outside.L_pcx_616_aux.offsetL, List.take_nil, List.map_nil,
      List.sum_nil, PEqualNP.Outside.L_pcx_616_aux.colF_zero]
    exact ⟨hvB.2.2.2.2, hvB.2.2.2.1⟩
  | succ k =>
    intro offset valid run a b EA EB pA pB fA fB LA LB hvA hvB hmatch
    dsimp only
    rintro ⟨w, ⟨u, hu⟩, hno⟩
    obtain ⟨hinjA, hsymA, hirA, hfA, hbA⟩ := hvA
    obtain ⟨hinjB, hsymB, hirB, hfB, hbB⟩ := hvB
    let GA : SimpleGraph (Fin a) := ⟨EA, ⟨fun v z => (hsymA v z).1⟩, ⟨hirA⟩⟩
    let GB : SimpleGraph (Fin b) := ⟨EB, ⟨fun v z => (hsymB v z).1⟩, ⟨hirB⟩⟩
    exact PEqualNP.Outside.L_pcx_616_aux.separate GA GB pA pB fA fB LA LB
      hinjA hinjB hfA hfB hbB u w hu.1 hu.2 hno
