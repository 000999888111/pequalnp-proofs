import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sort

namespace PEqualNP.Outside.L_pcx_651

section Recolouring

variable {V : Type} [Fintype V] [DecidableEq V]

def tilt (a : Bool) : ℤ := if a then 2 else -2

def move (s : V → ℤ) (a : V × Bool) : V → ℤ :=
  fun v => if a.1 = v then s v + tilt a.2 else s v

def fit (F : SimpleGraph V) (s : V → ℤ) : Prop :=
  ∀ v z, F.Adj v z → s v - s z = 1 ∨ s v - s z = -1

def proper (F : SimpleGraph V) (s : V → ℤ) : Prop :=
  ∀ v z, F.Adj v z → s v % 3 ≠ s z % 3

def evolve (s : V → ℤ) (u : List (V × Bool)) : V → ℤ :=
  u.foldl move s

def offset (u : List (V × Bool)) (j : ℕ) (v : V) : ℤ :=
  ((u.take j).map (fun a => if a.1 = v then (if a.2 then 1 else -1) else 0)).sum

def legal (F : SimpleGraph V) (s : V → ℤ) (u : List (V × Bool)) : Prop :=
  ∀ j ≤ u.length, proper F (fun v => s v + 2 * offset u j v)

def run (F : SimpleGraph V) (s : V → ℤ) : List (V × Bool) → Prop
  | [] => fit F s
  | a :: u => fit F s ∧ run F (move s a) u

def seen (o : V) (u : List (V × Bool)) : List Bool :=
  (u.filter (fun a => decide (a.1 = o))).map Prod.snd

def trace (F : SimpleGraph V) (s : V → ℤ) (o : V) (w : List Bool) (b : ℕ) : Prop :=
  ∃ u : List (V × Bool), u.length ≤ b ∧ legal F s u ∧ seen o u = w

lemma proper_fit {F : SimpleGraph V} {s : V → ℤ} (h : fit F s) : proper F s := by
  intro v z e
  rcases h v z e with h | h <;> omega

lemma fit_move {F : SimpleGraph V} {s : V → ℤ} (h : fit F s) {a : V × Bool}
    (hp : proper F (move s a)) : fit F (move s a) := by
  intro v z e
  have he : v ≠ z := e.ne
  have hd := h v z e
  have hm := hp v z e
  rcases a with ⟨x, b⟩
  rcases b <;> by_cases hx : x = v <;> by_cases hy : x = z <;>
    simp only [move, tilt, hx, hy, if_true, if_false, Prod.fst, Prod.snd,
      Bool.false_eq_true] at hm ⊢ <;> omega

lemma legal_cons (F : SimpleGraph V) (s : V → ℤ) (a : V × Bool) (u : List (V × Bool)) :
    legal F s (a :: u) ↔ proper F s ∧ legal F (move s a) u := by
  have hs (j : ℕ) :
      (fun v => s v + 2 * offset (a :: u) (j + 1) v) =
        fun v => move s a v + 2 * offset u j v := by
    funext v
    rcases a with ⟨x, b⟩
    rcases b <;> by_cases hx : x = v <;>
      simp only [offset, List.take_succ_cons, List.map_cons, List.sum_cons, move, tilt,
        hx, if_true, if_false, Prod.fst, Prod.snd, Bool.false_eq_true] <;> omega
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [offset] using h 0 (Nat.zero_le _)
    · rw [← hs]
      exact h (j+1) (by simpa using hj)
  · rintro ⟨h, h'⟩ (j | j) hj
    · simpa [offset] using h
    · rw [hs]
      exact h' j (by simpa using hj)

lemma run_start {F : SimpleGraph V} {s : V → ℤ} {u : List (V × Bool)}
    (h : run F s u) : fit F s := by cases u with
  | nil => exact h
  | cons _ _ => exact h.1

lemma legal_iff_run {F : SimpleGraph V} {s : V → ℤ} (h : fit F s) (u : List (V × Bool)) :
    legal F s u ↔ run F s u := by
  induction u generalizing s with
  | nil =>
    constructor
    · exact fun _ => h
    · intro h'
      intro j hj
      have : j = 0 := by simpa using hj
      subst j
      simpa [offset] using proper_fit h'
  | cons a u ih =>
    rw [legal_cons]
    constructor
    · rintro ⟨_, h'⟩
      have hp : proper F (move s a) := by
        simpa [offset] using h' 0 (Nat.zero_le _)
      exact ⟨h, (ih (fit_move h hp)).mp h'⟩
    · intro h'
      exact ⟨proper_fit h'.1, (ih (run_start h'.2)).mpr h'.2⟩

lemma run_append (F : SimpleGraph V) (s : V → ℤ) (u v : List (V × Bool)) :
    run F s (u ++ v) ↔ run F s u ∧ run F (evolve s u) v := by
  induction u generalizing s with
  | nil => exact ⟨fun h => ⟨run_start h, h⟩, And.right⟩
  | cons a u ih =>
    simp only [List.cons_append, run, evolve, List.foldl_cons]
    rw [ih, and_assoc]
    rfl

lemma seen_append (o : V) (u v : List (V × Bool)) :
    seen o (u ++ v) = seen o u ++ seen o v := by
  simp only [seen, List.filter_append, List.map_append]

lemma seen_cons (o : V) (a : V × Bool) (u : List (V × Bool)) :
    seen o (a :: u) = if a.1 = o then a.2 :: seen o u else seen o u := by
  by_cases h : a.1 = o <;> simp [seen, h]

lemma split_seen {o : V} {u : List (V × Bool)} {a : Bool} {w : List Bool}
    (h : seen o u = a :: w) :
    ∃ pre suf, u = pre ++ (o, a) :: suf ∧ seen o pre = [] ∧ seen o suf = w := by
  induction u with
  | nil => cases h
  | cons x u ih =>
    rw [seen_cons] at h
    split at h
    · rename_i hx
      have hh := List.cons.inj h
      obtain ⟨v, b⟩ := x
      dsimp at hx hh
      subst v
      rcases hh with ⟨rfl, hh⟩
      exact ⟨[], u, rfl, rfl, hh⟩
    · rename_i hx
      obtain ⟨pre, suf, rfl, hpre, hsuf⟩ := ih h
      exact ⟨x :: pre, suf, rfl, by simp only [seen_cons, hx, if_false, hpre], hsuf⟩

lemma evolve_fixed_root {o : V} {u : List (V × Bool)} (h : seen o u = []) (s : V → ℤ) :
    evolve s u o = s o := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    rw [seen_cons] at h
    split at h
    · contradiction
    · rename_i ha
      exact (ih h (move s a)).trans (if_neg ha)

lemma evolve_parity (s : V → ℤ) (u : List (V × Bool)) (v : V) :
    (evolve s u v - s v) % 2 = 0 := by
  induction u generalizing s with
  | nil => simp [evolve]
  | cons a u ih =>
    have hh := ih (move s a)
    change (evolve (move s a) u v - s v) % 2 = 0
    by_cases h : a.1 = v <;> cases hb : a.2 <;> simp [move, tilt, h, hb] at hh <;> omega

end Recolouring

section Frames

variable {V : Type} [Fintype V] [DecidableEq V]

structure Frame (F : SimpleGraph V) (o : V) where
  live : Finset V
  level : V → ℕ
  root_mem : o ∈ live
  root_level : level o = 0
  adj_mem : ∀ {v z}, F.Adj v z → v ∈ live → z ∈ live
  adj_level : ∀ {v z}, F.Adj v z → v ∈ live →
    level v + 1 = level z ∨ level z + 1 = level v
  band : ∀ {s : V → ℤ}, fit F s → ∀ {v}, v ∈ live →
    s o - (level v : ℤ) ≤ s v ∧ s v ≤ s o + (level v : ℤ)

variable {F : SimpleGraph V} {o : V}

def need (a : Bool) (r : ℤ) (d : ℕ) (x : ℤ) : Prop :=
  if a then x < r + 2 - (d : ℤ) else r - 2 + (d : ℤ) < x

instance (a : Bool) (r : ℤ) (d : ℕ) (x : ℤ) : Decidable (need a r d x) := by
  unfold need
  split <;> infer_instance

def wanted (A : Frame F o) (s : V → ℤ) (a : Bool) : Finset V :=
  A.live.filter (fun v => need a (s o) (A.level v) (s v))

def shift (s : V → ℤ) (a : Bool) (T : Finset V) : V → ℤ :=
  fun v => if v ∈ T then s v + tilt a else s v

def blocks (a : Bool) (s : V → ℤ) (v z : V) : Prop :=
  if a then s z = s v - 1 else s z = s v + 1

lemma root_wanted (A : Frame F o) (s : V → ℤ) (a : Bool) : o ∈ wanted A s a := by
  rw [wanted, Finset.mem_filter, A.root_level]
  refine ⟨A.root_mem, ?_⟩
  cases a <;> simp [need]

lemma predecessor_block (A : Frame F o) {s : V → ℤ} {a : Bool} {v z : V}
    (hs : fit F s) (e : F.Adj v z) (hv : v ∈ wanted A s a) (hb : blocks a s v z) :
    z ∈ wanted A s a ∧ A.level v < A.level z := by
  rw [wanted, Finset.mem_filter] at hv
  have hz := A.adj_mem e hv.1
  have hvb := A.band hs hv.1
  have hzb := A.band hs hz
  have hl := A.adj_level e hv.1
  refine ⟨Finset.mem_filter.mpr ⟨hz, ?_⟩, ?_⟩ <;>
    cases a <;> simp [need, blocks] at hv hb ⊢ <;> omega

lemma fit_shift {s : V → ℤ} {a : Bool} {T : Finset V} (hs : fit F s)
    (closed : ∀ {v z}, v ∈ T → F.Adj v z → blocks a s v z → z ∈ T) :
    fit F (shift s a T) := by
  intro v z e
  have hd := hs v z e
  by_cases hv : v ∈ T <;> by_cases hz : z ∈ T <;>
    simp only [shift, hv, hz, if_true, if_false]
  · omega
  · have hn : ¬blocks a s v z := fun h => hz (closed hv e h)
    cases a <;> simp [blocks, tilt] at hn ⊢ <;> omega
  · have hn : ¬blocks a s z v := fun h => hv (closed hz e.symm h)
    cases a <;> simp [blocks, tilt] at hn ⊢ <;> omega
  · exact hd

lemma evolve_append (s : V → ℤ) (u v : List (V × Bool)) :
    evolve s (u ++ v) = evolve (evolve s u) v := List.foldl_append

lemma batch_aux (A : Frame F o) {s : V → ℤ} (hs : fit F s) (a : Bool)
    (T : Finset V) (ht : T ⊆ wanted A s a)
    (hc : ∀ {v z}, v ∈ T → F.Adj v z → blocks a s v z → z ∈ T) :
    ∃ u : List (V × Bool), run F s u ∧ evolve s u = shift s a T ∧
      u.length = T.card ∧ seen o u = if o ∈ T then [a] else [] := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨v, hv, hm⟩ := Finset.exists_min_image T A.level hT
      have ht' : T.erase v ⊆ wanted A s a := (Finset.erase_subset _ _).trans ht
      have hc' : ∀ {x z}, x ∈ T.erase v → F.Adj x z → blocks a s x z → z ∈ T.erase v := by
        intro x z hx e hb
        have hxt := (Finset.mem_erase.mp hx).2
        refine Finset.mem_erase.mpr ⟨?_, hc hxt e hb⟩
        intro h
        subst z
        have hlt := (predecessor_block A hs e (ht hxt) hb).2
        exact (not_lt_of_ge (hm x hxt)) hlt
      obtain ⟨u, hu, heu, hlu, hsu⟩ :=
        ih (T.erase v) (Finset.erase_ssubset hv) ht' hc'
      have heq : move (shift s a (T.erase v)) (v, a) = shift s a T := by
        funext x
        by_cases hx : v = x
        · subst x
          simp [move, shift, hv]
        · simp [move, shift, hx, Ne.symm hx]
      refine ⟨u ++ [(v,a)], ?_, ?_, ?_, ?_⟩
      · rw [run_append, heu]
        exact ⟨hu, fit_shift hs hc', by rw [heq]; exact fit_shift hs hc⟩
      · rw [evolve_append, heu]
        exact heq
      · rw [List.length_append, hlu, Finset.card_erase_of_mem hv]
        simp only [List.length_cons, List.length_nil, Nat.zero_add]
        have := Finset.card_pos.mpr hT
        omega
      · rw [seen_append, hsu, seen_cons]
        by_cases hvo : v = o
        · subst v
          simp [hv, seen]
        · simp [Finset.mem_erase, Ne.symm hvo, hvo, seen]
    · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst T
      exact ⟨[], hs, by funext x; simp [evolve, shift], rfl, by simp [seen]⟩

def advance (A : Frame F o) (s : V → ℤ) (a : Bool) : V → ℤ :=
  shift s a (wanted A s a)

lemma batch (A : Frame F o) {s : V → ℤ} (hs : fit F s) (a : Bool) :
    ∃ u : List (V × Bool), run F s u ∧ evolve s u = advance A s a ∧
      u.length = (wanted A s a).card ∧ seen o u = [a] := by
  obtain ⟨u, h, he, hc, ho⟩ := batch_aux A hs a (wanted A s a) (fun _ hx => hx)
    (fun hv e hb => (predecessor_block A hs e hv hb).1)
  exact ⟨u, h, he, hc, by simpa [root_wanted A s a] using ho⟩

lemma advance_root (A : Frame F o) (s : V → ℤ) (a : Bool) :
    advance A s a o = s o + tilt a := by
  simp [advance, shift, root_wanted]

lemma advance_fit (A : Frame F o) {s : V → ℤ} (hs : fit F s) (a : Bool) :
    fit F (advance A s a) :=
  fit_shift hs (fun hv e hb => (predecessor_block A hs e hv hb).1)

lemma evolve_last_at_root {s : V → ℤ} {pre : List (V × Bool)} (a : Bool)
    (h : seen o pre = []) :
    evolve s (pre ++ [(o,a)]) o = s o + tilt a := by
  rw [evolve_append]
  change move (evolve s pre) (o,a) o = _
  simp [move, evolve_fixed_root h s]

end Frames

section Cost

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F : SimpleGraph V} {o : V}

def cost (A : Frame F o) (s : V → ℤ) : List Bool → ℕ
  | [] => 0
  | a :: w => (wanted A s a).card + cost A (advance A s a) w

open scoped BigOperators

def gap (s t : V → ℤ) : ℤ := ∑ v, |s v - t v|

lemma gap_nonneg (s t : V → ℤ) : 0 ≤ gap s t :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma gap_move (s t : V → ℤ) (a : V × Bool) :
    gap s (move t a) ≤ gap s t + 2 := by
  classical
  have h : gap s (move t a) ≤ ∑ v : V, (|s v - t v| + if a.1 = v then 2 else 0) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : a.1 = v
    · have he : s v - move t a v = (s v - t v) + (-tilt a.2) := by
        simp only [move, hv, if_true]
        omega
      rw [he, if_pos hv]
      have hab : |-tilt a.2| = 2 := by cases h : a.2 <;> simp [tilt, h]
      simpa only [hab] using abs_add_le (s v - t v) (-tilt a.2)
    · simp [move, hv]
  simpa [gap, Finset.sum_add_distrib] using h

lemma gap_evolve (s t : V → ℤ) (u : List (V × Bool)) :
    gap s (evolve t u) ≤ gap s t + 2 * (u.length : ℤ) := by
  induction u generalizing t with
  | nil => simp [evolve]
  | cons a u ih =>
    have h := ih (move t a)
    have ha := gap_move s t a
    change gap s (evolve (move t a) u) ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma projection (A : Frame F o) (s t : V → ℤ) (a : Bool) (ht : fit F t)
    (hr : t o = s o + tilt a) (hp : ∀ v, (t v - s v) % 2 = 0) :
    gap s t = gap (advance A s a) t + 2 * ((wanted A s a).card : ℤ) := by
  classical
  have hv (v : V) : |s v - t v| =
      |advance A s a v - t v| + if v ∈ wanted A s a then 2 else 0 := by
    by_cases hm : v ∈ wanted A s a
    · have h := Finset.mem_filter.mp hm
      have hb := A.band ht h.1
      have hpar := hp v
      simp only [advance, shift, hm, if_true]
      cases a <;> simp [tilt, need] at hr h hb ⊢
      · have hh : t v ≤ s v - 2 := by omega
        rw [abs_of_nonneg (by omega : 0 ≤ s v - t v),
          abs_of_nonneg (by omega : 0 ≤ s v + -2 - t v)]
        omega
      · have hh : s v + 2 ≤ t v := by omega
        rw [abs_of_nonpos (by omega : s v - t v ≤ 0),
          abs_of_nonpos (by omega : s v + 2 - t v ≤ 0)]
        omega
    · simp [advance, shift, hm]
  unfold gap
  simp_rw [hv, Finset.sum_add_distrib]
  congr 1
  simp [Finset.sum_ite, Finset.filter_mem_eq_inter, mul_comm]

lemma cost_realized (A : Frame F o) {s : V → ℤ} (hs : fit F s) (w : List Bool) :
    ∃ u : List (V × Bool), run F s u ∧ seen o u = w ∧ u.length = cost A s w := by
  induction w generalizing s with
  | nil => exact ⟨[], hs, rfl, rfl⟩
  | cons a w ih =>
    obtain ⟨pre, hp, he, hl, ho⟩ := batch A hs a
    obtain ⟨suf, hq, hw, hc⟩ := ih (advance_fit A hs a)
    refine ⟨pre ++ suf, (run_append _ _ _ _).mpr ⟨hp, he ▸ hq⟩, ?_, ?_⟩
    · rw [seen_append, ho, hw]
      rfl
    · rw [List.length_append, hl, hc, cost]

lemma cost_lower (A : Frame F o) (w : List Bool) {s t : V → ℤ}
    (hs : fit F s) (hr : t o = s o) (hp : ∀ v, (t v - s v) % 2 = 0)
    {u : List (V × Bool)} (hu : run F t u) (hw : seen o u = w) :
    2 * (cost A s w : ℤ) ≤ 2 * (u.length : ℤ) + gap s t := by
  induction w generalizing s t u with
  | nil =>
    have h := gap_nonneg s t
    simp only [cost, Nat.cast_zero, mul_zero]
    omega
  | cons a w ih =>
    obtain ⟨pre, suf, rfl, hpre, hsuf⟩ := split_seen hw
    have happ : pre ++ (o,a) :: suf = (pre ++ [(o,a)]) ++ suf := by simp
    rw [happ] at hu ⊢
    let p := pre ++ [(o,a)]
    let t' := evolve t p
    have hrun := (run_append F t p suf).mp hu
    have ht' : fit F t' := run_start hrun.2
    have hr' : t' o = s o + tilt a := (evolve_last_at_root a hpre).trans (congrArg (· + tilt a) hr)
    have hp' (v : V) : (t' v - s v) % 2 = 0 := by
      have h := evolve_parity t p v
      change (evolve t p v - s v) % 2 = 0
      have := hp v
      omega
    have hproj := projection A s t' a ht' hr' hp'
    have hdist := gap_evolve s t p
    have hpar (v : V) : (t' v - advance A s a v) % 2 = 0 := by
      have h := hp' v
      by_cases hm : v ∈ wanted A s a <;> cases a <;>
        simp [advance, shift, tilt, hm] <;> omega
    have hi := ih (advance_fit A hs a) (hr'.trans (advance_root A s a).symm) hpar hrun.2 hsuf
    change 2 * (cost A s (a :: w) : ℤ) ≤ 2 * ((p ++ suf).length : ℤ) + gap s t
    rw [List.length_append, cost, Nat.cast_add, Nat.cast_add]
    change gap s t' ≤ _ at hdist
    omega

lemma trace_iff_cost (A : Frame F o) {s : V → ℤ} (hs : fit F s) (w : List Bool) (b : ℕ) :
    trace F s o w b ↔ cost A s w ≤ b := by
  constructor
  · rintro ⟨u, hlen, hleg, hseen⟩
    have h := cost_lower A w hs rfl (fun v => by simp) ((legal_iff_run hs u).mp hleg) hseen
    have he : gap s s = 0 := by simp [gap]
    omega
  · intro h
    obtain ⟨u, hu, hseen, hl⟩ := cost_realized A hs w
    exact ⟨u, hl ▸ h, (legal_iff_run hs u).mpr hu, hseen⟩

end Cost

section Profiles

variable {V : Type} [Fintype V] [DecidableEq V]
variable {F J : SimpleGraph V} {o : V}

open scoped BigOperators

def profile (A : Frame F o) (d : ℕ) : ℕ :=
  (A.live.filter fun v => A.level v = d).card

def localAdvance (a : Bool) (r : ℤ) (d : ℕ) (x : ℤ) : ℤ :=
  if need a r d x then x + tilt a else x

def localCost (r : ℤ) (d : ℕ) (x : ℤ) : List Bool → ℕ
  | [] => 0
  | a :: w =>
    (if need a r d x then 1 else 0) +
      localCost (r + tilt a) d (localAdvance a r d x) w

lemma advance_live (A : Frame F o) (s : V → ℤ) (a : Bool) {v : V} (hv : v ∈ A.live) :
    advance A s a v = localAdvance a (s o) (A.level v) (s v) := by
  simp [advance, shift, wanted, hv, localAdvance]

lemma cost_sum (A : Frame F o) (s : V → ℤ) (w : List Bool) :
    cost A s w = ∑ v ∈ A.live, localCost (s o) (A.level v) (s v) w := by
  induction w generalizing s with
  | nil => simp [cost, localCost]
  | cons a w ih =>
    rw [cost, ih, advance_root]
    simp only [localCost, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter]
      simp [wanted]
    · exact Finset.sum_congr rfl (fun v hv => by rw [advance_live A s a hv])

def depthHeight (d : ℕ) : ℤ := (d % 2 : ℕ)

lemma sum_profile (A : Frame F o) (R : Finset ℕ)
    (h : ∀ v ∈ A.live, A.level v ∈ R) (f : ℕ → ℕ) :
    (∑ v ∈ A.live, f (A.level v)) = ∑ d ∈ R, profile A d * f d := by
  rw [← Finset.sum_fiberwise_of_maps_to' h f]
  simp [profile, Nat.mul_comm]

lemma profile_sum_eq {p : V} (A : Frame F o) (B : Frame J p)
    (h : ∀ d, profile A d = profile B d) (f : ℕ → ℕ) :
    (∑ v ∈ A.live, f (A.level v)) = ∑ v ∈ B.live, f (B.level v) := by
  let R := A.live.image A.level ∪ B.live.image B.level
  rw [sum_profile A R (fun v hv => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)),
    sum_profile B R (fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))]
  exact Finset.sum_congr rfl (fun d _ => by rw [h])

def slack (a : Bool) (r : ℤ) (d : ℕ) (x : ℤ) : ℤ :=
  if a then (x - r + (d : ℤ)) / 2 else (r + (d : ℤ) - x) / 2

lemma local_mono (a : Bool) (r : ℤ) (d : ℕ) (x : ℤ) (k : ℕ)
    (h : 0 ≤ slack a r d x) :
    localCost r d x (List.replicate k a) = k - (slack a r d x).toNat := by
  induction k generalizing r x with
  | zero => simp [localCost]
  | succ k ih =>
    rw [List.replicate_succ, localCost]
    by_cases hn : need a r d x
    · have hz : slack a r d x = 0 := by
        cases a <;> simp [slack, need] at h hn ⊢ <;> omega
      have hnew : slack a (r + tilt a) d (localAdvance a r d x) = slack a r d x := by
        cases a <;> simp [slack, localAdvance, hn, tilt] <;> omega
      rw [if_pos hn, ih _ _ (by rw [hnew]; exact h), hnew, hz]
      omega
    · have hp : 1 ≤ slack a r d x := by
        cases a <;> simp [slack, need] at h hn ⊢ <;> omega
      have hnew : slack a (r + tilt a) d (localAdvance a r d x) = slack a r d x - 1 := by
        cases a <;> simp [slack, localAdvance, hn, tilt] <;> omega
      rw [if_neg hn, ih _ _ (by rw [hnew]; omega), hnew]
      omega

def radius (a : Bool) (d : ℕ) : ℕ := if a then (d + 1) / 2 else d / 2

lemma slack_height (a : Bool) (d : ℕ) :
    slack a 0 d (depthHeight d) = (radius a d : ℤ) := by
  cases a <;> simp [slack, depthHeight, radius] <;> omega

lemma mono_cost_sum (A : Frame F o) {s : V → ℤ}
    (hh : ∀ v ∈ A.live, s v = depthHeight (A.level v)) (a : Bool) (k : ℕ) :
    cost A s (List.replicate k a) = ∑ v ∈ A.live, (k - radius a (A.level v)) := by
  have hr : s o = 0 := by rw [hh o A.root_mem, A.root_level]; rfl
  rw [cost_sum, hr]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [hh v hv, local_mono, slack_height]
  · simp
  · rw [slack_height]
    exact Int.natCast_nonneg _

lemma mono_cost_diff (A : Frame F o) {s : V → ℤ}
    (hh : ∀ v ∈ A.live, s v = depthHeight (A.level v)) (a : Bool) (k : ℕ) :
    cost A s (List.replicate (k+1) a) =
      cost A s (List.replicate k a) + (A.live.filter (fun v => radius a (A.level v) ≤ k)).card := by
  rw [mono_cost_sum A hh, mono_cost_sum A hh, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : radius a (A.level v) ≤ k <;> simp [h] <;> omega

def cumulative (A : Frame F o) (d : ℕ) : ℕ :=
  (A.live.filter fun v => A.level v ≤ d).card

lemma cumulative_step (A : Frame F o) (d : ℕ) :
    cumulative A (d+1) = cumulative A d + profile A (d+1) := by
  have hu : (A.live.filter (fun v => A.level v ≤ d + 1)) =
      (A.live.filter (fun v => A.level v ≤ d)) ∪ (A.live.filter (fun v => A.level v = d+1)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hv : v ∈ A.live <;> simp [hv] <;> omega
  have hd : Disjoint (A.live.filter (fun v => A.level v ≤ d))
      (A.live.filter (fun v => A.level v = d + 1)) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have := (Finset.mem_filter.mp hv).2
    have := (Finset.mem_filter.mp hw).2
    omega
  exact (congrArg Finset.card hu).trans (Finset.card_union_of_disjoint hd)

lemma trace_iff_profile {p : V} (A : Frame F o) (B : Frame J p) (s : V → ℤ)
    (hf : fit F s) (hj : fit J s)
    (ha : ∀ v ∈ A.live, s v = depthHeight (A.level v))
    (hb : ∀ v ∈ B.live, s v = depthHeight (B.level v)) :
    (∀ w b, trace F s o w b ↔ trace J s p w b) ↔ ∀ d, profile A d = profile B d := by
  simp only [trace_iff_cost A hf, trace_iff_cost B hj]
  constructor
  · intro h
    have eqCost (w : List Bool) : cost A s w = cost B s w :=
      Nat.le_antisymm ((h w _).mpr (Nat.le_refl _)) ((h w _).mp (Nat.le_refl _))
    have eqCum (d : ℕ) : cumulative A d = cumulative B d := by
      let a : Bool := decide (d % 2 = 0)
      let k := d / 2
      have hr (n : ℕ) : radius a n ≤ k ↔ n ≤ d := by
        by_cases hd : d % 2 = 0 <;> simp [radius, a, k, hd] <;> omega
      have hh := mono_cost_diff A ha a k
      have hh' := mono_cost_diff B hb a k
      simp_rw [hr] at hh hh'
      rw [eqCost, eqCost] at hh
      exact Nat.add_left_cancel (hh.symm.trans hh')
    intro d
    cases d with
    | zero => simpa [cumulative, profile, Nat.le_zero] using eqCum 0
    | succ d =>
      have h₁ := cumulative_step A d
      have h₂ := cumulative_step B d
      rw [eqCum, eqCum] at h₁
      exact Nat.add_left_cancel (h₁.symm.trans h₂)
  · intro h w b
    have hrA : s o = 0 := by rw [ha o A.root_mem, A.root_level]; rfl
    have hrB : s p = 0 := by rw [hb p B.root_mem, B.root_level]; rfl
    rw [cost_sum A, cost_sum B, hrA, hrB]
    have heA : ∀ v ∈ A.live, localCost 0 (A.level v) (s v) w =
        localCost 0 (A.level v) (depthHeight (A.level v)) w := by
      intro v hv
      rw [ha v hv]
    have heB : ∀ v ∈ B.live, localCost 0 (B.level v) (s v) w =
        localCost 0 (B.level v) (depthHeight (B.level v)) w := by
      intro v hv
      rw [hb v hv]
    rw [Finset.sum_congr rfl heA, Finset.sum_congr rfl heB,
      profile_sum_eq A B h (fun d => localCost 0 d (depthHeight d) w)]

end Profiles

section RootedTrees

variable {V : Type} [Fintype V] [DecidableEq V]

structure Rooted (V : Type) where
  root : V
  parent : V → V
  depth : V → ℕ
  root_depth : depth root = 0
  parent_depth : ∀ {v}, v ≠ root → depth (parent v) + 1 = depth v

variable (T : Rooted V)

lemma parent_ne {v : V} (hv : v ≠ T.root) : T.parent v ≠ v := by
  intro h
  have hp := T.parent_depth hv
  rw [h] at hp
  omega

def tree : SimpleGraph V where
  Adj v z := (v ≠ T.root ∧ T.parent v = z) ∨ (z ≠ T.root ∧ T.parent z = v)
  symm.symm _ _ h := h.symm
  loopless.irrefl v h := by
    rcases h with h | h <;> exact parent_ne T h.1 h.2

lemma tree_adj {v z : V} :
    (tree T).Adj v z ↔
      (v ≠ T.root ∧ T.parent v = z) ∨ (z ≠ T.root ∧ T.parent z = v) := Iff.rfl

def parentEdge (v : V) : Sym2 V := s(v, T.parent v)

lemma parentEdge_mem {v : V} (hv : v ≠ T.root) : parentEdge T v ∈ (tree T).edgeSet :=
  (SimpleGraph.mem_edgeSet (tree T)).mpr (Or.inl ⟨hv, rfl⟩)

lemma parentEdge_inj {v z : V} (hv : v ≠ T.root) (hz : z ≠ T.root)
    (h : parentEdge T v = parentEdge T z) : v = z := by
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.1
  · have h₁ := T.parent_depth hv
    have h₂ := T.parent_depth hz
    rw [← h.1] at h₂
    rw [h.2] at h₁
    omega

lemma parentEdge_surj {q : Sym2 V} (h : q ∈ (tree T).edgeSet) :
    ∃ v, v ≠ T.root ∧ parentEdge T v = q := by
  revert h
  refine Sym2.inductionOn q (fun v z h => ?_)
  rcases (tree_adj T).mp ((SimpleGraph.mem_edgeSet (tree T)).mp h) with h | h
  · exact ⟨v, h.1, by simp [parentEdge, h.2]⟩
  · exact ⟨z, h.1, by rw [parentEdge, h.2, Sym2.eq_swap]⟩

lemma tree_reachable (v : V) : (tree T).Reachable T.root v := by
  induction hl : T.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h : v = T.root
    · subst v
      exact SimpleGraph.Reachable.rfl
    · have hp := T.parent_depth h
      exact (ih (T.depth (T.parent v)) (by omega) (T.parent v) rfl).trans
        ((tree_adj T).mpr (Or.inr ⟨h, rfl⟩)).reachable

lemma tree_isTree : (tree T).IsTree := by
  classical
  refine (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨?_, ?_⟩
  · exact (SimpleGraph.connected_iff_exists_forall_reachable (tree T)).mpr
      ⟨T.root, tree_reachable T⟩
  · let f : {v : V // v ≠ T.root} → (tree T).edgeSet :=
      fun v => ⟨parentEdge T v, parentEdge_mem T v.property⟩
    have hf : Function.Bijective f :=
      ⟨fun v z e => Subtype.ext (parentEdge_inj T v.property z.property (congrArg Subtype.val e)),
        fun q => by
          obtain ⟨v, hv, he⟩ := parentEdge_surj T q.property
          exact ⟨⟨v, hv⟩, Subtype.ext he⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega

variable {G : SimpleGraph V} {o : V}

lemma closer_unique (hg : G.IsTree) {v x y : V}
    (hx : G.Adj v x ∧ G.dist o x + 1 = G.dist o v)
    (hy : G.Adj v y ∧ G.dist o y + 1 = G.dist o v) : x = y := by
  obtain ⟨px, hpx⟩ := hg.connected.exists_walk_length_eq_dist x o
  obtain ⟨py, hpy⟩ := hg.connected.exists_walk_length_eq_dist y o
  have hpx' : (SimpleGraph.Walk.cons hx.1 px).length = G.dist v o := by
    rw [SimpleGraph.Walk.length_cons, hpx, SimpleGraph.dist_comm (u := x) (v := o),
      SimpleGraph.dist_comm (u := v) (v := o)]
    exact hx.2
  have hpy' : (SimpleGraph.Walk.cons hy.1 py).length = G.dist v o := by
    rw [SimpleGraph.Walk.length_cons, hpy, SimpleGraph.dist_comm (u := y) (v := o),
      SimpleGraph.dist_comm (u := v) (v := o)]
    exact hy.2
  have he := hg.isAcyclic.path_unique
    ⟨_, (SimpleGraph.Walk.cons hx.1 px).isPath_of_length_eq_dist hpx'⟩
    ⟨_, (SimpleGraph.Walk.cons hy.1 py).isPath_of_length_eq_dist hpy'⟩
  have hh := congrArg (fun p : G.Path v o => p.val.snd) he
  simpa only [SimpleGraph.Walk.snd_cons] using hh

lemma closer_exists (hg : G.IsTree) {v : V} (hv : v ≠ o) :
    ∃ z, G.Adj v z ∧ G.dist o z + 1 = G.dist o v := by
  obtain ⟨p, hp⟩ := hg.connected.exists_walk_length_eq_dist v o
  cases p with
  | nil => exact (hv rfl).elim
  | cons h p =>
    rename_i z
    refine ⟨z, h, ?_⟩
    have hl : G.dist z o ≤ p.length := SimpleGraph.dist_le p
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm (u := v) (v := o)] at hp
    rw [SimpleGraph.dist_comm (u := z) (v := o)] at hl
    have hd := hg.dist_eq_dist_add_one_of_adj o h
    omega

noncomputable def fromTree (hg : G.IsTree) (o : V) : Rooted V where
  root := o
  parent v := if h : v ≠ o then Classical.choose (closer_exists hg h) else o
  depth := G.dist o
  root_depth := G.dist_self
  parent_depth := by
    intro v hv
    rw [dif_pos hv]
    exact (Classical.choose_spec (closer_exists hg hv)).2

lemma fromTree_parent (hg : G.IsTree) {v : V} (hv : v ≠ o) :
    G.Adj v ((fromTree hg o).parent v) := by
  simpa only [fromTree, dif_pos hv] using (Classical.choose_spec (closer_exists hg hv)).1

lemma tree_fromTree (hg : G.IsTree) (o : V) : tree (fromTree hg o) = G := by
  ext v z
  rw [tree_adj]
  constructor
  · rintro (⟨hv, rfl⟩ | ⟨hz, he⟩)
    · exact fromTree_parent hg hv
    · rw [← he]
      exact (fromTree_parent hg hz).symm
  · intro e
    have hd := hg.dist_eq_dist_add_one_of_adj o e
    rcases hd with hd | hd
    · have hv : v ≠ o := by intro h; subst v; simp at hd
      refine Or.inl ⟨hv, closer_unique hg ?_ ⟨e, hd.symm⟩⟩
      exact ⟨fromTree_parent hg hv, (fromTree hg o).parent_depth hv⟩
    · have hz : z ≠ o := by intro h; subst z; simp at hd
      refine Or.inr ⟨hz, closer_unique hg ?_ ⟨e.symm, hd.symm⟩⟩
      exact ⟨fromTree_parent hg hz, (fromTree hg o).parent_depth hz⟩

end RootedTrees

section PrunedTrees

variable {V : Type} [Fintype V] [DecidableEq V]
variable (T : Rooted V)

def climb (T : Rooted V) : ℕ → V → List V
  | 0, _ => []
  | n+1, v => if v = T.root then [] else v :: climb T n (T.parent v)

def trail (v : V) : List V := climb T (T.depth v) v

lemma trail_root : trail T T.root = [] := by simp [trail, T.root_depth, climb]

lemma trail_cons {v : V} (hv : v ≠ T.root) :
    trail T v = v :: trail T (T.parent v) := by
  conv_lhs => unfold trail; rw [← T.parent_depth hv]
  simp [climb, hv, trail]

lemma trail_trans {x y v : V} (hxy : x ∈ trail T y) (hyv : y ∈ trail T v) :
    x ∈ trail T v := by
  induction hn : T.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = T.root
    · subst v
      simp [trail_root] at hyv
    · rw [trail_cons T hv, List.mem_cons] at hyv ⊢
      rcases hyv with rfl | hh
      · rw [trail_cons T hv, List.mem_cons] at hxy
        exact hxy
      · have hp := T.parent_depth hv
        exact Or.inr (ih (T.depth (T.parent v)) (by omega) (v := T.parent v) hh rfl)

lemma trail_order {x y v : V} (hx : x ∈ trail T v) (hy : y ∈ trail T v) :
    x = y ∨ x ∈ trail T y ∨ y ∈ trail T x := by
  induction hn : T.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = T.root
    · subst v
      simp [trail_root] at hx
    · have h₁ := hx
      have h₂ := hy
      rw [trail_cons T hv, List.mem_cons] at hx hy
      rcases hx with rfl | hx
      · exact Or.inr (Or.inr h₂)
      · rcases hy with rfl | hy
        · exact Or.inr (Or.inl h₁)
        · have hp := T.parent_depth hv
          exact ih (T.depth (T.parent v)) (by omega) (v := T.parent v) hx hy rfl

def prune (C : Finset V) : SimpleGraph V :=
  (tree T).deleteEdges (↑(C.image (parentEdge T)))

lemma prune_parent {C : Finset V} (hC : T.root ∉ C) {v : V} (hv : v ≠ T.root) :
    (prune T C).Adj v (T.parent v) ↔ v ∉ C := by
  rw [prune, SimpleGraph.deleteEdges_adj]
  refine and_iff_right (Or.inl ⟨hv, rfl⟩) |>.trans ?_
  change parentEdge T v ∉ C.image (parentEdge T) ↔ v ∉ C
  constructor
  · exact fun h hm => h (Finset.mem_image_of_mem _ hm)
  · intro h hm
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hm
    have hz' : z ≠ T.root := fun he => hC (he ▸ hz)
    have := parentEdge_inj T hz' hv he
    exact h (this ▸ hz)

lemma prune_adj {C : Finset V} (hC : T.root ∉ C) {v z : V} :
    (prune T C).Adj v z ↔
      (v ≠ T.root ∧ T.parent v = z ∧ v ∉ C) ∨
      (z ≠ T.root ∧ T.parent z = v ∧ z ∉ C) := by
  constructor
  · intro h
    rcases (tree_adj T).mp ((SimpleGraph.deleteEdges_adj).mp h).1 with ⟨hv, he⟩ | ⟨hz, he⟩
    · subst z
      exact Or.inl ⟨hv, rfl, (prune_parent T hC hv).mp h⟩
    · subst v
      exact Or.inr ⟨hz, rfl, (prune_parent T hC hz).mp h.symm⟩
  · rintro (⟨hv, rfl, hc⟩ | ⟨hz, he, hc⟩)
    · exact (prune_parent T hC hv).mpr hc
    · subst v
      exact ((prune_parent T hC hz).mpr hc).symm

def live (C : Finset V) : Finset V :=
  Finset.univ.filter (fun v => (trail T v).all (fun x => decide (x ∉ C)))

lemma mem_live {C : Finset V} {v : V} :
    v ∈ live T C ↔ ∀ x ∈ trail T v, x ∉ C := by
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true,
    decide_eq_true_eq]

lemma live_root (C : Finset V) : T.root ∈ live T C := by
  simp [mem_live, trail_root]

lemma live_parent {C : Finset V} {v : V} (hv : v ≠ T.root) :
    v ∈ live T C ↔ v ∉ C ∧ T.parent v ∈ live T C := by
  simp [mem_live, trail_cons T hv]

lemma prune_band {C : Finset V} (hC : T.root ∉ C) {s : V → ℤ} (hf : fit (prune T C) s)
    {v : V} (hv : v ∈ live T C) :
    s T.root - (T.depth v : ℤ) ≤ s v ∧ s v ≤ s T.root + (T.depth v : ℤ) := by
  induction hn : T.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h : v = T.root
    · subst v
      simp [T.root_depth]
    · have hp := T.parent_depth h
      have hl := (live_parent T h).mp hv
      have hb := ih (T.depth (T.parent v)) (by omega) (v := T.parent v) hl.2 rfl
      have hf' := hf _ _ ((prune_parent T hC h).mpr hl.1)
      omega

def frame (C : Finset V) (hC : T.root ∉ C) : Frame (prune T C) T.root where
  live := live T C
  level := T.depth
  root_mem := live_root T C
  root_level := T.root_depth
  adj_mem := by
    intro v z e hv
    rcases (prune_adj T hC).mp e with ⟨hn, rfl, _⟩ | ⟨hn, he, hc⟩
    · exact ((live_parent T hn).mp hv).2
    · exact (live_parent T hn).mpr ⟨hc, he.symm ▸ hv⟩
  adj_level := by
    intro v z e _
    rcases (prune_adj T hC).mp e with ⟨hn, rfl, _⟩ | ⟨hn, he, _⟩
    · exact Or.inr (T.parent_depth hn)
    · exact Or.inl (he ▸ T.parent_depth hn)
  band := by
    intro s hf v hv
    exact prune_band T hC hf hv

lemma prune_fit (C : Finset V) {s : V → ℤ} (h : fit (tree T) s) : fit (prune T C) s :=
  fun v z e => h v z ((SimpleGraph.deleteEdges_adj).mp e).1

lemma height_depth {s : V → ℤ} (h0 : s T.root = 0) (h01 : ∀ v, s v = 0 ∨ s v = 1)
    (hf : fit (tree T) s) (v : V) : s v = depthHeight (T.depth v) := by
  induction hn : T.depth v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h : v = T.root
    · subst v
      rw [← hn, T.root_depth]
      exact h0
    · have hp := T.parent_depth h
      have hi := ih (T.depth (T.parent v)) (by omega) (T.parent v) rfl
      have hb := h01 v
      have hd := hf _ _ ((tree_adj T).mpr (Or.inl ⟨h, rfl⟩))
      unfold depthHeight at hi ⊢
      omega

lemma fit_of_height_depth {s : V → ℤ} (h : ∀ v, s v = depthHeight (T.depth v)) :
    fit (tree T) s := by
  intro v z e
  rw [h, h]
  rcases (tree_adj T).mp e with ⟨hn, rfl⟩ | ⟨hn, he⟩
  · have hp := T.parent_depth hn
    unfold depthHeight
    omega
  · subst v
    have hp := T.parent_depth hn
    unfold depthHeight
    omega

end PrunedTrees

section LaminarFamilies

variable {X V : Type} [DecidableEq X] [DecidableEq V]

def laminar (A : X → Finset V) : Prop :=
  ∀ i j, A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j)

def outside (A : X → Finset V) (D : Finset X) (i : X) : Finset X :=
  D.filter (fun j => j ≠ i ∧ ((A i) ∩ (A j)).card = 0)

lemma outside_union (A : X → Finset V) (hA : laminar A) (D : Finset X) {i : X} (hi : i ∈ D)
    (hm : ∀ j ∈ D, (A j).card ≤ (A i).card) :
    (D.biUnion A).card = (A i).card + ((outside A D i).biUnion A).card := by
  have hd : Disjoint (A i) ((outside A D i).biUnion A) := by
    rw [Finset.disjoint_left]
    intro v hv hh
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hh
    have he := (Finset.mem_filter.mp hj).2.2
    have hh' : v ∈ A i ∩ A j := Finset.mem_inter.mpr ⟨hv, hvj⟩
    rw [Finset.card_eq_zero.mp he] at hh'
    exact Finset.notMem_empty v hh'
  have he : D.biUnion A = A i ∪ (outside A D i).biUnion A := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨j, hj, hv⟩
      by_cases he' : j = i
      · subst j
        exact Or.inl hv
      by_cases h0 : ((A i) ∩ (A j)).card = 0
      · exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨hj, he', h0⟩, hv⟩
      rcases hA i j with h | h | h
      · exact Or.inl ((Finset.eq_of_subset_of_card_le h (hm j hj)).symm ▸ hv)
      · exact Or.inl (h hv)
      · exact (h0 (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp h))).elim
    · rintro (hv | ⟨j, hj, hv⟩)
      · exact ⟨i, hi, hv⟩
      · exact ⟨j, (Finset.mem_filter.mp hj).1, hv⟩
  rw [he, Finset.card_union_of_disjoint hd]

lemma laminar_cards {A B : X → Finset V} (hA : laminar A) (hB : laminar B)
    (h₁ : ∀ i, (A i).card = (B i).card)
    (h₂ : ∀ i j, ((A i) ∩ (A j)).card = ((B i) ∩ (B j)).card)
    (D : Finset X) : (D.biUnion A).card = (D.biUnion B).card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hD : D.Nonempty
    · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image D (fun i => (A i).card) hD
      have hmB (j : X) (hj : j ∈ D) : (B j).card ≤ (B i).card := by
        rw [← h₁, ← h₁]
        exact hm j hj
      have hE : outside A D i = outside B D i := by
        unfold outside
        simp_rw [h₂]
      have hs : outside A D i ⊂ D := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro he
        have hx : i ∈ outside A D i := he.symm ▸ hi
        exact (Finset.mem_filter.mp hx).2.1 rfl
      rw [outside_union A hA D hi hm, outside_union B hB D hi hmB, ← hE, h₁, ih _ hs]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
      simp

lemma layer_complem_cards {S T : Finset V} {A B : X → Finset V}
    (hA : laminar A) (hB : laminar B)
    (hs : ∀ i, A i ⊆ S) (ht : ∀ i, B i ⊆ T)
    (h : ∀ D : Finset X, D.card ≤ 2 →
      (S \ D.biUnion A).card = (T \ D.biUnion B).card)
    (D : Finset X) : (S \ D.biUnion A).card = (T \ D.biUnion B).card := by
  have base : S.card = T.card := by simpa using h ∅ (by simp)
  have subA (D : Finset X) : D.biUnion A ⊆ S := by
    intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact hs i hi
  have subB (D : Finset X) : D.biUnion B ⊆ T := by
    intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact ht i hi
  have small (D : Finset X) (hD : D.card ≤ 2) :
      (D.biUnion A).card = (D.biUnion B).card := by
    have h₁ := Finset.card_sdiff_add_card_eq_card (subA D)
    have h₂ := Finset.card_sdiff_add_card_eq_card (subB D)
    have h₃ := h D hD
    omega
  have single (i : X) : (A i).card = (B i).card := by
    simpa [Finset.biUnion_insert] using small {i} (by simp)
  have pair (i j : X) : ((A i) ∩ (A j)).card = ((B i) ∩ (B j)).card := by
    have hp : (A i ∪ A j).card = (B i ∪ B j).card := by
      simpa [Finset.biUnion_insert] using small {i,j} Finset.card_le_two
    have h₁ := Finset.card_union_add_card_inter (A i) (A j)
    have h₂ := Finset.card_union_add_card_inter (B i) (B j)
    have hi := single i
    have hj := single j
    omega
  have h₁ := Finset.card_sdiff_add_card_eq_card (subA D)
  have h₂ := Finset.card_sdiff_add_card_eq_card (subB D)
  have h₃ := laminar_cards hA hB single pair D
  omega

end LaminarFamilies

section SwitchPanels

variable {X V : Type} [Fintype V] [DecidableEq V] [DecidableEq X]

def erase (F : SimpleGraph V) (e : X → Sym2 V) (D : Finset X) : SimpleGraph V :=
  F.deleteEdges {a | ∃ i ∈ D, e i = a}

def degreeBound (G : SimpleGraph V) : Prop :=
  ∀ v, (@Finset.filter _ (fun z => G.Adj v z) (fun _ => Classical.propDecidable _)
    Finset.univ).card ≤ 3

def host (H : V → ℤ) (e : X → Sym2 V) (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ (∀ i, e i ∈ G.edgeSet) ∧
    (∀ v z, G.Adj v z → |H v - H z| = 1) ∧ degreeBound G

def agrees (H : V → ℤ) (o : V) (e : X → Sym2 V) (G J : SimpleGraph V) (D : Finset X) : Prop :=
  ∀ w b, trace (erase G e D) H o w b ↔ trace (erase J e D) H o w b

def determines (H : V → ℤ) (o : V) (e : X → Sym2 V) (panel : Finset (Finset X)) : Prop :=
  ∀ G J : SimpleGraph V, host H e G → host H e J →
    (∀ D ∈ panel, agrees H o e G J D) → ∀ D, agrees H o e G J D

structure Switches (T : Rooted V) (e : X → Sym2 V) where
  node : X → V
  ne_root : ∀ i, node i ≠ T.root
  edge_eq : ∀ i, parentEdge T (node i) = e i

variable {T U : Rooted V} {e : X → Sym2 V}

noncomputable def chooseSwitches (h : ∀ i, e i ∈ (tree T).edgeSet) : Switches T e where
  node i := Classical.choose (parentEdge_surj T (h i))
  ne_root i := (Classical.choose_spec (parentEdge_surj T (h i))).1
  edge_eq i := (Classical.choose_spec (parentEdge_surj T (h i))).2

def cuts (S : Switches T e) (D : Finset X) : Finset V := D.image S.node

lemma root_not_cut (S : Switches T e) (D : Finset X) : T.root ∉ cuts S D := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact S.ne_root i hi

lemma erase_prune (S : Switches T e) (D : Finset X) :
    erase (tree T) e D = prune T (cuts S D) := by
  unfold erase prune cuts
  congr 1
  ext a
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.image_image, Finset.mem_image]
  simp only [Function.comp_apply, S.edge_eq]

def switchFrame (S : Switches T e) (D : Finset X) :
    Frame (prune T (cuts S D)) T.root := frame T (cuts S D) (root_not_cut S D)

lemma compare_switches (S : Switches T e) (R : Switches U e)
    {H : V → ℤ} {o : V} (ht : T.root = o) (hu : U.root = o)
    (h₀ : H o = 0) (h₁ : ∀ v, H v = 0 ∨ H v = 1)
    (hf : fit (tree T) H) (hj : fit (tree U) H) (D : Finset X) :
    agrees H o e (tree T) (tree U) D ↔
      ∀ d, profile (switchFrame S D) d = profile (switchFrame R D) d := by
  have h := trace_iff_profile (switchFrame S D) (switchFrame R D) H
    (prune_fit T _ hf) (prune_fit U _ hj)
    (fun v _ => height_depth T (ht.symm ▸ h₀) h₁ hf v)
    (fun v _ => height_depth U (hu.symm ▸ h₀) h₁ hj v)
  have hx : (∀ w b, trace (prune T (cuts S D)) H T.root w b ↔
      trace (prune U (cuts R D)) H U.root w b) ↔ agrees H o e (tree T) (tree U) D := by
    unfold agrees
    rw [erase_prune S, erase_prune R, ht, hu]
  exact hx.symm.trans h

def layer (T : Rooted V) (d : ℕ) : Finset V := Finset.univ.filter fun v => T.depth v = d

def loss (S : Switches T e) (d : ℕ) (i : X) : Finset V :=
  (layer T d).filter (fun v => S.node i ∈ trail T v)

lemma loss_laminar (S : Switches T e) (d : ℕ) : laminar (loss S d) := by
  intro i j
  by_cases hd : Disjoint (loss S d i) (loss S d j)
  · exact Or.inr (Or.inr hd)
  have hne : (loss S d i ∩ loss S d j).Nonempty := by
    exact Finset.nonempty_iff_ne_empty.mpr
      (fun he => hd (Finset.disjoint_iff_inter_eq_empty.mpr he))
  obtain ⟨v, hv⟩ := hne
  have hi := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
  have hj := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
  rcases trail_order T hi hj with he | he | he
  · exact Or.inl fun _ h => by simpa only [loss, he] using h
  · exact Or.inr (Or.inl (fun _ h =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
        trail_trans T he (Finset.mem_filter.mp h).2⟩))
  · exact Or.inl (fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
      trail_trans T he (Finset.mem_filter.mp h).2⟩)

lemma profile_loss (S : Switches T e) (D : Finset X) (d : ℕ) :
    profile (switchFrame S D) d = (layer T d \ D.biUnion (loss S d)).card := by
  unfold profile
  apply congrArg Finset.card
  ext v
  change v ∈ (live T (cuts S D)).filter (fun v => T.depth v = d) ↔
    v ∈ layer T d \ D.biUnion (loss S d)
  simp only [Finset.mem_filter, Finset.mem_sdiff, layer, Finset.mem_univ,
    true_and, Finset.mem_biUnion, loss, mem_live, cuts, Finset.mem_image]
  constructor
  · rintro ⟨hl, hd⟩
    refine ⟨hd, ?_⟩
    rintro ⟨i, hi, _, ht⟩
    exact hl _ ht ⟨i, hi, rfl⟩
  · rintro ⟨hd, hl⟩
    refine ⟨fun x hx hh => ?_, hd⟩
    obtain ⟨i, hi, rfl⟩ := hh
    exact hl ⟨i, hi, hd, hx⟩

lemma profile_small (S : Switches T e) (R : Switches U e)
    (h : ∀ D : Finset X, D.card ≤ 2 →
      ∀ d, profile (switchFrame S D) d = profile (switchFrame R D) d)
    (D : Finset X) (d : ℕ) :
    profile (switchFrame S D) d = profile (switchFrame R D) d := by
  rw [profile_loss, profile_loss]
  refine layer_complem_cards (loss_laminar S d) (loss_laminar R d)
    (fun i => Finset.filter_subset _ _) (fun i => Finset.filter_subset _ _) ?_ D
  intro E hE
  simpa only [profile_loss] using h E hE d

lemma host_fit {H : V → ℤ} {G : SimpleGraph V} (h : host H e G) : fit G H := by
  intro v z hz
  have hd := h.2.2.1 v z hz
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hd
  exact hd

lemma sufficient {H : V → ℤ} {o : V} (h₀ : H o = 0)
    (h₁ : ∀ v, H v = 0 ∨ H v = 1) (panel : Finset (Finset X))
    (hp : ∀ D : Finset X, D.card ≤ 2 → D ∈ panel) : determines H o e panel := by
  intro G J hg hj hp'
  let T := fromTree hg.1 o
  let U := fromTree hj.1 o
  have hT : tree T = G := tree_fromTree hg.1 o
  have hU : tree U = J := tree_fromTree hj.1 o
  let S : Switches T e := chooseSwitches (hT.symm ▸ hg.2.1)
  let R : Switches U e := chooseSwitches (hU.symm ▸ hj.2.1)
  have hcmp := compare_switches S R rfl rfl h₀ h₁ (hT.symm ▸ host_fit hg) (hU.symm ▸ host_fit hj)
  rw [hT, hU] at hcmp
  intro D
  exact (hcmp D).mpr (profile_small S R (fun E hE => (hcmp E).mp (hp' E (hp E hE))) D)

end SwitchPanels

section Gadgets

variable {V : Type} [Fintype V] [DecidableEq V]
variable {X : Type} [DecidableEq X]

def children (T : Rooted V) (v : V) : Finset V :=
  Finset.univ.filter fun z => z ≠ T.root ∧ T.parent z = v

lemma mem_children (T : Rooted V) {v z : V} :
    z ∈ children T v ↔ z ≠ T.root ∧ T.parent z = v := by
  simp [children]

lemma bounded_of_children (T : Rooted V) (h : ∀ v, (children T v).card ≤ 2) :
    degreeBound (tree T) := by
  classical
  intro v
  have hs : (@Finset.filter _ (fun z => (tree T).Adj v z)
      (fun _ => Classical.propDecidable _) Finset.univ) ⊆
      insert (T.parent v) (children T v) := by
    intro z hz
    rcases (tree_adj T).mp (Finset.mem_filter.mp hz).2 with ⟨_, he⟩ | hh
    · exact Finset.mem_insert.mpr (Or.inl he.symm)
    · exact Finset.mem_insert.mpr (Or.inr ((mem_children T).mpr hh))
  have h₁ := Finset.card_le_card hs
  have h₂ := Finset.card_insert_le (T.parent v) (children T v)
  have h₃ := h v
  omega

lemma rooted_host {T : Rooted V} {e : X → Sym2 V} (S : Switches T e) (H : V → ℤ)
    (hh : ∀ v, H v = depthHeight (T.depth v)) (hd : degreeBound (tree T)) :
    host H e (tree T) := by
  refine ⟨tree_isTree T, ?_, ?_, hd⟩
  · intro i
    rw [← S.edge_eq i]
    exact parentEdge_mem T (S.ne_root i)
  · intro v z hz
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
    exact fit_of_height_depth T hh v z hz

abbrev Vert (m : ℕ) := Fin (2*m+5)

def baseRoot (m : ℕ) : Vert m := ⟨0, by omega⟩

def baseHeight {m : ℕ} (v : Vert m) : ℤ := depthHeight v.val

lemma baseHeight_zero (m : ℕ) : baseHeight (baseRoot m) = 0 := rfl

lemma baseHeight_binary {m : ℕ} (v : Vert m) : baseHeight v = 0 ∨ baseHeight v = 1 := by
  unfold baseHeight depthHeight
  omega

def oddEnd {m : ℕ} (i : Fin m) : Vert m := ⟨2*i.val+1, by have := i.isLt; omega⟩
def evenEnd {m : ℕ} (i : Fin m) : Vert m := ⟨2*i.val+2, by have := i.isLt; omega⟩

def baseEdge {m : ℕ} (i : Fin m) : Sym2 (Vert m) := s(oddEnd i, evenEnd i)

lemma baseEdge_injective (m : ℕ) : Function.Injective (@baseEdge m) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with h | h
  · apply Fin.ext
    have h₁ := congrArg Fin.val h.1
    change 2*i.val+1 = 2*j.val+1 at h₁
    omega
  · have h₁ := congrArg Fin.val h.1
    change 2*i.val+1 = 2*j.val+2 at h₁
    omega

lemma baseEdge_disjoint {m : ℕ} {i j : Fin m} (h : i ≠ j) (v : Vert m)
    (hv : v ∈ baseEdge i) : v ∉ baseEdge j := by
  intro hw
  have ne : i.val ≠ j.val := fun he => h (Fin.ext he)
  change v ∈ s(oddEnd i, evenEnd i) at hv
  change v ∈ s(oddEnd j, evenEnd j) at hw
  simp only [Sym2.mem_iff] at hv hw
  rcases hv with hv | hv <;> rcases hw with hw | hw <;>
    have he := congrArg Fin.val (hv.symm.trans hw) <;>
    simp only [oddEnd, evenEnd] at he <;> omega

def parentTable (k : Fin 3) (b : Bool) : List ℕ :=
  if k.val = 0 then
    if b then [0,0,3,0,3] else [0,0,1,2,1]
  else if k.val = 1 then
    if b then [0,6,1,0,3,0,3] else [0,2,3,0,3,0,1]
  else
    if b then [0,0,1,2,3,0,5,6,7] else [0,0,1,6,3,0,5,2,7]

def depthTable (k : Fin 3) (b : Bool) : List ℕ :=
  if k.val = 0 then
    if b then [0,1,2,1,2] else [0,1,2,3,2]
  else if k.val = 1 then
    if b then [0,3,4,1,2,1,2] else [0,3,2,1,2,1,4]
  else [0,1,2,3,4,1,2,3,4]

def gadgetParent (k : Fin 3) (b : Bool) (v : Vert k.val) : Vert k.val :=
  ⟨(parentTable k b)[v.val]?.getD 0 % (2*k.val+5), Nat.mod_lt _ (by omega)⟩

def gadgetDepth (k : Fin 3) (b : Bool) (v : Vert k.val) : ℕ :=
  (depthTable k b)[v.val]?.getD 0

lemma gadget_depth_at_root : ∀ (k : Fin 3) (b : Bool), gadgetDepth k b (baseRoot k.val) = 0 := by
  decide +kernel

lemma gadget_parent_depth : ∀ (k : Fin 3) (b : Bool) (v : Vert k.val), v ≠ baseRoot k.val →
    gadgetDepth k b (gadgetParent k b v) + 1 = gadgetDepth k b v := by
  decide +kernel

def gadget (k : Fin 3) (b : Bool) : Rooted (Vert k.val) where
  root := baseRoot k.val
  parent := gadgetParent k b
  depth := gadgetDepth k b
  root_depth := gadget_depth_at_root k b
  parent_depth := gadget_parent_depth k b _

lemma gadget_children : ∀ (k : Fin 3) (b : Bool) (v : Vert k.val),
    (children (gadget k b) v).card ≤ 2 := by
  decide +kernel

lemma gadget_parity : ∀ (k : Fin 3) (b : Bool) (v : Vert k.val),
    (gadget k b).depth v % 2 = v.val % 2 := by
  decide +kernel

lemma gadget_depth_lt : ∀ (k : Fin 3) (b : Bool) (v : Vert k.val), (gadget k b).depth v < 9 := by
  decide +kernel

lemma gadget_paired : ∀ (k : Fin 3) (b : Bool) (i : Fin k.val),
    gadgetParent k b (evenEnd i) = oddEnd i ∨ gadgetParent k b (oddEnd i) = evenEnd i := by
  decide +kernel

def gadgetSwitch (k : Fin 3) (b : Bool) : Switches (gadget k b) (@baseEdge k.val) where
  node i := if gadgetParent k b (evenEnd i) = oddEnd i then evenEnd i else oddEnd i
  ne_root := by
    intro i
    split
    · intro h
      have hv := congrArg Fin.val h
      change 2*i.val+2 = 0 at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      change 2*i.val+1 = 0 at hv
      omega
  edge_eq := by
    intro i
    split
    · rename_i h
      change s(evenEnd i, gadgetParent k b (evenEnd i)) = s(oddEnd i, evenEnd i)
      rw [h]
      exact Sym2.eq_swap
    · rename_i h
      have h' := (gadget_paired k b i).resolve_left h
      change s(oddEnd i, gadgetParent k b (oddEnd i)) = s(oddEnd i, evenEnd i)
      rw [h']

def cutProfile (T : Rooted V) (C : Finset V) (d : ℕ) : ℕ :=
  ((live T C).filter (fun v => T.depth v = d)).card

lemma gadget_profiles_small : ∀ (k : Fin 3) (D : Finset (Fin k.val)) (d : Fin 9),
    D ≠ Finset.univ →
      cutProfile (gadget k true) (cuts (gadgetSwitch k true) D) d.val =
      cutProfile (gadget k false) (cuts (gadgetSwitch k false) D) d.val := by
  decide +kernel

lemma gadget_profiles_full : ∀ k : Fin 3, ∃ d : Fin 9,
    cutProfile (gadget k true) (cuts (gadgetSwitch k true) Finset.univ) d.val ≠
    cutProfile (gadget k false) (cuts (gadgetSwitch k false) Finset.univ) d.val := by
  decide +kernel

lemma gadget_profiles (k : Fin 3) (D : Finset (Fin k.val)) :
    (∀ d, cutProfile (gadget k true) (cuts (gadgetSwitch k true) D) d =
      cutProfile (gadget k false) (cuts (gadgetSwitch k false) D) d) ↔ D ≠ Finset.univ := by
  constructor
  · intro h he
    subst D
    obtain ⟨d, hd⟩ := gadget_profiles_full k
    exact hd (h d.val)
  · intro h d
    by_cases hd : d < 9
    · exact gadget_profiles_small k D ⟨d, hd⟩ h
    · have hz (b : Bool) : cutProfile (gadget k b) (cuts (gadgetSwitch k b) D) d = 0 := by
        apply congrArg Finset.card (show (live (gadget k b) (cuts (gadgetSwitch k b) D)).filter
          (fun v => (gadget k b).depth v = d) = ∅ from ?_)
        ext v
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        have hv := gadget_depth_lt k b v
        exact fun h' => hd (h'.2 ▸ hv)
      rw [hz true, hz false]

end Gadgets

section Grafting

def predVert {m : ℕ} (v : Vert m) : Vert m := ⟨v.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.isLt⟩

def tip (n k : ℕ) (x : Vert k) : Vert (n+k) := ⟨2*n+x.val, by have := x.isLt; omega⟩

def untip (n k : ℕ) (v : Vert (n+k)) (_ : 2*n ≤ v.val) : Vert k :=
  ⟨v.val - 2*n, by have := v.isLt; omega⟩

lemma tip_val (n k : ℕ) (x : Vert k) : (tip n k x).val = 2*n+x.val := rfl

lemma tip_inj (n k : ℕ) : Function.Injective (tip n k) := by
  intro x y h
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [tip_val] at he
  omega

lemma untip_tip (n k : ℕ) (x : Vert k) (h : 2*n ≤ (tip n k x).val) :
    untip n k (tip n k x) h = x := by
  apply Fin.ext
  change (2*n+x.val) - 2*n = x.val
  omega

lemma tip_untip (n k : ℕ) (v : Vert (n+k)) (h : 2*n ≤ v.val) : tip n k (untip n k v h) = v := by
  apply Fin.ext
  change 2*n+(v.val - 2*n) = v.val
  omega

def graftParent (n k : ℕ) (P : Rooted (Vert k)) (v : Vert (n+k)) : Vert (n+k) :=
  if h : v.val ≤ 2*n then predVert v else
    tip n k (P.parent (untip n k v (by omega)))

def graftDepth (n k : ℕ) (P : Rooted (Vert k)) (v : Vert (n+k)) : ℕ :=
  if h : v.val ≤ 2*n then v.val else 2*n + P.depth (untip n k v (by omega))

lemma graftDepth_tip (n k : ℕ) (P : Rooted (Vert k)) (hp : P.root = baseRoot k) (x : Vert k) :
    graftDepth n k P (tip n k x) = 2*n + P.depth x := by
  by_cases hx : x = P.root
  · subst x
    have hx' : (tip n k P.root).val = 2*n := by rw [tip_val, hp]; rfl
    simp [graftDepth, hx', P.root_depth]
  · have hx' : x.val ≠ 0 := fun h => hx (Fin.ext (by simpa [hp, baseRoot] using h))
    have hn : ¬(tip n k x).val ≤ 2*n := by simp only [tip_val]; omega
    simp only [graftDepth, dif_neg hn, untip_tip]

def graft (n k : ℕ) (P : Rooted (Vert k)) (hp : P.root = baseRoot k) : Rooted (Vert (n+k)) where
  root := baseRoot (n+k)
  parent := graftParent n k P
  depth := graftDepth n k P
  root_depth := by simp [graftDepth, baseRoot]
  parent_depth := by
    intro v hv
    by_cases h : v.val ≤ 2*n
    · have hv0 : v.val ≠ 0 := fun hz => hv (Fin.ext hz)
      have hpred : (predVert v).val ≤ 2*n := by change v.val - 1 ≤ _; omega
      rw [graftParent, dif_pos h, graftDepth, dif_pos hpred, graftDepth, dif_pos h]
      change v.val - 1 + 1 = v.val
      omega
    · let x := untip n k v (by omega)
      have hx : x ≠ P.root := by
        intro he
        have hv' := congrArg Fin.val he
        change v.val - 2*n = P.root.val at hv'
        rw [hp] at hv'
        change v.val - 2*n = 0 at hv'
        omega
      have hv' : v = tip n k x := (tip_untip n k v (by omega)).symm
      rw [graftParent, dif_neg h]
      change graftDepth n k P (tip n k (P.parent x)) + 1 = graftDepth n k P v
      rw [hv', graftDepth_tip n k P hp, graftDepth_tip n k P hp]
      have := P.parent_depth hx
      omega

lemma graft_depth_front (n k : ℕ) (P : Rooted (Vert k)) (hp : P.root = baseRoot k)
    {v : Vert (n+k)} (hv : v.val ≤ 2*n) : (graft n k P hp).depth v = v.val := dif_pos hv

lemma graft_parent_front (n k : ℕ) (P : Rooted (Vert k)) (hp : P.root = baseRoot k)
    {v : Vert (n+k)} (hv : v.val ≤ 2*n) : (graft n k P hp).parent v = predVert v := dif_pos hv

lemma graft_parent_tip (n k : ℕ) (P : Rooted (Vert k)) (hp : P.root = baseRoot k)
    {x : Vert k} (hx : x ≠ P.root) :
    (graft n k P hp).parent (tip n k x) = tip n k (P.parent x) := by
  have hx' : x.val ≠ 0 := fun h => hx (Fin.ext (by simpa [hp, baseRoot] using h))
  have hn : ¬(tip n k x).val ≤ 2*n := by simp only [tip_val]; omega
  simp only [graft, graftParent, dif_neg hn, untip_tip]

lemma graft_height (n k : ℕ) (P : Rooted (Vert k)) (hp : P.root = baseRoot k)
    (h : ∀ x, P.depth x % 2 = x.val % 2) (v : Vert (n+k)) :
    baseHeight v = depthHeight ((graft n k P hp).depth v) := by
  by_cases hv : v.val ≤ 2*n
  · rw [graft_depth_front n k P hp hv]
    rfl
  · let x := untip n k v (by omega)
    have he : v = tip n k x := (tip_untip n k v (by omega)).symm
    rw [he]
    unfold baseHeight
    change depthHeight (tip n k x).val = depthHeight (graftDepth n k P (tip n k x))
    rw [tip_val, graftDepth_tip n k P hp]
    unfold depthHeight
    have := h x
    omega

lemma graft_child_high (n k : ℕ) (P : Rooted (Vert k)) (hp : P.root = baseRoot k)
    {v z : Vert (n+k)} (hv : 2*n ≤ v.val) (hz : z ∈ children (graft n k P hp) v) :
    2*n < z.val := by
  by_contra hh
  have hz' := (mem_children _).mp hz
  have h0 : z.val ≠ 0 := fun h => hz'.1 (Fin.ext h)
  have he := congrArg Fin.val ((graft_parent_front n k P hp (Nat.le_of_not_gt hh)).symm.trans hz'.2)
  change z.val - 1 = v.val at he
  omega

lemma graft_children (n k : ℕ) (P : Rooted (Vert k)) (hp : P.root = baseRoot k)
    (h : ∀ x, (children P x).card ≤ 2) (v : Vert (n+k)) :
    (children (graft n k P hp) v).card ≤ 2 := by
  by_cases hv : v.val < 2*n
  · let u : Vert (n+k) := ⟨v.val+1, by omega⟩
    have hs : children (graft n k P hp) v ⊆ {u} := by
      intro z hz
      have hz' := (mem_children _).mp hz
      apply Finset.mem_singleton.mpr
      by_cases hc : z.val ≤ 2*n
      · apply Fin.ext
        have he := congrArg Fin.val ((graft_parent_front n k P hp hc).symm.trans hz'.2)
        have h0 : z.val ≠ 0 := fun hh => hz'.1 (Fin.ext hh)
        change z.val - 1 = v.val at he
        change z.val = v.val+1
        omega
      · let x := untip n k z (by omega)
        have hzx : tip n k x = z := tip_untip n k z (by omega)
        have hxn : x ≠ P.root := by
          intro he
          have hx := congrArg Fin.val hzx
          rw [he, hp, tip_val] at hx
          change 2*n+0 = z.val at hx
          omega
        have he := congrArg Fin.val ((graft_parent_tip n k P hp hxn).symm.trans
          (congrArg (graft n k P hp).parent hzx |>.trans hz'.2))
        simp only [tip_val] at he
        omega
    exact (Finset.card_le_card hs).trans (by simp)
  · have hv' : 2*n ≤ v.val := by omega
    let y := untip n k v hv'
    let f (z : Vert (n+k)) := if hz : 2*n ≤ z.val then untip n k z hz else P.root
    have fe (z : Vert (n+k)) (hz : 2*n < z.val) : tip n k (f z) = z := by
      simp only [f, dif_pos (Nat.le_of_lt hz), tip_untip]
    have hm : Set.MapsTo f (children (graft n k P hp) v) (children P y) := by
      intro z hz
      have hz' := (mem_children _).mp hz
      have hz0 := graft_child_high n k P hp hv' hz
      have hx : f z ≠ P.root := by
        intro he
        have hh := congrArg Fin.val (fe z hz0)
        rw [he, hp, tip_val] at hh
        change 2*n + 0 = z.val at hh
        omega
      apply (mem_children P).mpr
      refine ⟨hx, tip_inj n k ?_⟩
      rw [tip_untip n k v hv', ← graft_parent_tip n k P hp hx, fe z hz0]
      exact hz'.2
    have hi : Set.InjOn f (children (graft n k P hp) v) := by
      intro a ha b hb he
      calc
        a = tip n k (f a) := (fe a (graft_child_high n k P hp hv' ha)).symm
        _ = tip n k (f b) := congrArg _ he
        _ = b := fe b (graft_child_high n k P hp hv' hb)
    exact (Finset.card_le_card_of_injOn f hm hi).trans (h y)

end Grafting

section GraftSwitches

def rightIndex (n k : ℕ) (j : Fin k) : Fin (n+k) := ⟨n+j.val, by have := j.isLt; omega⟩

def tailIndex (n k : ℕ) (i : Fin (n+k)) (_ : n ≤ i.val) : Fin k :=
  ⟨i.val-n, by have := i.isLt; omega⟩

lemma right_tail (n k : ℕ) (i : Fin (n+k)) (h : n ≤ i.val) :
    rightIndex n k (tailIndex n k i h) = i := by
  apply Fin.ext
  change n+(i.val-n) = i.val
  omega

lemma tail_right (n k : ℕ) (j : Fin k) (h : n ≤ (rightIndex n k j).val) :
    tailIndex n k (rightIndex n k j) h = j := by
  apply Fin.ext
  change n+j.val-n = j.val
  omega

lemma tip_odd (n k : ℕ) (j : Fin k) : tip n k (oddEnd j) = oddEnd (rightIndex n k j) := by
  apply Fin.ext
  change 2*n+(2*j.val+1) = 2*(n+j.val)+1
  omega

lemma tip_even (n k : ℕ) (j : Fin k) : tip n k (evenEnd j) = evenEnd (rightIndex n k j) := by
  apply Fin.ext
  change 2*n+(2*j.val+2) = 2*(n+j.val)+2
  omega

variable {n k : ℕ} {P : Rooted (Vert k)} (hp : P.root = baseRoot k)
variable (S : Switches P (@baseEdge k))

def graftNode (i : Fin (n+k)) : Vert (n+k) :=
  if h : i.val < n then evenEnd i else tip n k (S.node (tailIndex n k i (by omega)))

lemma graftNode_left {i : Fin (n+k)} (h : i.val < n) : graftNode S i = evenEnd i := dif_pos h

lemma graftNode_right (j : Fin k) : graftNode S (rightIndex n k j) = tip n k (S.node j) := by
  have h : ¬(rightIndex n k j).val < n := by change ¬n+j.val < n; omega
  simp only [graftNode, dif_neg h, tail_right]

lemma tip_above (hp : P.root = baseRoot k) {x : Vert k} (h : x ≠ P.root) :
    2*n < (tip n k x).val := by
  have h0 : x.val ≠ 0 := fun e => h (Fin.ext (by simpa [hp, baseRoot] using e))
  rw [tip_val]
  omega

lemma tip_ne_root (hp : P.root = baseRoot k) {x : Vert k} (h : x ≠ P.root) :
    tip n k x ≠ baseRoot (n+k) := by
  intro he
  have hh := tip_above (n := n) hp h
  rw [he] at hh
  change 2*n < 0 at hh
  omega

def graftSwitch : Switches (graft n k P hp) (@baseEdge (n+k)) where
  node := graftNode S
  ne_root i := by
    by_cases h : i.val < n
    · rw [graftNode_left S h]
      intro he
      have hh := congrArg Fin.val he
      change 2*i.val+2 = 0 at hh
      omega
    · let j := tailIndex n k i (by omega)
      have hj : rightIndex n k j = i := right_tail n k i (by omega)
      rw [← hj, graftNode_right S]
      exact tip_ne_root hp (S.ne_root j)
  edge_eq i := by
    by_cases h : i.val < n
    · rw [graftNode_left S h]
      have he : (evenEnd i).val ≤ 2*n := by change 2*i.val+2 ≤ 2*n; omega
      have hpred : predVert (evenEnd i) = oddEnd i := by
        apply Fin.ext
        change 2*i.val+2-1 = 2*i.val+1
        omega
      change s(evenEnd i, (graft n k P hp).parent (evenEnd i)) = s(oddEnd i, evenEnd i)
      rw [graft_parent_front n k P hp he, hpred]
      exact Sym2.eq_swap
    · let j := tailIndex n k i (by omega)
      have hj : rightIndex n k j = i := right_tail n k i (by omega)
      rw [← hj, graftNode_right S]
      have hpe : parentEdge (graft n k P hp) (tip n k (S.node j)) =
          Sym2.map (tip n k) (parentEdge P (S.node j)) := by
        change s(tip n k (S.node j), (graft n k P hp).parent (tip n k (S.node j))) =
          s(tip n k (S.node j), tip n k (P.parent (S.node j)))
        rw [graft_parent_tip n k P hp (S.ne_root j)]
      rw [hpe, S.edge_eq j]
      change s(tip n k (oddEnd j), tip n k (evenEnd j)) =
        s(oddEnd (rightIndex n k j), evenEnd (rightIndex n k j))
      rw [tip_odd, tip_even]

def tailMask (D : Finset (Fin (n+k))) : Finset (Fin k) :=
  Finset.univ.filter (fun j => rightIndex n k j ∈ D)

lemma mem_tailMask (D : Finset (Fin (n+k))) (j : Fin k) :
    j ∈ tailMask D ↔ rightIndex n k j ∈ D := by simp [tailMask]

def tailFull (n k : ℕ) : Finset (Fin (n+k)) :=
  Finset.univ.filter (fun i => n ≤ i.val)

lemma mem_tailFull (i : Fin (n+k)) : i ∈ tailFull n k ↔ n ≤ i.val := by simp [tailFull]

def trunkClear (D : Finset (Fin (n+k))) : Prop := ∀ i ∈ D, n ≤ i.val

instance (D : Finset (Fin (n+k))) : Decidable (trunkClear D) := by
  unfold trunkClear
  infer_instance

lemma tailFull_clear : trunkClear (tailFull n k) := by
  intro i hi
  exact (mem_tailFull i).mp hi

lemma tailFull_tail : tailMask (tailFull n k) = Finset.univ := by
  ext j
  rw [mem_tailMask, mem_tailFull]
  simp only [Finset.mem_univ, iff_true]
  change n ≤ n+j.val
  omega

lemma eq_tailFull {D : Finset (Fin (n+k))} (h : trunkClear D) (hh : tailMask D = Finset.univ) :
    D = tailFull n k := by
  ext i
  rw [mem_tailFull]
  refine ⟨h i, fun hi => ?_⟩
  let j := tailIndex n k i hi
  have hj : j ∈ tailMask D := hh.symm ▸ Finset.mem_univ _
  have hd := (mem_tailMask D j).mp hj
  rwa [right_tail n k i hi] at hd

lemma cut_tip (D : Finset (Fin (n+k))) {x : Vert k} (hx : x ≠ P.root) :
    tip n k x ∈ cuts (graftSwitch hp S) D ↔ x ∈ cuts S (tailMask D) := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    change graftNode S i = tip n k x at he
    by_cases hni : i.val < n
    · rw [graftNode_left S hni] at he
      have hv := congrArg Fin.val he
      have hx' := tip_above (n := n) hp hx
      change 2*i.val+2 = (tip n k x).val at hv
      omega
    · let j := tailIndex n k i (by omega)
      have hj : rightIndex n k j = i := right_tail n k i (by omega)
      rw [← hj, graftNode_right S] at he
      exact Finset.mem_image.mpr ⟨j, (mem_tailMask D j).mpr (hj.symm ▸ hi), tip_inj n k he⟩
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨rightIndex n k j, (mem_tailMask D j).mp hj, ?_⟩
    change graftNode S (rightIndex n k j) = tip n k x
    rw [graftNode_right S, he]

lemma trail_front {v z : Vert (n+k)} (hv : v.val ≤ 2*n) :
    z ∈ trail (graft n k P hp) v ↔ 0 < z.val ∧ z.val ≤ v.val := by
  induction hn : v.val using Nat.strong_induction_on generalizing v with
  | ind a ih =>
    by_cases h : v = baseRoot (n+k)
    · subst v
      rw [show baseRoot (n+k) = (graft n k P hp).root from rfl, trail_root]
      rw [← hn]
      change z ∈ ([] : List (Vert (n+k))) ↔ 0 < z.val ∧ z.val ≤ 0
      simp <;> omega
    · have h0 : v.val ≠ 0 := fun h' => h (Fin.ext h')
      have hl : (predVert v).val < a := by change v.val - 1 < a; omega
      have hpv : (predVert v).val ≤ 2*n := by change v.val - 1 ≤ 2*n; omega
      rw [trail_cons _ h, graft_parent_front n k P hp hv, List.mem_cons,
        ih (predVert v).val hl (v := predVert v) hpv rfl]
      change z = v ∨ 0 < z.val ∧ z.val ≤ v.val-1 ↔ 0 < z.val ∧ z.val ≤ a
      constructor
      · rintro (rfl | hh)
        · omega
        · omega
      · intro he
        by_cases hev : z.val = v.val
        · exact Or.inl (Fin.ext hev)
        · exact Or.inr (by omega)

def frontClear (D : Finset (Fin (n+k))) (r : ℕ) : Prop :=
  ∀ i ∈ D, i.val < n → r < 2*i.val+2

lemma live_front (D : Finset (Fin (n+k))) {v : Vert (n+k)} (hv : v.val ≤ 2*n) :
    v ∈ live (graft n k P hp) (cuts (graftSwitch hp S) D) ↔ frontClear D v.val := by
  rw [mem_live]
  constructor
  · intro h i hi hni
    by_contra hvi
    have hh : evenEnd i ∈ trail (graft n k P hp) v :=
      (trail_front hp hv).mpr (by change 0 < 2*i.val+2 ∧ 2*i.val+2 ≤ v.val; omega)
    apply h _ hh
    exact Finset.mem_image.mpr ⟨i, hi, graftNode_left S hni⟩
  · intro h z hz hh
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hh
    change graftNode S i = z at he
    have hzz := (trail_front hp hv).mp hz
    by_cases hni : i.val < n
    · rw [graftNode_left S hni] at he
      rw [← he] at hzz
      have hh := h i hi hni
      change 0 < 2*i.val+2 ∧ 2*i.val+2 ≤ v.val at hzz
      omega
    · let j := tailIndex n k i (by omega)
      have hj : rightIndex n k j = i := right_tail n k i (by omega)
      rw [← hj, graftNode_right S] at he
      have hh := tip_above (n := n) hp (S.ne_root j)
      rw [he] at hh
      omega

lemma front_at_tip (D : Finset (Fin (n+k))) :
    frontClear D (2*n) ↔ trunkClear D := by
  constructor
  · intro h i hi
    by_contra hn
    have he := h i hi (by omega)
    omega
  · intro h i hi hni
    have he := h i hi
    omega

lemma live_tip (D : Finset (Fin (n+k))) (x : Vert k) :
    tip n k x ∈ live (graft n k P hp) (cuts (graftSwitch hp S) D) ↔
      x ∈ live P (cuts S (tailMask D)) ∧ trunkClear D := by
  induction hn : P.depth x using Nat.strong_induction_on generalizing x with
  | ind a ih =>
    by_cases hx : x = P.root
    · subst x
      have he : (tip n k P.root).val = 2*n := by rw [tip_val, hp]; rfl
      rw [live_front hp S D (Nat.le_of_eq he), he, front_at_tip, and_iff_right (live_root P _)]
    · rw [live_parent _ (tip_ne_root (n := n) hp hx), graft_parent_tip n k P hp hx, cut_tip hp S D hx,
        live_parent P hx]
      have hd := P.parent_depth hx
      rw [ih (P.depth (P.parent x)) (by omega) (P.parent x) rfl, and_assoc]

end GraftSwitches

section GraftProfiles

variable {n k : ℕ} {P Q : Rooted (Vert k)}
variable (hp : P.root = baseRoot k) (hq : Q.root = baseRoot k)
variable (S : Switches P (@baseEdge k)) (R : Switches Q (@baseEdge k))

lemma depth_front_iff (v : Vert (n+k)) (d : ℕ) (hd : d < 2*n) :
    (graft n k P hp).depth v = d ↔ v.val = d := by
  by_cases hv : v.val ≤ 2*n
  · rw [graft_depth_front n k P hp hv]
  · have he : v = tip n k (untip n k v (by omega)) := (tip_untip n k v (by omega)).symm
    have hdep : (graft n k P hp).depth v =
        2*n + P.depth (untip n k v (by omega)) := by
      conv_lhs => rw [he]
      exact graftDepth_tip n k P hp _
    omega

lemma profile_front_eq (D : Finset (Fin (n+k))) (d : ℕ) (hd : d < 2*n) :
    cutProfile (graft n k P hp) (cuts (graftSwitch hp S) D) d =
      cutProfile (graft n k Q hq) (cuts (graftSwitch hq R) D) d := by
  unfold cutProfile
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter, depth_front_iff hp v d hd, depth_front_iff hq v d hd]
  by_cases hv : v.val = d
  · have hv' : v.val ≤ 2*n := by omega
    rw [live_front hp S D hv', live_front hq R D hv']
  · simp [hv]

lemma vertex_at_tail (v : Vert (n+k)) {d : ℕ} (hd : (graft n k P hp).depth v = 2*n+d) :
    2*n ≤ v.val := by
  by_contra h
  have hv : v.val ≤ 2*n := by omega
  rw [graft_depth_front n k P hp hv] at hd
  omega

lemma profile_tail (D : Finset (Fin (n+k))) (d : ℕ) :
    cutProfile (graft n k P hp) (cuts (graftSwitch hp S) D) (2*n+d) =
      if trunkClear D then cutProfile P (cuts S (tailMask D)) d else 0 := by
  classical
  by_cases hc : trunkClear D
  · rw [if_pos hc]
    unfold cutProfile
    symm
    refine Finset.card_bij (fun x _ => tip n k x) ?_ (fun _ _ _ _ he => tip_inj n k he) ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hl, hd⟩
      apply Finset.mem_filter.mpr
      exact ⟨(live_tip hp S D x).mpr ⟨hl, hc⟩, by
        change graftDepth n k P (tip n k x) = _
        rw [graftDepth_tip n k P hp, hd]⟩
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hl, hd⟩
      have ht := vertex_at_tail hp v hd
      let x := untip n k v ht
      have he : tip n k x = v := tip_untip n k v ht
      have hx := (live_tip hp S D x).mp (he.symm ▸ hl)
      refine ⟨x, Finset.mem_filter.mpr ⟨hx.1, ?_⟩, he⟩
      have hd' : (graft n k P hp).depth (tip n k x) = 2*n+d := he.symm ▸ hd
      change graftDepth n k P (tip n k x) = _ at hd'
      rw [graftDepth_tip n k P hp] at hd'
      omega
  · rw [if_neg hc]
    unfold cutProfile
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hl, hd⟩
    have ht := vertex_at_tail hp v hd
    let x := untip n k v ht
    have he : tip n k x = v := tip_untip n k v ht
    exact hc ((live_tip hp S D x).mp (he.symm ▸ hl)).2

lemma appended_profiles (n : ℕ) (k : Fin 3) (D : Finset (Fin (n+k.val))) :
    (∀ d,
      profile (switchFrame (graftSwitch (n := n) rfl (gadgetSwitch k true)) D) d =
      profile (switchFrame (graftSwitch (n := n) rfl (gadgetSwitch k false)) D) d) ↔
      D ≠ tailFull n k.val := by
  classical
  let P := gadget k true
  let Q := gadget k false
  let S := gadgetSwitch k true
  let R := gadgetSwitch k false
  change (∀ d, cutProfile (graft n k.val P rfl) (cuts (graftSwitch rfl S) D) d =
    cutProfile (graft n k.val Q rfl) (cuts (graftSwitch rfl R) D) d) ↔ _
  constructor
  · intro h he
    subst D
    have hc : trunkClear (tailFull n k.val) := tailFull_clear
    apply (gadget_profiles k Finset.univ).mp ?_ rfl
    intro d
    have hd := h (2*n+d)
    rw [profile_tail rfl S, profile_tail rfl R, if_pos hc, if_pos hc, tailFull_tail] at hd
    exact hd
  · intro h d
    by_cases hd : d < 2*n
    · exact profile_front_eq rfl rfl S R D d hd
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hd)
      rw [profile_tail rfl S, profile_tail rfl R]
      by_cases hc : trunkClear D
      · rw [if_pos hc, if_pos hc]
        exact (gadget_profiles k (tailMask D)).mpr (fun he => h (eq_tailFull hc he)) j
      · rw [if_neg hc, if_neg hc]

end GraftProfiles

section Renaming

variable {V W X Y : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable [DecidableEq X] [DecidableEq Y] [Fintype X]

def renamed (T : Rooted V) (f : V ≃ W) : Rooted W where
  root := f T.root
  parent w := f (T.parent (f.symm w))
  depth w := T.depth (f.symm w)
  root_depth := by simp [T.root_depth]
  parent_depth := by
    intro w h
    simp only [Equiv.symm_apply_apply]
    apply T.parent_depth
    intro he
    exact h ((f.apply_symm_apply w).symm.trans (congrArg f he))

lemma renamed_parent (T : Rooted V) (f : V ≃ W) (v : V) :
    (renamed T f).parent (f v) = f (T.parent v) := by simp [renamed]

lemma renamed_depth (T : Rooted V) (f : V ≃ W) (v : V) :
    (renamed T f).depth (f v) = T.depth v := by simp [renamed]

lemma renamed_edge (T : Rooted V) (f : V ≃ W) (v : V) :
    parentEdge (renamed T f) (f v) = Sym2.map f (parentEdge T v) := by
  change s(f v, (renamed T f).parent (f v)) = s(f v, f (T.parent v))
  rw [renamed_parent]

lemma card_via_equiv (f : V ≃ W) (A : Finset V) (B : Finset W)
    (h : ∀ v, f v ∈ B ↔ v ∈ A) : A.card = B.card := by
  refine Finset.card_bij (fun v _ => f v) (fun v hv => (h v).mpr hv)
    (fun _ _ _ _ he => f.injective he) ?_
  intro w hw
  obtain ⟨v, rfl⟩ := f.surjective w
  exact ⟨v, (h v).mp hw, rfl⟩

lemma renamed_children (T : Rooted V) (f : V ≃ W)
    (h : ∀ v, (children T v).card ≤ 2) (w : W) :
    (children (renamed T f) w).card ≤ 2 := by
  obtain ⟨v, rfl⟩ := f.surjective w
  have he : (children T v).card = (children (renamed T f) (f v)).card := by
    apply card_via_equiv f
    intro z
    rw [mem_children, mem_children, renamed_parent]
    change (f z ≠ f T.root ∧ f (T.parent z) = f v) ↔ _
    rw [show f z ≠ f T.root ↔ z ≠ T.root from not_congr f.injective.eq_iff,
      f.injective.eq_iff]
  rw [← he]
  exact h v

lemma climb_renamed (T : Rooted V) (f : V ≃ W) (d : ℕ) (v : V) :
    climb (renamed T f) d (f v) = (climb T d v).map f := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    by_cases hv : v = T.root
    · subst v
      simp [climb, renamed]
    · have hf : f v ≠ (renamed T f).root := fun h => hv (f.injective h)
      simp [climb, hv, hf, renamed_parent, ih]

lemma trail_renamed (T : Rooted V) (f : V ≃ W) (v : V) :
    trail (renamed T f) (f v) = (trail T v).map f := by
  unfold trail
  rw [renamed_depth, climb_renamed]

lemma live_renamed (T : Rooted V) (f : V ≃ W) (C : Finset V) (v : V) :
    f v ∈ live (renamed T f) (C.image f) ↔ v ∈ live T C := by
  rw [mem_live, mem_live, trail_renamed]
  constructor
  · intro h x hx hc
    exact h (f x) (List.mem_map_of_mem hx) (Finset.mem_image_of_mem _ hc)
  · intro h w hw hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hc
    exact h x hx (f.injective he ▸ hz)

variable {T : Rooted V} {e : X → Sym2 V} {e' : Y → Sym2 W}

def renameSwitch (S : Switches T e) (f : V ≃ W) (g : X ≃ Y)
    (he : ∀ i, Sym2.map f (e i) = e' (g i)) : Switches (renamed T f) e' where
  node i := f (S.node (g.symm i))
  ne_root i h := S.ne_root (g.symm i) (f.injective h)
  edge_eq i := by rw [renamed_edge, S.edge_eq, he, g.apply_symm_apply]

def pullMask (g : X ≃ Y) (D : Finset Y) : Finset X :=
  Finset.univ.filter (fun i => g i ∈ D)

lemma mem_pullMask (g : X ≃ Y) (D : Finset Y) (i : X) :
    i ∈ pullMask g D ↔ g i ∈ D := by simp [pullMask]

lemma cuts_renamed (S : Switches T e) (f : V ≃ W) (g : X ≃ Y)
    (he : ∀ i, Sym2.map f (e i) = e' (g i)) (D : Finset Y) :
    cuts (renameSwitch S f g he) D = (cuts S (pullMask g D)).image f := by
  ext w
  simp only [cuts, Finset.image_image, Finset.mem_image, Function.comp_apply, renameSwitch,
    mem_pullMask]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨g.symm i, by simpa only [g.apply_symm_apply] using hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨g i, hi, by simpa only [g.symm_apply_apply] using h⟩

lemma profile_renamed (S : Switches T e) (f : V ≃ W) (g : X ≃ Y)
    (he : ∀ i, Sym2.map f (e i) = e' (g i)) (D : Finset Y) (d : ℕ) :
    profile (switchFrame (renameSwitch S f g he) D) d =
      profile (switchFrame S (pullMask g D)) d := by
  change cutProfile (renamed T f) (cuts (renameSwitch S f g he) D) d =
    cutProfile T (cuts S (pullMask g D)) d
  rw [cuts_renamed]
  symm
  apply card_via_equiv f
  intro v
  simp only [Finset.mem_filter, live_renamed, renamed_depth]

end Renaming

section IndexPermutations

variable {m : ℕ}

def leftIndex (n k : ℕ) (j : Fin n) : Fin (n+k) := ⟨j.val, by have := j.isLt; omega⟩

def frontOrder (D : Finset (Fin m)) : Fin Dᶜ.card ≃ ↥(Dᶜ : Finset (Fin m)) :=
  (Dᶜ.orderIsoOfFin rfl).toEquiv

def backOrder (D : Finset (Fin m)) : Fin D.card ≃ D :=
  (D.orderIsoOfFin rfl).toEquiv

def maskIndex (D : Finset (Fin m)) (i : Fin (Dᶜ.card+D.card)) : Fin m :=
  if h : i.val < Dᶜ.card then (frontOrder D ⟨i.val, h⟩).val else
    (backOrder D (tailIndex Dᶜ.card D.card i (by omega))).val

lemma maskIndex_mem (D : Finset (Fin m)) (i : Fin (Dᶜ.card+D.card)) :
    maskIndex D i ∈ D ↔ Dᶜ.card ≤ i.val := by
  unfold maskIndex
  split
  · rename_i h
    have hh := (frontOrder D ⟨i.val,h⟩).property
    rw [Finset.mem_compl] at hh
    simp [hh, Nat.not_le_of_lt h]
  · rename_i h
    exact iff_of_true (backOrder D _).property (by omega)

lemma maskIndex_left (D : Finset (Fin m)) (i : Fin Dᶜ.card) :
    maskIndex D (leftIndex Dᶜ.card D.card i) = (frontOrder D i).val := by
  have h : (leftIndex Dᶜ.card D.card i).val < Dᶜ.card := i.isLt
  rw [maskIndex, dif_pos h]
  exact congrArg (fun j : Fin Dᶜ.card => (frontOrder D j).val) (Fin.ext rfl)

lemma maskIndex_right (D : Finset (Fin m)) (i : Fin D.card) :
    maskIndex D (rightIndex Dᶜ.card D.card i) = (backOrder D i).val := by
  have h : ¬(rightIndex Dᶜ.card D.card i).val < Dᶜ.card := by
    change ¬Dᶜ.card+i.val < Dᶜ.card
    omega
  simp only [maskIndex, dif_neg h, tail_right]

lemma maskIndex_bijective (D : Finset (Fin m)) : Function.Bijective (maskIndex D) := by
  constructor
  · intro i j he
    have hh : Dᶜ.card ≤ i.val ↔ Dᶜ.card ≤ j.val := by
      rw [← maskIndex_mem D i, ← maskIndex_mem D j, he]
    by_cases hi : i.val < Dᶜ.card
    · have hj : j.val < Dᶜ.card := by omega
      rw [maskIndex, dif_pos hi, maskIndex, dif_pos hj] at he
      have h := (frontOrder D).injective (Subtype.ext he)
      exact Fin.ext (congrArg (fun x : Fin Dᶜ.card => x.val) h)
    · have hj : ¬j.val < Dᶜ.card := by omega
      rw [maskIndex, dif_neg hi, maskIndex, dif_neg hj] at he
      have hv := congrArg Fin.val ((backOrder D).injective (Subtype.ext he))
      apply Fin.ext
      change i.val-Dᶜ.card = j.val-Dᶜ.card at hv
      omega
  · intro j
    by_cases hj : j ∈ D
    · let i := (backOrder D).symm ⟨j, hj⟩
      refine ⟨rightIndex Dᶜ.card D.card i, ?_⟩
      rw [maskIndex_right]
      exact congrArg Subtype.val ((backOrder D).apply_symm_apply ⟨j, hj⟩)
    · have hj' : j ∈ Dᶜ := Finset.mem_compl.mpr hj
      let i := (frontOrder D).symm ⟨j, hj'⟩
      refine ⟨leftIndex Dᶜ.card D.card i, ?_⟩
      rw [maskIndex_left]
      exact congrArg Subtype.val ((frontOrder D).apply_symm_apply ⟨j, hj'⟩)

noncomputable def maskEquiv (D : Finset (Fin m)) : Fin (Dᶜ.card+D.card) ≃ Fin m :=
  Equiv.ofBijective _ (maskIndex_bijective D)

lemma maskEquiv_mem (D : Finset (Fin m)) (i : Fin (Dᶜ.card+D.card)) :
    maskEquiv D i ∈ D ↔ Dᶜ.card ≤ i.val := maskIndex_mem D i

lemma maskEquiv_pull (D E : Finset (Fin m)) :
    pullMask (maskEquiv D) E = tailFull Dᶜ.card D.card ↔ E = D := by
  constructor
  · intro h
    ext j
    obtain ⟨i, rfl⟩ := (maskEquiv D).surjective j
    rw [← mem_pullMask, h, mem_tailFull, maskEquiv_mem]
  · rintro rfl
    ext i
    rw [mem_pullMask, mem_tailFull, maskEquiv_mem]

lemma mask_card (D : Finset (Fin m)) : Dᶜ.card+D.card = m := by
  have h := Finset.card_le_univ D
  rw [Finset.card_compl, Fintype.card_fin] 
  rw [Fintype.card_fin] at h
  omega

variable {l : ℕ}

def vertexMap (h : m = l) (g : Fin m → Fin l) (v : Vert m) : Vert l :=
  if hv : 0 < v.val ∧ v.val ≤ 2*m then
    let i : Fin m := ⟨(v.val-1)/2, by omega⟩
    ⟨2*(g i).val+1+(v.val-1) % 2, by have := (g i).isLt; omega⟩
  else ⟨v.val, by have := v.isLt; omega⟩

lemma vertexMap_odd (h : m = l) (g : Fin m → Fin l) (i : Fin m) :
    vertexMap h g (oddEnd i) = oddEnd (g i) := by
  have hi : 0 < (oddEnd i).val ∧ (oddEnd i).val ≤ 2*m := by
    have := i.isLt
    change 0 < 2*i.val+1 ∧ 2*i.val+1 ≤ 2*m
    omega
  have he (p : ((oddEnd i).val-1)/2 < m) :
      (⟨((oddEnd i).val-1)/2, p⟩ : Fin m) = i := by
    apply Fin.ext
    change (2*i.val+1-1)/2 = i.val
    omega
  apply Fin.ext
  rw [vertexMap, dif_pos hi]
  simp only [he]
  change 2*(g i).val+1+(2*i.val+1-1) % 2 = 2*(g i).val+1
  omega

lemma vertexMap_even (h : m = l) (g : Fin m → Fin l) (i : Fin m) :
    vertexMap h g (evenEnd i) = evenEnd (g i) := by
  have hi : 0 < (evenEnd i).val ∧ (evenEnd i).val ≤ 2*m := by
    have := i.isLt
    change 0 < 2*i.val+2 ∧ 2*i.val+2 ≤ 2*m
    omega
  have he (p : ((evenEnd i).val-1)/2 < m) :
      (⟨((evenEnd i).val-1)/2, p⟩ : Fin m) = i := by
    apply Fin.ext
    change (2*i.val+2-1)/2 = i.val
    omega
  apply Fin.ext
  rw [vertexMap, dif_pos hi]
  simp only [he]
  change 2*(g i).val+1+(2*i.val+2-1) % 2 = 2*(g i).val+2
  omega

lemma vertexMap_unpaired (h : m = l) (g : Fin m → Fin l) {v : Vert m}
    (hv : ¬(0 < v.val ∧ v.val ≤ 2*m)) : (vertexMap h g v).val = v.val := by
  rw [vertexMap, dif_neg hv]

lemma endpoints {v : Vert m} (hv : 0 < v.val ∧ v.val ≤ 2*m) :
    ∃ i : Fin m, v = oddEnd i ∨ v = evenEnd i := by
  let i : Fin m := ⟨(v.val-1)/2, by omega⟩
  refine ⟨i, ?_⟩
  by_cases hi : (v.val-1) % 2 = 0
  · left
    apply Fin.ext
    change v.val = 2*((v.val-1)/2)+1
    omega
  · right
    apply Fin.ext
    change v.val = 2*((v.val-1)/2)+2
    omega

lemma vertexMap_inverse (h : m = l) (g : Fin m ≃ Fin l) (v : Vert m) :
    vertexMap h.symm g.symm (vertexMap h g v) = v := by
  by_cases hv : 0 < v.val ∧ v.val ≤ 2*m
  · obtain ⟨i, rfl | rfl⟩ := endpoints hv
    · rw [vertexMap_odd, vertexMap_odd, g.symm_apply_apply]
    · rw [vertexMap_even, vertexMap_even, g.symm_apply_apply]
  · have he := vertexMap_unpaired h g hv
    have hh : ¬(0 < (vertexMap h g v).val ∧ (vertexMap h g v).val ≤ 2*l) := by
      rw [he, ← h]
      exact hv
    exact Fin.ext ((vertexMap_unpaired h.symm g.symm hh).trans he)

def vertexEquiv (h : m = l) (g : Fin m ≃ Fin l) : Vert m ≃ Vert l where
  toFun := vertexMap h g
  invFun := vertexMap h.symm g.symm
  left_inv := vertexMap_inverse h g
  right_inv := vertexMap_inverse h.symm g.symm

lemma vertexEquiv_root (h : m = l) (g : Fin m ≃ Fin l) :
    vertexEquiv h g (baseRoot m) = baseRoot l := by
  apply Fin.ext
  exact vertexMap_unpaired h g (by change ¬(0 < 0 ∧ 0 ≤ 2*m); omega)

lemma vertexEquiv_edge (h : m = l) (g : Fin m ≃ Fin l) (i : Fin m) :
    Sym2.map (vertexEquiv h g) (baseEdge i) = baseEdge (g i) := by
  change s(vertexMap h g (oddEnd i), vertexMap h g (evenEnd i)) =
    s(oddEnd (g i), evenEnd (g i))
  rw [vertexMap_odd, vertexMap_even]

lemma vertexEquiv_height (h : m = l) (g : Fin m ≃ Fin l) (v : Vert m) :
    baseHeight (vertexEquiv h g v) = baseHeight v := by
  change baseHeight (vertexMap h g v) = baseHeight v
  by_cases hv : 0 < v.val ∧ v.val ≤ 2*m
  · obtain ⟨i, rfl | rfl⟩ := endpoints hv
    · rw [vertexMap_odd]
      unfold baseHeight depthHeight
      change (((2*(g i).val+1) % 2 : ℕ) : ℤ) = (((2*i.val+1) % 2 : ℕ) : ℤ)
      omega
    · rw [vertexMap_even]
      unfold baseHeight depthHeight
      change (((2*(g i).val+2) % 2 : ℕ) : ℤ) = (((2*i.val+2) % 2 : ℕ) : ℤ)
      omega
  · unfold baseHeight
    rw [vertexMap_unpaired h g hv]

end IndexPermutations

section Criterion

lemma distinguishing_pair (m : ℕ) (D : Finset (Fin m)) (hD : D.card ≤ 2) :
    ∃ G J : SimpleGraph (Vert m), host baseHeight baseEdge G ∧ host baseHeight baseEdge J ∧
      ∀ E, agrees baseHeight (baseRoot m) baseEdge G J E ↔ E ≠ D := by
  let n := Dᶜ.card
  let k : Fin 3 := ⟨D.card, by omega⟩
  have hn : n+k.val = m := mask_card D
  let g : Fin (n+k.val) ≃ Fin m := maskEquiv D
  let f : Vert (n+k.val) ≃ Vert m := vertexEquiv hn g
  have he (i : Fin (n+k.val)) : Sym2.map f (baseEdge i) = baseEdge (g i) :=
    vertexEquiv_edge hn g i
  let T (b : Bool) := graft n k.val (gadget k b) rfl
  let S (b : Bool) : Switches (T b) (@baseEdge (n+k.val)) :=
    graftSwitch rfl (gadgetSwitch k b)
  let U (b : Bool) := renamed (T b) f
  let R (b : Bool) : Switches (U b) (@baseEdge m) := renameSwitch (S b) f g he
  have hr (b : Bool) : (U b).root = baseRoot m := vertexEquiv_root hn g
  have hh (b : Bool) (v : Vert m) : baseHeight v = depthHeight ((U b).depth v) := by
    obtain ⟨x, rfl⟩ := f.surjective v
    change baseHeight (f x) = depthHeight ((renamed (T b) f).depth (f x))
    rw [renamed_depth, vertexEquiv_height hn g x]
    exact graft_height n k.val (gadget k b) rfl (gadget_parity k b) x
  have hhost (b : Bool) : host baseHeight baseEdge (tree (U b)) := by
    apply rooted_host (R b) _ (hh b)
    apply bounded_of_children
    exact renamed_children (T b) f
      (graft_children n k.val (gadget k b) rfl (gadget_children k b))
  refine ⟨tree (U true), tree (U false), hhost true, hhost false, ?_⟩
  intro E
  rw [compare_switches (R true) (R false) (hr true) (hr false) (baseHeight_zero m)
    baseHeight_binary (fit_of_height_depth _ (hh true)) (fit_of_height_depth _ (hh false))]
  simp only [R, profile_renamed]
  exact (appended_profiles n k (pullMask g E)).trans (not_congr (maskEquiv_pull D E))

lemma panel_criterion (m : ℕ) (panel : Finset (Finset (Fin m))) :
    determines baseHeight (baseRoot m) baseEdge panel ↔
      ∀ D : Finset (Fin m), D.card ≤ 2 → D ∈ panel := by
  constructor
  · intro h D hD
    by_contra hm
    obtain ⟨G, J, hg, hj, he⟩ := distinguishing_pair m D hD
    have hpanel (E : Finset (Fin m)) (hE : E ∈ panel) :
        agrees baseHeight (baseRoot m) baseEdge G J E :=
      (he E).mpr (fun hEq => hm (hEq ▸ hE))
    exact (he D).mp (h G J hg hj hpanel D) rfl
  · exact sufficient (baseHeight_zero m) baseHeight_binary panel

end Criterion

end PEqualNP.Outside.L_pcx_651

theorem PEqualNP.Outside.L_pcx_651 : (
letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ m : ℕ,
  let N := 2*m + 5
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
  ∃ (H : V → ℤ) (o : V) (e : X → Sym2 V),
    H o = 0 ∧ (∀ v, H v = 0 ∨ H v = 1) ∧ Function.Injective e ∧
    (∀ i j, i ≠ j → ∀ v : V, v ∈ e i → v ∉ e j) ∧
    let host := fun G : SimpleGraph V =>
      G.IsTree ∧ (∀ i, e i ∈ G.edgeSet) ∧ (∀ v z, G.Adj v z → |H v - H z| = 1) ∧
        ∀ v, (Finset.univ.filter (fun z => G.Adj v z)).card ≤ 3
    ∀ panel : Finset (Finset X),
      (∀ G J : SimpleGraph V, host G → host J →
        let same := fun D : Finset X =>
          ∀ w b, trace (erase G e D) H o w b ↔ trace (erase J e D) H o w b
        (∀ D ∈ panel, same D) → ∀ D, same D) ↔
      (∀ D : Finset X, D.card ≤ 2 → D ∈ panel)
) := by
  intro m
  dsimp only
  refine ⟨PEqualNP.Outside.L_pcx_651.baseHeight, PEqualNP.Outside.L_pcx_651.baseRoot m,
    PEqualNP.Outside.L_pcx_651.baseEdge, PEqualNP.Outside.L_pcx_651.baseHeight_zero m,
    PEqualNP.Outside.L_pcx_651.baseHeight_binary, PEqualNP.Outside.L_pcx_651.baseEdge_injective m,
    fun _ _ h v => PEqualNP.Outside.L_pcx_651.baseEdge_disjoint h v, ?_⟩
  intro panel
  have hd (x y : Fin (2*m+5)) (p q : ℤ) :
      @ite ℤ (x = y) (Classical.propDecidable (x = y)) p q =
        @ite ℤ (x = y) ((inferInstance : DecidableEq (Fin (2*m+5))) x y) p q :=
    congrArg (fun d => @ite ℤ (x = y) d p q) (Subsingleton.elim _ _)
  have hbd (a : Bool) (p q : ℤ) :
      @ite ℤ (a = true) (Classical.propDecidable (a = true)) p q =
        @ite ℤ (a = true) ((inferInstance : DecidableEq Bool) a true) p q :=
    congrArg (fun d => @ite ℤ (a = true) d p q) (Subsingleton.elim _ _)
  have hb (x y : Fin (2*m+5)) : (x == y) =
      @decide (x = y) ((inferInstance : DecidableEq (Fin (2*m+5))) x y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  simpa only [PEqualNP.Outside.L_pcx_651.determines, PEqualNP.Outside.L_pcx_651.agrees,
    PEqualNP.Outside.L_pcx_651.host, PEqualNP.Outside.L_pcx_651.degreeBound,
    PEqualNP.Outside.L_pcx_651.trace, PEqualNP.Outside.L_pcx_651.erase,
    PEqualNP.Outside.L_pcx_651.legal, PEqualNP.Outside.L_pcx_651.proper,
    PEqualNP.Outside.L_pcx_651.offset, PEqualNP.Outside.L_pcx_651.seen, hd, hbd, hb]
    using PEqualNP.Outside.L_pcx_651.panel_criterion m panel
