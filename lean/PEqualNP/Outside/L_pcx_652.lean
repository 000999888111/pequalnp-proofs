import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort

namespace PEqualNP.Outside.L_pcx_652

open scoped BigOperators
open Classical

variable {V : Type*} [DecidableEq V]

private def tick (s : Bool) : ℤ := if s then 2 else -2

private def shift (A : V → ℤ) (p : V × Bool) (v : V) : ℤ :=
  A v + if p.1 = v then tick p.2 else 0

private def good (F : SimpleGraph V) (A : V → ℤ) :=
  ∀ v z, F.Adj v z → |A v - A z| = 1

private def proper (F : SimpleGraph V) (A : V → ℤ) :=
  ∀ v z, F.Adj v z → A v % 3 ≠ A z % 3

private def play (F : SimpleGraph V) (A : V → ℤ) : List (V × Bool) → Prop
  | [] => good F A
  | p :: u => good F A ∧ play F (shift A p) u

private def word (o : V) (u : List (V × Bool)) : List Bool :=
  (u.filter (fun p => p.1 == o)).map Prod.snd

private theorem unit_iff (a : ℤ) : |a| = 1 ↔ a = 1 ∨ a = -1 := by
  have h : |(1 : ℤ)| = 1 := abs_of_nonneg (by omega)
  rw [← h]
  exact abs_eq_abs

private theorem good_proper {F : SimpleGraph V} {A : V → ℤ} (h : good F A) :
    proper F A := by
  intro v z e
  have hv := (unit_iff _).mp (h v z e)
  omega

private theorem good_shift {F : SimpleGraph V} {A : V → ℤ} {p : V × Bool}
    (h : good F A) (hp : proper F (shift A p)) : good F (shift A p) := by
  intro v z e
  have hv := (unit_iff _).mp (h v z e)
  have hd := hp v z e
  rcases p with ⟨x,s⟩
  apply (unit_iff _).mpr
  by_cases hx : x = v <;> by_cases hz : x = z <;> cases s <;>
    simp only [shift, Prod.fst, Prod.snd, hx, hz, tick, if_true, if_false,
      Bool.false_eq_true, add_zero] at hd ⊢ <;>
    omega

private theorem play_good {F : SimpleGraph V} {A : V → ℤ} {u : List (V × Bool)}
    (h : play F A u) : good F A := by
  cases u with
  | nil => exact h
  | cons p u => exact h.1

private theorem play_append {F : SimpleGraph V} {A : V → ℤ} {u v : List (V × Bool)}
    (hu : play F A u) (hv : play F (u.foldl shift A) v) :
    play F A (u ++ v) := by
  induction u generalizing A with
  | nil => exact hv
  | cons p u ih => exact ⟨hu.1, ih hu.2 hv⟩

private theorem word_append (o : V) (u v : List (V × Bool)) :
    word o (u ++ v) = word o u ++ word o v := by
  simp [word]

private def prefixHeight (A : V → ℤ) (u : List (V × Bool)) (j : ℕ) (v : V) : ℤ :=
  A v + 2 * ((u.take j).map (fun p =>
    if p.1 = v then (if p.2 then (1 : ℤ) else -1) else 0)).sum

@[local simp] private theorem prefix_zero (A : V → ℤ) (u : List (V × Bool)) :
    prefixHeight A u 0 = A := by funext v; simp [prefixHeight]

@[local simp] private theorem prefix_nil (A : V → ℤ) (j : ℕ) :
    prefixHeight A [] j = A := by funext v; simp [prefixHeight]

private theorem prefix_succ (A : V → ℤ) (p : V × Bool) (u : List (V × Bool)) (j : ℕ) :
    prefixHeight A (p :: u) (j+1) = prefixHeight (shift A p) u j := by
  funext v
  rcases p with ⟨x,s⟩
  by_cases h : x = v <;> cases s <;> simp [prefixHeight, shift, tick, h] <;> omega

private theorem play_iff {F : SimpleGraph V} {A : V → ℤ} (h : good F A)
    (u : List (V × Bool)) :
    play F A u ↔ ∀ j ≤ u.length, proper F (prefixHeight A u j) := by
  induction u generalizing A with
  | nil =>
    constructor
    · intro _ j _
      simpa using good_proper h
    · intro _
      exact h
  | cons p u ih =>
    constructor
    · intro hrun j hj
      cases j with
      | zero => simpa using good_proper h
      | succ j =>
        rw [prefix_succ]
        exact (ih (play_good hrun.2)).mp hrun.2 j (by simpa using hj)
    · intro hl
      have h1 : proper F (shift A p) := by
        have h1 := hl (0+1) (by simp)
        rwa [prefix_succ, prefix_zero] at h1
      refine ⟨h, (ih (good_shift h h1)).mpr ?_⟩
      intro j hj
      rw [← prefix_succ A p]
      exact hl (j+1) (by simpa using hj)

private theorem fold_height (A : V → ℤ) (u : List (V × Bool)) :
    u.foldl shift A = prefixHeight A u u.length := by
  induction u generalizing A with
  | nil => funext v; simp [prefixHeight]
  | cons p u ih =>
    rw [List.foldl_cons, ih, List.length_cons, prefix_succ]

private def delta (A B : V → ℤ) (v : V) : ℕ := (B v - A v).natAbs

private def directed (s : Bool) (a b : ℤ) : Prop := if s then a ≤ b else b ≤ a

-- Choose the lowest height still needing an increase, or the highest for a decrease.
private theorem mono_step [Fintype V] {F : SimpleGraph V} {A B : V → ℤ} {s : Bool}
    (ha : good F A) (hb : good F B) (hp : ∀ v, A v % 2 = B v % 2)
    (hm : ∀ v, directed s (A v) (B v)) (hne : A ≠ B) :
    ∃ x, A x ≠ B x ∧ good F (shift A (x,s)) ∧
      (∀ v, (shift A (x,s)) v % 2 = B v % 2) ∧
      ∀ v, directed s ((shift A (x,s)) v) (B v) := by
  classical
  let S : Finset V := Finset.univ.filter (fun v => A v ≠ B v)
  have hS : S.Nonempty := by
    by_contra hn
    apply hne
    funext v
    by_contra hv
    exact hn ⟨v, by simp [S, hv]⟩
  obtain ⟨x,hx,hxmax⟩ := Finset.exists_max_image S (fun v => if s then -A v else A v) hS
  have hxne : A x ≠ B x := (Finset.mem_filter.mp hx).2
  have hdir := hm x
  have hpar := hp x
  refine ⟨x,hxne,?_,?_,?_⟩
  · have edge_ok : ∀ z, F.Adj x z → |(shift A (x,s)) x - (shift A (x,s)) z| = 1 := by
      intro z ez
      have hz := ez.ne
      have h₁ := (unit_iff _).mp (ha x z ez)
      have h₂ := (unit_iff _).mp (hb x z ez)
      have hmz := hm z
      have hmax : A z ≠ B z → (if s then - A z else A z) ≤ (if s then - A x else A x) :=
        fun h => hxmax z (by simp [S, h])
      apply (unit_iff _).mpr
      cases s <;> simp [shift, tick, hz, directed] at hdir hmz hmax ⊢ <;> omega
    intro v z ez
    by_cases hv : x = v
    · subst v
      exact edge_ok z ez
    by_cases hz : x = z
    · subst z
      rw [abs_sub_comm]
      exact edge_ok v ez.symm
    · simpa [shift, hv, hz] using ha v z ez
  · intro v
    have h := hp v
    cases s <;> by_cases hxv : x = v <;> simp [shift, tick, hxv] <;> omega
  · intro v
    by_cases hxv : x = v
    · subst v
      cases s <;> simp [shift, tick, directed] at hdir ⊢ <;> omega
    · simpa [shift, hxv] using hm v

private theorem delta_step {A B : V → ℤ} {x : V} {s : Bool}
    (hne : A x ≠ B x) (hp : A x % 2 = B x % 2)
    (hm : directed s (A x) (B x)) (v : V) :
    delta A B v = delta (shift A (x,s)) B v + if x = v then 2 else 0 := by
  by_cases hx : x = v
  · subst v
    cases s <;> simp [delta, shift, tick, directed] at hm ⊢ <;> omega
  · simp [delta, shift, hx]

private theorem sum_mark [Fintype V] (x : V) :
    (∑ v : V, if x = v then (2 : ℕ) else 0) = 2 := by
  classical
  simp [eq_comm]

private theorem mono_path [Fintype V] {F : SimpleGraph V} {A B : V → ℤ} {s : Bool}
    (ha : good F A) (hb : good F B) (hp : ∀ v, A v % 2 = B v % 2)
    (hm : ∀ v, directed s (A v) (B v)) :
    ∃ u : List (V × Bool), play F A u ∧ u.foldl shift A = B ∧
      2 * u.length = ∑ v, delta A B v ∧
      ∀ v, word v u = List.replicate (delta A B v / 2) s := by
  classical
  generalize hD : (∑ v, delta A B v) = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases h : A = B
    · subst B
      exact ⟨[], ha, rfl, by simpa [delta] using hD, fun v => by simp [word, delta]⟩
    obtain ⟨x,hx,hg,hp',hm'⟩ := mono_step ha hb hp hm h
    let C := shift A (x,s)
    have hstep := delta_step hx (hp x) (hm x)
    have hsum : (∑ v, delta A B v) = (∑ v, delta C B v) + 2 := by
      calc
        _ = ∑ v, (delta C B v + if x = v then 2 else 0) :=
          Finset.sum_congr rfl (fun v _ => hstep v)
        _ = _ := by rw [Finset.sum_add_distrib, sum_mark]
    have hlt : (∑ v, delta C B v) < n := by omega
    obtain ⟨u,hu,he,hlen,hw⟩ := ih _ hlt hg hp' hm' rfl
    refine ⟨(x,s)::u, ⟨ha,hu⟩, he, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro v
      by_cases hv : x = v
      · have hdiv : delta A B v / 2 = delta C B v / 2 + 1 := by
          have hh : delta A B v = delta C B v + if x = v then 2 else 0 := hstep v
          simp only [hv, if_true] at hh
          omega
        have hword : word v ((x,s)::u) = s :: word v u := by simp [word, hv]
        rw [hword, hw, hdiv, List.replicate_succ]
      · have hword : word v ((x,s)::u) = word v u := by simp [word, hv]
        rw [hword, hw, hstep, if_neg hv, add_zero]

private theorem walk_bounds {F : SimpleGraph V} {A : V → ℤ} (ha : good F A)
    {x y : V} (p : F.Walk x y) :
    A x - (p.length : ℤ) ≤ A y ∧ A y ≤ A x + (p.length : ℤ) ∧
      (A x - (p.length : ℤ)) % 2 = A y % 2 := by
  induction p with
  | nil => simp
  | @cons x z y ez p ih =>
    have h := (unit_iff _).mp (ha x z ez)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem dist_bounds {F : SimpleGraph V} {A : V → ℤ} (ha : good F A)
    {x y : V} (h : F.Reachable x y) :
    A x - (F.dist x y : ℤ) ≤ A y ∧ A y ≤ A x + (F.dist x y : ℤ) ∧
      (A x - (F.dist x y : ℤ)) % 2 = A y % 2 := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  simpa only [hp] using walk_bounds ha p

private def clip (d k a : ℤ) := max (k-d) (min (k+d) a)

private theorem clip_interval (d k a : ℤ) (hd : 0 ≤ d) :
    k-d ≤ clip d k a ∧ clip d k a ≤ k+d := by
  unfold clip
  omega

private theorem clip_between (d k a b : ℤ) (hl : k-d ≤ b) (hu : b ≤ k+d) :
    (clip d k a-a).natAbs + (b-clip d k a).natAbs = (b-a).natAbs := by
  unfold clip
  omega

private theorem clip_triangle (d k a b : ℤ) (hd : 0 ≤ d) :
    (clip d k a-a).natAbs + (clip d k b-clip d k a).natAbs ≤
      (b-a).natAbs + (clip d k b-b).natAbs := by
  unfold clip
  omega

-- Each vertex pays for its changes as the root height moves its feasible interval.
private def scalar (d k a : ℤ) : List Bool → ℕ
  | [] => 0
  | s::w =>
    let b := clip d (k + tick s) a
    (b-a).natAbs + scalar d (k + tick s) b w

private theorem scalar_lip (d k a b : ℤ) (hd : 0 ≤ d) (w : List Bool) :
    scalar d k a w ≤ (b-a).natAbs + scalar d k b w := by
  induction w generalizing k a b with
  | nil => simp [scalar]
  | cons s w ih =>
    simp only [scalar]
    have hh := ih (k+tick s) (clip d (k+tick s) a) (clip d (k+tick s) b)
    have ht := clip_triangle d (k+tick s) a b hd
    omega

private theorem scalar_service (d k a b : ℤ) (s : Bool) (w : List Bool)
    (hd : 0 ≤ d) (h₁ : k+tick s-d ≤ b) (h₂ : b ≤ k+tick s+d) :
    scalar d k a (s::w) ≤ (b-a).natAbs + scalar d (k+tick s) b w := by
  simp only [scalar]
  have hh := scalar_lip d (k+tick s) (clip d (k+tick s) a) b hd w
  have ht := clip_between d (k+tick s) a b h₁ h₂
  omega

private noncomputable def pool [Fintype V] (F : SimpleGraph V) (o : V) : Finset V :=
  Finset.univ.filter (fun v => F.Reachable o v)

private theorem mem_pool [Fintype V] {F : SimpleGraph V} {o v : V} :
    v ∈ pool F o ↔ F.Reachable o v := by
  classical
  simp [pool]

private noncomputable def stage (F : SimpleGraph V) (o : V) (A : V → ℤ) (k : ℤ)
    (v : V) : ℤ :=
  if F.Reachable o v then clip (F.dist o v) k (A v) else A v

private theorem stage_root (F : SimpleGraph V) (o : V) (A : V → ℤ) (k : ℤ) :
    stage F o A k o = k := by
  classical
  simp [stage, SimpleGraph.Reachable.rfl, clip]

private theorem stage_parity {F : SimpleGraph V} {o : V} {A : V → ℤ} {k : ℤ}
    (ha : good F A) (hk : k % 2 = A o % 2) (v : V) :
    stage F o A k v % 2 = A v % 2 := by
  classical
  by_cases hv : F.Reachable o v
  · have hb := (dist_bounds ha hv).2.2
    simp only [stage, if_pos hv, clip]
    omega
  · simp [stage, hv]

private theorem stage_good {F : SimpleGraph V} {o : V} {A : V → ℤ} {k : ℤ}
    (ha : good F A) (hk : k % 2 = A o % 2) :
    good F (stage F o A k) := by
  classical
  intro v z ev
  by_cases hv : F.Reachable o v
  · have hz := hv.trans ev.reachable
    have hd₁ := ev.diff_dist_adj (u := o)
    have hd₂ := ev.symm.diff_dist_adj (u := o)
    have hpv := stage_parity ha hk v
    have hpz := stage_parity ha hk z
    have hab := (unit_iff _).mp (ha v z ev)
    apply (unit_iff _).mpr
    simp only [stage, if_pos hv, if_pos hz, clip] at hpv hpz ⊢
    omega
  · have hz : ¬ F.Reachable o z := fun hz => hv (hz.trans ev.symm.reachable)
    simpa only [stage, if_neg hv, if_neg hz] using ha v z ev

private theorem stage_dir {F : SimpleGraph V} {o : V} {A : V → ℤ} {k : ℤ} {s : Bool}
    (ha : good F A) (hk : directed s (A o) k) (v : V) :
    directed s (A v) (stage F o A k v) := by
  classical
  by_cases hv : F.Reachable o v
  · have hb := dist_bounds ha hv
    cases s <;> simp [directed, stage, hv, clip] at hk ⊢ <;> omega
  · cases s <;> simp [directed, stage, hv]

private noncomputable def moveCost [Fintype V] (F : SimpleGraph V) (o : V)
    (A : V → ℤ) (w : List Bool) : ℕ :=
  ∑ v ∈ pool F o, scalar (F.dist o v) (A o) (A v) w

private theorem word_cons_eq (o : V) (s : Bool) (u : List (V × Bool)) :
    word o ((o,s)::u) = s :: word o u := by simp [word]

private theorem word_cons_ne {o x : V} (h : x ≠ o) (s : Bool) (u : List (V × Bool)) :
    word o ((x,s)::u) = word o u := by simp [word,h]

private theorem shift_self (A : V → ℤ) (v : V) (s : Bool) :
    shift A (v,s) v = A v + tick s := by simp [shift]

private theorem delta_shift (A : V → ℤ) (x : V) (s : Bool) (v : V) :
    delta A (shift A (x,s)) v = if x = v then 2 else 0 := by
  cases s <;> by_cases h : x = v <;> simp [delta, shift, tick,h]

private theorem trace_lower [Fintype V] {F : SimpleGraph V} {A : V → ℤ}
    {u : List (V × Bool)} (h : play F A u) (o : V) :
    moveCost F o A (word o u) ≤ 2 * u.length := by
  classical
  induction u generalizing A with
  | nil => simp [moveCost, word, scalar]
  | cons p u ih =>
    rcases p with ⟨x,s⟩
    let B := shift A (x,s)
    have hh := ih h.2
    change moveCost F o B (word o u) ≤ 2 * u.length at hh
    have hle (v : V) (hv : v ∈ pool F o) :
        scalar (F.dist o v) (A o) (A v) (word o ((x,s)::u)) ≤
          delta A B v + scalar (F.dist o v) (B o) (B v) (word o u) := by
      by_cases he : x = o
      · subst x
        rw [word_cons_eq]
        have hb := dist_bounds (play_good h.2) (mem_pool.mp hv)
        have hroot : B o = A o + tick s := shift_self A o s
        change B o - _ ≤ B v ∧ B v ≤ B o + _ ∧ _ at hb
        rw [hroot] at hb ⊢
        exact scalar_service _ _ _ _ _ _ (by omega) hb.1 hb.2.1
      · rw [word_cons_ne he]
        have hroot : B o = A o := by simp [B, shift, he]
        rw [hroot]
        exact scalar_lip _ _ _ _ (by omega) _
    have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib] at hsum
    have hδ : (∑ v ∈ pool F o, delta A B v) ≤ 2 := by
      calc
        _ ≤ ∑ v, delta A B v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = 2 := by simp only [B, delta_shift, sum_mark]
    change moveCost F o A (word o ((x,s)::u)) ≤ _
    simp only [List.length_cons]
    change moveCost F o A (word o ((x,s)::u)) ≤
      (∑ v ∈ pool F o, delta A B v) + moveCost F o B (word o u) at hsum
    omega

private theorem trace_upper [Fintype V] {F : SimpleGraph V} {A : V → ℤ}
    (ha : good F A) (o : V) (w : List Bool) :
    ∃ u : List (V × Bool), play F A u ∧ word o u = w ∧
      2 * u.length = moveCost F o A w := by
  classical
  induction w generalizing A with
  | nil => exact ⟨[], ha, rfl, by simp [moveCost, scalar]⟩
  | cons s w ih =>
    let k := A o + tick s
    let B := stage F o A k
    have hk : k % 2 = A o % 2 := by dsimp [k]; cases s <;> simp [tick] <;> omega
    have hm : directed s (A o) k := by dsimp [k]; cases s <;> simp [tick,directed] <;> omega
    have hb : good F B := stage_good ha hk
    have hr : B o = k := stage_root F o A k
    obtain ⟨u,hu,he,hn,hw⟩ := mono_path ha hb
      (fun v => (stage_parity ha hk v).symm) (stage_dir ha hm)
    obtain ⟨v,hv,hvw,hvn⟩ := ih hb
    refine ⟨u++v, play_append hu (he.symm ▸ hv), ?_, ?_⟩
    · have hd : delta A B o = 2 := by
        unfold delta
        rw [hr]
        dsimp [k]
        cases s <;> simp [tick]
      rw [word_append, hw, hd, hvw]
      rfl
    · have heq : (∑ x, delta A B x) = ∑ x ∈ pool F o, delta A B x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro x _ hx
        have hh := mt (mem_pool (F := F) (o := o) (v := x)).mpr hx
        simp [delta, B, stage, hh]
      rw [List.length_append, Nat.mul_add, hn, hvn, heq]
      unfold moveCost
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := mem_pool.mp hx
      simp only [scalar, delta, hr]
      have hBx : B x = clip (F.dist o x) k (A x) := if_pos hx'
      rw [hBx]

private theorem fold_word (A : V → ℤ) (o : V) (u : List (V × Bool)) :
    u.foldl shift A o = A o + ((word o u).map tick).sum := by
  induction u generalizing A with
  | nil => simp [word]
  | cons p u ih =>
    obtain ⟨x,s⟩ := p
    rw [List.foldl_cons, ih]
    by_cases h : x = o
    · subst x
      rw [word_cons_eq, shift_self, List.map_cons, List.sum_cons, add_assoc]
    · rw [word_cons_ne h]
      simp [shift,h]

private theorem fold_dist [Fintype V] (A : V → ℤ) (u : List (V × Bool)) :
    (∑ v, delta A (u.foldl shift A) v) ≤ 2 * u.length := by
  induction u generalizing A with
  | nil => simp [delta]
  | cons p u ih =>
    rcases p with ⟨x,s⟩
    let B := shift A (x,s)
    let C := u.foldl shift B
    have hc (v : V) : delta A C v ≤ delta A B v + delta B C v := by
      unfold delta
      omega
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hc v)
    rw [Finset.sum_add_distrib] at h
    have hB : (∑ v, delta A B v) = 2 := by simp only [B, delta_shift, sum_mark]
    have hC : (∑ v, delta B C v) ≤ 2 * u.length := ih B
    change (∑ v, delta A C v) ≤ 2*(u.length+1)
    omega

private theorem fold_good {F : SimpleGraph V} {A : V → ℤ} {u : List (V × Bool)}
    (h : play F A u) : good F (u.foldl shift A) := by
  induction u generalizing A with
  | nil => exact h
  | cons p u ih => exact ih h.2

private noncomputable def jump (F : SimpleGraph V) (o : V) (A : V → ℤ) (n : ℕ) : V → ℤ :=
  stage F o A (A o + 2 * n)

private noncomputable def jumpCost [Fintype V] (F : SimpleGraph V) (o : V)
    (A : V → ℤ) (n : ℕ) : ℕ :=
  ∑ v, delta A (jump F o A n) v / 2

private theorem jump_delta {F : SimpleGraph V} {o : V} {A : V → ℤ} (ha : good F A)
    (n : ℕ) (v : V) :
    2 * (delta A (jump F o A n) v / 2) = delta A (jump F o A n) v := by
  have hk : (A o + 2 * (n : ℤ)) % 2 = A o % 2 := by omega
  have hh := stage_parity ha hk v
  change jump F o A n v % 2 = A v % 2 at hh
  unfold delta
  omega

private theorem jump_sum [Fintype V] {F : SimpleGraph V} {o : V} {A : V → ℤ}
    (ha : good F A) (n : ℕ) :
    2 * jumpCost F o A n = ∑ v, delta A (jump F o A n) v := by
  unfold jumpCost
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => jump_delta ha n v

private theorem jump_upper [Fintype V] {F : SimpleGraph V} {o : V} {A : V → ℤ}
    (ha : good F A) (n : ℕ) :
    ∃ u : List (V × Bool), play F A u ∧ word o u = List.replicate n true ∧
      u.length = jumpCost F o A n ∧ u.foldl shift A o = A o + 2*n := by
  let k := A o + 2 * (n : ℤ)
  have hk : k % 2 = A o % 2 := by dsimp [k]; omega
  have hdir : directed true (A o) k := by unfold directed; dsimp [k]; omega
  obtain ⟨u,hu,he,hlen,hw⟩ := mono_path ha (stage_good ha hk)
    (fun v => (stage_parity ha hk v).symm) (stage_dir ha hdir)
  have hj : stage F o A k o = k := stage_root F o A k
  have hΔ : delta A (stage F o A k) o / 2 = n := by
    rw [delta,hj]
    dsimp [k]
    omega
  have hsum := jump_sum (o := o) ha n
  change 2*u.length = ∑ v, delta A (jump F o A n) v at hlen
  exact ⟨u,hu,(hw o).trans (by rw [hΔ]),by omega,congrFun he o |>.trans hj⟩

private theorem jump_lower [Fintype V] {F : SimpleGraph V} {o : V} {A : V → ℤ}
    {u : List (V × Bool)} {n : ℕ} (hu : play F A u)
    (hr : A o + 2*n ≤ u.foldl shift A o) :
    jumpCost F o A n ≤ u.length := by
  let B := u.foldl shift A
  let k := A o + 2 * (n : ℤ)
  have hδ (v : V) : delta A (jump F o A n) v ≤ delta A B v := by
    classical
    by_cases hv : F.Reachable o v
    · have hA := dist_bounds (play_good hu) hv
      have hB := dist_bounds (fold_good hu) hv
      change k ≤ B o at hr
      change B o - _ ≤ B v ∧ B v ≤ B o + _ ∧ _ at hB
      change (stage F o A k v - A v).natAbs ≤ (B v - A v).natAbs
      simp only [stage, if_pos hv, clip]
      dsimp [k] at *
      omega
    · simp [jump,delta,stage,hv]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hδ v)
  dsimp [B] at hh
  have hf := fold_dist A u
  have hs := jump_sum (o := o) (play_good hu) n
  omega

private theorem fold_replicate {A : V → ℤ} {o : V} {u : List (V × Bool)} {n : ℕ}
    (h : word o u = List.replicate n true) : u.foldl shift A o = A o + 2*n := by
  rw [fold_word, h]
  simp [tick, mul_comm]

private theorem jump_moveCost [Fintype V] {F : SimpleGraph V} {A : V → ℤ} {o : V}
    (ha : good F A) (n : ℕ) :
    moveCost F o A (List.replicate n true) = 2 * jumpCost F o A n := by
  obtain ⟨u,hu,hw,hlen,hr⟩ := jump_upper (o := o) ha n
  obtain ⟨v,hv,hw',hlen'⟩ := trace_upper ha o (List.replicate n true)
  have h₁ := trace_lower hu o
  rw [hw,hlen] at h₁
  have h₂ := jump_lower hv (fold_replicate hw').ge
  omega

private def eraseEdges {X : Type*} (G : SimpleGraph V) (e : X → Sym2 V)
    (D : Finset X) : SimpleGraph V := G.deleteEdges {a | ∃ i ∈ D, e i = a}

private theorem erase_good {X : Type*} {G : SimpleGraph V} {A : V → ℤ}
    (h : good G A) (e : X → Sym2 V) (D : Finset X) :
    good (eraseEdges G e D) A :=
  fun _ _ ha => h _ _ ((SimpleGraph.deleteEdges_adj.mp ha).1)

private theorem two_sides {G : SimpleGraph V} (hc : G.Connected) (a b v : V) :
    (G.deleteEdges {s(a,b)}).Reachable a v ∨ (G.deleteEdges {s(a,b)}).Reachable b v := by
  let R := G.deleteEdges {s(a,b)}
  have aux {x y : V} (p : G.Walk x y)
      (h : R.Reachable a x ∨ R.Reachable b x) : R.Reachable a y ∨ R.Reachable b y := by
    induction p with
    | nil => exact h
    | @cons x z y ez p ih =>
      apply ih
      by_cases he : s(x,z) = s(a,b)
      · rcases Sym2.eq_iff.mp he with h' | h'
        · exact Or.inr (h'.2 ▸ SimpleGraph.Reachable.rfl)
        · exact Or.inl (h'.2 ▸ SimpleGraph.Reachable.rfl)
      · have hz : R.Adj x z := SimpleGraph.deleteEdges_adj.mpr ⟨ez, he⟩
        exact h.imp (fun h => h.trans hz.reachable) (fun h => h.trans hz.reachable)
  obtain ⟨p⟩ := hc a v
  exact aux p (.inl SimpleGraph.Reachable.rfl)

private theorem orient {G : SimpleGraph V} {o : V} {e : Sym2 V}
    (hc : G.Connected) (he : e ∈ G.edgeSet) (hb : ¬ (G.deleteEdges {e}).Connected) :
    ∃ a b, e = s(a,b) ∧ (G.deleteEdges {e}).Reachable o a ∧
      ¬ (G.deleteEdges {e}).Reachable o b := by
  have hb' : G.IsBridge e := by
    by_contra hn
    exact hb (hc.preconnected.connected_deleteEdges_of_not_isBridge hn)
  obtain ⟨a,b⟩ := e
  have hn := SimpleGraph.isBridge_iff.mp hb'
  rcases two_sides hc a b o with h | h
  · exact ⟨a,b,rfl,h.symm,fun hr => hn (h.trans hr)⟩
  · exact ⟨b,a,Sym2.eq_swap,h.symm,fun hr => hn (hr.symm.trans h.symm)⟩

private noncomputable def lost [Fintype V] (G : SimpleGraph V) (o : V) (e : Sym2 V) :
    Finset V := Finset.univ.filter fun v => ¬ (G.deleteEdges {e}).Reachable o v

private theorem mem_lost [Fintype V] {G : SimpleGraph V} {o v : V} {e : Sym2 V} :
    v ∈ lost G o e ↔ ¬ (G.deleteEdges {e}).Reachable o v := by
  classical
  simp [lost]

-- Every trail from the root crosses a bridge exactly when its endpoint is detached.
private theorem lost_path [Fintype V] {G : SimpleGraph V} {o v : V} {e : Sym2 V}
    (hc : G.Connected) (he : e ∈ G.edgeSet) (hb : ¬ (G.deleteEdges {e}).Connected)
    (p : G.Walk o v) (hp : p.IsTrail) :
    e ∈ p.edges ↔ v ∈ lost G o e := by
  obtain ⟨a,b,rfl,ha,hb⟩ := orient (o := o) hc he hb
  rw [mem_lost]
  constructor
  · intro hm hv
    exact hp.notMem_edges_of_not_reachable hb (fun hp' => hb (hv.trans hp')) hm
  · exact p.mem_edges_of_not_reachable_deleteEdges

private theorem pool_erase [Fintype V] {X : Type*} [DecidableEq X]
    {G : SimpleGraph V} {o : V} {e : X → Sym2 V} (hc : G.Connected)
    (he : ∀ i, e i ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e i}).Connected) (D : Finset X) :
    pool (eraseEdges G e D) o = Finset.univ \ D.biUnion (lost G o ∘ e) := by
  classical
  ext v
  simp only [mem_pool, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Function.comp_apply, mem_lost]
  refine ⟨fun hr ⟨i,hi,hn⟩ => hn (hr.mono ?_), ?_⟩
  · intro a b hab
    obtain ⟨hab,hn⟩ := SimpleGraph.deleteEdges_adj.mp hab
    exact SimpleGraph.deleteEdges_adj.mpr ⟨hab,fun hh => hn ⟨i,hi,hh.symm⟩⟩
  · intro h
    obtain ⟨p,hp,_⟩ := hc.exists_path_of_dist o v
    refine ⟨p.toDeleteEdges _ (fun a ha hn => ?_)⟩
    obtain ⟨i,hi,rfl⟩ := hn
    exact h ⟨i,hi,mem_lost.mp ((lost_path hc (he i).1 (he i).2 p hp.isTrail).mp ha)⟩

private theorem dist_erase [Fintype V] {X : Type*} [DecidableEq X]
    {G : SimpleGraph V} {o v : V} {e : X → Sym2 V} (hc : G.Connected)
    (he : ∀ i, e i ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e i}).Connected) (D : Finset X)
    (hv : (eraseEdges G e D).Reachable o v) :
    (eraseEdges G e D).dist o v = G.dist o v := by
  have hb := hc o v
  refine le_antisymm ?_ (hv.dist_anti (SimpleGraph.deleteEdges_le _))
  obtain ⟨p,hp,hd⟩ := hc.exists_path_of_dist o v
  have hav (a : Sym2 V) (ha : a ∈ p.edges) :
      a ∉ {a | ∃ i ∈ D, e i = a} := by
    rintro ⟨i,hi,rfl⟩
    have h := mem_pool.mpr hv
    rw [pool_erase hc he D] at h
    exact (Finset.mem_sdiff.mp h).2 <| Finset.mem_biUnion.mpr
      ⟨i,hi,(lost_path hc (he i).1 (he i).2 p hp.isTrail).mp ha⟩
  have hle := SimpleGraph.dist_le (p.toDeleteEdges _ hav)
  rw [SimpleGraph.Walk.length_transfer, hd] at hle
  exact hle

private theorem path_avoids {F G : SimpleGraph V} {x y a b : V}
    (hFG : F ≤ G) (p : F.Walk x y) (h : ¬ F.Reachable x a) :
    (G.deleteEdges {s(a,b)}).Reachable x y := by
  refine ⟨p.transfer _ (fun e he => ?_)⟩
  rw [SimpleGraph.edgeSet_deleteEdges]
  refine ⟨SimpleGraph.edgeSet_mono hFG (p.edges_subset_edgeSet he), ?_⟩
  rintro (rfl : e = s(a,b))
  exact h (SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support
    (p.fst_mem_support_of_mem_edges he))

private theorem lost_laminar [Fintype V] {G : SimpleGraph V} {o : V} {e f : Sym2 V}
    (hc : G.Connected) (hne : e ≠ f)
    (he : e ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e}).Connected)
    (hf : f ∈ G.edgeSet ∧ ¬ (G.deleteEdges {f}).Connected) :
    lost G o e ⊂ lost G o f ∨ lost G o f ⊂ lost G o e ∨ Disjoint (lost G o e) (lost G o f) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := orient (o := o) hc he.1 he.2
  obtain ⟨c,d,rfl,hc',hd⟩ := orient (o := o) hc hf.1 hf.2
  have h₁ : (G.deleteEdges {s(c,d)}).Adj a b :=
    SimpleGraph.deleteEdges_adj.mpr ⟨G.mem_edgeSet.mp he.1,hne⟩
  have h₂ : (G.deleteEdges {s(a,b)}).Adj c d :=
    SimpleGraph.deleteEdges_adj.mpr ⟨G.mem_edgeSet.mp hf.1,Ne.symm hne⟩
  have sub {a b c d : V}
      (ha : (G.deleteEdges {s(a,b)}).Reachable o a)
      (h₁ : (G.deleteEdges {s(c,d)}).Adj a b)
      (hn : ¬ (G.deleteEdges {s(c,d)}).Reachable o b) :
      lost G o s(a,b) ⊂ lost G o s(c,d) := by
    have hna : ¬ (G.deleteEdges {s(c,d)}).Reachable o a :=
      fun h => hn (h.trans h₁.reachable)
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,fun h => (mem_lost.mp (h.symm ▸ mem_lost.mpr hna)) ha⟩
    intro x hx
    apply mem_lost.mpr
    rintro ⟨p⟩
    exact mem_lost.mp hx (path_avoids (SimpleGraph.deleteEdges_le _) p hna)
  by_cases hbf : (G.deleteEdges {s(c,d)}).Reachable o b
  · by_cases hde : (G.deleteEdges {s(a,b)}).Reachable o d
    · refine Or.inr (Or.inr ?_)
      rw [Finset.disjoint_left]
      intro v hv hv'
      have hce := hde.trans h₂.symm.reachable
      rcases two_sides hc a b v with h | h
      · exact mem_lost.mp hv (ha.trans h)
      · obtain ⟨p⟩ := h
        have hnc : ¬ (G.deleteEdges {s(a,b)}).Reachable b c := fun h => hb (hce.trans h.symm)
        exact mem_lost.mp hv' (hbf.trans (path_avoids (SimpleGraph.deleteEdges_le _) p hnc))
    · exact Or.inr (Or.inl (sub hc' h₂ hde))
  · exact Or.inl (sub ha h₁ hbf)

private noncomputable def unionOf {X : Type*} (U : X → Finset V) (D : Finset X) : Finset V :=
  D.biUnion U

private noncomputable def outer {X : Type*} (U : X → Finset V) (D : Finset X) : Finset X :=
  D.filter fun i => ¬ ∃ j ∈ D, U i ⊂ U j

private theorem outer_union {X : Type*} (U : X → Finset V) (D : Finset X) :
    unionOf U (outer U D) = unionOf U D := by
  classical
  ext v
  simp only [unionOf, Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,hv⟩
    exact ⟨i,(Finset.mem_filter.mp hi).1,hv⟩
  · rintro ⟨i,hi,hv⟩
    let S := D.filter fun j => v ∈ U j
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image S (fun j => (U j).card)
      ⟨i,Finset.mem_filter.mpr ⟨hi,hv⟩⟩
    have ⟨hjD,hjv⟩ := Finset.mem_filter.mp hj
    refine ⟨j,Finset.mem_filter.mpr ⟨hjD,?_⟩,hjv⟩
    rintro ⟨k,hk,hjk⟩
    exact (not_le_of_gt (Finset.card_lt_card hjk))
      (hm k (Finset.mem_filter.mpr ⟨hk,hjk.1 hjv⟩))

private theorem union_sum {X : Type*} (U : X → Finset V) (D : Finset X)
    (hl : ∀ i j, i ≠ j → U i ⊂ U j ∨ U j ⊂ U i ∨ Disjoint (U i) (U j))
    (f : V → ℕ) :
    (∑ v ∈ unionOf U D, f v) = ∑ i ∈ outer U D, ∑ v ∈ U i, f v := by
  rw [← outer_union U D]
  change (∑ v ∈ (outer U D).biUnion U, f v) = _
  apply Finset.sum_biUnion
  intro i hi j hj hne
  obtain ⟨hiD,hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjD,hj'⟩ := Finset.mem_filter.mp hj
  rcases hl i j hne with hij | hji | hd
  · exact (hi' ⟨j,hjD,hij⟩).elim
  · exact (hj' ⟨i,hiD,hji⟩).elim
  · exact hd

private theorem outer_eq {X : Type*} {U U' : X → Finset V} {D : Finset X}
    (h : ∀ i ∈ D, ∀ j ∈ D, U i ⊂ U j ↔ U' i ⊂ U' j) :
    outer U D = outer U' D := by
  ext i
  simp only [outer, Finset.mem_filter]
  refine and_congr_right fun hi => not_congr ?_
  exact exists_congr fun j => and_congr_right fun hj => h i hi j hj

private noncomputable def remaining [Fintype V] {X : Type*} (U : X → Finset V)
    (f : V → ℕ) (D : Finset X) : ℕ :=
  ∑ v ∈ Finset.univ \ unionOf U D, f v

private theorem remaining_add [Fintype V] {X : Type*} (U : X → Finset V)
    (f : V → ℕ) (D : Finset X) :
    remaining U f D + (∑ v ∈ unionOf U D, f v) = ∑ v, f v :=
  Finset.sum_sdiff (Finset.subset_univ _) 

private theorem remaining_empty [Fintype V] {X : Type*} (U : X → Finset V) (f : V → ℕ) :
    remaining U f ∅ = ∑ v, f v := by simp [remaining,unionOf]

private theorem remaining_single [Fintype V] {X : Type*} (U : X → Finset V) (f : V → ℕ)
    (i : X) :
    remaining U f {i} + (∑ v ∈ U i, f v) = ∑ v, f v := by
  simpa [unionOf] using remaining_add U f {i}

private theorem remaining_eq [Fintype V] {X : Type*} {U U' : X → Finset V}
    {f f' : V → ℕ} {D : Finset X}
    (hl : ∀ i j, i ≠ j → U i ⊂ U j ∨ U j ⊂ U i ∨ Disjoint (U i) (U j))
    (hl' : ∀ i j, i ≠ j → U' i ⊂ U' j ∨ U' j ⊂ U' i ∨ Disjoint (U' i) (U' j))
    (h : ∀ i ∈ D, ∀ j ∈ D, U i ⊂ U j ↔ U' i ⊂ U' j)
    (ht : (∑ v, f v) = ∑ v, f' v)
    (hs : ∀ i ∈ D, (∑ v ∈ U i, f v) = ∑ v ∈ U' i, f' v) :
    remaining U f D = remaining U' f' D := by
  have h₁ := remaining_add U f D
  have h₂ := remaining_add U' f' D
  rw [union_sum U D hl f] at h₁
  rw [union_sum U' D hl' f', ← outer_eq h] at h₂
  have h₃ : (∑ i ∈ outer U D, ∑ v ∈ U i, f v) =
      ∑ i ∈ outer U D, ∑ v ∈ U' i, f' v :=
    Finset.sum_congr rfl (fun i hi => hs i (Finset.mem_filter.mp hi).1)
  omega

private theorem strict_sum {U W : Finset V} {f : V → ℕ} (h : U ⊂ W)
    (hp : ∀ v, 0 < f v) : (∑ v ∈ U, f v) < ∑ v ∈ W, f v := by
  rw [Finset.ssubset_iff_subset_ne] at h
  have hne : (W \ U).Nonempty := by
    by_contra hn
    have hs : W ⊆ U := fun v hv => by
      by_contra hh
      exact hn ⟨v, Finset.mem_sdiff.mpr ⟨hv,hh⟩⟩
    exact h.2 (Finset.Subset.antisymm h.1 hs)
  obtain ⟨v,hv⟩ := hne
  have hle := Finset.single_le_sum (f := f) (fun v _ => Nat.zero_le (f v)) hv
  have hadd := Finset.sum_sdiff (f := f) h.1
  have hpos := hp v
  omega

private theorem split_union {X : Type*} [DecidableEq X] (U : X → Finset V)
    (D : Finset X) (i : X) :
    unionOf U (insert i D) = U i ∪ unionOf U D := by
  ext v
  simp only [unionOf, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨j,rfl | hj,hv⟩
    · exact Or.inl hv
    · exact Or.inr ⟨j,hj,hv⟩
  · rintro (hv | ⟨j,hj,hv⟩)
    · exact ⟨i,Or.inl rfl,hv⟩
    · exact ⟨j,Or.inr hj,hv⟩

-- An extra deletion saves its full mass if the other deletions do not cover its cut.
private theorem insert_probe [Fintype V] {X : Type*} [DecidableEq X]
    (U : X → Finset V) (f : V → ℕ) (D : Finset X) (i : X)
    (hl : ∀ j ∈ D, U i ⊂ U j ∨ Disjoint (U i) (U j))
    (hw : 0 < ∑ v ∈ U i, f v) (hpos : 0 < remaining U f D) :
    remaining U f (insert i D) ≤ remaining U f D - (∑ v ∈ U i, f v) ↔
      ¬ ∃ j ∈ D, U i ⊂ U j := by
  classical
  by_cases h : ∃ j ∈ D, U i ⊂ U j
  · obtain ⟨j,hj,hij⟩ := h
    have hsub : U i ⊆ unionOf U D :=
      fun v hv => Finset.mem_biUnion.mpr ⟨j,hj,hij.1 hv⟩
    have he : unionOf U (insert i D) = unionOf U D := by
      rw [split_union, Finset.union_eq_right.mpr hsub]
    have hrem : remaining U f (insert i D) = remaining U f D := by simp only [remaining,he]
    constructor
    · intro hh hh'
      rw [hrem] at hh
      omega
    · intro hh
      exact (hh ⟨j,hj,hij⟩).elim
  · have hd : Disjoint (U i) (unionOf U D) := by
      rw [Finset.disjoint_left]
      rintro v hv hv'
      obtain ⟨j,hj,hjv⟩ := Finset.mem_biUnion.mp hv'
      rcases hl j hj with hij | hd
      · exact h ⟨j,hj,hij⟩
      · exact Finset.disjoint_left.mp hd hv hjv
    have hsum := Finset.sum_union (f := f) hd
    have h₁ := remaining_add U f (insert i D)
    have h₂ := remaining_add U f D
    rw [split_union, hsum] at h₁
    simp only [h, not_false_eq_true, iff_true]
    omega

private inductive QueryTree (Q : Type*) where
  | leaf
  | node (q : Q) (yes no : QueryTree Q)

private def QueryTree.depth {Q : Type*} : QueryTree Q → ℕ
  | .leaf => 0
  | .node _ yes no => max yes.depth no.depth + 1

private def QueryTree.ask {Q : Type*} : QueryTree Q → List Bool → Option Q
  | .leaf, _ => none
  | .node q _ _, [] => some q
  | .node _ yes _, true::l => yes.ask l
  | .node _ _ no, false::l => no.ask l

private def QueryTree.transcript {Q : Type*} (answer : Q → Bool) :
    QueryTree Q → List Bool
  | .leaf => []
  | .node q yes no =>
      match answer q with
      | true => true :: yes.transcript answer
      | false => false :: no.transcript answer

private def QueryTree.checked {M Q : Type*} (valid : Q → Prop)
    (answer : M → Q → Bool) (goal : M → M → Prop) : QueryTree Q → Set M → Prop
  | .leaf, S => ∀ a ∈ S, ∀ b ∈ S, goal a b
  | .node q yes no, S =>
      valid q ∧
        yes.checked valid answer goal {a | a ∈ S ∧ answer a q = true} ∧
        no.checked valid answer goal {a | a ∈ S ∧ answer a q = false}

private theorem QueryTree.ask_valid {M Q : Type*} {valid : Q → Prop}
    {answer : M → Q → Bool} {goal : M → M → Prop} {t : QueryTree Q} {S : Set M}
    (h : t.checked valid answer goal S) {l : List Bool} {q : Q}
    (hq : t.ask l = some q) : valid q := by
  induction t generalizing S l with
  | leaf => simp [QueryTree.ask] at hq
  | node q' yes no ihy ihn =>
    cases l with
    | nil =>
      change some q' = some q at hq
      cases hq
      exact h.1
    | cons b l =>
      cases b
      · exact ihn h.2.2 hq
      · exact ihy h.2.1 hq

private theorem QueryTree.terminal {Q : Type*} (t : QueryTree Q) (ans : Q → Bool) :
    t.ask (t.transcript ans) = none := by
  induction t with
  | leaf => rfl
  | node q yes no iy ino =>
    cases h : ans q <;> simp only [QueryTree.transcript, h, QueryTree.ask, iy, ino]

private theorem QueryTree.length_transcript {Q : Type*} (t : QueryTree Q) (ans : Q → Bool) :
    (t.transcript ans).length ≤ t.depth := by
  induction t with
  | leaf => rfl
  | node q yes no iy ino =>
    cases h : ans q <;> simp only [QueryTree.transcript, h, QueryTree.depth, List.length_cons] <;>
      omega

private theorem QueryTree.asks_transcript {Q : Type*} (t : QueryTree Q) (ans : Q → Bool)
    {j : ℕ} (hj : j < (t.transcript ans).length) :
    ∃ q, t.ask ((t.transcript ans).take j) = some q ∧
      (t.transcript ans)[j]? = some (ans q) := by
  induction t generalizing j with
  | leaf => simp [QueryTree.transcript] at hj
  | node q yes no iy ino =>
    cases h : ans q
    · simp only [QueryTree.transcript, h, List.length_cons] at hj ⊢
      cases j with
      | zero => exact ⟨q,rfl,by simpa using h.symm⟩
      | succ j =>
        obtain ⟨p,hp,ha⟩ := ino (j := j) (by omega)
        exact ⟨p,hp,ha⟩
    · simp only [QueryTree.transcript, h, List.length_cons] at hj ⊢
      cases j with
      | zero => exact ⟨q,rfl,by simpa using h.symm⟩
      | succ j =>
        obtain ⟨p,hp,ha⟩ := iy (j := j) (by omega)
        exact ⟨p,hp,ha⟩

private theorem QueryTree.identifies {M Q : Type*} {valid : Q → Prop} {ans : M → Q → Bool}
    {goal : M → M → Prop} {t : QueryTree Q} {S : Set M}
    (h : t.checked valid ans goal S) {a b : M} (ha : a ∈ S) (hb : b ∈ S)
    (he : t.transcript (ans a) = t.transcript (ans b)) : goal a b := by
  induction t generalizing S with
  | leaf => exact h a ha b hb
  | node q yes no iy ino =>
    cases h₁ : ans a q <;> cases h₂ : ans b q <;>
      simp only [QueryTree.transcript, h₁, h₂, List.cons.injEq,
        Bool.true_eq_false, Bool.false_eq_true, false_and, true_and] at he
    · exact ino h.2.2 ⟨ha,h₁⟩ ⟨hb,h₂⟩ he
    · exact iy h.2.1 ⟨ha,h₁⟩ ⟨hb,h₂⟩ he

private theorem learn_interval {M Q : Type*} {valid : Q → Prop} {ans : M → Q → Bool}
    {goal : M → M → Prop} {S : Set M} (rank : M → ℕ) (probe : ℕ → Q)
    (safe : ∀ middle, valid (probe middle))
    (tests : ∀ middle a, a ∈ S → (ans a (probe middle) = true ↔ rank a ≤ middle))
    (tail : ℕ)
    (finish : ∀ C : Set M, C ⊆ S → (∀ a ∈ C, ∀ b ∈ C, rank a = rank b) →
      ∃ t : QueryTree Q, t.checked valid ans goal C ∧ t.depth ≤ tail)
    (C : Set M) (hCS : C ⊆ S) (lo hi fuel : ℕ)
    (hi_lo : lo ≤ hi) (hsize : hi - lo < 2^fuel)
    (hr : ∀ a ∈ C, lo ≤ rank a ∧ rank a ≤ hi) :
    ∃ t : QueryTree Q, t.checked valid ans goal C ∧ t.depth ≤ fuel + tail := by
  induction fuel generalizing C lo hi with
  | zero =>
    obtain ⟨t, ht, hd⟩ := finish C hCS (by
      intro a ha b hb
      have h₁ := hr a ha
      have h₂ := hr b hb
      simp only [pow_zero] at hsize
      omega)
    exact ⟨t, ht, by simpa using hd⟩
  | succ fuel ih =>
    by_cases he : lo = hi
    · obtain ⟨t, ht, hd⟩ := finish C hCS (by
        intro a ha b hb
        have h₁ := hr a ha
        have h₂ := hr b hb
        omega)
      exact ⟨t, ht, by omega⟩
    · let mid := (lo + hi) / 2
      let q := probe mid
      let L : Set M := {a | a ∈ C ∧ ans a q = true}
      let R : Set M := {a | a ∈ C ∧ ans a q = false}
      have hlo : lo ≤ mid := by dsimp [mid]; omega
      have hhi : mid + 1 ≤ hi := by dsimp [mid]; omega
      rw [pow_succ] at hsize
      have hsl : mid - lo < 2 ^ fuel := by dsimp [mid]; omega
      have hsr : hi - (mid+1) < 2 ^ fuel := by dsimp [mid]; omega
      obtain ⟨y,hy,dy⟩ := ih L (fun _ h => hCS h.1) lo mid hlo hsl (by
        intro a ha
        exact ⟨(hr a ha.1).1,(tests mid a (hCS ha.1)).mp ha.2⟩)
      obtain ⟨n,hn,dn⟩ := ih R (fun _ h => hCS h.1) (mid+1) hi hhi hsr (by
        intro a ha
        have hh : ¬rank a ≤ mid := fun h =>
          Bool.false_ne_true (ha.2.symm.trans ((tests mid a (hCS ha.1)).mpr h))
        exact ⟨by omega,(hr a ha.1).2⟩)
      exact ⟨.node q y n, ⟨safe mid,hy,hn⟩, by simp only [QueryTree.depth]; omega⟩

private structure Profile (m : ℕ) (V : Type*) [DecidableEq V] [Fintype V]
    (limit : ℕ) (seek : List Bool) where
  cut : Fin m → Finset V
  weight : V → ℕ
  charge : List Bool → V → ℕ
  laminar : ∀ i j, i ≠ j → cut i ⊂ cut j ∨ cut j ⊂ cut i ∨ Disjoint (cut i) (cut j)
  nonempty : ∀ i, (cut i).Nonempty
  retained : ∃ v, ∀ i, v ∉ cut i
  positive : ∀ v, 0 < weight v
  bounded : (∑ v, weight v) ≤ limit
  even : ∀ D w, ∃ k, remaining cut (charge w) D = 2*k
  seek_eq : ∀ D, remaining cut (charge seek) D = 2 * remaining cut weight D

private abbrev Answers (m : ℕ) := Finset (Fin m) → List Bool → ℕ → Prop
private abbrev Probe (m : ℕ) := Finset (Fin m) × ℕ

section Profiles
variable [Fintype V] {m limit : ℕ} {seek : List Bool}

private noncomputable def Profile.raw (A : Profile m V limit seek) (D : Finset (Fin m)) (w : List Bool) :=
  remaining A.cut (A.charge w) D

private def Profile.full (A : Profile m V limit seek) : Answers m :=
  fun D w b => A.raw D w ≤ 2*b

private def Profile.seed (A : Profile m V limit seek) : Answers m :=
  fun D w b => D.card ≤ 1 ∧ A.full D w b

private def Profile.mass (A : Profile m V limit seek) (i : Fin m) :=
  ∑ v ∈ A.cut i, A.weight v

private noncomputable def Profile.cost (A : Profile m V limit seek) (D : Finset (Fin m)) :=
  remaining A.cut A.weight D

private noncomputable def Profile.answer (A : Profile m V limit seek) (q : Probe m) : Bool :=
  decide (A.cost q.1 ≤ q.2)

private def Profile.agrees (A B : Profile m V limit seek) (σ : Equiv.Perm (Fin m))
    (k : ℕ) : Prop :=
  ∀ i j : Fin m, (σ.symm i).val < k → (σ.symm j).val < k →
    (A.cut i ⊂ A.cut j ↔ B.cut i ⊂ B.cut j)

private theorem Profile.cost_pos (A : Profile m V limit seek) (D : Finset (Fin m)) :
    0 < A.cost D := by
  obtain ⟨v,hv⟩ := A.retained
  have hm : v ∈ Finset.univ \ unionOf A.cut D := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,unionOf, Finset.mem_biUnion]
    rintro ⟨i,_,hi⟩
    exact hv i hi
  exact (A.positive v).trans_le <| Finset.single_le_sum (fun v _ => Nat.zero_le (A.weight v)) hm

private theorem Profile.cost_le (A : Profile m V limit seek) (D : Finset (Fin m)) :
    A.cost D ≤ limit :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans A.bounded

private theorem Profile.mass_pos (A : Profile m V limit seek) (i : Fin m) :
    0 < A.mass i := by
  obtain ⟨v,hv⟩ := A.nonempty i
  exact (A.positive v).trans_le (Finset.single_le_sum (fun v _ => Nat.zero_le (A.weight v)) hv)

private theorem Profile.raw_of_seed {A B : Profile m V limit seek} (h : A.seed = B.seed)
    (D : Finset (Fin m)) (hD : D.card ≤ 1) (w : List Bool) :
    A.raw D w = B.raw D w := by
  obtain ⟨a,ha⟩ := A.even D w
  obtain ⟨b,hb⟩ := B.even D w
  change A.raw D w = 2*a at ha
  change B.raw D w = 2*b at hb
  have hab : B.raw D w ≤ 2*a := by
    have h₁ : A.seed D w a := ⟨hD,ha.le⟩
    rw [h] at h₁
    exact h₁.2
  have hba : A.raw D w ≤ 2*b := by
    have h₁ : B.seed D w b := ⟨hD,hb.le⟩
    rw [← h] at h₁
    exact h₁.2
  omega

private theorem Profile.charges_of_seed {A B : Profile m V limit seek} (h : A.seed = B.seed)
    (w : List Bool) :
    (∑ v, A.charge w v) = (∑ v, B.charge w v) ∧
    ∀ i, (∑ v ∈ A.cut i, A.charge w v) = ∑ v ∈ B.cut i, B.charge w v := by
  have h₀ := A.raw_of_seed h ∅ (by simp) w
  change remaining A.cut (A.charge w) ∅ = remaining B.cut (B.charge w) ∅ at h₀
  rw [remaining_empty, remaining_empty] at h₀
  refine ⟨h₀,?_⟩
  intro i
  have h₁ := A.raw_of_seed h {i} (by simp) w
  change remaining A.cut (A.charge w) {i} = remaining B.cut (B.charge w) {i} at h₁
  have h₂ := remaining_single A.cut (A.charge w) i
  have h₃ := remaining_single B.cut (B.charge w) i
  omega

private theorem Profile.cost_of_seed {A B : Profile m V limit seek} (h : A.seed = B.seed)
    (D : Finset (Fin m)) (hD : D.card ≤ 1) :
    A.cost D = B.cost D := by
  have hA := A.seek_eq D
  have hB := B.seek_eq D
  have h₁ := A.raw_of_seed h D hD seek
  change A.raw D seek = 2*A.cost D at hA
  change B.raw D seek = 2*B.cost D at hB
  omega

private theorem Profile.weights_of_seed {A B : Profile m V limit seek} (h : A.seed = B.seed) :
    (∑ v, A.weight v) = (∑ v, B.weight v) ∧ A.mass = B.mass := by
  have h₀ := A.cost_of_seed h ∅ (by simp)
  change remaining A.cut A.weight ∅ = remaining B.cut B.weight ∅ at h₀
  rw [remaining_empty, remaining_empty] at h₀
  refine ⟨h₀,funext fun i => ?_⟩
  have h₁ := A.cost_of_seed h {i} (by simp)
  change remaining A.cut A.weight {i} = remaining B.cut B.weight {i} at h₁
  have h₂ := remaining_single A.cut A.weight i
  have h₃ := remaining_single B.cut B.weight i
  unfold Profile.mass
  omega

private theorem Profile.cost_agree {A B : Profile m V limit seek} {σ : Equiv.Perm (Fin m)}
    {k : ℕ} (h : A.seed = B.seed) (ha : A.agrees B σ k)
    (D : Finset (Fin m)) (hD : ∀ i ∈ D, (σ.symm i).val < k) :
    A.cost D = B.cost D := by
  obtain ⟨ht,hm⟩ := A.weights_of_seed h
  exact remaining_eq A.laminar B.laminar
    (fun i hi j hj => ha i j (hD i hi) (hD j hj)) ht (fun i _ => congrFun hm i)

private theorem Profile.full_agree {A B : Profile m V limit seek} {σ : Equiv.Perm (Fin m)}
    (h : A.seed = B.seed) (ha : A.agrees B σ m) : A.full = B.full := by
  funext D w b
  obtain ⟨ht,hs⟩ := A.charges_of_seed h w
  have hh := remaining_eq A.laminar B.laminar
    (D := D) (fun i _ j _ => ha i j (σ.symm i).isLt (σ.symm j).isLt)
    ht (fun i _ => hs i)
  unfold Profile.full Profile.raw
  rw [hh]

private theorem Profile.mass_lt {A : Profile m V limit seek} {i j : Fin m}
    (h : A.cut i ⊂ A.cut j) : A.mass i < A.mass j :=
  strict_sum h A.positive

private theorem Profile.nesting_order {A : Profile m V limit seek} {σ : Equiv.Perm (Fin m)}
    (hs : Antitone (A.mass ∘ σ)) {i j : Fin m} (h : A.cut i ⊂ A.cut j) :
    (σ.symm j).val < (σ.symm i).val := by
  by_contra hn
  have hle : σ.symm i ≤ σ.symm j := by exact Nat.le_of_not_lt hn
  have hh := hs hle
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hh
  exact (not_le_of_gt (A.mass_lt h)) hh

private noncomputable def Profile.ancestors (A : Profile m V limit seek)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => (σ.symm j).val < (σ.symm i).val ∧ A.cut i ⊂ A.cut j

-- Zero denotes no earlier ancestor. Otherwise the rank encodes the last one.
private noncomputable def Profile.rank (A : Profile m V limit seek)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) : ℕ :=
  (A.ancestors σ i).sup fun j => (σ.symm j).val + 1

private theorem Profile.rank_le (A : Profile m V limit seek) (σ : Equiv.Perm (Fin m))
    (i : Fin m) : A.rank σ i ≤ (σ.symm i).val := by
  exact Finset.sup_le fun j hj => (Finset.mem_filter.mp hj).2.1

private theorem Profile.rank_spec {A : Profile m V limit seek} {σ : Equiv.Perm (Fin m)}
    {i j : Fin m} (hj : (σ.symm j).val < (σ.symm i).val) (h : A.cut i ⊂ A.cut j) :
    (σ.symm j).val + 1 ≤ A.rank σ i :=
  Finset.le_sup (f := fun j => (σ.symm j).val + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj,h⟩)

private theorem Profile.rank_witness {A : Profile m V limit seek} {σ : Equiv.Perm (Fin m)}
    {i : Fin m} (hr : 0 < A.rank σ i) :
    ∃ j, (σ.symm j).val < (σ.symm i).val ∧ A.cut i ⊂ A.cut j ∧
      (σ.symm j).val + 1 = A.rank σ i := by
  obtain ⟨j,hj,h⟩ := (Finset.le_sup_iff (show ⊥ < A.rank σ i from hr)).mp
    (show A.rank σ i ≤ (A.ancestors σ i).sup _ from le_rfl)
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hj
  exact ⟨j,h₁,h₂,(A.rank_spec h₁ h₂).antisymm h⟩

private theorem Profile.ancestor_chain {A : Profile m V limit seek} {σ : Equiv.Perm (Fin m)}
    (hs : Antitone (A.mass ∘ σ)) {i p j : Fin m}
    (hp : A.cut i ⊂ A.cut p) (hr : (σ.symm p).val + 1 = A.rank σ i)
    (hj : (σ.symm j).val < (σ.symm i).val) :
    A.cut i ⊂ A.cut j ↔ p = j ∨ A.cut p ⊂ A.cut j := by
  constructor
  · intro h
    by_cases he : p = j
    · exact Or.inl he
    rcases A.laminar p j he with h₁ | h₂ | hd
    · exact Or.inr h₁
    · have hlt := A.nesting_order hs h₂
      have hle := A.rank_spec hj h
      omega
    · obtain ⟨v,hv⟩ := A.nonempty i
      exact (Finset.disjoint_left.mp hd (hp.1 hv) (h.1 hv)).elim
  · rintro (rfl | h)
    · exact hp
    · exact lt_trans hp h

private theorem Profile.agrees_next {A B : Profile m V limit seek} {σ : Equiv.Perm (Fin m)}
    {k : ℕ} {i : Fin m} (hi : (σ.symm i).val = k)
    (ha : A.agrees B σ k) (sa : Antitone (A.mass ∘ σ)) (sb : Antitone (B.mass ∘ σ))
    (hr : A.rank σ i = B.rank σ i) : A.agrees B σ (k+1) := by
  have hnew (j : Fin m) (hj : (σ.symm j).val < k) :
      A.cut i ⊂ A.cut j ↔ B.cut i ⊂ B.cut j := by
    have hj' : (σ.symm j).val < (σ.symm i).val := by omega
    by_cases hz : A.rank σ i = 0
    · have h₁ : ¬ A.cut i ⊂ A.cut j := by
        intro h
        have hh := A.rank_spec hj' h
        omega
      have h₂ : ¬ B.cut i ⊂ B.cut j := by
        intro h
        have hh := B.rank_spec hj' h
        omega
      exact iff_of_false h₁ h₂
    · obtain ⟨p,hp,hpa,hpr⟩ := A.rank_witness (σ := σ) (i := i) (by omega)
      obtain ⟨q,hq,hqa,hqr⟩ := B.rank_witness (σ := σ) (i := i) (by omega)
      have he : p = q := σ.symm.injective (Fin.ext (by omega))
      subst q
      exact (A.ancestor_chain sa hpa hpr hj').trans <|
        (or_congr Iff.rfl (ha p j (hi ▸ hp) hj)).trans (B.ancestor_chain sb hqa hqr hj').symm
  intro x y hx hy
  by_cases hx' : (σ.symm x).val < k
  · by_cases hy' : (σ.symm y).val < k
    · exact ha x y hx' hy'
    · have he : y = i := σ.symm.injective (Fin.ext (by omega))
      subst y
      have h₁ : ¬ A.cut x ⊂ A.cut i := by
        intro h
        have ho := A.nesting_order sa h
        omega
      have h₂ : ¬ B.cut x ⊂ B.cut i := by
        intro h
        have ho := B.nesting_order sb h
        omega
      exact iff_of_false h₁ h₂
  · have he : x = i := σ.symm.injective (Fin.ext (by omega))
    subst x
    by_cases hy' : (σ.symm y).val < k
    · exact hnew y hy'
    · have he : y = i := σ.symm.injective (Fin.ext (by omega))
      subst y
      simp

private noncomputable def suffix (σ : Equiv.Perm (Fin m)) (i : Fin m) (middle : ℕ) :
    Finset (Fin m) :=
  Finset.univ.filter (fun j => (σ.symm j).val < (σ.symm i).val ∧ middle < (σ.symm j).val + 1)

private theorem Profile.rank_probe (A : Profile m V limit seek) {σ : Equiv.Perm (Fin m)}
    (hs : Antitone (A.mass ∘ σ)) (i : Fin m) (middle : ℕ) :
    A.answer (insert i (suffix σ i middle), A.cost (suffix σ i middle) - A.mass i) = true ↔
      A.rank σ i ≤ middle := by
  let D := suffix σ i middle
  have hx (j : Fin m) (hj : j ∈ D) : (σ.symm j).val < (σ.symm i).val ∧
      middle < (σ.symm j).val + 1 := (Finset.mem_filter.mp hj).2
  have hl : ∀ j ∈ D, A.cut i ⊂ A.cut j ∨ Disjoint (A.cut i) (A.cut j) := by
    intro j hj
    have ho := (hx j hj).1
    have hne : i ≠ j := by rintro rfl; omega
    rcases A.laminar i j hne with h | h | h
    · exact Or.inl h
    · have hh := A.nesting_order hs h
      omega
    · exact Or.inr h
  change decide (A.cost (insert i D) ≤ A.cost D - A.mass i) = true ↔ _
  rw [decide_eq_true_eq]
  refine (insert_probe A.cut A.weight D i hl (A.mass_pos i) (A.cost_pos D)).trans ?_
  constructor
  · intro h
    apply Finset.sup_le
    intro j hj
    obtain ⟨_,hp,ha⟩ := Finset.mem_filter.mp hj
    by_contra hnot
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hp,by omega⟩, ha⟩
  · intro h
    rintro ⟨j,hj,ha⟩
    have ⟨hp,hm⟩ := hx j hj
    have hh := A.rank_spec hp ha
    omega

private def stageBudget (k : ℕ) : ℕ := if k = 0 then 0 else Nat.log2 k + 1

private def queryBudget (k : ℕ) : ℕ := (Finset.range k).sum stageBudget

private theorem stageBudget_pow (k : ℕ) : k < 2 ^ stageBudget k := by
  by_cases hk : k = 0
  · simp [hk,stageBudget]
  · rw [stageBudget,if_neg hk]
    by_contra hh
    have h := (Nat.le_log2 hk).mpr (Nat.le_of_not_gt hh)
    omega

private theorem prefix_budget_le {a b : ℕ} (h : a ≤ b) : queryBudget a ≤ queryBudget b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem build_profile_tree (seed : Answers m) :
    ∃ t : QueryTree (Probe m),
      t.checked (fun q => q.2 ≤ limit) (Profile.answer (V := V) (limit := limit) (seek := seek))
        (fun a b => a.full = b.full) {a | a.seed = seed} ∧ t.depth ≤ queryBudget m := by
  let M := Profile m V limit seek
  let S : Set M := {a | a.seed = seed}
  let valid : Probe m → Prop := fun q => q.2 ≤ limit
  let ans : M → Probe m → Bool := Profile.answer
  let goal : M → M → Prop := fun a b => a.full = b.full
  change ∃ t : QueryTree (Probe m), t.checked valid ans goal S ∧ t.depth ≤ queryBudget m
  by_cases hS : S.Nonempty
  · obtain ⟨base,hbase⟩ := hS
    let key : Fin m → OrderDual ℕ := fun i => OrderDual.toDual (base.mass i)
    let σ := Tuple.sort key
    have hsort (a : M) (ha : a ∈ S) : Antitone (a.mass ∘ σ) := by
      have he : a.seed = base.seed := ha.trans hbase.symm
      rw [(Profile.weights_of_seed he).2]
      exact Tuple.monotone_sort key
    have build : ∀ n k : ℕ, k+n = m → ∀ C : Set M, C ⊆ S →
        (∀ a ∈ C, ∀ b ∈ C, a.agrees b σ k) →
        ∃ t : QueryTree (Probe m), t.checked valid ans goal C ∧
          t.depth ≤ queryBudget m - queryBudget k := by
      intro n
      induction n with
      | zero =>
        intro k hk C hCS ha
        simp only [Nat.add_zero] at hk
        subst k
        refine ⟨.leaf, ?_, Nat.zero_le _⟩
        intro a hA b hB
        have he : a.seed = b.seed := (hCS hA).trans (hCS hB).symm
        exact Profile.full_agree he (ha a hA b hB)
      | succ n ih =>
        intro k hk C hCS ha
        by_cases hC : C.Nonempty
        · obtain ⟨c,hc⟩ := hC
          have hkm : k < m := by omega
          let i := σ ⟨k,hkm⟩
          have hi : (σ.symm i).val = k := by simp [i]
          let rank : M → ℕ := fun a => a.rank σ i
          let probe : ℕ → Probe m := fun b =>
            let D := suffix σ i b
            (insert i D, c.cost D - c.mass i)
          have hp (b : ℕ) : valid (probe b) :=
            (Nat.sub_le _ _).trans (c.cost_le _)
          have hr (b : ℕ) (a : M) (hA : a ∈ C) :
              ans a (probe b) = true ↔ rank a ≤ b := by
            let D := suffix σ i b
            have he : c.seed = a.seed := (hCS hc).trans (hCS hA).symm
            have hd : c.cost D = a.cost D := Profile.cost_agree he (ha c hc a hA) D (by
              intro j hj
              exact hi ▸ (Finset.mem_filter.mp hj).2.1)
            have hm : c.mass i = a.mass i := congrFun (Profile.weights_of_seed he).2 i
            change a.answer (insert i D, c.cost D - c.mass i) = true ↔ a.rank σ i ≤ b
            rw [hd,hm]
            exact a.rank_probe (hsort a (hCS hA)) i b
          have hfin (C' : Set M) (hsub : C' ⊆ C) (hr : ∀ a ∈ C', ∀ b ∈ C', rank a = rank b) :
              ∃ t : QueryTree (Probe m), t.checked valid ans goal C' ∧
                t.depth ≤ queryBudget m - queryBudget (k+1) := by
            refine ih (k+1) (by omega) C' (fun _ h => hCS (hsub h)) ?_
            intro a hA b hB
            exact Profile.agrees_next hi (ha a (hsub hA) b (hsub hB))
              (hsort a (hCS (hsub hA))) (hsort b (hCS (hsub hB))) (hr a hA b hB)
          obtain ⟨t,ht,hl⟩ := learn_interval rank probe hp hr
            (queryBudget m - queryBudget (k+1)) hfin C (fun _ h => h) 0 k (stageBudget k)
            (Nat.zero_le _) (by simpa using stageBudget_pow k) (by
              intro a _
              exact ⟨Nat.zero_le _, hi ▸ a.rank_le σ i⟩)
          have hle : queryBudget (k+1) ≤ queryBudget m :=
            prefix_budget_le (Nat.succ_le_of_lt hkm)
          have hh : queryBudget (k+1) = queryBudget k + stageBudget k :=
            Finset.sum_range_succ _ _
          exact ⟨t,ht,by omega⟩
        · exact ⟨.leaf, (fun a hA _ _ => (hC ⟨a,hA⟩).elim), Nat.zero_le _⟩
    obtain ⟨t,ht,hd⟩ := build m 0 (by simp) S (fun _ h => h)
      (fun _ _ _ _ i j hi _ => (Nat.not_lt_zero _ hi).elim)
    exact ⟨t,ht,hd.trans (Nat.sub_le _ _)⟩
  · exact ⟨.leaf,(fun a hA _ _ => (hS ⟨a,hA⟩).elim), Nat.zero_le _⟩

private theorem profile_protocol (m : ℕ) (V : Type*) [DecidableEq V] [Fintype V]
    (limit : ℕ) (seek : List Bool) :
    ∃ (ask : Answers m → List Bool → Option (Probe m))
      (decode : Answers m → List Bool → Answers m),
      (∀ seed l D b, ask seed l = some (D,b) → b ≤ limit) ∧
      ∀ A : Profile m V limit seek, ∃ l : List Bool,
        ask A.seed l = none ∧
        (∀ j < l.length, ∃ D b, ask A.seed (l.take j) = some (D,b) ∧
          (l[j]? = some true ↔ A.cost D ≤ b)) ∧
        l.length ≤ queryBudget m ∧ decode A.seed l = A.full := by
  let tree (seed : Answers m) : QueryTree (Probe m) :=
    (build_profile_tree (V := V) (limit := limit) (seek := seek) seed).choose
  have ht (seed : Answers m) :
      (tree seed).checked (fun q => q.2 ≤ limit) Profile.answer
        (fun a b => a.full = b.full) {a : Profile m V limit seek | a.seed = seed} ∧
      (tree seed).depth ≤ queryBudget m :=
    (build_profile_tree (V := V) (limit := limit) (seek := seek) seed).choose_spec
  refine ⟨fun seed l => (tree seed).ask l,
    fun seed l D w b => ∃ a : Profile m V limit seek, a.seed = seed ∧
      (tree seed).transcript a.answer = l ∧ a.full D w b, ?_, ?_⟩
  · intro seed l D b h
    exact QueryTree.ask_valid (ht seed).1 h
  · intro A
    let t := tree A.seed
    let l := t.transcript A.answer
    refine ⟨l,t.terminal _,?_,(t.length_transcript _).trans (ht A.seed).2,?_⟩
    · intro j hj
      obtain ⟨⟨D,b⟩,hq,hj'⟩ := t.asks_transcript A.answer hj
      refine ⟨D,b,hq,?_⟩
      rw [hj',Option.some.injEq]
      simp only [Profile.answer, decide_eq_true_eq]
    · funext D w b
      apply propext
      constructor
      · rintro ⟨a,ha,hl,hf⟩
        have he := QueryTree.identifies (ht A.seed).1 ha rfl hl
        simpa only [he] using hf
      · intro hf
        exact ⟨A,rfl,rfl,hf⟩

end Profiles

section GraphProfile

private noncomputable def graphCharge {N : ℕ} (G : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (o : Fin N) (w : List Bool) (v : Fin N) : ℕ :=
  scalar (G.dist o v) (H o) (H v) w

private noncomputable def graphWeight {N : ℕ} (G : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (o v : Fin N) : ℕ :=
  (H o + 2 * (N : ℤ) - (G.dist o v : ℤ) - H v).natAbs / 2

private theorem graph_dist_lt {N : ℕ} {G : SimpleGraph (Fin N)} (hc : G.Connected)
    (o v : Fin N) : G.dist o v < N := by
  obtain ⟨p,hp,hd⟩ := hc.exists_path_of_dist o v
  have h := hp.length_lt_natCard
  simpa [hd,Nat.card_eq_fintype_card] using h

private theorem graphWeight_spec {N : ℕ} {G : SimpleGraph (Fin N)} {H : Fin N → ℤ}
    (hc : G.Connected) (hh : good G H) (o v : Fin N) :
    0 < graphWeight G H o v ∧ graphWeight G H o v ≤ N := by
  have hl := graph_dist_lt hc o v
  have hb := dist_bounds hh (hc o v)
  unfold graphWeight
  omega

private theorem moveCost_erase {m N : ℕ} {G : SimpleGraph (Fin N)} {H : Fin N → ℤ}
    {o : Fin N} {e : Fin m → Sym2 (Fin N)} (hc : G.Connected)
    (he : ∀ i, e i ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e i}).Connected)
    (D : Finset (Fin m)) (w : List Bool) :
    moveCost (eraseEdges G e D) o H w =
      remaining (lost G o ∘ e) (graphCharge G H o w) D := by
  have hp := pool_erase (o := o) hc he D
  unfold moveCost remaining unionOf
  rw [← hp]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  unfold graphCharge
  rw [dist_erase hc he D (mem_pool.mp hv)]

private theorem jumpCost_erase {m N : ℕ} {G : SimpleGraph (Fin N)} {H : Fin N → ℤ}
    {o : Fin N} {e : Fin m → Sym2 (Fin N)} (hc : G.Connected) (hh : good G H)
    (he : ∀ i, e i ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e i}).Connected)
    (D : Finset (Fin m)) :
    jumpCost (eraseEdges G e D) o H N =
      remaining (lost G o ∘ e) (graphWeight G H o) D := by
  have hp := pool_erase (o := o) hc he D
  let F := eraseEdges G e D
  unfold jumpCost remaining unionOf
  rw [← hp]
  change (∑ v, delta H (jump F o H N) v / 2) =
    ∑ v ∈ pool F o, graphWeight G H o v
  have hsub : (∑ v ∈ pool F o, delta H (jump F o H N) v / 2) =
      ∑ v, delta H (jump F o H N) v / 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro v _ hv
    have hn := mt (mem_pool (F := F) (o := o) (v := v)).mpr hv
    simp [jump,delta,stage,hn]
  rw [← hsub]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have hr := mem_pool.mp hv
  have hd := dist_erase hc he D hr
  change F.dist o v = G.dist o v at hd
  have hlt := graph_dist_lt hc o v
  have hb := dist_bounds hh (hc o v)
  unfold delta jump graphWeight
  simp only [stage, if_pos hr, hd]
  have hclip : clip (G.dist o v) (H o + 2*(N : ℤ)) (H v) =
      H o + 2*(N : ℤ) - G.dist o v := by
    unfold clip
    omega
  rw [hclip]

private noncomputable def graphProfile {m N : ℕ} (G : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (o : Fin N) (e : Fin m → Sym2 (Fin N)) (hc : G.Connected) (hh : good G H)
    (hi : Function.Injective e)
    (he : ∀ i, e i ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e i}).Connected) :
    Profile m (Fin N) (N*N) (List.replicate N true) where
  cut := lost G o ∘ e
  weight := graphWeight G H o
  charge := graphCharge G H o
  laminar := fun i j hn => lost_laminar hc (fun h => hn (hi h)) (he i) (he j)
  nonempty := fun i => by
    obtain ⟨a,b,hab,_,hb⟩ := orient (o := o) hc (he i).1 (he i).2
    exact ⟨b,mem_lost.mpr hb⟩
  retained := ⟨o,fun i h => mem_lost.mp h SimpleGraph.Reachable.rfl⟩
  positive := fun v => (graphWeight_spec hc hh o v).1
  bounded := by
    calc
      (∑ v, graphWeight G H o v) ≤ ∑ _ : Fin N, N :=
        Finset.sum_le_sum (fun v _ => (graphWeight_spec hc hh o v).2)
      _ = N*N := by simp
  even := fun D w => by
    rw [← moveCost_erase (H := H) hc he D w]
    obtain ⟨u,_,_,hu⟩ := trace_upper (erase_good hh e D) o w
    exact ⟨u.length,hu.symm⟩
  seek_eq := fun D => by
    rw [← moveCost_erase (H := H) hc he D, ← jumpCost_erase hc hh he D]
    exact jump_moveCost (erase_good hh e D) N

private theorem trace_iff_cost [Fintype V] {F : SimpleGraph V} {A : V → ℤ} (h : good F A)
    (o : V) (w : List Bool) (b : ℕ) :
    (∃ u : List (V × Bool), u.length ≤ b ∧
      (∀ j ≤ u.length, proper F (prefixHeight A u j)) ∧ word o u = w) ↔
      moveCost F o A w ≤ 2*b := by
  constructor
  · rintro ⟨u,hu,hl,rfl⟩
    have hcost := trace_lower ((play_iff h u).mpr hl) o
    omega
  · intro hcost
    obtain ⟨u,hu,hw,hlen⟩ := trace_upper h o w
    exact ⟨u,by omega,(play_iff h u).mp hu,hw⟩

private theorem reach_iff_cost [Fintype V] {F : SimpleGraph V} {A : V → ℤ} (h : good F A)
    (o : V) (n b : ℕ) :
    (∃ u : List (V × Bool), u.length ≤ b ∧
      (∀ j ≤ u.length, proper F (prefixHeight A u j)) ∧
      A o + 2 * (n : ℤ) ≤ prefixHeight A u u.length o) ↔
      jumpCost F o A n ≤ b := by
  constructor
  · rintro ⟨u,hu,hl,hr⟩
    rw [← fold_height] at hr
    exact (jump_lower ((play_iff h u).mpr hl) hr).trans hu
  · intro hc
    obtain ⟨u,hu,_,hlen,hr⟩ := jump_upper (o := o) h n
    rw [fold_height] at hr
    exact ⟨u,hlen.le.trans hc,(play_iff h u).mp hu,hr.ge⟩

private def traceObs (F : SimpleGraph V) (H : V → ℤ) (o : V) (w : List Bool) (b : ℕ) :=
  ∃ u : List (V × Bool), u.length ≤ b ∧
    (∀ j ≤ u.length, proper F (prefixHeight H u j)) ∧ word o u = w

private def reachObs (F : SimpleGraph V) (H : V → ℤ) (o : V) (N b : ℕ) :=
  ∃ u : List (V × Bool), u.length ≤ b ∧
    (∀ j ≤ u.length, proper F (prefixHeight H u j)) ∧
    (N : ℤ) ≤ ((u.take u.length).map (fun move =>
      if move.1 = o then (if move.2 then (1 : ℤ) else -1) else 0)).sum

private theorem reachObs_iff [Fintype V] {F : SimpleGraph V} {H : V → ℤ} (h : good F H)
    (o : V) (N b : ℕ) :
    reachObs F H o N b ↔ jumpCost F o H N ≤ b := by
  refine Iff.trans ?_ (reach_iff_cost h o N b)
  unfold reachObs
  refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold prefixHeight
  omega

private noncomputable def publicOff {N : ℕ} (u : List (Fin N × Bool)) (j : ℕ) (v : Fin N) : ℤ :=
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  ((u.take j).map (fun move => if move.1 = v then (if move.2 then (1 : ℤ) else -1) else 0)).sum

private theorem publicOff_eq {N : ℕ} (u : List (Fin N × Bool)) (j : ℕ) (v : Fin N) :
    publicOff u j v =
      ((u.take j).map (fun move => if move.1 = v then (if move.2 then (1 : ℤ) else -1) else 0)).sum := by
  unfold publicOff
  apply congrArg List.sum
  apply congrArg (fun f : Fin N × Bool → ℤ => (u.take j).map f)
  funext p
  by_cases hv : p.1 = v <;> cases hs : p.2 <;> simp [hv,hs]

private def publicLegal {N : ℕ} (F : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (u : List (Fin N × Bool)) :=
  ∀ j ≤ u.length, ∀ v z, F.Adj v z →
    (H v + 2 * publicOff u j v) % 3 ≠ (H z + 2 * publicOff u j z) % 3

private theorem publicLegal_eq {N : ℕ} (F : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (u : List (Fin N × Bool)) :
    publicLegal F H u ↔ ∀ j ≤ u.length, proper F (prefixHeight H u j) := by
  simp only [publicLegal, publicOff_eq, proper, prefixHeight]

private def publicTrace {N : ℕ} (F : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (o : Fin N) (w : List Bool) (b : ℕ) :=
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  ∃ u : List (Fin N × Bool), u.length ≤ b ∧ publicLegal F H u ∧
    (u.filter (fun p => p.1 == o)).map Prod.snd = w

private theorem publicTrace_eq {N : ℕ} (F : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (o : Fin N) (w : List Bool) (b : ℕ) :
    publicTrace F H o w b ↔ traceObs F H o w b := by
  unfold publicTrace traceObs
  simp only [publicLegal_eq, word]

private def publicReach {N : ℕ} (F : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (o : Fin N) (b : ℕ) :=
  ∃ u : List (Fin N × Bool), u.length ≤ b ∧ publicLegal F H u ∧
    (N : ℤ) ≤ publicOff u u.length o

private theorem publicReach_eq {N : ℕ} (F : SimpleGraph (Fin N)) (H : Fin N → ℤ)
    (o : Fin N) (b : ℕ) : publicReach F H o b ↔ reachObs F H o N b := by
  simp only [publicReach, reachObs, publicLegal_eq, publicOff_eq]

private noncomputable def publicBudget (m : ℕ) : ℕ :=
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  (Finset.range m).sum (fun i => if i = 0 then 0 else Nat.log2 i + 1)

private theorem publicBudget_eq (m : ℕ) : publicBudget m = queryBudget m := by
  unfold publicBudget queryBudget
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = 0 <;> simp [stageBudget,h]

private theorem graph_protocol (m N : ℕ) :
    ∃ (ask : Answers m → List Bool → Option (Probe m))
      (decode : Answers m → List Bool → Answers m),
    (∀ seed l D b, ask seed l = some (D,b) → b ≤ N*N) ∧
    ∀ (G : SimpleGraph (Fin N)) (H : Fin N → ℤ) (o : Fin N) (e : Fin m → Sym2 (Fin N)),
      (G.Connected ∧ good G H ∧ Function.Injective e ∧
        ∀ i, e i ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e i}).Connected) →
      let full : Answers m := fun D => publicTrace (eraseEdges G e D) H o
      let seed : Answers m := fun D w b => D.card ≤ 1 ∧ full D w b
      ∃ l : List Bool, ask seed l = none ∧
        (∀ j < l.length, ∃ D b, ask seed (l.take j) = some (D,b) ∧
          (l[j]? = some true ↔ publicReach (eraseEdges G e D) H o b)) ∧
        l.length ≤ publicBudget m ∧
        ∀ D w b, decode seed l D w b ↔ full D w b := by
  obtain ⟨ask,decode,hcap,h⟩ := profile_protocol m (Fin N) (N*N) (List.replicate N true)
  refine ⟨ask,decode,hcap,?_⟩
  intro G H o e hG
  obtain ⟨hc,hh,hi,he⟩ := hG
  let M := graphProfile G H o e hc hh hi he
  let full : Answers m := fun D => publicTrace (eraseEdges G e D) H o
  let seed : Answers m := fun D w b => D.card ≤ 1 ∧ full D w b
  have hf (D w b) : M.full D w b ↔ full D w b := by
    change remaining (lost G o ∘ e) (graphCharge G H o w) D ≤ 2*b ↔ _
    rw [← moveCost_erase (H := H) hc he D w, show full D w b ↔ _ from publicTrace_eq _ _ _ _ _]
    exact (trace_iff_cost (erase_good hh e D) o w b).symm
  have hr (D b) : M.cost D ≤ b ↔ publicReach (eraseEdges G e D) H o b := by
    change remaining (lost G o ∘ e) (graphWeight G H o) D ≤ b ↔ _
    rw [← jumpCost_erase hc hh he D, publicReach_eq]
    exact (reachObs_iff (erase_good hh e D) o N b).symm
  have hs : M.seed = seed := by
    funext D w b
    exact propext (and_congr Iff.rfl (hf D w b))
  obtain ⟨l,hstop,hask,hlen,hdec⟩ := h M
  rw [hs] at hstop hask hdec
  refine ⟨l,hstop,?_, (publicBudget_eq m).symm ▸ hlen,?_⟩
  · intro j hj
    obtain ⟨D,b,h₁,h₂⟩ := hask j hj
    exact ⟨D,b,h₁,h₂.trans (hr D b)⟩
  · intro D w b
    rw [hdec]
    exact hf D w b

end GraphProfile

end PEqualNP.Outside.L_pcx_652

theorem PEqualNP.Outside.L_pcx_652 : (
letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ m N : ℕ,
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
  let host := fun (G : SimpleGraph V) (H : V → ℤ) (e : X → Sym2 V) =>
    G.Connected ∧ (∀ v z, G.Adj v z → |H v - H z| = 1) ∧ Function.Injective e ∧
      ∀ i, e i ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e i}).Connected
  let Answers := Finset X → List Bool → ℕ → Prop
  ∃ (ask : Answers → List Bool → Option (Finset X × ℕ))
    (decode : Answers → List Bool → Answers),
    (∀ seed l D b, ask seed l = some (D,b) → b ≤ N*N) ∧
    ∀ (G : SimpleGraph V) (H : V → ℤ) (o : V) (e : X → Sym2 V), host G H e →
      let full := fun (D : Finset X) => trace (erase G e D) H o
      let seed : Answers := fun D w b => D.card ≤ 1 ∧ full D w b
      ∃ l : List Bool, ask seed l = none ∧
        (∀ j < l.length, ∃ (D : Finset X) (b : ℕ), ask seed (l.take j) = some (D,b) ∧
           (l[j]? = some true ↔ reach (erase G e D) H o b)) ∧
        l.length ≤ (Finset.range m).sum (fun i => if i = 0 then 0 else Nat.log2 i + 1) ∧
        ∀ D w b, decode seed l D w b ↔ full D w b
) := by
  dsimp only
  intro m N
  exact PEqualNP.Outside.L_pcx_652.graph_protocol m N
