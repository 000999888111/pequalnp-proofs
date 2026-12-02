import PEqualNP.Defs.MetaComplexityLgpMono
import Mathlib

/-!
# L-lib-3442: one NOT fewer

A circuit of AND, OR and NOT gates of fan-in at most two with `t + 1` NOT gates is cut at its
earliest NOT gate `N`. `B` is the value `N` reads; the gates before `N` compute it without NOT.
Replacing `N` by a constant and appending one gate reading the old output and `B` gives circuits
for `f AND B` and `f OR B` with `t` NOT gates and one more gate.
-/

namespace PEqualNP.Library.OneNotFewer3442

open PEqualNP.CircuitLowerBounds

/-- One step of the wire fold. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem len_step (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem len_fold : ∀ (gs : List Gate) (w : List Bool),
    (gs.foldl step w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
      rw [List.foldl_cons, len_fold gs (step w g), len_step, List.length_cons]
      omega

/-- A wire that exists already, or lies past the end of the final list, is not changed. -/
theorem keep : ∀ (gs : List Gate) (w : List Bool) (a : ℕ),
    (a < w.length ∨ w.length + gs.length ≤ a) →
    (gs.foldl step w).getD a false = w.getD a false
  | [], _, _, _ => rfl
  | g :: gs, w, a, h => by
      have hl := len_step w g
      simp only [List.length_cons] at h
      rw [List.foldl_cons, keep gs (step w g) a (by omega)]
      unfold step
      rcases h with h | h
      · rw [List.getD_append _ _ _ _ h]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

/-- Cutting a list at the earliest element satisfying `p`. -/
theorem split {α : Type} (p : α → Bool) : ∀ (gs : List α) (t : ℕ),
    (gs.filter p).length = t + 1 →
    ∃ (pre : List α) (N : α) (post : List α), gs = pre ++ N :: post ∧ p N = true ∧
      (∀ g ∈ pre, p g = false) ∧ (post.filter p).length = t
  | [], t, h => by simp at h
  | g :: gs, t, h => by
      by_cases hg : p g = true
      · refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
        simpa [List.filter_cons, hg] using h
      · have hg' : p g = false := by simpa using hg
        have h' : (gs.filter p).length = t + 1 := by simpa [List.filter_cons, hg'] using h
        obtain ⟨pre, N, post, rfl, hN, hpre, hpost⟩ := split p gs t h'
        refine ⟨g :: pre, N, post, rfl, hN, ?_, hpost⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hg'
        · exact hpre a ha

theorem count {α : Type} (p : α → Bool) (pre post : List α) (N' g : α)
    (hpre : ∀ g ∈ pre, p g = false) (hN' : p N' = false) (hg : p g = false) :
    (((pre ++ N' :: post) ++ [g]).filter p).length = (post.filter p).length := by
  have h0 : pre.filter p = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by simp [hpre a ha])
  simp [List.filter_append, List.filter_cons, hN', hg, h0]

theorem op_not (o : GateOp)
    (h : o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hp : decide (o.eval [true] = false) = true) : o = GateOp.not := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl
  · simp [GateOp.eval] at hp
  · simp [GateOp.eval] at hp
  · rfl

theorem op_mono (o : GateOp)
    (h : o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hp : decide (o.eval [true] = false) = false) : o ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · simp [GateOp.eval] at hp

/-- The wire to read for the value the gate `N` reads when there are `m` wires: its first input
if that wire exists, otherwise the index `big` (meant to be past the end of every wire list). -/
def aIdx (N : Gate) (m big : ℕ) : ℕ :=
  match N.inputs with
  | [] => big
  | i :: _ => if i < m then i else big

theorem aIdx_cases (N : Gate) (m big : ℕ) : aIdx N m big < m ∨ aIdx N m big = big := by
  unfold aIdx
  split
  · exact Or.inr rfl
  · split_ifs with h
    · exact Or.inl h
    · exact Or.inr rfl

theorem not_val (N : Gate) (hop : N.op = GateOp.not) (m big : ℕ) (w : List Bool)
    (hw : w.length = m) (hb : m ≤ big) :
    N.op.eval (N.inputs.map fun i => w.getD i false) = !(w.getD (aIdx N m big) false) := by
  obtain ⟨op, inputs⟩ := N
  simp only at hop
  subst hop
  cases inputs with
  | nil =>
      show (!(([] : List Bool).headD false)) = !(w.getD big false)
      rw [List.getD_eq_default _ _ (by omega)]
      rfl
  | cons i l =>
      show (!(w.getD i false)) = !(w.getD (if i < m then i else big) false)
      split_ifs with h
      · rfl
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

/-- A circuit whose last gate reads two wires and is the output. -/
theorem eval_app (gs : List Gate) (o : GateOp) (out a : ℕ) (x : List Bool) (k : ℕ)
    (hk : k = x.length + gs.length) :
    (Circuit.mk (gs ++ [⟨o, [out, a]⟩]) k).eval x
      = o.eval [(gs.foldl step x).getD out false, (gs.foldl step x).getD a false] := by
  have hl := len_fold gs x
  show ((gs ++ [(⟨o, [out, a]⟩ : Gate)]).foldl step x).getD k false = _
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  show (gs.foldl step x ++ [o.eval ([out, a].map fun i => (gs.foldl step x).getD i false)]).getD
    k false = _
  rw [hk, ← hl, List.getD_append_right _ _ _ _ (le_refl _)]
  simp

theorem core (n : ℕ) (pre post : List Gate) (N N' : Gate) (out : ℕ) (o : GateOp)
    (x : Fin n → Bool) (a : ℕ)
    (ha : a < n + pre.length ∨ n + pre.length + (post.length + 1) ≤ a) :
    (Circuit.mk ((pre ++ N' :: post) ++ [⟨o, [out, a]⟩]) (n + (pre ++ N :: post).length)).eval
        (List.ofFn x)
      = o.eval [(post.foldl step (step (pre.foldl step (List.ofFn x)) N')).getD out false,
          (pre.foldl step (List.ofFn x)).getD a false] := by
  have hl := len_fold pre (List.ofFn x)
  rw [List.length_ofFn] at hl
  rw [eval_app _ _ _ _ _ _ (by simp)]
  rw [List.foldl_append, List.foldl_cons]
  have hk : (post.foldl step (step (pre.foldl step (List.ofFn x)) N')).getD a false
      = (pre.foldl step (List.ofFn x)).getD a false := by
    rw [← List.foldl_cons]
    exact keep (N' :: post) _ a (by rw [hl, List.length_cons]; exact ha)
  rw [hk]

theorem main (n s t : ℕ) (f : (Fin n → Bool) → Bool) (C : Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hs : C.size ≤ s)
    (hcnt : (C.gates.filter (fun g => g.op.eval [true] = false)).length = t + 1)
    (hf : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ B : (Fin n → Bool) → Bool,
      (∃ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ s ∧
        ∀ x : Fin n → Bool, D.eval (List.ofFn x) = B x) ∧
      (∃ D : Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧
        (D.gates.filter (fun g => g.op.eval [true] = false)).length ≤ t ∧
        D.size ≤ s + 1 ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (f x && B x)) ∧
      (∃ D : Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧
        (D.gates.filter (fun g => g.op.eval [true] = false)).length ≤ t ∧
        D.size ≤ s + 1 ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (f x || B x)) := by
  obtain ⟨gates, out⟩ := C
  obtain ⟨pre, N, post, hsplit, hN, hpre, hpost⟩ :=
    split (fun g : Gate => decide (g.op.eval [true] = false)) gates t hcnt
  subst hsplit
  have hs' : (pre ++ N :: post).length ≤ s := hs
  have hfan' : ∀ g ∈ pre ++ N :: post,
      g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := hfan
  have hNop : N.op = GateOp.not := op_not N.op (hfan' N (by simp)).1 hN
  have hlen : (pre ++ N :: post).length = pre.length + (post.length + 1) := by simp
  -- the wire carrying the value `N` reads
  have hbig : n + pre.length ≤ n + (pre ++ N :: post).length + 1 := by omega
  have hw0 : ∀ x : Fin n → Bool, (pre.foldl step (List.ofFn x)).length = n + pre.length := by
    intro x
    rw [len_fold, List.length_ofFn]
  have hNval : ∀ x : Fin n → Bool,
      N.op.eval (N.inputs.map fun i => (pre.foldl step (List.ofFn x)).getD i false)
        = !((pre.foldl step (List.ofFn x)).getD
            (aIdx N (n + pre.length) (n + (pre ++ N :: post).length + 1)) false) :=
    fun x => not_val N hNop _ _ _ (hw0 x) hbig
  have ha : aIdx N (n + pre.length) (n + (pre ++ N :: post).length + 1) < n + pre.length ∨
      n + pre.length + (post.length + 1)
        ≤ aIdx N (n + pre.length) (n + (pre ++ N :: post).length + 1) := by
    rcases aIdx_cases N (n + pre.length) (n + (pre ++ N :: post).length + 1) with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; omega)
  generalize aIdx N (n + pre.length) (n + (pre ++ N :: post).length + 1) = a at hNval ha
  have hC : ∀ x : Fin n → Bool,
      (post.foldl step (step (pre.foldl step (List.ofFn x)) N)).getD out false = f x := by
    intro x
    rw [← List.foldl_cons, ← List.foldl_append]
    exact hf x
  have hfanD : ∀ (N' g : Gate),
      (N'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ N'.inputs.length ≤ 2) →
      (g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∀ k : ℕ, PEqualNP.MetaComplexity.FanInTwo (Circuit.mk ((pre ++ N' :: post) ++ [g]) k) := by
    intro N' g h1 h2 k g0 hg0
    have hg0' : g0 ∈ (pre ++ N' :: post) ++ [g] := hg0
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hg0'
    rcases hg0' with (h | h | h) | h
    · exact hfan' g0 (by simp [h])
    · rw [h]; exact h1
    · exact hfan' g0 (by simp [h])
    · rw [h]; exact h2
  refine ⟨fun x => (pre.foldl step (List.ofFn x)).getD a false, ?_, ?_, ?_⟩
  · refine ⟨⟨pre, a⟩, ?_, ?_, fun x => rfl⟩
    · intro g hg
      have hg' : g ∈ pre := hg
      have := hfan' g (by simp [hg'])
      exact ⟨op_mono g.op this.1 (hpre g hg'), this.2⟩
    · show pre.length ≤ s
      omega
  · refine ⟨⟨(pre ++ ⟨GateOp.or, []⟩ :: post) ++ [⟨GateOp.and, [out, a]⟩],
      n + (pre ++ N :: post).length⟩, ?_, ?_, ?_, ?_⟩
    · exact hfanD _ _ ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ _
    · have := count (fun g : Gate => decide (g.op.eval [true] = false)) pre post
        ⟨GateOp.or, []⟩ ⟨GateOp.and, [out, a]⟩ hpre (by simp [GateOp.eval])
        (by simp [GateOp.eval])
      exact le_of_eq (this.trans hpost)
    · show ((pre ++ (⟨GateOp.or, []⟩ : Gate) :: post) ++ [(⟨GateOp.and, [out, a]⟩ : Gate)]).length ≤ s + 1
      simp only [List.length_append, List.length_cons, List.length_nil] at hs' ⊢
      omega
    · intro x
      rw [core n pre post N _ out _ x a ha]
      show _ = (f x && (pre.foldl step (List.ofFn x)).getD a false)
      cases hB : (pre.foldl step (List.ofFn x)).getD a false
      · simp [GateOp.eval]
      · have hstep : step (pre.foldl step (List.ofFn x)) ⟨GateOp.or, []⟩
            = step (pre.foldl step (List.ofFn x)) N := by
          show pre.foldl step (List.ofFn x) ++ [GateOp.or.eval []]
            = pre.foldl step (List.ofFn x) ++ [N.op.eval
                (N.inputs.map fun i => (pre.foldl step (List.ofFn x)).getD i false)]
          rw [hNval x, hB]
          rfl
        rw [hstep, hC x]
        simp [GateOp.eval]
  · refine ⟨⟨(pre ++ ⟨GateOp.and, []⟩ :: post) ++ [⟨GateOp.or, [out, a]⟩],
      n + (pre ++ N :: post).length⟩, ?_, ?_, ?_, ?_⟩
    · exact hfanD _ _ ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ _
    · have := count (fun g : Gate => decide (g.op.eval [true] = false)) pre post
        ⟨GateOp.and, []⟩ ⟨GateOp.or, [out, a]⟩ hpre (by simp [GateOp.eval])
        (by simp [GateOp.eval])
      exact le_of_eq (this.trans hpost)
    · show ((pre ++ (⟨GateOp.and, []⟩ : Gate) :: post) ++ [(⟨GateOp.or, [out, a]⟩ : Gate)]).length ≤ s + 1
      simp only [List.length_append, List.length_cons, List.length_nil] at hs' ⊢
      omega
    · intro x
      rw [core n pre post N _ out _ x a ha]
      show _ = (f x || (pre.foldl step (List.ofFn x)).getD a false)
      cases hB : (pre.foldl step (List.ofFn x)).getD a false
      · have hstep : step (pre.foldl step (List.ofFn x)) ⟨GateOp.and, []⟩
            = step (pre.foldl step (List.ofFn x)) N := by
          show pre.foldl step (List.ofFn x) ++ [GateOp.and.eval []]
            = pre.foldl step (List.ofFn x) ++ [N.op.eval
                (N.inputs.map fun i => (pre.foldl step (List.ofFn x)).getD i false)]
          rw [hNval x, hB]
          rfl
        rw [hstep, hC x]
        simp [GateOp.eval]
      · simp [GateOp.eval]

end PEqualNP.Library.OneNotFewer3442

theorem PEqualNP.Library.L3442 : ∀ (n s t : ℕ) (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s → (C.gates.filter (fun g => g.op.eval [true] = false)).length = t + 1 →
  (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
  ∃ B : (Fin n → Bool) → Bool,
    (∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ s ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) = B x) ∧
    (∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ (D.gates.filter (fun g => g.op.eval [true] = false)).length ≤ t ∧
      D.size ≤ s + 1 ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (f x && B x)) ∧
    (∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ (D.gates.filter (fun g => g.op.eval [true] = false)).length ≤ t ∧
      D.size ≤ s + 1 ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (f x || B x)) :=
  PEqualNP.Library.OneNotFewer3442.main
