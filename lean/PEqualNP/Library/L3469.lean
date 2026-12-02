import Mathlib
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.MetaComplexityLgpMono

/-!
# L-lib-3469: the approximation principle for AND/OR circuits

A list of approximators is carried along the gate list in step with `Circuit.wires`: input wire
`i` gets `inp i`, an AND gate reading no wire gets `tt`, an OR gate reading no wire gets `ff`, a
gate reading one wire copies that wire's approximator, a gate reading two wires gets `andA` or
`orA` of their approximators; a read at or past the current length gets `ff`. The invariant is
one set `U ⊆ P` of size at most `k * ep` holding every "true wire, approximator reads 0" test of
every wire so far (and `V ⊆ Q` for the other direction): each gate adds only its own error set.
-/

namespace PEqualNP.Library.Floor3469

open PEqualNP.CircuitLowerBounds

/-- One step of `Circuit.wires`. -/
def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- `true` on the AND operation. -/
def isAnd : GateOp → Bool
  | GateOp.and => true
  | _ => false

/-- The approximator of a gate, given the approximators of the wires so far. -/
def gA {D : Type} (tt ff : D) (andA orA : D → D → D) (A : List D) (g : Gate) : D :=
  match g.inputs with
  | [] => if isAnd g.op then tt else ff
  | [i] => A.getD i ff
  | [i, j] => if isAnd g.op then andA (A.getD i ff) (A.getD j ff) else orA (A.getD i ff) (A.getD j ff)
  | _ :: _ :: _ :: _ => ff

/-- One step of the approximator list. -/
def stepA {D : Type} (tt ff : D) (andA orA : D → D → D) (A : List D) (g : Gate) : List D :=
  A ++ [gA tt ff andA orA A g]

theorem getD_snoc' {α : Type} (l : List α) (b d : α) (j : ℕ) :
    (l ++ [b]).getD j d = if j < l.length then l.getD j d else if j = l.length then b else d := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem getD_good {D : Type} (A : List D) (ff : D) (Good : D → Prop) (hA : ∀ x ∈ A, Good x)
    (hff : Good ff) (i : ℕ) : Good (A.getD i ff) := by
  by_cases h : i < A.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hA _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hff

theorem gA_good {D : Type} (tt ff : D) (andA orA : D → D → D) (Good : D → Prop) (A : List D)
    (g : Gate) (htt : Good tt) (hff : Good ff)
    (hG : ∀ a b, Good a → Good b → Good (andA a b) ∧ Good (orA a b))
    (gd : ∀ i, Good (A.getD i ff)) : Good (gA tt ff andA orA A g) := by
  unfold gA
  split
  · split
    · exact htt
    · exact hff
  · exact gd _
  · split
    · exact (hG _ _ (gd _) (gd _)).1
    · exact (hG _ _ (gd _) (gd _)).2
  · exact hff

/-- The invariant after `k` gates. -/
def Inv {D σ τ : Type} (P : Finset σ) (Q : Finset τ) (vp : D → σ → Bool) (vq : D → τ → Bool)
    (Good : D → Prop) (ff : D) (ep eq k : ℕ) (A : List D) (W : σ → List Bool)
    (W' : τ → List Bool) : Prop :=
  (∀ s ∈ P, (W s).length = A.length) ∧ (∀ t ∈ Q, (W' t).length = A.length) ∧
  (∀ d ∈ A, Good d) ∧
  (∃ U : Finset σ, U.card ≤ k * ep ∧
    ∀ s ∈ P, ∀ i, (W s).getD i false = true → vp (A.getD i ff) s = false → s ∈ U) ∧
  (∃ V : Finset τ, V.card ≤ k * eq ∧
    ∀ t ∈ Q, ∀ i, (W' t).getD i false = false → vq (A.getD i ff) t = true → t ∈ V)

theorem step_inv {D σ τ : Type} (P : Finset σ) (Q : Finset τ) (vp : D → σ → Bool)
    (vq : D → τ → Bool) (Good : D → Prop) (tt ff : D) (andA orA : D → D → D) (ep eq : ℕ)
    (htt : Good tt) (hff : Good ff)
    (hG : ∀ a b, Good a → Good b → Good (andA a b) ∧ Good (orA a b))
    (hPt : ∀ s ∈ P, vp tt s = true) (hPf : ∀ s ∈ P, vp ff s = false)
    (hQt : ∀ t ∈ Q, vq tt t = true) (hQf : ∀ t ∈ Q, vq ff t = false)
    (hE : ∀ a b, Good a → Good b →
      (P.filter (fun s => (vp a s && vp b s) = true ∧ vp (andA a b) s = false)).card ≤ ep ∧
      (P.filter (fun s => (vp a s || vp b s) = true ∧ vp (orA a b) s = false)).card ≤ ep ∧
      (Q.filter (fun t => vq (andA a b) t = true ∧ (vq a t && vq b t) = false)).card ≤ eq ∧
      (Q.filter (fun t => vq (orA a b) t = true ∧ (vq a t || vq b t) = false)).card ≤ eq)
    (g : Gate) (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (k : ℕ) (A : List D) (W : σ → List Bool) (W' : τ → List Bool)
    (h : Inv P Q vp vq Good ff ep eq k A W W') :
    Inv P Q vp vq Good ff ep eq (k + 1) (stepA tt ff andA orA A g) (fun s => stepW (W s) g)
      (fun t => stepW (W' t) g) := by
  classical
  obtain ⟨hlP, hlQ, hgd, ⟨U, hUc, hU⟩, ⟨V, hVc, hV⟩⟩ := h
  have gd : ∀ i, Good (A.getD i ff) := fun i => getD_good A ff Good hgd hff i
  have keyP : ∃ E : Finset σ, E.card ≤ ep ∧ ∀ s ∈ P,
      g.op.eval (g.inputs.map fun i => (W s).getD i false) = true →
      vp (gA tt ff andA orA A g) s = false → s ∈ U ∪ E := by
    obtain ⟨hop, hlen⟩ := hg
    obtain ⟨op, inputs⟩ := g
    simp only at hop hlen ⊢
    rcases inputs with _ | ⟨i, _ | ⟨j, _ | ⟨l, rest⟩⟩⟩
    · refine ⟨∅, by simp, ?_⟩
      intro s hs hev hv
      rcases hop with rfl | rfl
      · simp [gA, isAnd, hPt s hs] at hv
      · simp [GateOp.eval] at hev
    · refine ⟨∅, by simp, ?_⟩
      intro s hs hev hv
      have hw : (W s).getD i false = true := by
        rcases hop with rfl | rfl <;> simpa [GateOp.eval] using hev
      exact Finset.mem_union_left _ (hU s hs i hw (by simpa [gA] using hv))
    · rcases hop with rfl | rfl
      · refine ⟨P.filter (fun s => (vp (A.getD i ff) s && vp (A.getD j ff) s) = true ∧
          vp (andA (A.getD i ff) (A.getD j ff)) s = false), (hE _ _ (gd i) (gd j)).1, ?_⟩
        intro s hs hev hv
        simp [GateOp.eval] at hev
        simp [gA, isAnd] at hv
        by_cases ha : vp (A.getD i ff) s = true
        · by_cases hb : vp (A.getD j ff) s = true
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, by rw [ha, hb]; rfl, hv⟩)
          · exact Finset.mem_union_left _ (hU s hs j hev.2 (by simpa using hb))
        · exact Finset.mem_union_left _ (hU s hs i hev.1 (by simpa using ha))
      · refine ⟨P.filter (fun s => (vp (A.getD i ff) s || vp (A.getD j ff) s) = true ∧
          vp (orA (A.getD i ff) (A.getD j ff)) s = false), (hE _ _ (gd i) (gd j)).2.1, ?_⟩
        intro s hs hev hv
        simp [GateOp.eval] at hev
        simp [gA, isAnd] at hv
        by_cases hab : (vp (A.getD i ff) s || vp (A.getD j ff) s) = true
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, hab, hv⟩)
        · simp at hab
          rcases hev with hw | hw
          · exact Finset.mem_union_left _ (hU s hs i hw hab.1)
          · exact Finset.mem_union_left _ (hU s hs j hw hab.2)
    · simp at hlen
  have keyQ : ∃ F : Finset τ, F.card ≤ eq ∧ ∀ t ∈ Q,
      g.op.eval (g.inputs.map fun i => (W' t).getD i false) = false →
      vq (gA tt ff andA orA A g) t = true → t ∈ V ∪ F := by
    obtain ⟨hop, hlen⟩ := hg
    obtain ⟨op, inputs⟩ := g
    simp only at hop hlen ⊢
    rcases inputs with _ | ⟨i, _ | ⟨j, _ | ⟨l, rest⟩⟩⟩
    · refine ⟨∅, by simp, ?_⟩
      intro t ht hev hv
      rcases hop with rfl | rfl
      · simp [GateOp.eval] at hev
      · simp [gA, isAnd, hQf t ht] at hv
    · refine ⟨∅, by simp, ?_⟩
      intro t ht hev hv
      have hw : (W' t).getD i false = false := by
        rcases hop with rfl | rfl <;> simpa [GateOp.eval] using hev
      exact Finset.mem_union_left _ (hV t ht i hw (by simpa [gA] using hv))
    · rcases hop with rfl | rfl
      · refine ⟨Q.filter (fun t => vq (andA (A.getD i ff) (A.getD j ff)) t = true ∧
          (vq (A.getD i ff) t && vq (A.getD j ff) t) = false), (hE _ _ (gd i) (gd j)).2.2.1, ?_⟩
        intro t ht hev hv
        simp [gA, isAnd] at hv
        by_cases hab : (vq (A.getD i ff) t && vq (A.getD j ff) t) = false
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, hv, hab⟩)
        · simp at hab
          by_cases hwi : (W' t).getD i false = false
          · exact Finset.mem_union_left _ (hV t ht i hwi hab.1)
          · have hwj : (W' t).getD j false = false := by
              simp [GateOp.eval] at hev
              simp at hwi
              simpa [hwi] using hev
            exact Finset.mem_union_left _ (hV t ht j hwj hab.2)
      · refine ⟨Q.filter (fun t => vq (orA (A.getD i ff) (A.getD j ff)) t = true ∧
          (vq (A.getD i ff) t || vq (A.getD j ff) t) = false), (hE _ _ (gd i) (gd j)).2.2.2, ?_⟩
        intro t ht hev hv
        simp [gA, isAnd] at hv
        simp [GateOp.eval] at hev
        by_cases hab : (vq (A.getD i ff) t || vq (A.getD j ff) t) = false
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht, hv, hab⟩)
        · cases ha : vq (A.getD i ff) t
          · cases hb : vq (A.getD j ff) t
            · rw [ha, hb] at hab
              exact absurd rfl hab
            · exact Finset.mem_union_left _ (hV t ht j hev.2 hb)
          · exact Finset.mem_union_left _ (hV t ht i hev.1 ha)
    · simp at hlen
  obtain ⟨E, hEc, hEm⟩ := keyP
  obtain ⟨F, hFc, hFm⟩ := keyQ
  refine ⟨?_, ?_, ?_, ⟨U ∪ E, ?_, ?_⟩, ⟨V ∪ F, ?_, ?_⟩⟩
  · intro s hs
    simp [stepW, stepA, hlP s hs]
  · intro t ht
    simp [stepW, stepA, hlQ t ht]
  · intro d hd
    simp only [stepA, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hgd d hd
    · exact gA_good tt ff andA orA Good A g htt hff hG gd
  · calc (U ∪ E).card ≤ U.card + E.card := Finset.card_union_le _ _
      _ ≤ k * ep + ep := by omega
      _ = (k + 1) * ep := by ring
  · intro s hs i hw hv
    simp only [stepW, stepA] at hw hv
    rw [getD_snoc'] at hw hv
    rw [hlP s hs] at hw
    split_ifs at hw hv with h1 h2
    · exact Finset.mem_union_left _ (hU s hs i hw hv)
    · exact hEm s hs hw hv
  · calc (V ∪ F).card ≤ V.card + F.card := Finset.card_union_le _ _
      _ ≤ k * eq + eq := by omega
      _ = (k + 1) * eq := by ring
  · intro t ht i hw hv
    simp only [stepW, stepA] at hw hv
    rw [getD_snoc'] at hw hv
    rw [hlQ t ht] at hw
    split_ifs at hw hv with h1 h2
    · exact Finset.mem_union_left _ (hV t ht i hw hv)
    · exact hFm t ht hw hv
    · rw [hQf t ht] at hv
      cases hv

theorem fold_inv {D σ τ : Type} (P : Finset σ) (Q : Finset τ) (vp : D → σ → Bool)
    (vq : D → τ → Bool) (Good : D → Prop) (tt ff : D) (andA orA : D → D → D) (ep eq : ℕ)
    (htt : Good tt) (hff : Good ff)
    (hG : ∀ a b, Good a → Good b → Good (andA a b) ∧ Good (orA a b))
    (hPt : ∀ s ∈ P, vp tt s = true) (hPf : ∀ s ∈ P, vp ff s = false)
    (hQt : ∀ t ∈ Q, vq tt t = true) (hQf : ∀ t ∈ Q, vq ff t = false)
    (hE : ∀ a b, Good a → Good b →
      (P.filter (fun s => (vp a s && vp b s) = true ∧ vp (andA a b) s = false)).card ≤ ep ∧
      (P.filter (fun s => (vp a s || vp b s) = true ∧ vp (orA a b) s = false)).card ≤ ep ∧
      (Q.filter (fun t => vq (andA a b) t = true ∧ (vq a t && vq b t) = false)).card ≤ eq ∧
      (Q.filter (fun t => vq (orA a b) t = true ∧ (vq a t || vq b t) = false)).card ≤ eq) :
    ∀ (gs : List Gate) (k : ℕ) (A : List D) (W : σ → List Bool) (W' : τ → List Bool),
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
      Inv P Q vp vq Good ff ep eq k A W W' →
      Inv P Q vp vq Good ff ep eq (k + gs.length) (gs.foldl (stepA tt ff andA orA) A)
        (fun s => gs.foldl stepW (W s)) (fun t => gs.foldl stepW (W' t))
  | [], k, A, W, W', _, h => h
  | g :: gs, k, A, W, W', hm, h => by
      have h1 := step_inv P Q vp vq Good tt ff andA orA ep eq htt hff hG hPt hPf hQt hQf hE g
        (hm g (List.mem_cons_self ..)) k A W W' h
      have h2 := fold_inv P Q vp vq Good tt ff andA orA ep eq htt hff hG hPt hPf hQt hQf hE gs
        (k + 1) _ _ _ (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) h1
      rw [show k + (g :: gs).length = k + 1 + gs.length by simp; ring]
      exact h2

end PEqualNP.Library.Floor3469

open PEqualNP.Library.Floor3469 in
theorem PEqualNP.Library.L3469 :
∀ {D σ τ : Type} (C : PEqualNP.CircuitLowerBounds.Circuit) (N : ℕ) (P : Finset σ) (Q : Finset τ)
  (xp : σ → List Bool) (xq : τ → List Bool) (vp : D → σ → Bool) (vq : D → τ → Bool) (Good : D → Prop)
  (inp : ℕ → D) (tt ff : D) (andA orA : D → D → D) (ep eq : ℕ),
  PEqualNP.MetaComplexity.Monotone2 C →
  Good tt → Good ff → (∀ i < N, Good (inp i)) →
  (∀ a b, Good a → Good b → Good (andA a b) ∧ Good (orA a b)) →
  (∀ s ∈ P, (xp s).length = N ∧ vp tt s = true ∧ vp ff s = false ∧ ∀ i < N, vp (inp i) s = (xp s).getD i false) →
  (∀ t ∈ Q, (xq t).length = N ∧ vq tt t = true ∧ vq ff t = false ∧ ∀ i < N, vq (inp i) t = (xq t).getD i false) →
  (∀ a b, Good a → Good b →
    (P.filter (fun s => (vp a s && vp b s) = true ∧ vp (andA a b) s = false)).card ≤ ep ∧
    (P.filter (fun s => (vp a s || vp b s) = true ∧ vp (orA a b) s = false)).card ≤ ep ∧
    (Q.filter (fun t => vq (andA a b) t = true ∧ (vq a t && vq b t) = false)).card ≤ eq ∧
    (Q.filter (fun t => vq (orA a b) t = true ∧ (vq a t || vq b t) = false)).card ≤ eq) →
  ∃ d, Good d ∧
    (P.filter (fun s => C.eval (xp s) = true ∧ vp d s = false)).card ≤ C.size * ep ∧
    (Q.filter (fun t => vq d t = true ∧ C.eval (xq t) = false)).card ≤ C.size * eq := by
  intro D σ τ C N P Q xp xq vp vq Good inp tt ff andA orA ep eq hM htt hff hinp hG hP hQ hE
  have hm : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have := hM g hg
    simpa using this
  have hA0 : ((List.range N).map inp).length = N := by simp
  have h0 : Inv P Q vp vq Good ff ep eq 0 ((List.range N).map inp) xp xq := by
    refine ⟨fun s hs => by rw [hA0]; exact (hP s hs).1,
      fun t ht => by rw [hA0]; exact (hQ t ht).1, ?_, ⟨∅, by simp, ?_⟩, ⟨∅, by simp, ?_⟩⟩
    · intro d hd
      simp only [List.mem_map, List.mem_range] at hd
      obtain ⟨i, hi, rfl⟩ := hd
      exact hinp i hi
    · intro s hs i hw hv
      exfalso
      by_cases hi : i < N
      · have hgi : ((List.range N).map inp).getD i ff = inp i := by
          rw [List.getD_eq_getElem _ _ (by rw [hA0]; exact hi)]
          simp
        rw [hgi, (hP s hs).2.2.2 i hi, hw] at hv
        cases hv
      · rw [List.getD_eq_default _ _ (by rw [(hP s hs).1]; omega)] at hw
        cases hw
    · intro t ht i hw hv
      exfalso
      by_cases hi : i < N
      · have hgi : ((List.range N).map inp).getD i ff = inp i := by
          rw [List.getD_eq_getElem _ _ (by rw [hA0]; exact hi)]
          simp
        rw [hgi, (hQ t ht).2.2.2 i hi, hw] at hv
        cases hv
      · rw [List.getD_eq_default _ _ (by rw [hA0]; omega), (hQ t ht).2.2.1] at hv
        cases hv
  have h1 := fold_inv P Q vp vq Good tt ff andA orA ep eq htt hff hG
    (fun s hs => (hP s hs).2.1) (fun s hs => (hP s hs).2.2.1)
    (fun t ht => (hQ t ht).2.1) (fun t ht => (hQ t ht).2.2.1) hE C.gates 0 _ xp xq hm h0
  obtain ⟨-, -, hgd, ⟨U, hUc, hU⟩, ⟨V, hVc, hV⟩⟩ := h1
  refine ⟨(C.gates.foldl (stepA tt ff andA orA) ((List.range N).map inp)).getD C.output ff,
    getD_good _ ff Good hgd hff _, ?_, ?_⟩
  · calc _ ≤ U.card := Finset.card_le_card (fun s hs => by
          rw [Finset.mem_filter] at hs
          exact hU s hs.1 C.output hs.2.1 hs.2.2)
      _ ≤ C.size * ep := by simpa [PEqualNP.CircuitLowerBounds.Circuit.size] using hUc
  · calc _ ≤ V.card := Finset.card_le_card (fun t ht => by
          rw [Finset.mem_filter] at ht
          exact hV t ht.1 C.output ht.2.2 ht.2.1)
      _ ≤ C.size * eq := by simpa [PEqualNP.CircuitLowerBounds.Circuit.size] using hVc
