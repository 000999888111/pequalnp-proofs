import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_53204_aux

-- copied from CoverCircuitList
/-!
# The cover circuit, explicit, from an edge list and a cover list

For a graph given as a list of edges `(u, v)` and a vertex cover given as a list, an explicit
circuit for the edge function `q(x) = OR over listed edges (u, v) of (x u AND x v)`.

ASSIGNMENT RULE. Each edge is assigned to the FIRST entry of the cover list that is one of its
ends. Edges with no end in the cover list are assigned to nobody (and dropped). The pass runs over
the cover list keeping the edges not yet assigned: at entry `c`, the remaining edges with an end
`c` are assigned to `c`, and the other end of each, in edge-list order, is a neighbour of `c`.

GATE ORDER (one pass). For each cover entry `c` with at least one assigned edge, in cover-list
order: an OR chain over its neighbour inputs (one gate fewer than neighbours), then one AND gate
reading input `c` and the end of that chain. A cover entry with no assigned edge (for example a
repeated entry) emits no gate. Then an OR chain over the AND gates. The output is the end of the
last chain. With no edge assigned at all there are no gates and the output is wire `n`, which does
not exist and reads `false`.

WIRES. A block that starts when `s` gates exist has its gates at wires `n + s`, `n + s + 1`, and
so on; with `d` neighbours its AND gate is at wire `n + s + d - 1`. The final chain starts at wire
`n + (number of block gates)`.
-/

namespace CCL

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- `c` is an end of the edge `e`. -/
def isEnd (c : ℕ) (e : ℕ × ℕ) : Bool := e.1 == c || e.2 == c

/-- The end of `e` other than `c` (the first end if `c` is not the first end). -/
def other (c : ℕ) (e : ℕ × ℕ) : ℕ := if e.1 = c then e.2 else e.1

/-- Each cover entry, in order, with the list of its assigned neighbours: one pass over the
cover list carrying the edges not yet assigned. -/
def assign (edges : List (ℕ × ℕ)) (cover : List ℕ) : List (ℕ × List ℕ) :=
  (cover.foldl
    (fun st c => (st.1.filter (fun e => !isEnd c e),
      st.2 ++ [(c, (st.1.filter (isEnd c)).map (other c))]))
    (edges, [])).2

/-- The cover entries with at least one assigned neighbour. -/
def blocks (edges : List (ℕ × ℕ)) (cover : List ℕ) : List (ℕ × List ℕ) :=
  (assign edges cover).filter (fun b => decide (0 < b.2.length))

/-- An OR chain whose first gate is at wire `start`: gate `j` reads the previous gate (for
`j = 0`, the wire `first`) and the wire `rest[j]`. One gate per entry of `rest`. -/
def orChain (start first : ℕ) (rest : List ℕ) : List Gate :=
  rest.foldl
    (fun gs v => gs ++ [⟨GateOp.or, [if gs.length = 0 then first else start + gs.length - 1, v]⟩])
    []

/-- The wire at the end of `orChain start first rest`. -/
def chainOut (start first : ℕ) (rest : List ℕ) : ℕ :=
  if rest.length = 0 then first else start + rest.length - 1

/-- The gates of one block `(c, N)` starting at wire `start`: the OR chain over `N`, then the
AND of input `c` with the end of that chain. -/
def blockGates (start : ℕ) (b : ℕ × List ℕ) : List Gate :=
  orChain start (b.2.headD 0) b.2.tail ++
    [⟨GateOp.and, [b.1, chainOut start (b.2.headD 0) b.2.tail]⟩]

/-- All block gates, and the list of the wires of the AND gates. -/
def blockPass (n : ℕ) (bs : List (ℕ × List ℕ)) : List Gate × List ℕ :=
  bs.foldl
    (fun st b => (st.1 ++ blockGates (n + st.1.length) b, st.2 ++ [n + st.1.length + b.2.length - 1]))
    ([], [])

/-- The cover circuit on `n` inputs for the edge list `edges` and the cover list `cover`. -/
def coverCircuit (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) : Circuit :=
  let bp := blockPass n (blocks edges cover)
  let w := n + bp.1.length
  ⟨bp.1 ++ orChain w (bp.2.headD w) bp.2.tail, chainOut w (bp.2.headD w) bp.2.tail⟩

/-! ## Evaluation of a gate list -/

/-- The wires after running the gates `gs` on the wire list `w`. -/
def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem getD_run (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w
  rw [ht]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_snoc_length (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  simp

theorem eval_or2 (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and2 (a b : Bool) : GateOp.eval GateOp.and [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

theorem any_congr_mem {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (v : ℕ) (h : v < n) :
    (List.ofFn x).getD v false = x ⟨v, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ## The OR chain -/

theorem orChain_snoc_aux (s f : ℕ) (r : List ℕ) (v : ℕ) :
    orChain s f (r ++ [v]) = orChain s f r ++
      [⟨GateOp.or, [if (orChain s f r).length = 0 then f else s + (orChain s f r).length - 1, v]⟩] := by
  unfold orChain; rw [List.foldl_append]; rfl

theorem orChain_length (s f : ℕ) (r : List ℕ) : (orChain s f r).length = r.length := by
  induction r using List.reverseRecOn with
  | nil => rfl
  | append_singleton r v ih => rw [orChain_snoc_aux]; simp [ih]

theorem orChain_snoc (s f : ℕ) (r : List ℕ) (v : ℕ) :
    orChain s f (r ++ [v]) = orChain s f r ++ [⟨GateOp.or, [chainOut s f r, v]⟩] := by
  rw [orChain_snoc_aux, orChain_length]; rfl

theorem orChain_ops (s f : ℕ) (r : List ℕ) :
    ∀ g ∈ orChain s f r, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction r using List.reverseRecOn with
  | nil => intro g hg; simp [orChain] at hg
  | append_singleton r v ih =>
    intro g hg
    rw [orChain_snoc, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact ih g hg
    · exact ⟨rfl, rfl⟩

theorem chainOut_lt (s f : ℕ) (r : List ℕ) (hf : f < s) : chainOut s f r < s + r.length := by
  unfold chainOut; split <;> omega

theorem orChain_eval (s f : ℕ) (r : List ℕ) (w : List Bool) (hw : w.length = s) (hf : f < s)
    (hr : ∀ v ∈ r, v < s) :
    (run (orChain s f r) w).getD (chainOut s f r) false =
      (w.getD f false || r.any (fun v => w.getD v false)) := by
  induction r using List.reverseRecOn with
  | nil => simp [orChain, run_nil, chainOut]
  | append_singleton r v ih =>
    have hr' : ∀ u ∈ r, u < s := fun u hu => hr u (List.mem_append_left _ hu)
    have hv : v < s := hr v (by simp)
    rw [orChain_snoc, run_append, run_singleton]
    have hlen : (run (orChain s f r) w).length = s + r.length := by
      rw [run_length, orChain_length, hw]
    have hco : chainOut s f (r ++ [v]) = (run (orChain s f r) w).length := by
      rw [hlen]; simp [chainOut]
    rw [hco, getD_snoc_length]
    have hv' : (run (orChain s f r) w).getD v false = w.getD v false :=
      getD_run _ _ _ (by omega)
    simp only [List.map_cons, List.map_nil, eval_or2]
    rw [ih hr', hv', List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

/-! ## One block -/

theorem blockGates_length (s : ℕ) (b : ℕ × List ℕ) :
    (blockGates s b).length = b.2.tail.length + 1 := by
  simp [blockGates, orChain_length]

theorem blockGates_ops (s : ℕ) (b : ℕ × List ℕ) :
    ∀ g ∈ blockGates s b, (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length = 2 := by
  intro g hg
  unfold blockGates at hg
  rw [List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | rfl
  · obtain ⟨h1, h2⟩ := orChain_ops _ _ _ g hg
    exact ⟨Or.inl h1, h2⟩
  · exact ⟨Or.inr rfl, rfl⟩

theorem blockGates_eval (s c h : ℕ) (t : List ℕ) (w : List Bool) (hw : w.length = s)
    (hc : c < s) (hh : h < s) (ht : ∀ v ∈ t, v < s) :
    (run (blockGates s (c, h :: t)) w).getD (s + t.length) false =
      (w.getD c false && (w.getD h false || t.any (fun v => w.getD v false))) := by
  unfold blockGates
  simp only [List.headD_cons, List.tail_cons]
  rw [run_append, run_singleton]
  have hlen : (run (orChain s h t) w).length = s + t.length := by
    rw [run_length, orChain_length, hw]
  rw [← hlen, getD_snoc_length]
  have hc' : (run (orChain s h t) w).getD c false = w.getD c false := getD_run _ _ _ (by omega)
  simp only [List.map_cons, List.map_nil, eval_and2]
  rw [hc', orChain_eval s h t w hw hh ht]

/-! ## The block pass -/

/-- The step of `blockPass`. -/
def passStep (n : ℕ) (st : List Gate × List ℕ) (b : ℕ × List ℕ) : List Gate × List ℕ :=
  (st.1 ++ blockGates (n + st.1.length) b, st.2 ++ [n + st.1.length + b.2.length - 1])

theorem blockPass_eq (n : ℕ) (bs : List (ℕ × List ℕ)) :
    blockPass n bs = bs.foldl (passStep n) ([], []) := rfl

/-- The value of a block on the wire list `w`. -/
def blockVal (w : List Bool) (b : ℕ × List ℕ) : Bool :=
  w.getD b.1 false && b.2.any (fun v => w.getD v false)

theorem pass_len (n : ℕ) : ∀ (bs : List (ℕ × List ℕ)) (st : List Gate × List ℕ),
    (bs.foldl (passStep n) st).1.length = st.1.length + (bs.map (fun b => b.2.tail.length + 1)).sum ∧
    (bs.foldl (passStep n) st).2.length = st.2.length + bs.length := by
  intro bs
  induction bs with
  | nil => intro st; simp
  | cons b bs ih =>
    intro st
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (passStep n st b)
    rw [h1, h2]
    simp [passStep, blockGates_length]
    omega

theorem pass_ops (n : ℕ) : ∀ (bs : List (ℕ × List ℕ)) (st : List Gate × List ℕ),
    (∀ g ∈ st.1, (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length = 2) →
    ∀ g ∈ (bs.foldl (passStep n) st).1, (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length = 2 := by
  intro bs
  induction bs with
  | nil => intro st h; simpa using h
  | cons b bs ih =>
    intro st h
    rw [List.foldl_cons]
    apply ih
    intro g hg
    simp only [passStep, List.mem_append] at hg
    rcases hg with hg | hg
    · exact h g hg
    · exact blockGates_ops _ _ g hg

theorem pass_eval (n : ℕ) (w0 : List Bool) (hw : w0.length = n) :
    ∀ (bs : List (ℕ × List ℕ)) (gs : List Gate) (as : List ℕ) (L : List Bool),
    (∀ b ∈ bs, 0 < b.2.length ∧ b.1 < n ∧ ∀ v ∈ b.2, v < n) →
    (∀ a ∈ as, a < n + gs.length) →
    as.map (fun a => (run gs w0).getD a false) = L →
    (∀ a ∈ (bs.foldl (passStep n) (gs, as)).2, a < n + (bs.foldl (passStep n) (gs, as)).1.length) ∧
    (bs.foldl (passStep n) (gs, as)).2.map
      (fun a => (run (bs.foldl (passStep n) (gs, as)).1 w0).getD a false) = L ++ bs.map (blockVal w0) := by
  intro bs
  induction bs with
  | nil =>
    intro gs as L _ h2 h3
    simp only [List.foldl_nil, List.map_nil, List.append_nil]
    exact ⟨h2, h3⟩
  | cons b bs ih =>
    intro gs as L hb h2 h3
    obtain ⟨hpos, hc, hv⟩ := hb b (by simp)
    obtain ⟨c, N⟩ := b
    obtain ⟨h, t⟩ | ⟨h, t⟩ := N
    · simp at hpos
    rw [List.foldl_cons]
    have hlen : (run gs w0).length = n + gs.length := by rw [run_length, hw]
    have key := ih (gs ++ blockGates (n + gs.length) (c, h :: t))
      (as ++ [n + gs.length + (h :: t).length - 1]) (L ++ [blockVal w0 (c, h :: t)])
      (fun b' hb' => hb b' (by simp [hb']))
      (by
        intro a ha
        rw [List.length_append, blockGates_length]
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · have := h2 a ha; omega
        · simp only [List.length_cons, List.tail_cons]; omega)
      (by
        rw [List.map_append, run_append]
        congr 1
        · rw [← h3]
          apply List.map_congr_left
          intro a ha
          exact getD_run _ _ _ (by rw [hlen]; exact h2 a ha)
        · simp only [List.map_cons, List.map_nil, List.length_cons]
          have e : n + gs.length + (t.length + 1) - 1 = n + gs.length + t.length := by omega
          rw [e]
          have hh : h < n := hv h (by simp)
          have ht : ∀ v ∈ t, v < n := fun v hvt => hv v (by simp [hvt])
          rw [blockGates_eval (n + gs.length) c h t (run gs w0) hlen (by omega) (by omega)
            (fun v hvt => by have := ht v hvt; omega)]
          have g1 : ∀ v, v < n → (run gs w0).getD v false = w0.getD v false :=
            fun v hvn => getD_run _ _ _ (by omega)
          simp only [blockVal, List.any_cons]
          rw [g1 c hc, g1 h hh]
          rw [any_congr_mem t _ (fun v => w0.getD v false) (fun v hvt => g1 v (ht v hvt))])
    simpa [passStep, List.append_assoc] using key

/-! ## The whole circuit, in terms of its blocks -/

theorem blocks_pos (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    ∀ b ∈ blocks edges cover, 0 < b.2.length := by
  intro b hb
  unfold blocks at hb
  rw [List.mem_filter] at hb
  simpa using hb.2

theorem gates_ops (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    ∀ g ∈ (coverCircuit n edges cover).gates,
      (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length = 2 := by
  intro g hg
  simp only [coverCircuit, List.mem_append] at hg
  rcases hg with hg | hg
  · rw [blockPass_eq] at hg
    exact pass_ops n _ ([], []) (by simp) g hg
  · obtain ⟨h1, h2⟩ := orChain_ops _ _ _ g hg
    exact ⟨Or.inl h1, h2⟩

theorem circuitFun_blocks (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (x : Fin n → Bool)
    (hb : ∀ b ∈ blocks edges cover, 0 < b.2.length ∧ b.1 < n ∧ ∀ v ∈ b.2, v < n) :
    circuitFun n (coverCircuit n edges cover) x =
      (blocks edges cover).any (blockVal (List.ofFn x)) := by
  have hw : (List.ofFn x).length = n := List.length_ofFn
  obtain ⟨hlt, hmap⟩ :=
    pass_eval n (List.ofFn x) hw (blocks edges cover) [] [] [] hb (by simp) (by simp)
  rw [← blockPass_eq] at hlt hmap
  simp only [List.nil_append] at hmap
  unfold circuitFun Circuit.eval coverCircuit
  simp only [wires_eq]
  generalize blockPass n (blocks edges cover) = bp at hlt hmap ⊢
  obtain ⟨gs, as⟩ := bp
  simp only at hlt hmap ⊢
  rw [run_append]
  have hlen : (run gs (List.ofFn x)).length = n + gs.length := by rw [run_length, hw]
  cases as with
  | nil =>
    simp only [List.map_nil] at hmap
    have h0 : blocks edges cover = [] := List.map_eq_nil_iff.mp hmap.symm
    rw [h0]
    simp only [List.headD_nil, List.tail_nil]
    rw [show orChain (n + gs.length) (n + gs.length) [] = [] from rfl, run_nil,
      show chainOut (n + gs.length) (n + gs.length) [] = n + gs.length from rfl,
      List.getD_eq_default _ _ (by omega)]
    rfl
  | cons a as =>
    simp only [List.headD_cons, List.tail_cons]
    rw [orChain_eval (n + gs.length) a as _ hlen (hlt a (by simp))
      (fun v hv => hlt v (by simp [hv]))]
    have := congrArg (fun l => l.any id) hmap
    simp only [List.map_cons, List.any_cons, List.any_map] at this
    exact this

theorem size_nil (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (h : blocks edges cover = []) :
    (coverCircuit n edges cover).size = 0 := by
  unfold Circuit.size coverCircuit
  simp only [h, blockPass_eq, List.foldl_nil, List.nil_append]
  rfl

theorem size_blocks (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (hne : blocks edges cover ≠ []) :
    (coverCircuit n edges cover).size + 1 =
      ((blocks edges cover).map (fun b => b.2.length)).sum + (blocks edges cover).length := by
  have h := pass_len n (blocks edges cover) ([], [])
  rw [← blockPass_eq] at h
  simp only [List.length_nil, zero_add] at h
  unfold Circuit.size coverCircuit
  simp only [List.length_append, orChain_length, List.length_tail, h.1, h.2]
  have hs : ((blocks edges cover).map (fun b => b.2.tail.length + 1)).sum =
      ((blocks edges cover).map (fun b => b.2.length)).sum := by
    congr 1
    apply List.map_congr_left
    intro b hb
    have := blocks_pos edges cover b hb
    simp only [List.length_tail]
    omega
  simp only [List.length_tail] at hs
  rw [hs]
  have : 0 < (blocks edges cover).length := List.length_pos_iff.mpr hne
  omega

/-! ## The assignment pass -/

/-- The step of `assign`. -/
def assignStep (st : List (ℕ × ℕ) × List (ℕ × List ℕ)) (c : ℕ) :
    List (ℕ × ℕ) × List (ℕ × List ℕ) :=
  (st.1.filter (fun e => !isEnd c e), st.2 ++ [(c, (st.1.filter (isEnd c)).map (other c))])

theorem assign_eq (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    assign edges cover = (cover.foldl assignStep (edges, [])).2 := rfl

theorem isEnd_iff (c : ℕ) (e : ℕ × ℕ) : isEnd c e = true ↔ e.1 = c ∨ e.2 = c := by
  simp [isEnd]

theorem other_lt (c : ℕ) (e : ℕ × ℕ) (n : ℕ) (h1 : e.1 < n) (h2 : e.2 < n) : other c e < n := by
  unfold other; split <;> assumption

theorem assign_len : ∀ (l : List ℕ) (st : List (ℕ × ℕ) × List (ℕ × List ℕ)),
    (l.foldl assignStep st).2.length = st.2.length + l.length := by
  intro l
  induction l with
  | nil => intro st; simp
  | cons c l ih =>
    intro st
    rw [List.foldl_cons, ih]
    simp [assignStep]
    omega

theorem assign_mem : ∀ (l : List ℕ) (R : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
    ∀ b ∈ (l.foldl assignStep (R, acc)).2,
      b ∈ acc ∨ ∀ v ∈ b.2, ∃ e ∈ R, isEnd b.1 e = true ∧ v = other b.1 e := by
  intro l
  induction l with
  | nil => intro R acc b hb; exact Or.inl hb
  | cons c l ih =>
    intro R acc b hb
    rw [List.foldl_cons] at hb
    rcases ih _ _ b hb with h | h
    · simp only [assignStep, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact Or.inl h
      · right
        intro v hv
        simp only [List.mem_map, List.mem_filter] at hv
        obtain ⟨e, ⟨he, hce⟩, rfl⟩ := hv
        exact ⟨e, he, hce, rfl⟩
    · right
      intro v hv
      obtain ⟨e, he, h1, h2⟩ := h v hv
      simp only [assignStep, List.mem_filter] at he
      exact ⟨e, he.1, h1, h2⟩

theorem block_iff (W : ℕ → Bool) (c : ℕ) (R : List (ℕ × ℕ)) :
    (W c && ((R.filter (isEnd c)).map (other c)).any W) = true ↔
      ∃ e ∈ R, isEnd c e = true ∧ W e.1 = true ∧ W e.2 = true := by
  simp only [Bool.and_eq_true, List.any_map, List.any_eq_true, List.mem_filter, Function.comp]
  constructor
  · rintro ⟨hc, e, ⟨he, hce⟩, hv⟩
    refine ⟨e, he, hce, ?_⟩
    rw [isEnd_iff] at hce
    unfold other at hv
    by_cases h1 : e.1 = c
    · rw [if_pos h1] at hv
      exact ⟨by rw [h1]; exact hc, hv⟩
    · rw [if_neg h1] at hv
      rcases hce with h | h
      · exact absurd h h1
      · exact ⟨hv, by rw [h]; exact hc⟩
  · rintro ⟨e, he, hce, h1, h2⟩
    have hce' := (isEnd_iff c e).mp hce
    unfold other
    by_cases h3 : e.1 = c
    · refine ⟨by rw [← h3]; exact h1, e, ⟨he, hce⟩, ?_⟩
      rw [if_pos h3]; exact h2
    · rcases hce' with h | h
      · exact absurd h h3
      · refine ⟨by rw [← h]; exact h2, e, ⟨he, hce⟩, ?_⟩
        rw [if_neg h3]; exact h1

theorem assign_any (W : ℕ → Bool) : ∀ (l : List ℕ) (R : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
    (∃ b ∈ (l.foldl assignStep (R, acc)).2, (W b.1 && b.2.any W) = true) ↔
      (∃ b ∈ acc, (W b.1 && b.2.any W) = true) ∨
        ∃ e ∈ R, (∃ c ∈ l, isEnd c e = true) ∧ W e.1 = true ∧ W e.2 = true := by
  intro l
  induction l with
  | nil => intro R acc; simp
  | cons c l ih =>
    intro R acc
    rw [List.foldl_cons]
    simp only [assignStep]
    rw [ih]
    have hN := block_iff W c R
    constructor
    · rintro (⟨b, hb, hF⟩ | ⟨e, he, ⟨c', hc', hce'⟩, hG⟩)
      · rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact Or.inl ⟨b, hb, hF⟩
        · obtain ⟨e, he, hce, hG⟩ := hN.mp hF
          exact Or.inr ⟨e, he, ⟨c, List.mem_cons_self .., hce⟩, hG⟩
      · rw [List.mem_filter] at he
        exact Or.inr ⟨e, he.1, ⟨c', List.mem_cons_of_mem _ hc', hce'⟩, hG⟩
    · rintro (⟨b, hb, hF⟩ | ⟨e, he, ⟨c', hc', hce'⟩, hG⟩)
      · exact Or.inl ⟨b, List.mem_append_left _ hb, hF⟩
      · by_cases hce : isEnd c e = true
        · exact Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            hN.mpr ⟨e, he, hce, hG⟩⟩
        · rw [List.mem_cons] at hc'
          rcases hc' with rfl | hc'
          · exact absurd hce' hce
          · exact Or.inr ⟨e, List.mem_filter.mpr ⟨he, by simpa using hce⟩, ⟨c', hc', hce'⟩, hG⟩

theorem filter_split (R : List (ℕ × ℕ)) (p q : ℕ × ℕ → Bool) :
    (R.filter (fun e => p e || q e)).length =
      (R.filter p).length + ((R.filter (fun e => !p e)).filter q).length := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    cases hp : p e <;> cases hq : q e <;> simp [List.filter_cons, hp, hq, ih] <;> omega

theorem assign_sum : ∀ (l : List ℕ) (R : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)),
    ((l.foldl assignStep (R, acc)).2.map (fun b => b.2.length)).sum =
      (acc.map (fun b => b.2.length)).sum + (R.filter (fun e => l.any (fun c => isEnd c e))).length := by
  intro l
  induction l with
  | nil => intro R acc; simp
  | cons c l ih =>
    intro R acc
    rw [List.foldl_cons]
    simp only [assignStep]
    rw [ih]
    simp only [List.any_cons]
    rw [filter_split R (isEnd c) (fun e => l.any (fun c => isEnd c e))]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_map]
    omega

theorem assign_pos : ∀ (l : List ℕ) (R : List (ℕ × ℕ)) (acc : List (ℕ × List ℕ)), l.Nodup →
    (∀ c ∈ l, ∃ e ∈ R, isEnd c e = true ∧ ∀ d ∈ l, isEnd d e = true → d = c) →
    (∀ b ∈ acc, b.2 ≠ []) → ∀ b ∈ (l.foldl assignStep (R, acc)).2, b.2 ≠ [] := by
  intro l
  induction l with
  | nil => intro R acc _ _ hacc; exact hacc
  | cons c l ih =>
    intro R acc hnd hpriv hacc
    rw [List.foldl_cons]
    have hcl : c ∉ l := (List.nodup_cons.mp hnd).1
    apply ih _ _ (List.nodup_cons.mp hnd).2
    · intro c' hc'
      obtain ⟨e, he, hce, hd⟩ := hpriv c' (List.mem_cons_of_mem _ hc')
      refine ⟨e, ?_, hce, fun d hdl hde => hd d (List.mem_cons_of_mem _ hdl) hde⟩
      simp only [assignStep, List.mem_filter]
      refine ⟨he, ?_⟩
      cases h : isEnd c e
      · rfl
      · have := hd c (List.mem_cons_self ..) h
        subst this
        exact absurd hc' hcl
    · intro b hb
      simp only [assignStep, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hacc b hb
      · obtain ⟨e, he, hce, _⟩ := hpriv c (List.mem_cons_self ..)
        intro h0
        have : other c e ∈ (R.filter (isEnd c)).map (other c) :=
          List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hce⟩, rfl⟩
        simp only at h0
        rw [h0] at this
        simp at this

theorem sum_filter_pos (l : List (ℕ × List ℕ)) :
    ((l.filter (fun b => decide (0 < b.2.length))).map (fun b => b.2.length)).sum =
      (l.map (fun b => b.2.length)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : 0 < b.2.length
    · simp [List.filter_cons, h, ih]
    · have h0 : b.2.length = 0 := by omega
      simp [List.filter_cons, h, ih, h0]

/-! ## The three lemmas -/

/-- (C1) The cover circuit has fan-in two and no NOT gate. No hypothesis. -/
theorem fanInTwo_notFree (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    FanInTwo (coverCircuit n edges cover) ∧
      ∀ g ∈ (coverCircuit n edges cover).gates, g.op ≠ GateOp.not := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨h1, h2⟩ := gates_ops n edges cover g hg
    refine ⟨?_, by omega⟩
    rcases h1 with h | h <;> simp [h]
  · obtain ⟨h1, _⟩ := gates_ops n edges cover g hg
    rcases h1 with h | h <;> rw [h] <;> intro h' <;> cases h'

theorem blocks_ok (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ)
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    ∀ b ∈ blocks edges cover, 0 < b.2.length ∧ b.1 < n ∧ ∀ v ∈ b.2, v < n := by
  intro b hb
  have hpos := blocks_pos edges cover b hb
  have hb' : b ∈ assign edges cover := (List.mem_filter.mp hb).1
  rw [assign_eq] at hb'
  rcases assign_mem cover edges [] b hb' with h | h
  · simp at h
  · obtain ⟨v0, hv0⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨e, he, hce, _⟩ := h v0 hv0
    refine ⟨hpos, ?_, ?_⟩
    · rcases (isEnd_iff _ _).mp hce with h1 | h1
      · rw [← h1]; exact (hE e he).1
      · rw [← h1]; exact (hE e he).2
    · intro v hv
      obtain ⟨e', he', _, rfl⟩ := h v hv
      exact other_lt _ _ _ (hE e' he').1 (hE e' he').2

/-- (C2) The function: if every listed edge has both ends below `n` and an end in the cover
list, the circuit computes the edge function of the edge list (adjacency is membership of the
pair in the list, in either order). -/
theorem circuitFun_eq (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ)
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) (hT : ∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) :
    circuitFun n (coverCircuit n edges cover) = fun x : Fin n → Bool =>
      decide (∃ i j : Fin n, ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges) ∧
        x i = true ∧ x j = true) := by
  funext x
  rw [circuitFun_blocks n edges cover x (blocks_ok n edges cover hE)]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  have hA := assign_any (fun v => (List.ofFn x).getD v false) cover edges []
  rw [← assign_eq] at hA
  have hblk : (∃ b ∈ blocks edges cover, blockVal (List.ofFn x) b = true) ↔
      ∃ b ∈ assign edges cover, blockVal (List.ofFn x) b = true := by
    constructor
    · rintro ⟨b, hb, hv⟩
      exact ⟨b, (List.mem_filter.mp hb).1, hv⟩
    · rintro ⟨b, hb, hv⟩
      refine ⟨b, List.mem_filter.mpr ⟨hb, ?_⟩, hv⟩
      simp only [blockVal, Bool.and_eq_true, List.any_eq_true] at hv
      obtain ⟨_, v, hv, _⟩ := hv
      simpa using List.length_pos_of_mem hv
  rw [hblk]
  simp only [blockVal] at hA ⊢
  rw [hA]
  simp only [List.not_mem_nil, false_and, exists_false, false_or]
  constructor
  · rintro ⟨e, he, _, h1, h2⟩
    refine ⟨⟨e.1, (hE e he).1⟩, ⟨e.2, (hE e he).2⟩, Or.inl (by simpa using he), ?_, ?_⟩
    · rw [← getD_ofFn x e.1 (hE e he).1]; exact h1
    · rw [← getD_ofFn x e.2 (hE e he).2]; exact h2
  · rintro ⟨i, j, hij, hi, hj⟩
    have gi : (List.ofFn x).getD i.val false = true := by rw [getD_ofFn x i.val i.isLt]; exact hi
    have gj : (List.ofFn x).getD j.val false = true := by rw [getD_ofFn x j.val j.isLt]; exact hj
    have cov : ∀ e ∈ edges, ∃ c ∈ cover, isEnd c e = true := by
      intro e he
      rcases hT e he with h | h
      · exact ⟨e.1, h, by simp [isEnd]⟩
      · exact ⟨e.2, h, by simp [isEnd]⟩
    rcases hij with h | h
    · exact ⟨_, h, cov _ h, gi, gj⟩
    · exact ⟨_, h, cov _ h, gj, gi⟩

/-- (C2, graph form) The same for a `SimpleGraph (Fin n)` whose adjacency is membership in the
edge list, in the form of the checked rows L-meta-154 and L-meta-221. -/
theorem circuitFun_eq_graph (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ i j : Fin n, G.Adj i j ↔ ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges))
    (hE : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) (hT : ∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) :
    circuitFun n (coverCircuit n edges cover) =
      (fun x : Fin n → Bool => decide (∃ i j : Fin n, G.Adj i j ∧ x i = true ∧ x j = true)) := by
  rw [circuitFun_eq n edges cover hE hT]
  funext x
  simp only [hG]

theorem sum_blocks (edges : List (ℕ × ℕ)) (cover : List ℕ) :
    ((blocks edges cover).map (fun b => b.2.length)).sum =
      (edges.filter (fun e => cover.any (fun c => isEnd c e))).length := by
  unfold blocks
  rw [sum_filter_pos, assign_eq, assign_sum]
  simp

/-- (C3, inequality) With at least one edge: size + 1 is at most edges + cover entries. -/
theorem size_le (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (hne : edges ≠ []) :
    (coverCircuit n edges cover).size + 1 ≤ edges.length + cover.length := by
  by_cases hb : blocks edges cover = []
  · rw [size_nil n edges cover hb]
    have := List.length_pos_iff.mpr hne
    omega
  · rw [size_blocks n edges cover hb, sum_blocks]
    have h1 := List.length_filter_le (fun e => cover.any (fun c => isEnd c e)) edges
    have h2 : (blocks edges cover).length ≤ cover.length := by
      unfold blocks
      have := List.length_filter_le (fun b => decide (0 < b.2.length)) (assign edges cover)
      have hl := assign_len cover (edges, [])
      rw [← assign_eq] at hl
      simp only [List.length_nil, zero_add] at hl
      omega
    omega

/-- (C3, exact, assignment form) With at least one edge, every edge with an end in the cover
list, and every cover entry assigned at least one edge: size + 1 = edges + cover entries. -/
theorem size_eq_of_assign (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (hne : edges ≠ [])
    (hT : ∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) (hA : ∀ b ∈ assign edges cover, b.2 ≠ []) :
    (coverCircuit n edges cover).size + 1 = edges.length + cover.length := by
  have hbl : blocks edges cover = assign edges cover := by
    unfold blocks
    rw [List.filter_eq_self]
    intro b hb
    have := hA b hb
    simpa [List.length_pos_iff] using this
  have hlen : (assign edges cover).length = cover.length := by
    rw [assign_eq, assign_len]; simp
  have hcov : cover ≠ [] := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil edges hne
    intro h0
    rcases hT e he with h | h <;> simp [h0] at h
  have hb : blocks edges cover ≠ [] := by
    intro h0
    rw [hbl] at h0
    have := congrArg List.length h0
    rw [hlen] at this
    exact hcov (List.length_eq_zero_iff.mp this)
  rw [size_blocks n edges cover hb, sum_blocks, hbl, hlen]
  rw [List.filter_eq_self.mpr]
  intro e he
  rcases hT e he with h | h
  · simp only [List.any_eq_true]; exact ⟨e.1, h, by simp [isEnd]⟩
  · simp only [List.any_eq_true]; exact ⟨e.2, h, by simp [isEnd]⟩

/-- (C3, exact) With at least one edge, every edge with an end in the cover list, no repeated
cover entry, and every cover entry `c` the only cover end of some listed edge (a private edge;
for an edge with distinct ends: its other end is outside the cover): size + 1 = edges + cover
entries. -/
theorem size_eq (n : ℕ) (edges : List (ℕ × ℕ)) (cover : List ℕ) (hne : edges ≠ [])
    (hT : ∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) (hnd : cover.Nodup)
    (hpriv : ∀ c ∈ cover, ∃ e ∈ edges, (e.1 = c ∨ e.2 = c) ∧
      ∀ d ∈ cover, (e.1 = d ∨ e.2 = d) → d = c) :
    (coverCircuit n edges cover).size + 1 = edges.length + cover.length := by
  apply size_eq_of_assign n edges cover hne hT
  rw [assign_eq]
  apply assign_pos cover edges [] hnd
  · intro c hc
    obtain ⟨e, he, hce, hd⟩ := hpriv c hc
    exact ⟨e, he, (isEnd_iff c e).mpr hce, fun d hdc hde => hd d hdc ((isEnd_iff d e).mp hde)⟩
  · simp

end CCL

-- copied from FiniteGateBank
namespace FiniteGateBank

open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open CCL (run run_length run_append run_singleton)

open Classical

variable {X J : Type} {n : Nat}

/-- A list of legal gates, relative to n input wires. -/
structure Net (n : Nat) where
  gates : List Gate
  fan : FanInTwo ⟨gates,0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n+j

def empty (n : Nat) : Net n := ⟨[],by simp [FanInTwo],by simp⟩

def Net.cost (p : Net n) := NotBracket.notCount ⟨p.gates,0⟩

def Net.has (p : Net n) (raw : X → List Bool) (f : X → Bool) :=
  ∃ i, i < n+p.gates.length ∧ ∀ x, (run p.gates (raw x)).getD i false = f x

def Grow (raw : X → List Bool) (p q : Net n) (size neg : Nat) : Prop :=
  (∀ f, p.has raw f → q.has raw f) ∧ q.gates.length ≤ p.gates.length+size ∧ q.cost=p.cost+neg

theorem start (raw : X → List Bool) (p : Net n) : Grow raw p p 0 0 := by simp [Grow]

theorem chain {raw : X → List Bool} {p q r : Net n} {a b c d : Nat}
    (pq : Grow raw p q a b) (qr : Grow raw q r c d) : Grow raw p r (a+c) (b+d) :=
  ⟨fun f h => qr.1 f (pq.1 f h),by have := pq.2.1; have := qr.2.1; omega,
    by rw [qr.2.2,pq.2.2,Nat.add_assoc]⟩

theorem allowance {raw : X → List Bool} {p q : Net n} {a b c : Nat}
    (grow : Grow raw p q a b) (le : a≤c) : Grow raw p q c b :=
  ⟨grow.1,grow.2.1.trans (Nat.add_le_add_left le _),grow.2.2⟩

private def extend (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) : Net n where
  gates := p.gates++[g]
  fan := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.fan v old
    · exact (List.mem_singleton.mp last) ▸ ops
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j=p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

private theorem emit {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) :
    ∃ q, Grow raw p q 1 (if g.op=.not then 1 else 0) ∧
      q.has raw (fun x => g.op.eval (g.inputs.map (fun i => (run p.gates (raw x)).getD i false))) := by
  let q := extend p g ops ok
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  refine ⟨q,⟨?_,by simp [q,extend],?_⟩,n+p.gates.length,by simp [q,extend],?_⟩
  · rintro f ⟨i,hi,read⟩
    refine ⟨i,by simp [q,extend]; omega,?_⟩
    intro x
    change (run (p.gates++[g]) (raw x)).getD i false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hi),read]
  · unfold Net.cost NotBracket.notCount
    simp only [q,extend,List.filter_append,List.length_append]
    split <;> simp_all
  · intro x
    change (run (p.gates++[g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]; simp

theorem binary {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a b : X → Bool) (ha : p.has raw a) (hb : p.has raw b) (isAnd : Bool) :
    ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun x => if isAnd then a x && b x else a x || b x) := by
  obtain ⟨i,hi,readI⟩ := ha
  obtain ⟨j,hj,readJ⟩ := hb
  let g : Gate := ⟨if isAnd then .and else .or,[i,j]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by cases isAnd <;> simp [g]) (by simp [g,hi,hj])
  refine ⟨q,by cases isAnd <;> simpa [g] using grow,?_⟩
  convert w using 2 with x
  cases isAnd <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,
    CCL.eval_and2,CCL.eval_or2, readI,readJ] <;> rfl

theorem invert {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a : X → Bool) (ha : p.has raw a) :
    ∃ q, Grow raw p q 1 1 ∧ q.has raw (fun x => !(a x)) := by
  obtain ⟨i,hi,readI⟩ := ha
  let g : Gate := ⟨.not,[i]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by simp [g]) (by simp [g,hi])
  refine ⟨q,by simpa [g] using grow,?_⟩
  convert w using 2 with x
  change (!(a x)) = (!((run p.gates (raw x)).getD i false))
  rw [readI]

theorem anyList {raw : X → List Bool} (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (l : List J) (f : J → X → Bool)
    (known : ∀ i ∈ l, p.has raw (f i)) :
    ∃ q, Grow raw p q l.length 0 ∧ q.has raw (fun x => l.any (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,zero⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => known i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) old false
    exact ⟨r,chain gq gr,by simpa [List.any_cons] using ans⟩

/-- Append a bounded implementation for every requested output, keeping all earlier wires available. -/
theorem batch {raw : X → List Bool} (p : Net n) (l : List J) (f : J → X → Bool) (s z : Nat)
    (build : ∀ j ∈ l, ∀ q : Net n, (∀ a, p.has raw a → q.has raw a) →
      ∃ r, Grow raw q r s z ∧ r.has raw (f j)) :
    ∃ r, Grow raw p r (l.length*s) (l.length*z) ∧ ∀ j ∈ l, r.has raw (f j) := by
  induction l with
  | nil => exact ⟨p,by simpa using start raw p,by simp⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => build i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := build j (by simp) q gq.1
    refine ⟨r,by simpa [Nat.succ_mul] using chain gq gr,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ans
    · exact gr.1 _ (old i h)

theorem Net.readsBack (p : Net n) : ReadsBack n ⟨p.gates,0⟩ := by
  intro j hj i hi
  exact p.back j hj i (by simpa [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using hi)

end FiniteGateBank

-- copied from LowMergeWires
/-!
# Wire lemmas for the low-merge inequality

The fold inside `Circuit.wires`: initial segment, length, the value of a gate wire from the wires it
reads (a read at or above the gate's own index is `false`), and monotonicity of AND/OR folds.
-/

namespace LMW
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

/-- One gate step of the fold. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem fold_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, gs.foldl step w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (step w g)
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    rw [List.foldl_cons, ht]; simp [step]

theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := fold_prefix gs w
  rw [ht]; simp [hl]

theorem fold_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := fold_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem fold_getD_ge (gs : List Gate) (w : List Bool) (i : ℕ)
    (h : w.length + gs.length ≤ i) : (gs.foldl step w).getD i false = false := by
  rw [List.getD_eq_default]; rw [fold_length]; exact h

/-- The value read from wire `i` by gate number `j` on input `x`. -/
def rd (C : Circuit) (x : List Bool) (g i : ℕ) : Bool :=
  if i < g then (C.wires x).getD i false else false

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := fold_length _ _

theorem wires_input (C : Circuit) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (C.wires x).getD i false = x.getD i false := fold_getD_lt _ _ _ h

theorem wires_gate (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false
      = C.gates[j].op.eval (C.gates[j].inputs.map fun i => rd C x (x.length + j) i) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    simp
  set A := (C.gates.take j).foldl step x with hA
  have hAl : A.length = x.length + j := by
    rw [hA, fold_length]; simp; omega
  have hw : C.wires x = (C.gates.drop (j + 1)).foldl step (step A C.gates[j]) := by
    rw [wires_eq]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hreadA : ∀ i, A.getD i false = rd C x (x.length + j) i := by
    intro i
    unfold rd
    by_cases hi : i < x.length + j
    · rw [if_pos hi, hw, fold_getD_lt _ (step A C.gates[j]) i (by simp [step]; omega), step,
        List.getD_append _ _ _ _ (by omega)]
    · rw [if_neg hi, List.getD_eq_default]; omega
  rw [hw, fold_getD_lt _ _ _ (by simp [step]; omega), step,
    List.getD_append_right _ _ _ _ (by omega)]
  simp only [hAl, Nat.sub_self]
  simp only [List.getD_cons_zero]
  congr 1
  exact List.map_congr_left (fun i _ => hreadA i)

/-! ## Monotonicity -/

/-- Pointwise order on Bool lists read through `getD`. -/
def LeL (a b : List Bool) : Prop := ∀ i, a.getD i false = true → b.getD i false = true

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

theorem fold_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → LeL a b →
      LeL (gs.foldl step a) (gs.foldl step b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · intro i hi
      unfold step at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact eval_mono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi; simp at hi

theorem wires_mono (C : Circuit) (hC : IsMonotoneCircuit C) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) : LeL (C.wires a) (C.wires b) :=
  fold_mono C.gates hC a b hl h

end LMW

-- copied from GraphInversionSeeds
namespace GraphInversionSeeds

abbrev I (n : Nat) := Fin n
abbrev Edge (n : Nat) := I n × I n
abbrev F (n : Nat) := (I n → Bool) → Bool

abbrev pos (i : I n) : F n := fun x => x i
abbrev neg (i : I n) : F n := fun x => !(x i)
abbrev eqBit (e : Edge n) : F n := fun x => x e.1 == x e.2
abbrev xorBit (e : Edge n) : F n := fun x => xor (x e.1) (x e.2)
abbrev zz (e : Edge n) : F n := fun x => !(x e.1) && !(x e.2)
abbrev oz (e : Edge n) : F n := fun x => x e.1 && !(x e.2)
abbrev zo (e : Edge n) : F n := fun x => !(x e.1) && x e.2

noncomputable def raw (E : Finset (Edge n)) : Finset (F n) := by
  classical
  exact {fun _ => false,fun _ => true} ∪ Finset.univ.image pos ∪ E.image eqBit ∪ E.image xorBit
noncomputable def target (E : Finset (Edge n)) : Finset (F n) := by
  classical
  exact Finset.univ.image neg ∪ E.image zz ∪ E.image oz ∪ E.image zo

private abbrev bAnd {X : Type} (x y : X → Bool) : X → Bool := fun a => x a && y a
private abbrev bOr {X : Type} (x y : X → Bool) : X → Bool := fun a => x a || y a

def hits (E : Finset (Edge n)) (S : Finset (I n)) : Prop :=
  ∀ C : Finset (I n), C.Nonempty → (∀ e∈E, e.1∈C ↔ e.2∈C) →
    ∃ i∈C, i∈S

def sampleStep {X : Type} (U : Finset (X → Bool)) (z : X → Bool) : Prop :=
  ∃ x∈U, ∃ y∈U, z=bAnd x y ∨ z=bOr x y

abbrev Step (U : Finset (F n)) (z : F n) := sampleStep U z

theorem grow (E : Finset (Edge n)) (S : Finset (I n))
    (D U : Finset (F n)) (cover : hits E S) (rawIn : raw E ⊆ U)
    (targetIn : target E ⊆ D) (seeds : ∀ i∈S, neg i∈U)
    (stable : ∀ z∈D, Step U z → z∈U) : target E ⊆ U := by
  classical
  have input (i : I n) : pos i∈U := rawIn (by simp [raw])
  have same (e) (he : e∈E) : eqBit e∈U := rawIn (by simp only [raw,Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ he)))
  have diff (e) (he : e∈E) : xorBit e∈U := rawIn (by simp only [raw,Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ he))
  have mkAnd {x y z : F n} (hx : x∈U) (hy : y∈U) (hz : z∈target E)
      (eq : z=bAnd x y) : z∈U := stable z (targetIn hz) ⟨x,hx,y,hy,Or.inl eq⟩
  have mkOr {x y z : F n} (hx : x∈U) (hy : y∈U) (hz : z∈target E)
      (eq : z=bOr x y) : z∈U := stable z (targetIn hz) ⟨x,hx,y,hy,Or.inr eq⟩
  have first (e) (he : e∈E) : oz e∈U :=
    mkAnd (input e.1) (diff e he) (by simp only [target,Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ he))) (by
      funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [oz,pos,bAnd,xorBit,h,k])
  have second (e) (he : e∈E) : zo e∈U :=
    mkAnd (input e.2) (diff e he) (by simp only [target,Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ he)) (by
      funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [zo,pos,bAnd,xorBit,h,k])
  have zeroLeft (e) (he : e∈E) (hi : neg e.1∈U) : zz e∈U :=
    mkAnd hi (same e he) (by simp only [target,Finset.mem_union]; exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ he)))) (by
      funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [zz,neg,bAnd,eqBit,h,k])
  have zeroRight (e) (he : e∈E) (hi : neg e.2∈U) : zz e∈U :=
    mkAnd hi (same e he) (by simp only [target,Finset.mem_union]; exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ he)))) (by
      funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [zz,neg,bAnd,eqBit,h,k])
  have spread (e) (he : e∈E) : neg e.1∈U ↔ neg e.2∈U := by
    constructor
    · intro h
      exact mkOr (zeroLeft e he h) (first e he) (by simp [target]) (by
        funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [neg,bOr,zz,oz,h,k])
    · intro h
      exact mkOr (zeroRight e he h) (second e he) (by simp [target]) (by
        funext x; cases h : x e.1 <;> cases k : x e.2 <;> simp [neg,bOr,zz,zo,h,k])
  have all (i : I n) : neg i∈U := by
    by_contra absent
    let C := Finset.univ.filter (fun j : I n => neg j∉U)
    have mem (j) : j∈C ↔ neg j∉U := by simp [C]
    obtain ⟨j,hj,hs⟩ := cover C ⟨i,(mem i).mpr absent⟩
      (fun e he => (mem _).trans ((not_congr (spread e he)).trans (mem _).symm))
    exact (mem j).mp hj (seeds j hs)
  intro z hz
  simp only [target,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hz
  rcases hz with (((⟨i,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
  · exact all _
  · exact zeroLeft e he (all _)
  · exact first _ he
  · exact second _ he

private theorem obstruction (E : Finset (Edge n)) (S C : Finset (I n))
    (closed : ∀ e∈E, e.1∈C ↔ e.2∈C) (miss : ∀ i∈C, i∉S) :
    ∃ a b : I n → Bool,
      (∀ z∈raw E, z a = true → z b = true) ∧
      (∀ i∈S, neg i a = true → neg i b = true) ∧
      ∀ i∈C, neg i a = true ∧ neg i b = false := by
  classical
  let b := fun i => decide (i∈C)
  have agree (e) (he : e∈E) : b e.1=b e.2 := by simp [b,closed e he]
  refine ⟨fun _ => false,b,?_,?_,?_⟩
  · intro z hz
    simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and] at hz
    rcases hz with ((((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
    · simp
    · simp
    · simp [pos]
    · simp [eqBit,agree e he]
    · simp [xorBit]
  · intro i hi
    have out : i∉C := fun h => miss i h hi
    simp [neg,b,out]
  · intro i hi
    simp [neg,b,hi]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity FiniteGateBank
open Classical

abbrev sampleRow {X : Type} (L : List (X → Bool)) (x : X) := L.map (fun f => f x)
def sampleFits {X : Type} (L : List (X → Bool)) (T : Finset (X → Bool)) (p : Nat) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
    C.output < L.length+C.size ∧ C.size≤p ∧
    ∀ f∈T, ∃ i<L.length+C.size, ∀ x, (C.wires (sampleRow L x)).getD i false=f x

private theorem emitAll {X : Type} [DecidableEq (X → Bool)] (L : List (X → Bool)) (T : Finset (X → Bool))
    (closed : ∀ U, L.toFinset⊆U → (∀ z∈T, sampleStep U z → z∈U) → T⊆U)
    (U : Finset (X → Bool)) (base : L.toFinset⊆U) (net : Net L.length)
    (live : ∀ f∈U, net.has (sampleRow L) f) :
    ∃ net' : Net L.length, net'.cost=net.cost ∧ net'.gates.length≤net.gates.length+(T\U).card ∧
      ∀ f∈T, net'.has (sampleRow L) f := by
  by_cases doneT : T⊆U
  · exact ⟨net,rfl,by omega,fun f hf => live f (doneT hf)⟩
  have advance : ∃ z∈T, z∉U ∧ sampleStep U z := by
    by_contra! none
    exact doneT (closed U base (fun z hz step => by by_contra h; exact none z hz h step))
  obtain ⟨z,hz,fresh,x,hx,y,hy,op⟩ := advance
  have build : ∃ q, Grow (sampleRow L) net q 1 0 ∧ q.has (sampleRow L) z := by
    rcases op with rfl|rfl
    · simpa only [if_true] using binary (raw := sampleRow L) (fun _ => by simp [sampleRow]) net x y (live x hx) (live y hy) true
    · simpa only [Bool.false_eq_true,if_false] using binary (raw := sampleRow L) (fun _ => by simp [sampleRow]) net x y (live x hx) (live y hy) false
  obtain ⟨q,progress,hzq⟩ := build
  have diff : T \ insert z U=(T\U).erase z := by ext i; simp; tauto
  have one : (T\insert z U).card+1=(T\U).card := by
    rw [diff]; exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hz,fresh⟩)
  obtain ⟨r,hr,size,done⟩ := emitAll L T closed (insert z U) (base.trans (Finset.subset_insert _ _)) q
    (fun v hv => (Finset.mem_insert.mp hv).elim (fun eq => eq ▸ hzq) (fun h => progress.1 _ (live v h)))
  exact ⟨r,by simpa [progress.2.2] using hr,by have inc := progress.2.1; omega,done⟩
termination_by (T\U).card

theorem tightBuild {X : Type} [DecidableEq (X → Bool)] (L : List (X → Bool)) (T : Finset (X → Bool)) (nonempty : 0<L.length)
    (closed : ∀ U, L.toFinset⊆U → (∀ z∈T, sampleStep U z → z∈U) → T⊆U) :
    sampleFits L T (T\L.toFinset).card := by
  have base (f) (hf : f∈L.toFinset) : (empty L.length).has (sampleRow L) f := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hf)
    refine ⟨i,by simpa [empty] using hi,?_⟩
    intro x
    change (sampleRow L x).getD i false = f x
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simpa [sampleRow] using congrFun he x
  obtain ⟨q,cost,size,all⟩ := emitAll L T closed L.toFinset (by rfl) (empty L.length) base
  let C : Circuit := ⟨q.gates,0⟩
  have no : (C.gates.filter (fun g => decide (g.op=GateOp.not)))=[] := by
    apply List.length_eq_zero_iff.mp
    simpa [C,Net.cost,NotBracket.notCount,empty] using cost
  have positive : Monotone2 C := by
    intro g hg
    have types := q.fan g hg
    have hn : g.op ≠ GateOp.not := by
      intro bad
      have h : g∈C.gates.filter (fun t => decide (t.op=GateOp.not)) := by simp [hg,bad]
      rw [no] at h
      simp at h
    simpa [Set.mem_insert_iff,Set.mem_singleton_iff,hn] using types
  exact ⟨C,positive,q.readsBack,by change 0<L.length+_; omega,by simpa [C,Circuit.size,empty] using size,all⟩

theorem countMissing {X : Type} [DecidableEq (X → Bool)] (L : List (X → Bool)) (T : Finset (X → Bool)) {p} (h : sampleFits L T p) :
    (T\L.toFinset).card≤p := by
  obtain ⟨C,_,_,_,size,all⟩ := h
  let added (j : Fin C.size) : X → Bool := fun x => (C.wires (sampleRow L x)).getD (L.length+j.val) false
  have sub : T\L.toFinset ⊆ Finset.univ.image added := by
    intro f hf
    obtain ⟨present,missing⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨i,hi,he⟩ := all f present
    by_cases input : i<L.length
    · have eq : L[i]=f := by
        funext x
        obtain ⟨tail,old,_⟩ := CCL.run_prefix C.gates (sampleRow L x)
        have q := he x
        rw [CCL.wires_eq,old,List.getD_append _ _ _ _ (by simpa using input),
          List.getD_eq_getElem _ _ (by simpa using input)] at q
        simpa [sampleRow] using q
      exact False.elim (missing (List.mem_toFinset.mpr (eq ▸ List.getElem_mem input)))
    · refine Finset.mem_image.mpr ⟨⟨i-L.length,by omega⟩,Finset.mem_univ _,?_⟩
      funext x
      simpa [added,show L.length+(i-L.length)=i by omega] using he x
  exact (Finset.card_le_card sub).trans ((Finset.card_image_le.trans (by simp)).trans size)

abbrev row (L : List (F n)) (x : I n → Bool) := sampleRow L x
abbrev fits (L : List (F n)) (T : Finset (F n)) (p : Nat) := sampleFits L T p

private theorem lower (E : Finset (Edge n)) (S : Finset (I n)) (L : List (F n))
    (inputs : L.toFinset=raw E ∪ S.image neg) {p} (fit : fits L (target E) p) : hits E S := by
  intro C nonempty closed
  by_contra! miss
  obtain ⟨a,b,base,seed,drops⟩ := obstruction E S C closed miss
  obtain ⟨D,mono,_,_,_,reads⟩ := fit
  have ordered : LMW.LeL (row L a) (row L b) := by
    intro i
    by_cases h : i<L.length
    · simp only [row,List.getD_eq_getElem _ _ (by simpa using h : i<(row L a).length),
        List.getD_eq_getElem _ _ (by simpa using h : i<(row L b).length), List.getElem_map]
      have mem : L[i]∈raw E ∪ S.image neg := inputs ▸ List.mem_toFinset.mpr (List.getElem_mem h)
      rcases Finset.mem_union.mp mem with hr|hs
      · exact base _ hr
      · obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hs
        rw [←eq]
        exact seed j hj
    · simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨j,_,read⟩ := reads (neg i) (by simp [target])
  have m := LMW.wires_mono D (fun g hg => (mono g hg).1) (row L a) (row L b) (by simp) ordered j
  rw [read a,read b,(drops i hi).1,(drops i hi).2] at m
  simp at m

theorem exactBudget (E : Finset (Edge n)) (S : Finset (I n)) (L : List (F n))
    (inputs : L.toFinset=raw E ∪ S.image neg) (p : Nat) :
    fits L (target E) p ↔ hits E S ∧ ((target E)\L.toFinset).card≤p := by
  refine ⟨fun h => ⟨lower E S L inputs h,countMissing (X:=I n → Bool) L (target E) h⟩,?_⟩
  rintro ⟨cover,budget⟩
  have nonempty : 0<L.length := by
    obtain ⟨f,hf⟩ : L.toFinset.Nonempty := ⟨fun _ => false,by rw [inputs]; simp [raw]⟩
    exact List.length_pos_of_mem (List.mem_toFinset.mp hf)
  obtain ⟨D,hm,hr,ho,sz,all⟩ := tightBuild L (target E) nonempty (by
    intro U hU stable
    rw [inputs] at hU
    exact grow E S (target E) U cover (Finset.union_subset_iff.mp hU).1 (by rfl)
      (fun i hi => (Finset.union_subset_iff.mp hU).2 (Finset.mem_image_of_mem _ hi)) stable)
  exact ⟨D,hm,hr,ho,sz.trans budget,all⟩

private noncomputable def signature (f : F n) : Bool × Bool × Finset (I n) × Finset (I n) :=
  (f (fun _ => false), f (fun _ => true),
   Finset.univ.filter (fun j => f (fun i => decide (i=j)) ≠ f (fun _ => false)),
   Finset.univ.filter (fun j => f (fun i => decide (i≠j)) ≠ f (fun _ => true)))

private theorem sigConst (b : Bool) : signature (n:=n) (fun _ => b) = (b,b,∅,∅) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    simp [signature]
  · ext j
    simp [signature]

private theorem sigPos (i : I n) : signature (n:=n) (pos i) = (false,true,{i},{i}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases h : i=j <;> simp_all [signature,pos] <;> grind
  · ext j
    by_cases h : i=j <;> simp_all [signature,pos] <;> grind

private theorem sigNeg (i : I n) : signature (n:=n) (neg i) = (true,false,{i},{i}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases h : i=j <;> simp_all [signature,neg] <;> grind
  · ext j
    by_cases h : i=j <;> simp_all [signature,neg] <;> grind

private theorem sigSame (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (eqBit e) = (true,true,{e.1,e.2},{e.1,e.2}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,eqBit] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,eqBit] <;> grind

private theorem sigDiff (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (xorBit e) = (false,false,{e.1,e.2},{e.1,e.2}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,xorBit] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,xorBit] <;> grind

private theorem sigZero (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (zz e) = (true,false,{e.1,e.2},∅) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,zz] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,zz] <;> grind

private theorem sigLeft (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (oz e) = (false,false,{e.1},{e.2}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,oz] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,oz] <;> grind

private theorem sigRight (e : Edge n) (h : e.1≠e.2) : signature (n:=n) (zo e) = (false,false,{e.2},{e.1}) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rfl
  · rfl
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,zo] <;> grind
  · ext j
    by_cases a : e.1=j <;> by_cases b : e.2=j <;> simp_all [signature,zo] <;> grind

private noncomputable def tag (f : F n) : Nat :=
  let z := signature f
  if z.1 then (if z.2.1 then 0 else if z.2.2.2.Nonempty then 1 else 2)
  else if z.2.1 then 0 else if z.2.2.1.card=1 then 3 else 0

private theorem negInj : Function.Injective (neg (n:=n)) := by
  intro i j same
  have h := congrArg signature same
  simpa [sigNeg] using h

theorem countTargets (E : Finset (Edge n)) (sorted : ∀ e∈E, e.1<e.2) (S : Finset (I n)) :
    ((target E) \ (raw E ∪ S.image neg)).card = n + 3*E.card - S.card := by
  classical
  have ne (e) (he : e∈E) := ne_of_lt (sorted e he)
  have zeroTag (e) (he : e∈E) : tag (zz e)=2 := by simp [tag,sigZero e (ne e he)]
  have leftTag (e) (he : e∈E) : tag (oz e)=3 := by simp [tag,sigLeft e (ne e he)]
  have rightTag (e) (he : e∈E) : tag (zo e)=3 := by simp [tag,sigRight e (ne e he)]
  have negTag (i : I n) : tag (neg i)=1 := by simp [tag,sigNeg]
  have rawTag (f) (hf : f∈raw E) : tag f=0 := by
    simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,
      Finset.mem_univ,true_and] at hf
    rcases hf with ((((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
    · simp [tag,sigConst]
    · simp [tag,sigConst]
    · simp [tag,sigPos]
    · simp [tag,sigSame e (ne e he)]
    · simp [tag,sigDiff e (ne e he),ne e he]
  have zeroInj : Set.InjOn zz (E : Set (Edge n)) := by
    intro e he d hd eq
    have hs := congrArg (fun z => (signature z).2.2.1) eq
    simp only [sigZero e (ne e he),sigZero d (ne d hd)] at hs
    have ha : e.1∈({d.1,d.2}:Finset (I n)) := hs ▸ Finset.mem_insert_self _ _
    have hb : e.2∈({d.1,d.2}:Finset (I n)) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    have ea := sorted e he
    have eb := sorted d hd
    apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.ext_iff] at ha hb <;> change e.1.val < e.2.val at ea <;> change d.1.val < d.2.val at eb <;> omega
  have leftInj : Set.InjOn oz (E : Set (Edge n)) := by
    intro e he d hd eq
    have h := congrArg signature eq
    simp [sigLeft e (ne e he),sigLeft d (ne d hd)] at h
    exact Prod.ext h.1 h.2
  have rightInj : Set.InjOn zo (E : Set (Edge n)) := by
    intro e he d hd eq
    have h := congrArg signature eq
    simp [sigRight e (ne e he),sigRight d (ne d hd)] at h
    exact Prod.ext h.2 h.1
  let V := Finset.univ.image (neg (n:=n))
  let Z := E.image zz
  let A := E.image oz
  let B := E.image zo
  have vTag f (hf : f∈V) : tag f=1 := by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf; exact negTag i
  have zTag f (hf : f∈Z) : tag f=2 := by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf; exact zeroTag e he
  have aTag f (hf : f∈A) : tag f=3 := by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf; exact leftTag e he
  have bTag f (hf : f∈B) : tag f=3 := by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf; exact rightTag e he
  have diffAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro f ha hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp hb
    have h := congrArg signature eq
    simp [sigLeft e (ne e he),sigRight d (ne d hd)] at h
    have ea := sorted e he
    have da := sorted d hd
    obtain ⟨ha,hb⟩ := h
    rw [←ha,←hb] at ea
    exact (lt_asymm ea da)
  have dvz : Disjoint V Z := Finset.disjoint_left.mpr (fun {f} h k => by have := vTag f h; have := zTag f k; omega)
  have dva : Disjoint (V∪Z) A := by
    apply Finset.disjoint_left.mpr
    intro f hx hy
    have := aTag _ hy
    rcases Finset.mem_union.mp hx with h|h
    · have := vTag _ h; omega
    · have := zTag _ h; omega
  have dvb : Disjoint (V∪Z∪A) B := by
    apply Finset.disjoint_left.mpr
    intro f hx hy
    have := bTag _ hy
    rcases Finset.mem_union.mp hx with h|h
    · rcases Finset.mem_union.mp h with h|h
      · have := vTag _ h; omega
      · have := zTag _ h; omega
    · exact Finset.disjoint_left.mp diffAB h hy
  have ct : (target E).card=n+3*E.card := by
    change (V∪Z∪A∪B).card=_
    rw [Finset.card_union_of_disjoint dvb,Finset.card_union_of_disjoint dva,Finset.card_union_of_disjoint dvz]
    simp only [V,Z,A,B,Finset.card_image_of_injective _ negInj,Finset.card_image_of_injOn zeroInj,
      Finset.card_image_of_injOn leftInj,Finset.card_image_of_injOn rightInj,Finset.card_univ,Fintype.card_fin]
    omega
  have disj : Disjoint (target E) (raw E) := by
    apply Finset.disjoint_left.mpr
    intro f ht hr
    have h0 := rawTag _ hr
    change f∈V∪Z∪A∪B at ht
    simp only [Finset.mem_union] at ht
    rcases ht with (((h|h)|h)|h)
    · have := vTag _ h; omega
    · have := zTag _ h; omega
    · have := aTag _ h; omega
    · have := bTag _ h; omega
  have sub : S.image neg ⊆ target E := by
    rintro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    simp [target]
  have drop : target E \ (raw E ∪ S.image neg) = target E \ S.image neg := by
    ext f
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun h => ⟨h.1,fun v => h.2 (Or.inr v)⟩,fun h => ⟨h.1,fun v => v.elim
      (Finset.disjoint_left.mp disj h.1) h.2⟩⟩
  rw [drop,Finset.card_sdiff_of_subset sub,ct,Finset.card_image_of_injective _ negInj]

set_option maxHeartbeats 1000000 in
theorem criterion :
∀ (n : Nat) (E : Finset (Fin n × Fin n)), (∀ e ∈ E, e.1 < e.2) →
  ∀ (S : Finset (Fin n)),
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let F := (Fin n → Bool) → Bool
  let bit := fun (i : Fin n) (x : Fin n → Bool) => x i
  let inv := fun (i : Fin n) (x : Fin n → Bool) => !(x i)
  let eqBit := fun (e : Fin n × Fin n) (x : Fin n → Bool) => x e.1 == x e.2
  let diff := fun (e : Fin n × Fin n) (x : Fin n → Bool) => xor (x e.1) (x e.2)
  let raw : Finset F := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪ E.image eqBit ∪ E.image diff
  let starts := raw ∪ S.image inv
  let demand : Finset F := Finset.univ.image inv ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)
  let hit := ∀ C : Finset (Fin n), C.Nonempty → (∀ e∈E, e.1∈C ↔ e.2∈C) → ∃ i∈C, i∈S
  (demand \ starts).card = n+3*E.card-S.card ∧
  ∀ (L : List F), L.toFinset = starts → ∀ p : Nat,
    (∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length D ∧
      D.output < L.length+D.size ∧ D.size ≤ p ∧
      ∀ f∈demand, ∃ i<L.length+D.size, ∀ x, (D.wires (L.map (fun z => z x))).getD i false = f x) ↔
    hit ∧ n+3*E.card-S.card ≤ p
:= by
  intro n E sorted S
  dsimp only
  have count := countTargets E sorted S
  dsimp only [target,raw,pos,neg,eqBit,xorBit,zz,oz,zo] at count
  constructor
  · convert! count using 0 <;> congr! <;> apply Subsingleton.elim
  intro L h p
  have inputs : L.toFinset = raw E ∪ S.image neg := by
    dsimp only [raw,pos,neg,eqBit,xorBit]
    convert! h using 0 <;> congr! <;> apply Subsingleton.elim
  have bound := exactBudget E S L inputs p
  rw [inputs,countTargets E sorted S] at bound
  dsimp only [fits,sampleFits,target,neg,zz,oz,zo,row,sampleRow,hits] at bound
  convert! bound using 0 <;> congr! <;> apply Subsingleton.elim

end GraphInversionSeeds

-- copied from GraphSeedSamples
namespace GraphSeedSamples

open Classical CircuitLowerBounds MetaComplexity FiniteGateBank

abbrev Word (n : Nat) := Finset (Fin n)
abbrev Test (n : Nat) := Word n → Bool

def row (L : List (Test n)) (x : Word n) := L.map (fun f => f x)
def ordered (L : List (Test n)) (x y : Word n) := ∀ f∈L, f x=true → f y=true

def fits (A : Finset (Word n)) (L : List (Test n)) (T : Finset (Test n)) :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output<L.length+C.size ∧
    ∀ f∈T, ∃ j<L.length+C.size, ∀ x∈A, (C.wires (row L x)).getD j false=f x

private theorem everyList {X J : Type} {w : Nat} {r : X → List Bool}
    (width : ∀ x,(r x).length=w) (p : Net w) (one : p.has r (fun _ => true))
    (l : List J) (f : J → X → Bool) (live : ∀ i∈l,p.has r (f i)) :
    ∃ q, Grow r p q l.length 0 ∧ q.has r (fun x => l.all (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,one⟩
  | cons i l ih =>
    obtain ⟨q,g,old⟩ := ih (fun j hj => live j (by simp [hj]))
    obtain ⟨s,k,out⟩ := binary width q _ _ (g.1 _ (live i (by simp))) old true
    exact ⟨s,chain g k,by simpa [List.all_cons] using out⟩

private theorem interpolation (A : Finset (Word n)) (L : List (Test n)) (T : Finset (Test n))
    (zero : (fun _ => false)∈L) (one : (fun _ => true)∈L) :
    fits A L T ↔ ∀ x∈A, ∀ y∈A, ordered L x y → ∀ f∈T, f x=true → f y=true := by
  constructor
  · rintro ⟨C,mono,_,_,get⟩ x hx y hy ord f hf fv
    obtain ⟨j,_,val⟩ := get f hf
    have le : LMW.LeL (row L x) (row L y) := by
      intro i
      by_cases h : i<L.length
      · rw [List.getD_eq_getElem _ _ (by simpa [row] using h : i<(row L x).length),
          List.getD_eq_getElem _ _ (by simpa [row] using h : i<(row L y).length)]
        simpa [row] using ord L[i] (List.getElem_mem h)
      · simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
    have imp := LMW.wires_mono C (fun g hg => (mono g hg).1) _ _ (by simp [row]) le j
    rw [val x hx,val y hy] at imp
    exact imp fv
  · intro mono
    let r := fun x : A => row L x.val
    have width (x : A) : (r x).length=L.length := by simp [r,row]
    let p := empty L.length
    have inp (f : Test n) (hf : f∈L) : p.has r (fun x => f x.val) := by
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hf
      refine ⟨i,by simpa [p,empty] using hi,?_⟩
      intro x
      change (row L x.val).getD i false = f x.val
      rw [List.getD_eq_getElem _ _ (by simpa [row] using hi)]
      simpa [row] using congrFun he x.val
    let U := A.toList
    let term := fun (x : Word n) (y : A) => (L.filter (fun f => f x)).all (fun f => f y.val)
    have termIff (x : Word n) (y : A) : term x y=true ↔ ordered L x y := by
      simp only [term,ordered,List.all_eq_true,List.mem_filter,and_imp]
    obtain ⟨q,cq,allTerms⟩ := batch (raw:=r) p U term L.length 0 (by
      intro x _ net keep
      obtain ⟨s,gs,out⟩ := everyList width net (keep _ (inp _ one)) (L.filter (fun f => f x))
        (fun f y => f y.val) (fun f hf => keep _ (inp f (List.mem_filter.mp hf).1))
      exact ⟨s,allowance gs (List.length_filter_le ..),out⟩)
    obtain ⟨s,cs,allOut⟩ := batch (raw:=r) q T.toList (fun f (x : A) => f x.val) U.length 0 (by
      intro f hf net keep
      obtain ⟨v,gv,out⟩ := anyList width net (keep _ (cq.1 _ (inp _ zero))) (U.filter f) term
        (fun x hx => keep _ (allTerms x (List.mem_filter.mp hx).1))
      refine ⟨v,allowance gv (List.length_filter_le ..),?_⟩
      have eq : (fun y : A => (U.filter f).any (fun x => term x y)) = fun y => f y.val := by
        funext y
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨x,hx,holds⟩
          obtain ⟨a,b⟩ := List.mem_filter.mp hx
          exact mono x (by simpa [U] using a) y.val y.property ((termIff x y).mp holds) f
            (by simpa using hf) b
        · intro b
          exact ⟨y.val,List.mem_filter.mpr ⟨by simpa [U] using y.property,b⟩,
            (termIff _ _).mpr (fun _ _ => id)⟩
      exact eq ▸ out)
    let C : Circuit := ⟨s.gates,0⟩
    have cost : s.cost=0 := by rw [cs.2.2,cq.2.2]; simp [p,empty,Net.cost,NotBracket.notCount]
    have no : (C.gates.filter (fun g => decide (g.op=GateOp.not)))=[] := by
      apply List.length_eq_zero_iff.mp
      simpa [C,Net.cost,NotBracket.notCount] using cost
    refine ⟨C,?_,s.readsBack,by have := List.length_pos_of_mem zero; change 0<L.length+_; omega,?_⟩
    · intro g hg
      have ops := s.fan g hg
      have notGate : g.op≠GateOp.not := by
        intro h
        have m : g∈C.gates.filter (fun t => decide (t.op=GateOp.not)) := by simp [hg,h]
        rw [no] at m
        simp at m
      simpa [Set.mem_insert_iff,Set.mem_singleton_iff,notGate] using ops
    · intro f hf
      obtain ⟨j,hj,h⟩ := allOut f (by simpa using hf)
      exact ⟨j,hj,fun x hx => h ⟨x,hx⟩⟩

abbrev Edge (n : Nat) := Fin n × Fin n
def bit (i : Fin n) (x : Word n) := decide (i∈x)
def inv (i : Fin n) (x : Word n) := decide (i∉x)
def same (e : Edge n) (x : Word n) := decide (e.1∈x ↔ e.2∈x)
def cross (e : Edge n) (x : Word n) := !(same e x)

noncomputable def bank (E : Finset (Edge n)) (S : Word n) : Finset (Test n) :=
  {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪ E.image same ∪ E.image cross ∪ S.image inv

def closed (E : Finset (Edge n)) (V : Word n) := ∀ e∈E, e.1∈V ↔ e.2∈V

private theorem orderIff (E : Finset (Edge n)) (S x y : Word n) :
    ordered (bank E S).toList x y ↔ x⊆y ∧ closed E (y\x) ∧ Disjoint (y\x) S := by
  classical
  constructor
  · intro ord
    have raw (f) (hf : f∈bank E S) := ord f (by simpa using hf)
    have sub : x⊆y := by
      intro i hi
      exact of_decide_eq_true (raw (bit i) (by simp [bank]) (by simpa [bit] using hi))
    refine ⟨sub,?_,?_⟩
    · intro e he
      have a := raw (same e) (by simp only [bank,Finset.mem_union]; exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ he))))
      have b := raw (cross e) (by simp only [bank,Finset.mem_union]; exact Or.inl (Or.inr (Finset.mem_image_of_mem _ he)))
      have s := @sub e.1
      have t := @sub e.2
      simp [same,cross] at a b
      simp only [Finset.mem_sdiff]
      tauto
    · apply Finset.disjoint_left.mpr
      intro i hi hs
      have a := raw (inv i) (by simp only [bank,Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ hs))
      have p := Finset.mem_sdiff.mp hi
      simpa [inv,p.1,p.2] using a
  · rintro ⟨sub,c,d⟩ f hf
    have h : f∈bank E S := by simpa using hf
    simp only [bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,
      Finset.mem_univ,true_and] at h
    rcases h with (((((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)|⟨i,hi,rfl⟩)
    · exact id
    · exact id
    · simpa [bit] using @sub i
    · have a := c e he
      have s := @sub e.1
      have t := @sub e.2
      simp only [Finset.mem_sdiff] at a
      simp [same]
      tauto
    · have a := c e he
      have s := @sub e.1
      have t := @sub e.2
      simp only [Finset.mem_sdiff] at a
      simp [cross,same]
      tauto
    · simp [inv]
      intro hx hy
      exact Finset.disjoint_left.mp d (Finset.mem_sdiff.mpr ⟨hy,hx⟩) hi

def detects (A : Finset (Word n)) (E : Finset (Edge n)) (S : Word n) :=
  ∀ x∈A, ∀ y∈A, x⊆y → closed E (y\x) → Disjoint (y\x) S → y=x

private theorem fitIff (A : Finset (Word n)) (E : Finset (Edge n)) (S : Word n)
    (T : Finset (Test n)) (required : ∀ i, inv i∈T) :
    fits A (bank E S).toList T ↔ detects A E S := by
  rw [interpolation A _ T (by simp [bank]) (by simp [bank])]
  constructor
  · intro can x hx y hy sub c d
    have ord := (orderIff E S x y).mpr ⟨sub,c,d⟩
    apply Finset.Subset.antisymm _ sub
    intro i hi
    by_contra h
    have v := can x hx y hy ord (inv i) (required i) (by simp [inv,h])
    simpa [inv,hi] using v
  · intro det x hx y hy ord f _ fx
    obtain ⟨sub,c,d⟩ := (orderIff E S x y).mp ord
    rw [det x hx y hy sub c d]
    exact fx

private theorem edgesBound {I : Type} [DecidableEq I] (D : Finset I) (A : Finset (Finset I))
    (nonempty : A.Nonempty)
    (edges : ∀ j∈D, ∃ x∈A, j∉x ∧ insert j x∈A) : D.card+1≤A.card := by
  classical
  induction D using Finset.induction_on generalizing A with
  | empty => simpa using Finset.card_pos.mpr nonempty
  | @insert j D hj ih =>
    let erase := fun u : Finset I => u.erase j
    obtain ⟨w,hw,miss,hw'⟩ := edges j (Finset.mem_insert_self ..)
    have collide : erase w=erase (insert j w) := by simp [erase,miss]
    have smaller : (A.image erase).card < A.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro eq
      have k := (Finset.card_image_iff.mp eq) hw hw' collide
      exact miss (k.symm ▸ Finset.mem_insert_self ..)
    have bound := ih (A.image erase) (nonempty.image _) (by
      intro i hi
      have neq : i≠j := fun h => hj (h ▸ hi)
      obtain ⟨x,hx,absent,mem⟩ := edges i (Finset.mem_insert_of_mem hi)
      refine ⟨erase x,Finset.mem_image_of_mem _ hx,by simp [erase,absent],?_⟩
      have eq : erase (insert i x)=insert i (erase x) := by ext z; simp [erase]; grind
      exact eq ▸ Finset.mem_image_of_mem _ mem)
    rw [Finset.card_insert_of_notMem hj]
    omega

noncomputable def block (color : Fin n → Fin c) (j : Fin c) : Word n :=
  Finset.univ.filter (fun i => color i=j)
def cover (color : Fin n → Fin c) (S : Word n) := ∀ j, ∃ i∈S, color i=j
def tested (A : Finset (Word n)) (color : Fin n → Fin c) :=
  ∀ j, ∃ x∈A, Disjoint x (block color j) ∧ x∪block color j∈A

def preserves (A : Finset (Word n)) (E : Finset (Edge n)) (color : Fin n → Fin c)
    (T : Finset (Test n)) :=
  ∀ S, fits A (bank E S).toList T ↔ cover color S

private theorem sampleIff (color : Fin n → Fin c) (onto : Function.Surjective color)
    (E : Finset (Edge n))
    (classes : ∀ V, closed E V ↔ ∀ i k, color i=color k → (i∈V ↔ k∈V))
    (T : Finset (Test n)) (required : ∀ i, inv i∈T) (A : Finset (Word n)) :
    preserves A E color T ↔ tested A color := by
  constructor
  · intro keeps j
    let B := block color j
    let S := Finset.univ\B
    have missed : ¬cover color S := by
      intro cov
      obtain ⟨i,hi,e⟩ := cov j
      simpa [S,B,block,e] using hi
    have fail := fun h => missed ((keeps S).mp ((fitIff A E S T required).mpr h))
    change ¬detects A E S at fail
    unfold detects at fail
    push_neg at fail
    obtain ⟨x,hx,y,hy,sub,cl,d,ne⟩ := fail
    obtain ⟨i,hi⟩ : (y\x).Nonempty := by
      by_contra! h
      exact ne (Finset.Subset.antisymm (fun k hk => by
        by_contra missing
        have m := Finset.mem_sdiff.mpr ⟨hk,missing⟩
        rw [h] at m
        exact Finset.notMem_empty _ m) sub)
    have inside (k) (hk : k∈y\x) : color k=j := by
      by_contra neq
      exact Finset.disjoint_left.mp d hk (by simp [S,B,block,neq])
    have diff : y\x=B := by
      ext k
      constructor
      · intro hk
        simpa [B,block] using inside k hk
      · intro hk
        have eq : color k=j := by simpa [B,block] using hk
        exact ((classes _).mp cl i k ((inside i hi).trans eq.symm)).mp hi
    refine ⟨x,hx,?_,?_⟩
    · change Disjoint x B
      rw [←diff]
      exact Finset.disjoint_sdiff
    · have together : x∪B=y := by rw [←diff]; ext k; simp; grind
      change x∪B∈A
      rwa [together]
  · intro supports S
    rw [fitIff A E S T required]
    constructor
    · intro det j
      by_contra! absent
      obtain ⟨x,hx,d,hi⟩ := supports j
      let B := block color j
      have diff : (x∪B)\x=B := by
        ext v
        have guard : v∈x → v∈B → False := fun h k => Finset.disjoint_left.mp d h k
        simp only [Finset.mem_sdiff,Finset.mem_union]
        change (v∈x ∨ v∈B) ∧ v∉x ↔ v∈B
        grind
      have cl : closed E B := (classes _).mpr (by intro i k eq; simp [B,block,eq])
      have miss : Disjoint B S := Finset.disjoint_left.mpr (by
        intro i he hs
        exact absent i hs (by simpa [B,block] using he))
      have eq := det x hx (x∪B) hi Finset.subset_union_left (by rwa [diff]) (by rwa [diff])
      obtain ⟨i,eqi⟩ := onto j
      have bi : i∈B := by simp [B,block,eqi]
      have inside : i∈x∪B := Finset.mem_union_right _ bi
      exact Finset.disjoint_left.mp d (eq ▸ inside) bi
    · intro hit x _ y _ sub cl dis
      apply Finset.Subset.antisymm _ sub
      intro i hi
      by_contra missing
      have mem : i∈y\x := Finset.mem_sdiff.mpr ⟨hi,missing⟩
      obtain ⟨k,hk,eq⟩ := hit (color i)
      exact Finset.disjoint_left.mp dis (((classes _).mp cl i k eq.symm).mp mem) hk

private theorem leastSample (color : Fin n → Fin c) (onto : Function.Surjective color)
    (A : Finset (Word n)) (full : tested A color) (pos : 0<c) : c+1≤A.card := by
  classical
  choose representative rep using onto
  let project := fun x : Word n => Finset.univ.filter (fun j : Fin c => representative j∈x)
  let P := A.image project
  obtain ⟨w,hw,_,_⟩ := full (⟨0,pos⟩ : Fin c)
  have bound := edgesBound (Finset.univ : Finset (Fin c)) P ⟨_,Finset.mem_image_of_mem _ hw⟩ (by
    intro j _
    obtain ⟨x,hx,d,both⟩ := full j
    have reprB : representative j∈block color j := by simp [block,rep]
    have out : representative j∉x := fun h => Finset.disjoint_left.mp d h reprB
    refine ⟨project x,Finset.mem_image_of_mem _ hx,by simp [project,out],?_⟩
    have eq : project (x∪block color j)=insert j (project x) := by
      ext k
      simp [project,block,rep,or_comm]
    exact eq ▸ Finset.mem_image_of_mem _ both)
  exact (by simpa using bound : c+1≤P.card).trans Finset.card_image_le

private theorem star (color : Fin n → Fin c) :
    ∃ A : Finset (Word n), A.card≤c+1 ∧ tested A color := by
  classical
  let A := insert ∅ (Finset.univ.image (block color))
  refine ⟨A,?_,?_⟩
  · have h := Finset.card_insert_le (∅ : Word n) (Finset.univ.image (block color))
    have b : (Finset.univ.image (block color)).card≤c := Finset.card_image_le.trans (by simp)
    exact h.trans (by omega)
  · intro j
    exact ⟨∅,by simp [A],by simp,by simp [A]⟩

theorem criterion :
∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  Function.Surjective color →
  (∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
    ∀ i j, color i=color j → (i∈V ↔ j∈V)) →
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i∈x)
  let inv := fun (i : Fin n) (x : W) => decide (i∉x)
  let same := fun (e : Fin n × Fin n) (x : W) => decide (e.1∈x ↔ e.2∈x)
  let bank := fun S : W => (({fun _ : W => false,fun _ : W => true} : Finset (W → Bool)) ∪
    Finset.univ.image bit ∪ E.image same ∪ E.image (fun e x => !(same e x)) ∪ S.image inv).toList
  let B := fun j : Fin c => Finset.univ.filter (fun i => color i=j)
  ∀ T : Finset (W → Bool), (∀ i, inv i∈T) →
    let keeps := fun A : Finset W => ∀ S : W,
      (∃ D : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (bank S).length D ∧
        D.output < (bank S).length+D.size ∧ ∀ f∈T, ∃ j<(bank S).length+D.size,
          ∀ x∈A, (D.wires ((bank S).map (fun g => g x))).getD j false=f x) ↔
      ∀ j, ∃ i∈S, color i=j
    (∀ A, keeps A ↔ ∀ j, ∃ x∈A, Disjoint x (B j) ∧ x∪B j∈A) ∧
    (∃ A, keeps A ∧ A.card=(if c=0 then 0 else c+1) ∧ ∀ A', keeps A' → A.card≤A'.card)
:= by
  classical
  intro n c E color onto classes
  dsimp only
  intro T req
  change (∀ A, preserves A E color T ↔ tested A color) ∧
    ∃ A, preserves A E color T ∧ A.card=(if c=0 then 0 else c+1) ∧
      ∀ A', preserves A' E color T → A.card≤A'.card
  have iff := sampleIff color onto E classes T req
  refine ⟨iff,?_⟩
  by_cases h : c=0
  · subst c
    exact ⟨∅,(iff _).mpr (fun j => Fin.elim0 j),by simp,by simp⟩
  · have pos : 0<c := Nat.pos_of_ne_zero h
    obtain ⟨A,sz,ok⟩ := star color
    have lo := leastSample color onto A ok pos
    exact ⟨A,(iff _).mpr ok,by simp [h]; omega,
      fun A' hA => sz.trans (leastSample color onto _ ((iff _).mp hA) pos)⟩

end GraphSeedSamples

-- copied from GraphPriceCalibration
namespace GraphPriceCalibration

noncomputable section

open Classical GraphInversionSeeds CircuitLowerBounds MetaComplexity

abbrev Rows (m n : Nat) := Fin m → Fin n → Bool
abbrev Trace (m : Nat) := Fin m → Bool
abbrev proj (x : Rows m n) (f : F n) : Trace m := fun k => f (x k)
abbrev R (x : Rows m n) (E : Finset (Edge n)) := (raw E).image (proj x)
abbrev T (x : Rows m n) (E : Finset (Edge n)) := (target E).image (proj x)
abbrev N (x : Rows m n) (S : Finset (Fin n)) := S.image fun i => proj x (neg i)
abbrev bank (x : Rows m n) (E : Finset (Edge n)) (S : Finset (Fin n)) := R x E ∪ N x S
abbrev price (x : Rows m n) (E : Finset (Edge n)) (S : Finset (Fin n)) :=
  ((T x E) \ bank x E S).card
def serves (color : Fin n → Fin c) (S : Finset (Fin n)) := ∀ j, ∃ i∈S, color i=j
def classes (E : Finset (Edge n)) (color : Fin n → Fin c) := ∀ V : Finset (Fin n),
  (∀ e∈E, e.1∈V ↔ e.2∈V) ↔ ∀ i k, color i=color k → (i∈V ↔ k∈V)
def pure (x : Rows m n) (color : Fin n → Fin c) := ∀ j, ∃ a b,
  (∀ i, color i=j → x a i=false ∧ x b i=true) ∧ (∀ i, color i≠j → x a i=x b i)

private theorem reach (part : classes E color) (h : serves color S) : hits E S := by
  intro V hv closed
  obtain ⟨i,hi⟩ := hv
  obtain ⟨k,hk,eq⟩ := h (color i)
  exact ⟨k,((part _).mp closed i k eq.symm).mp hi,hk⟩

private theorem build (x : Rows m n) (E : Finset (Edge n)) (S : Finset (Fin n))
    (L : List (Trace m)) (inputs : L.toFinset=bank x E S) (h : hits E S) :
    sampleFits L (T x E) (price x E S) := by
  classical
  have occupied : (bank x E S).Nonempty := ⟨_,Finset.mem_union_left _
    (Finset.mem_image_of_mem (proj x) (show (fun _ => false)∈raw E by simp [raw]))⟩
  have len : 0<L.length := by
    rw [←inputs] at occupied
    obtain ⟨f,hf⟩ := occupied
    exact List.length_pos_of_mem (List.mem_toFinset.mp hf)
  apply (by simpa only [inputs] using tightBuild L (T x E) len)
  intro U known stable
  let V := (raw E ∪ target E).filter (fun f => proj x f∈U)
  have base : raw E ⊆ V := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hf,
      known (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))⟩
  have seeds : ∀ i∈S, neg i∈V := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp [target]),
      known (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))⟩
  have doneT := grow E S (target E) V h base (by rfl) seeds (by
    rintro f hf ⟨a,ha,b,hb,op⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hf,
      stable _ (Finset.mem_image_of_mem _ hf) ⟨proj x a,(Finset.mem_filter.mp ha).2,
        proj x b,(Finset.mem_filter.mp hb).2,?_⟩⟩
    rcases op with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl)
  intro g hg
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
  exact (Finset.mem_filter.mp (doneT hf)).2

private theorem pureOrder (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (part : classes E color) (j : Fin c) {a b : Fin m}
    (flips : ∀ i, color i=j → x a i=false ∧ x b i=true)
    (fixed : ∀ i, color i≠j → x a i=x b i) :
    ∀ f∈R x E, f a=true → f b=true := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  have edge (e) (he : e∈E) : color e.1=color e.2 := by
    let V := Finset.univ.filter (fun i => color i=color e.2)
    have closed := (part V).mpr (by intro i k eq; simp [V,eq])
    simpa [V] using (closed e he).mpr (by simp [V])
  simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_image,Finset.mem_univ,true_and] at hg
  rcases hg with ((((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)
  · exact id
  · exact id
  · by_cases h : color i=j
    · simp [proj,pos,(flips i h).1]
    · simp [proj,pos,fixed i h]
  · by_cases h : color e.2=j
    · have k := (edge e he).trans h
      simp [proj,eqBit,(flips e.1 k).1,(flips e.1 k).2,(flips e.2 h).1,(flips e.2 h).2]
    · have k : color e.1≠j := by simpa [edge e he] using h
      simp [proj,eqBit,fixed e.1 k,fixed e.2 h]
  · by_cases h : color e.2=j
    · have k := (edge e he).trans h
      simp [proj,xorBit,(flips e.1 k).1,(flips e.2 h).1]
    · have k : color e.1≠j := by simpa [edge e he] using h
      simp [proj,xorBit,fixed e.1 k,fixed e.2 h]

private theorem physical (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (onto : Function.Surjective color) (part : classes E color) (w : pure x color)
    (S : Finset (Fin n)) (L : List (Trace m)) (inputs : L.toFinset=bank x E S) (p : Nat) :
    sampleFits L (T x E) p ↔ serves color S ∧ price x E S≤p := by
  constructor
  · intro fit
    refine ⟨?_,by simpa only [inputs] using countMissing L (T x E) fit⟩
    intro j
    by_contra! missed
    obtain ⟨a,b,flip,fixed⟩ := w j
    have rawOrd := pureOrder x color E part j flip fixed
    obtain ⟨C,mono,_,_,_,all⟩ := fit
    have ord : LMW.LeL (sampleRow L a) (sampleRow L b) := by
      intro k
      by_cases hk : k<L.length
      · rw [List.getD_eq_getElem _ _ (by simpa [sampleRow] using hk : k<(sampleRow L a).length),
            List.getD_eq_getElem _ _ (by simpa [sampleRow] using hk : k<(sampleRow L b).length)]
        simp only [sampleRow,List.getElem_map]
        have mem : L[k]∈bank x E S := inputs ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
        rcases Finset.mem_union.mp mem with hr|hs
        · exact rawOrd _ hr
        · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hs
          rw [←eq]; simp [proj,neg,fixed i (missed i hi)]
      · simp [sampleRow,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hk)]
    obtain ⟨i,hi⟩ := onto j
    obtain ⟨k,_,read⟩ := all (proj x (neg i)) (Finset.mem_image_of_mem _ (by simp [target]))
    have imp := LMW.wires_mono C (fun g hg => (mono g hg).1) _ _
      (by simp [sampleRow]) ord k
    rw [read a,read b] at imp
    simp [proj,neg,(flip i hi).1,(flip i hi).2] at imp
  · rintro ⟨cover,le⟩
    obtain ⟨C,hm,hr,ho,sz,hf⟩ := build x E S L inputs (reach part cover)
    exact ⟨C,hm,hr,ho,sz.trans le,hf⟩

private theorem ordinary (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (part : classes E color) (w : pure x color) (i : Fin n) : proj x (neg i)∉R x E := by
  intro rawMem
  obtain ⟨a,b,flip,fixed⟩ := w (color i)
  have imp := pureOrder x color E part (color i) flip fixed _ rawMem
  simp [proj,neg,(flip i rfl).1,(flip i rfl).2] at imp

private theorem traceSum (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (part : classes E color) (w : pure x color) (S : Finset (Fin n)) :
    price x E S + (N x S).card = ((T x E)\R x E).card := by
  let P := (T x E)\R x E
  have sub : N x S ⊆ P := by
    rintro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (by simp [target]),ordinary x color E part w i⟩
  have eq : ((T x E)\bank x E S) = P\N x S := by
    ext f
    simp only [P,bank,Finset.mem_sdiff,Finset.mem_union]; tauto
  unfold price
  rw [eq,Finset.card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (Finset.card_le_card sub)

private theorem seedCard (x : Rows m n) (color : Fin n → Fin c) (w : pure x color)
    (K : Finset (Fin n)) (inj : Set.InjOn color K) : (N x K).card=K.card := by
  apply Finset.card_image_of_injOn
  intro i hi k hk eq
  apply inj hi hk
  by_contra ne
  obtain ⟨a,b,flip,fixed⟩ := w (color i)
  have v := fixed k (Ne.symm ne)
  have aeq := congrFun eq a
  have beq := congrFun eq b
  simp only [proj,neg,(flip i rfl).1,(flip i rfl).2,Bool.not_false,Bool.not_true,v] at aeq beq
  grind

private theorem fullBound (x : Rows m n) (E : Finset (Edge n)) (sorted : ∀ e∈E,e.1<e.2)
    (S : Finset (Fin n)) : price x E S≤n+3*E.card-S.card := by
  let full := target E \ (raw E ∪ S.image neg)
  have inc : T x E \ bank x E S ⊆ full.image (proj x) := by
    intro f hf
    obtain ⟨ht,absent⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_image_of_mem
    refine Finset.mem_sdiff.mpr ⟨hg,?_⟩
    intro present
    apply absent
    rcases Finset.mem_union.mp present with hr|hs
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans
    (le_of_eq (countTargets E sorted S)))

private theorem calibrate (x : Rows m n) (color : Fin n → Fin c) (E : Finset (Edge n))
    (sorted : ∀ e∈E,e.1<e.2) (part : classes E color) (w : pure x color)
    (K : Finset (Fin n)) (one : ∀ j, ∃! i, i∈K ∧ color i=j)
    (L : Finset (Fin n) → List (Trace m)) (inputs : ∀ S, (L S).toFinset=bank x E S) :
    (∀ S p, sampleFits (L S) (T x E) p ↔ serves color S ∧ price x E S≤p) ∧
    (∀ S, price x E S+(N x S).card=price x E K+K.card) ∧
    ((∀ p, sampleFits (L K) (T x E) p ↔ n+3*E.card-K.card≤p) ↔
     ∀ S p, sampleFits (L S) (T x E) p ↔ serves color S ∧ n+3*E.card-S.card≤p) := by
  have cov : serves color K := fun j => by
    obtain ⟨i,hi,_⟩ := one j
    exact ⟨i,hi⟩
  have onto : Function.Surjective color := fun j => by
    obtain ⟨i,_,eq⟩ := cov j
    exact ⟨i,eq⟩
  have inj : Set.InjOn color K := by
    intro i hi k hk eq
    exact (one (color k)).unique ⟨hi,eq⟩ ⟨hk,rfl⟩
  have phys := fun S => physical x color E onto part w S (L S) (inputs S)
  have identity (S) : price x E S+(N x S).card=price x E K+K.card := by
    rw [←seedCard x color w K inj,traceSum x color E part w,traceSum x color E part w]
  refine ⟨phys,identity,?_⟩
  constructor
  · intro anchor S p
    have lb := (anchor (price x E K)).mp ((phys K _).mpr ⟨cov,le_rfl⟩)
    have kb : K.card≤n := Finset.card_le_univ K |>.trans (by simp)
    have ub := fullBound x E sorted S
    have cnt : (N x S).card≤S.card := Finset.card_image_le
    have eq := identity S
    have exactPrice : price x E S=n+3*E.card-S.card := by omega
    rw [phys,exactPrice]
  · intro all p
    simpa [cov] using all K p

theorem criterion :
∀ (n m c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c) (x : Fin m → Fin n → Bool),
  (∀ e∈E, e.1<e.2) →
  (∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
    ∀ i k, color i=color k → (i∈V ↔ k∈V)) →
  (∀ j, ∃ a b, (∀ i, color i=j → x a i=false ∧ x b i=true) ∧
    (∀ i, color i≠j → x a i=x b i)) →
  ∀ K : Finset (Fin n), (∀ j, ∃! i, i∈K ∧ color i=j) →
  let F := (Fin n → Bool) → Bool
  let inv := fun (i : Fin n) (v : Fin n → Bool) => !(v i)
  let project := fun (f : F) (k : Fin m) => f (x k)
  let raw : Finset F := {fun _ => false,fun _ => true} ∪ Finset.univ.image (fun i v => v i) ∪
    E.image (fun e v => v e.1 == v e.2) ∪ E.image (fun e v => xor (v e.1) (v e.2))
  let targets : Finset F := Finset.univ.image inv ∪ E.image (fun e v => !(v e.1) && !(v e.2)) ∪
    E.image (fun e v => v e.1 && !(v e.2)) ∪ E.image (fun e v => !(v e.1) && v e.2)
  let demand := targets.image project
  let seeds := fun S : Finset (Fin n) => S.image (fun i => project (inv i))
  let bank := fun S => raw.image project ∪ seeds S
  let cost := fun S => (demand \ bank S).card
  let cover := fun (S : Finset (Fin n)) => ∀ j, ∃ i∈S, color i=j
  ∀ (inputs : Finset (Fin n) → List (Fin m → Bool)), (∀ S, (inputs S).toFinset=bank S) →
  let fits := fun S p =>
    let L := inputs S
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length D ∧ D.output<L.length+D.size ∧ D.size≤p ∧
      ∀ f∈demand, ∃ i<L.length+D.size, ∀ k, (D.wires (L.map (fun g => g k))).getD i false=f k
  (∀ S p, fits S p ↔ cover S ∧ cost S≤p) ∧
  (∀ S, cost S+(seeds S).card=cost K+K.card) ∧
  ((∀ p, fits K p ↔ n+3*E.card-K.card≤p) ↔ ∀ S p, fits S p ↔ cover S ∧ n+3*E.card-S.card≤p)
:= by
  intro n m c E color x sorted part pairs K one
  dsimp only
  intro inputs bankEq
  exact calibrate x color E sorted part pairs K one inputs bankEq

end

end GraphPriceCalibration

-- copied from GraphSampleDistance
namespace GraphSampleDistance

noncomputable section
open Classical GraphInversionSeeds GraphPriceCalibration CircuitLowerBounds MetaComplexity

abbrev W (n : Nat) := Finset (Fin n)
abbrev asWord (f : F n) (u : W n) := f (fun i => decide (i ∈ u))
abbrev req (E : Finset (Edge n)) := (target E).image asWord
abbrev wire (E : Finset (Edge n)) (S : W n) := (GraphSeedSamples.bank E S).toList

def fitsAt (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) (p : Nat) :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack (wire E S).length C ∧
    C.output < (wire E S).length+C.size ∧ C.size≤p ∧ ∀ f∈req E, ∃ j<(wire E S).length+C.size,
      ∀ u∈A, (C.wires ((wire E S).map (fun g => g u))).getD j false=f u

def keeps (A : Finset (W n)) (E : Finset (Edge n)) (color : Fin n → Fin c) :=
  ∀ S p, fitsAt A E S p ↔ GraphSeedSamples.cover color S ∧ n+3*E.card-S.card≤p

private theorem unbounded (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) :
    GraphSeedSamples.fits A (wire E S) (req E) ↔ ∃ p, fitsAt A E S p := by
  constructor
  · rintro ⟨C,hm,hr,ho,hw⟩
    exact ⟨C.size,C,hm,hr,ho,le_rfl,hw⟩
  · rintro ⟨_,C,hm,hr,ho,_,hw⟩
    exact ⟨C,hm,hr,ho,hw⟩

private theorem asNeg (i : Fin n) : asWord (neg i) = GraphSeedSamples.inv i := by
  funext u
  simp [asWord,neg,GraphSeedSamples.inv]
private theorem asEq (e : Edge n) : asWord (eqBit e) = GraphSeedSamples.same e := by
  funext u
  by_cases a : e.1∈u <;> by_cases b : e.2∈u <;> simp [asWord,eqBit,GraphSeedSamples.same,a,b]
private theorem asXor (e : Edge n) : asWord (xorBit e) = GraphSeedSamples.cross e := by
  funext u
  by_cases a : e.1∈u <;> by_cases b : e.2∈u <;> simp [asWord,xorBit,GraphSeedSamples.cross,GraphSeedSamples.same,a,b]

private theorem wordBank (E : Finset (Edge n)) (S : W n) :
    GraphSeedSamples.bank E S = (raw E ∪ S.image neg).image asWord := by
  classical
  simp [GraphSeedSamples.bank,raw,Finset.image_union,Finset.image_image,Function.comp_def,
    asNeg,asEq,asXor]
  rfl

private theorem shape (E : Finset (Edge n)) (sorted : ∀ e∈E, e.1<e.2) :
    (target E).card = n+3*E.card := by
  classical
  have upper (X Y : Finset (F n)) := Finset.card_union_le X Y
  have a := upper (Finset.univ.image neg) (E.image zz)
  have b := upper (Finset.univ.image neg ∪ E.image zz) (E.image oz)
  have d := upper (Finset.univ.image neg ∪ E.image zz ∪ E.image oz) (E.image zo)
  have h1 := Finset.card_image_le (s:=E) (f:=zz)
  have h2 := Finset.card_image_le (s:=E) (f:=oz)
  have h3 := Finset.card_image_le (s:=E) (f:=zo)
  have hi := Finset.card_image_le (s:=(Finset.univ : Finset (Fin n))) (f:=neg)
  simp only [Finset.card_univ,Fintype.card_fin] at hi
  have lo := Finset.card_le_card (show target E \ raw E ⊆ target E from Finset.sdiff_subset)
  have eq := countTargets E sorted ∅
  simp only [Finset.image_empty,Finset.union_empty,Finset.card_empty,Nat.sub_zero] at eq
  unfold target at lo eq ⊢
  omega

private def enum (A : Finset (W n)) : Fin A.card ≃ A :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card A = A.card)).symm
private abbrev words (A : Finset (W n)) (k : Fin A.card) := (enum A k).val
private abbrev xrow (A : Finset (W n)) (k : Fin A.card) (i : Fin n) := decide (i∈words A k)
private abbrev readWord (A : Finset (W n)) (f : W n → Bool) (k : Fin A.card) := f (words A k)
private abbrev lines (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) :=
  (wire E S).map (readWord A)

private theorem inputs (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) :
    (lines A E S).toFinset = GraphPriceCalibration.bank (xrow A) E S := by
  classical
  ext v
  simp only [lines,wire,List.mem_toFinset,List.mem_map,Finset.mem_toList,wordBank,
    Finset.mem_image,Finset.mem_union,GraphPriceCalibration.bank]
  constructor
  · rintro ⟨h,⟨f,hf,rfl⟩,rfl⟩
    rcases hf with hr|⟨i,hi,rfl⟩
    · exact Or.inl ⟨f,hr,rfl⟩
    · exact Or.inr ⟨i,hi,rfl⟩
  · rintro (⟨f,hr,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨asWord f,⟨f,Or.inl hr,rfl⟩,rfl⟩
    · exact ⟨asWord (neg i),⟨_,Or.inr ⟨i,hi,rfl⟩,rfl⟩,rfl⟩

private theorem fitEq (A : Finset (W n)) (E : Finset (Edge n)) (S : W n) (p : Nat) :
    fitsAt A E S p ↔ sampleFits (lines A E S) (T (xrow A) E) p := by
  classical
  simp only [fitsAt,sampleFits,lines,List.length_map,sampleRow,List.map_map,Function.comp_def]
  constructor
  · rintro ⟨C,hm,hr,ho,hs,h⟩
    refine ⟨C,hm,hr,ho,hs,?_⟩
    rintro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j,hj,v⟩ := h _ (Finset.mem_image_of_mem asWord hf)
    exact ⟨j,hj,fun k => v _ (enum A k).property⟩
  · rintro ⟨C,hm,hr,ho,hs,h⟩
    refine ⟨C,hm,hr,ho,hs,?_⟩
    rintro g hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j,hj,v⟩ := h _ (Finset.mem_image_of_mem (proj (xrow A)) hf)
    refine ⟨j,hj,?_⟩
    intro u hu
    obtain ⟨k,hk⟩ := (enum A).surjective ⟨u,hu⟩
    have val := v k
    change (C.wires ((wire E S).map (fun g => g (enum A k).val))).getD j false =
      asWord f (enum A k).val at val
    simpa only [hk] using val

private theorem pureOfTested (A : Finset (W n)) (color : Fin n → Fin c)
    (h : GraphSeedSamples.tested A color) : pure (xrow A) color := by
  intro j
  obtain ⟨u,hu,dis,high⟩ := h j
  obtain ⟨a,ha⟩ := (enum A).surjective ⟨u,hu⟩
  obtain ⟨b,hb⟩ := (enum A).surjective ⟨u∪GraphSeedSamples.block color j,high⟩
  refine ⟨a,b,?_,?_⟩
  · intro i hi
    have mem : i∈GraphSeedSamples.block color j := by simp [GraphSeedSamples.block,hi]
    have missing : i∉u := fun hz => Finset.disjoint_left.mp dis hz mem
    simp [xrow,words,ha,hb,mem,missing]
  · intro i hi
    simp [xrow,words,ha,hb,GraphSeedSamples.block,hi]

def separates (A : Finset (W n)) (E : Finset (Edge n)) :=
  (∀ f∈target E, ∀ g∈target E, f≠g → ∃ u∈A, asWord f u≠asWord g u) ∧
  ∀ f∈target E, ∀ g∈raw E, ∃ u∈A, asWord f u≠asWord g u

private theorem rankTest (A : Finset (W n)) (E : Finset (Edge n)) :
    ((T (xrow A) E) \ R (xrow A) E).card = (target E).card ↔ separates A E := by
  classical
  let p := proj (xrow A)
  have agree (f g : F n) : p f = p g ↔ ∀ u∈A, asWord f u=asWord g u := by
    constructor
    · intro h u hu
      obtain ⟨k,hk⟩ := (enum A).surjective ⟨u,hu⟩
      have val := congrFun h k
      change asWord f (enum A k).val = asWord g (enum A k).val at val
      simpa only [hk] using val
    · intro h
      exact funext (fun k => h _ (enum A k).property)
  have alg : ((target E).image p \ (raw E).image p).card = (target E).card ↔
      Set.InjOn p (target E) ∧ Disjoint ((target E).image p) ((raw E).image p) := by
    constructor
    · intro h
      have small : (target E).image p \ (raw E).image p ⊆ (target E).image p := Finset.sdiff_subset
      have le := Finset.card_le_card small
      have upper := Finset.card_image_le (s:=target E) (f:=p)
      exact ⟨Finset.card_image_iff.mp (by omega), Finset.sdiff_eq_self_iff_disjoint.mp
        (Finset.eq_of_subset_of_card_le small (by omega))⟩
    · rintro ⟨inj,dis⟩
      rw [Finset.sdiff_eq_self_of_disjoint dis,Finset.card_image_of_injOn inj]
  change ((target E).image p \ (raw E).image p).card = (target E).card ↔ _
  rw [alg]
  constructor
  · rintro ⟨inj, dis⟩
    constructor
    · intro f hf g hg ne
      by_contra! h
      exact ne (inj hf hg ((agree _ _).mpr h))
    · intro f hf g hg
      by_contra! h
      exact Finset.disjoint_left.mp dis (Finset.mem_image_of_mem p hf)
        ((agree _ _).mpr h ▸ Finset.mem_image_of_mem p hg)
  · rintro ⟨diff,rawDiff⟩
    constructor
    · intro f hf g hg eq
      by_contra ne
      obtain ⟨u,hu,h⟩ := diff f hf g hg ne
      exact h ((agree _ _).mp eq u hu)
    · apply Finset.disjoint_left.mpr
      intro v ht hr
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨g,hg,eq⟩ := Finset.mem_image.mp hr
      obtain ⟨u,hu,h⟩ := rawDiff f hf g hg
      exact h ((agree _ _).mp eq.symm u hu)

private theorem localTest (A : Finset (W n)) (E : Finset (Edge n)) (color : Fin n → Fin c)
    (onto : Function.Surjective color) (sorted : ∀ e∈E, e.1<e.2) (part : classes E color) :
    keeps A E color ↔ GraphSeedSamples.tested A color ∧ separates A E := by
  classical
  have testedOf (h : keeps A E color) : GraphSeedSamples.tested A color := by
    have reqInv (i : Fin n) : GraphSeedSamples.inv i ∈ req E := by
      rw [←asNeg]; exact Finset.mem_image_of_mem _ (by simp [target])
    apply ((GraphSeedSamples.criterion n c E color onto part (req E) reqInv).1 A).mp
    intro S
    change GraphSeedSamples.fits A (wire E S) (req E) ↔ GraphSeedSamples.cover color S
    rw [unbounded]
    constructor
    · rintro ⟨p,hp⟩
      exact ((h S p).mp hp).1
    · intro cov
      exact ⟨_,(h S _).mpr ⟨cov,le_rfl⟩⟩
  let rep (j : Fin c) := (onto j).choose
  have right (j : Fin c) : color (rep j)=j := (onto j).choose_spec
  let K := Finset.univ.image rep
  have transv (j : Fin c) : ∃! i, i∈K ∧ color i=j := by
    refine ⟨rep j,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),right j⟩,?_⟩
    rintro v ⟨hv,hj⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hv
    rw [right] at hj
    rw [hj]
  have cov : serves color K := fun j => ⟨_,(transv j).exists.choose_spec⟩
  have kc : K.card≤n := (Finset.card_le_univ K).trans (by simp)
  suffices work : ∀ t : GraphSeedSamples.tested A color, keeps A E color ↔ separates A E by
    exact ⟨fun h => ⟨testedOf h,(work (testedOf h)).mp h⟩,fun ⟨t,h⟩ => (work t).mpr h⟩
  intro test
  have cal := GraphPriceCalibration.criterion n A.card c E color (xrow A) sorted part
    (pureOfTested A color test) K transv (lines A E) (inputs A E)
  have pk (p : Nat) : sampleFits (lines A E K) (T (xrow A) E) p ↔
      price (xrow A) E K ≤ p := by
    exact (cal.1 K p).trans (and_iff_right cov)
  have rank := cal.2.1 ∅
  change price (xrow A) E ∅ + (N (xrow A) ∅).card = price (xrow A) E K + K.card at rank
  simp only [price,GraphPriceCalibration.bank,N,Finset.image_empty,Finset.union_empty,
    Finset.card_empty,Nat.add_zero] at rank
  rw [←rankTest,shape E sorted]
  constructor
  · intro h
    have small := (pk _).mpr le_rfl
    have lb := ((h K _).mp ((fitEq _ _ _ _).mpr small)).2
    have ub := (pk _).mp ((fitEq _ _ _ _).mp ((h K _).mpr ⟨cov,le_rfl⟩))
    change _ ≤ price (xrow A) E K at lb
    change price (xrow A) E K ≤ _ at ub
    change _ = price (xrow A) E K + K.card at rank
    omega
  · intro card
    have cost : price (xrow A) E K=n+3*E.card-K.card := by
      change _ = price (xrow A) E K + K.card at rank
      omega
    have all := cal.2.2.mp (fun p => (pk p).trans (by rw [cost]))
    intro S p
    exact (fitEq _ _ _ _).trans (all S p)

abbrev lows (A : Finset (W n)) (B : W n) :=
  A.filter (fun u => Disjoint u B ∧ u∪B∈A)

private theorem pairLoss (A : Finset (W n)) (B : W n) (w : W n → Nat) (d : Nat) :
    (∀ Z ⊆ A, Z.sum w ≤ d → ∃ u∈A\Z, Disjoint u B ∧ u∪B∈A\Z) ↔
    d < (lows A B).sum (fun u => min (w u) (w (u∪B))) := by
  classical
  let L := lows A B
  let pick (sel : W n → Bool) (u : W n) := if sel u then u else u∪B
  have info (u) (hu : u∈L) := Finset.mem_filter.mp hu
  have side (sel) (u) (hu : u∈L) : pick sel u ∈ A := by
    dsimp [pick]; split
    · exact (info u hu).1
    · exact (info u hu).2.2
  have recovers (sel) (u) (hu : u∈L) : pick sel u \ B = u := by
    dsimp [pick]; split
    · exact Finset.sdiff_eq_self_of_disjoint (info u hu).2.1
    · exact Finset.union_sdiff_cancel_right (info u hu).2.1
  have inj (sel) : Set.InjOn (pick sel) L := by
    intro u hu v hv eq
    exact (recovers sel u hu).symm.trans ((congrArg (fun z => z \ B) eq).trans (recovers sel v hv))
  constructor
  · intro robust
    by_contra! cheap
    let sel (u : W n) := decide (w u ≤ w (u∪B))
    let Z := L.image (pick sel)
    have sub : Z ⊆ A := by
      rintro _ hz; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz; exact side sel u hu
    have bill : Z.sum w = L.sum (fun u => min (w u) (w (u∪B))) := by
      rw [Finset.sum_image (inj sel)]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : w u ≤ w (u∪B)
      · simp [pick,sel,h,min_eq_left h]
      · simp [pick,sel,h,min_eq_right (le_of_not_ge h)]
    obtain ⟨u,hu,dis,hv⟩ := robust Z sub (bill.trans_le cheap)
    have low : u∈L := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,dis,(Finset.mem_sdiff.mp hv).1⟩
    have killed := Finset.mem_image_of_mem (pick sel) low
    change pick sel u ∈ Z at killed
    unfold pick at killed
    split at killed
    · exact (Finset.mem_sdiff.mp hu).2 killed
    · exact (Finset.mem_sdiff.mp hv).2 killed
  · intro large Z _ budget
    by_contra fail
    let sel (u : W n) := decide (u∈Z)
    have killed : L.image (pick sel) ⊆ Z := by
      rintro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      by_cases h : u∈Z
      · simpa [pick,sel,h] using h
      · have h' : u∪B∈Z := by
          by_contra high
          exact fail ⟨u,Finset.mem_sdiff.mpr ⟨(info u hu).1,h⟩,(info u hu).2.1,
            Finset.mem_sdiff.mpr ⟨(info u hu).2.2,high⟩⟩
        simpa [pick,sel,h] using h'
    have count : L.sum (fun u => min (w u) (w (u∪B))) ≤ (L.image (pick sel)).sum w := by
      rw [Finset.sum_image (inj sel)]
      apply Finset.sum_le_sum
      intro u _
      dsimp [pick]; split
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact (not_le_of_gt large) (count.trans ((Finset.sum_le_sum_of_subset killed).trans budget))

private theorem traceLoss {α : Type} [DecidableEq α] (A : Finset α) (w : α → Nat)
    (P : α → Prop) [DecidablePred P] (d : Nat) :
    (∀ Z ⊆ A, Z.sum w ≤ d → ∃ u∈A\Z, P u) ↔ d < (A.filter P).sum w := by
  constructor
  · intro robust
    by_contra! h
    obtain ⟨u,hu,yes⟩ := robust (A.filter P) (Finset.filter_subset _ _) h
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,yes⟩)
  · intro gap Z _ budget
    by_contra fail
    have sub : A.filter P ⊆ Z := by
      intro u hu
      by_contra absent
      exact fail ⟨u,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1,absent⟩,(Finset.mem_filter.mp hu).2⟩
    exact (not_le_of_gt gap) ((Finset.sum_le_sum_of_subset sub).trans budget)

def margin (A : Finset (W n)) (w : W n → Nat) (f g : F n) :=
  (A.filter (fun u => asWord f u≠asWord g u)).sum w

private theorem byType (A : Finset (W n)) (E : Finset (Edge n)) (color : Fin n → Fin c)
    (w : W n → Nat) (d : Nat) (onto : Function.Surjective color)
    (sorted : ∀ e∈E, e.1<e.2) (part : classes E color) :
    (∀ Z ⊆ A, Z.sum w ≤ d → keeps (A\Z) E color) ↔
    (∀ j, d < (lows A (GraphSeedSamples.block color j)).sum
      (fun u => min (w u) (w (u∪GraphSeedSamples.block color j)))) ∧
    (∀ f∈target E, ∀ g∈target E, f≠g → d < margin A w f g) ∧
    ∀ f∈target E, ∀ g∈raw E, d < margin A w f g := by
  constructor
  · intro robust
    have ok := fun Z sub budget => (localTest (A\Z) E color onto sorted part).mp (robust Z sub budget)
    exact ⟨fun j => (pairLoss _ _ _ _).mp (fun Z sub h => (ok Z sub h).1 j),
      fun f hf g hg ne => (traceLoss _ _ _ _).mp (fun Z sub h => (ok Z sub h).2.1 f hf g hg ne),
      fun f hf g hg => (traceLoss _ _ _ _).mp (fun Z sub h => (ok Z sub h).2.2 f hf g hg)⟩
  · rintro ⟨pairs,diff,cross⟩ Z sub budget
    exact (localTest _ _ _ onto sorted part).mpr
      ⟨fun j => (pairLoss _ _ _ _).mpr (pairs j) Z sub budget,
        fun f hf g hg ne => (traceLoss _ _ _ _).mpr (diff f hf g hg ne) Z sub budget,
        fun f hf g hg => (traceLoss _ _ _ _).mpr (cross f hf g hg) Z sub budget⟩

private theorem copyLoss {α : Type} [DecidableEq α] (A : Finset α) (w : α → Nat)
    (pos : ∀ u∈A, 0<w u) (d : Nat) (holds : Finset α → Prop) :
    (∀ lost : α → Nat, A.sum lost ≤ d → holds (A.filter (fun u => lost u < w u))) ↔
    ∀ Z ⊆ A, Z.sum w ≤ d → holds (A\Z) := by
  classical
  constructor
  · intro ok Z sub budget
    let lost (u : α) := if u∈Z then w u else 0
    have cost : A.sum lost = Z.sum w := by
      change (∑ u∈A, if u∈Z then w u else 0) = _
      rw [←Finset.sum_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    have remaining : A.filter (fun u => lost u < w u) = A\Z := by
      ext u
      by_cases hu : u∈A <;> by_cases hz : u∈Z <;> simp_all [lost]
    exact remaining ▸ ok lost (cost.trans_le budget)
  · intro ok lost budget
    let Z := A.filter (fun u => w u ≤ lost u)
    have bill : Z.sum w ≤ A.sum lost := (Finset.sum_le_sum (s:=Z)
      (fun u hu => (Finset.mem_filter.mp hu).2)).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have remaining : A\Z=A.filter (fun u => lost u<w u) := by
      ext u
      by_cases hu : u∈A <;> simp [Z,hu]
    exact remaining ▸ ok Z (Finset.filter_subset _ _) (bill.trans budget)

theorem criterion :
∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  Function.Surjective color → (∀ e∈E, e.1<e.2) →
  (∀ V : Finset (Fin n), (∀ e∈E, e.1∈V ↔ e.2∈V) ↔
    ∀ i k, color i=color k → (i∈V ↔ k∈V)) →
  let W := Finset (Fin n)
  let F := (Fin n → Bool) → Bool
  let val := fun (f : F) (u : W) => f (fun i => decide (i∈u))
  let raw : Finset F := {fun _ => false,fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
    E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))
  let target : Finset F := Finset.univ.image (fun i x => !(x i)) ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)
  let bank := fun S : W => (({fun _ : W => false,fun _ : W => true} : Finset (W → Bool)) ∪
    Finset.univ.image (fun i u => decide (i∈u)) ∪ E.image (fun e u => decide (e.1∈u ↔ e.2∈u)) ∪
    E.image (fun e u => !(decide (e.1∈u ↔ e.2∈u))) ∪ S.image (fun i u => decide (i∉u))).toList
  let block := fun j : Fin c => Finset.univ.filter (fun i => color i=j)
  ∀ (A : Finset W) (w : W → Nat) (d : Nat), (∀ u∈A, 0<w u) →
  let gap := fun f g : F => (A.filter (fun u => val f u ≠ val g u)).sum w
  (∀ lost : W → Nat, A.sum lost ≤ d → ∀ (S : W) (p : Nat),
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (bank S).length C ∧
      C.output < (bank S).length+C.size ∧ C.size ≤ p ∧ ∀ f∈target.image val,
        ∃ j<(bank S).length+C.size, ∀ u∈A.filter (fun u => lost u < w u),
          (C.wires ((bank S).map (fun g => g u))).getD j false=f u) ↔
    (∀ j, ∃ i∈S, color i=j) ∧ n+3*E.card-S.card ≤ p) ↔
  (∀ j, (d < (A.filter (fun u => Disjoint u (block j) ∧ u∪block j∈A)).sum
    (fun u => min (w u) (w (u∪block j))))) ∧
  (∀ f∈target, ∀ g∈target, f≠g → d < gap f g) ∧
  ∀ f∈target, ∀ g∈raw, d < gap f g
 := by
  intro n c E color onto sorted part
  dsimp only
  intro A w d pos
  exact (copyLoss A w pos d (fun left => keeps left E color)).trans
    (byType A E color w d onto sorted part)

end
end GraphSampleDistance

-- the step itself
namespace Main

noncomputable section
open Classical

abbrev Fn (n : Nat) := (Fin n → Bool) → Bool

def ev {n : Nat} (f : Fn n) (u : Finset (Fin n)) : Bool := f (fun i => decide (i ∈ u))

def tgt {n : Nat} (E : Finset (Fin n × Fin n)) : Finset (Fn n) :=
  Finset.univ.image (fun i x => !(x i)) ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)

def rawF {n : Nat} (E : Finset (Fin n × Fin n)) : Finset (Fn n) :=
  {fun _ => false,fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
    E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))

def cnt {n k : Nat} (rows : Fin k → Finset (Fin n)) (P : Finset (Fin n) → Prop)
    [DecidablePred P] : Nat :=
  (Finset.univ.filter (fun s => P (rows s))).card

def Good {n : Nat} (E : Finset (Fin n × Fin n)) {k : Nat} (rows : Fin k → Finset (Fin n))
    (d : Nat) : Prop :=
  d < cnt rows (fun u => u = ∅) ∧ d < cnt rows (fun u => u = Finset.univ) ∧
  (∀ f ∈ tgt E, ∀ g ∈ tgt E, f ≠ g → d < cnt rows (fun u => ev f u ≠ ev g u)) ∧
  (∀ f ∈ tgt E, ∀ g ∈ rawF E, d < cnt rows (fun u => ev f u ≠ ev g u))

theorem tgt_cases {n : Nat} {E : Finset (Fin n × Fin n)} (sorted : ∀ e ∈ E, e.1 < e.2)
    {f : Fn n} (hf : f ∈ tgt E) :
    (∃ a b : Fin n, f = fun x => !(x a) && !(x b)) ∨
    (∃ a b : Fin n, a ≠ b ∧ f = fun x => x a && !(x b)) := by
  unfold tgt at hf
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
  · exact Or.inl ⟨i, i, funext fun x => by simp⟩
  · exact Or.inl ⟨e.1, e.2, rfl⟩
  · exact Or.inr ⟨e.1, e.2, ne_of_lt (sorted e he), rfl⟩
  · exact Or.inr ⟨e.2, e.1, (ne_of_lt (sorted e he)).symm, funext fun x => Bool.and_comm _ _⟩

theorem raw_cases {n : Nat} {E : Finset (Fin n × Fin n)} {g : Fn n} (hg : g ∈ rawF E) :
    g = (fun _ => false) ∨ g = (fun _ => true) ∨ (∃ i : Fin n, g = fun x => x i) ∨
    (∃ a b : Fin n, g = fun x => x a == x b) ∨
    (∃ a b : Fin n, g = fun x => xor (x a) (x b)) := by
  unfold rawF at hg
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1, e.2, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1, e.2, rfl⟩)))

theorem mem_NN {n : Nat} {E : Finset (Fin n × Fin n)} {a b : Fin n}
    (h : (a, b) ∈ E ∨ (b, a) ∈ E) : (fun x : Fin n → Bool => !(x a) && !(x b)) ∈ tgt E := by
  unfold tgt
  simp only [Finset.mem_union, Finset.mem_image]
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inr ⟨(a, b), h, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨(b, a), h, funext fun x => Bool.and_comm _ _⟩))

theorem mem_T {n : Nat} {E : Finset (Fin n × Fin n)} {a b : Fin n}
    (h : (a, b) ∈ E ∨ (b, a) ∈ E) : (fun x : Fin n → Bool => x a && !(x b)) ∈ tgt E := by
  unfold tgt
  simp only [Finset.mem_union, Finset.mem_image]
  rcases h with h | h
  · exact Or.inl (Or.inr ⟨(a, b), h, rfl⟩)
  · exact Or.inr ⟨(b, a), h, funext fun x => Bool.and_comm _ _⟩

theorem mem_zero {n : Nat} {E : Finset (Fin n × Fin n)} :
    (fun _ : Fin n → Bool => false) ∈ rawF E := by
  unfold rawF
  simp

/-! ## forward direction: counting -/

def dl {n k : Nat} (rows : Fin k → Finset (Fin n)) (H : Finset (Fin k)) (i j : Fin n) : Nat :=
  (H.filter (fun s => ¬((i ∈ rows s) ↔ (j ∈ rows s)))).card

theorem dl_symm {n k : Nat} (rows : Fin k → Finset (Fin n)) (H : Finset (Fin k)) (i j : Fin n) :
    dl rows H i j = dl rows H j i := by
  unfold dl
  congr 1
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.symm⟩

theorem prod_le (n a : Nat) (ha : a ≤ n) : a * (n - a) ≤ (n / 2) * (n - n / 2) := by
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h2 : n ≤ 2 * (n / 2) + 1 := by omega
  have hm : n / 2 ≤ n := Nat.div_le_self n 2
  generalize n / 2 = m at h1 h2 hm ⊢
  zify [ha, hm]
  rcases le_or_gt a m with h | h
  · have e1 : (a : ℤ) - m ≤ 0 := by omega
    have e2 : (0 : ℤ) ≤ n - m - a := by omega
    nlinarith [e1, e2]
  · have e1 : (0 : ℤ) ≤ a - m := by omega
    have e2 : (n : ℤ) - m - a ≤ 0 := by omega
    nlinarith [e1, e2]

theorem pair_count {n : Nat} (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n)).offDiag.filter (fun p => ¬((p.1 ∈ S) ↔ (p.2 ∈ S)))).card
      ≤ 2 * ((n / 2) * (n - n / 2)) := by
  have hsub : (Finset.univ : Finset (Fin n)).offDiag.filter (fun p => ¬((p.1 ∈ S) ↔ (p.2 ∈ S))) ⊆
      S ×ˢ Sᶜ ∪ Sᶜ ×ˢ S := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_compl]
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp_all
  have hc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  calc _ ≤ (S ×ˢ Sᶜ ∪ Sᶜ ×ˢ S).card := Finset.card_le_card hsub
    _ ≤ (S ×ˢ Sᶜ).card + (Sᶜ ×ˢ S).card := Finset.card_union_le _ _
    _ = 2 * (S.card * (n - S.card)) := by rw [Finset.card_product, Finset.card_product, hc]; ring
    _ ≤ 2 * ((n / 2) * (n - n / 2)) := Nat.mul_le_mul_left 2 (prod_le n S.card hS)

theorem sum_dl_le {n k : Nat} (rows : Fin k → Finset (Fin n)) (H : Finset (Fin k)) :
    (Finset.univ : Finset (Fin n)).offDiag.sum (fun p => dl rows H p.1 p.2) ≤
      H.card * (2 * ((n / 2) * (n - n / 2))) := by
  unfold dl
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc _ ≤ H.card • (2 * ((n / 2) * (n - n / 2))) := Finset.sum_le_card_nsmul H _ _ (fun s _ => by
          rw [← Finset.card_filter]; exact pair_count (rows s))
    _ = _ := smul_eq_mul _ _

theorem cnt_H0 {n k : Nat} (rows : Fin k → Finset (Fin n)) (v i j : Fin n) (f g : Fn n)
    (hfg : ∀ u : Finset (Fin n), ev f u ≠ ev g u ↔ (v ∉ u ∧ ¬(i ∈ u ↔ j ∈ u))) :
    cnt rows (fun u => ev f u ≠ ev g u) =
      dl rows ((Finset.univ.filter (fun s => rows s ≠ ∅ ∧ rows s ≠ Finset.univ)).filter
        (fun s => v ∉ rows s)) i j := by
  unfold cnt dl
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfg]
  constructor
  · rintro ⟨hv, hij⟩
    refine ⟨⟨⟨?_, ?_⟩, hv⟩, hij⟩
    · intro h; rw [h] at hij; simp at hij
    · intro h; rw [h] at hv; simp at hv
  · rintro ⟨⟨_, hv⟩, hij⟩; exact ⟨hv, hij⟩

theorem cnt_H1 {n k : Nat} (rows : Fin k → Finset (Fin n)) (v i j : Fin n) (f g : Fn n)
    (hfg : ∀ u : Finset (Fin n), ev f u ≠ ev g u ↔ (v ∈ u ∧ ¬(i ∈ u ↔ j ∈ u))) :
    cnt rows (fun u => ev f u ≠ ev g u) =
      dl rows ((Finset.univ.filter (fun s => rows s ≠ ∅ ∧ rows s ≠ Finset.univ)).filter
        (fun s => v ∈ rows s)) i j := by
  unfold cnt dl
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfg]
  constructor
  · rintro ⟨hv, hij⟩
    refine ⟨⟨⟨?_, ?_⟩, hv⟩, hij⟩
    · intro h; rw [h] at hv; simp at hv
    · intro h; rw [h] at hij; simp at hij
  · rintro ⟨⟨_, hv⟩, hij⟩; exact ⟨hv, hij⟩

theorem forward {n : Nat} (E : Finset (Fin n × Fin n)) (hn : 2 ≤ n) (v : Fin n)
    (hv : ∀ i, i ≠ v → ((i, v) ∈ E ∨ (v, i) ∈ E)) (d r k : Nat)
    (harith : 2 * r * ((n / 2) * (n - n / 2)) = n * (n - 1) * (d + 1))
    (hk : k ≤ 2 * (d + 1) + 2 * r) (rows : Fin k → Finset (Fin n)) (good : Good E rows d) :
    ∃ word : Fin n → Finset (Fin r), ∀ i j, i ≠ j →
      ((word i \ word j) ∪ (word j \ word i)).card = d + 1 := by
  obtain ⟨g0, g1, gtt, gtr⟩ := good
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← h] at this
    simp at this
  let N := Finset.univ.filter (fun s => rows s ≠ ∅ ∧ rows s ≠ Finset.univ)
  have hN : cnt rows (fun u => u = ∅) + cnt rows (fun u => u = Finset.univ) + N.card ≤ k := by
    unfold cnt
    simp only [N, Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _s : Fin k, 1 := Finset.sum_le_sum (fun s _ => by
            by_cases a : rows s = ∅
            · rw [if_pos a, if_neg (fun b => hne (a.symm.trans b)), if_neg (fun h => h.1 a)]
            · by_cases b : rows s = Finset.univ
              · rw [if_neg a, if_pos b, if_neg (fun h => h.2 b)]
              · rw [if_neg a, if_neg b, if_pos ⟨a, b⟩])
      _ = k := by simp
  let H0 := N.filter (fun s => v ∉ rows s)
  let H1 := N.filter (fun s => v ∈ rows s)
  have hH : H1.card + H0.card = N.card := Finset.card_filter_add_card_filter_not _
  have D0 : ∀ i j, i ≠ j → d < dl rows H0 i j := by
    have base : ∀ i, i ≠ v → d < dl rows H0 i v := by
      intro i hi
      have key := cnt_H0 rows v i v (fun x => x i && !(x v)) (fun _ => false) (fun u => by
        by_cases a : i ∈ u <;> by_cases b : v ∈ u <;> simp [ev, a, b])
      have := gtr _ (mem_T (hv i hi)) _ mem_zero
      rw [key] at this
      exact this
    intro i j hij
    by_cases hi : i = v
    · subst hi; rw [dl_symm]; exact base j (Ne.symm hij)
    · by_cases hj : j = v
      · subst hj; exact base i hi
      · have hf := mem_NN (hv i hi)
        have hg := mem_NN (hv j hj)
        have hfg : (fun x : Fin n → Bool => !(x i) && !(x v)) ≠ (fun x => !(x j) && !(x v)) := by
          intro h
          have := congrFun h (fun t => decide (t = j))
          simp [hij, hj, Ne.symm hj] at this
        have key := cnt_H0 rows v i j (fun x => !(x i) && !(x v)) (fun x => !(x j) && !(x v))
          (fun u => by
            by_cases a : i ∈ u <;> by_cases b : j ∈ u <;> by_cases c : v ∈ u <;> simp [ev, a, b, c])
        have := gtt _ hf _ hg hfg
        rw [key] at this
        exact this
  have D1 : ∀ i j, i ≠ j → d < dl rows H1 i j := by
    have base : ∀ i, i ≠ v → d < dl rows H1 i v := by
      intro i hi
      have key := cnt_H1 rows v i v (fun x => x v && !(x i)) (fun _ => false) (fun u => by
        by_cases a : i ∈ u <;> by_cases b : v ∈ u <;> simp [ev, a, b])
      have := gtr _ (mem_T (hv i hi).symm) _ mem_zero
      rw [key] at this
      exact this
    intro i j hij
    by_cases hi : i = v
    · subst hi; rw [dl_symm]; exact base j (Ne.symm hij)
    · by_cases hj : j = v
      · subst hj; exact base i hi
      · have hf := mem_T (hv i hi).symm
        have hg := mem_T (hv j hj).symm
        have hfg : (fun x : Fin n → Bool => x v && !(x i)) ≠ (fun x => x v && !(x j)) := by
          intro h
          have := congrFun h (fun t => !(decide (t = j)))
          simp [hij, hj, Ne.symm hj, Ne.symm hi] at this
        have key := cnt_H1 rows v i j (fun x => x v && !(x i)) (fun x => x v && !(x j))
          (fun u => by
            by_cases a : i ∈ u <;> by_cases b : j ∈ u <;> by_cases c : v ∈ u <;> simp [ev, a, b, c])
        have := gtt _ hf _ hg hfg
        rw [key] at this
        exact this
  have hfc0 : 0 < (n / 2) * (n - n / 2) := Nat.mul_pos (by omega) (by omega)
  have low : ∀ H : Finset (Fin k), (∀ i j, i ≠ j → d < dl rows H i j) →
      n * (n - 1) * (d + 1) ≤
        (Finset.univ : Finset (Fin n)).offDiag.sum (fun p => dl rows H p.1 p.2) := by
    intro H hH
    calc n * (n - 1) * (d + 1) = (Finset.univ : Finset (Fin n)).offDiag.sum (fun _ => d + 1) := by
          rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, Nat.mul_sub_one]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => hH p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
  have s0 := low H0 D0
  have s1 := low H1 D1
  have u0 := sum_dl_le rows H0
  have u1 := sum_dl_le rows H1
  have hNle : H1.card + H0.card ≤ 2 * r := by omega
  generalize hfc : (n / 2) * (n - n / 2) = fc at harith hfc0 u0 u1
  generalize hS0 : (Finset.univ : Finset (Fin n)).offDiag.sum (fun p => dl rows H0 p.1 p.2) = S0
    at s0 u0
  generalize hS1 : (Finset.univ : Finset (Fin n)).offDiag.sum (fun p => dl rows H1 p.1 p.2) = S1
    at s1 u1
  have hX : (H1.card + H0.card) * fc ≤ 2 * r * fc := Nat.mul_le_mul_right fc hNle
  have e0 : H0.card * (2 * fc) = 2 * (H0.card * fc) := by ring
  have e1 : H1.card * (2 * fc) = 2 * (H1.card * fc) := by ring
  have e2 : (H1.card + H0.card) * fc = H1.card * fc + H0.card * fc := by ring
  have e3 : 2 * r * fc = 2 * (r * fc) := by ring
  rw [e0] at u0
  rw [e1] at u1
  rw [e2, e3] at hX
  rw [e3] at harith
  have hconst : (Finset.univ : Finset (Fin n)).offDiag.sum (fun _ => d + 1) = n * (n - 1) * (d + 1) := by
    rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_sub_one]
  generalize n * (n - 1) * (d + 1) = P at harith s0 s1 hconst
  have hS0v : S0 = P := by omega
  have hc0 : H0.card * fc = r * fc := by omega
  have hcard : H0.card = r := Nat.eq_of_mul_eq_mul_right hfc0 hc0
  have each : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag, d + 1 = dl rows H0 p.1 p.2 := by
    have hle : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag, d + 1 ≤ dl rows H0 p.1 p.2 :=
      fun p hp => D0 p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    apply (Finset.sum_eq_sum_iff_of_le hle).mp
    rw [hconst, hS0, hS0v]
  have hmem : ∀ t, H0.orderEmbOfFin hcard t ∈ H0 := Finset.orderEmbOfFin_mem H0 hcard
  have hsurj : ∀ s ∈ H0, ∃ t, H0.orderEmbOfFin hcard t = s := by
    intro s hs
    have : s ∈ Set.range (H0.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]; exact hs
    exact this
  refine ⟨fun i => Finset.univ.filter (fun t => i ∈ rows (H0.orderEmbOfFin hcard t)),
    fun i j hij => ?_⟩
  have e1 : ((Finset.univ.filter (fun t => i ∈ rows (H0.orderEmbOfFin hcard t))) \
      (Finset.univ.filter (fun t => j ∈ rows (H0.orderEmbOfFin hcard t)))) ∪
      ((Finset.univ.filter (fun t => j ∈ rows (H0.orderEmbOfFin hcard t))) \
      (Finset.univ.filter (fun t => i ∈ rows (H0.orderEmbOfFin hcard t)))) =
      Finset.univ.filter (fun t => ¬(i ∈ rows (H0.orderEmbOfFin hcard t) ↔
        j ∈ rows (H0.orderEmbOfFin hcard t))) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [e1]
  have e2 : (Finset.univ.filter (fun t => ¬(i ∈ rows (H0.orderEmbOfFin hcard t) ↔
      j ∈ rows (H0.orderEmbOfFin hcard t)))).map (H0.orderEmbOfFin hcard).toEmbedding =
      H0.filter (fun s => ¬(i ∈ rows s ↔ j ∈ rows s)) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hmem t, ht⟩
    · rintro ⟨hs, h⟩
      obtain ⟨t, rfl⟩ := hsurj s hs
      exact ⟨t, h, rfl⟩
  rw [← Finset.card_map (H0.orderEmbOfFin hcard).toEmbedding, e2]
  exact (each (i, j) (by simp [Finset.mem_offDiag, hij])).symm

/-! ## backward direction: the construction -/

def rowsB {n r : Nat} (word : Fin n → Finset (Fin r)) (D : Nat) :
    Fin ((D + D) + (r + r)) → Finset (Fin n) :=
  Fin.append (Fin.append (fun _ : Fin D => (∅ : Finset (Fin n))) (fun _ : Fin D => Finset.univ))
    (Fin.append (fun t : Fin r => Finset.univ.filter (fun i => t ∈ word i))
      (fun t : Fin r => Finset.univ.filter (fun i => t ∉ word i)))

theorem spec {n r D : Nat} (word : Fin n → Finset (Fin r)) (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    cnt (rowsB word D) P =
    D * (if P ∅ then 1 else 0) + D * (if P Finset.univ then 1 else 0) +
      ∑ t : Fin r, ((if P (Finset.univ.filter (fun i => t ∈ word i)) then 1 else 0) +
        (if P (Finset.univ.filter (fun i => t ∉ word i)) then 1 else 0)) := by
  unfold cnt rowsB
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib]

theorem specPair {n r D : Nat} (word : Fin n → Finset (Fin r)) (f g : Fn n) :
    cnt (rowsB word D) (fun u => ev f u ≠ ev g u) =
    D * (if f (fun _ => false) ≠ g (fun _ => false) then 1 else 0) +
    D * (if f (fun _ => true) ≠ g (fun _ => true) then 1 else 0) +
    ∑ t : Fin r, ((if f (fun i => decide (t ∈ word i)) ≠ g (fun i => decide (t ∈ word i))
        then 1 else 0) +
      (if f (fun i => !(decide (t ∈ word i))) ≠ g (fun i => !(decide (t ∈ word i)))
        then 1 else 0)) := by
  rw [spec]
  have h0 : ∀ h : Fn n, ev h ∅ = h (fun _ => false) := fun h => by simp [ev]
  have h1 : ∀ h : Fn n, ev h Finset.univ = h (fun _ => true) := fun h => by simp [ev]
  have hP : ∀ (h : Fn n) (t : Fin r), ev h (Finset.univ.filter (fun i => t ∈ word i)) =
      h (fun i => decide (t ∈ word i)) := fun h t => by simp [ev]
  have hQ : ∀ (h : Fn n) (t : Fin r), ev h (Finset.univ.filter (fun i => t ∉ word i)) =
      h (fun i => !(decide (t ∈ word i))) := fun h t => by simp [ev]
  simp only [h0, h1, hP, hQ]

def ind (p q : Bool) : Nat := if p ≠ q then 1 else 0

def psiN (p q r s : Bool) : Nat :=
  (if (!p && !q) ≠ (!r && !s) then 1 else 0) + (if (!!p && !!q) ≠ (!!r && !!s) then 1 else 0)

def psiT (p q r s : Bool) : Nat :=
  (if (p && !q) ≠ (r && !s) then 1 else 0) + (if (!p && !!q) ≠ (!r && !!s) then 1 else 0)

theorem perShared1 : ∀ p q s : Bool, ind q s ≤ psiN p q p s := by decide
theorem perShared2 : ∀ p q r : Bool, ind q r ≤ psiN p q r p := by decide
theorem perShared3 : ∀ p q s : Bool, ind p s ≤ psiN p q q s := by decide
theorem perShared4 : ∀ p q r : Bool, ind p r ≤ psiN p q r q := by decide
theorem perDisj : ∀ p q r s : Bool,
    ind p r + ind q s + ind p s + ind q r ≤ 2 * psiN p q r s + ind p q + ind r s := by decide
theorem perT : ∀ p q r s : Bool, psiT p q r s = psiN p s q r := by decide
theorem perT0 : ∀ p q : Bool, ind p q ≤
    (if (p && !q) ≠ false then 1 else 0) + (if (!p && !!q) ≠ false then 1 else 0) := by decide
theorem perTX : ∀ p q r s : Bool, ind p q ≤
    (if (p && !q) ≠ xor r s then 1 else 0) + (if (!p && !!q) ≠ xor (!r) (!s) then 1 else 0) := by
  decide

theorem coreNN {n r D : Nat} (c : Fin r → Fin n → Bool)
    (hdist : ∀ i j, i ≠ j → ∑ t, ind (c t i) (c t j) = D) (a b x y : Fin n)
    (hne : ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x))) :
    D ≤ ∑ t, psiN (c t a) (c t b) (c t x) (c t y) := by
  have hle : ∀ i j, ∑ t, ind (c t i) (c t j) ≤ D := by
    intro i j
    by_cases h : i = j
    · subst h; simp [ind]
    · exact (hdist i j h).le
  by_cases hax : a = x
  · subst hax
    have hby : b ≠ y := fun h => hne (Or.inl ⟨rfl, h⟩)
    calc D = ∑ t, ind (c t b) (c t y) := (hdist b y hby).symm
      _ ≤ _ := Finset.sum_le_sum (fun t _ => perShared1 _ _ _)
  by_cases hay : a = y
  · subst hay
    have hbx : b ≠ x := fun h => hne (Or.inr ⟨rfl, h⟩)
    calc D = ∑ t, ind (c t b) (c t x) := (hdist b x hbx).symm
      _ ≤ _ := Finset.sum_le_sum (fun t _ => perShared2 _ _ _)
  by_cases hbx : b = x
  · subst hbx
    calc D = ∑ t, ind (c t a) (c t y) := (hdist a y hay).symm
      _ ≤ _ := Finset.sum_le_sum (fun t _ => perShared3 _ _ _)
  by_cases hby : b = y
  · subst hby
    calc D = ∑ t, ind (c t a) (c t x) := (hdist a x hax).symm
      _ ≤ _ := Finset.sum_le_sum (fun t _ => perShared4 _ _ _)
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset (Fin r))) =>
    perDisj (c t a) (c t b) (c t x) (c t y))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hdist a x hax, hdist b y hby, hdist a y hay, hdist b x hbx] at hsum
  have := hle a b
  have := hle x y
  omega

theorem backward {n : Nat} (E : Finset (Fin n × Fin n)) (sorted : ∀ e ∈ E, e.1 < e.2)
    (d r : Nat) (word : Fin n → Finset (Fin r))
    (hw : ∀ i j, i ≠ j → ((word i \ word j) ∪ (word j \ word i)).card = d + 1) :
    Good E (rowsB word (d + 1)) d := by
  have hdist : ∀ i j, i ≠ j →
      ∑ t : Fin r, ind (decide (t ∈ word i)) (decide (t ∈ word j)) = d + 1 := by
    intro i j hij
    rw [← hw i j hij]
    unfold ind
    rw [← Finset.card_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    by_cases a : t ∈ word i <;> by_cases b : t ∈ word j <;> simp [a, b]
  have at0 : ∀ f g : Fn n, f (fun _ => false) ≠ g (fun _ => false) →
      d < cnt (rowsB word (d + 1)) (fun u => ev f u ≠ ev g u) := by
    intro f g h
    rw [specPair, if_pos h]
    omega
  have at1 : ∀ f g : Fn n, f (fun _ => true) ≠ g (fun _ => true) →
      d < cnt (rowsB word (d + 1)) (fun u => ev f u ≠ ev g u) := by
    intro f g h
    rw [specPair, if_pos h]
    omega
  have hard : ∀ f g : Fn n, d + 1 ≤ ∑ t : Fin r,
      ((if f (fun i => decide (t ∈ word i)) ≠ g (fun i => decide (t ∈ word i)) then 1 else 0) +
      (if f (fun i => !(decide (t ∈ word i))) ≠ g (fun i => !(decide (t ∈ word i)))
        then 1 else 0)) →
      d < cnt (rowsB word (d + 1)) (fun u => ev f u ≠ ev g u) := by
    intro f g h
    rw [specPair]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [spec]
    simp only [ite_true]
    omega
  · rw [spec]
    simp only [ite_true]
    omega
  · intro f hf g hg hfg
    rcases tgt_cases sorted hf with ⟨a, b, rfl⟩ | ⟨a, b, hab, rfl⟩ <;>
    rcases tgt_cases sorted hg with ⟨x, y, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · apply hard
      have hne : ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hfg rfl
        · exact hfg (funext fun z => Bool.and_comm _ _)
      exact coreNN (fun t i => decide (t ∈ word i)) hdist a b x y hne
    · apply at0; simp
    · apply at0; simp
    · apply hard
      have hne : ¬((a = b ∧ y = x) ∨ (a = x ∧ y = b)) := by
        rintro (⟨h, _⟩ | ⟨rfl, rfl⟩)
        · exact hab h
        · exact hfg rfl
      have := coreNN (fun t i => decide (t ∈ word i)) hdist a y b x hne
      refine le_trans this (le_of_eq (Finset.sum_congr rfl (fun t _ => ?_)))
      exact (perT (decide (t ∈ word a)) (decide (t ∈ word b)) (decide (t ∈ word x))
        (decide (t ∈ word y))).symm
  · intro f hf g hg
    rcases tgt_cases sorted hf with ⟨a, b, rfl⟩ | ⟨a, b, hab, rfl⟩ <;>
    rcases raw_cases hg with rfl | rfl | ⟨i, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
    · apply at0; simp
    · apply at1; simp
    · apply at0; simp
    · apply at1; simp
    · apply at0; simp
    · apply hard
      calc d + 1 = ∑ t : Fin r, ind (decide (t ∈ word a)) (decide (t ∈ word b)) :=
            (hdist a b hab).symm
        _ ≤ _ := Finset.sum_le_sum (fun t _ => perT0 _ _)
    · apply at0; simp
    · apply at1; simp
    · apply at0; simp
    · apply hard
      calc d + 1 = ∑ t : Fin r, ind (decide (t ∈ word a)) (decide (t ∈ word b)) :=
            (hdist a b hab).symm
        _ ≤ _ := Finset.sum_le_sum (fun t _ => perTX _ _ _ _)

end

end Main

-- bridge between the step's erasure tolerance and the weighted criterion
namespace Main

noncomputable section
open Classical

def wt {n k : Nat} (rows : Fin k → Finset (Fin n)) (u : Finset (Fin n)) : Nat :=
  (Finset.univ.filter (fun s => rows s = u)).card

theorem sum_wt {n k : Nat} (rows : Fin k → Finset (Fin n)) (A : Finset (Finset (Fin n)))
    (hA : ∀ u, u ∈ A ↔ ∃ s, rows s = u) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (A.filter P).sum (wt rows) = cnt rows P := by
  unfold cnt
  have hmaps : Set.MapsTo rows (↑(Finset.univ.filter (fun s => P (rows s))) : Set (Fin k))
      (↑(A.filter P) : Set (Finset (Fin n))) := by
    intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨(hA _).mpr ⟨x, rfl⟩, hx⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro u hu
  have hP : P u := (Finset.mem_filter.mp hu).2
  unfold wt
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨by rw [h]; exact hP, h⟩
  · intro h; exact h.2

theorem erasedIff {n k : Nat} (rows : Fin k → Finset (Fin n)) (d : Nat)
    (Φ : Finset (Finset (Fin n)) → Prop)
    (A : Finset (Finset (Fin n))) (hA : ∀ u, u ∈ A ↔ ∃ s, rows s = u) :
    (∀ erased : Finset (Fin k), erased.card ≤ d → Φ ((Finset.univ \ erased).image rows)) ↔
    (∀ lost : Finset (Fin n) → Nat, A.sum lost ≤ d →
      Φ (A.filter (fun u => lost u < wt rows u))) := by
  constructor
  · intro H lost hlost
    have hcard : (Finset.univ.filter (fun s => wt rows (rows s) ≤ lost (rows s))).card ≤ d := by
      have e := sum_wt rows A hA (fun u => wt rows u ≤ lost u)
      unfold cnt at e
      rw [← e]
      calc (A.filter (fun u => wt rows u ≤ lost u)).sum (wt rows)
          ≤ (A.filter (fun u => wt rows u ≤ lost u)).sum lost :=
            Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
        _ ≤ A.sum lost := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ d := hlost
    have himg : (Finset.univ \ Finset.univ.filter
        (fun s => wt rows (rows s) ≤ lost (rows s))).image rows =
        A.filter (fun u => lost u < wt rows u) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_filter, hA, not_le]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, rfl⟩, hs⟩
      · rintro ⟨⟨s, rfl⟩, hs⟩; exact ⟨s, hs, rfl⟩
    rw [← himg]
    exact H _ hcard
  · intro H erased hcard
    have hsum : A.sum (fun u => (erased.filter (fun s => rows s = u)).card) ≤ d := by
      have hmaps : Set.MapsTo rows (↑erased : Set (Fin k)) (↑A : Set (Finset (Fin n))) := by
        intro x _
        exact (hA _).mpr ⟨x, rfl⟩
      rw [← Finset.card_eq_sum_card_fiberwise hmaps]
      exact hcard
    have himg : (Finset.univ \ erased).image rows =
        A.filter (fun u => (erased.filter (fun s => rows s = u)).card < wt rows u) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_filter, hA]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨⟨s, rfl⟩, ?_⟩
        unfold wt
        apply Finset.card_lt_card
        have hsub : erased.filter (fun x => rows x = rows s) ⊆
            Finset.univ.filter (fun x => rows x = rows s) := by
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, hx.2⟩
        apply (Finset.ssubset_iff_of_subset hsub).mpr
        exact ⟨s, by simp, fun h => hs (Finset.mem_filter.mp h).1⟩
      · rintro ⟨⟨s0, rfl⟩, hlt⟩
        by_contra hno
        push_neg at hno
        apply absurd hlt
        apply not_lt.mpr
        unfold wt
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨?_, hx⟩
        by_contra hxe
        exact hno x hxe hx
    have := H (fun u => (erased.filter (fun s => rows s = u)).card) hsum
    rw [← himg] at this
    exact this

def bankL {n : Nat} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    List (Finset (Fin n) → Bool) :=
  (({fun _ : Finset (Fin n) => false,fun _ : Finset (Fin n) => true} :
      Finset (Finset (Fin n) → Bool)) ∪
    Finset.univ.image (fun i u => decide (i∈u)) ∪ E.image (fun e u => decide (e.1∈u ↔ e.2∈u)) ∪
    E.image (fun e u => !(decide (e.1∈u ↔ e.2∈u))) ∪ S.image (fun i u => decide (i∉u))).toList

def Inner {n : Nat} (E : Finset (Fin n × Fin n)) (B : Finset (Finset (Fin n))) : Prop :=
  ∀ (S : Finset (Fin n)) (p : Nat),
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (bankL E S).length C ∧
      C.output < (bankL E S).length+C.size ∧ C.size ≤ p ∧ ∀ f∈(tgt E).image ev,
        ∃ j<(bankL E S).length+C.size, ∀ u∈B,
          (C.wires ((bankL E S).map (fun g => g u))).getD j false=f u) ↔
    (∀ j : Fin 1, ∃ i∈S, (fun _ : Fin n => (0 : Fin 1)) i=j) ∧ n+3*E.card-S.card ≤ p

theorem crit1 {n : Nat} (E : Finset (Fin n × Fin n)) (hn : 2 ≤ n)
    (sorted : ∀ e ∈ E, e.1 < e.2)
    (conn : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ)
    (A : Finset (Finset (Fin n))) (w : Finset (Fin n) → Nat) (d : Nat)
    (pos : ∀ u ∈ A, 0 < w u) :
    (∀ lost : Finset (Fin n) → Nat, A.sum lost ≤ d →
      Inner E (A.filter (fun u => lost u < w u))) ↔
    ((∀ j : Fin 1, d < (A.filter (fun u =>
        Disjoint u (Finset.univ.filter (fun i : Fin n => (fun _ : Fin n => (0 : Fin 1)) i = j)) ∧
        u ∪ Finset.univ.filter (fun i : Fin n => (fun _ : Fin n => (0 : Fin 1)) i = j) ∈ A)).sum
      (fun u => min (w u)
        (w (u ∪ Finset.univ.filter (fun i : Fin n => (fun _ : Fin n => (0 : Fin 1)) i = j))))) ∧
    (∀ f ∈ tgt E, ∀ g ∈ tgt E, f ≠ g → d < (A.filter (fun u => ev f u ≠ ev g u)).sum w) ∧
    ∀ f ∈ tgt E, ∀ g ∈ rawF E, d < (A.filter (fun u => ev f u ≠ ev g u)).sum w) := by
  have surj : Function.Surjective (fun _ : Fin n => (0 : Fin 1)) :=
    fun j => ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩
  have part : ∀ V : Finset (Fin n), (∀ e ∈ E, e.1 ∈ V ↔ e.2 ∈ V) ↔
      ∀ i k, (fun _ : Fin n => (0 : Fin 1)) i = (fun _ : Fin n => (0 : Fin 1)) k →
        (i ∈ V ↔ k ∈ V) := by
    intro V
    constructor
    · intro h i k _
      rcases conn V h with rfl | rfl <;> simp
    · intro h e _
      exact h e.1 e.2 rfl
  have h := GraphSampleDistance.criterion n 1 E (fun _ => 0) surj sorted part
  exact h A w d pos

theorem block_sum {n k : Nat} (rows : Fin k → Finset (Fin n)) (A : Finset (Finset (Fin n)))
    (hA : ∀ u, u ∈ A ↔ ∃ s, rows s = u) :
    (A.filter (fun u => Disjoint u Finset.univ ∧ u ∪ Finset.univ ∈ A)).sum
      (fun u => min (wt rows u) (wt rows (u ∪ Finset.univ))) =
      min (wt rows ∅) (wt rows Finset.univ) := by
  have hd : ∀ u : Finset (Fin n), Disjoint u Finset.univ ↔ u = ∅ := by
    intro u
    rw [Finset.disjoint_left]
    constructor
    · intro h
      ext x
      simp only [Finset.notMem_empty, iff_false]
      exact fun hx => h hx (Finset.mem_univ x)
    · rintro rfl
      simp
  have hu : ∀ u : Finset (Fin n), u ∪ Finset.univ = Finset.univ :=
    fun u => Finset.union_eq_right.mpr (Finset.subset_univ u)
  have wt0 : ∀ u, u ∉ A → wt rows u = 0 := by
    intro u hu'
    unfold wt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact hu' ((hA u).mpr ⟨s, hs⟩)
  simp only [hd, hu]
  by_cases h0 : (∅ : Finset (Fin n)) ∈ A
  · by_cases h1 : (Finset.univ : Finset (Fin n)) ∈ A
    · have : A.filter (fun u => u = ∅ ∧ Finset.univ ∈ A) = {∅} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h, _⟩; exact h
        · rintro rfl; exact ⟨h0, rfl, h1⟩
      rw [this, Finset.sum_singleton]
    · have : A.filter (fun u => u = ∅ ∧ Finset.univ ∈ A) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, h⟩; exact h1 h
      rw [this, Finset.sum_empty, wt0 _ h1, Nat.min_zero]
  · have : A.filter (fun u => u = ∅ ∧ Finset.univ ∈ A) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨h, rfl, _⟩; exact h0 h
    rw [this, Finset.sum_empty, wt0 _ h0, Nat.zero_min]

theorem rhs_iff {n k : Nat} (E : Finset (Fin n × Fin n)) (rows : Fin k → Finset (Fin n))
    (d : Nat) (A : Finset (Finset (Fin n))) (hA : ∀ u, u ∈ A ↔ ∃ s, rows s = u) :
    ((∀ j : Fin 1, d < (A.filter (fun u =>
        Disjoint u (Finset.univ.filter (fun i : Fin n => (fun _ : Fin n => (0 : Fin 1)) i = j)) ∧
        u ∪ Finset.univ.filter (fun i : Fin n => (fun _ : Fin n => (0 : Fin 1)) i = j) ∈ A)).sum
      (fun u => min (wt rows u)
        (wt rows (u ∪ Finset.univ.filter
          (fun i : Fin n => (fun _ : Fin n => (0 : Fin 1)) i = j))))) ∧
    (∀ f ∈ tgt E, ∀ g ∈ tgt E, f ≠ g → d < (A.filter (fun u => ev f u ≠ ev g u)).sum (wt rows)) ∧
    ∀ f ∈ tgt E, ∀ g ∈ rawF E, d < (A.filter (fun u => ev f u ≠ ev g u)).sum (wt rows)) ↔
    Good E rows d := by
  have hblock : ∀ j : Fin 1,
      Finset.univ.filter (fun i : Fin n => (fun _ : Fin n => (0 : Fin 1)) i = j) = Finset.univ :=
    fun j => Finset.filter_true_of_mem (fun i _ => Subsingleton.elim _ _)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h0 := h1 0
    rw [hblock 0, block_sum rows A hA] at h0
    refine ⟨(lt_min_iff.mp h0).1, (lt_min_iff.mp h0).2, fun f hf g hg hfg => ?_,
      fun f hf g hg => ?_⟩
    · rw [← sum_wt rows A hA]; exact h2 f hf g hg hfg
    · rw [← sum_wt rows A hA]; exact h3 f hf g hg
  · rintro ⟨g0, g1, g2, g3⟩
    refine ⟨fun j => ?_, fun f hf g hg hfg => ?_, fun f hf g hg => ?_⟩
    · rw [hblock j, block_sum rows A hA]; exact lt_min_iff.mpr ⟨g0, g1⟩
    · rw [sum_wt rows A hA]; exact g2 f hf g hg hfg
    · rw [sum_wt rows A hA]; exact g3 f hf g hg

theorem main_core : ∀ (n : Nat) (E : Finset (Fin n × Fin n)), 2 ≤ n →
  (∀ e ∈ E, e.1 < e.2) →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ) →
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    S.Nonempty ∧ n+3*E.card-S.card ≤ p
  let robust := fun (d b : Nat) => ∃ k : Nat, k ≤ b ∧ ∃ rows : Fin k → W,
    ∀ erased : Finset (Fin k), erased.card ≤ d → keeps ((Finset.univ \ erased).image rows)
  let adj := fun i j : Fin n => (i,j) ∈ E ∨ (j,i) ∈ E
  (∃ v : Fin n, ∀ i, i ≠ v → adj i v) →
  ∀ (d r : Nat), 2*r*((n/2)*(n-n/2)) = n*(n-1)*(d+1) →
    (robust d (2*(d+1)+2*r) ↔ ∃ word : Fin n → Finset (Fin r),
      ∀ i j, i ≠ j → ((word i \ word j) ∪ (word j \ word i)).card = d+1) := by
  intro n E hn sorted conn W bit neg same raw need keeps robust adj huniv d r harith
  have hbank : ∀ S : Finset (Fin n), (raw ∪ S.image neg).toList = bankL E S := by
    intro S
    unfold bankL
    have hs : same = fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u) := by
      funext e u
      simp only [same, bit]
      by_cases a : e.1 ∈ u <;> by_cases b : e.2 ∈ u <;> simp [a, b]
    have hn' : neg = fun i u => decide (i ∉ u) := by
      funext i u
      simp only [neg, bit]
      by_cases a : i ∈ u <;> simp [a]
    simp only [raw, hs, hn', bit]
    rfl
  have hneed : need = (tgt E).image ev := by
    simp only [need, neg, bit, tgt, Finset.image_union, Finset.image_image]
    rfl
  have hcov : ∀ S : Finset (Fin n), S.Nonempty ↔
      ∀ j : Fin 1, ∃ i ∈ S, (fun _ : Fin n => (0 : Fin 1)) i = j := by
    intro S
    constructor
    · rintro ⟨i, hi⟩ j; exact ⟨i, hi, Subsingleton.elim _ _⟩
    · intro h; obtain ⟨i, hi, _⟩ := h 0; exact ⟨i, hi⟩
  have hk : ∀ B : Finset (Finset (Fin n)), keeps B ↔ Inner E B := by
    intro B
    simp only [keeps]
    unfold Inner
    apply forall_congr'; intro S; apply forall_congr'; intro p
    rw [hbank S, hneed, hcov S]
  have bridge : ∀ (k : Nat) (rows : Fin k → Finset (Fin n)),
      (∀ erased : Finset (Fin k), erased.card ≤ d → keeps ((Finset.univ \ erased).image rows)) ↔
        Good E rows d := by
    intro k rows
    have hA : ∀ u, u ∈ Finset.univ.image rows ↔ ∃ s, rows s = u := by
      intro u; simp
    have pos : ∀ u ∈ Finset.univ.image rows, 0 < wt rows u := by
      intro u hu
      obtain ⟨s, hs⟩ := (hA u).mp hu
      unfold wt
      exact Finset.card_pos.mpr ⟨s, by simp [hs]⟩
    exact ((forall_congr' fun er => imp_congr_right fun _ => hk _).trans
      (erasedIff rows d (Inner E) (Finset.univ.image rows) hA)).trans
      ((crit1 E hn sorted conn _ _ d pos).trans (rhs_iff E rows d _ hA))
  simp only [robust]
  constructor
  · rintro ⟨k, hk', rows, hrows⟩
    obtain ⟨v, hv⟩ := huniv
    exact forward E hn v hv d r k harith hk' rows ((bridge k rows).mp hrows)
  · rintro ⟨word, hword⟩
    exact ⟨(d + 1 + (d + 1)) + (r + r), by omega, rowsB word (d + 1),
      (bridge _ _).mpr (backward E sorted d r word hword)⟩

end

end Main

end PEqualNP.Outside.L_meta_53204_aux

theorem PEqualNP.Outside.L_meta_53204 : ∀ (n : Nat) (E : Finset (Fin n × Fin n)), 2 ≤ n →
  (∀ e ∈ E, e.1 < e.2) →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    S.Nonempty ∧ n+3*E.card-S.card ≤ p
  let robust := fun (d b : Nat) => ∃ k : Nat, k ≤ b ∧ ∃ rows : Fin k → W,
    ∀ erased : Finset (Fin k), erased.card ≤ d → keeps ((Finset.univ \ erased).image rows)
  let adj := fun i j : Fin n => (i,j) ∈ E ∨ (j,i) ∈ E
  (∃ v : Fin n, ∀ i, i ≠ v → adj i v) →
  ∀ (d r : Nat), 2*r*((n/2)*(n-n/2)) = n*(n-1)*(d+1) →
    (robust d (2*(d+1)+2*r) ↔ ∃ word : Fin n → Finset (Fin r),
      ∀ i j, i ≠ j → ((word i \ word j) ∪ (word j \ word i)).card = d+1) := by
  intro n E hn sorted conn
  have h := PEqualNP.Outside.L_meta_53204_aux.Main.main_core n E hn sorted conn
  dsimp only at h ⊢
  intro huniv d r harith
  convert h huniv d r harith
