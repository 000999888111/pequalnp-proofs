import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1996

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Relation Classical
open scoped BigOperators

noncomputable section

def deps (n : ℕ) (C : Circuit) (v : ℕ) : Finset ℕ :=
  if v < n then ∅ else (gateAt C (v-n)).inputs.toFinset

lemma deps_lt {n : ℕ} {C : Circuit} (h : ReadsBack n C) {v i : ℕ}
    (hv : v < n+C.size) (hi : i ∈ deps n C v) : i < v := by
  by_cases hvn : v < n
  · simp [deps, hvn] at hi
  · have hj : v-n < C.gates.length := by unfold Circuit.size at hv; omega
    have hb := h (v-n) hj i (by simpa [deps, hvn] using hi)
    omega

lemma deps_card {n : ℕ} {C : Circuit} (h : FanInTwo C) {v : ℕ}
    (hv : v < n+C.size) : (deps n C v).card ≤ 2 := by
  by_cases hn : v < n
  · simp [deps, hn]
  · have hj : v-n < C.gates.length := by unfold Circuit.size at hv; omega
    have hg : gateAt C (v-n) ∈ C.gates := by
      simp [gateAt, List.getD_eq_getElem?_getD, hj, List.getElem_mem]
    simpa only [deps, if_neg hn] using
      (List.toFinset_card_le (gateAt C (v-n)).inputs).trans (h _ hg).2

def runGates (gs : List Gate) (u : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) u

lemma run_length (gs : List Gate) (u : List Bool) :
    (runGates gs u).length = u.length + gs.length := by
  induction gs generalizing u with
  | nil => simp [runGates]
  | cons g gs ih =>
    change (runGates gs (u ++ [_])).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma run_prefix (gs : List Gate) (u : List Bool) :
    ∃ z, runGates gs u = u ++ z := by
  induction gs generalizing u with
  | nil => exact ⟨[], by simp [runGates]⟩
  | cons g gs ih =>
    obtain ⟨z, hz⟩ := ih (u ++ [g.op.eval (g.inputs.map fun i => u.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => u.getD i false)] ++ z, ?_⟩
    change runGates gs (u ++ [_]) = _
    simpa only [List.append_assoc] using hz

lemma prefix_value {u z : List Bool} {v : ℕ} (hv : v < u.length) :
    (u ++ z).getD v false = u.getD v false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hv]

def value (C : Circuit) (u : List Bool) (v : ℕ) : Bool :=
  (C.wires u).getD v false

lemma value_input {C : Circuit} {u : List Bool} {v : ℕ} (hv : v < u.length) :
    value C u v = u.getD v false := by
  obtain ⟨z, hz⟩ := run_prefix C.gates u
  unfold value Circuit.wires
  change (runGates C.gates u).getD v false = _
  rw [hz, prefix_value hv]

lemma value_gate {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {u : List Bool} (hu : u.length = n) {j : ℕ} (hj : j < C.size) :
    value C u (n+j) = (gateAt C j).op.eval
      ((gateAt C j).inputs.map (value C u)) := by
  have hj' : j < C.gates.length := hj
  let p := runGates (C.gates.take j) u
  let g := gateAt C j
  have hsplit : C.gates = C.gates.take j ++ g :: C.gates.drop (j+1) := by
    have eqg : g = C.gates[j] := by
      simp [g, gateAt, List.getD_eq_getElem?_getD, hj']
    rw [eqg, ← List.drop_eq_getElem_cons hj', List.take_append_drop]
  have plen : p.length = n+j := by
    simp [p, run_length, hu, Nat.min_eq_left hj'.le]
  let b := g.op.eval (g.inputs.map fun i => p.getD i false)
  have horig : C.wires u = runGates (C.gates.drop (j+1)) (p ++ [b]) := by
    unfold Circuit.wires
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
    rfl
  obtain ⟨z, hz⟩ := run_prefix (C.gates.drop (j+1)) (p ++ [b])
  have hw : C.wires u = (p ++ [b]) ++ z := horig.trans hz
  have head : value C u (n+j) = b := by
    unfold value
    rw [hw, prefix_value (by simp [plen])]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, plen]
  rw [head]
  change g.op.eval _ = g.op.eval _
  congr 1
  apply List.map_congr_left
  intro i hi
  have ilt : i < p.length := by rw [plen]; exact back _ hj' _ hi
  unfold value
  rw [hw, List.append_assoc, prefix_value ilt]

lemma value_gate_congr {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {u u' : List Bool} (hu : u.length = n) (hu' : u'.length = n)
    {v : ℕ} (hvn : n ≤ v) (hv : v < n+C.size)
    (agree : ∀ i ∈ deps n C v, value C u i = value C u' i) :
    value C u v = value C u' v := by
  have h := value_gate back hu (j := v-n) (by omega)
  have h' := value_gate back hu' (j := v-n) (by omega)
  rw [Nat.add_sub_of_le hvn] at h h'
  rw [h, h']
  congr 1
  apply List.map_congr_left
  intro i hi
  exact agree i (by simp [deps, Nat.not_lt.mpr hvn, hi])


def Edge (n : ℕ) (C : Circuit) (i v : ℕ) : Prop :=
  v < n+C.size ∧ i ∈ deps n C v

def Live (n : ℕ) (C : Circuit) (r i : ℕ) : Prop :=
  ReflTransGen (Edge n C) i r

lemma edge_lt {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {i v : ℕ} (h : Edge n C i v) : i < v :=
  deps_lt back h.1 h.2

lemma live_le {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {r i : ℕ} (h : Live n C r i) : i ≤ r := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (edge_lt back e).le

lemma live_agree {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {u u' : List Bool} (hu : u.length = n) (hu' : u'.length = n)
    {r : ℕ} (hr : r < n+C.size)
    (agree : ∀ i < n, Live n C r i → u.getD i false = u'.getD i false) :
    value C u r = value C u' r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : r < n
    · rw [value_input (by omega), value_input (by omega)]
      exact agree r h ReflTransGen.refl
    · apply value_gate_congr back hu hu' (by omega) hr
      intro i hi
      have e : Edge n C i r := ⟨hr, hi⟩
      have ilt := edge_lt back e
      exact ih i ilt (by omega) (fun k hk path => agree k hk (path.tail e))

-- Retain one reader on a path to the tap for every live wire other than the tap.
def next (n : ℕ) (C : Circuit) (r i : ℕ) : ℕ :=
  if h : ∃ v, Edge n C i v ∧ Live n C r v then Classical.choose h else i

lemma next_spec {n : ℕ} {C : Circuit} {r i : ℕ}
    (hi : Live n C r i) (hir : i ≠ r) :
    Edge n C i (next n C r i) ∧ Live n C r (next n C r i) := by
  have ex : ∃ v, Edge n C i v ∧ Live n C r v :=
    hi.cases_head.resolve_left hir
  simpa only [next, dif_pos ex] using Classical.choose_spec ex

def TreeEdge (n : ℕ) (C : Circuit) (r i v : ℕ) : Prop :=
  Edge n C i v ∧ v = next n C r i

def Below (n : ℕ) (C : Circuit) (r t i : ℕ) : Prop :=
  ReflTransGen (TreeEdge n C r) i t

lemma below_le {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {r t i : ℕ} (h : Below n C r t i) : i ≤ t := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (edge_lt back e.1).le

lemma below_root {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {r i : ℕ} (hi : Live n C r i) : Below n C r r i := by
  generalize hm : r-i = m
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    by_cases h : i = r
    · subst i
      exact ReflTransGen.refl
    · have spec := next_spec hi h
      have ilt := edge_lt back spec.1
      have vle := live_le back spec.2
      exact (ih _ (by omega) spec.2 rfl).head ⟨spec.1, rfl⟩

lemma tree_cross {n : ℕ} {C : Circuit} {r t i v : ℕ}
    (e : TreeEdge n C r i v)
    (cross : ¬ (Below n C r t i ↔ Below n C r t v)) : i = t := by
  by_contra ne
  apply cross
  constructor
  · intro p
    obtain ⟨k, ek, pk⟩ := p.cases_head.resolve_left ne
    have eq : k = v := ek.2.trans e.2.symm
    exact eq ▸ pk
  · exact fun p => p.head e

def weight (n : ℕ) (C : Circuit) (r : ℕ) (B : Finset ℕ) (v : ℕ) : ℕ :=
  (B.filter (Below n C r v)).card

-- The first subtree meeting the threshold is formed from at most two smaller subtrees.
lemma balanced {n : ℕ} {C : Circuit} (back : ReadsBack n C) (fanin : FanInTwo C)
    {r : ℕ} (hr : r < n+C.size) (B : Finset ℕ) (raw : ∀ i ∈ B, i < n)
    (all : ∀ i ∈ B, Live n C r i) (k : ℕ) (hk : 2 ≤ k) (hB : k ≤ B.card) :
    ∃ t ≤ r, k ≤ weight n C r B t ∧ weight n C r B t ≤ 2*(k-1) := by
  classical
  have root : weight n C r B r = B.card := by
    unfold weight
    rw [Finset.filter_eq_self.mpr (fun i hi => below_root back (all i hi))]
  let ex : ∃ v, k ≤ weight n C r B v := ⟨r, by omega⟩
  let t := Nat.find ex
  have ht : k ≤ weight n C r B t := Nat.find_spec ex
  have tr : t ≤ r := Nat.find_min' ex (by omega)
  have min : ∀ j < t, weight n C r B j < k := fun j hj =>
    Nat.lt_of_not_ge (Nat.find_min ex hj)
  have tn : n ≤ t := by
    by_contra! h
    have sub : B.filter (Below n C r t) ⊆ {t} := by
      intro i hi
      have path := (Finset.mem_filter.mp hi).2
      rcases path.cases_tail with eq | ⟨j, _, e⟩
      · simpa using eq.symm
      · have he := e.1.2
        simp [deps, h] at he
    have le := Finset.card_le_card sub
    simp at le
    unfold weight at ht
    omega
  let D := deps n C t
  have bound : (B.filter (Below n C r t)).card ≤
      ∑ j ∈ D, weight n C r B j := by
    have sub : B.filter (Below n C r t) ⊆ D.biUnion (fun j => B.filter (Below n C r j)) := by
      intro i hi
      obtain ⟨hi, path⟩ := Finset.mem_filter.mp hi
      rcases path.cases_tail with eq | ⟨j, p, e⟩
      · have := raw i hi
        omega
      · exact Finset.mem_biUnion.mpr ⟨j, e.1.2, Finset.mem_filter.mpr ⟨hi,p⟩⟩
    exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le)
  refine ⟨t, tr, ht, ?_⟩
  calc
    _ ≤ ∑ j ∈ D, weight n C r B j := bound
    _ ≤ ∑ _j ∈ D, (k-1) := Finset.sum_le_sum fun j hj =>
      Nat.le_sub_one_of_lt (min j (deps_lt back (by omega) hj))
    _ = D.card * (k-1) := by simp
    _ ≤ 2*(k-1) := Nat.mul_le_mul_right _ (deps_card fanin (by omega : t < n+C.size))


def rawLive (n : ℕ) (C : Circuit) (r : ℕ) : Finset ℕ :=
  (Finset.range n).filter (Live n C r)

def gateLive (n : ℕ) (C : Circuit) (r : ℕ) : Finset ℕ :=
  (Finset.range (n+C.size)).filter fun i => n ≤ i ∧ Live n C r i

def allLive (n : ℕ) (C : Circuit) (r : ℕ) : Finset ℕ :=
  rawLive n C r ∪ gateLive n C r

lemma mem_allLive {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {r i : ℕ} (hr : r < n+C.size) :
    i ∈ allLive n C r ↔ Live n C r i := by
  unfold allLive rawLive gateLive
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.elim And.right (fun e => e.2.2)
  · intro h
    have le := live_le back h
    by_cases hi : i < n
    · exact Or.inl ⟨hi,h⟩
    · exact Or.inr ⟨by omega,by omega,h⟩

lemma card_allLive (n : ℕ) (C : Circuit) (r : ℕ) :
    (allLive n C r).card = (rawLive n C r).card + (gateLive n C r).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [rawLive, gateLive, Finset.mem_filter, Finset.mem_range] at hi hj
  omega

def edges (n : ℕ) (C : Circuit) (r : ℕ) : Finset (ℕ × ℕ) :=
  (gateLive n C r).biUnion fun v => (deps n C v).image fun i => (i,v)

lemma mem_edges {n : ℕ} {C : Circuit} {r i v : ℕ} :
    (i,v) ∈ edges n C r ↔ Edge n C i v ∧ Live n C r v := by
  simp only [edges, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨v', hv, i', hi, rfl, rfl⟩
    simp only [gateLive, Finset.mem_filter, Finset.mem_range] at hv
    exact ⟨⟨hv.1, hi⟩, hv.2.2⟩
  · rintro ⟨⟨hv,hi⟩,path⟩
    have vn : n ≤ v := by
      by_contra! h
      simp [deps,h] at hi
    exact ⟨v, by simp [gateLive,hv,vn,path], i, hi, rfl,rfl⟩

lemma edges_bound {n : ℕ} {C : Circuit} (fanin : FanInTwo C) (r : ℕ) :
    (edges n C r).card ≤ 2*(gateLive n C r).card := by
  unfold edges
  calc
    _ ≤ ∑ v ∈ gateLive n C r, ((deps n C v).image fun i => (i,v)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ gateLive n C r, 2 := by
      apply Finset.sum_le_sum
      intro v hv
      exact Finset.card_image_le.trans (deps_card fanin (by
        simpa only [gateLive, Finset.mem_filter, Finset.mem_range] using
          (Finset.mem_filter.mp hv).1))
    _ = _ := by simp [Nat.mul_comm]

def treeEdges (n : ℕ) (C : Circuit) (r : ℕ) : Finset (ℕ × ℕ) :=
  ((allLive n C r).erase r).image (fun i => (i,next n C r i))

def crossing (n : ℕ) (C : Circuit) (r t : ℕ) : Finset (ℕ × ℕ) :=
  (edges n C r).filter fun e => ¬ (Below n C r t e.1 ↔ Below n C r t e.2)

-- A subtree cut crosses at most one retained edge and at most all discarded edges.
lemma crossing_bound {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    (fanin : FanInTwo C) {r : ℕ} (hr : r < n+C.size) (t : ℕ) :
    (crossing n C r t).card + (rawLive n C r).card ≤ C.size + 2 := by
  have sub : treeEdges n C r ⊆ edges n C r := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hne,hl⟩ := Finset.mem_erase.mp hi
    exact mem_edges.mpr (next_spec ((mem_allLive back hr).mp hl) hne)
  have tc : (treeEdges n C r).card + 1 = (allLive n C r).card := by
    unfold treeEdges
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    exact Finset.card_erase_add_one ((mem_allLive back hr).mpr ReflTransGen.refl)
  have cc : crossing n C r t ⊆ insert (t,next n C r t) (edges n C r \ treeEdges n C r) := by
    intro p hp
    obtain ⟨he,hcross⟩ := Finset.mem_filter.mp hp
    by_cases ht : p ∈ treeEdges n C r
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      have te : TreeEdge n C r i (next n C r i) := ⟨(mem_edges.mp he).1,rfl⟩
      have it := tree_cross te hcross
      subst i
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨he,ht⟩)
  have cb := (Finset.card_le_card cc).trans (Finset.card_insert_le _ _)
  have sd := Finset.card_sdiff_add_card_eq_card sub
  have eb := edges_bound (n := n) fanin r
  have ac := card_allLive n C r
  have gc : (gateLive n C r).card ≤ C.size := by
    have subg : gateLive n C r ⊆ (Finset.range C.size).image (fun j => n+j) := by
      intro v hv
      simp only [gateLive, Finset.mem_filter, Finset.mem_range] at hv
      exact Finset.mem_image.mpr ⟨v-n, Finset.mem_range.mpr (by omega), by omega⟩
    exact (Finset.card_le_card subg).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  omega

-- Equal crossing values allow each side to use its original evaluation on a mixed input.
lemma glue {n : ℕ} {C : Circuit} (back : ReadsBack n C)
    {r t : ℕ} (hr : r < n+C.size)
    {left right mix : List Bool} (hl : left.length = n) (hh : right.length = n)
    (hm : mix.length = n)
    (raw : ∀ i < n, Live n C r i →
      mix.getD i false = if Below n C r t i then left.getD i false else right.getD i false)
    (messages : ∀ e ∈ crossing n C r t, value C left e.1 = value C right e.1) :
    value C mix r = if Below n C r t r then value C left r else value C right r := by
  suffices ∀ v, Live n C r v →
      value C mix v = if Below n C r t v then value C left v else value C right v from
    this r ReflTransGen.refl
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro live
    have vb : v < n+C.size := (live_le back live).trans_lt hr
    by_cases vn : v < n
    · rw [value_input (by omega), value_input (by omega), value_input (by omega)]
      exact raw v vn live
    · have dep : ∀ i ∈ deps n C v, value C mix i =
          if Below n C r t v then value C left i else value C right i := by
        intro i hi
        have e : Edge n C i v := ⟨vb,hi⟩
        have eq := ih i (edge_lt back e) (live.head e)
        rw [eq]
        by_cases a : Below n C r t i <;> by_cases b : Below n C r t v
        · simp [a,b]
        · simpa [a,b] using messages (i,v) (Finset.mem_filter.mpr ⟨mem_edges.mpr ⟨e,live⟩, by simp [a,b]⟩)
        · simpa [a,b] using (messages (i,v) (Finset.mem_filter.mpr ⟨mem_edges.mpr ⟨e,live⟩, by simp [a,b]⟩)).symm
        · simp [a,b]
      by_cases side : Below n C r t v
      · simp only [if_pos side] at dep ⊢
        exact value_gate_congr back hm hl (by omega) vb dep
      · simp only [if_neg side] at dep ⊢
        exact value_gate_congr back hm hh (by omega) vb dep


def hot {q : ℕ} (a : Fin q) : List Bool :=
  List.ofFn fun i : Fin q => decide (i = a)

def coords {q : ℕ} (a b x y : Fin q) : Fin 4 → Fin q := ![a,b,x,y]

def word {q : ℕ} (z : Fin 4 → Fin q) : List Bool :=
  hot (z 0) ++ hot (z 1) ++ hot (z 2) ++ hot (z 3) ++ [false,true]

def loc {q : ℕ} (j : Fin 4) (i : Fin q) : ℕ := j.val*q+i.val

lemma loc_lt {q : ℕ} (j : Fin 4) (i : Fin q) : loc j i < 4*q := by
  have hj := j.isLt
  have hi := i.isLt
  have m := Nat.mul_le_mul_right q (show j.val+1 ≤ 4 by omega)
  rw [Nat.succ_mul] at m
  unfold loc
  omega

lemma loc_inj {q : ℕ} {j k : Fin 4} {i l : Fin q} (e : loc j i = loc k l) :
    j = k ∧ i = l := by
  have hi := i.isLt
  have hl := l.isLt
  have e' : j.val*q+i.val = k.val*q+l.val := e
  have je : j.val = k.val := by
    rcases lt_trichotomy j.val k.val with h | h | h
    · have m := Nat.mul_le_mul_right q (show j.val+1 ≤ k.val by omega)
      rw [Nat.succ_mul] at m
      omega
    · exact h
    · have m := Nat.mul_le_mul_right q (show k.val+1 ≤ j.val by omega)
      rw [Nat.succ_mul] at m
      omega
  rw [je] at e'
  exact ⟨Fin.ext je,Fin.ext (by omega)⟩

lemma exists_loc {q i : ℕ} (hq : 0 < q) (hi : i < 4*q) :
    ∃ j : Fin 4, ∃ k : Fin q, i = loc j k := by
  refine ⟨⟨i/q, (Nat.div_lt_iff_lt_mul hq).mpr hi⟩, ⟨i%q, Nat.mod_lt _ hq⟩, ?_⟩
  simpa [loc, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div i q).symm

lemma hot_length {q : ℕ} (a : Fin q) : (hot a).length = q := by simp [hot]

lemma word_length {q : ℕ} (z : Fin 4 → Fin q) : (word z).length = 4*q+2 := by
  simp only [word, List.length_append, hot_length, List.length_cons, List.length_nil]
  omega

lemma hot_at {q : ℕ} (a i : Fin q) :
    (hot a).getD i.val false = decide (i = a) := by
  simp [hot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt]

lemma append_getD_skip (l r : List Bool) (i : ℕ) :
    (l ++ r).getD (l.length+i) false = r.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

lemma word_at {q : ℕ} (z : Fin 4 → Fin q) (j : Fin 4) (i : Fin q) :
    (word z).getD (loc j i) false = decide (i = z j) := by
  have hi := i.isLt
  have skip (a : Fin q) (l : List Bool) (k : ℕ) :
      (hot a ++ l).getD (q+k) false = l.getD k false := by
    simpa only [hot_length] using append_getD_skip (hot a) l k
  have read (a : Fin q) (l : List Bool) :
      (hot a ++ l).getD i.val false = decide (i = a) := by
    rw [prefix_value (by simpa only [hot_length] using hi), hot_at]
  fin_cases j
  · change (word z).getD (loc 0 i) false = decide (i = z 0)
    have eq : loc (0 : Fin 4) i = i.val := by simp [loc]
    simp only [word, eq, List.append_assoc, read]
  · have eq : loc (1 : Fin 4) i = q+i.val := by simp [loc]
    change (word z).getD (loc 1 i) false = decide (i = z 1)
    simp only [word, eq, List.append_assoc, skip, read]
  · have eq : loc (2 : Fin 4) i = q+(q+i.val) := by simp [loc]; omega
    change (word z).getD (loc 2 i) false = decide (i = z 2)
    simp only [word, eq, List.append_assoc, skip, read]
  · have eq : loc (3 : Fin 4) i = q+(q+(q+i.val)) := by simp [loc]; omega
    change (word z).getD (loc 3 i) false = decide (i = z 3)
    simp only [word, eq, List.append_assoc, skip, read]

lemma word_const {q : ℕ} (z z' : Fin 4 → Fin q) {i : ℕ} (h : 4*q ≤ i) :
    (word z).getD i false = (word z').getD i false := by
  have hp (f : Fin 4 → Fin q) :
      (hot (f 0) ++ hot (f 1) ++ hot (f 2) ++ hot (f 3)).length = 4*q := by
    simp only [List.length_append,hot_length]
    omega
  unfold word
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hp]; exact h),
    List.getElem?_append_right (by rw [hp]; exact h), hp, hp]

lemma word_agree {q : ℕ} (hq : 0 < q) (z z' : Fin 4 → Fin q)
    (P : ℕ → Prop)
    (h : ∀ j i, P (loc j i) → (i = z j ↔ i = z' j)) :
    ∀ v, P v → (word z).getD v false = (word z').getD v false := by
  intro v hv
  by_cases vb : v < 4*q
  · obtain ⟨j,i,rfl⟩ := exists_loc hq vb
    rw [word_at,word_at]
    exact decide_eq_decide.mpr (h j i hv)
  · exact word_const _ _ (by omega)

def Correct (q : ℕ) (C : Circuit) (r : ℕ) : Prop :=
  ∀ a b x y : Fin q, value C (word (coords a b x y)) r =
    decide (y.val = (a.val*x.val+b.val)%q)

lemma differs_at {q : ℕ} (hq : 64 ≤ q) {C : Circuit} {r : ℕ}
    (correct : Correct q C r) (j : Fin 4) (i k : Fin q) (ne : i ≠ k) :
    ∃ z z' : Fin 4 → Fin q, z j = i ∧ z' j = k ∧
      (∀ l ≠ j, z l = z' l) ∧ value C (word z) r ≠ value C (word z') r := by
  let O : Fin q := ⟨0, by omega⟩
  let I : Fin q := ⟨1, by omega⟩
  have hi := i.isLt
  have hk := k.isLt
  have nv : i.val ≠ k.val := fun e => ne (Fin.ext e)
  have nv' : k.val ≠ i.val := Ne.symm nv
  fin_cases j
  · refine ⟨coords i O I i,coords k O I i,rfl,rfl,?_,?_⟩
    · intro l hl
      fin_cases l <;> first | rfl | exact (hl rfl).elim
    · rw [correct,correct]
      simp [O,I,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk,nv]
  · refine ⟨coords O i O i,coords O k O i,rfl,rfl,?_,?_⟩
    · intro l hl
      fin_cases l <;> first | rfl | exact (hl rfl).elim
    · rw [correct,correct]
      simp [O,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk,nv]
  · refine ⟨coords I O i i,coords I O k i,rfl,rfl,?_,?_⟩
    · intro l hl
      fin_cases l <;> first | rfl | exact (hl rfl).elim
    · rw [correct,correct]
      simp [O,I,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk,nv]
  · refine ⟨coords O i O i,coords O i O k,rfl,rfl,?_,?_⟩
    · intro l hl
      fin_cases l <;> first | rfl | exact (hl rfl).elim
    · rw [correct,correct]
      simp [O,Nat.mod_eq_of_lt hi,nv']

def bank {q : ℕ} (P : ℕ → Prop) (j : Fin 4) : Finset (Fin q) :=
  Finset.univ.filter fun i => P (loc j i)

lemma mem_bank {q : ℕ} {P : ℕ → Prop} {j : Fin 4} {i : Fin q} :
    i ∈ bank P j ↔ P (loc j i) := by simp [bank]

lemma bank_live {q : ℕ} (hq : 64 ≤ q) {C : Circuit} {r : ℕ}
    (back : ReadsBack (4*q+2) C) (hr : r < 4*q+2+C.size)
    (correct : Correct q C r) (j : Fin 4) :
    q ≤ (bank (q := q) (Live (4*q+2) C r) j).card + 1 := by
  have miss : (bank (q := q) (fun v => ¬ Live (4*q+2) C r v) j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi k hk
    have il := mem_bank.mp hi
    have kl := mem_bank.mp hk
    by_contra ne
    obtain ⟨z,z',zi,zk,same,diff⟩ := differs_at hq correct j i k ne
    apply diff
    apply live_agree back (word_length z) (word_length z') hr
    intro v _ hv
    exact word_agree (by omega) z z' (Live (4*q+2) C r) (fun l u hu => by
      by_cases eq : l = j
      · subst l
        rw [zi,zk]
        have ni : u ≠ i := fun e => il (e ▸ hu)
        have nk : u ≠ k := fun e => kl (e ▸ hu)
        simp [ni,nk]
      · rw [same l eq]) v hv
  have compl : (Finset.univ : Finset (Fin q)) \ bank (Live (4*q+2) C r) j =
      bank (fun v => ¬ Live (4*q+2) C r v) j := by
    ext i
    simp [mem_bank]
  have sum := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (bank (q := q) (Live (4*q+2) C r) j))
  rw [compl,Finset.card_univ,Fintype.card_fin] at sum
  omega


def bankWires (q : ℕ) (J : Finset (Fin 4)) (P : ℕ → Prop) : Finset ℕ :=
  J.biUnion fun j => (bank (q := q) P j).image (loc j)

lemma mem_bankWires {q : ℕ} {J : Finset (Fin 4)} {P : ℕ → Prop} {v : ℕ} :
    v ∈ bankWires q J P ↔ ∃ j ∈ J, ∃ i : Fin q, P (loc j i) ∧ loc j i = v := by
  simp only [bankWires, Finset.mem_biUnion, Finset.mem_image, mem_bank]

lemma bankWires_card (q : ℕ) (J : Finset (Fin 4)) (P : ℕ → Prop) :
    (bankWires q J P).card = ∑ j ∈ J, (bank (q := q) P j).card := by
  unfold bankWires
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    exact Finset.card_image_of_injective _ (fun _ _ e => (loc_inj e).2)
  · intro j hj k hk ne
    change Disjoint ((bank (q := q) P j).image (loc j)) ((bank (q := q) P k).image (loc k))
    rw [Finset.disjoint_left]
    intro v h vmem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,hl,e⟩ := Finset.mem_image.mp vmem
    exact ne (loc_inj e.symm).1

lemma raw_bound {q : ℕ} (hq : 64 ≤ q) {C : Circuit} {r : ℕ}
    (back : ReadsBack (4*q+2) C) (hr : r < 4*q+2+C.size)
    (correct : Correct q C r) :
    4*q ≤ (rawLive (4*q+2) C r).card + 4 := by
  let L := Live (4*q+2) C r
  have sub : bankWires q Finset.univ L ⊆ rawLive (4*q+2) C r := by
    intro v hv
    obtain ⟨j,hj,i,hl,rfl⟩ := mem_bankWires.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := loc_lt j i; omega),hl⟩
  have bound := Finset.card_le_card sub
  rw [bankWires_card, Fin.sum_univ_four] at bound
  have h0 := bank_live hq back hr correct 0
  have h1 := bank_live hq back hr correct 1
  have h2 := bank_live hq back hr correct 2
  have h3 := bank_live hq back hr correct 3
  change q ≤ (bank (q := q) L 0).card + 1 at h0
  change q ≤ (bank (q := q) L 1).card + 1 at h1
  change q ≤ (bank (q := q) L 2).card + 1 at h2
  change q ≤ (bank (q := q) L 3).card + 1 at h3
  omega

lemma two_cards (q : ℕ) (P : ℕ → Prop) :
    (bankWires q {1,3} P).card =
      (bank (q := q) P 1).card + (bank (q := q) P 3).card := by
  rw [bankWires_card, Finset.sum_insert (by decide), Finset.sum_singleton]

lemma card_bank_compl (q : ℕ) (P : ℕ → Prop) (j : Fin 4) :
    (bank (q := q) P j).card + (bank (q := q) (fun i => ¬ P i) j).card = q := by
  have compl : (Finset.univ : Finset (Fin q)) \ bank P j = bank (fun v => ¬ P v) j := by
    ext i
    simp [mem_bank]
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (bank (q := q) P j))
  rw [compl, Finset.card_univ, Fintype.card_fin, Nat.add_comm] at h
  exact h

lemma both_sides {q : ℕ} (hq : 64 ≤ q) {C : Circuit} (fanin : FanInTwo C)
    {r : ℕ} (hr : r < 4*q+2+C.size) (back : ReadsBack (4*q+2) C)
    (correct : Correct q C r) :
    ∃ t, let P := Below (4*q+2) C r t
      q/2 ≤ (bank (q := q) P 1).card + (bank (q := q) P 3).card ∧
      q ≤ (bank (q := q) (fun i => ¬ P i) 1).card +
        (bank (q := q) (fun i => ¬ P i) 3).card := by
  let L := Live (4*q+2) C r
  let B := bankWires q {1,3} L
  have raw : ∀ v ∈ B, v < 4*q+2 := by
    intro v hv
    obtain ⟨j,_,i,_,rfl⟩ := mem_bankWires.mp hv
    have := loc_lt j i
    omega
  have live : ∀ v ∈ B, Live (4*q+2) C r v := by
    intro v hv
    obtain ⟨j,_,i,hl,rfl⟩ := mem_bankWires.mp hv
    exact hl
  have hB : 2*q-2 ≤ B.card := by
    have h1 := bank_live hq back hr correct 1
    have h3 := bank_live hq back hr correct 3
    have eq := two_cards q L
    change B.card = _ at eq
    change q ≤ (bank (q := q) L 1).card + 1 at h1
    change q ≤ (bank (q := q) L 3).card + 1 at h3
    omega
  obtain ⟨t,_,lo,hi⟩ := balanced back fanin hr B raw live (q/2) (by omega) (by omega)
  let P := Below (4*q+2) C r t
  have insub : B.filter P ⊆ bankWires q {1,3} P := by
    intro v hv
    obtain ⟨hv,hp⟩ := Finset.mem_filter.mp hv
    obtain ⟨j,hj,i,_,rfl⟩ := mem_bankWires.mp hv
    exact mem_bankWires.mpr ⟨j,hj,i,hp,rfl⟩
  have outsub : B \ B.filter P ⊆ bankWires q {1,3} (fun v => ¬ P v) := by
    intro v hv
    obtain ⟨hv,hp⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨j,hj,i,_,rfl⟩ := mem_bankWires.mp hv
    exact mem_bankWires.mpr ⟨j,hj,i,fun p => hp (Finset.mem_filter.mpr ⟨hv,p⟩),rfl⟩
  have sum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset P B)
  have ci := Finset.card_le_card insub
  have co := Finset.card_le_card outsub
  rw [two_cards] at ci co
  change q/2 ≤ (B.filter P).card at lo
  change (B.filter P).card ≤ 2*(q/2-1) at hi
  refine ⟨t, ?_⟩
  change q/2 ≤ (bank (q := q) P 1).card + (bank (q := q) P 3).card ∧
    q ≤ (bank (q := q) (fun i => ¬ P i) 1).card +
      (bank (q := q) (fun i => ¬ P i) 3).card
  omega

lemma opposing {q : ℕ} (hq : 64 ≤ q) (P : ℕ → Prop)
    (ins : q/2 ≤ (bank (q := q) P 1).card + (bank (q := q) P 3).card)
    (outs : q ≤ (bank (q := q) (fun i => ¬ P i) 1).card +
      (bank (q := q) (fun i => ¬ P i) 3).card) :
    (q ≤ 5*(bank (q := q) P 1).card ∧
      q ≤ 5*(bank (q := q) (fun i => ¬ P i) 3).card) ∨
    (q ≤ 5*(bank (q := q) (fun i => ¬ P i) 1).card ∧
      q ≤ 5*(bank (q := q) P 3).card) := by
  have h1 := card_bank_compl q P 1
  have h3 := card_bank_compl q P 3
  omega


lemma word_except {q : ℕ} (hq : 0 < q) (P : ℕ → Prop) (z z' : Fin 4 → Fin q)
    (j : Fin 4) (same : ∀ k ≠ j, z k = z' k)
    (h : ¬ P (loc j (z j))) (h' : ¬ P (loc j (z' j))) :
    ∀ v, P v → (word z).getD v false = (word z').getD v false := by
  apply word_agree hq
  intro k i hi
  by_cases kj : k = j
  · subst k
    have l : i ≠ z j := fun e => h (e ▸ hi)
    have r : i ≠ z' j := fun e => h' (e ▸ hi)
    simp [l,r]
  · rw [same k kj]

lemma correct_shift {q : ℕ} (hq : 64 ≤ q) {C : Circuit} {r : ℕ}
    (correct : Correct q C r) (b x y : Fin q) :
    value C (word (coords (⟨1, by omega⟩ : Fin q) b x y)) r =
      decide (y = x+b) := by
  rw [correct]
  simp only [Nat.one_mul, Fin.ext_iff,Fin.val_add]

-- Fixing the shift in the code makes two positive inputs with the same messages interchangeable across the cut.
lemma transcript_bound {q : ℕ} (hq : 64 ≤ q) {C : Circuit} {r : ℕ}
    (hr : r < 4*q+2+C.size) (back : ReadsBack (4*q+2) C)
    (correct : Correct q C r) (t : ℕ) (U V : Finset (Fin q))
    (sides : let P := Below (4*q+2) C r t
      ((∀ b ∈ U, P (loc 1 b)) ∧ (∀ y ∈ V, ¬ P (loc 3 y))) ∨
      ((∀ b ∈ U, ¬ P (loc 1 b)) ∧ (∀ y ∈ V, P (loc 3 y)))) :
    U.card * V.card ≤ q * 2^(crossing (4*q+2) C r t).card := by
  letI : NeZero q := ⟨by omega⟩
  let n := 4*q+2
  let P := Below n C r t
  let E := crossing n C r t
  let O : Fin q := ⟨1,by omega⟩
  let code : (↥U × ↥V) → (Fin q × (↥E → Bool)) := fun p =>
    let b := p.1.val
    let y := p.2.val
    let x := y-b
    (x, fun e => value C (word (coords O b x y)) e.val.1)
  have inj : Function.Injective code := by
    rintro ⟨b,y⟩ ⟨b',y'⟩ eq
    have shift : y.val-b.val = y'.val-b'.val := congrArg Prod.fst eq
    let x := y.val-b.val
    have yes : y.val = x+b.val := (sub_add_cancel _ _).symm
    have yes' : y'.val = x+b'.val := by
      change y.val-b.val = y'.val-b'.val at shift
      dsimp [x]
      rw [shift,sub_add_cancel]
    let z := coords O b.val x y.val
    let z' := coords O b'.val x y'.val
    let m := coords O b.val x y'.val
    have messages : ∀ e ∈ E, value C (word z) e.1 = value C (word z') e.1 := by
      intro e he
      have h := congrFun (congrArg Prod.snd eq) ⟨e,he⟩
      change value C (word z) e.1 =
        value C (word (coords O b'.val (y'.val-b'.val) y'.val)) e.1 at h
      rw [← shift] at h
      exact h
    have one : value C (word z) r = true := by
      change value C (word (coords O b.val x y.val)) r = _
      rw [correct_shift hq correct]
      simp [yes]
    have two : value C (word z') r = true := by
      change value C (word (coords O b'.val x y'.val)) r = _
      rw [correct_shift hq correct]
      simp [yes']
    have sameB : ∀ k ≠ (3 : Fin 4), m k = z k := by
      intro k hk
      fin_cases k <;> first | rfl | exact (hk rfl).elim
    have sameY : ∀ k ≠ (1 : Fin 4), m k = z' k := by
      intro k hk
      fin_cases k <;> first | rfl | exact (hk rfl).elim
    have mix : value C (word m) r = true := by
      rcases sides with ⟨bl,yr⟩ | ⟨br,yl⟩
      · have gl := glue back hr (word_length z) (word_length z') (word_length m)
          (t := t) (fun i _ _ => by
            by_cases pi : P i
            · rw [if_pos pi]
              exact word_except (by omega) P m z 3 sameB
                (yr _ y'.property) (yr _ y.property) i pi
            · rw [if_neg pi]
              exact word_except (by omega) (fun v => ¬ P v) m z' 1 sameY
                (fun h => h (bl _ b.property)) (fun h => h (bl _ b'.property)) i pi)
          messages
        simpa [one,two] using gl
      · have gl := glue back hr (word_length z') (word_length z) (word_length m)
          (t := t) (fun i _ _ => by
            by_cases pi : P i
            · rw [if_pos pi]
              exact word_except (by omega) P m z' 1 sameY
                (br _ b.property) (br _ b'.property) i pi
            · rw [if_neg pi]
              exact word_except (by omega) (fun v => ¬ P v) m z 3 sameB
                (fun h => h (yl _ y'.property)) (fun h => h (yl _ y.property)) i pi)
          (fun e he => (messages e he).symm)
        simpa [one,two] using gl
    change value C (word (coords O b.val x y'.val)) r = true at mix
    rw [correct_shift hq correct, decide_eq_true_eq] at mix
    have bb : b.val = b'.val := add_left_cancel (mix.symm.trans yes')
    have yy : y.val = y'.val := yes.trans (mix.symm)
    exact Prod.ext (Subtype.ext bb) (Subtype.ext yy)
  simpa [Fintype.card_prod, Fintype.card_fun] using Fintype.card_le_of_injective code inj

lemma count_to_log {q u v k : ℕ} (hq : 0 < q)
    (hu : q ≤ 5*u) (hv : q ≤ 5*v) (h : u*v ≤ q * 2^k) :
    Nat.log2 q ≤ k+5 := by
  have a : q*q ≤ 25*(u*v) := by
    calc
      q*q ≤ (5*u)*(5*v) := Nat.mul_le_mul hu hv
      _ = _ := by ring
  have b : q*q ≤ (32*2^k)*q := by
    calc
      q*q ≤ 25*(u*v) := a
      _ ≤ 25*(q*2^k) := Nat.mul_le_mul_left _ h
      _ = (25*2^k)*q := by ring
      _ ≤ (32*2^k)*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have le : q ≤ 32*2^k := Nat.le_of_mul_le_mul_right b hq
  have le' : q ≤ 2^(k+5) := by
    rw [pow_add, Nat.mul_comm]
    exact le
  have nextPow : 2^(k+5) < 2^(k+5+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega : q ≠ 0)).mpr (le'.trans_lt nextPow))

lemma lower {q : ℕ} (hq : 64 ≤ q) {C : Circuit} (fanin : FanInTwo C)
    (back : ReadsBack (4*q+2) C) {r : ℕ} (hr : r < 4*q+2+C.size)
    (correct : Correct q C r) : 4*q + Nat.log2 q ≤ C.size + 12 := by
  obtain ⟨t,ins,outs⟩ := both_sides hq fanin hr back correct
  let P := Below (4*q+2) C r t
  have cross := crossing_bound back fanin hr t
  have raw := raw_bound hq back hr correct
  have log : Nat.log2 q ≤ (crossing (4*q+2) C r t).card+5 := by
    rcases opposing hq P ins outs with ⟨b,y⟩ | ⟨b,y⟩
    · have h := transcript_bound hq hr back correct t (bank P 1)
        (bank (fun v => ¬ P v) 3)
        (Or.inl ⟨fun _ hb => mem_bank.mp hb,fun _ hy => mem_bank.mp hy⟩)
      exact count_to_log (by omega) b y h
    · have h := transcript_bound hq hr back correct t (bank (fun v => ¬ P v) 1)
        (bank P 3)
        (Or.inr ⟨fun _ hb => mem_bank.mp hb,fun _ hy => mem_bank.mp hy⟩)
      exact count_to_log (by omega) b y h
  omega

end

end PEqualNP.Outside.L_lib_1996


theorem PEqualNP.Outside.L_lib_1996 : ∀ q : Nat, 64 ≤ q → ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (4*q+2) C →
  (∃ w : Fin (4*q+2+C.size), ∀ a b x y : Fin q,
    let hot := fun (v : Fin q) => List.ofFn (fun i : Fin q => decide (i = v))
    let input := hot a ++ hot b ++ hot x ++ hot y ++ [false,true]
    (C.wires input).getD w.val false = decide (y.val = (a.val*x.val+b.val) % q)) →
  4*q + Nat.log2 q ≤ C.size + 12 := by
  intro q hq C fanin back input
  obtain ⟨w,hw⟩ := input
  exact PEqualNP.Outside.L_lib_1996.lower hq fanin back w.isLt hw

