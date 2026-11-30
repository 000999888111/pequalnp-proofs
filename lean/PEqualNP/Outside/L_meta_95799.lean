import PEqualNP.Defs
import PEqualNP.Defs.ComparatorBank
import Mathlib.Data.Bool.Basic
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

namespace PEqualNP.Outside.L_meta_95799

namespace Sorting32

open PEqualNP.ComparatorBank

def pulse {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then b else x j

def route {n : ℕ} (b : Bool) (x : Fin n → Bool) (c : Fin n × Fin n) (i : Fin n) :
    Fin n :=
  if i = c.1 ∨ i = c.2 then
    if (if b then x c.1 || x c.2 else x c.1 && x c.2) then c.1 else c.2
  else i

theorem pulseComp {n : ℕ} (b : Bool) (x : Fin n → Bool) (c : Fin n × Fin n)
    (i : Fin n) (hi : x i = !b) :
    applyComp (pulse b x i) c = pulse b (applyComp x c) (route b x c i) ∧
      applyComp x c (route b x c i) = !b := by
  rcases c with ⟨a, c⟩
  by_cases same : a = c
  · subst c
    have keep (y : Fin n → Bool) : applyComp y (a, a) = y := by
      funext l
      by_cases eq : l = a <;> simp [applyComp, eq]
    have position : route b x (a, a) i = i := by
      by_cases eq : i = a
      · subst i
        simp [route]
      · simp [route, eq]
    rw [keep, keep, position]
    exact ⟨rfl, hi⟩
  · have rev : c ≠ a := Ne.symm same
    by_cases ia : i = a
    · subst i
      cases b <;> cases hc : x c <;>
        refine ⟨?_, ?_⟩ <;>
        first
        | (funext l
           by_cases la : l = a <;> by_cases lc : l = c <;>
             simp [applyComp, pulse, route, same, rev, hi, hc, la, lc])
        | (simp [applyComp, route, same, rev, hi, hc])
    · by_cases ic : i = c
      · subst i
        cases b <;> cases ha : x a <;>
          refine ⟨?_, ?_⟩ <;>
          first
          | (funext l
             by_cases la : l = a <;> by_cases lc : l = c <;>
               simp [applyComp, pulse, route, same, rev, hi, ha, la, lc])
          | (simp [applyComp, route, same, rev, hi, ha])
      · refine ⟨?_, by simp [applyComp, route, ia, ic, hi]⟩
        funext l
        by_cases la : l = a <;> by_cases lc : l = c <;>
          simp [applyComp, pulse, route, ia, ic, Ne.symm ia, Ne.symm ic, la, lc]

private def trackStep {n : ℕ} (b : Bool) (state : (Fin n → Bool) × Fin n)
    (c : Fin n × Fin n) : (Fin n → Bool) × Fin n :=
  (applyComp state.1 c, route b state.1 c state.2)

private def trackState {n : ℕ} (b : Bool) (N : Network n) (x : Fin n → Bool)
    (i : Fin n) : (Fin n → Bool) × Fin n :=
  N.foldl (trackStep b) (x, i)

def tracked {n : ℕ} (b : Bool) (N : Network n) (x : Fin n → Bool) (i : Fin n) : Fin n :=
  (trackState b N x i).2

private theorem trackState_fst {n : ℕ} (b : Bool) (N : Network n)
    (x : Fin n → Bool) (i : Fin n) :
    (trackState b N x i).1 = run N x := by
  induction N generalizing x i with
  | nil => rfl
  | cons c N ih => exact ih (applyComp x c) (route b x c i)

theorem pulseRun {n : ℕ} (b : Bool) (N : Network n) (x : Fin n → Bool)
    (i : Fin n) (hi : x i = !b) :
    run N (pulse b x i) = pulse b (run N x) (tracked b N x i) ∧
      run N x (tracked b N x i) = !b := by
  induction N generalizing x i with
  | nil => exact ⟨rfl, hi⟩
  | cons c N ih =>
    obtain ⟨move, free⟩ := pulseComp b x c i hi
    simpa only [run, tracked, trackState, List.foldl_cons, trackStep, move] using
      ih (applyComp x c) (route b x c i) free

theorem laterRoute {n : ℕ} (b : Bool) (A B : Network n) (x : Fin n → Bool) (i j : Fin n)
    (equal : tracked b A x i = tracked b A x j) :
    tracked b (A ++ B) x i = tracked b (A ++ B) x j := by
  have eq : trackState b A x i = trackState b A x j :=
    Prod.ext ((trackState_fst b A x i).trans (trackState_fst b A x j).symm) equal
  simp only [tracked, trackState, List.foldl_append]
  change (B.foldl (trackStep b) (trackState b A x i)).2 =
    (B.foldl (trackStep b) (trackState b A x j)).2
  rw [eq]

private theorem compFirst {n : ℕ} (v : Fin n → Bool) (c : Fin n × Fin n) :
    applyComp v c c.1 = (v c.1 && v c.2) := by
  simp [applyComp]

private theorem compSecond {n : ℕ} (v : Fin n → Bool) (c : Fin n × Fin n) :
    applyComp v c c.2 = (v c.1 || v c.2) := by
  rcases c with ⟨a, c⟩
  by_cases equal : c = a
  · subst c
    simp [applyComp]
  · simp [applyComp, equal]

theorem bankPrefix {n : ℕ} (N : Network n) (f : (Fin n → Bool) → Bool)
    (mem : f ∈ bank N) :
    ∃ t ≤ N.length, ∃ l, f = fun x => run (N.take t) x l := by
  rcases List.mem_append.mp mem with raw | saved
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp raw
    exact ⟨0, Nat.zero_le _, l, rfl⟩
  · obtain ⟨t, _, out⟩ := List.mem_flatMap.mp saved
    have hstep : N.take (t.val + 1) = N.take t.val ++ [N[t]] :=
      List.take_succ_eq_append_getElem t.isLt
    simp only [compOut, List.mem_cons, List.not_mem_nil, or_false] at out
    rcases out with rfl | rfl
    · refine ⟨t.val + 1, t.isLt, N[t].1, ?_⟩
      funext x
      simpa only [run, hstep, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        (compFirst (run (N.take t.val) x) N[t]).symm
    · refine ⟨t.val + 1, t.isLt, N[t].2, ?_⟩
      funext x
      simpa only [run, hstep, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        (compSecond (run (N.take t.val) x) N[t]).symm

def support {n : ℕ} (b : Bool) (x : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    Set (Fin n) :=
  {j | x j = !b ∧ f x ≠ b ∧ f (pulse b x j) = b}

theorem prefixFiber {n : ℕ} (b : Bool) (x : Fin n → Bool) (A : Network n) (l : Fin n)
    (background : run A x l ≠ b) :
    support b x (fun y => run A y l) =
      {j | x j = !b ∧ tracked b A x j = l} := by
  ext j
  change (x j = !b ∧ run A x l ≠ b ∧ run A (pulse b x j) l = b) ↔
    (x j = !b ∧ tracked b A x j = l)
  by_cases free : x j = !b
  · rw [congrFun (pulseRun b A x j free).1 l]
    by_cases here : tracked b A x j = l
    · simp [pulse, background, free, here]
    · simp [pulse, background, free, here, Ne.symm here]
  · simp [free]

private theorem earlierFiberSubset {n : ℕ} (b : Bool) (x : Fin n → Bool)
    (A B : Network n) (l m j : Fin n)
    (first : j ∈ support b x (fun y => run A y l))
    (second : j ∈ support b x (fun y => run (A ++ B) y m)) :
    support b x (fun y => run A y l) ⊆ support b x (fun y => run (A ++ B) y m) := by
  have backA := first.2.1
  have backB := second.2.1
  rw [prefixFiber b x A l backA] at first ⊢
  rw [prefixFiber b x (A ++ B) m backB] at second ⊢
  intro k hk
  exact ⟨hk.1, (laterRoute b A B x k j (hk.2.trans first.2.symm)).trans second.2⟩

private theorem earlierPrefixSubset {n : ℕ} (b : Bool) (x : Fin n → Bool)
    (N : Network n) (s t : ℕ) (le : s ≤ t) (l m j : Fin n)
    (first : j ∈ support b x (fun y => run (N.take s) y l))
    (second : j ∈ support b x (fun y => run (N.take t) y m)) :
    support b x (fun y => run (N.take s) y l) ⊆
      support b x (fun y => run (N.take t) y m) := by
  have split : N.take t = N.take s ++ (N.take t).drop s := by
    calc
      N.take t = (N.take t).take s ++ (N.take t).drop s := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.take_take, Nat.min_eq_left le]
  rw [split] at second ⊢
  exact earlierFiberSubset b x _ _ _ _ _ first second

theorem bankLaminar {n : ℕ} (b : Bool) (x : Fin n → Bool) (N : Network n)
    (f g : (Fin n → Bool) → Bool) (hf : f ∈ bank N) (hg : g ∈ bank N) (j : Fin n)
    (first : j ∈ support b x f) (second : j ∈ support b x g) :
    support b x f ⊆ support b x g ∨ support b x g ⊆ support b x f := by
  obtain ⟨s, _, l, rfl⟩ := bankPrefix N f hf
  obtain ⟨t, _, m, rfl⟩ := bankPrefix N g hg
  rcases Nat.le_total s t with le | le
  · exact Or.inl (earlierPrefixSubset b x N s t le l m j first second)
  · exact Or.inr (earlierPrefixSubset b x N t s le m l j second first)

def shares {n : ℕ} (b : Bool) (x : Fin n → Bool) (N : Network n) (i j k : Fin n) : Prop :=
  ∃ f ∈ bank N, i ∉ support b x f ∧ j ∈ support b x f ∧ k ∈ support b x f

theorem cannotShareTwice {n : ℕ} (b : Bool) (x : Fin n → Bool) (N : Network n)
    (i j k : Fin n) (first : shares b x N i j k) (second : shares b x N j i k) : False := by
  obtain ⟨f, hf, hi, hj, hk⟩ := first
  obtain ⟨g, hg, hj', hi', hk'⟩ := second
  exact (bankLaminar b x N f g hf hg k hk hk').elim
    (fun sub => hj' (sub hj)) (fun sub => hi (sub hi'))

end Sorting32

namespace Sorting32

open PEqualNP.ComparatorBank

private def appendValue (vals : List Bool) (g : Gate) : List Bool :=
  vals ++ [gateVal vals g]

private theorem fold_length (gs : List Gate) (vals : List Bool) :
    (gs.foldl appendValue vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendValue, List.length_append, List.length_cons,
      List.length_nil]
    omega

private theorem fold_extends (gs : List Gate) (vals : List Bool) :
    ∃ tail, gs.foldl appendValue vals = vals ++ tail := by
  induction gs generalizing vals with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨tail, equation⟩ := ih (appendValue vals g)
    exact ⟨gateVal vals g :: tail, by simpa [appendValue, List.append_assoc] using equation⟩

theorem wireLength {n : ℕ} (B : List ((Fin n → Bool) → Bool))
    (gs : List Gate) (x : Fin n → Bool) :
    (wireVals B gs x).length = B.length + gs.length := by
  change (gs.foldl appendValue (B.map (fun f => f x))).length = _
  rw [fold_length, List.length_map]

private theorem evalAppended {n : ℕ} (B : List ((Fin n → Bool) → Bool))
    (gs more : List Gate) (x : Fin n → Bool) (w : ℕ) (inside : w < B.length + gs.length) :
    evalWire B (gs ++ more) x w = evalWire B gs x w := by
  obtain ⟨tail, equation⟩ := fold_extends more (wireVals B gs x)
  unfold evalWire
  rw [wireVals, List.foldl_append]
  change (more.foldl appendValue (wireVals B gs x)).getD w false = _
  rw [equation]
  exact List.getD_append _ _ _ _ (by rwa [wireLength])

theorem baseValue {n : ℕ} (B : List ((Fin n → Bool) → Bool))
    (gs : List Gate) (x : Fin n → Bool) (w : ℕ) (inside : w < B.length) :
    evalWire B gs x w = B[w] x := by
  obtain ⟨tail, equation⟩ := fold_extends gs (B.map (fun f => f x))
  unfold evalWire
  change (gs.foldl appendValue (B.map (fun f => f x))).getD w false = _
  have hm : w < (B.map (fun f => f x)).length := by simpa using inside
  rw [equation, List.getD_append _ _ _ _ hm, List.getD_eq_getElem _ _ hm, List.getElem_map]

def opValue (op : Op) (a c : Bool) : Bool :=
  match op with
  | .and => a && c
  | .or => a || c
  | .not => !a

theorem gateValue {n : ℕ} (B : List ((Fin n → Bool) → Bool))
    (gs : List Gate) (formed : WellFormed B gs) (x : Fin n → Bool) (k : Fin gs.length) :
    evalWire B gs x (B.length + k.val) =
      opValue gs[k].op (evalWire B gs x gs[k].a) (evalWire B gs x gs[k].b) := by
  let pre := gs.take k.val
  let g := gs[k]
  have length : pre.length = k.val :=
    List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt k.isLt))
  have before (j : ℕ) (hj : j < B.length + k.val) :
      evalWire B gs x j = evalWire B pre x j := by
    have step := evalAppended B pre (gs.drop k.val) x j (by rwa [length])
    simpa only [pre, List.take_append_drop] using step
  have eq : gs = (pre ++ [g]) ++ gs.drop (k.val + 1) := by
    calc
      gs = gs.take (k.val + 1) ++ gs.drop (k.val + 1) := (List.take_append_drop _ _).symm
      _ = (pre ++ [g]) ++ gs.drop (k.val + 1) :=
        congrArg (fun tail => tail ++ gs.drop (k.val + 1))
          (List.take_succ_eq_append_getElem k.isLt)
  have suffix : evalWire B gs x (B.length + k.val) =
      evalWire B (pre ++ [g]) x (B.length + k.val) := by
    refine (congrArg (fun ls => evalWire B ls x (B.length + k.val)) eq).trans ?_
    exact evalAppended B (pre ++ [g]) (gs.drop (k.val + 1)) x _ (by simp [length])
  have atGate : evalWire B (pre ++ [g]) x (B.length + k.val) =
      gateVal (wireVals B pre x) g := by
    unfold evalWire
    change ((pre ++ [g]).foldl appendValue (B.map (fun f => f x))).getD _ false = _
    rw [List.foldl_append]
    change (wireVals B pre x ++ [gateVal (wireVals B pre x) g]).getD _ false = _
    rw [List.getD_append_right _ _ _ _ (by simp [wireLength, length]), wireLength, length]
    simp
  have a := before g.a (formed k).1
  have c := before g.b (formed k).2
  change _ = opValue g.op (evalWire B gs x g.a) (evalWire B gs x g.b)
  rw [suffix, atGate, a, c]
  cases h : g.op <;> simp [gateVal, evalWire, opValue, h]

theorem gateIndex {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (w : ℕ) (below : B.length ≤ w) (above : w < B.length + gs.length) :
    ∃ k : Fin gs.length, w = B.length + k.val :=
  ⟨⟨w - B.length, by omega⟩, by dsimp; omega⟩

private theorem opMonotone (o : Op) (allowed : o ≠ Op.not)
    {a a' c c' : Bool} (ab : a ≤ a') (cd : c ≤ c') :
    opValue o a c ≤ opValue o a' c' := by
  cases o with
  | not => exact False.elim (allowed rfl)
  | and =>
    cases a <;> cases a' <;> cases c <;> cases c' <;>
      simp_all [opValue, Bool.le_iff_imp]
  | or =>
    cases a <;> cases a' <;> cases c <;> cases c' <;>
      simp_all [opValue, Bool.le_iff_imp]

private theorem compMonotone {n : ℕ} (a : Fin n × Fin n)
    (x y : Fin n → Bool) (ordered : ∀ w, x w ≤ y w) (w : Fin n) :
    applyComp x a w ≤ applyComp y a w := by
  by_cases left : w = a.1
  · simpa [applyComp, left, opValue] using
      opMonotone Op.and (by decide) (ordered a.1) (ordered a.2)
  · by_cases right : w = a.2
    · have apart : a.2 ≠ a.1 := fun h => left (right.trans h)
      simpa [applyComp, right, apart, opValue] using
        opMonotone Op.or (by decide) (ordered a.1) (ordered a.2)
    · simpa [applyComp, left, right] using ordered w

private theorem runMonotone {n : ℕ} (N : Network n) (x y : Fin n → Bool)
    (ordered : ∀ w, x w ≤ y w) (w : Fin n) : run N x w ≤ run N y w := by
  induction N generalizing x y with
  | nil => exact ordered w
  | cons c N ih =>
    exact ih (applyComp x c) (applyComp y c) (compMonotone c x y ordered)

theorem evalMonotone {n : ℕ} (N : Network n) (gs : List Gate)
    (formed : WellFormed (bank N) gs) (positive : Positive gs)
    (x y : Fin n → Bool) (ordered : ∀ j, x j ≤ y j)
    (w : ℕ) (inside : w < (bank N).length + gs.length) :
    evalWire (bank N) gs x w ≤ evalWire (bank N) gs y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases base : w < (bank N).length
    · rw [baseValue _ _ _ _ base, baseValue _ _ _ _ base]
      obtain ⟨t, _, l, eq⟩ := bankPrefix N _ (List.getElem_mem base)
      rw [eq]
      exact runMonotone (N.take t) x y ordered l
    · obtain ⟨k, rfl⟩ := gateIndex (bank N) gs w (Nat.le_of_not_gt base) inside
      rw [gateValue _ _ formed, gateValue _ _ formed]
      have ha := (formed k).1
      have hc := (formed k).2
      exact opMonotone gs[k].op (positive _ (List.getElem_mem k.isLt))
        (ih _ ha (ha.trans inside)) (ih _ hc (hc.trans inside))

theorem backgroundSafe {n : ℕ} (N : Network n) (gs : List Gate)
    (formed : WellFormed (bank N) gs) (positive : Positive gs)
    (b : Bool) (x : Fin n → Bool) (i : Fin n) (w : ℕ)
    (inside : w < (bank N).length + gs.length)
    (safe : evalWire (bank N) gs (pulse b x i) w ≠ b) :
    evalWire (bank N) gs x w ≠ b := by
  cases b with
  | false =>
    have order (j : Fin n) : pulse false x i j ≤ x j := by
      by_cases equal : j = i <;> simp [pulse, equal]
    have monotone := evalMonotone N gs formed positive _ _ order w inside
    cases a : evalWire (bank N) gs (pulse false x i) w <;>
      cases c : evalWire (bank N) gs x w <;> simp_all [Bool.le_iff_imp]
  | true =>
    have order (j : Fin n) : x j ≤ pulse true x i j := by
      by_cases equal : j = i <;> simp [pulse, equal]
    have monotone := evalMonotone N gs formed positive _ _ order w inside
    cases a : evalWire (bank N) gs x w <;>
      cases c : evalWire (bank N) gs (pulse true x i) w <;> simp_all [Bool.le_iff_imp]

end Sorting32

open scoped BigOperators

namespace Sorting32

inductive TraceTree (α : Type*) (β : Type*) where
  | leaf (wire : ℕ)
  | fork (charge : β) (choose : α → Bool) (left right : TraceTree α β)

def TraceTree.finish {α β : Type*} : TraceTree α β → α → ℕ
  | .leaf wire, _ => wire
  | .fork _ choose left right, i => if choose i then left.finish i else right.finish i

def TraceTree.depth {α β : Type*} : TraceTree α β → α → ℕ
  | .leaf _, _ => 0
  | .fork _ choose left right, i => 1 + if choose i then left.depth i else right.depth i

def TraceTree.charged {α β : Type*} : TraceTree α β → α → List β
  | .leaf _, _ => []
  | .fork charge choose left right, i =>
    charge :: (if choose i then left.charged i else right.charged i)

theorem TraceTree.charged_length {α β : Type*} (t : TraceTree α β) (i : α) :
    (t.charged i).length = t.depth i := by
  induction t with
  | leaf wire => rfl
  | fork gate choose a c iha ihc =>
    cases h : choose i <;> simp [TraceTree.charged, TraceTree.depth, h, iha, ihc, Nat.add_comm]

def TraceTree.diverges {α β : Type*} : TraceTree α β → α → α → Bool
  | .leaf _, _, _ => false
  | .fork _ choose left right, i, j =>
    if choose i then
      if choose j then left.diverges i j else true
    else
      if choose j then true else right.diverges i j

theorem TraceTree.diverges_of_finish_ne {α β : Type*} (t : TraceTree α β) (i j : α)
    (different : t.finish i ≠ t.finish j) : t.diverges i j = true := by
  induction t with
  | leaf wire => exact False.elim (different rfl)
  | fork gate p l r ihl ihr =>
    cases li : p i <;> cases lj : p j <;>
      simp [TraceTree.finish, TraceTree.diverges, li, lj] at different ⊢
    · exact ihr different
    · exact ihl different

def TraceTree.totalDepth {α β : Type*} (t : TraceTree α β) (s : Finset α) : ℕ :=
  ∑ i ∈ s, t.depth i

def TraceTree.pairCount {α β : Type*} (t : TraceTree α β) (s : Finset α) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ s, (t.diverges i j).toNat

private theorem sum_split {α : Type*} (s : Finset α) (p : α → Bool) (f : α → ℕ) :
    ∑ i ∈ s, f i =
      (∑ i ∈ s.filter (fun i => p i = true), f i) +
        ∑ i ∈ s.filter (fun i => p i ≠ true), f i :=
  (Finset.sum_filter_add_sum_filter_not s (fun i => p i = true) f).symm

private theorem depth_fork {α β : Type*} (s : Finset α) (gate : β) (p : α → Bool)
    (l r : TraceTree α β) :
    (TraceTree.fork gate p l r).totalDepth s = s.card +
      l.totalDepth (s.filter (fun i => p i = true)) +
      r.totalDepth (s.filter (fun i => p i ≠ true)) := by
  unfold TraceTree.totalDepth
  simp only [TraceTree.depth, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [sum_split s p (fun i => if p i then l.depth i else r.depth i)]
  rw [Nat.add_assoc]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro i hit
    simp [(Finset.mem_filter.mp hit).2]
  · apply Finset.sum_congr rfl
    intro i hit
    simp [(Finset.mem_filter.mp hit).2]

private theorem pair_fork {α β : Type*} (s : Finset α) (gate : β) (p : α → Bool)
    (l r : TraceTree α β) :
    (TraceTree.fork gate p l r).pairCount s =
      l.pairCount (s.filter (fun i => p i = true)) +
      r.pairCount (s.filter (fun i => p i ≠ true)) +
      2 * (s.filter (fun i => p i = true)).card * (s.filter (fun i => p i ≠ true)).card := by
  let a := s.filter (fun i => p i = true)
  let c := s.filter (fun i => p i ≠ true)
  let v := fun i j => ((TraceTree.fork gate p l r).diverges i j).toNat
  change (∑ i ∈ s, ∑ j ∈ s, v i j) =
    l.pairCount a + r.pairCount c + 2 * a.card * c.card
  rw [sum_split s p]
  have left (i : α) (hi : i ∈ a) :
      (∑ j ∈ s, v i j) = (∑ j ∈ a, (l.diverges i j).toNat) + c.card := by
    have yes := (Finset.mem_filter.mp hi).2
    rw [sum_split s p]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [v, TraceTree.diverges, yes, (Finset.mem_filter.mp hj).2]
    · rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro j hj
      simp [v, TraceTree.diverges, yes, (Finset.mem_filter.mp hj).2]
  have right (i : α) (hi : i ∈ c) :
      (∑ j ∈ s, v i j) = a.card + ∑ j ∈ c, (r.diverges i j).toNat := by
    have no := (Finset.mem_filter.mp hi).2
    rw [sum_split s p]
    congr 1
    · rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro j hj
      simp [v, TraceTree.diverges, no, (Finset.mem_filter.mp hj).2]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [v, TraceTree.diverges, no, (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl left, Finset.sum_congr rfl right]
  simp only [TraceTree.pairCount, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id]
  ring

private theorem crossCost (a c D : ℕ) (bound : a + c ≤ D) :
    4 * a * c ≤ D * (a + c) := by
  have mid : 4 * (a : ℤ) * (c : ℤ) ≤ ((a : ℤ) + (c : ℤ)) * ((a : ℤ) + (c : ℤ)) := by
    nlinarith [sq_nonneg ((a : ℤ) - (c : ℤ))]
  have small : 4 * a * c ≤ (a + c) * (a + c) := by exact_mod_cast mid
  exact small.trans (Nat.mul_le_mul_right _ bound)

theorem TraceTree.cost {α β : Type*} (t : TraceTree α β) (s : Finset α) (D : ℕ)
    (bound : s.card ≤ D) : 2 * t.pairCount s ≤ D * t.totalDepth s := by
  induction t generalizing s with
  | leaf wire => simp [TraceTree.pairCount, TraceTree.diverges]
  | fork gate p l r ihl ihr =>
    rw [pair_fork, depth_fork]
    let a := s.filter (fun i => p i = true)
    let c := s.filter (fun i => p i ≠ true)
    change 2 * (l.pairCount a + r.pairCount c + 2 * a.card * c.card) ≤
      D * (s.card + l.totalDepth a + r.totalDepth c)
    have A := ihl a ((Finset.card_filter_le _ _).trans bound)
    have C := ihr c ((Finset.card_filter_le _ _).trans bound)
    have eq : a.card + c.card = s.card :=
      Finset.card_filter_add_card_filter_not (s := s) (fun i => p i = true)
    have cross : 4 * a.card * c.card ≤ D * s.card := by
      rw [← eq]
      exact crossCost _ _ _ (by simpa only [eq] using bound)
    calc
      2 * (l.pairCount a + r.pairCount c + 2 * a.card * c.card) =
          4 * a.card * c.card + 2 * l.pairCount a + 2 * r.pairCount c := by ring
      _ ≤ D * s.card + D * l.totalDepth a + D * r.totalDepth c :=
        Nat.add_le_add (Nat.add_le_add cross A) C
      _ = D * (s.card + l.totalDepth a + r.totalDepth c) := by ring

end Sorting32

open scoped BigOperators

namespace Sorting32

open PEqualNP.ComparatorBank

def live {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ i ∧ x j = !b

noncomputable def unsharedCount {n : ℕ} (b : Bool) (x : Fin n → Bool)
    (N : Network n) (i : Fin n) : ℕ := by
  classical
  exact ∑ j ∈ live b x i, ∑ k ∈ live b x i, if shares b x N i j k then 0 else 1

def phaseOp (b : Bool) : Op := if b then .or else .and

structure StepTrace {n : ℕ} (N : Network n) (gates : List Gate)
    (b : Bool) (x : Fin n → Bool) (i : Fin n) where
  charges : Fin n → List (Fin gates.length)
  nodup : ∀ j ∈ live b x i, (charges j).Nodup
  switches : ∀ j ∈ live b x i, ∀ k ∈ charges j,
    gates[k].op = phaseOp b ∧
      evalWire (bank N) gates x ((bank N).length + k.val) ≠ b ∧
      evalWire (bank N) gates (pulse b x j) ((bank N).length + k.val) = b
  cost : 2 * unsharedCount b x N i ≤ (live b x i).card *
    ∑ j ∈ live b x i, (charges j).length

end Sorting32

open scoped BigOperators

namespace Sorting32

open PEqualNP.ComparatorBank

private abbrev bitAt {n : ℕ} (N : Network n) (gates : List Gate) (b : Bool)
    (x : Fin n → Bool) (j : Fin n) (w : ℕ) : Bool :=
  evalWire (bank N) gates (pulse b x j) w

private structure PathProof {n : ℕ} (N : Network n) (gates : List Gate) (b : Bool)
    (x : Fin n → Bool) (i j : Fin n) (w : ℕ)
    (T : TraceTree (Fin n) (Fin gates.length)) : Prop where
  inBank : T.finish j < (bank N).length
  avoidsHole : bitAt N gates b x i (T.finish j) ≠ b
  seesInput : bitAt N gates b x j (T.finish j) = b
  nodup : (T.charged j).Nodup
  trace : ∀ k ∈ T.charged j, (bank N).length + k.val ≤ w ∧ gates[k].op = phaseOp b ∧
    bitAt N gates b x i ((bank N).length + k.val) ≠ b ∧
    bitAt N gates b x j ((bank N).length + k.val) = b

private theorem PathProof.raise {n : ℕ} {N : Network n} {gates : List Gate} {b : Bool}
    {x : Fin n → Bool} {i j : Fin n} {u w : ℕ}
    {T : TraceTree (Fin n) (Fin gates.length)}
    (path : PathProof N gates b x i j u T) (le : u ≤ w) :
    PathProof N gates b x i j w T := by
  refine ⟨path.inBank, path.avoidsHole, path.seesInput, path.nodup, ?_⟩
  intro k mem
  obtain ⟨atMost, rest⟩ := path.trace k mem
  exact ⟨atMost.trans le, rest⟩

private theorem PathProof.prepend {n : ℕ} {N : Network n} {gates : List Gate} {b : Bool}
    {x : Fin n → Bool} {i j : Fin n} {u : ℕ} {k : Fin gates.length}
    {T U : TraceTree (Fin n) (Fin gates.length)}
    (path : PathProof N gates b x i j u T)
    (earlier : u < (bank N).length + k.val)
    (terminal : U.finish j = T.finish j) (charges : U.charged j = k :: T.charged j)
    (phase : gates[k].op = phaseOp b)
    (safe : bitAt N gates b x i ((bank N).length + k.val) ≠ b)
    (hit : bitAt N gates b x j ((bank N).length + k.val) = b) :
    PathProof N gates b x i j ((bank N).length + k.val) U := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [terminal]
    exact path.inBank
  · rw [terminal]
    exact path.avoidsHole
  · rw [terminal]
    exact path.seesInput
  · rw [charges, List.nodup_cons]
    refine ⟨fun mem => ?_, path.nodup⟩
    exact Nat.not_le_of_lt earlier (path.trace k mem).1
  · intro l mem
    rw [charges, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨le_rfl, phase, safe, hit⟩
    · have explained := path.trace l mem
      exact ⟨explained.1.trans earlier.le, explained.2⟩

private theorem unionPhase (b a c : Bool) :
    opValue (phaseOp b) a c = b ↔ a = b ∨ c = b := by
  cases b <;> cases a <;> cases c <;> decide

private theorem interPhase (b a c : Bool) (o : Op)
    (allowed : o ≠ .not) (other : o ≠ phaseOp b) :
    opValue o a c = b ↔ a = b ∧ c = b := by
  cases b <;> cases o <;> cases a <;> cases c <;>
    first | decide | exact False.elim (allowed rfl) | exact False.elim (other rfl)

private theorem traceExists {n : ℕ} (N : Network n) (gates : List Gate)
    (formed : WellFormed (bank N) gates) (positive : Positive gates)
    (b : Bool) (x : Fin n → Bool) (i : Fin n) (w : ℕ)
    (inside : w < (bank N).length + gates.length)
    (safe : bitAt N gates b x i w ≠ b) :
    ∃ T : TraceTree (Fin n) (Fin gates.length),
      ∀ j, bitAt N gates b x j w = b → PathProof N gates b x i j w T := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases base : w < (bank N).length
    · refine ⟨.leaf w, fun j hit => ⟨base, safe, hit, List.nodup_nil, ?_⟩⟩
      intro k mem
      exact False.elim (List.not_mem_nil mem)
    · obtain ⟨k, rfl⟩ := gateIndex (bank N) gates w (Nat.le_of_not_gt base) inside
      let g := gates[k]
      let v := bitAt N gates b x
      let root := (bank N).length + k.val
      have earlyA : g.a < root := (formed k).1
      have earlyC : g.b < root := (formed k).2
      have allowed : g.op ≠ .not := positive _ (List.getElem_mem k.isLt)
      have equation (j : Fin n) : v j root = opValue g.op (v j g.a) (v j g.b) :=
        gateValue (bank N) gates formed (pulse b x j) k
      by_cases phase : g.op = phaseOp b
      · have either (j : Fin n) : v j root = b ↔ v j g.a = b ∨ v j g.b = b := by
          rw [equation, phase]
          exact unionPhase _ _ _
        have safeA : v i g.a ≠ b := fun hit => safe ((either i).mpr (Or.inl hit))
        have safeC : v i g.b ≠ b := fun hit => safe ((either i).mpr (Or.inr hit))
        obtain ⟨A, aSound⟩ := ih g.a earlyA (earlyA.trans inside) safeA
        obtain ⟨C, cSound⟩ := ih g.b earlyC (earlyC.trans inside) safeC
        let choose := fun j => v j g.a == b
        refine ⟨.fork k choose A C, ?_⟩
        intro j hit
        by_cases a : v j g.a = b
        · exact (aSound j a).prepend earlyA
            (by simp [TraceTree.finish, choose, a]) (by simp [TraceTree.charged, choose, a])
            phase safe hit
        · have c := ((either j).mp hit).resolve_left a
          exact (cSound j c).prepend earlyC
            (by simp [TraceTree.finish, choose, a]) (by simp [TraceTree.charged, choose, a])
            phase safe hit
      · have both (j : Fin n) : v j root = b ↔ v j g.a = b ∧ v j g.b = b := by
          rw [equation]
          exact interPhase _ _ _ _ allowed phase
        by_cases a : v i g.a = b
        · have c : v i g.b ≠ b := fun hit => safe ((both i).mpr ⟨a, hit⟩)
          obtain ⟨C, sound⟩ := ih g.b earlyC (earlyC.trans inside) c
          exact ⟨C, fun j hit => (sound j ((both j).mp hit).2).raise earlyC.le⟩
        · obtain ⟨A, sound⟩ := ih g.a earlyA (earlyA.trans inside) a
          exact ⟨A, fun j hit => (sound j ((both j).mp hit).1).raise earlyA.le⟩

private theorem leafSupport {n : ℕ} (N : Network n) (gates : List Gate)
    (formed : WellFormed (bank N) gates) (positive : Positive gates)
    (b : Bool) (x : Fin n → Bool) (i j : Fin n) (w : ℕ)
    (base : w < (bank N).length) (free : x j = !b)
    (safe : bitAt N gates b x i w ≠ b) (hit : bitAt N gates b x j w = b) :
    i ∉ support b x (bank N)[w] ∧ j ∈ support b x (bank N)[w] := by
  have background := backgroundSafe N gates formed positive b x i w (by omega) safe
  change evalWire (bank N) gates (pulse b x i) w ≠ b at safe
  change evalWire (bank N) gates (pulse b x j) w = b at hit
  rw [baseValue _ _ _ _ base] at safe hit background
  exact ⟨fun added => safe added.2.2, ⟨free, background, hit⟩⟩

theorem stepTrace_of_computes {n : ℕ} {N : Network n} {gates : List Gate} {b : Bool}
    {x : Fin n → Bool} {i : Fin n} {f : (Fin n → Bool) → Bool}
    (formed : WellFormed (bank N) gates) (positive : Positive gates)
    (_hi : x i = !b) (computes : Computes (bank N) gates f)
    (hole : f (pulse b x i) ≠ b) (hit : ∀ j ∈ live b x i, f (pulse b x j) = b) :
    Nonempty (StepTrace N gates b x i) := by
  classical
  obtain ⟨w, inside, output⟩ := computes
  have safe : bitAt N gates b x i w ≠ b := by
    simpa only [bitAt, output] using hole
  obtain ⟨T, sound⟩ := traceExists N gates formed positive b x i w inside safe
  have path (j : Fin n) (hj : j ∈ live b x i) : PathProof N gates b x i j w T := by
    apply sound j
    simpa only [bitAt, output] using hit j hj
  have different (j k : Fin n) (hj : j ∈ live b x i) (hk : k ∈ live b x i)
      (unshared : ¬ shares b x N i j k) : T.finish j ≠ T.finish k := by
    intro eq
    have a := path j hj
    have c := path k hk
    have freeA := (Finset.mem_filter.mp hj).2.2
    have freeC := (Finset.mem_filter.mp hk).2.2
    have sameHit : bitAt N gates b x k (T.finish j) = b := by
      simpa only [eq] using c.seesInput
    have pairA := leafSupport N gates formed positive b x i j _ a.inBank freeA
      a.avoidsHole a.seesInput
    have pairC := leafSupport N gates formed positive b x i k _ a.inBank freeC
      a.avoidsHole sameHit
    exact unshared ⟨(bank N)[T.finish j]'a.inBank, List.getElem_mem a.inBank,
      pairA.1, pairA.2, pairC.2⟩
  have pairBound : unsharedCount b x N i ≤ T.pairCount (live b x i) := by
    unfold unsharedCount TraceTree.pairCount
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro k hk
    by_cases share : shares b x N i j k
    · simp [share]
    · have diverges := T.diverges_of_finish_ne j k (different j k hj hk share)
      simp [share, diverges]
  refine ⟨⟨T.charged, (fun j hj => (path j hj).nodup), ?_, ?_⟩⟩
  · intro j hj k mem
    obtain ⟨_, phase, avoid, active⟩ := (path j hj).trace k mem
    have valid : (bank N).length + k.val < (bank N).length + gates.length := by
      have index := k.isLt
      omega
    exact ⟨phase, backgroundSafe N gates formed positive b x i _ valid avoid, active⟩
  · have bound := T.cost (live b x i) (live b x i).card le_rfl
    have cost := (Nat.mul_le_mul_left 2 pairBound).trans bound
    simpa only [TraceTree.totalDepth, TraceTree.charged_length] using cost

end Sorting32

namespace Sorting32

open PEqualNP.ComparatorBank

def phaseInput {n : ℕ} (b : Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun j => if j ∈ S then b else !b

theorem pulse_phaseInput {n : ℕ} (b : Bool) (S : Finset (Fin n)) (j : Fin n) :
    pulse b (phaseInput b S) j = phaseInput b (insert j S) := by
  funext k
  by_cases equal : k = j <;> simp [pulse, phaseInput, equal, Finset.mem_insert]

theorem live_phaseInput {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n) :
    live b (phaseInput b S) i = (Finset.univ \ S).erase i := by
  ext j
  by_cases known : j ∈ S <;> cases b <;> simp [live, phaseInput, known]

theorem live_card_phaseInput {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n)
    (outside : i ∉ S) : (live b (phaseInput b S) i).card = n - 1 - S.card := by
  rw [live_phaseInput]
  have mem : i ∈ (Finset.univ \ S) := by simp [outside]
  rw [Finset.card_erase_of_mem mem, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

private theorem flagCount {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter (fun j => p j = true)).card := by
  rw [List.countP_eq_length_filter]
  calc
    _ = ((List.finRange n).filter p).toFinset.card :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm
    _ = _ := by
      congr 1
      ext j
      simp [List.mem_finRange]

private theorem countPhaseOn {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (List.finRange n).countP (fun j => decide (j ≠ i) && phaseInput true S j) =
      (S.erase i).card := by
  rw [flagCount]
  congr 1
  ext j
  by_cases known : j ∈ S <;> simp [phaseInput, known, Finset.mem_erase]

private theorem countPhaseOff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (List.finRange n).countP (fun j => decide (j ≠ i) && phaseInput false S j) =
      ((Finset.univ.erase i) \ S).card := by
  rw [flagCount]
  congr 1
  ext j
  by_cases known : j ∈ S <;> simp [phaseInput, known, Finset.mem_erase]

private theorem countPhase {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n)
    (outside : i ∉ S) :
    (List.finRange n).countP (fun j => decide (j ≠ i) && phaseInput b S j) =
      if b then S.card else n - 1 - S.card := by
  cases b with
  | false =>
    have subset : S ⊆ (Finset.univ : Finset (Fin n)).erase i := by
      intro j mem
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact outside mem
    rw [countPhaseOff, Finset.card_sdiff_of_subset subset,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  | true =>
    rw [countPhaseOn, Finset.erase_eq_of_notMem outside]
    rfl

theorem del_ignores_pulse {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) (k : ℕ) :
    del i k (pulse b x i) = del i k x := by
  have pred : (fun j => decide (j ≠ i) && pulse b x i j) = (fun j => decide (j ≠ i) && x j) := by
    funext j
    by_cases equal : j = i <;> simp [pulse, equal]
  simp only [del, pred]

def stepRank (b : Bool) (n s : ℕ) : ℕ :=
  if b then s + 1 else n - 1 - s

theorem del_phase_hole {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n)
    (outside : i ∉ S) :
    del i (stepRank b n S.card) (pulse b (phaseInput b S) i) ≠ b := by
  rw [del_ignores_pulse, del, countPhase b S i outside]
  cases b <;> simp [stepRank]

theorem del_phase_hit {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i j : Fin n)
    (outside : i ∉ S) (room : S.card + 1 < n) (active : j ∈ live b (phaseInput b S) i) :
    del i (stepRank b n S.card) (pulse b (phaseInput b S) j) = b := by
  have mem : j ≠ i ∧ j ∉ S := by simpa [live_phaseInput] using active
  have stillOutside : i ∉ insert j S := by simp [Ne.symm mem.1, outside]
  rw [pulse_phaseInput, del, countPhase b (insert j S) i stillOutside,
    Finset.card_insert_of_notMem mem.2]
  cases b <;> simp [stepRank] <;> omega

theorem stepTrace_delete {n : ℕ} (N : Network n) (gates : List Gate)
    (formed : WellFormed (bank N) gates) (positive : Positive gates)
    (b : Bool) (S : Finset (Fin n)) (i : Fin n) (outside : i ∉ S)
    (room : S.card + 1 < n)
    (all : ComputesAll (bank N) gates ((List.range (n - 1)).map (fun t => del i (t + 1)))) :
    Nonempty (StepTrace N gates b (phaseInput b S) i) := by
  have rank : 1 ≤ stepRank b n S.card ∧ stepRank b n S.card ≤ n - 1 := by
    cases b <;> simp [stepRank] <;> omega
  have member : del i (stepRank b n S.card) ∈
      (List.range (n - 1)).map (fun t => del i (t + 1)) := by
    refine List.mem_map.mpr ⟨stepRank b n S.card - 1, List.mem_range.mpr (by omega), ?_⟩
    have eq : stepRank b n S.card - 1 + 1 = stepRank b n S.card := by omega
    rw [eq]
  exact stepTrace_of_computes formed positive (by simp [phaseInput, outside]) (all _ member)
    (del_phase_hole b S i outside) (fun j => del_phase_hit b S i j outside room)

end Sorting32

open scoped BigOperators

namespace Sorting32

open PEqualNP.ComparatorBank

noncomputable def unsharedBit {n : ℕ} (b : Bool) (x : Fin n → Bool)
    (N : Network n) (i j k : Fin n) : ℕ := by
  classical
  exact if shares b x N i j k then 0 else 1

theorem unsharedCount_eq_sum {n : ℕ} (b : Bool) (x : Fin n → Bool)
    (N : Network n) (i : Fin n) :
    unsharedCount b x N i =
      ∑ j ∈ live b x i, ∑ k ∈ live b x i, unsharedBit b x N i j k := rfl

private theorem shares_swap {n : ℕ} {b : Bool} {x : Fin n → Bool} {N : Network n}
    {i j k : Fin n} (given : shares b x N i j k) : shares b x N i k j := by
  obtain ⟨f, h, outside, first, second⟩ := given
  exact ⟨f, h, outside, second, first⟩

theorem two_unshared {n : ℕ} (b : Bool) (x : Fin n → Bool)
    (N : Network n) (i j k : Fin n) :
    2 ≤ unsharedBit b x N i j k + unsharedBit b x N j k i + unsharedBit b x N k i j := by
  classical
  have firstSecond (a : shares b x N i j k) (c : shares b x N j k i) : False :=
    cannotShareTwice b x N i j k a (shares_swap c)
  have firstThird (a : shares b x N i j k) (c : shares b x N k i j) : False :=
    cannotShareTwice b x N i k j (shares_swap a) c
  have secondThird (a : shares b x N j k i) (c : shares b x N k i j) : False :=
    cannotShareTwice b x N j k i a (shares_swap c)
  by_cases a : shares b x N i j k <;>
    by_cases c : shares b x N j k i <;>
    by_cases d : shares b x N k i j <;> simp_all [unsharedBit]

def phaseOrder {n : ℕ} (b : Bool) (u v : Fin n → Bool) : Prop :=
  if b then ∀ j, u j ≤ v j else ∀ j, v j ≤ u j

theorem phaseInput_order {n : ℕ} (b : Bool) {S T : Finset (Fin n)} (sub : S ⊆ T) :
    phaseOrder b (phaseInput b S) (phaseInput b T) := by
  cases b <;> intro j <;> by_cases mem : j ∈ S
  · have hit := sub mem
    simp [phaseInput, mem, hit]
  · simp [phaseInput, mem]
  · have hit := sub mem
    simp [phaseInput, mem, hit]
  · simp [phaseInput, mem]

private theorem noSecondSwitch {n : ℕ} (N : Network n) (gates : List Gate)
    (formed : WellFormed (bank N) gates) (positive : Positive gates)
    (b : Bool) (u v : Fin n → Bool) (w : ℕ) (valid : w < (bank N).length + gates.length)
    (ordered : phaseOrder b u v) (first : evalWire (bank N) gates u w = b)
    (second : evalWire (bank N) gates v w ≠ b) : False := by
  cases b with
  | false =>
    have rel := evalMonotone N gates formed positive v u ordered w valid
    rw [first] at rel
    exact second (Bool.eq_false_of_le_false rel)
  | true =>
    have rel := evalMonotone N gates formed positive u v ordered w valid
    rw [first] at rel
    exact second (Bool.eq_true_of_true_le rel)

private theorem phaseOp_injective : Function.Injective phaseOp := by
  intro b c equal
  cases b <;> cases c <;> simp [phaseOp] at equal ⊢

theorem totalCharges_le {n r : ℕ} (N : Network n) (gates : List Gate)
    (formed : WellFormed (bank N) gates) (positive : Positive gates)
    (i : Fin n) (background : Bool → Fin r → Fin n → Bool) (next : Fin r → Fin n)
    (traces : ∀ b s, StepTrace N gates b (background b s) i)
    (active : ∀ b s, next s ∈ live b (background b s) i)
    (order : ∀ b s t, s < t →
      phaseOrder b (pulse b (background b s) (next s)) (background b t)) :
    (∑ s, ((traces true s).charges (next s)).length) +
      (∑ s, ((traces false s).charges (next s)).length) ≤ gates.length := by
  classical
  let family (p : Bool × Fin r) : Finset (Fin gates.length) :=
    ((traces p.1 p.2).charges (next p.2)).toFinset
  have pairwise : ((Finset.univ : Finset (Bool × Fin r)) : Set (Bool × Fin r)).PairwiseDisjoint
      family := by
    intro p _ q _ different
    apply Finset.disjoint_left.mpr
    intro k pMem qMem
    obtain ⟨b, s⟩ := p
    obtain ⟨c, t⟩ := q
    have inS : k ∈ (traces b s).charges (next s) := List.mem_toFinset.mp pMem
    have inT : k ∈ (traces c t).charges (next t) := List.mem_toFinset.mp qMem
    obtain ⟨typeS, safeS, hitS⟩ := (traces b s).switches (next s) (active b s) k inS
    obtain ⟨typeT, safeT, hitT⟩ := (traces c t).switches (next t) (active c t) k inT
    have samePhase := phaseOp_injective (typeS.symm.trans typeT)
    subst c
    have differentRank : s ≠ t := fun eq => different (by rw [eq])
    have valid : (bank N).length + k.val < (bank N).length + gates.length :=
      Nat.add_lt_add_left k.isLt _
    rcases lt_or_gt_of_ne differentRank with forward | backward
    · exact noSecondSwitch N gates formed positive b _ _ _ valid
        (order b s t forward) hitS safeT
    · exact noSecondSwitch N gates formed positive b _ _ _ valid
        (order b t s backward) hitT safeS
  have each (p : Bool × Fin r) :
      (family p).card = ((traces p.1 p.2).charges (next p.2)).length :=
    List.toFinset_card_of_nodup ((traces p.1 p.2).nodup (next p.2) (active p.1 p.2))
  have cap : ((Finset.univ : Finset (Bool × Fin r)).biUnion family).card ≤ gates.length := by
    have bound := Finset.card_le_card
      (Finset.subset_univ ((Finset.univ : Finset (Bool × Fin r)).biUnion family))
    simpa only [Finset.card_univ, Fintype.card_fin] using bound
  rw [Finset.card_biUnion pairwise] at cap
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at cap
  simpa only [each] using cap

end Sorting32

open scoped BigOperators

namespace Local.Sorting32Average

theorem count_three {Ω : Type*} [Fintype Ω] (a b : Ω ≃ Ω) (separates : Ω → ℕ)
    (h : ∀ π, 2 ≤ separates π + separates (a π) + separates (b π)) :
    2 * Fintype.card Ω ≤ 3 * ∑ π, separates π := by
  classical
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun π _ => h π)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, a.sum_comp, b.sum_comp] at hsum
  simp at hsum
  omega

def permutePositions (τ : Equiv.Perm (Fin 32)) :
    Equiv.Perm (Equiv.Perm (Fin 32)) where
  toFun π := τ.trans π
  invFun π := τ.symm.trans π
  left_inv π := by ext i; simp
  right_inv π := by ext i; simp

def choiceCount (s : Fin 31) : ℕ := 31 - s.val

theorem sum_reroot {Ω A : Type*} [Fintype Ω] [Fintype A]
    (move : A → Ω ≃ Ω) (f : Ω → ℕ) :
    (∑ π, ∑ a, f (move a π)) = Fintype.card A * ∑ π, f π := by
  classical
  rw [Finset.sum_comm]
  simp [Equiv.sum_comp]

theorem rank_from_pair_counts {Ω A : Type*} [Fintype Ω] [Fintype A]
    (D : ℕ) (num : Fintype.card A = D - 1) (charge : Ω → ℕ) (diff : Ω → A → ℕ)
    (triple : ∀ a, 2 * Fintype.card Ω ≤ 3 * ∑ π, diff π a)
    (decisions : 2 * (∑ π, ∑ a, diff π a) ≤ D * ∑ π, charge π) :
    4 * (D - 1) * Fintype.card Ω ≤ 3 * D * ∑ π, charge π := by
  classical
  calc
    4 * (D - 1) * Fintype.card Ω = 2 * ∑ _ : A, (2 * Fintype.card Ω) := by
      simp [num] <;> ring
    _ ≤ 2 * ∑ a, (3 * ∑ π, diff π a) :=
      Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun a _ => triple a)
    _ = 3 * (2 * ∑ π, ∑ a, diff π a) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      ring
    _ ≤ 3 * (D * ∑ π, charge π) := Nat.mul_le_mul_left 3 decisions
    _ = _ := by ring

def rankWeight (s : Fin 31) : ℚ :=
  4 * ((choiceCount s - 1 : ℕ) : ℚ) / (3 * (choiceCount s : ℚ))

theorem weights_total : (35 : ℚ) ≤ ∑ s : Fin 31, rankWeight s := by decide +kernel

private theorem sum_charges {Ω : Type*} [Fintype Ω] (charge : Fin 31 → Ω → ℕ)
    (h : ∀ s, 4 * (choiceCount s - 1) * Fintype.card Ω ≤
      3 * choiceCount s * ∑ π, charge s π) :
    (35 : ℚ) * Fintype.card Ω ≤ ∑ π, ∑ s, (charge s π : ℚ) := by
  classical
  have point (s : Fin 31) : rankWeight s * Fintype.card Ω ≤ ∑ π, (charge s π : ℚ) := by
    have hd : 0 < choiceCount s := by unfold choiceCount; omega
    have hpos : (0 : ℚ) < 3 * (choiceCount s : ℚ) := by positivity
    have hr : (4 : ℚ) * ((choiceCount s - 1 : ℕ) : ℚ) * Fintype.card Ω ≤
        3 * (choiceCount s : ℚ) * ∑ π, (charge s π : ℚ) := by exact_mod_cast h s
    rw [rankWeight, div_mul_eq_mul_div, div_le_iff₀ hpos]
    simpa only [mul_comm (∑ π, (charge s π : ℚ))] using hr
  calc
    (35 : ℚ) * Fintype.card Ω ≤ (∑ s, rankWeight s) * Fintype.card Ω :=
      mul_le_mul_of_nonneg_right weights_total (by positivity)
    _ = ∑ s, rankWeight s * Fintype.card Ω := Finset.sum_mul ..
    _ ≤ ∑ s, ∑ π, (charge s π : ℚ) := Finset.sum_le_sum fun s _ => point s
    _ = _ := Finset.sum_comm

theorem some_size_ge_seventy {Ω : Type*} [Fintype Ω] [Nonempty Ω] (size : Ω → ℕ)
    (ors ands : Fin 31 → Ω → ℕ)
    (hor : ∀ s, 4 * (choiceCount s - 1) * Fintype.card Ω ≤
      3 * choiceCount s * ∑ π, ors s π)
    (hand : ∀ s, 4 * (choiceCount s - 1) * Fintype.card Ω ≤
      3 * choiceCount s * ∑ π, ands s π)
    (disjoint : ∀ π, (∑ s, ors s π) + (∑ s, ands s π) ≤ size π) :
    ∃ π, 70 ≤ size π := by
  classical
  by_contra! small
  have cap (π : Ω) : (∑ s, (ors s π : ℚ)) + (∑ s, (ands s π : ℚ)) ≤ 69 := by
    have hsmall : size π ≤ 69 := by have := small π; omega
    exact_mod_cast (disjoint π).trans hsmall
  have total := Finset.sum_le_sum (s := Finset.univ) (fun π _ => cap π)
  rw [Finset.sum_add_distrib] at total
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  have positiveCard : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  linarith [sum_charges ors hor, sum_charges ands hand]

end Local.Sorting32Average

namespace Local.Sorting32Order

open scoped BigOperators

abbrev Orders := Equiv.Perm (Fin 32)

def omittedSlot : Fin 32 := 31

def currentSlot (s : Fin 31) : Fin 32 := s.castSucc

def other (s : Fin 31) (a : Fin ((31 - s.val) - 1)) : Fin 32 :=
  ⟨s.val + 1 + a.val, by have := a.isLt; omega⟩

theorem distinct (s : Fin 31) (a : Fin ((31 - s.val) - 1)) :
    omittedSlot ≠ currentSlot s ∧ omittedSlot ≠ other s a ∧ currentSlot s ≠ other s a := by
  have hs := s.isLt
  have ha := a.isLt
  simp only [Fin.ne_iff_vne, omittedSlot, currentSlot, other, Fin.val_castSucc]
  omega

def positions (s : Fin 31) : Finset (Fin 32) :=
  Finset.univ.filter fun i => i.val < s.val

def prefixSet (s : Fin 31) (π : Orders) : Finset (Fin 32) :=
  (positions s).image π

def rotate (s : Fin 31) (a : Fin ((31 - s.val) - 1)) : Orders :=
  (Equiv.swap omittedSlot (currentSlot s)).trans (Equiv.swap (currentSlot s) (other s a))

theorem rotate_omit (s : Fin 31) (a : Fin ((31 - s.val) - 1)) :
    rotate s a omittedSlot = other s a := by
  simp [rotate]

theorem rotate_next (s : Fin 31) (a : Fin ((31 - s.val) - 1)) :
    rotate s a (currentSlot s) = omittedSlot := by
  obtain ⟨h₁,h₂,_⟩ := distinct s a
  simp [rotate, Equiv.swap_apply_def, h₁, h₂]

theorem rotate_other (s : Fin 31) (a : Fin ((31 - s.val) - 1)) :
    rotate s a (other s a) = currentSlot s := by
  obtain ⟨_,h₂,h₃⟩ := distinct s a
  simp [rotate, Equiv.swap_apply_def, Ne.symm h₂, Ne.symm h₃]

theorem rotate_prefix_point (s : Fin 31) (a : Fin ((31 - s.val) - 1)) {x : Fin 32}
    (hx : x.val < s.val) : rotate s a x = x := by
  have hs := s.isLt
  have ha := a.isLt
  have z : x ≠ omittedSlot := by intro eq; rw [eq] at hx; change 31 < s.val at hx; omega
  have y : x ≠ currentSlot s := by intro eq; rw [eq] at hx; exact (Nat.lt_irrefl _) hx
  have w : x ≠ other s a := by intro eq; rw [eq] at hx; change s.val+1+a.val < s.val at hx; omega
  simp [rotate, Equiv.swap_apply_def, z, y, w]

theorem prefix_unchanged (s : Fin 31) (a : Fin ((31 - s.val) - 1)) (π : Orders) :
    prefixSet s ((rotate s a).trans π) = prefixSet s π := by
  apply Finset.image_congr
  intro x hx
  change π (rotate s a x) = π x
  rw [rotate_prefix_point s a (Finset.mem_filter.mp hx).2]

def choice (s : Fin 31) (a : Fin (31 - s.val)) : Fin 32 :=
  ⟨s.val + a.val, by have := a.isLt; omega⟩

theorem choice_injective (s : Fin 31) : Function.Injective (choice s) := by
  intro a b h
  apply Fin.ext
  have t := congrArg Fin.val h
  change s.val + a.val = s.val + b.val at t
  omega

def background (b : Bool) (s : Fin 31) (π : Orders) (x : Fin 32) : Bool :=
  if (π.symm x).val < s.val then b else !b

theorem background_at (b : Bool) (s : Fin 31) (π : Orders) (x : Fin 32) :
    background b s π (π x) = if x.val < s.val then b else !b := by simp [background]

theorem live_choices (b : Bool) (s : Fin 31) (π : Orders) :
    (Finset.univ.filter fun x : Fin 32 => x ≠ π omittedSlot ∧ background b s π x = !b) =
        Finset.univ.image (fun a : Fin (31-s.val) => π (choice s a)) := by
  classical
  ext x
  obtain ⟨j,rfl⟩ := π.surjective x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, background_at, Finset.mem_image,
    Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨hn, hb⟩
    have low : s.val ≤ j.val := by
      by_contra! h
      simp [h] at hb
    have upper : j.val < 31 := by
      by_contra! q
      apply hn
      apply congrArg π
      apply Fin.ext
      change j.val = 31
      omega
    refine ⟨⟨j.val - s.val, by omega⟩, ?_⟩
    apply Fin.ext
    change s.val + (j.val - s.val) = j.val
    omega
  · rintro ⟨a,rfl⟩
    have ha := a.isLt
    constructor
    · intro h
      have he := congrArg Fin.val (π.injective h)
      change s.val+a.val=31 at he
      omega
    · have hn : ¬ (choice s a).val < s.val := by change ¬ s.val+a.val<s.val; omega
      simp [hn]

theorem sum_live {M : Type*} [AddCommMonoid M] (f : Fin 32 → M)
    (b : Bool) (s : Fin 31) (π : Orders) :
    (∑ x ∈ Finset.univ.filter (fun x => x ≠ π omittedSlot ∧ background b s π x = !b), f x) =
    ∑ a : Fin (31-s.val), f (π (choice s a)) := by
  classical
  rw [live_choices, Finset.sum_image]
  intro a _ c _ heq
  exact choice_injective s (π.injective heq)

theorem live_card (b : Bool) (s : Fin 31) (π : Orders) :
    (Finset.univ.filter fun x => x ≠ π omittedSlot ∧ background b s π x = !b).card = 31-s.val := by
  classical
  have inj : Function.Injective (fun a : Fin (31-s.val) => π (choice s a)) :=
    fun _ _ h => choice_injective s (π.injective h)
  rw [live_choices, Finset.card_image_of_injective _ inj]
  simp

theorem background_fixed (b : Bool) (s : Fin 31) (π τ : Orders)
    (fixed : ∀ j : Fin 32, j.val < s.val → τ j = j) :
    background b s (τ.trans π) = background b s π := by
  funext x
  have eqv (y : Fin 32) : (τ.symm y).val < s.val ↔ y.val < s.val := by
    constructor
    · intro h
      have he : y = τ.symm y := (τ.apply_symm_apply y).symm.trans (fixed _ h)
      rwa [he]
    · intro h
      have he : τ.symm y = y := τ.injective ((τ.apply_symm_apply y).trans (fixed _ h).symm)
      rwa [he]
  change (if (τ.symm (π.symm x)).val < s.val then b else !b) =
    (if (π.symm x).val < s.val then b else !b)
  by_cases h : (π.symm x).val < s.val
  · simp [h, (eqv _).mpr h]
  · have hnot : ¬ (τ.symm (π.symm x)).val < s.val := mt (eqv _).mp h
    simp only [if_neg hnot, if_neg h]

def selectChoice (s : Fin 31) (a : Fin (31 - s.val)) : Orders :=
  Equiv.swap (currentSlot s) (choice s a)

theorem select_current (s : Fin 31) (a : Fin (31 - s.val)) :
    selectChoice s a (currentSlot s) = choice s a := by simp [selectChoice]

theorem select_omitted (s : Fin 31) (a : Fin (31 - s.val)) :
    selectChoice s a omittedSlot = omittedSlot := by
  have ha := a.isLt
  have z : omittedSlot ≠ currentSlot s := by
    intro h; have e := congrArg Fin.val h; change 31=s.val at e; omega
  have w : omittedSlot ≠ choice s a := by
    intro h; have e := congrArg Fin.val h; change 31=s.val+a.val at e; omega
  simp [selectChoice, Equiv.swap_apply_def, z, w]

theorem select_fixed (s : Fin 31) (a : Fin (31 - s.val)) (j : Fin 32) (h : j.val < s.val) :
    selectChoice s a j = j := by
  have z : j ≠ currentSlot s := by intro he; rw [he] at h; exact (Nat.lt_irrefl _) h
  have w : j ≠ choice s a := by
    intro he; rw [he] at h; change s.val+a.val < s.val at h; omega
  simp [selectChoice, Equiv.swap_apply_def, z, w]

theorem sum_other_le (s : Fin 31) (π : Orders) (f : Fin 32 → ℕ) :
    (∑ r : Fin ((31-s.val)-1), f (π (other s r))) ≤
        ∑ a : Fin (31-s.val), f (π (choice s a)) := by
  classical
  let inc (r : Fin ((31-s.val)-1)) : Fin (31-s.val) :=
    ⟨r.val+1, by have := r.isLt; omega⟩
  have inj : Function.Injective inc := by
    intro a b h; apply Fin.ext
    have e := congrArg Fin.val h
    change a.val+1=b.val+1 at e
    omega
  have rel (r) : choice s (inc r) = other s r := by
    apply Fin.ext
    change s.val + (r.val+1) = s.val+1+r.val
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun a : Fin (31-s.val) => f (π (choice s a)))
    (Finset.subset_univ (Finset.univ.image inc)) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)] at h
  simpa only [rel] using h

end Local.Sorting32Order

open scoped BigOperators
open Local.Sorting32Order Local.Sorting32Average

namespace Local.Sorting32Phase

abbrev State := Fin 32 → Bool
abbrev Inputs := Fin 32

def available (b : Bool) (x : State) (i : Inputs) :=
  Finset.univ.filter fun j => j ≠ i ∧ x j = !b

def currentScore (b : Bool) (s : Fin 31) (F : State → Inputs → Inputs → ℕ)
    (π : Orders) := F (background b s π) (π omittedSlot) (π (currentSlot s))

theorem sum_all_choices (b : Bool) (s : Fin 31) (F : State → Inputs → Inputs → ℕ) :
    (∑ π : Orders, ∑ j ∈ available b (background b s π) (π omittedSlot),
      F (background b s π) (π omittedSlot) j) =
    (31 - s.val) * ∑ π : Orders, currentScore b s F π := by
  classical
  let move (a : Fin (31-s.val)) := permutePositions (selectChoice s a)
  have eqscore (π : Orders) (a : Fin (31-s.val)) :
      F (background b s π) (π omittedSlot) (π (choice s a)) = currentScore b s F (move a π) := by
    unfold currentScore
    change _ = F (background b s ((selectChoice s a).trans π))
      (π (selectChoice s a omittedSlot)) (π (selectChoice s a (currentSlot s)))
    rw [select_omitted, select_current, background_fixed _ _ _ _ (select_fixed s a)]
  calc
    _ = ∑ π : Orders, ∑ a : Fin (31-s.val),
        F (background b s π) (π omittedSlot) (π (choice s a)) :=
      Finset.sum_congr rfl (fun π _ => sum_live _ _ _ _)
    _ = ∑ π : Orders, ∑ a : Fin (31-s.val), currentScore b s F (move a π) :=
      Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun a _ => eqscore π a
    _ = _ := by simpa using sum_reroot move (currentScore b s F)

def separated (b : Bool) (s : Fin 31) (E : State → Inputs → Inputs → Inputs → ℕ)
    (π : Orders) (r : Fin ((31-s.val)-1)) :=
  E (background b s π) (π omittedSlot) (π (currentSlot s)) (π (other s r))

theorem decision_sum (b : Bool) (s : Fin 31) (C : State → Inputs → Inputs → ℕ)
    (E : State → Inputs → Inputs → Inputs → ℕ)
    (localCost : ∀ π : Orders, let x := background b s π; let i := π omittedSlot
      2 * (∑ j ∈ available b x i, ∑ k ∈ available b x i, E x i j k) ≤
        (31-s.val) * ∑ j ∈ available b x i, C x i j) :
    2 * (∑ π : Orders, ∑ a, separated b s E π a) ≤
      (31-s.val) * ∑ π : Orders, currentScore b s C π := by
  classical
  let pairScore (x : State) (i j : Inputs) := ∑ k ∈ available b x i, E x i j k
  have localSum := Finset.sum_le_sum (s := Finset.univ) (fun π _ => localCost π)
  change (∑ π : Orders, 2 * (∑ j ∈ available b (background b s π) (π omittedSlot),
      pairScore (background b s π) (π omittedSlot) j)) ≤
    ∑ π : Orders, (31-s.val) * ∑ j ∈ available b (background b s π) (π omittedSlot),
      C (background b s π) (π omittedSlot) j at localSum
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_all_choices b s pairScore,
    sum_all_choices b s C] at localSum
  have dpos : 0 < 31-s.val := by omega
  have cancel : 2 * (∑ π : Orders, currentScore b s pairScore π) ≤
      (31-s.val) * ∑ π : Orders, currentScore b s C π := by
    rw [mul_left_comm] at localSum
    exact Nat.le_of_mul_le_mul_left localSum dpos
  apply le_trans _ cancel
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro π _
  unfold currentScore pairScore available
  rw [sum_live]
  exact sum_other_le s π _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem rank_estimate (b : Bool) (s : Fin 31) (C : State → Inputs → Inputs → ℕ)
    (E : State → Inputs → Inputs → Inputs → ℕ)
    (localCost : ∀ π : Orders, let x := background b s π; let i := π omittedSlot
      2 * (∑ j ∈ available b x i, ∑ k ∈ available b x i, E x i j k) ≤
        (31-s.val) * ∑ j ∈ available b x i, C x i j)
    (triple : ∀ (π : Orders) (a : Fin ((31-s.val)-1)),
      let x := background b s π
      let i := π omittedSlot
      let j := π (currentSlot s)
      let k := π (other s a)
      2 ≤ E x i j k + E x k i j + E x j k i) :
    4 * (choiceCount s - 1) * Fintype.card Orders ≤
      3 * choiceCount s * ∑ π : Orders, currentScore b s C π := by
  classical
  apply rank_from_pair_counts (31 - s.val) (A := Fin ((31-s.val)-1))
    (by simp) (currentScore b s C) (separated b s E) _ (decision_sum b s C E localCost)
  intro a
  let τ := rotate s a
  let move := permutePositions τ
  apply count_three (Ω := Orders) move (move.trans move) (fun π => separated b s E π a)
  intro π
  have hrot (q : Orders) : background b s (τ.trans q) = background b s q :=
    background_fixed b s q τ (fun _ h => rotate_prefix_point s a h)
  change 2 ≤ separated b s E π a + separated b s E (τ.trans π) a +
    separated b s E (τ.trans (τ.trans π)) a
  simp only [separated, hrot, Equiv.trans_apply, τ, rotate_omit, rotate_next, rotate_other]
  exact triple π a

end Local.Sorting32Phase

open scoped BigOperators
open Local.Sorting32Order Local.Sorting32Average Local.Sorting32Phase
open PEqualNP.ComparatorBank Sorting32

namespace Local.Sorting32Glue

theorem prefix_iff (s : Fin 31) (π : Orders) (x : Fin 32) :
    x ∈ prefixSet s π ↔ (π.symm x).val < s.val := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp hy).2
  · intro h
    exact Finset.mem_image.mpr ⟨π.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
      π.apply_symm_apply x⟩

theorem bg_phase (b : Bool) (s : Fin 31) (π : Orders) :
    background b s π = phaseInput b (prefixSet s π) := by
  funext x
  simp only [background, phaseInput, prefix_iff]

theorem omitted_outside (s : Fin 31) (π : Orders) : π omittedSlot ∉ prefixSet s π := by
  rw [prefix_iff, π.symm_apply_apply]
  change ¬ 31 < s.val
  omega

theorem room (s : Fin 31) (π : Orders) : (prefixSet s π).card + 1 < 32 := by
  have h := live_card_phaseInput true (prefixSet s π) (π omittedSlot) (omitted_outside s π)
  rw [← bg_phase] at h
  change (available true (background true s π) (π omittedSlot)).card = 32-1-(prefixSet s π).card at h
  have hcard : (available true (background true s π) (π omittedSlot)).card = 31 - s.val :=
    live_card true s π
  rw [hcard] at h
  have hs := s.isLt
  omega

theorem current_live (b : Bool) (s : Fin 31) (π : Orders) :
    π (currentSlot s) ∈ live b (background b s π) (π omittedSlot) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro h
    have e := congrArg Fin.val (π.injective h)
    change s.val=31 at e
    omega
  · rw [background_at]
    simp [currentSlot]

theorem chain_order (b : Bool) (s t : Fin 31) (π : Orders) (hlt : s<t) :
    phaseOrder b (pulse b (background b s π) (π (currentSlot s))) (background b t π) := by
  rw [bg_phase, bg_phase, pulse_phaseInput]
  apply phaseInput_order
  apply Finset.insert_subset
  · rw [prefix_iff, π.symm_apply_apply]
    exact hlt
  · intro j hj
    exact (prefix_iff t π j).mpr (lt_trans ((prefix_iff s π j).mp hj) hlt)

noncomputable def selectedCost (N : Network 32) (gates : Fin 32 → List Gate)
    (b : Bool) (x : State) (i j : Inputs) : ℕ := by
  classical
  exact if h : Nonempty (StepTrace N (gates i) b x i) then
    ((Classical.choice h).charges j).length else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem family_bound (N : Network 32) (gs : Fin 32 → List Gate)
    (formed : ∀ i, WellFormed (bank N) (gs i)) (positive : ∀ i, Positive (gs i))
    (all : ∀ i, ComputesAll (bank N) (gs i) ((List.range 31).map (fun t => del i (t+1)))) :
    ∃ i, 70 ≤ (gs i).length := by
  classical
  have existsTrace (b : Bool) (s : Fin 31) (π : Orders) :
      Nonempty (StepTrace N (gs (π omittedSlot)) b (background b s π) (π omittedSlot)) := by
    rw [bg_phase]
    exact stepTrace_delete N _ (formed _) (positive _) b _ _ (omitted_outside s π) (room s π) (all _)
  let traces (b : Bool) (s : Fin 31) (π : Orders) := Classical.choice (existsTrace b s π)
  have cost_eq (b : Bool) (s : Fin 31) (π : Orders) (j : Inputs) :
      selectedCost N gs b (background b s π) (π omittedSlot) j =
      ((traces b s π).charges j).length := by
    simp only [selectedCost, dif_pos (existsTrace b s π), traces]
  let charges (b : Bool) (s : Fin 31) (π : Orders) := currentScore b s (selectedCost N gs b) π
  have bound (b : Bool) (s : Fin 31) :
      4 * (choiceCount s - 1) * Fintype.card Orders ≤ 3 * choiceCount s * ∑ π, charges b s π := by
    apply rank_estimate b s (selectedCost N gs b) (fun x i j k => unsharedBit b x N i j k)
    · intro π
      dsimp only
      have ht := (traces b s π).cost
      rw [unsharedCount_eq_sum] at ht
      have hc : (live b (background b s π) (π omittedSlot)).card = 31-s.val := live_card b s π
      rw [hc] at ht
      simp only [cost_eq]
      exact ht
    · intro π a
      dsimp only
      have ht := two_unshared b (background b s π) N (π omittedSlot) (π (currentSlot s)) (π (other s a))
      omega
  have combined (π : Orders) :
      (∑ s : Fin 31, charges true s π) + (∑ s : Fin 31, charges false s π) ≤ (gs (π omittedSlot)).length := by
    have ht := totalCharges_le N (gs (π omittedSlot)) (formed _) (positive _) (π omittedSlot)
      (fun b s => background b s π) (fun s => π (currentSlot s)) (fun b s => traces b s π)
      (fun b s => current_live b s π) (fun b s t h => chain_order b s t π h)
    simpa only [charges, currentScore, cost_eq] using ht
  obtain ⟨π,hπ⟩ := some_size_ge_seventy (fun π : Orders => (gs (π omittedSlot)).length)
    (charges true) (charges false) (bound true) (bound false) combined
  exact ⟨π omittedSlot,hπ⟩

end Local.Sorting32Glue

end PEqualNP.Outside.L_meta_95799

theorem PEqualNP.Outside.L_meta_95799 : (∀ N : PEqualNP.ComparatorBank.Network 32, PEqualNP.ComparatorBank.Sorts N →
  ∃ i : Fin 32, ∀ gates : List PEqualNP.ComparatorBank.Gate,
    PEqualNP.ComparatorBank.WellFormed (PEqualNP.ComparatorBank.bank N) gates →
    PEqualNP.ComparatorBank.Positive gates →
    PEqualNP.ComparatorBank.ComputesAll (PEqualNP.ComparatorBank.bank N) gates ((List.range 31).map (fun t => PEqualNP.ComparatorBank.del i (t + 1))) →
    70 ≤ gates.length) := by
  intro N _
  by_contra! missing
  choose gates formed positive computes small using missing
  obtain ⟨i, hi⟩ := PEqualNP.Outside.L_meta_95799.Local.Sorting32Glue.family_bound N gates formed positive computes
  exact (Nat.not_lt_of_ge hi) (small i)
