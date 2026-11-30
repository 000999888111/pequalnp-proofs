import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94152__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

-- Relabeling and restriction adapted from lean/PEqualNP/Outside/L_meta_12178.lean
-- at commit 7c449407b632c9c91699bd585a3ded15c2463393.
-- Count all gates, not only binary gates, when simplifying a restriction.
theorem getD_snoc_eq {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp [List.getD_eq_getElem?_getD]

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
namespace Restrict

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_initial (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_initial gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_initial gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_initial r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem step_cost (n : ℕ) (acc : List Stat × List Gate) (g : Gate) :
    (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
  let res := simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  change (acc.2 ++ res.1.toList).length ≤ _
  cases h : res.1 <;> simp [h]

theorem elim_cost (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [elim]
  | cons g gs ih =>
    rw [elim_cons, List.length_cons]
    have h₁ := ih (elimStep n acc g)
    have h₂ := step_cost n acc g
    omega

def Stable (acc : List Stat × List Gate) (w v : List Bool) : Prop :=
  acc.1.length = w.length ∧ acc.1.length = v.length ∧
    ∀ i j, acc.1.getD i (Sum.inl false) = Sum.inr j → w.getD i false = v.getD i false

theorem stable_step (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g)
    (w v : List Bool) (h : Stable acc w v)
    (cost : (elimStep n acc g).2.length = acc.2.length + 1) :
    Stable (elimStep n acc g)
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) := by
  let get := fun i => acc.1.getD i (Sum.inl false)
  let ins := g.inputs.map get
  let res := simplify g.op (n + acc.2.length) ins
  let wval := g.op.eval (g.inputs.map fun i => w.getD i false)
  let vval := g.op.eval (g.inputs.map fun i => v.getD i false)
  have live (j : ℕ) (hj : res.2 = Sum.inr j) : wval = vval := by
    have noConst : ∀ c, Sum.inl c ∉ ins := by
      intro c hc
      rcases hg.1.1 with ha | ho | hn
      · have gone := simplify_count g.op (n + acc.2.length) ins (Or.inl ha)
          (by simpa [ins] using hg.1.2) (fun he => by simpa [ins] using hg.2 he) ⟨c, hc⟩
        change res.1 = none at gone
        change (acc.2 ++ res.1.toList).length = _ at cost
        simp [gone] at cost
      · have gone := simplify_count g.op (n + acc.2.length) ins (Or.inr (Or.inl ho))
          (by simpa [ins] using hg.1.2) (fun he => by simpa [ins] using hg.2 he) ⟨c, hc⟩
        change res.1 = none at gone
        change (acc.2 ++ res.1.toList).length = _ at cost
        simp [gone] at cost
      · have hn' : g.op = GateOp.not := by simpa using hn
        have len : ins.length ≤ 1 := by simpa [ins] using hg.2 hn'
        rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩
        · simp at hc
        · simp at hc
          subst a
          simp [res, hn', simplify, simpNot] at hj
        · simp at len
    have same : g.inputs.map (fun i => w.getD i false) = g.inputs.map (fun i => v.getD i false) := by
      apply List.map_congr_left
      intro i hi
      cases e : get i with
      | inl c => exact (noConst c (List.mem_map.2 ⟨i, hi, e⟩)).elim
      | inr r => exact h.2.2 i r e
    exact congrArg (g.op.eval) same
  refine ⟨by simp [elimStep, h.1], by simp [elimStep, h.2.1], ?_⟩
  intro i j hj
  change (acc.1 ++ [res.2]).getD i (Sum.inl false) = Sum.inr j at hj
  change (w ++ [wval]).getD i false = (v ++ [vval]).getD i false
  by_cases e : i = acc.1.length
  · subst i
    rw [getD_snoc_eq] at hj
    rw [getD_snoc_len _ _ _ _ h.1.symm, getD_snoc_len _ _ _ _ h.2.1.symm]
    exact live j hj
  · rw [getD_snoc_ne _ _ _ _ e] at hj
    have ew : i ≠ w.length := fun hw => e (hw.trans h.1.symm)
    have ev : i ≠ v.length := fun hv => e (hv.trans h.2.1.symm)
    rw [getD_snoc_ne _ _ _ _ ew, getD_snoc_ne _ _ _ _ ev]
    exact h.2.2 i j hj

theorem stable_elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (w v : List Bool)
    (hok : ∀ g ∈ gs, NOk g) (h : Stable acc w v)
    (cost : (elim n gs acc).2.length = acc.2.length + gs.length) :
    Stable (elim n gs acc) (wiresFrom gs w) (wiresFrom gs v) := by
  induction gs generalizing acc w v with
  | nil => exact h
  | cons g gs ih =>
    rw [elim_cons, List.length_cons] at cost
    have h₁ := elim_cost n gs (elimStep n acc g)
    have h₂ := step_cost n acc g
    have hstep : (elimStep n acc g).2.length = acc.2.length + 1 := by omega
    rw [elim_cons, wiresFrom_cons, wiresFrom_cons]
    apply ih (elimStep n acc g) _ _ (fun g' hg' => hok g' (by simp [hg']))
    · exact stable_step n acc g (hok g (by simp)) w v h hstep
    · omega

theorem stable_init (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    Stable (initStats n b, []) (List.ofFn y ++ [b]) (List.ofFn y ++ [!b]) := by
  refine ⟨by simp [initStats], by simp [initStats], ?_⟩
  intro i j h
  by_cases eq : i = n
  · subst i
    change (initStats n b).getD n (Sum.inl false) = Sum.inr j at h
    rw [initStats_last] at h
    cases h
  · rw [getD_snoc_ne _ _ _ _ (by simpa using eq), getD_snoc_ne _ _ _ _ (by simpa using eq)]

theorem restrict_last (n : ℕ) (gs : List Gate) (out : ℕ) (f : BFn (n + 1)) (b : Bool)
    (hok : ∀ g ∈ gs, Ok g)
    (hev : ∀ x : Fin (n + 1) → Bool, Circuit.eval ⟨gs, out⟩ (List.ofFn x) = f x)
    (hdep : ∃ y : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y (!b)))
    (hnc : ∃ y z : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc z b)) :
    ∃ (gs' : List Gate) (o' : ℕ), (∀ g ∈ gs', Ok g) ∧ gs'.length < gs.length ∧
      ∀ y : Fin n → Bool, Circuit.eval ⟨gs', o'⟩ (List.ofFn y) = f (Fin.snoc y b) := by
  let norm := gs.map normGate
  have normOK : ∀ g ∈ norm, NOk g := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g' (hok g' hg')
  have normEval (x : Fin (n + 1) → Bool) :
      (wiresFrom norm (List.ofFn x)).getD out false = f x := by
    rw [show norm = gs.map normGate from rfl, wiresFrom_norm]
    exact hev x
  let start : List Stat × List Gate := (initStats n b, [])
  let acc := elim n norm start
  have atOut (y : Fin n → Bool) :
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD out (Sum.inl false)) =
        f (Fin.snoc y b) := by
    have h := inv_elim n (List.ofFn y) (by simp) norm _ _
      (fun g hg => (normOK g hg).1) (inv_init n b y)
    have e := (h.2 out).2
    change statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD out (Sum.inl false)) = _ at e
    rw [← ofFn_snoc] at e
    exact e.trans (normEval _)
  cases he : acc.1.getD out (Sum.inl false) with
  | inl c =>
    obtain ⟨y, z, hne⟩ := hnc
    exact (hne (by rw [← atOut y, ← atOut z, he]; rfl)).elim
  | inr j =>
    have hle : acc.2.length ≤ gs.length := by
      have h := elim_cost n norm start
      change acc.2.length ≤ start.2.length + norm.length at h
      simpa [start, norm] using h
    have hlt : acc.2.length < gs.length := by
      by_contra! hge
      have e : (elim n norm start).2.length = start.2.length + norm.length := by
        change acc.2.length = _
        simpa [start, norm] using (Nat.le_antisymm hle hge)
      obtain ⟨y, hy⟩ := hdep
      apply hy
      have hstable := stable_elim n norm start (List.ofFn y ++ [b]) (List.ofFn y ++ [!b])
        normOK (stable_init n y b) e
      have e' := hstable.2.2 out j he
      rw [← ofFn_snoc, ← ofFn_snoc, normEval, normEval] at e'
      exact e'
    refine ⟨acc.2, j, elim_ok n norm start (by simp [start]), hlt, ?_⟩
    intro y
    have e := atOut y
    rw [he] at e
    exact e

end Restrict

-- The restricted four-input function has edges 01, 12, 03 before negation.

-- CaDiCaL certificate for all sixteen rows, packed using notes/data/lrat-link/genrow.py

-- at commit 7c449407b632c9c91699bd585a3ded15c2463393.
def fn (x : Fin 4 → Bool) : Bool := (5431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
91596327850398709303238806805852866159469090291214863965226616786554608355232606854287660365050320753611878933219318200966343157373851823063605954195455417616746695743430373092495215605079459877648462142737640574922736034700058145211597137224359603268473003705069514306826799893366571904434520991125276200961,
93395776147143756143749081684417255642039812308107922028677974582371119475484217007336677397886054320404612927045779805400600467873445536542403198420704011093047226908456631437152908606584855909155291856686454218229931749215313131119734478178474427817609104320043297329587306323141889409061333555491790473256,
89884656743115795386465259539459892260544116994662383685340826000131162730301943345146858820744006934449786488836166254869819033313804171004842601885444538592591393734000092025653546060443924202628230267736661216764477255282750796704668243883419168842924339397809800772161292927322799316583946926506205249617,
96819117566873186209434820566656239899460395084609755771262089312631041293765428843327785894676043868514744163697321399771678189506598848536711346712160070186868842725204155968479780185093157710689238383732001549412736621837904156539283378692794640006457287780379257126027317003408109066950843843552628179070,
89884658804514190070983445348446599059029098106670965436439037284666377539744777022402141003186302925630926707521305740745118618429304441737974006210993824959754656607901641074265714695789003471743900915938559120271828129260431418827221692286221300284994789220479359342719308083582486329520990219653139660800,
89884656744229633946539469039596296738007307724071605480210928800495549640973829642075252214108768514554065597234790578677562448087591324184191305367676196892773369781627280795545733632213224778280454426490303589483651291236769653565187673588079969528745235536291211992391132710722298156689871854712089739264,
100730509725399480659798055823038537407473811872205126584900822642166286756422827099979517025092916708817116577839278294486234398352502599058961746640933178888351318147743311770949986709874835148413835546413911330870591672144493529994268447934603816971025742113140106232386252472407905333719767888240446537728,
89884659601164227991537709802028769286235767134144137044008053699987610833484747442327848144828397983134349834357104921749550961749146755534977661080651652909327931125556247605585312110081498180677863969099684699214824295901190050129885122901508493653316398812870751992642472141863352391549927491789280772344,
89884656743115795744605549458401202883885651701528499061416377595482864515146932321666517319756643391386489183040383091405060017724329626801137616608142948620984487395594326775393346604757586059325396721640932074089507868586091670357869113921075457707889451641962552956759984103186558459707796903752316262674,
89884656743115795386465259539451236680898848947115328786168279384612238378194996001431685469917737676643630083144913001793700971583276864949948768225720833705527733133824253196065322890825339127113702717132923016624273368338895053589188609448322770198938123952427449555995199945905764510370146167416508383232,
89884656743115795386465259539451248007533596495778210430880029188982381666837151780799673084681369542448529353994638653648226292126959417740870252027395659792852196630473459972326515726616920282395272024931551099556479044642538056720179776628918494532837545804133365056166605751046957632787872810740498825216,
89884656743116713473007645510564598612346845892855719664376993981706120901403165814456031256074614078379652289699643927298281702519772509957027395631961302506138042990474194093071412888725814315776768992346662102386385835191671059778243783156481081078634127737921349278959496887552062240859676399186462375936,
107317077269047291341538716435113319958518527143042672435086305258090416177132124792852226913218504270691065406890594203721253385504162869367491216172950669259020341173483023316253119614751694738538177306602729991128058341940741542352969626367050550664143536717807571214034701755125723829841869302298992936960,
89893893147309741010771834963403923595364030454879811224738973416929730318579356153136333760522572021849026071366884932560668894780258229388393615160766504051000018426417128148042277138668000445640178174550607846139725046243909378228165954828182280473283715335270505447388136366970905339238609002208716156928,
89884656743116995385451367289771232500881132888483170138800479843169324334092404297608634944005037088135032456198036227436886111763847293498593710347333708229365403427656412367963296363992766375014433302118023344750682660569925740563718266373649519681818355855185596573448558888947258610059441015726538752000,
112410687516661766430461114949599403942896439807280233937479526049566879171447325627894940016750474500642751315832265196419324138444301754432489599372973152625177629854252492960976930276367726799823282252295677525129754439807647568345494629242319060358290981985074439562053315203110374258129350655280408428544,
89884656743115795386465259539451236689830328365165508334273246827402409624884173644221471493846856396738407335633866809790401389365958670356974759435949417023211842492918731535213431562878898517252638105580039485375599292796284189454799667171339918134642308370691399178159048044926273231261992878256697638912,
89884662644784295904578238200737561928192034014093418620722856087772371393792386841789500929750946023540399716525097448479838770832337801691835512726639537320052959330646213633135981595884608142264342146510041704243779589092999231026356708023634565227194016244639244346012580521678471952938169502357000290304,
116186984773742648536920555474445346253283143816979073275478617292914736846867796697634182683960576543130126329897793792179587090383143012559333020271795325902773799166938675459686549704447797162568985261108246675242943715832121349191857322999020177950692054333233078537665213975109674610146544740879709503488,
118777700332044472381076728100580690849533478183827912710219004872271614213776168311677639940708274512106797009495576724873176028928935347199291334484807459050502345094065930026944448422681581767987994917970379865718410914587505441988763801080569917074617645021927640937707374674376463354014209655985937762904,
89884656743115795386869925342557360942475945361541055452836432636076467947339764572457798645732329468988721736911284060174079300009065407898595006381118804048256646005406787255804559537475673406704276210087536536765095981067463006584978589492866194380119978594243845459326619820277497965714642461615017951891,
89884656743117499335129524806490438309102604148041108723228637350742395702458712336006921789274931918423096277665501704943388113750022852715356306350324918256806732387257840842994391790019373907556224600942810074722395995546340746916382614713508132441860724771355644793797293887189283439265301048108813123584,
89884656743115795386465460035971102324637111195435616925285781573405054058256345795192961519946909898909476075116019736576985165184020025340875505556058007955701337466836283433285757430655110356526172452882010987039168062211364952779836285914773194846930935930022015324605097637597315386966242453117049241600,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
89884656743115795386465259539451236680898848947115328636715040578866337902750481566354238661203768010560056939935696678829394884407208311246423715319737062188883946712432742638151109800623047059726541476042502884419075341171231440736956555270413618581675255342293149119973622969239858152417678164812112068608,
1386334847060407429789207092071541851718218537687908287585239790307310653902812811519987203052069789048695605480701785914487078912]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
120575058496756165273561237009346942809033254526649025151847649863099042448419051313517529847757174607904722646293968653180686249358260468183197335076984243198063394610587132449808489715704149679945633638986968380848797564352621189288199439131630028406445559934780055231603011776521182393913063719184054999730,
174473303914452134951246231350597050811650163890760117409176183764398690142110565201239721004056574039327891441052187839695355728214630591518908571724052615562255648785164857606473772783357466300848128950681178615225748496457736079959729350057816411228721216619430247130912338135337466481895886075508385907634,
90200903438423573983586486638657295126408449393690146389141150924206619079630568542868657216668484727899839750210832174365684438798874157484761575567701592274312428417922439628975243383342286581818226341332029583214592403739079777158128250597623748007067919979508796565424038257532072542470043653449018910720,
90382079933022285273726711386310900705184011636237365657475466752362930367054437498103392117141205374694352997090456182259572953184750092301474941776440370697452119082223786309129408611651597039296821315048437251711098111613787271228160754874959502155410337009947757833433371997760414060989217174573186112201,
111217047758800783864176008357724857507569108516329486027306850144720304989592130863836462934778373113444264280384052757907954206896454701239875696995366895430286559999829367680405593697707061196412510312071262286761003587933435937994322386822681341781592960507225020752443827109510210178664958557960633143980,
90156076561698509426328193699628539101899764827423777983773175524312792377511075855373550423202316656513305323565061883418050765063197056451838416072979839663218677797576941718038726481309939729394456284187791107012269635358361698772956379503905768459418664759735514856383069099057843120900718298079952900203,
142694139350079410732488099927407983546425356131490652048060357067296297878730468764411468789297064847855150507522936088194066712174491583234667046393278403660202387351642959220737884558501085636885575718151593513296778637756334199730043710649310996281669713335449967331464189257686325090226431720247260340947,
101220384722606883166192713105426093821025167038256367620159479679829361968692583175462043535033222196161719008009072767867283250596674979893729610581313525993722389401157001504425170451538067453941976083023436519348179006596247434931976914243575148555092263131974669647463959551575124466430961171020740548770,
118896566639981636890913524837618269215183886578400828068539393842756623361046215256301497347201476634421878876972911395210113626804110409026120282261443814089621695343498036125641903726648140204550737634244689538396166537004783068221954008462704984569967066559044536261660734066775887593755471277404900039235,
138083195983373795381381397805027510275684776273889935356210233772252046896254401903029626579923884199600937624983713531699028717692471963999907582931110662020461001811138127830560007101785513039607680202875371263919677752738234097524868656017554367201753050753518582266290856329734864940517339092018802241851,
131901519273726722914189293396726317757203384304381583002912000473767900678743425137783926674034935879897094788886493505486317083853038533747044362203489623259895663512260610154704155468834423433251311551994113190860773712490588331360499378057240760419784701281849475524132165634548111988695090825276045266949,
120319837354425216738639107523445170549140379966465022668404410459450987667902048126068240861245149366121381420523037769352619653082618500527207320468545277057526781661637822799685645451968624632513374894396985784473564575031849994769754471489222718249599807278686564579813483808488026951430663630894689229492,
120446189890055238849551530676974826767708379065588499414755529885996947962225358734012805520421689080845878668866764701959691723332681140201558652894823113649016234339544299030112947052408282472920070686553698586464232850362250873638299751728163911976931686706850534945313697051874246350552424896569828528561,
103565381802921298985498456548359270888829131854609998326384145480070153758433945803370445908037270588591987724700742180354989890161827020048251227920625065088798443811060001339508316193910202746226616099874597349173344649227065941225818501746167455767123673969277339962408767917366722338121182827265347939244,
119167643847846326249345969151129947340264789370246487650762070841138927436409382733063416318654275109132697329382116912173770904502713514993005654377935264634792496061944333115437947875359733875427536069267823333108944421035174775318524988708334979341205355072551457041696310309439979765745813959830525339063,
142738138623841745818292600620171737245949321021920807620270978908660962573618045139653714890313866732498874084874965974725151339456789709750662417107615853677997513523127867727714941178615417646811779563307862043677876148940767676637169793119368983091804525752507016969462748347654910330082537937326946181543,
103202034669021227823467059399194310089496776323666688211881069783815288412838872751252329734119894267902060811332658061490805527506133728053868287045518929426818256000566903769657032815228358590638307889277754788095504981817609751710145338125706967876109568726504284177995485733276179864651915960821694167715,
135792982656630212645293526476192506091121099787669839703348095249593792562852447341127866966125329854820195782342429172127877120135143654626105171816708427126855512513823109705847412266819839343187405454803222232442261267086945841660234235322154828259258297308520134810944972569180896184149737850835037046195,
111964275952172691922285968313096024130834428886146825117758789086006344150720529133493555238596173347416476514101545034782761003423503143854123088601251054946206911020096277386551293301878895246820618301306771951323878855083402095314811014147516977827732767755498423482519040734935674872177646038091059233138,
123246020880838656605428901367501395698973493025332205704947723276912303577978306934416857205063976072263526105939649377177491496359798674533313591010066938462863923803043636207570561628671575625584770851302885356832010087661721944186110342767310229799178602260230664815983655978699773055851674561496246917279,
135677248711063113707203652270352556012519550663203147005407952201166618142438736165462205002386659938434844624928169941052987021501813119966069657812421510556787411594762928822986988872612418191372778915726373265116068689339519033974827744995666375026812445621641183521410836996237948617628790732444798034189,
96819183543923028188805456879717992400534673188678517131749675534455104548522112205473346197851631040902117372226613885916750523064743868033429606062272522125921996945770706175617855505883637851431806350199627907503359301474665416682612065126309305229852219144873088503271755077153087116281358555797116170506,
90111024542546133479866737079809219057354658633710550827280364222431848198775460052800293940077714006355760215870208190642115118686543022065867490050145628939823848653085567568169018039918231894370243756322406083395286723064649246147222659032680850550584399295328979762523500832444233856308256135858528547319,
140981956975778841918282713592235630116670826513918277416599659123177776869390192328245028332236733759468652469816152405019021364638175747824797204334684566678358356398929160677559430895070335543472097866200627865840673356820560337019133775571395511813296883979616396721657457189858930422255972666479142793987,
106359581229142064674042670994972081364380826768553694009035524937732166703215228087870641544504357700036864806622795591702959770926229772095847878251692407876493620583620433965990570483446984220602953071311386798910518974628661455777080231832096315514363956237200469022109595307011975069873880204466018632182,
103054767186878226705015964446686835164296994888413373735785927372556016236029684029715459389032584714355936917074905441861558157973071551184456698516757225019411723034207293059137934265657058679838891960341966686964925435184786018046141124230056029307919556017318262972855282584291173120973696962490819402474,
108716232111724466110248423351445814422220562303580767266359900652756228262955512825422151355493997572647965040987109361375143776882727232208809286426429642985970023512311444787212696193233011395197086138283141557268339936697161275765928387835613909109225720748231838010256990109455296490339873861046352970415,
89887082271972711691330530416922232076920438678974035402284466208659675132221824669371288452134115864365195357706552197402078761344398647295389972513149940287562218612604258746508217720092955339761654578289349317379478444101521503149048307724699898760366290999018118454491509454775358319931955288154855458823,
94852135982952370647808879280732944392167456547060717583994325492650570379466109754759519250774272056470762189328534982571228176650106317614792988756450283449103094568637496928259937640807206542849955162480451986316256021254434655503655732857026402962702786979731776195837803986417912012452761495153521038011,
124472769947483183919111264374883787113324523236670845926122264714598538897507413182891426848515634132061545095068210948206807155751903479773485755561452658658218272474246280503476817413473760045667590647937649453022557096261823694410498218344400041801088647966415752940941333477072527750532402609014137272320,
111415084250249262045486026780184958063563031613241663656052320729281746152896186202557160022901259067248241586257161689615388470771518709679336571192454730609264915457512161119820330587719509301852033690105004996617336143989540629102173128678375706382684235805289339082832628708361041682599173117424954816686,
113018725980340208713710532953748534929246856210483287109456319413731078768784866595059136654950593425707468013656127506760341437849446371472363005368204797549404023750883925382532787364187344480825093860820574121758664344680988658844913628363784193668009908449190791540353646734896873270957509884332281650316,
103798306454628992162719673496090155696611268820325014362736815742437162307434610730217719487651902256236396738000467132521428127158931860074546996204756304080121098675664466792328431875950335324908079714879710565803451103516621511760857325330691745860643907416618847753164590752643225491634604435707456631568,
109565958639357857959350104443127771928752324325059296886594358995690242862782921389518871200354593835551701307784547984991657715652619555040992205959211963626971369387622857623917537174052841116463339081714020423471816695332785974489017785556200263877107321088785403342798593962771305570468485594535716059176,
140754597642953577078860055158772166588931057729749978571319665821622615078429439633896494248517891447220028812130631727757717301574464815623884067434561907099912417782886409622654912096506805678018860535051300071687467484574876177090689510514237075688225148034799205407236373853242556746310942086658556892285,
112518865031587301886538671483588326487435549504390973137878784757536274476278213681637868592251331398553798925353562343609283757899805567292805944325852152531920575915122107116206035527534255986915662859800917668259141012932125424184685660958261058105208426039440441851640518054480367866045993195530485319898,
108553298432208400969767936182507945093081417803198805176205898539991591834579851251266957339962072697574410211245647985956299687513115711837962862716342246019988653065214540827557210725607619179995750145471951680271814249943308085559810979664025848771591627272819438663946414236943709481011124860612816229557,
140454707676768082174446599214789084760548245534547520215199038417238050200940208260912342333589385320526847845604312901290959839356038478696120799021023113128427872431007708499384485696324668456247544329272632877896540733672390572301726941075239256098205224148801171777070561263171750444790681635039296183038,
108377699643528764004642903712694235396419609127353942766745151780056160505610700589438385671637851665006570819472646312263471038777626185431553261341560503329849647587113962793403904172606890163222343313552352497966422401149061169527749171534515874218747532609877382663899082079003278880265388824040687837293,
169906980741837878371583610272015808076431780441175908650621037994978533194019301079718676192363605398320197646031076976536089110603404559657612441446316832669060435239667352155070840417019015456021909563492485278899881149999484015768853872308279779497990157662906596350458270957264075756272805300804990606047,
120671099338259140101906248187574865841250558744041775365165121991067897563940717644163847040761923836932409202349282077788179952945585384943318980794115001799935742667641078541685721217352874576558236310245903471225688806654675608491927963995658913901667078126840312171428356715309252755439437927852111731276,
128999511323479403835180639380997149294156187792645041541429911637785589255130322595127570242653320354117792920343193558058767285128797950346072396338385400686300651492984202514569707733038838599391126755786156871441940112334680749507635612462319975496051341268872258698715320511663863719587320054956430853047,
106533928924604420758693205978364676819134225070857932201069815010335409007325615007276133437543087695354075027311470716534621109079085423350818265972499649936933146867505103045401192089835814657131812339126564671382124529291114613350467495722758072510657164342592492605159116093131844846001331221461953296778,
103947158920343375671086857183265231385617165953619135490274197842292224514145040502297170761393064649699280617191025982694031504432696094768739968047300848033143220540732557494666867493974509136259774162470506375071948111777275863349741151760327394256384808314569415375602007320600642298603751277889754561103,
108583664484253677631355935322120178806865391274193499104319419485933157989996164178886758528289441785733435981407179649202856678815827767159406156521854782075719288205372328504623887399872017572087379153977184823714991964099774876068925275815413210904185968707317965246044965226541140443027151809755849857917,
108774346345138480767196384717956818319750370232151087385680584794862534279281023264757168943826347210678992962838962961580994507060232327760548054880103590892199010809097797801465525325409452156750966196576837806480099177489225264832069415745225102603937433849837189531557485691163713864380878225465673069224,
115825437571784802923339776838147829735669153986969051662353843805669461693277718974554927048309331358878652719877440596800583732797708795646606114976051217352390443172537940679443337856953113302499760605328391121128701245795680701443285799870287007014970860414760301454754327019538651716315104152639369466540,
126899887478537200538202107668029992614102269957890840566168978293465750617320992177755975171554044072375507571950451519342792665805606186703015445059080857470906799006104417529665272730005473248913128424916827718299779315935661208678818761470518964046944520360993580627643294278128650020297220428205432923935,
108453240979044699503542387998102377436006558867389277195213288359846038746094387932374127172593691457260046975744056918420538083404615988781790572611492824000323993607666768804066415894773252662437525647204831292228491031052814737579843670966378220345342187261193427387319973634012101728049222525342648895314,
124434453157304959496730479909407406111543578407589232610236309203948468493545905457923664434941498360121940916157303925007892446422644660878327272558343477458502134865348301757451439276093632551755722026363082083679830687038531362269500812542856235905956291490860594709311738575144447244470896262368444893350,
108678279311712879228747235452434185193514358365706734795659126903276352054908669536816790677987084684586214518124521891383137875350888380326376926797614889304298895384736976300515089655989867391282601733656775964656718357294121908600358021408147402970421458170940026972913982448791503488921039376823428171776,
126112194656188933807041883978800506477957415015801547709737162064140867352445116496473961379967422165306884350192501226376556252717582941064921838304110755430951017096051454567663411850131815628119099138535293784767007339007821949020768683661903083988585528842762525560782094222016056581913580462018856865792,
106183035149175012406138490091945838388166832052561762929681797049827354891956502079866530433871445967908395378200485520994023896894978987867024283391963506094252633627061250548837857815157695779118011033014467252857679782417488728680172639162029321173309539075858054852142695449891211027878176260951022799278,
126268631602676496957678007943114081477961143557422207684129764899828629982911438713966683019290653029922467837130029964581642538020700636036929575831570360807198414739016137815614303534879785825342018346420222743748988252881183982223309157046910130085487947721154171891022871579004518902518153397485311863511,
102335377057824739157236496377473463378250936136180342438025709631861106958780180144938871872268457236245986343562393268818891691118210313055908789997797891871781885470659605509864129187552474662073786778289394217339714907523587512703139519226725278765564986585766830157735981818552860972242449750846999131259,
126364539089735300142649223402342563375407761542139144590717351028468073684928149872605085396470716003485067827223012380743647887135090690677549579951419073919890686709317149920397344678276545195417839101712324759577487459174612266643529360827636167933264275908286261654533430829799570808040715950045771915893,
147430830407866179611262241492629106526434735202827064176564560154135127500485102171081696115857072727417912674634581621533260937891600948012261256850103810537350470208621686631907441247900355369246915558943421361824711855762207368280092624645420468435669672873784006305950606623591945304541480494896436640119,
115730457751303424215340754435933398134665741796701668025370045277393399061404695263236816401583858234677786631546469801918734308757378513312144453607805043755951120970813819274342695004080862655172712564215841927429155942241260805153482807651129906965271305856157529852766996342250970885421405286709074110811,
115572145077658901491966202258096835578550203539973643992771452386820254871060790938559438162764179295656934049026759692395959075997996082457221105506234853264440465147778986384220837964113585965618668112384985818060268735989636492081604233169546008466448243097111369585251662510483578354561786896712994004819,
104077739993993613273852190528661377845558758955033073893094954195176429504956362165144346854921700743921674764724912300792024120914657351545911650063136848086280740509171544139602438188976745756482421695652347765931763642127976216970892527135142621755282243108697510615511403579534455802381805963863932402285,
124749384039931220411079394285546308979290972747848630545838275166341253329008537162221586088712489735634793852832671119490010473863840459261757647473059710744641713572712886458941638724259748541905837642697455832062103585075960528359811113781900218707527993996194918118491168616293702045608399413770083258368,
124749395004455817486538189303104818627746928443425622337976904956274101666749557589450702715374836582021341772648324554720486248265949611973288961588985689400634452462395741449428864756722584766980669061873817625024046955215647912919713692534548325984328362532412786146006644739512681754304884499577766739971,
108453240976444039120471627191815117864016657378120468404131700300775899185230515762493684564618064123277425798978966899491758644835951801187862189416367491610524503099363649353776113923031259535220986405425499914725097317080811319863469765698122860456119053010387479957195539724435750242176847027240394095112,
103886515827612020049737447031669791499426643177332015492985269551111172609521266337581507944617624192576440862081480533329701932370982974931065724299639160076774770141761919361444984293402970398196412820084447660951113671246496381347062449999881914094460353356648476627376230392499447259182330014131242748070,
103727884232947944121122781226849620994836376641699903712516351954574115182352909664214569343358563525974799313398476106481068304719758016031951301674473580937209595984564188144749649224461041795611516598455302634294452397192369675828403627919284420970428045135355831911945303015105661577525426669246691293428,
115961649126594119585519615310024368933558571538065301547313875608333181922519930955074162545103926803885753407922502094613163463042788490790516159869335316230727726608804729380450221351111293205232736350791123742380019312158530451557745778015170991904908528564596370149114547792385875931282240726606912544773,
91970927322368492515929143640289487824121000972016539464272288731208494344769272005582557230801103146834893624329133559290987005906405635292302465708019420842715306756662397010522203007993866052134019481248958287485232957815258359858581060247654760267571092478970337187445735255698900153458203068804526905171,
101515680586349451297173850954731218469033194189341026915588335320003875136972361957262212237866503239656973118782522337489747008622293704453410120712412879889762166444754355613302282943606949969345103464073692703479788956487363472534822586166822376550711723910139481276787285140034399158765261086331959888971,
129667589374913756534973116408441796181534253494684153297375682884812530501499939084200544770122629017700023895093901966702861690042672649531222273034633090371290687366639639610841108727902649965610297262573618535314002630631440910170333616299116024407595754642414627035334676341630936875674203943398114617556,
127541611305589882652577003791934062229049926193157966306063674901892112681270844074786142035661577370988529089454181720179698731417380933420224591445924433976254000841557550325565271438997706183602609292522059107074015104822301789710612375180808812508173613501183614845427575164766070014310606973998638826374,
92486483974977154974729905727167481584633521800997049446539844783041361977572208431321591721522203898051415159195314690131262898644543355135594385238187413380088563161307405834508808587935640972569038280694587602624647369876457673101949963137274306080108155573494078446111193635923836762496891897763485844033,
90032815288560788107821411843614092378052465455579643467217345727480505132907884297166864315501742967460378968318819607346696549190512757025579406090645080078566159067482474485541429857062560309514670201078011205506867941686450937118283542802898195521186766485016706853823033029814790658805086686894136908002,
101617550187180651119273500813885913694069273454459910949914537016764457522182708311109209348132291651176083957374220036043160010500975204737606838676566128157348257520923486251486314028472130118261297930758430569734242450377832914910909899687883379202807712114103564039751678095426075244244654175755801061810,
89923702549530098582130935786629409014970345511681056601558241722577426573520476318003015017283758691945557310459096213185053099759805156982886678450548756810144727114040185493444058271138311964271740619482084373256758623013567996317670256264179096064431260941641927224331998725155782146906351322067513141928,
89885908462199962136974108560544937567384564830579042409389646469604735752075609053952178551833438366409701823621617803345245482572132070603354662252261655771481562413336391632923325651616916492322766823681911081020959213351495685322722037727194407183027747707645469096824788210434507161426621460960830867480,
128243658239951689544270210675030259638730082311092061780662521901687193489364842140732555601224396407105537268908004130692608367970707171096504078187532550785138928180167010594723726127701322889761120449384864177407196505008462187912953801398979647206284880315053988187244637895887214023422372083020392460523,
113084088052355286937935368838622276875864770956504851879247489570405972737271519711908243900176345189799001548588199698303347880845498882926342626457795314597126355744620153427337279122813736196591538228256753987990713319227320088517048885623356633810383731004203716155936472388652345249146251554842813829177,
152524826359372954463147578545437245612064631065331084217182477762504809972331511487914063728585419653029227422646513267192364755252863588165216005337376559315779664973247581655904589965866034205365271243928439037940698600045120897239211944967445157010558287152883159663447926551050550865663384262831865095354,
112271566338955822299233079093961156454350102514203810784681857579116678950921393108853711239977221430294262726978358023621004429662553173650335446093290101640915837647591085855900103671607195438823129728728768601285488286992882249427661785078547968669535492876222852466954385930044052599129396956958498273777,
112669974686979051189229691738963897960293137369752476047606724880003124181099762547647216896292531714441757699602514633614640669181644222251406196784782711947798153639350624746894310475194572690959457003563750771051222587893012358380063614289813410289503538517606222545291226210420148113142193483358321775793,
112080255961493617892853628938241512730263396081962302916892719869925192111309072544011633692324359184130715558472306097793664132373428061968669680537097609499020027098577628662850653776861730418843441415292202155194260896493986040198688061077467875326065707436726412657158747987355605036897136656257517651124,
94590265254068946235969461912418028289547030835177119481714241807084145956160950516956770291511595531388238093693922305786127865727642175050978962479963214396885076839966773651334084352197450839509181405902313691314587899436589601260045365691818483573890644040750362211379711327616708509036381957078460794290,
90916566127851926496126200363967369121101909137952708147720566568899681981931259994360293408506909332563676456882042441970534530194271744445935671599224966819141109061973938242183554632473068252123317752116367074793830666459975760021847331977207542904921670899568221176655651044252024358553641350491901397219,
128726586591578662632105021920875823452489251928221512719916284246514001830472397830102054347365193603334459243186983963271945289718403851499570963084830668933251150181726506271459024170418594000238307719597040551182990920243666030949985274961012913821891748322553755684920891851953388876401011276165385011467,
151861872954983232097803805767442389397006894080460133316619012156183473538042600749301640962000204630243899337461982269471535072899506892917121949192452068854122301290684354108451213881296788847895817145981391541044413073208591731056288196649674265892430528456689892061160791643985042108915101756764710766647,
129140154959367041145113361266015810526938713075676127085631548540270992285147938920077208018693326121449733273677199159841369925119110170607776290680556516117030515369898262388786399902747121687254426593125481325132400767570548863195162529263195749788957391730368035569263040340776914624340734456632208216066,
141325504126407857089315153086194437840641528127158536703941027084329233011084809886446138255267092741492760174173404143346962080261594557718413936223067754251553371515703583887143966266302535674632703954513757339528708426840975169092156970689929168210425381116327667249435222051373245418857776168663132123977,
103672573480771016268097264887560789510494134131119558768430426789006579115054431988091886188746284794164474241854464784790508029255298343649884936668921734701468868837492931478937517712649356546958882231820066031657558960985377173794825543927647812199510414387541531918769439946482278171648873958520798331367,
104078956097964953293331656248018409238278295024580053339257208234799804780032471444850955191119335335357728531459109667668088037541031266458535722913145400851711394299234253482202547928492756295297002399185224447727774487555602106564924561305831150870810142363778869101462144441549909979460131429955231809593,
106098982956483369045840750421663182238299366537400999346042761235332887825348652123543530055042846422047739794495921542949670563205821034002584230603298324633116844353497143429357481921634125417422156557912975025602802431405639209629853236917115860992910155518810864543740656939038764932797463109299690666845,
89892673291557967663900108914380615804607377166121311287180014750609896080952179003155701690814190449380099477971967178524319682605538871607319616181470741676542952344840624897656237984553520475328841296947959272358135342654597687762551329217609420927929734040533689588074635135657729724338798740758043179384,
111572600379054240169881818376843321507780296299974344394963839170518049544632544283048153339176000900083721158813935931173363499090667065201436671698864214795761765266421790335366711810847054736126513670238954664608090272343642676532773732793907478588615648151891760505285589613628621613628518454866288136887,
103729001847374081237205300426893688676429887940658537319834520409501062454432789115036191259521716038076049247393567022833539739083542688740149870853989699911609980006231124891495980435632432618704904558367411295414987505729223605706160112867347563988356035029150348637386602769866862359313465301763342099340,
131067427434144316704776018668674876581842682690364512555496064657654127308312711163638778380603040048370250547416577701257398101428078720057058132644766849539683308902715062473914827674635484182829508710975855677763796980607952501892463220096654302256594719801809051736517254699330148369854205964519708797830,
129742835995245945142699872747652987898543944477224780377676245916748490060126794570686619573661400676423040053342079575416986525027025696225172827183760986795095950041852110556254191815085339410341780262048833589040813204637644355348596024515081696659120731260594232840897323773219538654194171408687449344698,
89908175269749122297205801431095680231737130121636632837080316310602477530885086732469273252831678918119310853369405449488512477667845547332949600628750527583686047795981739235317610378944931026957065653854125432544735052261612360911156032378814998297284111227411651509337563744186991500176638708038074267708,
1484326245524924369447402478294900353508292382453441402180187763638989758161190367171835040666925218734784620371188653445619301189603443974068390144129189315691124956195059506404084853726571738237613321989158735265393618330516]

def c_P : List Nat := c_P_0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (5431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 4 4 fn rows (by decide) unsat

def target (x : Fin 7 → Bool) : Bool :=
  (22706260632414189375529673583567909687 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 9]⟩,
    ⟨.or, [1, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [13]⟩], 14⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma witnessCorrect : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

lemma upper : HasCircuitSize 7 target 8 := by
  refine ⟨witness, ?_, by decide, witnessCorrect⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

-- Exchanging the inputs at positions three and four puts the induced path first.
def order : Fin 7 → Fin 7 := ![0, 1, 2, 4, 3, 5, 6]

def f7 (x : Fin 7 → Bool) : Bool := target (x ∘ order)
def f6 (x : Fin 6 → Bool) : Bool := f7 (Fin.snoc x false)
def f5 (x : Fin 5 → Bool) : Bool := f6 (Fin.snoc x false)
def f4 (x : Fin 4 → Bool) : Bool := f5 (Fin.snoc x false)

set_option maxRecDepth 8000 in
lemma core_eq : ∀ x : Fin 4 → Bool, f4 x = fn x := by decide +kernel

lemma floor (t : ℕ) (h : HasCircuitSize 7 target t) : 8 ≤ t := by
  obtain ⟨C, legal, size, computes⟩ := h
  let D := relabel 7 7 order C
  have legalD : ∀ g ∈ D.gates, Restrict.Ok g := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    have hg' := legal g' hg'
    exact ⟨hg'.1, by simpa [relGate] using hg'.2⟩
  have computesD : ∀ x : Fin 7 → Bool, Circuit.eval ⟨D.gates, D.output⟩ (List.ofFn x) = f7 x := by
    intro x
    change _ = target (x ∘ order)
    rw [← computes (x ∘ order)]
    exact (rel_fold 7 7 order C.gates _ _ (rel_init 7 7 order x)).2.2 C.output
  have dep7 : ∃ y : Fin 6 → Bool, f7 (Fin.snoc y false) ≠ f7 (Fin.snoc y true) :=
    ⟨fun i => (1 : ℕ).testBit i.val, by decide +kernel⟩
  have varies7 : ∃ y z : Fin 6 → Bool, f6 y ≠ f6 z :=
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  obtain ⟨gs6, o6, legal6, size6, computes6⟩ :=
    Restrict.restrict_last 6 D.gates D.output f7 false legalD computesD dep7 varies7
  have dep6 : ∃ y : Fin 5 → Bool, f6 (Fin.snoc y false) ≠ f6 (Fin.snoc y true) :=
    ⟨fun i => (1 : ℕ).testBit i.val, by decide +kernel⟩
  have varies6 : ∃ y z : Fin 5 → Bool, f5 y ≠ f5 z :=
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  obtain ⟨gs5, o5, legal5, size5, computes5⟩ :=
    Restrict.restrict_last 5 gs6 o6 f6 false legal6 computes6 dep6 varies6
  have dep5 : ∃ y : Fin 4 → Bool, f5 (Fin.snoc y false) ≠ f5 (Fin.snoc y true) :=
    ⟨fun i => (2 : ℕ).testBit i.val, by decide +kernel⟩
  have varies5 : ∃ y z : Fin 4 → Bool, f4 y ≠ f4 z :=
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  obtain ⟨gs4, o4, legal4, size4, computes4⟩ :=
    Restrict.restrict_last 4 gs5 o5 f5 false legal5 computes5 dep5 varies5
  have fit : HasCircuitSize 4 fn gs4.length :=
    ⟨⟨gs4, o4⟩, legal4, le_rfl, fun x => (computes4 x).trans (core_eq x)⟩
  have coreBound := lower _ fit
  have same : D.gates.length = C.size := by simp [D, relabel, Circuit.size]
  omega

end PEqualNP.Outside.V_meta_94152__k8

theorem PEqualNP.Outside.V_meta_94152__k8 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414189375529673583567909687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414189375529673583567909687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94152__k8.upper, PEqualNP.Outside.V_meta_94152__k8.floor⟩
