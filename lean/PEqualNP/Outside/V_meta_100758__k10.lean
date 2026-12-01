import PEqualNP.Library.LRAT.LinkN2
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100758__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def target (x : Fin 7 → Bool) : Bool :=
  (340282366920933627777011881049191350272 : ℕ).testBit (tableIndex x)

private def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [8, 3]⟩,
    ⟨.and, [6, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 11]⟩,
    ⟨.and, [1, 2]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [5, 14]⟩,
    ⟨.or, [12, 15]⟩], 16⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem witnessEval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

private theorem upper : HasCircuitSize 7 target 10 := by
  refine ⟨witness, ?_, by decide, witnessEval⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

-- Size-preserving relabeling and gate elimination adapted from L-meta-927 by sanchan,
-- as carried in lean/PEqualNP/Outside/L_meta_10500.lean at 2889c76f7b063949410f2a149bff43970c879a0a.
-- Only the transitive helper declarations needed here are carried over. Apache-2.0.

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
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
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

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

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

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

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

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

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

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
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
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

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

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

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

-- LRAT certificate for the four-variable restriction, using the pinned genrow tool.
def fn (x : Fin 4 → Bool) : Bool := ((x 0 && x 1) && x 2) || (x 3 && ((x 0 || x 1) || x 2))

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 5 (rowFun 4 fn) rows

def c_Kw_0 : List Nat := [
11235582092889475115225492922237381215393443273086184915005425086880785525417475017268862860132334518813753810264913284314643593921170688612323692834322045445192285071000325965524658218454823905006459272070982908509136889117550691902545728337632951347181493873371906609509154956613383787788595234359134396417,
11235674532911669867644534910898405579483471648093639285949911682191066231697172879418772874458642324265555949081472756472909300779605556167558505640407934804844216447153474760321703476989958953471439490595845777738956625857171745125825255963113726123888455753666001647352320539223775853377068297791404507136,
11754020848128334777852705375026509016381408435931732722718166358240283945966155152148097740379036770836023586374847372688086163525207754268466160381987476932766424696408065937826725408919483679709600189304771344450617680337106343207616928045844657151417980056868063796513998468572100849387111395922653741195,
11235743488873431854823375298954419248380348052936044325043795099167175760763146523219106458089889854029714401215860499949202606231818335827100846486638089262425371360430879284197092248303692346206624838400078711315596135709542522401806650442240326328715065488842969491215767951667039665141997080164629737662,
12055957258223311306597209799677803282648456385831353172225629878339844514031311368686306672912547517718908650106792785669123902187869586531265851231256135605694808015268708756022502026026845407323567442219921800844994750768225553915547264387795831709080805881518097965367816950566474941539657345627911618560,
11235582092889474423308157442443418526818556032671395204539001816820609992897316181475627637590398617161550824483352700120273308644545475507276950763829799086149998167252817009121666731366778483053116377156808892597422172870340402713469329362060103727263443775735210362742661597990967610625646352421254857004,
11235582092889474424245801237470116366875779817274217307300999015431040718102075073112721509993766078089793008024016577732017459242368720043128871658531018457189927337273959243182179712986180364481053937462797117197354506230217562025602394709264974483932787214007498536205823776907449347240892883452538388828,
11235582092889474423308157442431404585112578303430928835513274938048313552754735441093210874823062802177952822661063394972573664183023927042216529580441920121482462477467116698303155129982081217956326140393457234215314670364737959328441194816610699589328047741838196082681405901975021360545181814134954524672,
11235900944381171028585820870431293081799543964327157132060078280687420155831249135752351955086837558265175192387165101502599811152236456925185003462319015106450990174226629506409248252158424396417454679342942686655703490908702281291917505219278730064850880330570511241073969474781094088656840022387374923776,
11235928993801056015680658388858431768706690115904052500639519541396239870722946367919980955561644377671886411926075604023804970151778619733106891351180240404846085571347313774695652223967782428676839749891468364735330333720353803366629162563097026131961258145640730010522076596523193140068186976875662135296,
12780302477398603430590702733705436579727617007633060508790457085727483366279949748955746453530563997368194600055242110645881850230158412329739705858900167869392451333380479726291032432127211611875599030244907149346500125787765758702514479707384569108454997919804674282973922005996700862714435124628996227591,
12944509842015240635164264696882555703864456666174299733221358100421365710857317248006973652358993221803955487563853664736423842873723469069268459846718677384336930368099049573490895135808452083420375752194528186262653673663033275475327646114700042240540896541075183819557600133676764304870098802494578835456,
11235582201642979018222992315371476503965392330868459830250087211780601746063791678684654351844901939929258468886345500162155754946562201875677671710872510155580067094502668453283737514504260823646924473067666856189239507229806451380484066722562276185538411135631887342120070952172106865900878637652590919680,
13211068384228016662334697090329964511502826599118164201023126900295691706029749408816605700101277224416972382430422077082015884617050938033858307485384114066112215421130987712551289771331893167875210075257040785886942868391826882505350065032475523882246534051388801893349257940133617586768820815390362829466,
13292878618717012658638126775617178945618191477424032279230435432945442480838766973069079672441619990228369747542066339556416054271818713282349764519451615091613200627340758823739932659475372460866837629999157799865833017574212700095986480238656368172569045738615181579184564727321635687321962279011667149521,
13392154689019205185828010584423535762537110259961830891079607375411229117078939469613452822042898594476243211080631086972842368337118865327473058272488692287433542797934254012528255471197348666957133796646174276605674610109422916346517391669493983938868023296522976081457454216439075388728088976554933092352,
13455260522507035755366906921367627563702259819790272513448971339226030751272694447496347467886312135308682458917466285450773894658569631456137665266385869917749722161251908475445551408509554225858102360658711108719994488839246839149044804936888598993413386415538854431529813354262113891348304796329981330195,
11235582235004968620835549430949385433891652626721992138534025900424677373399364742998781625292921034283314677364399246652626159702569889061702309995565227056977386222474599764789097351384164583989023941132626964563916841018678598561078263431861141544084560211563746661552246717183385102686378042765935293226,
11235582242854848526962552399648810623772163257983160133996459241275983053518904998476423594782111052526645395229928249880137603519456650923560882627231194538194675237199171910194655977721054651212168567452425633127012133172216665552932039801375696893812434951468037413871520022761573077109882340698056187904,
11235582253975502147666564327599683502735711440994338418773009022022572894170453541168435662869147269390613390919102324977521484393501601861278097303976893450712631314533583129914528987239880763671770086876807569203443679465737565441397622098035905014302346422913105092982374364657835024970123354535624274838,
14086318857385427852688862297240988474024872482401229843314251764210657339120522077424878204833912637316489775563827188753868267368648167696632342826322925976737958321168978201480105910435005581790188543980907353004442889993126971665891174152159513424947423838034311509297368121015399228479992871677524443136,
11235582092889474423308794652411326512382438089760824543181678156665100709677624553440661983793020519945168733559487813729736456961235925181715567571447468813790468276748998135611518059468418584518881124549604849847849881504729371563804712928759611537082293058790547129978831025649184140523307269146498105344,
14412822952433826207302485781844191578985771337106314170982963971968662171003218242223370120896288949541501063468539215962313249602476603210942153336371698554219464092491672909613902108327657791275324995449246575223898083043970831867101108023363579760083475327179530123770170566057291366301167442465520615424,
11236389939518734787808817989679395452642854804153360816669672981078007063370743151948924716199986178964097528709468913175688519282368590712910462372134235431321775579314534666077457140933404275197199288561399970575535398800564952508842319470788725137681704270288307252836385567814527136414416305852904375431,
11235582296332155384495996143525177668046651180305083043704004889054675334895821244070450672549880886385924489561779278421793132734697885236286315346802961099046191305639437304361124780744275136227727366340171911731102235778294812887707651116923481502854770891122973548886272894625337782118661843021358694400,
11235582092889486829092893954630244629441333357631317588290097026262014834034457085658887172266491796563313545417715819529747293847183023343250992017645470467324466053789165882057382375540820587807123672293962235300305184156496537119940284161968534212518307260858431379577662864869475530689743909940726976512,
14787847639053027045405993771845481709306719632064880542967458067398838483724321931299650311220340932276765848389592004688610071819320717053947416486442047663850001553137334747167385654591927662542473441649670341848058943023134416827251346096414498943166252786336588439796113446754462249389773364115181404160,
14978031721941819303564073856954036754188843491079479548020090885572040097356117649437751531337254344057011422337257871397927809334098301308404705424777321422313578350471565634890084243390172937236348199948703467737961778910386423668083819565813984422914328431109533878581049884856529773063125705537526764816,
15131680475928991709250962184148167210039200155254585509347849863271295482756532610046907095920931513106063153682724300050307823225785641940222280858845701035067543392118377677374966388822623866067360277436965351996878787881314091483540253796607318567969978171458187408629560707602471561338332992774178432341,
11235582092948445933645510201418803442053475649301215546942673796841068595226720020964405870077576699911650172461640075647276651918201085806368418590047335467678607946138221771902661786965308602507900038017172335117258600211328338083007310294969932807277349482581386376161639680720321616785132052919298819469,
11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360551268414182816786001390260021164709670297036307720140412804079341945002991311138573932968901804729194431806872744247710950348720926555163112009936479796469558605721739614840946688,
15363890700619574305417570593206809313171858203921876858565864849401707171144500646366051507948719762332058881879701595491580144876208732220390041734895076995269094903303731569360146167970470113953846021352806517947163984001863132842123299139896182630919353018224352922129730456879364835208922247037458579456,
11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360550901038905802964414967132773615223942277917474486146974511573358858493432190022527505104259335557949366120880849438839258132460912406603068636691065689300171622779865688677810176,
11235582092889474423308157658412591122299633625316437927977151778942938672198593893950385881954170148930021280494506370807138115654328677854850132479943542281230965490225963316147464644362631616645236036446632812932639500544666702505808333391899676918207485029214299467284807369428744947694667290470044925952,
11235582092889474426963542043579703523845093954850112874705158290776876632205523965893572881265307420853878736022859755502310083099307667899243595606354302161789095389053989119399754044089790675410618166528135841521438162397565216747130515585268301736055134688317986252718985488828135859372261552729807077376,
11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360550901038905802964414967132773610493339054092829768889745336165791129425578890173604868786661862339243219959935548472893866213406669000654063919896805258330623316761853213190127616,
11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360550901038905802964414967132773610493339054092829768888725077880882465817684505312860552384417646403930092119569408801702322709406917786643639996702871154982269052209770601514008576,
11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360550901038905802964414967132773610493339054092829768888725077880882465817684505312860552384417646403930092119569408801702322709406917786643639996702871154982269052209770601514008576,
11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360550901038905802964414967132773610493339054092829768888725077880882465817684505312860552384417646403930092119569408801702322709406917786643639996702871154982269052209770601514008576,
11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360550901038905802964414967132773610493339054092829768888725077880882465817684505312860552384417646403930092119569408801702322709406917786643639996702871154982269052209770601514008576,
26046931378436930758124421057504913270096712196546516251547882077203270460225125279380594534654508948214569963255598595491753131461403769845169359579417304867559209294976619368996399554343023534097519594280807038990979484521392426918608896]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 12 c_Kw

def c_P_0 : List Nat := [
11236381289805541473013683687456788265350561070282810085876684997364564775711503052841971692050488921788508013985890136038776031868464630424458433064715871426133826265751029595400877340535395095392221790252861244868453510344924643782825058224675184063856798963962005273987860326383377066833061462778341717511,
15470870073529675124152707847953557195264315330294999288524615359998469199738705430647063493720502960715128397762650089210863726347710924020208870856481348019484237088791472130916189793815597076985411583276127562557082370369926790600278847167909103885140774629208265964219189107916355000929118465245539116552,
12764359767759171210873587944685038757464941562831085821182103170818394309969660689244083362323371905695375374084410555876951507302254087762786338962865744414121816025453896040271603723395334538487388011180732730048717638923678546816126131948844857609074159053471186946742336723068851595130942135127325562794,
14547500207442116172171637115625871176017416109962998646319833188100518457609132168268260318726121574428470095350940470194058870364917722913347406607641765604467544300721463243341547759744054924519768492891969887139818184875144392387513039489719639826756445939680364647701599884882899363683040590954730037997,
15164238517990956010611832466295934417513265238557479086856640265234622813579354360634730840881239489435855986327409259726448618002126083596234606023062212990374977777909307465246147716484834658482948718240908510354444949709957751526087835302153673040949122517499303580558113136545497051133893092584358540809,
12591198661620622509655417192758344738418911610656968598880372730988816214170876864740993328199763547176256553524442185793623612807975714981775340050751880424950076690607219962500575382926547707550335576497108178155994598699123303847936226134845365022087009897136561428494149709461064440260295508917487194668,
11392543433927010384951415576541226963348365909755213864338675124190236218732942655128438388231776787947299512484184043693416074511595683287325002193741941620882676793814430775064032053005298845894721762299767164065872123861439163474289763541828817275113851893113607640942716627691776782189970212669305561580,
12582593054959269498498022662340034046831758670996332353325994527228714524554854148219657861286177767968264107178544351713904638323826470313768835540192540305705583593394825858330510646023700386493896779520673126440723826349275251636941548877602344303977129335456807816687111103910230418874237297612824231942,
15288082569909594210413552694977852640002112037724362924643002024927333327687972316959797471104517465861356855441475543937934205973739409525162175536897036715767746351141546848822594830752369111294135967220059119088371790733587445965365168565027914764700393028989989741141303909789867972953606985888141594875,
14503606067117774256055074236603162863756734727372111266564618241314229684305557606344212320482129643668549324444724881172552721818186062337614994554468531743344436339561826310489137407913588028159838028001862967737068219613280116325442455617640578472684053709003740551227094354633816076034117521658230080949,
15591572086762508404356518670014390009965696382438487301969261043067896776225480300931754078812650290193977951467054245953771505088083370894369460304170252726765432987259247069344366010204983899597272877689278387777800987031216016942295881335755576965552768724338522959030843788987130585223261661795692791315,
11235585584906330688810525112045472595014396077915778869965924098628304099474179791575637113744889036502899604541787138305957067573315678099481397953626057234479673582534692104021915705535447318791552675749374809372452767023404008456046594244745647319840350040972073299886967506028356797711224315900673950347,
11935394450857507430155112938014620788714847038775688953674347332688948992788259822320344307529744375376948254764417841645437887601177063565710930456934773083945240010901060951642203708748329334054693757642525172430757896929423951638135064941271033412664178155838367129548921768922739103874218430207991297592,
15444271262740826739857631661355570255877894301347157690219984724108869332572559380021133993743538327583753659999233420265706031524415270279884870160561551045212253636136854976728654023814666809064575378605189522178006196852553760517011422629231512758574127420384124294600474981812971772454676686764605899251,
12495734069008608443505952920185258446143336795437940945125505369839837848510112454028201050850722849892781125840750113590250793036115988738503871483041479082883109578964827376688985300001259003191875255587374271365484311535909642970760027711545473687943802475400057888123816740291410446697090306412938162538,
13601202016637464246691002353954106450536316174257701405770831468915652270617596285624423747532305172898248209648554220814870958413080355532951511413988962190673796459125527277790046514085523609313275880960660572967776850247274787213165240048963675479326345230942665190185926066439859886007237071177823085195,
15175697381480554892131643356602287546892893903852555934859500180545120929556127132094260019119151009750193541849574219281145005856995509730029302334091691198175721379676667128257255462143230090990108815510936758511025915269846700978853329431169455485506036822646164706733348076792999873217426442584642725477,
11269012717073306430616189569425266492163640324594957825853518582195632460540708236719859520151416756898410131987526970242159239782055686130857744436321342756397811637758252237642500666892534575293700122129095929824200325464812414109719847837857601390600449978069004939833760182169501967433274132081353146810,
14799893220950760768015155044714583152891706823424837981008544634583901776776139091011992024306798636441535334929970498115171265737460410483447775884913895921724901592716797859655142353124561668084696264320872906568689160037094868484185549342019580884497061664680294309427457123329875636930807047532965426766,
11740969986637024532961867881367734636444879360254894332792354825627636448651269846856802623155275064480969667856501243209111188986065339782395196197204903894025684832675509820043599128697357849997726188477529459787277546208707174748758751363536936827139653147350090467236355509736686263427317876262117900550,
15485383041486483447410391108444561427406798531373878584036848703229584153196308137228947660934668100758917823882994812593037932188012204252028008438633267942887358625930480911779798342156224170451983096776477889177464832780686875174933285900505010711343651634810328279973529031228959147127847464127114888583,
11261355488780483360191424755992396699934801073284478474285270747590222661568216778492568826875738382820297426384453898956800370038038937957414883014378852823175819516674548260579760749529115283539504922519855413094614614550089202139792882960478282844791848621038411889738878548276143950363293711691191215273,
16182108115143063519162531992396001422592172735283754516173741614708340697737966408033414805754068797998833125317100516280384612459328409643885661810353597968558770160548216739925478519722159592095886388820704733441836151215068460468682092777139873978352747724754576159517069713879469283918714653500264740409,
14787924654595014584859006699297809509280249690157222308166801890978363437802874122315912409903086568820319545911705042567644169181260529100110666721647358461647282580065991257969076595162553646316966688037001531592967876366882988815514747904811197243809194812495806657108531925365126842587598193563291124878,
11235732864876245173741559541760226278591293990240039779670692437589001235797981618792632660175770758425498937669288147200843640772886679354870733577366762953963230050739337262065380336025206544526001842535006323958943670840508386547135683150841348766955056253367793951351601589075679566364401417232878756231,
15090132959270900271699885735114510028329081682963821986478551793277983431215240824161635356747339538171326252905489074227689341039182925004295887171310610423798012443173313803733284347701929163123384935608196012644893005658307660286174210618159030069047375528953165914573686110076056756617601303799222924812,
14572191115524241987557656009440486451192787277886006514319586133129639348841227589791503691988826249114736441204507740514026284400616913340109979514450808301455345971900596686269541781214627450228917545101886896222608587125981624973784057952108182067955106815161621549019460407696280388389074144471418131253,
13543167103558793621155943752656157956982191774578240678018524767718936060561080800709020119537598730183128278896195603853046404502559789518127660032971733037302856907513123957744138530219815754757253059163022496434895859257219686748230304851715614441938864283041947955848946057051380893798399370932318389787,
15304334908091048065386568497694795246015508904588285130846861618088750115768361125101611271093342101471688310129734943899173420053204044165367093295645676259282977907843335038638001897614044282211280400032134628524620935405413112787761939656690924547855447381361080592174499803312416821604638333556579787735,
12725303947046329106208018414819981866522009530576066358599123926647945676444990070743738185852848823491391823859427485482736700929292413714745040395921264445036984734402456120986106705326515846101123314299569590391526039411654952714519986927306083568529133952367592911481623467655466925362168605245643224231,
11993357041217358828153940952822327879219363202525222814180805861986294932035083685707245689936028180008870731256658203479539142602959022269599055059526668109981982513773781302959043620133757389838649948489887502866455182431802208318332806787937125192530973022075319048052614743726234039896555022714109317480,
12144431729857623908578626013942969124669966328656949079165795106724093636206383974440016232254658767276573001187898488676154608423548010931267571652072858483547492241915531988484436104090188277016599016357334268446151562597809286520387851609002632105945346778454976608138065994077088230073529365833278723082,
11667800082464546817039537679091130809321159476759344000257248455504345288076774197084399628286765813022690243686729017038180445961718293323145390385196109436795932263199444418200874099499000772319348621467668672599294084086778660371722260769725986164303104846304068385550225361817640897480247246510628298757,
12597128256903175720764816270203564631955689251989692087308019294788150403302127749015530535488707949995714544860137142492686932597041708029865836080135368310746301710980570895828741015238240291189177010173089056468516791702040601139977841914696109946065645279683485243767809011369881483791961380927495431551,
17610680608570795403294130733181068955987838406396103082558885554675021080357367570000259626508681884435843264450394034520225520159200983033621526578102795966349227420907109450631271913431505623511928087100367327322450852455092139416832156577746103246482740888804651948610895779356169190257329392187453899246,
14059148614376056590163561180528883644090775057359658576682323069135984721282264659945792166566690772383422146179344148512282567764775158407333379341570649955195027129192325387759090120861826764169715198282156970665644296574500166905060285250574596738887758899695853112961310586619531491178820231513379983694,
11398524398536360713510020559451934696336417423137729800493310522974043958856855898265851743931615161248010369464443839109768457992330901779095379814452993332657872956497555016096386469450618298565264901659884593695194254262572755870101305936274210224814871707462648556347740426928299501797165928232071164017,
17610935145824885975404801854871440391293859292354187648464762088707779062162856162662316180431471823865177963420521648845992052827427107875355335614790317115221918644012043788724704506701400411378732207160389229597066073596074840691121046751957582670718489646767124138417987130909338186878633914922292049566,
14948050020506451311723033532867486613893122202424183381974461473900995386668033342281128946632137410886496699152866051714231595377174052542234215614370230805740763133249579679326865439942023889654568038497621372326604650939028213496282648178438475263318230738861081526814981051292867591670641683874694422528,
11235585710159927523768068083627636582671104015087087042524294233242536010840012583280737331977402975833069293812576514168686643748170297665267072342918013640454505898732581866666094728167948156143873432060435522530576485400616020091490776562482855058820661197544012679623253192432505697205014726496797352324,
13477136711444642442399644176011922734100396530131186120819858787721460366183572490282401847999179203260552346502550600854160079050354083351276283841915768740236598180113530331186728603390637455952357426018036433330154569173163851647943944516101800923750973694013596194668255041347383001473976833549388931074,
12703593841481548992020110316290303887743208847536910664308388056771021012036590362660308920116107472460334067631326053077488049403191162456196675954749730571568211839437822579767102074873898961143642277333885173637145740690660446036205627812785486928546328640085220152747419015121713618106371314272200528584,
15010695993431386897575168553757111373692222050722244066139290779480299165974953022888545283569757818608458147336359095368492152551171107028070304982895479399552765402947982886308921779816109981297102081509856842270898390251316480729801852671426044427552290762051386917148428789058374500234144217299398738629,
11848319799628026741715399334014779518613631193722130118739356088363149456367305241584128156457011935839176777327323383209584588283153320263465771276069667334439901386136541760133735062055012708598750330644468222166869790780665006948024145326867630703593327296507003093067523445575761735088680607270426898561,
14303304050184726796901764547565702875835650485432452242473528816848862351748973293989634913418835858392662665899337915259111422283226404962246957936178777314414263148310466818378462892258230886921298626891538703708191067961469006013200004920362045669115203406311509655413372351270708949782760771091172062732,
11291541102339755372691784341621201138260696720729566629494188366772627908011242544832404868526315829758889298993460831468705430648734088085152485932719414290392771006623892038923228894399807797700990897378698995546227582006187162234345425510690396865866192600730498775653697246058257856207067229510896649655,
12752782785933963589180377791835988961163144189323350653379922718231906774378790881186198614330292566164670185592609098156037296241046464825574768167770749188262276250556074790371472642972257801504441117803023333174182480228294382007928159966037504579903500079173553208211796334826581965152871762485078466887,
12769989310098388003466758783190431348224675272610987191179283472384141185037653057041034226276092414065305704529514044805618007984191047045011478160337333916583059280686379874870550409949427618123704361037202465157806473659023434431715557993638269728805037931331139167421201655191776668392050174507071561737,
13619818137043235568654128300011363688635872970242476623120797642370339326707753878749039934272855617223122858177083798525283567570662509626607444082158175298961304422553729909020861128609787304539370759240133631369931888420145926431834719489234721040988112606376223420597774588673783686237149553656623166210,
15800622901498758387262047686551302752628114623635753330469738309106803028735879874350662853270708395643438155755747779622929884585525834569957589373646206143667418635422768732618750041275597699535599878794620796774578431739293765395203873060698598606255091836081680700169992878063767009760740476055532745472,
11255646780106185448864751319302504905921024058960179080575442855701920372625044434045130727567437017357846937306322588136070396852372759304380531931778316664854785585117791246407272304427585344192827570448629455599220486191785138464030143390647755953985631714177439907586928425243067717290379425349732701134,
11236270600837615986626595208713721698061662120533585870636087938787914623839407226848070003016474979566874796952922013484984845865439723363835852467031922029158414986051625231919287882456560718188460248719083078835594185119605286064076211421314032541912651168987788389210814107486788880894169171118657959178,
12712485355135185006644243787244688044261139024760742113580573473818304255051600990215928645505732126151869223262135959026713084817017447041374419242615792026283391090915117303615504494424025363348927361216897820501344235754118977118627072833949835452043975797103860806384395924179871580879940463057088795533,
14837803383142753379205603013372095619953374585473733420210623151091180295380702742688640385094437472724625631491153816216205545284528452295470342397481125038075806812502140636704785777039019683387153718582228851272096749475528435192287182021575822798656958811310046034882108640629837607531283617212367177374,
11694006538090458884148915300425004387131651485465373868162888963172959265823236820669227907749505536381119315366278389198970988157660471062976936986113648606226570380402864575422892895692347179683817424910411151008422576135616908538916557718223294108480105105797790108994592996239335335453269796270799876153,
14220775116714293985983793394403312022769966941422198749701478621319254404878138323504921287173074068405649475572121742206606211645551584374945839037934702776851584309228008347105901393267146052920522550681224502623179858894647648550144535251900455327815757357732516919930761555902313025178780566655589003815,
11266887712894844396709624015894730521587288612928781967552710206614928572731466224880825992122893538699407636644579782974804013527257281166518951574924636836370516702354250853381533898198730298674468683000801804250358939032522396750169730409208044251446699549173125602303995835354139364966697546970292298820,
13946850062885890457076967657884146308376040375089050808370064881628662050894930934749660033567358516578162342142148934809700786320942649230233281213864411503849478024043200511066768339811832673713453281762993832653898236147876408790742989716404221196193678762714592780241023365303080778600907972456852026056,
12358519966575589492440912229593460348127435139266192709945854773765588302153280131952547081181206659171276730633646962762440368208977828725614183383237611138174411782048430375104458355873744014728084567354708344350549833777126104878164583257010339461260504660304560906470290044553592484985334381327026622464,
12402400112620332055693069650073021380899083772961222889297215028391722348517372438677899732355352422156303088079925217627632948723364445077441105702162188539639367830876949085319883034767507146701980933607663098888467819171059247113741440705108417974075368175097077869428906488259037753866285438428620952101,
14407097862787025487556566254385837898966287229133315121671819278500986308542775615635089829686612627578070928774618457518419109104952149809279733636066362379370395597318958181140441475825176843030273234465840778390008965371524367088586745748422244402791840810353267921853123580602042310352676691348132967933,
14055746663980495236744924566211440820279075540814168067304633571957168338887169030565530175972503165048045648924992921143723143226557450777186753670549391548195938054880686122683637125870180653036068461910136369684422245343838607536532423059995971423022691688788529931931825355204947779496304064847146108111,
15920738851069477805250177010616989114836775745278383834780228393755023755372149487683162209045516877499595797467939542717533736357867203930515932091348177405019885147776758150772152220278111492866122467636525805243025500657790467821399474487693846375268952973715364336264549219045128923620707293225315406921,
16170817612648453529416046399808330729618216720751646772810947137005826574575129978617564687812383579569887229254185012818875417888592777072237431463014347932058716150712343814586767938200629233834991127615801735499327219946381715082979445836180800001544768066193903951424690719472408049837655659949467084120,
13027115284646297084046251211250765476102177429458113319624684820545845328064961186629365769265883518040815012902409533612865445068009621547428735446705756616128319945220097273443625643758870678684137090222077996738192402428055522739487833798336354661908902970962292169332355908559151668109173770132433899934,
15397615696113848582278735086942850830739339257697819515577335791129695558451273572815195903069840955324844849193169248279750626271085374571595646459664393569823057969894258763840502649097377588389484573016389808674653572087481259979209743593822742813561377624411648476093932254834106882010033167792651956698,
11405690281570832267330018748641839581404523466834091531325018329808600072919719495278923169609524904021803358334257698709059419092458972339880483385848070085338203946662380636014071678869643398552607623401111252700941668357948935132009405720846248404836486514986080377255770167251162920748112569945301438837,
15468924669327975562694927206829283578975408801821330434574321933908829968413598327149628325666912029067686151763149089659720549280537619394613733448830489851404997596851145506020806527856409396699895122939836350973350138154321867641951184846702819646780297808177896546437300562218220405099353781406755012988,
14354941508531278553045048530532455328410961157366888173888191513159428105795333432855315061277696393173941985251201890284584301297559630279798427106213000559860002993929575708971360569211825827075370601672631981192844920723287377271807176174889015061527806076527179554684161498218579224113446681451379640759,
13329454019777985534642710446356566526492134486537779318251985818260950015998865001192873594906973605687243058803818073209656217531149698335144836809086729785224409162969274634799762541110059106031613209116471880230903002758992605021145067083861433357495542841577629352161114220406379567454921807177439859307,
12726038091360429270811326624338973777169792745981165045819680935622144483793349886166735218770979527126369568149090471593176393335204696149246543956389365509957198233734442267555750038294377374063947786994012664277642167357625846718965015871223511843830708748758596497936275484773454867313241289292126068748,
14948050082659482700071489608380696825755222601981462740561705178381119849398132118159632842660601438785105120270181036967779992453245671601160921738733139974431024228431613774682374888179456585063945675868119884647532196791690446332001298505530935569734479879994275988627196276811661397492258490960794751334,
13027696523750967754878650095802688824068726861826773964786106550240385755284944140604718319584313213732239773373761238990364487866167084100767061648792034143200020561164193493172316693517729010319106448148417417606695665014026483636521324535872869843307051280433836201676270557954754161977507037778828063630,
14099593511306126610860658789536848427700718895834794841327041004902242448942809614321262951553429789142813642075432095854579214520058078975795217919731596241230073302378689108957114924869611371550041162585737293689303584507881245648397592631461143272170259501146236593013910324251035521042855449994333618999,
15687577935896271114995927036075378326530161676640202953884744560901205149757786626400768745630180917519976984606048381991576962947343283136206575602412436329548316217823380214615706496733934018447813518617540989103075503140470163928080722673845954286114940148166279073811177373580248426318658839714484757518,
11403517691483174050988013971245070531436586169723487676252763944727374577041786707344796653461391998566813776004714177393049949658896765182824861331098439131150313681015318281386246278456237197868598724159615631859551175705143536108841277143583772959451045613923983943281496568193817248602082894940074955085,
13170600066510013760354233279769081924234502870140555733726237883831925838811421305220149720999388882388501416970176617333634993906450275783780325544471438799110592082716548489979851841041834069329802608305614316213419810536419329520049187532787617392926677079907219306782652400112295644677854762269259420940,
12781101432823163596991278466591492709592126198699605506953618911952040682486918015035602421373256552911800383253018461497523404923989482515415600149701141471314222318315384860109586097897273615071572619753015539199096384691976537633946189149627004685012978447508228084598762942483259018857137967869571645820,
12752771348213831166592037142445769358251512195860572901079083038876092014969203650695615964947826076107294789335415217947548751192010856648457594805987361222960604037615940543011170661187461490542315127449994580767802050186182545159086484687664065733107118534857267281445852439924881865214308302406082065143,
11848319800609141921076293929181721349603815092101271380725279950055119115199909966192125738156485047119946570718347292501547547627544841089961779062656094883139921237939931892109720877727898663842485966690919028632671374114801937889785869423389430566539234725830223108904063448738697116702721549478945493417,
11260644262288509198644638002672291918920550873144002783671894318765468324585291760044800122816832175636222657230930673135442434780844828579417472365781565117743857273587010938995653132131001005278651930779462187164881321888731583521243173183765499643193958156282401395042508598914224253181884350909901120605,
16316504084068871751958089865987424276019898868396793790629031867877741776030919500824759720961279900455397381783087123388837474606523174291032932780465207519103757488917246589239119110903488641444759300271066034400733921008373257755506265635615209537130318346991207264039715198776921673688490026150913074896,
15392552676082952404597188960770373257611017126252190552618192129102772976242935755215423374878883798444438785787058051809933013446619177954724490054642040060468823112334664480077625162587501421244723143069702719970806336765135989362707906032598897170045260926701481870587805061120783564555450128900527632384,
16116302655007662131445569065404387933078077106227881819286494232576686602593715063975104386031566572000926488578333085220867119023118284260350324595924844230246487892597400535892935503353749200846679647967572455664088591766367549475346348762934761775710033904528260325602134614819760866271722181268883947520,
14536526423064562930104022295011470873813770519202902078527247836907019209079554957567954999620865816854502044777362787275183769306512184052220844681302304252323855313774179220303751716445413552717362420090360818977467001218910405891258292600808963257378237183658929163984542541873428880585145512700146472433,
15506529930934953264431385980115556744881896809873728510060289804359233453118209971321542565184570631148126999487069173093179773479008006182670678928452021943178695914035983162394622739092025845356344911474574913350811574365348303454084737107449257499651166848728926321631947256808895292597437593527014913226,
16349681348677134917611099149550985528915779663400964186636357445073192853055303448455149765391954984497022011288084585265280492146572191438998180959197231592326624900411039130400519459827283571804717287259135533195449890910473721948651266426191105157664204439986998571959403632837039892018938060231588799672,
15030866505439426881789880044441889408831150131525551935706851058396119282143977022410604196607338632434275351701616629242137052864647443848778039109756943904274674683918466980092014670589596790803360708017760608512421966080917614831914750724378516199964149672530341650270793933643521550247034080903366181085,
15533960433734146520097727709907664549608016092427290148273177292832836880353278756310631011533770519743909119761308572148118544902744362870157717402732584230861986273109801097579733752565807949818407814080142947621265515299075392383889621471177745828222965292309299602689868047821050327929550127011349845794,
11236168164647928094046157726768028940862603176945171492244129580416824930072277005891388024757820866746325966907262710472084511554792004459325495068625212590729711639586704584813082416176270862954139890375544336275043860507952183628214299464278048365860837773139252654855154823695030253046608614490782513537,
15633362920702565388080772197284331216002132494182038964410479632078731410817730348183375538748855751511619372612100773962702359805100347739759011932491016168341002329875198474887565851519232753192813973245683692171927188857951750763044491832479373504759527721832999484271705498815093102175970927706415789575,
14418714352716285997523209666833913876495820116050479618353617122771695426662801520115161752023483971960919105691035481207618409742658027643565864927760655199310741919038922376274170259223701602004468668797414668342641179263236689607618416931828819256745137699747303237068250677122023119559440507179190519059,
11255078895061477946090940424827811990865945193163829901464994830264623278833024015404085833067560462336415362946936536126641612152230428747228324049086500818199288288550566186962846735768329839875983055779631596170272541254787790652893736171259573962859189493010958081517992299402939497085195694507909658323,
17762214015789332045430374805521264449994182186073309566378997669779751916449808667733744325971118622543117068813153265367158535461103504910861455100334111000845828096104274598831160096348272571037796035896385249562594184154298986657213521464295512020092162567598291134237212068890917013447156031844772173640,
15735152284513319117488314447286835129612070337964214390289957995852876500012294944983660480256179537353391337191733054208407263142320079294477916580958730812781082500671404251685816750472464095586765190393316919846044866842520653322066211121079273685696990915204230485228070216460297134224505506428272506132,
15406229357435317058927327793725321257072602978808458433564552453735269636340340666505427300142151399240009630380474062447655838056753403709131140490912194015000811195217380767266699622204920650783164017811165656092258888525441566310668581915284875220150973193987694962087372777752819072263315242028655960506,
12741764328658377594404882679391922908451065361059802664533196110857394761299718565598498586931054120621736517306241295584610768938079319543306383374609048902431642197510645824517786401770917473851441479092184477905980830526540451699051651547647616537440112416801376357069298558101255597666034721951218267428,
11249519083516647269115263121775586287474862291170856185458236096228937843594783805462617311866079318471837304336875318348824744086997148886760267992027113248131977807004688364138151307158993243508103006296238382867171539169445025439844285694873352131183716778768229997437763820483237930659943054966864160443,
12150014236573831078956955166372059664687225914139744002323576490903273971433033554387948310728952285793551406598551083579486996546038751366059615005694975429862235537909807336969649181366166852931722085128445964451651295070074481888653245877413100876886914209863488569018165327594177115449127341445879445329,
12053014740555040308751185313735751588387208925948573249689226654368374742565088656406120449507902943624411828921611464945178827787022054374002462198976082877243670330802212372282956605884031339706594502644778382527115472811996157998928232104136146136241323640635368931920041093517179247405491293281961985681,
12756353633504022208205740288290963747367131522404229815313327901707270371252478470228430338470576880975764989142256399566977297242124384506800195843725617251213811340002943894429970093083595265903394581741929644456026696665849628505582682873070961449612005064628842978233283453389054869985480537332520223219,
12457372461100065487911141995757951645981661148315021035564133766501757542844285602405971502365253211432710492830080886360804110552844691395612193625885173231565628323956758069875890889883899852102408218661588294381269752346196397941737517644360696638051231147316833606084851191342538666686573712161454822998,
11768031495532822843520747213419386970421722683964735663918188190978702543632923919388214217908035070362764367910128038215967439752425569262154556393717036908151419281618584072253894489109091833140984029290427594555377234667446034441525363946529324408578843372779758840539130637935835353087595793594784429333,
12430078490399073962388426804870138763271189074166150497610621156040686640150122183576829880149025046961775013188685715929194224600607960302270237892770276228747859176838686626444454603563943693785482390312844965220392670636007864615770723808433619033087577788373596566778333501984151155654393694738323354037,
11255075152250014741087880819992325846483039386108904252199598434809744869952855998769651145975180325001597824456428411981139103656236806188713502401687097558605634226208270968097887049317987632337627923752075754924702010530221503227155273666890695213667874700302884859875847515982703395390574560588575277822,
11392542700908445624900385402797981477074636114663621219206358091301810811205712097477396480782097688795796623603733322693508527755287546149942979047814082772428410711689500485227836349815248276199641548838529560155301505750070822695221078579773822171026430260978469978361726425843046540686082815918819549624,
12080523792782857922676901295755624355956876006112285349137783423486089938819538601127469627709188633603244312795821213929990984779375883642913921173603112657956934018279341068053954620778350040751324763672881715956125786647230777944665470741125916251382615936266180400093935577762076202366717013859487691660,
12582621102138544521937194264080492786542066714002751211416492311618966141651970864190173813044336001415752295665043392296045468631050398801213013957922894907124151314981306901030643021208443747993758311633673387251491476607563066076792983430445961880441817152468155216474205068237560917468376277076201878601,
14799893248080537498549622833841311357133835533676888375737041142274660492412828689723983897736338653705185638402201563545100741632596051174258087786943537648960328116032193360249170365880647686288349628042551439642099867173144756617188778352420644306335070283126438709759948080780405907013598957503446804243,
14848233742174665813711108704593264353757657753169019684173524370524680478727495961678198641674993432202125529114551791388164522053137674598545163720612282817046211340219695467963079254226635869366377806043101845282466991541173998377201591568104909392696330846458244816917476398402665138508696627382314829570,
11836681707013391478828049580517052484932556750191195144922795517314763299446307360960984615076769010892485994730135871776206560056451789780824398947324012056183922224962776176927746191645440298922739958429186341632287034388528883723330033526600892037952539795134960843281086395980243240547052581460778734904,
15704361956245872762830041637635033352629971880313284727480444466183831369015999321560915420373604153143227736840999878973652098846714954036466366806465282479067790818215222431900957077812508676266858695931183140908933739748247564667887629223828631299109374328516269724736422848754327959143644509612060766208,
13912924798107311952890439159696168171064467839767593148659115836068893957161286545368988826224151863755330123142143116656046900015250479176755434750991066718531634442443223853429835392677931278027746722604606921434866950566982449922028700802310881856854041799043387014646117090095174863770360906067911762421,
13976574160903505457920748755213464744089245390598393927491245256864067859626446323608167062276375414946728932746002799041475697743323224973347075454477757946936283167245963586880246442640203569966318857694063421610186846039950971265837068490364177139459903599909131227193980246488883678855822185465414926887,
12741797143285108726388994204934538024649199641576645997949489234571672058046822185519035783391515815468118593938067585761890683856599663271011388727785188179395260895077396330421664213068001191935585301803933192685806945164709446912332962005770465762726119437214748125125995086567218551816778286263577744355,
13962476563997935331315210211778366568290585086318421306654399744984615806558677790919145250887171212847187797553758552022060029767913110278990803488007032100893784321431947404415372809668359121207418978047131343943028724860204693905551520100069291765816872764210353829472749035946473133680301562767438022426,
14091256424057671847548051491250928142984528907114521632268121520896379400526350031295583183577705919522035348690053228768102869411702305717982169471342081880324045946486810017063503841897398957372908474449266622491319724649510470987373569740302710943335430787336826268196611186688566848053051208664811987386,
13943681506978873393927850782982145165003457618080896306662310567316632588601407113772872127060201866852314854809898592141955544059768949026641913415352978362374574130550549146008116047469508338891131393217699272658540977842174184563330583440270284955443984193260696015199526289046455942317692552878739162075,
13175270566279239223134674296396123923238745836108099882734159790814197001027726823625954422789603863032387949404165353661153239521165412305029617190892908501036798002276149204617550622616881269451229024445340610086983272548307956284573555145950759753468227050615181686544508834388545542029208503614864203776,
16184853803466177911725366640326229192304757676426709853151927806843234329900895577760660410483469797724557435641694431321058338504482498707325513059515366437173572301546364161720631158148574269745516980795681963483988823404619170824960558285365134168263160790241270492089720224530207729761642934927414005866,
15178016616752655324488173871071022803041816346605562799925508689597931384743639340917246305405411228147241658952074610042147192811036958456401991046082408795272933155231715605614050429404917157781953630066481467904372354057221060387514542077761612069167844206231498997668544548124882801468084437764320035991,
16082904255257699894278852881448134770045849625187422539763747073999933801777541321694515469331940128518378365111791564589988904304732898941434504963733168870526417376401469300385554261276112377421871895020672517052873804051122814177881543341026912751338061710488078588291953309051907843027570586781447073909,
17614090675028225651202301215030405307108207933530756127990175571348595816614417200680007072327309483124691406540938585464775743069183317032709196344463203742813193157901642744408523572574481674623716825286473324119287297281907125111251750851641420285808151728727939877163801289827905894403130094997789353451,
12347222785774487683951372301818389998637056616591668406680921963923081182823348749896284953015570284816013781183385173078896666869609231126708898368607428413125352725420548604291576028544044219328824680514952407176785668210811960395466811113416641945254160359456315336777535480769955244509983075822656017678,
13943681859971575718128504728495459908070353607594771873300613760482877077545893661419127796825606240047752097817788408331437644003664122410059494677651059873338682140370263304399579245450458388501427443646852539891383529371565739316630590696788086711266906586658811186845650098375930712492564916003729831414,
15397993526067404244293392494855253880679322201176695939367645570175407736540575794400888795823149737717147967858631839823589967234713517500579017727984820340848368390292874144779997986562801004932107233698460651805684502839431131884185369046863498301862147168121595238021571723417937382906145092681636947770,
12597248129855899060526739228314519207393701946386498352590996250483679915031627628210551125354969762097084620062119675894165769134879517025807211049915786607225136753867201662315900467765812668017567103786505900305516745873020917715966782256413616944234633449254040577022150271695809819023062715502700818803,
13907566275051450696058876848511466660748264916554321256414639039441456807761147003060039230861215952197001268327565257355499755396872360639619693390076165614132884731383908040107712819418382887269829619186243982214931797165432319157638863346173846025910041347882323309394253000407792324105080014777750590093,
15836386500474292158088278069081808413844635982290741768065885480517966020598933718911899374060962132102650653984528826458852384477300963079609881724404315646170240810311827338125063952512253158398679310914362882525866487254385455614336474094021763106068671458533934801053932268428658845881254611041822733577,
14124104099814820609720709787815603482954700398940835014416961465917610872100417534478575209297034155808309301386426958047289226099421317525564548740591826399332361766511636464044322130045131368204848147725309366718334370399736022925492831459985826490958533035167344034175345905919757786481980242423893194411,
17762214097763047127917523010139971140782936254932620484147130973116296094695587518409128796133310735668026248028899734664417119540549581401579268349383646186164996891348511750020433744880816840026738842456131210324845304710707086559302179671673780676138920683799950214518505840762059380075654362192215758218,
13847018932560631551905623586542284687432380189382516552602212891278488243923873554939489420071862918080381951794712055190484403594445224737102060110461278493665475892721634357185740568281531620777998574399706512381743737672367388242842838732747515073373852745911392996446836240518938116422199687883714721044,
13993628577795872886072190387879804654445090680434454803691390028954315316573208688917695883109272258933709481784286868086708826046985618037731316884903085262661865961279185445021387558863690531826100499887444684975599493005478970188585996613221770060757507990182897127473720859160903195422519008719557010773,
15441905176453515712677360488238445457233188816504926986893581124051540025218023684101831008581514497215559384844985151459780263346241879907113628105020730675190638262745184368963125472456257961764017207848046031696480823444489676940353003389318244556400331156047525533299726168139889320179446144254570190433,
16382234846331676660303725727944086449188826059050939078680109763775080739326162354382821680087312091630848071471827609333165667567972826988017817946456998376585232524992831147871597394482144490961018303729301255896102008918253262795345430403032444405780520123915244119008672220552324522644890235579448963504,
16565459676687287032370247682701624748127734810916282204574879731216968403207232939544686979053217187857274387148088234078909140872175210373184850315038239625440246896535001945376065776954835946611003335456647833472890319449380500704517649280589250243404727524746325608901317487189692456651598182110607021008,
11694468673717316184162695210173064213195837742487945551995177856285514777745039556116305714760578960936843943307857464082063689000063010101386399112798784833996608575238055295057346556017751151653140261079810291707171904663052553243930058951964340239170297967365179245436333678837379530792362165679651795936,
13734553386749638384884160607178509699591471789982523292443307124633857435034263449609318603200608571800061215709587283725161983021918629682509921091394883233029636534755880167456510484983886543373412104513378158252870418192114215864567370125497307238484558695461800722655796140334293726735355050714653673164,
11562928134630898782673361562857811986432272280627964619756356262537241622999410128091902864388853334855998912277540095742844398809112577941663101856824281511675200211414717343918865713023446841097625187161702638706216099826483436673774170690934708801287207468006373156224974945332772068178309079650096850249,
16582976684194223234254153606802766857527821376470337628854805969149724546482395290096977796626351713796633524908542046393043619910134814552731226231592920982364419414145096740214370870629271296155062255044707010984516336703927791443112224380302699739827874757124723417562574586487547640800296840149089149315,
12748301200898845314107771763517238720026656258942783852000426220538045415775273629835086918438205601521332791499236010484590323856403810024378986261561655865983809159379311487751999370973893710462140420336446810437972397526497283596023465746986367306991562245526606016661832723887277188513029521021557596658,
16168075256093309876131550648729767096918199983790120806500193396389402667019256292830008177008363730074922271596187824949126244778159288348576485021823250800047815086232052805075069516448219051611052568067184369764200791885914900066768810012234805203014079006402441424679650547709251224504392030558462592719,
16363547043142411873534795262215643568746585655075997645546536886356736963592114941722741325725126609379240524139715842223742719079997453439860573676331768311851694323120607101896585191224476360270956843581627742328203843199462747693888370950197358905795396239651711851674651624546062618312348148637165982399,
11770771877160701244624764518651220083242926051273488013499439531616160207345238303317084327336909082574602699111883298825062225998730647916563961876961395114962121809653941911367117170579044402502930197760885384597764821808883098406172811916806110253190032284229935788580616326226827429041986584075803051920,
15685374631601505215915496214400009471021697291547794849934031041404467816869046223722369714116633945847882077879043209355902560818629245883741698508039772955535903919880587232599427432136151877707432278016228221978587988995601519643537090453028855439378137640379678496502483157869085485008616233285453472183,
12291736044359414856838965053508155431136758343200780610589539899245965532618613168964808567805859679639066981757571333667174334498708152817911984495105156223688515200420331983607880806823934756601133832504118558791892313424937505435999697920742475264570492241618272416777944533480772419772996059808085053995,
12325598625039332082808157951831283686674185963459631471564152930837353922170307461663041384486256142960458482857943156923723066249102573863176974204419366527598622189470997552744133260706029590240623024569543026016328078277836860363303869708748552504443919965049864408832053317337086271979901395626645508180,
12133710616863555208314105941172126464286667443513731838037938763151928165594504848084348831738467471637170743703079819421887156586963380238015190499599677158797436211863534545004500388494689693044078647258173092923168480008614136260209869343444221852109109817581699815419262843293709042006461889889698796666,
15422695765956251934235350360685808469322828173446551878505403534820880682775482199056325033539077117604128363545333094763958868941758933872428246381627528154255930310435203883734578292027521602717574073539134163852978973798889389575480797759685006478682984252563511212768624966758820683254979701978529306290,
15569951646433326182812170704426132790496986683381136562214269759924652571654807818661159791701656619776818896816588184176138507516033217908686766615224991666578790607728768191464488344112742630540644834567394357725320279437445414169672229332213250077590406728980660777788685000226179791861371095739099223813,
14985428418790630470072995331537397943032211867334302889957940213974915299516784598767115983503475424674005601396347025384153854259637385796947837109108392872784619178206085023179968165355331631820709311557519858937072980202383271109905083623468817806126589169671655313365597630640316110987706630374504851679,
11255647132611153412252578535335609194824732890696202275341797447112032444520457867483814761548484243357654422841659051254857994068578231810063457610813606349940444892052893398075054106288118450196314852529193158289925993929843392716502773814770802063617760769450048827739234527504327730089328620867183256511,
12235079587324935244809839568463021828792669946219392468097220137569490993092261527708799131369085292492497549140860042802141991126999179006747198828319429282531425763756207537521460344484568937815525030311460556084089619914674887899788135825876517746775527054675832466822843898018269697475289953132604380446,
11235695976360702463928163028294565288874986232286811273961179441427172647766512290154488502561018642078456644077132370811111883845793161236708115341478949596248994315321132728890742340942209713098138016729727765211337242144106758939428590683750827145574861000705635596671171802173803781679703765531581280809,
16626034772987012968737844115964586791391010926877771465145580212137727075682759672204633439776554743014703937341608271017530102671910101774713984881254262505477451992605086018215124604263081950788003636754063003085646112780517423187013099452024909276251961289933538315721827560796159992433631265780208988420,
11851193960101803948499681370930880171056274827851777972533048283119023429818843182216682180029403241687508834594057125011893433214824723751145391623480060701014029513883632274272210661901043464893051468700893225997448165562721095530596691056913298895578074279618445708310465444446873711550022140807602815143,
16325167778096778176961490793860759542848745993748910898590325221242407705453622928834540954819939445973052176942426911772469089565198326792744757592784726801758317724054872906933104527362686997203879183230985721319517163106837009456458016003530470123944425269292394777461340430622834577787704725648200341057,
13046954843044187426054884649451693126754080261609385012528067441801343644448458581591400252073761979521221250439384442523331101129590097111739224452021157873080228281407507382660111106757689308488583039396165827315986850524062533977730847104338543357927366268887997176643991489149385404208800724493374330589,
11553887967621692368678276368767330734535217936252712582027783528895093563897285987117080686888032660334307063654494746694424190814269831940574499295420277448802398953292146180261759206747065517023185942615929565534338022352718162846409960867219691977178568350450501380031156548194179114495409278203307267133,
12140796216231429657415047872258743215290459585006879870918346512447955442025501961050725690350506612628808132252196779528308975123063166425466809796127462882814033711541635569158120748413159996745164058862561540810041787530546697794644179346373210360359548083918947852345888142072963528223200796152820682760,
11269013928929412782629649293848601508579806430141865439507897689801497506751166650141425750120024742832481358467574063661914850957857399174162828643145296826772854604997070112316950147251276523338978100116220532866100632191578439289090885415625240515788327095938605530429076750343506035723106381763600459486,
16314190196782855424496872701614756907559631894548236095787255685327975971909147984788364061024698392119582817266865243641179028761397891890556255027368662176065619972949503865543924362531954237119901313220063295114167128459596646391169936858188422712227483996881079871085274589205874103960639780985900562360,
14278623725735639659927945190914110546026373826483981031337318411650151747006767162805471961141382495939213383671526558840242731486266173911371830966448341608515485965316194225801865920190218840147923525117302817042884150100792898973557948768206386529377449539579136459080773957085847628550973045127179130585,
17614078675358030871306111325872443543346526575519317274775139227957721752034533831969811528011465206554474028349120139624919456195970920645619222818455342118510356513091809025933951124491590827797871734499650077327317792271649692024220618072886594537056029854580545359917700059895217238159333964956513646329,
17465956022272740532368121950790804893347765664214413485890012260557328936041733455799445996992269025120422285501274420956289988848880722313251768101501375440616138153428325870018235812542679008571162001269049848295483838849690194053376172572853217225605168327786887706479308820722991522916759408858177463859,
13990704173861915986481506056219715175980799085571882600992248010456139544867519669522806793264850448969234046051239804498668058622490226186346703410919998061800145661296275694477481391341305453101244838695282044104752115289582463999792333890833511518637377086896450730986428868188712341320890351080464012574,
12994399444647735490365667509097576745566302013562850237761533217525076200098768859123343453482851743851043309862172230569522965241109201499788712915860123172061695430051148032274751397147707384881034973659380728024650324658956502479518167301152080876375420381894759607514591461103430494972878375717768159384,
14803156153642265009750091074571634058926936519814015980518890490784132814242886318575684579429493689885914304679307142564723429456757043075582255069150479869672791981074642998995008037438717752077843659276221252695891923137036342710845274146615566455012557211308837200769672464909861526014335268539762681569,
15250008696783205803353513207291843740875180470999603814577164315721419462484760872578986744761793851873379358373337720575177226951047322829331943950336409993589832026134785650213760138904509872215187081208943824848931941415299060537532758759323093254723460504275220024114560924179546917170424551639679058367,
11261246064613308042628143314863289825760538840786834885856298418827490107988936237197883992470502583944476528291850153668511349476863482222732320046727571482144957074765441558704466058028559683903147845235734090068780058339819000240931940076996899727111156697886896220078863387744692395006942082612814844162,
14132329267760814527202923898501664351785000418397874652457216472181838913795395152305337894347253733554351466094458383344383864006346712514866713091633501285053864185143196277235092983560854055595458607903031183396126257259139338289069510069940233978655994971882965486757845949051775925196542020882317767946,
12599120406517305023327400174482825847932024547960593158216648643784174516038136600120619014109149955232607393418915684530499619201028053817439524558776941231607725825831883126333931407609045952924968992709632675768561276065959819193942060903869883878870486045805115689144465038012164594739895891712492746448,
14870811925692093088456224327156843888302017727479438202509075204804799489200719642888548055224316114581494994784487381228161043522025804323852099589385031619836261076335258165084298755333027369049485132345896578989401527431270774330106388554186707484541532679134964442019147776851296816781622915402649514240,
15981456067742041867236424292061971366754350527315373376474243248419418685896227802273308242126829016742976176593232314148731600607490879979988440037444922904765747872620136679034063069550213598208218483168884936948642089142563428459431035761043204559087088776146222503572210924524120151870875329930909010251,
16014326362015251225622218150958696449111990828679309183550202002222044927557077213136393091644602717774600880246700625073868075772447693515235343338041446086250183993272246173819113803664693717272965778073077125792141800902510937841958683307535543902652693637112369547288109104610759238362315574693194332098,
15786545281081294210239998655850036523413214850035361894785224626972188441573863631361311323852006091849261332878120377937346862844777184718369718426422540564040504915818396222738934727973782446541095935697291967221199326268426649975507340076277929042814897655055079157970926293985433528872396087974275078086,
14322512186749854375818467197161483320423310070127713312869088601448450684331566915539488354436595444320595617376011884457984514606627430162872500414780828503034415827548976168786410594415456865825394078968874680773272559363090494214223044854665561207908402413321044879431794281160984660577937094995030114309,
13495865373588167403974484248439762826804595031971897793425678059784170971917659744471667991288109368904122167719517100619858555379626911666254365933089095490447965636408702444684218553898450668922161251518863462705902904896146785199933077004263634237432385315302815050606471925874978233404522673440555521465,
12457372461100056998298636073568919812546406129214181150396242251152008986750749831355107153752934387392882579700118510130852953862040761354721869088826943072532900718780631920816861951035184140116878092305699569164260689736208337915050984350239316041139260692262509826062551275204957177536528933052165943303,
15893666687721695627912094117868461340377686416894905112824672970528906097862896631611500814135474960708823581304765144099580505342351264341748452774518463928617257250591358546388103228482792923188638738111931783739057425897839133091445877594356593999859431371876701272962512502639477640467351972664106004706,
12457372480214189315286312296532900370739342742812861102121545779590703969608118468995636580921069815877578118734710948189394524248243211565932670654442708891284642610840656148284751125772649705061950321601686637744811001511528165750618650670209232202598732165111857513833591007488080357062549444608579072543,
11840221712625950514220364161640607525013055996031443259644648673061192675046680891197979633059233029411591232910770255254569549633194132517222089450540878868436974532390658039616819264856386402595424614386841091429402495694858417974779995967974115856922325546239913333511900441544729870204327740498048136828,
12305635011175611636889295407169568053627355586192780028290329167610196795855949123968756159142288411322758765682745870475007217259420055943011529620947204450454235293157279332028372301631195970735008470671944704912895993193477112137364865883039459815241756222066475821604390668167960142708999792418606020360,
15436414908721887859456272178235551581229942078983445454680530628303954261402857343497292946064822531803946119851922608855398069758401352161674021926965751590941383856505882376014315490320445855900302315399665914548424631645483057258357787848352129311176590828277528863162035618207348168500758723841910374788,
13044124918422561118554588280998054241886263984281119026960655186339093466593379482520360109637920667430538674059418654150789467094555935877935122220389544271286261648663507370501709346104573837619849031410423853048860695158344047899590481546547771144071715030908478647683936300266038561481402718513235195647,
16644979058697670862691945583755487780123527348567280641351456478551796004162852350848419601887488488878368150677302823300085478563776742859515457137203985009692729053725219121253237388049548423208959037967959661192575368109966588965772886868793780653424799101803276157842877580112162721646332431935678510346,
12294700096290913655833371417848895452768680446132228162238183570463512753887596739489257211525839728411720831203717001793640764649295305214108521997097532937889218763709884523426701981022117168431158516729550180754394591240310917926913078373968796198116957066742403738506919859982113181102892139439662598105,
11408653556870058962224456717773137422369380581834251936135893125130602201769592979888771546893333113700242081886156052319609076285817571252871734689171616731150973640786629690658659420847083731951871285125008021331508801839625236289495740970102005653819696732702270445037976121672906147026419945484090384447,
13633751134365582218316770028251963825177883850876406161333889958918913859639900894334179789016462942684624109018873774267319993246404305552426774902278605829123362248361657468270678562585541010616886126823765888637970142812749821604105314527909606174830600372188869922879582099168362052651391055911939515450,
17465937868921113005168149615236734889739698983096456864531404816582333803969414771960444606001720615645879456419828526363760050157407819584170819240819183940277364212980808447791005982305253194941285800780985356386107520693772368140559506158450073570785946415416696377170879971556209445953699266599019528742,
15175354623174868863459384983530468896873096934379679663042013642823969563842322533845135891398855255418398153314019519556157631855364484889239519099967855266636467403595524248830515409367566273640984103013195424549537140498138416797692757875730706625001447036394630979425842807281976295534776107047167784202,
14434319315949491266488130413493139827910623811052145291776645353808799880618453579583032325722530774922490744564712696241396771640576009125850524265353731870466015777348227407562118816053929598461217630855292647645917901160478516786465774991121860843694558940663943560323405500936960982755899542170191660107,
12155371868875136272666599815298488564364476597204351577247377922080771554810253143271066661032288489226495134408591658158783128880744581920426824583370798419905929612350449244955524006166624076195572999927650326249166390542289664839213245757003811420080917574830681471430903044329579430925092365290068742314,
12759337242334629217510350322588823895990149334642766724330095213168192103956401420991629775320263129672976877017089226042551516979422648296750814183312267489990343456964048653576217572996658177450190866386681195769021611248791741262197553616329505140566627620274499379791810272662849259828778909589510207291,
13175261912934670470109659838964939703402064663757546437600894845871531867321179211881188658041305843734227279288888870816500045469000005739339501026448571560670975672883954576411344941650560285734228809422911198212743486938355123000132057719105902987091040115911696571714607698916395821903018826302773502068,
16170391755631613694276646987729743759030768931279441716828166454226872918662794603310814160682068080645440374187797697611094108911242431909368692535063828181858186433911661660246777989003640594676766523343560563600838025626205952251196738460379176170914991885058068616120101958625763134263219803711825793525,
16226463878040806117671677018991691179804698492321072884965151997856327660374380599648163662393387433662832136972039782034627470039762104257270513433838139161683140959004752146348689085765853992717185418489780243467757494885292490356562906555162406675691956749901306282149195623616203197275041805047715329531,
17465963985795850326215456856481290221456192903365789151891512223471069511089937595361546086458660448179034823511738883493922218953950861784595987616965223146679466354930351795290934230521525149226250708944193092107832285454045871683652316941178464004821848268348881899025554839940999016269104314996080402651,
12991851312140422906883046590769868461714991370300244723808538968646212512574947810366088751105771156454770830807674537754090443407503533823220786783376645513836822651794974290851349146750472107599365046784449337800267172121236512081337071517737210359655956735860994062697914394495372215622907409677189936393,
16330625800716448534454829714074975649235667014600165891654298502921102336807500379637244101275885217050547375214935156299031891658755627622025713009827852591855476508660710217811109634766335025934227177241754620853463238238941761061255168265855990855333643054788671911745032820282620509129612204370045223679,
14407740706275653827257001810616730612308341561745199324205460591570988830382057362376787657569345610311385348263627443071846813842887846372112428498537668179854033776885761035814900581994645808627299910613929649625539486274138565221548815778987295693061523161533796524844347915834744434070432678284134479586,
12279103011896706505194544871004002818632801182930806819524630921617840235430150527133376379292701778978363171456950874668044838203330167789098766070313540507639974334010708628462451209905539435022596336758265931956139950684470199710095366487442954187438172845311452753772886077950335289385062613506473276567,
15027553499841604495500106661446564766454916682383091219891634714493457558709844517819471142811808294214160258730109735193479383090883973373387922250532991748432600845959265149038073519030056588196756094126296863950914197234933559739305692148549994048586325737029295135508737238188805221785245968555731891655,
16428202143712713007063670960656229048439640563130507934479602758796341176440495143946554290974566852591387269024532505110116866832572303623217868270180336901205563616700368356392237935360794295953804967686642935313975952195993930455435073846503299710708394544976998841927473570112578879914359252618960483600,
16162582434932182059787462497419883290212174178903177364476547092002763448733581231322576875917854500777572097584511732862931709257269795658924414495659601623126826268970156107664496783695806390380617472503695685881972563729538062538494101269148147373237486212024541736339812364530633183215204331072669447821,
14440721794060990437287286891923122150808219519521600463834258983288108228921425514949710799790353474409897483703094700022958036766277379022554045571396049071377588175089029746694542990826393815019345549796991464832709016440748461035798093651702207938122105472163844390315306961064058618462783271125776310932,
15414459633688826947995922054764812381067200346039781645235588476384575734123778467914630844488825431034510841341651036887809397292360730033120732491921550829474657450913710736441396895749169734667198136609843599683519002387122176181367066647529234152930774376198318402253798618126653197349473015400229627011,
14803156153648054205037538612722570168556503059726602326639174589919193785707794432652609801544085542299676099850877203372864289251620476584951002012490164073303300500205140104965465975054484303674464315525946524467730986689554064967968916858497402287786256106031788527702083237400126419990044182634601435526,
13987799087620381292414848145285897187510249807411005015920479941591723824999261018689231173145025225689072471916066199700431592860674963765774707520303847655071971081166542960247390189429861357013872683616165182598406649326143421347866819269608282452549446630825920466208366200890908830740689418509717983679,
14988174685746618935876870476254217596648041885340066998365257997398979047160502983451812249854919523047045488743561748398154563611520457095074561983182899950140604166102552603870385979162594914164045804144377079741266005608986603851141028664789502932435723498900053446723158123245237402585861915909628588095,
12629964384294815799235279507079959325116954160019119317447617234345582017904005504108582465626005491171273410295182821985483224046674434035152628646738383939532972734461017526722231006413318277161940392603324318779337206211636946850717653249356537896065571711014749208056618770743389669950464447346215741146,
14240494891264886450980170262827046337527432885172196227704712041678780841142598020849955606547178966764411205932845555481117490374154803296256656349779800197683327199397007268549344259274754224783168068644766468978758818396662104991332478463422846828447362041273702392680242758571548639656808162490224027278,
13455302713356638521993475202067917277692180839542570520918816011483291462742727905814860372331971054763199511194823365592206549782054038501776782405504498881101893003025733294187286983026678445114665893388190780652246436285518051535911166235112209173280507050514415609745034938425644565867030198804731410144,
15027553342541163706231646711759763966291929879102545135256929432597010755785981525909292896903675992437508049441366705167499078850260253238718211881567157538956603269159073567442757695151223098739923031529730036556004525784478111921194901451689355381200281060350239073137089663101921102420398408491924620137,
13614356685051368594716175334733133880942696336979968203462669575024548467148005320216413973260655674593495204983442938486953878446359977578865769576722015549039432670021620490882243089847030258758337531866424711980992307432405654984923346848811721181709017746108616389044700377109139947199350562875127362539,
12391436803345334541575245881635741613865388220919000083148094997224928017399472396757859424225880146633042482652855987182405354581615100089743319845132407668262381186900935736073412695865494513040449920343139280424577253278377802145840845808601552682751618812141910537992653011163591173651708353150176351015,
15419948436540273763807492820215758467175929305085740403788347664432917255290493351284062648214835655511098223645863236686852364360688517913592078985519985364395212151403046122648466862283687318557707701083177504427212500269795361055855955291648482836898828135174599747490136882345096111862136161231929603093,
16228328317738465843743060329530401190104183893817747112721626453520223183868861155903139872936186658223498951888721200490442770587539846170921800489140074617641111783487451790845055802316505779879717988083574236865333881293402283779396715276836049126227107174740575147309929232974284951091376721748295741835,
12586335335405791615212267242169852611647064578600681975363889746180527507235695342018315071241054453969080028590758960517070311541546320897450350506696716134742436358612987096692337576099777427059904497826049415761507473716187479759307821898480813207195031274154511856835780311984454611186968452284876256776,
14237197376807824861162143250578464975798815535357184923355769886208025519798620354975440708601154718541435916200320958078357893603700055950569707798931090114118056614004417296074444472653585978053965008838930598963727699619835709417628594123309738611259694756927721620745584908745489175469877013122240726720,
14787847490963868965694887880529196346277216460844994002936378288114289587413712551441910667610386738445828078958793301288876337800861158778045623528622743543055121069773129374679186138468309045554747000357775694215868584897464631401291433028939507701397672969068390635761805040015871961459533371930226967547,
12442825562808821904294133474146766315334483613622001574471315797028807331622756889711786154060667235916055686209683684261799514252869992611886713385489198924002196742908769768653391023138999092809902500476283400774130057657576300266061373317645673451504701359985291646863925188520489841833143239212975915399,
13614356685051368594716079942953651627494829556286593675358701163393617022267664292464879518084460541244834195170813727128787502674181251140036984189102701442241013947428789269566959472037413497539326572679051010147415647112546396593905134136426881482717789831513292121895998920295714848835678292499405164978,
14799119240867906032612704155835067199225077638577608638832998141632488577533478632079054222153126297646441248518266298739814816736584684006054451732049018849149389448759346965416473137266690549651708931035188257437836997116622696910727359040696888495114042331243651259320123913112501015181216015998327870247,
12450905978672634709153658685470642436840151269583564407129445104786558232272919530356648639761850448164461657449718653033786666985383703289806506431538874771647831715640488497396416276699754987106968486486521384251299372240498671353538676035261604240054511422796032382457448150016335439630236938621932331123,
15395080979405848502729877037851032183034904910856404672147713877190502111195761595538626313738832664318645847922578598811207239773287372299835720284351662449178583985840726225688201910714815726578542525219231877704372138377539271146942923188623136898336472414826627937848269266394411230123909201662835161099,
15455625235842320403207305785221461805205574875584766004517704707995596913282948936165091854105255964599905664011803766473834876154784388213772466308605255941573480190185005669186411002283580455563192001544249408163473811835233429838492763072406672808607707051299974308711561084370150556964453325948524355584,
11241142732721574962319550275411961664355257333730356381282577638547408319370086937021828596779120088427426596812275495044729849589370287811941558925496235093405621595132210290888558065811437524711875102900023602775016347896442363496457859594388680347396309604057727999375420534149684650935335874256816923053,
14096637430855816135427604946198364797172374583957683551038960059230947790261187141846336381162060615063441103376266415356328844564370356815041994371658327895464424772045965148210829809809876292085095257964553229886605590012178165055498115199120911411262064551630844291664615813228462344485065234831672270964,
12731688799339957703781433485852095604563149510136090491496499939253761559580940872323888307794656831636706599631014676154229821782560420375259071647913510097089587619256011060957975901775959125805748740002786581599058213966984514277869774072909117569082772676126867415123798661786222379379740110230982280206,
17465956619183521052681216365353668298503483928411801948600038197629168641404018743746249425366310694656737569083496814003540381313561432082806540019715915916181846718412807113643434019478676275596801828485837642359344352295281285358505452355677255507392258725349294263058813957893913007553349633521469224610,
14058436867492288472701384487284888368148018478013831408604841409198565922702054951001491556040157527951086720657922296376299591073044414056700791663482786865625614175402752025264598346453665395250996623239257699119976502898826914404544105769472014580227073723395657523917490326825195812012586728685451932938,
11680837056707596766329179099354891388884724868531186788207401801354920079309525683804300795828741400436276747916994176755647398481268191663665630173121952772528136283883014685546220080458505499704722284458466893426954260050106363703621013789648410817554718202166279280712434482261769604489082025782741651877,
15298276864141863560340970140268746696760599719466228501908025021483137763870832228441686284089795848608713750854887353053355321130089067321934097107746741710296001998628499308003285931556963032732707330598672169145265345744500194019161086039347174998666967230063503902089181072983613535577225813763138662837,
15446187763402613982758369627468858043612501772303965468559137086231077545453345587647558428217465606345914173679012651818997324953387783926527598326773970939500605561730503028679713764736011358999845592507927825598226563375434613370355198205556951597436089023049650043930340816997963052482270383115465445712,
11938139765584567786525147245953399676151563662382909735191949031469788889729195814081075085022572686096592303336590731565519958189289477782505161729800070280336495237978481825920038511657810706693988796625086681294792794345776852716111486456230097167503144879520643311920625086714349107388532612886270273027,
12286269394701992776945490771285400507779789267568858031055265964893664262282717526534254039078174571373163999951049137470752531867425838776227595013627495244006815048774520361250542841507655195841544345607917165779398929206195727911336794740781409027753037241368333319220916428789293399814151697302127940613,
12955774682082822528223640833005583832769325661897319103350592499583753095370747156361016502621949012789842748427870972003386871014431135281933633110299513012964047561568143143630545531729361845956976359545881155770985306296120756288709026427707347313891308478390020406473318157491411829408059838805601718818,
13038096239282363288563785939106938381279633264227259474923290491692586706420142541535783386652991083520174504008127698762365444356675017993625728759881985532117756025032938465599942045145145110437145919710475239543810443347710866832071345431203934825793081519089555689110271773598279123515827615586218111735,
16946679587980895405290555986483501083080557903772396317825902760138633708578796396094219781363183553388475942528242284963467076399268487107206582891525540994508918447545161225802026814686479174328358091630157441412434979894993176570935631997686892297115341425101572824002083216312919138522270124095724369774,
12295067757780169659918885755455636777803570096424229981632718873521988457408743101944153321518361263924001120189648126746220155240446721304795106698638244452597650925973061426543881957393584808909801133456568849740021850425034992492115341278320249636311217233993330346865062418534401292891345933134427912229,
13191423559034758759068688035768324220247627141769307291071810136215452654478446363553553726431414649000257768636660758443657547864805185887399490136163929064811530602351307594457422359003742368446997874751493080815316023177734638569020822475459663197002151176389153637102115170062149652689654634449220702265,
14085817257429945309096250328455915779440326689597132437238704108794154977089134904309247196743193542032012851095409686386618350475081552475760651610937294714394230818120700841619918127052151181055476629802252194953777517551881684608047787989983815583698283921395115341006204299066860452469882018022515868692,
11255646841213347550720383207626279624175920968799178798990030636017654931775534265572095461706709570124569294444703768609783338167748956312704312826449660426674734705942596923770562943220722575585206655134226485434546134252545894182592239997739365923103902765053418910983722538860690073040343285795563573546,
16099795485320831430688666717023370391806985400154071208411802235301844786541014757412684237713897690782433802910945353231203989295124883090462604374647132212725596870269962201622347411873605409398632887914806652938822338585127770988786345643463844739400716261116423515990715044721058864310301263884344161546,
12582608457895866515382711709482696968792850724820045196662653691159140914114028793008783019502715579411786962474049370344675823121207573965821901736739233950356000877012652636744909033625068156574016235259564709673934130010446637135040767228721278326706431408638180014221930853249043631063158306393838925617,
14061631298587843709948418064047311248131157598720017428682750110079750070585661526167241022513187304332262970901352579116571762523592181193245471267652950155551520745464509167901155027342749339419380410230057295812933748830088985126330209849489669340222622268304177990324120757434757875171406036964395110685,
11236059294194380407744118991530239999572473963421591676239284779319126710181046247243269477604490350466756120330658051612960638236471971193451296886673718137540045169477426105829830423359120434262402436658772803566735624500678280314789229933206708024992683425750971660995302784405302575059595238295648404499,
13497156405121072666346298151550061937233230139809626431508374673481228784532134726544784132731383984897787880836042439608546512422247883569346094480367926486762628561028121959976615992821231329371552511749025897047080153344033945402894035983434535201893323643598060822442107383446315479380129674924839941447,
12391436803345654109931350239823798297194108686580763209383344057668409559782510968087168869703156893432442871248477334926866273507240614923895478496079662833988773430869776775713135713476147095681754418449979843529179335705992046438935626306641057040619138919043270947248607207266459090636262369743578822568,
13940816684596446654059685220221717361443668619755928549730671955471716855070893530069335917054221739407838988245094482240920164108058928523265843168606733874123154951161448818105670918811867138981664003678846457996497759351396328101574895037181358445979001156076732396428902083373838086537893860293669393429,
13990269499003053304905318530316477104402228662582767281618785635833355159400218861100068492936710041662536258615764996672101710056282088013062465211018504325506275962633923045211847201936496801434808328911294512482163281107218859347567854063401486900109411361720334519750577353727372893812619999490700009980,
12752755406865474817150805609020866395208375723950423713383437193390246697317983108608785452135505364643483004312892596925807502917080439232124452283186497057656052791921856704849870099203010318331842012246406710372759534827687480966323255327517508185460523057729247899379211843474740296257276099678435447172,
16132692147094828086344153071474838240404360907751873004666442123018841210957209985656257496158797417040920793999331674476274765017714607180245998652022990420344963841045772646947931855115469542750631418885730510359425298887408737469243486495069356428105408859991425784266974464540061809449367470680328900608,
16292235097582549250795468291882685507660833062099074625853441549000722227608659839607329889242685680985238660653373826310909226882586350422141831115067647566024965106220582606773510252731965122743685239796816037076152208292757606642195863447144104125190854842101341955747315420976232799387967783053036598367,
11941276366548836231602392696923434317944405850488162434671734521702298379706877698454995777533433016131171580411947533796559728965581791826706731501175288407437207284445210770965029097253192037670643293697324245190280733902756271546580186684226850496898566802522895703393092421976641366553571467209509648119,
17029870970131609093497154922128881689240379024189959936178850251525900130221185709279765552172149352987747916759215729293184795185390960360930156334906416852229110918764250058141544941079570802590580008192782301412079880706555259171090795287399422932778410460081951856289940248940650859701958326278356579386,
12577152390054160433923972171204791294808478281609171922829521248230336810717142632944125330140933703578732835681209418870846248338095653482941022090303567285095557995835679306057481981102801986193991762079339751937266569705768501091134139013075831193462200248071176698340935823460008958757407618050948315203,
14435174738417684953299853364394351442400104816232986028471919592330861359710624375517703191307491452677161345919898527435755734874511634112673497275565844673147714205855380753524744932949073007491999064145449821318610681107097911175806745131412422718181522583110604596533061894970214195129286782986250573724,
11935396765352820838557206291049996374509562223693144379929567172225880634783407084896773756284984311708554691912243330110460503819917508308990414395666534635728813398037299543593753592752872557255149598354036620524408410680976627534452217807372483200400765365586592661107044565658601192117380460419621926064,
14220724886638739533560883383984912264714258275343630860170919398465543322678889465006984542408007629984946451042450540186711823023193939266030489361733497526304401835163609169186427700472320023330011188443974261526940820758853575211511266578949758806806762233969633384037563690456108058812790076683561878965,
12298155888054464592542439039544550321102927122799572641421080265812822405650562374099642487957737252592296947324191445292909474381104462293727312514638799333129165450655736914331627561620412904654703040320459780016391508217609577430223210783318733670788123067815102946360593625351907338693916792193246602286,
12308986673753656437483951830805212127314359674252412957771282868429185991000117503424795368119796144231491259035162309382628157158304587471541919318800705221673951986041714052147741909076220431591828076155057645217229224884946465360188250533848714743691928662495250225194957800831693856417272751098651219421,
12810754083350614436970086948224216722582633469110950244291257894774520423430896444267557801954877641988160332658392594801610284329670927625317050437595051010321291938114299691359949663093474238479653124904475513272467164995118601426002010726895804893195242965240705104177159981626234218186585801092107588878,
12453793747691547909780903516744206119441717850600874096943137909098860777855807463706705776120588091409122817087012785787081140518616443597126446517788807120908817712389279928054299822083186191655619344348513249494332805453104307150469052740666886305274058125647088849380492241026348400199616244502719996883,
13943383617556734684667995477273432648673776017556862354648461130252997053509899132556358578415537639260129575256142364920543503880620121021210915862424134473375890014760935567342928853602728471937927330662257514183459214305076830272701643691810856027618890492554073162910125046678712936695642726946346324410,
16135133060896565872051918515418881476941088712898932400036566534099289656360285368660408371776333122021599412709378450170053367426777970448680242413631491302428314588119694120346941485559189962090975096313125420864512714571267470420508966617500306742732716064835537440264156038492141982018194175332594877033,
15186101151966050227309801663264711512452262526563611302124454735199583692513175646122890678392103076115945770023837494185503140135661049395027506999505524556240587645187203500528469891883271150605739055171987556557351454522076802854715397290274905995744023904572670170279778113747207336893486185456699295306,
13479957616451675382814899647014700808867648060712669940838297043523618948055748721044706824294534593895204561267862854554097568257276415213065361225818863859498350380264401164968595956101458765597202067220545587773193909904980235461281930640691295958287992697067967780373944097151244182867891317718273708469,
17098774226855604058470289597336605051732831353101045497800465951555239545663166051017943803622387983206657613328229606706235575288651468616860158885386540073755832343685963485445645160364758474573983885551843294184205585042427887116779274058514747521813138838531313510760279090417678820169942407131679294252,
12462698654558127579761774789964323425540180909756023223161188551091907236211622191587773696305402159108215694475653595842567409966793958296055004830666105912619165502279790079879684951617141744223741447470009799403125940493865183974313526926915743257969157369763470583533309076764518238229773944122236899390,
15729041943922438819253483670054079743019662474125423387824798445578446655979846669414810537983235231567949996408362403120380083184129239896254497074811368622824617597210979477111313594521372082044357698606863612943399573530425806679721515475575902782965881430855398458490505194957904253886690500524536263228,
16223339064576060258366428001278986316640197870830538091580978428817040790664909321793093948013751154957210811629924085224313631074257758541895577146372832445989710096275860312952742970329870700623585324038811752841267354084027728249201483352299585264980809754513324407187276162409510519219377386701453292809,
15188627375699945651091963892412395225480242884631559495107991086436066985707336146031127068086761779155704874721513214862845365613722201384951642517379860272604604028154154861133313209121394661120230291212057182858309368838100537852950230569408692266169829196452534253051404533110908024376677685603302393352,
15688654215617601391235272889456709552682681789549264936078836907073192559069468722868275322037074149067754598440888025463875661233941818492343553668699685289989522101125643903608326054728354892498764178660816217724049734210766196327572684548504435528903937771884968944347362187712164564055116978419561210295,
12563663770952534836602495082268140959399867291211812244458478259228103334888105434457678657125019900167355554585698900689686446257147936764215785930364223041120186518074842509969365381121258356202077360472740863587420156806803975172231506690279222842567019468207503873577754842472388566880997073965585519886,
13197739749643080870196041536861975465877053136070929367908092192331493792354215354174668482150111356523186185251042130128135465092196488446420978379637293782725884269779133516425572850512034124218342768071312777330660335739984472592786948141375128511528788648980101438757489081210050814142825630871764112998,
13232641948709538964108893030454642295094528665408991121851945196191595011147238241935010534087496060222984656565911443938436418279864537471123349278369669045185901990366905531982728409178882810784158868820331329526397126841842915491353179069772229055531735504243327057200991114470761833719293526914737284707,
15296104382438722257176788679265584392956649698140614463210703264908961795027530115600746348104407803749197652301510889013806522123158741233786126772922918746557055355668927903855894451985087503215606445801384030037780413202309006971141644141061442052432236416693494071777674012256474113240160387530180367149,
16650682234059169808496913030614333667414813328354364068442525996225461576404045971477224379176401606583713449136697594239203553026454145906164037315817173712395832366243698519202757969036537919797341775659112571451300252020205760582374496600361437156515198950346256836626212888814045724623222381647981495460,
16022630078584776872309922804564378308413443050548166594731299556800687899395938229204307155591585581277380545860064972285744385652288827389825857972319559445449663506762955249093417787493869973446323669512397864593589481769412884310280346278969617998142958864370995643058725749235035537738977189189375784330,
12933537510362472736061532341655418542509210809743831570642425800931133231987642543904876712100779669889375309760491659325944765076043801142702734124745090364067642021500669745714051889622554990930100552172645025560435450158515659758861839219829728843292771747591606084280580939867059977497857553208699032608,
15893674749529042378311723831270427104580370821358204437049854366229055057163723156545673533170815255178499044106400447989338062462904887252320208772847643242410120359629632730955842244164882046410980428008542395659572452777438613379492339578348704605563728163545941268940494590591999339606581132528334886613,
16325167864267867223437843842631950700012921111619734683658661903506356723719669926318521425405799482733915432375349928916726979140904660681391359020878016862327980899613397784311781956018263917188609103338271337165276912746816178741307555394523883681180311391944443924710398456661537280834654690624743813663,
16047901037880650320977467381767116950149558427286820247573233566634895632701877640230095586423392585224335717596315374483430106308072055144805629917004718361133761543888985035682000729932270664575582977459034065702543423791056898769167373524362493387536396437451801772822088485969171423111490248290530620718,
11839205919793534820123690580133685301125414499756238053913761426354717042681082181883051937963343760921624736207396921562157359250497476947881709519873530678281661554559883588588848940279180616894164748367720674580768818495523237281875859373649946839012043280194341854238475910696318749500360510838385357950,
12742662547259818475247801531026906444103635253208666423934126486404361285093939495444918264219927469277743113433466442590546001253306903951399863090332620568124301440894406980070118667812315629736650667731594050844151458096902026265386893126978490952788973418431439664526098459515056481633921820419293266689,
17758917814767107425516027939540233593263867018254496717870671240952132383329489414694126576187287310988781488258947918378738053023020656916333162509118898825669112804108954793770235374451282662935907874245497573424217674513673435583500676463375534027642578090372978336131722386869739153000009978638355281572,
17462993228515606645525253261372107862011245192875918405047176297532975079489256090510120746462562408340074359563477198539511891298055370755607368714274552389327998683240405171072848385833851524535994262276623824069276608171447435963520012417847931295602491823229117355139360473429958414440202475119361130607,
13986873377196484696085623986242853736296917912329707189517123178516338877006081493208257320586776374768314432900798847057026927209142996567244080956641658054647455436885471734858343382951273815025589182566128429006172732677082019936293333142189556573504246352127427689797104297614931347861319127449040101376,
13990959190591867705499006178538939045554960257758195828358021660682685664475964747943484754522818208351271363668238145545573836535997656116736447057338251769146831148414474342769226724115548958082053661420887860152236675734247964674600504194602106956150941015496976361486677625349775076397880854112186328423,
16911964619559784926666484490871446711191526766460623834433765051368070392454010208356848950413084021192422588977359196811297450548097951548104884811202742222313657432665979177416869471761959743882703300725428059526665943229946685953990494630431854741327167798798429751786018349005680155166355795531142001940,
16843283690781722132040496083103335851646979258470318163216303034639572644700733114390188825329460841365215217816809748167460987938836787130487627301444972123861811304835115818063260224372317674585189422594932867816065471343281800045930643679788265521304797239460313527000626317066236872176302430079160615624,
15128689762322180867619178439602403875836315386468107681282474771019922908445188008294411584496338690270460635845117231353340406614445102576693775217597590867525025348914897636461710515208602768910966802919774788625420089289291508874853338633793527588064498562702291549817236617874338790089472728239144424408,
12076480163131482954646470476924740553460266932808439414401104166405506685076986317525267085260529675470478456627193357280557059892897645763708727134353211820865284809569022996248118210318630056276492617668191708939428663929260046415754213146161000893196024181747110943054079482344747047959281638527660312697,
17465957288854047269320697898331690684853543592765423287714780793267605886052676056664694649482107779160140365163351810684218749933411495564142936604246383963805269794762763344135773168847676711115979514471324144275326249315530542153951201934475742920916225704668585294711734548242508427518549747878402921923,
14777781543551038418414405604337542069871396212838805712768333599678105670313260850453651338568033679051516409257354689092395579358669534200533881798053107597462356939771427813040342846610743012724496547680763717220191381108912946308881855857141760132699189572337751129419004600540940000447411449772461323530,
11409845059140905786095582010385034345230779283225220852702578010975483655169172086543563685447618910873485901346407049555097120484174046593733754607818274922572011530882421613872449373367694424041936998850503122868380722110905286427579371914087376361435943017202856662318901273319311716255764072431467430547,
15298848062197271256403800975251236642092163871441155693046942945921573295145191895440551467115121160710391755333455127561590453561744181382411955029068217580837180397007011319091982114785211877044392016384431522229983593161286198697478454659467952721402761396083816393872535599723457681575449100766806554675,
11238363681574976734062343627781141382181218437525891279790781157776301961041995098413286983229093787331106501453279971628984277351657690058022995483573825833421888383631984431937387704026465005232998552389421407799199447236787169461668224674043950612835394005769682314966247423051811723170059402280364732750,
11702993957455176400786144396132750690045941386020028438656500607571586173966941827548980098116510364164333324968272678961549690932590315300819466258776481676329718202348365226946847236801713072943556105406297123532773840110820743093131903212479979725597105276197509335508167875886749353372659799130903191610,
16993308145467441303914508780924084759327117549425935986026382968918682540469345966790348460720411725056976624897111643557044775978092339217612245066798600032109647491733908868518365486499980317706466996525093023480970216443334683265947302259490857335913399359413426116393540005410691392019566704046352324023,
16278499581658082444494347170892931457500348400874162576929128174275016934755481000153218869746970556184429041176183362824020949004526046195196022733215596467388951811085060424622062539095288311268071398205355463666616132335102085213609286953353209524269427391796486113886741844843640822972178268671109357955,
16047947204343272155403002153367392291320371764977467150957466386738942947697608718934761270235945836236092510305043914131837009595453045586654953787774795367232176667747295136307702612090450480261818742967029254376773661706791555230284127674684352200598537460149823006987990505759398504909607876783403554537,
12105857407567116581443901161318662363735181973188951266426941665601585924758312990954333412553355443668510839599432564992333003816589522066360162128498132763569604098322813181322080772321899111541562072114162227663689912368952414047176016494069672674939612624752699479220563275721278038377861310804348757118,
12758258956820705622762767920476414139842005826850186963094678057217818861076851949790086079550890916953578245195380131976379121824737420173672062657604111372558824544760799598900645704611245482738844400745116008222126412492656625128989822068599656248666432743080757468515598486221549138059721320388975428682,
12758353261437634247858985587901385756642177477421354100244074223330542078112671412994836953724778713732436572265793631059817782159099666267431976517130867586102843618828515820202034318033542974955475201031084027779779385917303472824565842183840375763770177409523654494191599351656929755446690713265173828684,
16127157575763929084816122870547455646473845252511914384173506967204894321180451007341186497215441580273614943553111454444723916140194859741925866340270897393081183918941672933249382674370016878379738198696976686227911982341508608364140783362035534579190695693076493304193736197619612818898025326096427434743,
15472089020689413209316113757629005698363783824992339521585024985689921730290545851192382927286765212586083432046267638007754751459245445399290682455821213792946278304896390200556221478952153689073349784203853539922416111926732276158030522577619665292896792639389316639886386144516231745674286608014821058035,
15704682561744302100482130416521521496828744539977962406160243585439733064278016174012010085143916953530225909838365114419644112562029349006482835418430221740207805696872605181948491017814023005168497568723120613049589629147546551082547180824985058507582637713211787627747837081788308595777465488197025931718,
15995180079340576419512194377417860436750482094707345845533557478917602976031058611749277340685552231230140330306909905714614812018397360582313545629145215060451689902116102620807197028513199051580768433857108977624592071774999253518199132165114260921709995477651796140082276902509820721614333218056172171434,
15326291459492808979060393464787282086974799145013804896722458437535390301935616330870856549317863158156806556931043216850516055447736597676785663659827626383598985577213824820008364147374594000474297645446859690589921958706932484424307071536426280401844569924248794744294575809913220011036836875236862112329,
16056384661648893555013799238794030443878029764409941606244048930269368782037568261826181919827025456465549138556346007591605361133323918673000919462679418294647696316937165329665447382081669122696207265819828374945392965261142880656521995175721777334187942058076326221614890532939896588969362545017887166772,
13197739549648697967929707231119479368695903134462757326984287629044632137626659229287775596538875718176284956608821253061535055735980816147133645877255812289400004870761870869778754676077822693503741447111403011973102235837396119426004674780172671218542279674210618874034576145932250525950027029444385371265,
16193322793275439261616467905316888786763544551366220010660276527631732684050475414767751415688388019601469972332178851668937528497379433940650017346578976980780733843950638525788466111997096270222811360451285382437234534677243819886761350703002703736698943528459683710325992115783180287314607815583163795227,
12434444927694186501822651809949343173829088918071138240651409686338477939342067926448944084535624682669704838200835079518364276716013964657620938097092213049700199044937714815893568116494145776117272204111298380575846696244565760100606943058729408010787123017396741124042892751835899678483999510936782219074,
15997908184320153861078770948512865568936879001601916012660181359520807845764224137791849258928914358260661911847311661757287754835132617276633631015138322871235668737289249444999293855633794221608326327038226817942281025558675228904610784640240154620000175325654199068938489502990944556833457226409869799641,
14785146898949858721786984110605507063347655244428670670716358962839852036778327185882996479867226146262551375547598109330349787058654498996064456070291527623666827474293135116811061664982991134093612725660429698297981960366948401533147355216366795545996468349557659511134472689928953060067969585369169327163,
12737498295567958903508528207280088743009556576920704293610770242543141480616733522475503062951770222649671098130351348011716329327097563914719328646106648911866822412092377309398099604061718492740134961476196457032708823860573501412246410688229161562981940459248861630651441856133373090733600140175378247741,
16034433465486662406075691962775302286123881222399398974446551211414960102754346254048286923463659476909587697964503948990089957395624067457247517780204384629555259760836855315071272334818156854444356875237996389219167690472037471752264566883575480226947598987790495136042646897120703197086207770012959299715,
17224050513639688730974589914241602636157128984547031746639905358500923909995650162870028520829192268820809768208610595786003646490357742030666863532138936030827542649295952570354823358505274431554331266250183080602281969698987764064138836816261723804846713981359539985196482647705883467129531603709049361527,
13647260179337761453289542413758989787719835848333876113601625069043958975479795147262651813190832581833466690838932400254497382419662594863258338126389145800810538525158015584384776935356325450318481882080719834867077601219654755184658891431334731113592990980130159937967648301825634061717739479202240418341,
12303754458405376053836282929258060422874348015208085774400007817171790040010960216728706137618251237494080619536336398189872256523906881156104808185316361965955080994258360923541446946683844951956291328968490333974858127909300703572632019726807910963556054588224437809696162497466869747687963066047155897985,
11688519577030236106751968965173628654556070404268365569759636244071800424374868689450111325410208631751632657407071122327072615473540837345787699481034666611067956158692726967771921581306045217078978535196694329457077178441942848850664378488095969968047577893618217325600768897614239969677570796668761011464,
11554502734384662893271189026501246540411241514890661870645583524842126542958726897164014192582884720217375950171652899484759327169994697933758409008418904455273234801897041484382977754108835426890389321571473852220256723424333221660586407412501692582351210616306501577063212086505448606927860233604488577577,
13024820265636431717040010525721756029757469322536472554669235237900308448680056413033390883685136165760620416452016944421538574546917266591251961429020667827693516363358946283755561433087505924468747432294805712048819481756366905433500162177446756413303117346156322541453962043836385805643305539764398528842,
12150370761809703945824020501907724629789794761506117033654791691439612548821901731248926097983162047475696282758317166016934780916084259264494108109071096392131429033095776528713538557394826379131144024783647834046391800051596517321702024777831110635080663988785045394766356520573959347923423844913278973688,
17221316827163881355549314281782205742432150700522143765225553824804854417137962138993066589467494900963515974001382912311893642984333227317439563910180612985659822328891189901533741578988173702623191941451010235855856659817217446324022662973836887728271710678619082094546875425036766327853074113542854264580,
13183412991428425742692535055983606704320319718659890875424762271247546780821658219590536114805721126760609217021949116797418195575852802814146054954539473467873587510813256736456828387744384927353504434467812434347661385596240539443970662472634366430171579020711122355962865332361797370658196710164726915619,
16014396865655139561164844824338326602639238235086939984224262925727051014893189475138755622960689609234252033784187301744172447255936420148467920821911403726443304612657308845517677220169573777445097090067579889279096479502649939209860124980369081503259661257360448585666742915917246760585904908615171683016,
15806268404130067752779916158208761942199087909012483687859494348618605684513268114296678680399766860805072728518673862478741166739721419068664551662289276048391105853680794515820528802648150869134906445351747448732623241980829957964741862995987478732019807840319165602514604090173448856312912744161995522690,
14828993439703492312665603100301637711726059169487419169451637107471614004120880680438377576066240025820951057251058694526031005792720223255836036644334896413768222289084910995477001036372437222925704118151780160806895268355503453684991342496780447491714377844165039166702893089788615050071683723333873088194,
12448126374128762792129945571059720461586737106754658127467510614962635853850499714732778204686455011976950198629076679783790646059851396200580484617877220663818512831195031685481319738118844402346372235748890280784102600265904652692468394617629421305341629425093042417246005166144364107003787235720858499349,
11982684293000266886389088295659788760584115551377575895862567027350072654668605913188113300246326191330322355640164926056662087880569618166136699451545046327588498640431812885109524429587007000830625717474454027189878783466078390788092044740090182331788714370274880962852359850298167276135289769116871775360,
13483020092228781207702954201977237686600831809483633268483100571633437786988900653194770188069471954738163402061903413266563787341826526134484009512834763002143940809362210164474791798725122005735108264957963749742289896668363520234821185295749639535105254258351920953776751816170481575549299884844387471849,
16179363043866425275108320002964153696537856363116677038366157943084986333102809530849858388272264615506632518015215698516735517206784616099547761490277411945908753532220708288689716430268017137260972304645159502633128131057379850738582671292733271913386886850616942608342249116670638071785260778661027070926,
12152466152349037071343931221206526055455909232389048922717351127227854347629095625011108849593014856141223083756799852454897923674407006938308776164403536259150420037462081858992113706875943938561959751451651951834238384001824500476899809555288624802546523393832453685464451484954148556348596396224788849808,
16286108077553596490095573745163287301663874679472453047839143645414719145224920889806160033076849998099862030255985451640324874979064435187804369454711165251860820982044696971462648726691213455130723041762384986616971016336666347385013954551693745460097637241520491384436688555755939707610456275557908742153,
11688974245047370349886145881545133762321817179761899548850327317883331814978595287145236273371634310659537379621271727634964250248108958111093078001397138898295274360062340292352169440963105448804959187081740149582035244084789004420786487751954898025922928805750568225477781433240970992525286017748476044085,
13716199859155904689406446907477166852714855755617189605466015546804348664237422170780640331256214927021883185932273633696642811348408244232161455476001905123997284212514338899040602668946433496297469855963167264740315817816785689696885248897372089959718397263875394349344034921286427736955454179068401628876,
14092602597615772778595350375336936377396691945905073777482624689019016006054338340568310862859102674308049735172311508280493920807845611341309993710753807437989181891347528408401620790127989330015118758864215599358613324892412224474432038825904188803408650082252008218616239816640463464493234636094513431533,
17352618590059167340069445075032930763541090326324844577835646056392588713350305509618505804171818007520812779507184334852256271119498108034441177600463241804346567632339637044612684939379157603623399981229198190740220313268804361699660447388690412249750561304277571923187467361268880427380863868610353461000,
14407740767973850369393399706745783552400260738178173021697214893048709414525559668162284250411919639743516903993972663967953035745665957356747587756659927365250111651062170189417465562103955703929242270183708212275659239880339088556331383330720612353021534701649961096437747896488285288278636350511666634919,
16344376605451740606405132794761290532089463266374230766540072518192103141429753521727493713304136016569869280194657712104507271732997105935078131379942079938329750012699356295065683192464972739226188229616343295294811818208676036078453089010778247801566693596775111383101400043530143199048739538158417610507,
14426958822075732816645221274507688166133051384876562626968360756152964634766497539309332635750603663435857072584923665553826281839195697932810198740922435189968762572857255387556342891293805441470292398130951913457507587659459507347748552430954725043812643779171835629676724473813147648209080879969687078626,
17364759631484159533142066080736164525700470703506224986760373684072178931721357121229144770905835456166688394449806723966431023645400373359692384971133286477482745631735541301949154817150036397436890857598856804486603191534455250755461875308428498032741862203139976724204996975552241460084933289842838472457,
17327923260090695125343991568942479205684161233220453132942106333062901704180831886732546383795311523738402953297126639323226908519610116234751662480472532801838110468574019195511861675304130929181642625255559894368032998748808472252911107093616753814542922769640240733291212000887691096788388567301232501123,
12303961967437273734450140037273151764419068602000509446714601240973022432734989158180313798892829833427559623928090006293891171094652585923355862573026899452921089815474096694668130533500109008237515922351606158378058821544482790672856143247595874129451248222310171143593810596715347661551112787449191580406,
15158712079345146011520868519639484167169760635094416853520933237637942406101422541977676221000263329944967081981252922874912770753516036254888946533668150737554235764421063158592536158348621325209311705626470951796297574658732247471235041383407965330385722864923775522309970601677231182608637739751643297978,
11235916967170438845120413895507468321811947242150872455679494082326544869830721018765064016318534259595882034952748876236474422809612312992013954849923589302344743672997231628976824857424622831185272238436972839142994073808298649741760885507017893118183144525666752095854643692238014863243616176149193447620,
13472405330969023378907230793376799275353085614348059651573422335037418168916500640339657001049010483293460598173712398116169468085602676877131496778935128153892051163239356153840915719875355906802011261099341765161552484102585542172593338968747061913369770509668170841234593727388505080667744554452713018066,
13156058654545727643646520571117928039599105302115749033140739133368622150426583056188533793008183903529745146940605714866749687584843542535048553998779536609170231811099355837059919787610952434051341193243686134025714111869846190327920615625366125563244166258009918799442486195045970114733874016566828537642,
15633579929304456516802759594762083505356540276596293468326585919791890518885297008867543282769812809771760329699819689168116868774556579029083191988231779447880483167561799882468581866381498350018774210768108446995109275234648825604216345519487734491340912183256227392287921148147733947930005191353982944223,
17610718174289304896114703281932686368069963422292789670031272502361745825069524463166677663846086989635137869756842561221133668340097131479179664941819273344689353497034261695306791084304622597356999672216574104204216685261701717975212292853908620360964100662669131317193591939531146871547579335499592014029,
14355613080962958591126776043135280478171737640098790092870826987650678141127028796968464406217234249780275411352731939498639390147645114156945468549392687487324921209377670487987165557119135458119930632332531756745175045948628443515683929166571433330773535945663729778022383790918499164790165887064883654656,
16988689543259452747452972891092490297546675017545946526304692981105607419952451794900210274522474299449523095339127056697454920439804291182189011815055516480971300982295676587597738665032357308076262306816226302829456111175439671502403198003016583455549257996138443850805335652467661007667191454848835335891,
12764926996027077224687032037988140251830325333217785488880819690880590053528671420407342801338388780613523294532441130475277699881782366237984184187329497609966267016572506191032056867956476173259463615601625439644025988050042389211729670869762411341985060803890570922682107416673536403619755770493936783423,
16149425090302577888237827858490269853923903939394638194367806992994711540894578433962463224795315061824756482637820432151051952320110086062832645815590733662163839030484498211731835474780403129997956703288582918696808395976202576721394942999810665610284458326941244317713708752001676080603051526165438281862,
12726524708077185184562922126163497953428882323933562162753232720718253872378150217542213615556147544475490355955065632557933205808667409274886836227099403850446553038057868970861806036892159334852540423490264501553889521981684384372221594867054578403469517264422923347229998097920196316440941186146288879095,
14371670422298833773647612718426980611027426910984552645737442358878739815904189947925670392913716301088646805136025805205561582180279225297739427886236294987066206834629212713226570818948653293035667898788829725577263838183086597046506956363919305476898427328190815348553517633626610402679744458143637330055,
11249884831194702117902451634775787279373016203159684468297984654768518522969580370298887065078487658998873906925083712342284564023017104880166603362771080343658258301133228785761851648203972310821982217966323119995404796961873243708957850549734011138949407794274564908311707416776096040321635582741318866367,
14388534644737829011957307277085168848199349502147054180817595597845758459518762638180147672172933156050994198058399537267838011569862645160328281669023709327987023782682449114659330059473946828249200519912170224010642056542013058586023505017249811047499235606769153901339871638637273130124712760547846686931,
12001442308275577676373719901522323101249127970749677099349642165989297439344414374757773808547775347853585747915157171623629855076494198252373197174033456246749487113055240269556281626268987997242147555102982608602203951588114509048415523708357191564838532412976428164416285614603572265694561290214425466620,
17610606264447682354817769033591458596706589027020388378333063195291711544043622195673158607543244264553251154722583585207522917645736088214604597048489497415839221933731714834114314005444579533243745584357884967136168430238712995856370448788273215328089479995598042296377257781740130566375300293002892272109,
14124686957432576222979470166401817674003162946785585151105433424461942521006863441571483782131884813411855972206601777735650216574159420412562820554886273284293924303174986192277664534215818362787550655947360639818118382814128876691693326423409159845042148603198247809159364025532286807387788450362963264532,
16856340759406257833349722533463449369871225186226084050487077284043329953082158103861170335215538671244097851502738274341805009234337077537742937368065312064348406963069192844706482112853140867704624148727032699253226740504005008018758924599453595337463478783981832697862565353509275802869718702130413801594,
12754015971301997200195768422678656389901343922617325077810901362403500946105813191228224848801905087954520731182479179755097011035476039088220903580604598176660872150488543768524931628826922335776100658332502919286540948945246116150630299167926041449107974005368158968501834990222121146209994542101000914224,
16088821897633905969477836953769457846824487575784809581463106831491645222606230101879744166604674722923023605876860644941102923856954952405649762434156038984441088102783062251423424417799417978024992693421610958917748545087457604232817946892605146024794457367761796891246793045580415862507476560791652704265,
16316935920092432564726870091615272807956344651538733319108016633549347920473904609516524939329204851816252397069375129865862634204458675030347816348366119515868047048431045519741562314550122482639623715758089894933565264190657612763620807044452326528581606068100587994075363121403454117320720867111098722095,
16773903040398704500448141395433876613911025110451607904068473829870817245878844717917789056824319342638557247245841639735450836745811395984490372665016941934607485915026955775951382915226371160963740744183629234348877641229104589120303881821336410223630418597126724429969946355594755537344776722368713713370,
11237174799833758864330724557522384474471492951879641932913368429873517265037068076618576200742806292594687981182044869434930494128016773336119296724137892407182483502993675921306787214091504465302977329384480094919574369226049328545822609914316662695038679666110498250432139332553281921963471146527513722990,
16031220274010927314963126726049039866211412715064552697259364899896265270364925223685905039461117469597206942787328162006766159336986201900291101103030085839557992063602049559788201588954410832421393465447996207322342913917512621427711835412816820795167386306484665439195549954985665360744068373424617501971,
16034433465486582562713235785011788548525212339574186097637971039297176989605138416292043327372835664775410224630033164833821142935943716060698733340169123507306846417077245453635473489139067208061054343060483848367012673632101823583498582734583151430225858540403403668839646976216381767187722137551112070261,
11407177769229289160297296870787243344952243062159310808910461236894203154235893042075875860405639676994533812926232947758340506435415038658438535145534029238826663627298444741548842728897046424350218033441861762471159468259427420734390549447127376647478183479538434061715541290813742463632852958275898901623,
11258178898078750682264384364638181602030043216650696775096947266965745848373375909091214777124448325708245702347901436052723610891478057449966491577956340164804316102829613993283639709699063170548372935906176399428873951486306486179193694614089248492209944172226447007000576970937593575553298413068660863034,
15472087566363700545686489635039042877970867998175379278765197130710351885907244462837412150583044085842450752223969846415057971508870563166448630867882478824399790313640314333693856676364257215843259362494113071008473551720551207145744148501691900220218796737110021003966474443274399062524653556235485115525,
16274920790967248549667856295010720583263600577570765655085795319233091799931105746267323884529737236109445965189370601851053606846975066781245153601750899955791274462899051621389886071651856924822839589007535321414929458890095758505122175607027402864296262393857795177177538837264093853763747505146670973384,
14803156151381297379236432564041270113308330605000093159722608101014326972375149743178764371012141161123250687098421620861379667760768161176437607064040513827257951310239862763535592356138885938696967403533395023512944874629690455909383763034121369407773021049415810653961791163774481115707181761002489439021,
12451273745189214077834711889858719032361044614624169203785357926044934040010853774603447663160506828071200855062664165097306937590441315304902604668459038113925865711537375190540499396887544261686108222667053356189690151760397483730037911553661680215599868992182800021132332021225628342008078274875725263295,
13945864833095442840333012430120692195824260852716676985674065748208304236107073305217050020722673960242359390150080982535074684550084891226684289337746244074418741356741486534610654592074159824033974796170682521692434008553747519969030191341113769416684614037431411232677518436028281394467994943286452305920,
12709741023897957561601587622984635688149702781750508000748405358864795042186975874169008912580454652478550474416841006183191906174528596196230755940376237472269926212738775883545327282169492510296474263169288556948367024627405838978544540050297828640455622276758867161476765575484373629513527656903488905820,
11837195478064232334874212104008336536900825299168303691509959147405924933256997426783793025573398841959895858237793052826258852831868374903813968690828025226886529989210184720375799244481598261853586648000971145952194000516472038496930381784217016308908952292708108616517773626946615373493659891596551516873,
16099795485320831430688666717023370391806985400154071208411802235301844786541264147366825177945383574987284072178144121562486920147798398289591307989823617707355351203933715420114183806503608826200896603670363436530205334212685514634271724216210414730316715305331057941811296798691341742688342507471195329504,
17215457337775170547036520477742080383129142644555759043318195124293438283447268502871421560350162870139578593066670937346620006437631763157596387014551859466532005459445950884473031082166217572856548418604115908601290064063132267924160663820320065488854922441691261501963832023345570816392033059418267268913,
12748032644604831890864409632669078662728563697594996826643327082290498631995078694816353596090416034230014251161283366345054193871990775807822649806353504257977287424667344599134394219632342473756742676866593879005167198516583792175469285596181428409501294966566014154679767072565329069956108427240097215007,
14948050082659482700135693286136842046964119817759949823955123217366489536779881971380187086229814301856869895483554926483046453422211796004278157048703079201531802866276618904930821309630487377243513308725024448306799995465638580152076435651767400828749806169927704207398514685990325648467283659100533706973,
15295535242251231819953548046941372080256844765586338270984412503791214849919656868688778658592665908323894408226817988446226431765301599274338692823756986816198454024049351642553014226817322664940407475904282201672808406750292742280381580698167914193086559167110757963285969455458032990430800686422683571081,
16025114586188308017975069629709092969862033284453551525193786286677450523757925130407172921290662347853137721869000821256144629854790788445424599041475402201378900153407451599835049689037270182726752866753747072979571886436752833492953288887499385367066450171723501429981625132885788751934505909833158386047,
16011404131773608359287133065341697409569226184015775993916414447096450892294955809493960690788994288851993169245060031091009674234158760162912626942419521359337894325627963052185106501088935664980126261342256131986437094920908995478249925131587356022189465803455502797830028827147004322697034758364094576014,
17547703616514100508774995739456467964007927761345809224345589972509066559080962591118374569525304595317037876592146910711254109001620965044081339844599324310631291355912473158870680066627782149290248497039341464393565349793498657716484447212742395216244412843965558905183990413496327205704886654604625965276,
12605814147436535483984828400774841093459035351460747890571022911100882970408608038696743289978165508324634945295238008665843957662071285728704101616490029950315831687320299315337613327788418749655934991285366913990305146008452471976787307799989792145817880520688769282907708097476176827174296645791585718491,
17614078991893586540756521449354070918756871243579138331227703392056435938545130244691167154472196572324867747974374989722445339313072014038653333263134090622815885887759019338365687910528915341456658245360742049626966841495967927186911117349088347529256121226258483844425339024091161982209443149523049156866,
15281802412600785585540864203775292299317869802559718595745942859320094799598118801623106429474774304619117419719307807883435514609375622806049739960292155686242280220246269480376826767962635301830564937276652141169731386601965188777170429181340623735446062349382623650714149830017174054402200039834692924703,
14985990799089850176878673647291586666455336440868466215833309498126664272028661156432358075146675840204961694215330436021163058557199080016152027550657992818872291554683732779329423451727877631407621814722907335605602294925496849775294571450228044646191562023766207827059668569849896884299767269631289758751,
15290610275028964903496899720067537381950327421267816041958040620983985165197242645446280592106959564935863467720842164655156392423249186103512057447301620268616603736091343726111376368665331516931789926302221046710967957622974682093093228071618111056722129569294725723206419658020393776542856993017223828440,
14426498736187293351528825850203887607369182415989325291748204321612528691608317794134937208808502666169508690823109097143701954435297972544804964894109208463990631521591116775521778372186714944250311005016136257238378410253367798088415987081666060282102398312411874383938497717910953411144398929540824204439,
16393573020677434249420254096735107920882409546088066184400716610625047117338574530208959662181415745118100277752432516867209255008479969272561060444967284902262754035822640862428610756744817741171692926661733465278272379535322901122449359666983959121415574663506146037703411832412905657731023295800356374281,
16283986242941101307113441737713143357109041286191744141538850440905083728780189574933054132142135843448413904626818055081039193172804495759479047825580439769554676209085825146815487071225466467672610841441711459059085438514419592213283728833961513691723277804921400667806796053273245040881786517923543639057,
13619998876305640457852384660144053277945878679751547247757374278610820342254476031319149162300663426269599632892100225319144091904831725694593546209174695117242864881320317219586040651402897002231803549351954990234851114922687420146436132127580909963049057700823396553241387910851939708394060961677143155804,
15425437489749779898366722605524292120906979577795377823576585941949633174022617942110493431928685546131164688120264037158476131570497508159325269458259202102848087051592975372363922726974712474647471482918624156878050752842044265019747125861893528876650176962275208085417584903146715378358011439132956910558,
12097122570639494751325025312300940661210199223353812760352744006887166875567738301684310601518513215290384468938634989189076713071170760003089113694442339499298049399708424207036860047944020409779666288909138708828623979692545935834553234759166675600809250661085388751953244439536584943841828867932334003955,
14212054372738396018838890138716530225965742604194000451336020057913986997542917447257342426819562972604274232979976286363162775695420936854436728016932235369276424954545058459821089111149604214911415397659452052521987608676908637007571022812304277856862011267282209796181987263748070413996387674603668547012,
12150577591109345359710442410177478315329052712347018020683335907901357163816771685843835601399740517248536494963278652994352737853585119216414792957836893869699108587495140677729655822251260827525208056091048777919942363799230201749379838054289110219696409433621145363112954577087273135714736601109585195387,
16269141988856967033580677683361542199115786094518238549692431028663728586676136728984128604425270965684661197251569954124890706376327375465149147822385809083355409009884413330727439849662401257627482638121692863348803046977607441251253970091792591571398653099772834716096172930643675255427671998762098484199,
14102552211502244929107067731377513046635254064329447950809362462988004734004088269871002838293449248178494264650257441085102402435132582142386074898303644580766744587622886145932095080785958062282347248596345944473548654508211891749617381225266020211343730463849741573017435579666237656662875898620092261171,
14177312710856612230588797805586304179595757639922822203886757588723909148257738400774585195861978820144095199459976473384371526136273615804020239310033277955564419731284176181466931792530735350820261710415233810144224960873746225294822133835185335930403062663313613008663430504317905535572386157891006240478,
17220943542543926344120745598376222939808241468595363200023159096421454238221009310204817152869968773627029114697766696810555863754647314126528441613562398014376222157352042216370046906068479092604247059867785338857920059963745179694977771233747841312308444487383594330645110836925160819652005241395010016656,
11235622284638199111065659378325586599254344953358005313188065519031626609765362908285821021710652362492951950917888896427598621760027880436925551152647967832913164769487800544818578303966141205239053649503485287760769150870539175715461545671993555638025996737090631298216388349106010627125329086542831432227,
13945839356491244494036550335298221411953316779378388911219197137318640952179835524873785547204556797809902575869197095272027798917738876292221042379746473513667068578389442243322203656912866972628054652941644842145871776041253937600390045982937032208757936830647806439642495775153124068110812693674278656130,
11255646816075654830462312605612666949723277748269726493961628781003220294869988518830689015867202868689871182590436107473732452802041735317250256941094671166341704298404936982668513156065843328706928702220036004462661368744820133443344845434006272914070272472454964894129062815631065827479703989756841365947,
13975903190914224459336715460108482754126137963304451301027723246744517326144921677798245897969335033574361747395754046407603484867570613763123014962116690322436021310778792649667223703630609472731915795255660183644400126648574027367556874246831869789825857812759353268088819467454570735609584583665139050254,
15306514756416151151777043388842152266080244463440021622272782108270512395867355150948477313399466473100467038002749676458037496587028313937456978154338640165190853353241750629438175203444757485687497396424840517371167685654412473881965718285812896784830294191033190649603970954918465152133733405248799064177,
17517708739368131790319312164013296559210123364189179680319045355659183247101547342227747393814763128533712778951763188904337113692301935797777491328556720536307934516941416921281553187926901609464233230196340997885213135254261107884177184365098805988098862230801144140037343608143558583528159340148274787593,
16174333649388111359800749075843090770617723274903322958541038287265912340488362760883492909986926807640168566809127731951437697370791253476580301805705784609273571703972004655144925726442097455719295572903632449831424107755176725488271503034204498926660751237147840989331130465595296307015915549375421327659,
13343333513223164106961501812570833731000253514351923244880573064673797709657864739350917717533095738742384383089095577552675519218885464585356391315266284378636626704513695045881230346179430741401786128029140035560958963744656944153590434568173154135222115280364331728117007276761084261936050056791512143679,
11238367699553414394512864987415844605527661090650681096549197653756825695316203622213157672943467488745983002305111668322699057898475185167647321122822333923651418692072238412082508652762129267159923945420918992722151781118207850270587321285856296167982980906402167647855825846028271267457049380153545540660,
14110603262070163128942697632999301056506594477638520051271283841795556953993172469858091249480684651262610157316045034604336945662921858277425118646332312876010230429092452901804778911202362718154796523791826903716375280991277595524313000568565045005655991527686850476079663383438212156893954057668061769786,
15753667325281290952226115615955494218665314554865754818206952011399045518780921436873175185432137392302191615090970431499039901272971943105635501726312587822395409592278267027703640626690833331275500199024626473844286139536329225759078365511764208252014270969171679154844479611533203549862514147342386698358,
15784233514971525082819468259828713604547538219402618041645217456593074557866401175277293810371764550726905150867899999504754167821942454370373082371562385695205553459815941986909600890793294488359853078112900590641747489816118307703370050503697182087693961995050609076627460752510968752032974845354852163973,
14366586683585002820064731213395481934007811762420012143834957863864130540594327288334761811663393208876881901903110622233752245161968180711804404131563452471786183788855477690814100939208586355031162287873029054940944103996735558725151285096864855540004841020365847974831037800402868604390657376521813476321,
14116959313618614632713464281370091183293292034683473309538536500707521863968882038397472955362045605494061422553035919693667591120097483585288455015537285462595482577216976345959473576945107026309825030908327232526370259752325969747235354276997905568007940621034627419224566598598237163097473066622370944726,
16270694339808314441514472963651933464383666599371273706639212137169008991652338762003749983290348974161224004805659432629238426799384781375866339584215732342326814730218680319807129338858513414542660125667979544251898360810503535972191652289106907640557975404564802880099860384337615995404516240565622359759,
13170871512410182237961588237612018480871901071914408839176081551366226187295838160757503178693409775844385681596326481333749245830966207668262120491927881176094687921747078686684601301786718071492602805895879111199937827620585725803662813993482066000475375405237816654365110646465330337693016294318014636851,
11235914948734742721926939309897769583749473296923633747126270659487147770366863435452047768765990737098857588348696816895528620643543381510524461239616504690632790993003292860225495971992815924963662471249400364773363889157091584773840391135705996322522914214272330216432621373880664998954068555980261038386,
11237138531739592732568931332759150697638334010978749349094573849607845951964173225711410148236179728997056348043281127680572717619352711333792307284538258086269532281131378364924135473232578734710392360092433326467830860910350016114595564469704163100442563721401525179660455821994138578371554829693320423182,
15139674020810076326145988771221323558305995591202312379093653220551643105422892106745051141639063262913462084013202296110445272079650343461765689248898717481816287755361550338376995512565081094985359524187489957808108337153261206601508417963613490756527978014481983583833427315236946992439593067794199213788,
17759247294878213881222265985126082733939128894999718711435327254761952671000106791191086210167331073746174790575519349853237606309676845731650077088603922299888293815324901149208759366079019759055845514525829040331449942221358933533761351629144799601669414308614550987866123239032552322974122621079586157612,
14220109648331002157560603851980702287763052229595714982827375192147017980539587700834313485265836242048394907651426290823226918558479596100061284242738134754050614549843898312915576847647083731128721480758033995588891326851028384906774170308240833852210119328989103198928738616067338048144783437636239884404,
13189342929360474099257763759343681111795579915765467579704221218437452748561174643809786765799640801229642397020459935703960482125390782675999481539564308696461786043800270592338261157739472669609328273328167530894796667072015909886205574922881476091281697239276080906952016306450623812282454864253008344021,
11694443894262647391831364491265829056901735943812016282790382500847868744626016987874042882540612280715335469253174613855667315731742630590221364411497830996613735251221784589243061725925765312508074507131634453757821830389781484432235066208049785968854862509652356976277163949967849157463009774711371315422,
17762204722062723159340626318800291757761382047122143759340110194436911454147781423890483863928832142979107489369575802274021125926011229387324041047880981660361495473936919795229801441532035296259522526738068781041447374809091651590836591355211681437069497737464804882834786584382452871939880869612757865617,
17742457047763535777194747209425477780093535177516964170137919929095943755135000287238342442396859063052356453246043593566759436624177661540317001560820763080781878986919163196513924139608665463445904907171779237095422052605129016866460599539042078476786535433795521658218057146464603066540137497403933812118,
14075268977524446116726175301558698959115200030250326701608885304369523685815250935397813210118035385061299100797581034951513242370634949475566233300396517216383725499677506471919401645667546699542800379642821313563754404410613773535492756909379922928817555998229448469067140809922053440818589082894667534834,
13875178203575165680373443917940830890960568640387319361087385069726538175692192474316163515469455255502687572334558211203669627354038277802410336938772391406676460949590025293558010783161295305103716517422357651802611275537303511366676375838133869337850105415222903419615154609503462020783609503035287177041,
12444025659070933132790193123708718264640188960556084038520057603861211016335251613256883931102416304457860683040938884136449499560247813899118051433444178365837379713552898010902942945276170278203522881942257266292234658248106773637792278584133105329752437025259234333853927145558269921778138479118443611157,
16015164274519644536154245245361964037258044689512449906729905458803049451732781738855590386046326583358697989409369702357233464561026623179195446648518966412054321900908144016247851403277362427093561914343180582116034779618280836632371833961867533126411575877440012660973741992176467945537627392079524581580,
16281257993803039485150883219739373595718706653871698864965313740865196923717675404400109390541789172792899994042129215980161375398630311582788110844894686061050539327967516516931823250936732036481997369806575315842964906727480826108234226665921090812849697430111489599227242970348356258346175593997635265000,
14205169269128396027645470843355518381518528531105981491462036914674605552984257189032282756172827199371277766351591725217288144059153493159033377590742257671532497478157339482062627822808676271429927631676931731811728409725581253019860393941207728710240569593173079625955724766842323245927540359684440921810,
15425437487459705539323392731963902997669651252839172525330086634525743431595481489213727430346483844266627784659488419490740120190226256744607141144242546606482196495350796683659879907804431692270090591746602404007820598433309299293421809156606707090368557120067438383553023942547648453246938163982955443188,
16176617188607674685956494502552276205757848309740562968182400135530966618549953978556309289547577884955396959193271767831415073351195844067228892318518483404629679612538151618758791905422120944236310702357112026910865663093977310624495132470116671882090083468808011179477967170486899421615724214988356695815,
13184752078801059445350018291673905457135611833634140973018554856663836681921072194509693762417815104225224575874399004756689885546636436042491978685173606191978207840890398798466652432141903048555193160018057254263996217195832784942930521706614498562501515065439524871648474066588916391748021164706958217920,
14786227771635907763636559583244589816334428457295455180918773448744597635740456852008331812871042819097897987181900819009470698796946504847505698184743475398379624464607335241350181020140243022922560139973809108102285073438949393966505676290595015297356105582030452775271320426043731254971566858720602866195,
12451735656131222243915010471353630939682861786057970484695662951098956226919581801298729194233423137058508095882009455619241150285365528149140917153184566483404741506353107020764155573143709831069559362032441529997966263610642742426576780683528538972626523272443573342643156377945743227233326176349694357565,
14774137015870802580685630176000760112704495631783366173840526538733693050982699641458439216072040779419491125117060053868720728571193782300035641139115839308517370377412152931438007991943700871659354798862727243040036756459793358157296031034564814446294148763302018983317355575697468368664975198340008335508,
14395704464953067112818617580809969757381451760174955339362439048214973269475308713860198282503903689464301547541707373463077526305995278159009955454269826214754987412351987298091129754459898377051061330696559256022601791075390051693992043149627620280115590636751105124219426094970404234751933541637709410639,
14248180813917180953425251669634087493785353080663582253358676119035319846330460349791651921756144611125371245603877080573657416070530761221108998817004007147752451410650222325480659428975984947665118712652282805909016086587448305123879730688829734348927239963841620392173224822843239858690829437882212020724,
16058658835604284881370032363742260146517317034956632260139381755985204514052472623302456865028980357600722479692931084512692463933720571704253691119227436220183356788060169031892196603690675362005208864734077482552001283311596679133907338628438053382908112696527338763505115089206966695260309243646359872499,
16123757480609023959822740840013025567310677219911140325003157810485836886912332171495698628446226271100980220422615515766309458487877123829353579088763162558231944307385718670319636927336959522392586391422066792948367518728209046246933491057990916387444662426816112916135164842352841865661044944385218758465,
14203872280545290099982896199725847370374528405891421695383271087011966806839266180292237142113140337869051181125408201125421934377919092348825666539230539747324343846965564382134672964796962278062756669709032476804690236589511883145256018561572421255258180548713982360498599541482183793603963707312688834035,
16171373606697260057393914415517021947654873260944441999696850000619607223845549259691653174009125845325109275529991196645373461962423998087914334841035128046236776577688027500285341090189115088072202235385670199511967261587665032698049096307623470318282511981172980609154057247678046998067370627623390177610,
14258729960142351009765749643838588390145058356491390918059410546593687253882535782898266385119563922425134459548554843687643621959884965043786918158287895581978937413615498290068482010342961879194041640615300855502442345026796100322466026432260370272534848761146309031739396855133829168829789157280004998651,
11842993836477648911024914719098696914275967171668267579746579023874081677942753951707425374512347679347838595767355123150466754108183244608982547919206112740610936115529959419512603008352287810393306762129055954062100258759492136139160063109731358331780959152831937430444830186450509881299003844240251222339,
14374405858560896987532639254773312374773732904404781246861238231441018929593656042825638592122273699494840294077851669804228453852585777458293604967411481159545489383937773296233630021504456494087954181798134546005952599744645177451434779434377019005126042409199632490559217159793250893768613773723525972261,
16179317952099703764721554775446114803797104654058616543861341502846715264500302472081497911551089333751366210797520413118003736038629653559310461390754180901266167426782735118638716644034021437404583687740064215894516111661629192595731491163738299596858047476934190218958912709703222862403266934128191432406,
15408970409572976257396633793994096663222114822658682300102566299792253480178953636365826742257555365956737153545044207933789352795581951243449510574850329734937833070404180030044728845708530604317037116134796775660970767876227930903881260467024184522309289848314772360726473375328226905217598071156250437116,
12462601441862490192787226639449747983818069438505275401030655308150282933318679885323955048038645511971868052491344287891753061353335775499299072213647121143425194102901097787173185431680378828171957560169347540483489709749499066059780659691344661382271953188839977617064651203445645305761210531196547887483,
12611326976966619084493156050074572570741848502256313776344678738224869097031741501813205136124675369787290792018287293031156780731934852997493899513583480023420502964445850526160937336934783163858221566101135752689291123601940323373449448107649483878788769226967670878660995736205257934914121021555341117803,
16157004776434903821554387285056566465270820413220429039706276692582713269071821820558604222451292409536954947713239773535598486774212543257012771100137650108558540501987313051300810209652378426510236064427301103187490855467656016005790632012948957482913045883579077180548461513357753621651764834224642208912,
14829991927624519248140477377196766670525218521614503270020844460658025672307154853090703180026590987796005053263455990532335728835535024060251982188153705858741278147706207972063724255258828028262558477004291700772286365795632961883899349047869090671603650754714588207551814109412918706788385499328852108792,
15325723482421582402804360656214499939010244638211483824780580203408873357294499241952863787478366531195635248473716154503389345378849058726234795624873761689893142563426035589520359598561040392047239873991483321471800364342532210706909446609685072304285435424310757557361178977694161923610516554761314040085,
13990341329101759282905093623974541623426289902153830637991825593678102021521834447653484728361469396260433109223286632935171969130635560895769540041106013078825690344674178661787382736183503702383281182113688764930727503689795494652842836820637854628002461925522412082453403053564986905284419005708494496563,
17758661367334561811075169076159761461176815637167476996719579917852274614409617291124498105200646660380355200611196996171263476652843612665407821064190003425292974619569513608864955151067875894445213588285378639401261649396686940705797000066170273004451234227181484789636867723814410368433728817316986045822,
14802079283545748183269415369766545371122768253016418209826489877306374078772888609312605040943763155309338484573089543522518343352068011259894427074833597450988563076837431943659536197639848339287565935052553958996009899689661725251115312582192807786466532740709279375189513546358115966007164193744370008564,
12758092147068614990399484894779745268028274616380732984098509411406340189091696242037567143040321099189188982146254530327366252453732450196991565048148656578533689148980408365118419986782933042314178073526021506894894983373667563044939070915566470854009351279673394020366787719451325670206272124413414171071,
17465960771437523840776669559696325381849826694404916154437916548774293325842091298152066767877953117384833297369609533012116103706897568232457492455823573082186495740499283041087239754787303914582124228387139904393820279823331589354374877434687674924463318555851813111069521931510888981965303820963570708701,
11837934833857474040413153003680222582843322290559652639134710062067172358834480722857587030143146273627546021373926000331224523102102214382657994116152400522194404456069849392597686497771223970088128719498316981605637328062866428170324128067047033949619552777879619856534056037424865919776994907213711405756,
13472402652197345726923536483118467014858941562649986715517686991090687240793006957316611890314067588420956810183265860138721161263487154435631974693893482302274549470706180780947167416853620277438565240238931628708882017302104236922406566462532387545756626783742771427621086131242392669185414050660307392884,
13345426195905841380373067623219332887331634890100344949602515420819622891246762458200684925916008771125449286082699891154829189063982826687243582661989496880009087034004878699655791735638474263842387289563410382991885113756356558458647052061489254386816996849257968925754184343391655750854170977921439831846,
17861064221848627117029322163264497504002551415763709280264765524132442876539214865456531341891993375083505736305455944900674155831090913630675828698610028746233635390553220639224956388258609512889072996239635775276282294792146213929518667975459972518100834371165732180313634415527511172189729043987226446202,
14352467648508717769916886457460209364919797280000888087607872323388296171345100550005384839795963410473865340793103445470184288190132192539912746414854553258563182881622611208208587049699859919576578741320982349615791917051569302225090678848483508995243830954100929972588254051180110486218156494713883673072,
14239507835290809834501304156162656771619169515616979719314066016894370472115255195796784235301445135538405252252571718716777287201795201097109568448494700216126472968110257769482912654618921442540342262823759537333910912541320649797438349335829831318014085646077280715496213998176649420451794424418211558845,
16149169262390636544993652252532517165702795549767586258973243527228011331952646144648717194875363577399369086403722464493073163264218728601113339790672990767782017415255769264582371330288278229363022829669448389567415241799494154063761660084919774377063546221346248673565609070772472515086567888360453396219,
14141871962442759926441353927618749232610581321131841901305477283483010105625539643892824617101699650937799713636346734525374580436488833366253428292469987192834032063730488240628616366291409129698924811432769751339229606084667112342372662716892257779349268555728185901148413200803661664814339316151042946551,
12298552900902991038923020250708755548598499514636741499781971696665006103374332946223036460280356234874514864115503819539529320766080813056417417879632637032842840447781932934982548125077617652696301036943290484482784739542117227415649649001338062914477810015331868175858599964228284257501359644180645971630,
14775653204820671354257684817234883114600646615027883402030512573260839631272790818845747923429938325029037607424636690349934281507638267918708300102722355526762734579164820626961244878425991198506373383111790594695266167324531085147923054007492215458600195356174172440974606249092265585216445066429960632341,
12298552858691163847493519431466186941918864197318520663554721152785474875943422970097701799053715453466636043318664764933623721440753576141531811719158460805631712381927458544765167728092739787321137300421620639722873994115766810864673008212938628050918470326148636762831993554523782371421772516628690604367,
14366586683585002820064387144040788516323217249511686202217544178242657345508403436832968400612564480121949145898600697289872069257945499062592949048967152954957485760544691916407329084366591213287161939340861243353127214102855118671293153669383919832859951512268863218955237742902354580293028489936307828757,
12599119790794551812218449029282692057818585955206332788214445478982919815720670287378403064467351403089480539804974363108468897122586126442566238978255276371200423153099613870718159250556627631770405570307294118854112784272516682488500919684990221972263828719977475718058045576841571949298279906684246136534,
15249430804768025323634220281552564217780101801645201346771154603744720260520415058881787575386286481412171398443452800924883816024999319846771197230283364709389368475805503897440497955604087527050260806011586408531541046826888219717091575577862175839310411603285396870132521250790604056740162921546813220521,
17616652994200453294737632417850451381562811171245513564671218493131737548640387281697687800860744023617203514973998620459730581274408041462821276273158041892322030331888207036788973259445672837188504529577101337798569870614110670860215631351209414840219816983395422597684517021604412523325903598135019279461,
12259469568966563217802102297337896331750605035868619440260814564125776307494555916394874117916553213809148579267204766992704585327859477369459287590615251217310541999598374085369517969996633121063024503677135801585693387745281796929398076202309015528844344383501540847832759023441008799652761653592543293660,
14352681848040729689283658730841657258423554870819530038371789474097366127264865232561283197098733106556230016150421574257741323914627537794221187544296300599969046218680600757063972249091122501264164094073400441888758289628707838364053217183830840496763755496671511429659221794316464624117658905756697195581,
12135637987746504853026480974888231002245256274309168161777438574374459741740921171152676107107400848091143887044760704927582446825590284707711859694501820511327295186083510090635640810857737386102406330601582400385055373428109992745824250857935307066259683840121176653718132771065398787061102952559850022333,
11235588129516663695971044903660961024564181776226744530038045929791870162122891771237843558729542351248129439110467342266494537266360431089533229151793162047836609220714124632577476667064289946179656322993952260447297124787609888726417462494474053395381748113258643888870578455671794861154841209323774349801,
15436414193660364328282308291819913561606327540354224601440850985440000250072334090207890426779468699189252522809126412086529891645552226421239303903530049808344909097708405284822631129838258389565763486756959252863615829056135054824461691167115105137473174404094328238082617028401536452545528502509738416499,
14059813003543366709270376128658016696306525313062298569668930729436311775282496814183205617079726573007274282669920281701078154844402357464038279043349439091284591790698684232745234340328274843968790352525649963503018145159947343494112817445517363921689830610579029267633777449846501408859482359254367908263,
17805215666743689330707318723216239933033329055083187579182228130840101835215363446077365064198438118443626200538791456731701183256540027687183799773772179287070245657554031261710207079527017453001799753254717358431705957775993347025146792517779093894415863660755042166808406971958055083712977984590961989258,
11557261281627740752693639050192660508589260271373643328923582539510416744221351591435536878194280715885971993845968040892350166410301837301363932562100512349009693378579430667159451011333349324672451424217167898936564435515514727447553703039404446594875476913369276944259471021054465856534133075789259277587,
11235917328134803626023435673907204002548430897493476438038341655570567758594813811216147748135450895471189197240000030989123691407541857451052344747590446329132607363940379424786911804470021110818494675180875223267667940047580405734502418146256038385384624501096042784197701656126481115544562359436671496615,
14391278376628724462999790686729642093686169773702871421361662666309428217745710075460526459628986264743590418733860689846269890127850793943903191887186360411324626352174983172407178440140118978411480954757516758363022571936487817735165292941342192758369255598293658638971050849435131625103386715329424033562,
14412819777291386293543411692644912127943107556924745464818593994936932120697028506726354035979446642744253129603360838047186243857055484492382540208127216988846576719321425630701172333317081813301990706167169167663795586063361621455339624633021365224791857521278963135230587619010515548461403665760145308046,
14140722609775921214289520407376663737197402159438120547499657983125119725176301296194999718549111163540936883831592401143299142736624204792037111023785757087880446817213862751573587639541781420821860918633109554632607441580112940261942287287087153849347451525161584297207208836207990234052001359264972920582,
12449608059952006127110317589171854353120647330448080757622984087248658218184927938008336655423612809871888929790498520431232380723616414411595054847588557683205829728190038411221132724741548365359518708613768794739847960069704648238005399723807086346602295544656770330858545945438660379995286821120403290393,
14234014344273184084173783985734102354498923289406993396676370044239581373887604729248353124614100753117231277411810976817100523605375845796142481307477525131655063606733086294137409346171097599767392104416115160620842348751799659309741968117252774532585008946776683692087892771544651270402867350208159678520,
11688519532371151379912147506554947399440802402233009464006659394424046657205732853407600090981652879879722761411162516355811888093775991442156593197785918819851746824640190366240344408018407127160227675779772655032802074999410564121458552866135987920786069032085833934081501367325777366460655715030065420019,
11540790783145248993583512458376334795433839272204216945804939495169092466849890588392327020980009981412690888248626765042337985852361182533777499529080953799672567787062493229992338963746340623287429613370346069417460144362078170294896117143374054422214016528847080098017146351757302993794947731236453527663,
13836876175761768356330390147577993171203429005121052912453342652865482360375413821545530861721404150146222328540755668131348265817191635620104522045707140074967221732544903667497973516075859567971370036961447775215389958983532847637120163369764935035764256136120373159395021564562725129581254239707117365578,
12295422931996482509196707517827279900104149146243379807407294249248429821606021130634948000731065255494751350714157940027530270812135263505797739901144044974679948805033807177125677965893899420147406449929432898314907543076999432163846455731710643622109767567231012129842944866829768249306799009694303360016,
15986945537166953256009981922199850781985531810123791728814030826936074597696599793144337046009137319782685116522473365683441910329694460668390490075277987708042614621156281866689570451484310159898995062881583796530145943038189813803315018929577512827062779375306187516137773023482147875798060226317351105601,
17762217364249654255841088591289736322411676324643278735893412804456252939181478107450963331687897064350720179560679602330090885950461548666046629088925749841635887869352766378790996356003173534998474354468162032422237531554328327068455995969751667846593844598871402103662112522589222496801182608523152372760,
13472405330969040674634345985835967832690679259820950366232613834509375076014824642723794018597040007112682613890052372773151157652602905391432116313926014241004114528191601708470670080594452463695741096761039121157387102785132593116983956349742333625287409509137487419302561528833688877779241220762792359188,
12605993596074498061672570105598382939708412330725983166671025347546692153279836520366251745567820581216847042075344549305740012080379881749487021919263271418585846932962792180198281083148910811931369883955030480285850737761034016016061357170017621242616246407909609888874550184087254385314899778011059656490,
11541720138277508452997486191886702643145780157706325385314481090832995303894400349241150824506184062155143192669874417438517409756016538530207125951595452920242610738899929160811747979462910060620408193428858621407314549584757999311138591492737882723899653253881829179066826482632385257331174643263113847603,
11403775576527431285116243897848212845982802991264953733084604967316974332022782945602788439538720602845823507872833080028264311718889212107304687984247551068939452251985343032985129785011175355211428418984398323980948002085585582281635160680557409888956512934282276071528893449092153092410348897298294289714,
17465938537433856428203562176223576001938975682914693366774051811995413752391893364054158171993369425560594621078560212765033570954981642605076192908045477496982670549621125946885815515745110654915642940924402647424138400599674289491634754106088404469595262737300488429832462049844742558566603998747846483969,
14413035775265182319764419058416170747385533049338968771833497921639968051435397772146078668812990403597035438866309511080628730223336317254128509035915643269320745415732139807395457626379581660706864949135628930505939788673535154272111237406867614897352952968377476139680970671874210203296540929646042166941,
15981454732117124594384842754999470519002058276688355707139102799115759661153127235850573044045805635304892797709765146119320081330693587619206963627344452245291702208723097008424156590516626257485583428875452267589916133400707914972847860283423164221332408095073065664777758288384341235480288839842850305798,
15439160096347942452080007129151219582772494304298506977976465207237625160233187363875906186574627968597421531226947507395751980732317240192075536570278149215035590667552737610056927604171297727138877777025376981421980277514967560934526605751562145459038301836559859993360785381717700533301190066847093294167,
13496236969975621079431435294980639688263779085380925185898807337428412581925064907812629214769592635232603196965646227644288367642829384795685994187279494637974160399727459539294950915079906775312905728342287343346872410509154610643958636063480149118701152851682103246961785701000257583660160353696043286958,
17465960180086747710585875303602773393873793415200105888007685986922682501495180365476415177371575132793643236921990408382924898519104448366486991387230892257620786107170128910419989742244457032078433963709790649472136542774546157467150097443451099387173396956325288173266992737407716169979966722103272251562,
12047751069941659951132460946320561103462544790703295786505472811654010831392406058580869681180828740611047060406016014326652066036847920499121050004302596712891766258237529215299751725249604261720088172640385230638678455800622838932062224042521845399007794356333116052082432867449102807611842550348496590110,
12308986610642689980401421961127102227405467960963590103693927030196192236321074166935457720401268473465416824522466817096874015931572322287956674599577294021465390744228199430604106506394678822088618425110183814321574754363649526768612284051015979334985029650465594981303636762294928959655811691124230555072,
12397139231349917173006862509544090403119929103446328320042256277799106533539791516737337057293354617983301958632221880335194271532355766234798251358389896563240838193906555644719609134220744836309270064936066665916662863603307714951951433427477655275840586166788849300021681222048694775490063933415441491666,
14250733950680147312178601446833102264591347403685269754773793618877756506234018719463621809000121689982959100324419157860271915241718088804964349541849472735688760021659251091397898124693610918886029201474373303928742680202100650093329131235092475757032413920878009923094138815833511291537265262654234060282,
16327912987863985655777090948153858103795243631598498856990462716040990524381090227403423787896182542959302135055823739249881420999981609211607097097335794927491377830251446309255772093672006542183366173307176962970780400705242410123264961660834343598798823962782896766394998532184282915368178970135918097452,
14124067945742762725294403401074396762357601858065275163263357686034144823434813271692973174889240967172755843387711406242646570269304504977220531978176206382106059961879805675179777880958417682390179719393163341962950609606081120338026016978712153966691478335324750928894089976033989104871661694718672381711,
12146979240077163360812969409035620002117975393932417415552671975204488826165609301848178385448856861220919780746472665915939926169755982736145064347675241392915830083357648165654952189036710708156174612322494370761049434453627079549520285749951587999980911299113283665255929821299726974858122269069865481241,
13151013845669815599988470656023859185459915232889298925329701848323274266660005538898218412673802885654860705358813242486801750844825997102826051755946097442710790491208641661300570497775187525768010456717209768527987743442340914573153808529259603971852465686870600637788683593727897430671445734799214732312,
11692522956145700773377231552015244029932598011744971965637811596915152594643577873232931494389885932522593678647474238458025506909842389537230743221261550414364448516538324120957793841096152847790218909160709858646761937921940297974749020634660787580824554997133121382355070389941097632149993567287115552518,
12448129378364497589607341448865497598409526551736061570542827175405014819512383363365087581353689872270493904500181552679243800240612924260857043120547528558525101139012562312168356632218816735131287388852675771881160741033081318138948746866442665833429358035360068966355913099614424992175613496852918117551,
16993923058277637799612806983955446321798561311561896084804222492329643213531496236501193010356033822800648196316274217560712767399746956730347390202084515616478454936083781428847680772712800367303875931720526747334534654646830622132975478120339160402243059768504907276028659943559908801405008020587606441993,
17987128082171243173812096720989301849963582862968590128252889686738002467774658324203978813568624113940280454783074820839254344036608487840150813169140296848037689281065690652341873044943375427597460126678607081977653858873563358731095191084879956017934034918143513154209066287984865493335640635633940115843,
14099985387090403397109371737903880853264731537306556955693581984466437473670488300988978369726079397365030477464469179116373805031979415637044857999580606894049565249734201815832150178338148705875895134331939730369177498107640615437167487932061423540177659593245923951999483766451842397125130799026100006969,
11238366217759833662207659780002793793659310991218070009255983581539013575216214134215295310255984021194903653632679127313326541821704045199380087657081688482121518942507790916181003090827202945820403439137311415315091457903453781821851022281802855106815426870466984868404519729928874429512722594141641636151,
15855159328819488595800284610229977554397610891029239740107287099421630503820742385801993532108266148610616381111557610446937372232679043713397100682924157825221032730868047631682452564095406580027664148825822980787357925549902650846457559716113825897968767127686257059723757142376520632920931381806724341818,
14975005432285289219986253926873107079084877268771251560646105451346465800637756919910197474525007760559005587661803066635732897915522159949335273368994105920750742613656274846225808698240553615734215784556746354949195684386027553071066892068226974463162108855770327176037886687435625780453237463426605851069,
17740120295597459561951004784920512846919141503778130417229452182370586159902849357148295312872201558260490287874343733020715563293978324935229187814445349295887386882254964537854325330081283755876557146832295220014089930608123274215285108303061710464931261299163595622041812510838753795541153862442092688301,
14290285112200844701177398583638025340777770067825424122502718311698991001071924312273313375974310426056288542126064787267149275819623249815132097592446831814389592646332772649036554458058331174362668354489013798809722449147403150177923369506582811299517217971200972703758796511114804701337339682657512110541,
17462410720615429123081675379556486110521231438271583238385756048561072371129734871549568914894336021627363729268597028048116905839111701331400478353374360443064227909424135125795452774001451411125074201041971323340396345091822928318444187694576505866139298682762237216642757134080233562846684428242955912273,
16308701454765457712767125631056233934956987851536146166610975910433968455365578015080266546202305962686454951649734665106540630099468314114536975260881782928953520467990700441949760106984787295703454601492410948683237691629448865752519415358790689819712256123082854397686122791768817081268806798834067324987,
12989577572027320228043361968394745579359783342144876681353033249782554640310959393495123749471492198530454270580881299606952302112747740375324931014648204295210125938228122485942716508025334545343902728020405764158737460019302417187143495625339736712248361297988782101105701974012647437082376484086043604735,
12611326943317440573804422714182661130142224638480746303235489017179291183164059246629678371071191937450280023989695925919683601110173760894927815379087562160023411060929059435086423396177247652052944430018545278286110809694036156935096187645125666502381692497965626897811506782644674788067685790341638210303,
17175020037298420331641868730937528261058419600178015048998909231584584639645707718444899739708796291477401179949775982609380022917920586454961434908148637933888761626432764404502058525261613744429367778444580079686824239241933791731098714511754928409836575791865418189338262168667473721492861238816618264952,
12597282769992725149088465953774886444606312147874637938167850386273672259028611259099649451037786840766182153543901276041132826466818868061121575958159969226831238319027652693712845280771628606549735840772715279067080096838347232294120369910954881422757193512746839332588570378631709806703076425510028521535,
12748619251260115055019348498812093192546762585660670131665588970333954831421544161265067417799219197648730272526423971596257654894136434866337909178514625910420584682191875341469584728130873331912006831927942996208556291614833939414368623136018467743727201129901406989216417965086097161304718043087281248040,
17276176113203460577891268510500256782920844891477156878913262347185671056998211345075701924189322651040407060089402558509904066328523557252713069874815344462282126218421782508003264222641574376890126642768686190538807004637530899457206690724300452571497850384422501607460274683055368052483535436903776854628,
13088278153485275371855634219347516137585187170069766402896115115169791992051722725998330716080567780392066112482544914461393335986112565179266082614728459652950476650122800886619929581204775988982818774995037931614058319655702437823774166232943771547132269555734120771864520874829339655284901894857343115377,
13489328372771438850139468686436329296067178417930231042839711346051882287495923538569990448390079824294688121176993668162131885351557760624489194405008923867881498028552778516450570213023748738528976773701472562828903272612748952997916724536285029068563435150199826914479025866164653008816870717761024349954,
12462601495832606755008159742369655364324763276596586941631595880803718984273170773279016780236514359943393980881364466820190281539563289783526443839156192159501732478008355467715385336217484345457750676901532856251311688600851694520861886142696165157384820077138506806645722903758031122818975354601029723856,
13944120280083306778995311839783193393420190315094853591340374068770164904912299837593590021515795498120061461726673760416779736442776342997671065873721457381741081291265990498317490377762510160407763834064521988286092004582757221229686170285073060181793532177277689783059529018173991800548652266385321089179,
17616092747229579107500303150323253551530873455964069457020108768115914695540507252904050229282798355873477986328003850236367503933127507057918010246560132363934870760036463782499668086222553738791481809298194485749623168231002997146604963161244253791210757980146691302347805575526179616897236176885487527588,
14842715107538823858061333926103906982889328885108154190734542440280438004542922986983616492229317519325350133441620988748695518975080962454652530931719828877990580616109856229570252046949943911052301602405983776449764470579684644607266053378440270090359285160215579636442410506026948919844491007780931559642,
13926971964647217241904222229183302423796660243546359148877230104789233389219425383023795611207476644930848526205553919863885100400347813458140386637739236772329786093674729508936385847793316928622642670349772232434960574621897156759045092819130052505222064723282856722629089627836502535182984565383504427231,
13024065290364463566697871819553695560069842306042778419531898978490489122637888275164534241027283676890134785238494639937885011472346137455400276597736519572437862425728123743436920825156783008359204230994181493377470717779539367680459052696113300965815960395995102709461730190114210297241040898691839195249,
16190288859543458379277661098148084027419671989013101883583374823263261181664675603369294550161111526716355721261708692029745427257002361852984222764190924764090767484281315334828478274994427257325907334525573812943016858166463971853667860578125280770964072300296082825964886526816811278014966882225676793886,
14258730031155945934278287196402539681917911727219019575651536676433419959816219770031957569487030976964156796172916825824303263054293786327510303104975492355812419957738555045032245259150343252257322990579339846322515331034857133776967258593469594666665095452640179845113330037015692362692657384253948651006,
11867442048853962229624820529731480670017385210042382012454696298516321414716266718004093094645752698013289663215407467420210406321778746210820808181822105638602789174669641129235700574051853341407661337703881970609740247547559367313761795542856591821093024823335703029227151849172465467144241803621774141202,
13496236907751022037740020459306129731717958293976132371045572308999081620246652348985800381374395651328493035367060560159497916396437929208237664239518654073608403085923881163718718091417084871118385639012152772766801590762570654490647088734735591019272697670508362551153051152091059766156852478020111549847,
14341496739892286844901636852719002613044950377976017689056489902510114622091663112367588310947260234596621823285865291684791337482127654672196403660120907660495260628515584230821209989996554508954471261183022208449620163276864241916990272498887051534196790877950076448028376423332758321383777617341491184058,
14188289576389312783250146890475980196739939731706897887037009495545983129368725551288312446575140578339824284128375994344503752367769641228719823053047928247600385613645783151203976534703201658199680991162071214195569442382663754528915572858346904153647068567885928273588953701808012988030701474842801571583,
11246554504275941780632567224554662467868685472330265440553205233566851442361806751159040145697275896417702438983085782678407925504354173495359501330254535677675953705503855887465673720414646520136126342471181317873714052528394459535623512077202357674128054012252618523581730870829100831985862854605491389840,
12945530417067119395434443111355647330834771269311839529903664042366200839976059157138109036577293650600964199170398712957233685150576194579426733724612961602018796658291609907231410092120278635744213524956590577797402079322378215830168142001177312864083223228880795377348238640713815152561438874342641762448,
12541719688683101780640694405515213055833688494081769889507137396536767549024572271429054616385080720550979774917369197121448449625688004484639047321814660477954740872907402586858985092357977134677446027557653052032746833793284949719661790567163114220610193528714815350918634286263362995791177882332194894818,
13917260749306157594606635209207657567268469547866884303733057741380260995466968713456842678262905581620711001027539751628605957105495545822985392024326605987807175863506807709824077900688358579437007440011381168307201758489408327392171720775291131148822811968897704588000305156569385098544847059219285844621,
11815321329568699886879618149226407149656705069399809790793979034312944753085252758898351064281670323755248814817200636090738228266904449822043296785688996670170728457744404668346618447375259625654565556723802736183487626814770235761151743313973630713687717802903477362610123759394053587692853500145011308304,
11235879816530857978808627578234831980850451094245312189367612108307770322637424225378559524310314314639437921672859043452805274100532120368714091662755816328134272780573032438859958257459256702932655056498967434534165953054395402677034383252343384636144615434548285721229078401159572302544283419321731621305,
12445413987958066392353192560132597581637048510821146053042880260664119483666306027765483499575894234139329367502806684508586651507206688038977031664651796613923965756481192181908511723676022116755283498880593188806415290570574104509920322438101539552207829088653490233251627578217302131332949963549751888079,
11752226880713509527298647469417792409114208059270760166616438577994283484089639952231455615961610949135874289152975442945719222194696109450500977137820799614975654210691934155332580022650417151426384949545809055686724005460488200615630236005197497763793586734682030873747717376424435547737899574991703783610,
17422145348626698854330832727252606739812485822967996925049920695174943530717374672802171369024098000341067398648415039448707373470942386279815151653130371251645122163625625024187690073227178773976622710340831689839288381036898831678644533054199024779019714289000184576423413411745634514035575685748112574971,
13066406755665487178842064988626953742455158450567385414707101516662633489709911376084223242556607467472037875128487657724327760571971649490611215637357105323555110701946995251722362089879251766051039601817396241634999918608530292820042261673558675173175678767384031109982076623057906246267932052013103432060,
17177642082895023437992642891557380953279530974799911008290015502475342313837893485961687922579191154159816407617956635736072727960947782518828027890767052370223884490845816256525661838803503489493095648740966181895779351876846894069276559391638238199844405851634064520220925005653390698163147444076235342859,
12279660166617457321051540125469830861666197863805949972988684194729583290604676498931116673949807672663327637456470073508592798704830325788776666745859712675614363685676484868595433889164086195270103982268557422761699765906125754729256091772569915809928032702033833720692423307291876959459814669923234091561,
12396922927283494029733237675528839940237876172665074266163904029801681750789178555772450329502487145582790829921748669200646539178445889746458858603606226899079804712297858286649605871729349840993906005176586392401488533158472986180028812136397784895109967298303282054500306555961821467964672702132789687095,
15419948015580765047027402795576075752889426970926548617071295836468449380090907059165990362183898565354534570266647530619205367391284177134092979357587143975459897307265364903918181667089169241046205452148197774048160937019131941009576781089485980690306214669664685144121281496010374998637336331454993581131,
12904316957293704254150945864874971773689111110455885619741922035478307612170348101053901917413704816645387664498121237333625328650942820195086335838539745106259850691796305763641361205343800511757926706642733615198662374239804790169249260039402761068374324943813509637701629702632477213898879055281090990466,
16179607483038076403760117727170792900544712241761852934181987683314176105090578633044233216638723149551532360101708941556120797945923592890912565158221312041276081084630853713396110487336449985246560524590074435886221696586690288597197268846681334319762784970684034232111393064464832663184707183219154170621,
12303754458487390415906816793874792733383051427563065073431953873449636142616993027666299910813741322292935076738599744092069269947961343298007593097281284862933046714398470132345710882291449300935996886450950044515543579610366265859858059449350656693929928966979197428584056879549124205513926096615170385404,
16028426771087658665070795490066920548481210663942499619843826326040631761100572431278271983815269739775218886778427595524173262406516463172335763283789979015781869785101247748304833589008570230940458870718794397220189014954357949539187957078737148115544737184689909002157964184788854116592691931133441340712,
12322856232235271866798072425113090240927422186925463764755917176116245924178724814142020779555575376398254186197647302502728068787536914868656763685136845249389836625065920403701232480366133827642487901933468089591565641698194052705552986994500650802593978242248087161979828059337484049312384469164309434980,
13991305340883634755962853123469267137567183899214511482595433251733995390713649096620991508014416159744016565672858228216281815513492990521554362221859691836600712237596901342148529380800240044983983825453610612018690547753878682651912868889323328562077073852391737229172921039080417823878852620110973187141,
11261957947038864685090047227059524293560556643380267312485672394577619360201450345844426902077116887093126027668377645238371945044020632193325981929090490722251743662706227768381194115032200550431473062372855102845348335113546988647115061805367790433471572892268738327327970891636903652382216584730963211560,
14234014264615209843789929789835297208339512253294008369492508544443817669899117347915868788459477486662542637124697874680914077901750557937653481347483833294455896216114569855115059750082313352799477360099203387350708607292263999473721952989002037080117651432493575323154505675087642792177157277670998070871,
14862507735929731001582407263013128283832853333764734167812928962202725852462717830840894946256082175641379021167984614179840735484697124358017143604074199239079844001774116673457835696757905912644266417361275082238211768689780236715239277945068892690709573738558389982887118835268581088899863239561382249039,
13162200967804082712982238581614142039208192601025094199226901449971659574643529980915131882675482585965504692768068449761475742390569568503922416319888831157492940937260624004834222161555636498638389245978648223593708178369408975891232841668225085636551819866604086907329955845702445810483207381055349264865,
17762217364256080863193648566910010913169434500188624615713346864838893407426144935003823300091604703873106973423371446501649642399863160498823648228517131782268042806490707107459941222038304964411776632960779582148374869890889680989155900229686256176470907214956248791461030901561713686370723827283483927573,
13483378918492372866371544379272082136878541489123378864378982828683940876133530332916529888454613428575864167626412694866755123927004076411410527566860123039837586694721258142260631219308809486584407236174802426096981492087049577344517136160535602369537870831497666421471371126424293485124601156325527508628,
11393664048199041473911556622123923867163774727555756874300465349673554310219345297273155830743164884902172283404330413112283308136707629818554183572690751873012345209305505651635849296409220512316942251808150436892168455635542514317585502664861076977914796973538353808588200865154585499098078273361188968236,
13855208766222100524959122894739429646972726467822877086937113857221128583256997652808790415288044217340595838181450572417638748864271754721907120035770843953094692963048884788370045795439643390194807718662728600704354681742644556399719911509357855746076245402839062888279323462989318406191814285053867487945,
16044938834532183769417615105389389262626101461679481718901659551420275914392517720705154284583090813521892803726700026676717259892571951126720155789620216854004472570561020136126958344093347437745310643291116935530197258183408970980484210304167163818661671142512189939573332827005815392335303747037439198551,
13951504216616844846469969714626392470815684556787893220506784859894321618366877101731311625795514961041800546594361400731599490098670785855025909883227016437142393678050229436426606287084471646922347463623598752205198499782031265583449453001370433778582822700212136108356761462060988785045743101802438678330,
17616092747231507411741407647894263818293164900678130035546303083224500827747274678681791876060574627335392362373755560820191490610784514415214537148345361057649757711908120218006329951233828311740321808586153605787629309411137334965275883394936228191242109405526886884522372524761465533744656737032171459659,
14996407424812079193519995518932253740118232748726187709415080747395510564370017737657472170838336812274386811152871347316411659805958593510775980922115623060297544187379931612225680351123396382734013005228735935834721805803495736275761990628690471387563063338654698299331068430964424623593608018093103198426,
12457372850022918644422915070004324293495245906127179420611190185827299825920907206454916050277866586794239423953615055213730894204895232192218564166590460131572591972401266442542991919916328033470447462240333521895652465354079179460351483582233530195492494393275308707971866709851568773061485715610778264492,
16316767283648704393424081411143035055305552849639500449707266044820225762423215303855531507409508081266070047677059916058124606780618882137395664058391229335460249166475919866794865043903145973037765917457397970087967598183505293832897936074045272176881574843110349925110250914789145579866841854040520520980,
12416125031841118092754270613801576408011463942576022148069252031103034336061955131540683395682875411122850223684274834922976369273181638083032947412321904187197560730119782504101183892161355702295473696836033476712308458845058000519336297552158687535575138055711914437365990455703412743170507562023108313965,
11694187938896298043309767944099186939056741605789707062809381834354351928465481107641431837606734321388448989576888911100681046001924193060919341348555442488928444223140711272077284115783624274017884196423863188411515946118793223811551530995149047342082706188506373149697745661233419863713820703646386533452,
11545881074703971664208614149108586423068725655719736467101192571827146152455944388210454866545278407986897065554914142330463706407578876273103567535891344279595472558152169750875818233461369523253622880439435032700734167648406479014250126576563162035517746991659594843705040611554910370438072186430888456689,
15688478138970794609633547242485107411397321779409482482745652698953930612289639008335946617710940212747126440624158759350691847978624938121556978592041405808746049019630915041313266116761563589062583217622069269845684823606541190246649982271628360855996860472630579952682750958072547143147364002023786852468,
18150841553892737232144904331649708999841784141056027340741101368338519965444656551804120927072895380241681858207425100167596574318025095665478235949104404473313717836920762099984062715898532184607903715448880777921335434332612228570734505541935125518977693172834884919315692653268558266008939662458103218509,
11546285615020485539831022528093691623513453383916478444533944582784741594047116336371822095345009376479733156023173283231678480074158289887956712060353258599916235297469665103703596347295248617320826056180384331653216679973940465820064447311803191845823574444068933281385990592723454298136498637475954237449,
12119584800498541378528383221877318572548552851487419283353062804922717354838791031959328885120189068516611480201806453391517608736955328552850018814491074203151694443190464041491776800809860424156624299338327960805688071159904428523305591005903235498660313005438449638004025898084462814960280423160507310196,
15147914734868299849904596616028461619558083562562509128131181424761729561003082147547311883133209490471634540303850363231024144965971962899641399212184093593523378748865103673556356719315865350927476816453818113827979222156926978772370787702092178012228297227015486485170772715382021140432155350125345592775,
15734789973971784790636321476827823263439544175173427294772858066661489085052798607440487353463556816881936495593208453751775890840212315058277248183461069019016101975236857240854775637455990078318228735073705311657735798164590620562840137403243347819632364091253693557953993417751007021601068901692522311910,
12448387210611424429485259098719009530959677218132956341385182528204578035934890314141779087574002549325044944395332116934397006673021639070833859575466097040725923576213550303282586637443026216902124849225999493022658284048183938626142643690489004148531003910511867848692858622224797991804602423085049725802,
15591787876690461339343715479059390626186247330280827833125620124119926771485216418716640110155850902183087448954678880848624048618729526011294588273963693845229229550857635571546771784499786841143238499361610472733813353228683293629007798697897215115234199355319915657872390670907494190132378298132167073792,
15281802243540068211435944571490191670465831355148557880976946670233334331685305139217537449910703737207084446071850320731938060202082197108643601514538406440477346327430647245736918586067501521554181015490656470615204913440285683627657030619449744987348636083025700438110380932107766219251398580149700125323,
16204512022069481096272556021844394439002821940049829117559630765943189348496991391697684628334791519423634820229072256822884167454220528275379586477378125448471272625239890423440408146520087550511586755948044885512380734969471102836521395675925010456056154476533555948628231639296023591727528831719973414866,
11246554514038564960407252429050885667275382523169737541898818443462862192808508448859984262842087660123331899337167675196580805036735270781909904568530950105839959615904902802187076977599692235369564883645325383014538786662066182231939840992602805585282717567198374422251357516592653795611990433053117888326,
18379638873722437307336995141830686969751643708824586803616867783166397699963956025235168638814199398488926063945522438580106284313615616081800397009279599723318652403396034476042298608361261226971290843816264604997405337670071829166105388450220328915855289442011877883778985761379010473440543761493014415360,
11403775523553660866253353623935532850222979955089045036665203528873642444681756679728298723164300366982828479757379421070981657010961760585415946603208428152752932386724162841454742300542844552256487191951067079053099235847778830878873554224378722831713862066028631697288231259254464674206118560709781791165,
11538454133918405168590471537528621803213473709078115057221444431414065382244404632975642095500825651614495985795683660514966820786723127924515786194697342789446708471897482506887460024549576214972063282255430997664865086945191739631271081097729458860826313408959221309572877025028771971913397463860908160265,
11235878170080594011812833434787607671561778246112510107052455385797129735752806272026359405247109609761367668928239070578868957905666190508885722604578863553571755699762566254287941000469734214146157634881400264204099830283670196038246266823077452692989686942889055921415268922123725741871824894625111142781,
17662945151049827607209754282149116832563536005700055758637776635842469833213840330311620851329908026843696409136184121644839388887990027545108299097765952494450432548636193594406471980126803650152646427740731065794415088566435464424120217834405156661019271837204895154055883419009966655102500153082102438259,
13951493741928849848685195811841288626550579364534741920422919892692623783658722168068612440937971073788628393534576661198051693066764129699810524766309116251158805147046937896360093657702189320294041435546015402601361860390266777351059941325597814403405873015340797243340632855909486976099726349107382035962,
16310759342471721564800879517563699579154559729266329947933594488373658675159620159283594375139419687063563534885885628046068674665212432117318129911032692830247930777538155984498502251367875455221899396732123986769027801302676448707517293812932941355651544796201812092061073195216694921003635395178231280402,
16045409733386166494161822818698447468742896261639985878471087409056619726680171958190058414154683071865821952965351297249025866928397620925636855951986513552401751965688420586187235174436427963094167100524827647085905894601910651313803557631596634944595028789532877299677566484923063569665487629134549987748,
14785366427139204905034112897294926349922981367210215769380401634525159407610702430556453116998346625124044896327096656684318857642309923777085468116094636094651892325037361413153961294257653818549059018510422804238490317377547731672800784982768029282988098024441325066353628269983196477701859864992860329085,
11255647132611184194407681270671657508400180259609238814807344546382872494453200945970033517026586514953183028709453691042691266336154531586048497497008602650629300238080086633899757454849116225027190483042343264910500316933014633100839445734077015800142738204000918501033304766958131325018219215255161540669,
12118850456394918891459236561763732908145240958048913495519792367495550126998924221824406286308747023469855897654945116888656397302053738264207158412958778280610317469246018328833441741672309537439257520397600597869013179576602518009156923515610115680842760484648104842372619571599478726105596697818272707851,
17618948226759918703784690458575136214292066416158764823582287009833968825377736282912436729928150710809176639679374416646447154954559963488069410343647346419643356511872745169594593035185135389393408739485368985353323601606099212936086214480562489627856737192620194161101323542108111716315718685528031536096,
14787888436843897768451114211366492321386304650616698094545866794796309425490587871632663371643444171934133745781393055882877247839802054250195728919852775127123215933368004556015966663705064405905023450528498690420559208470434559840971079116429562877760472105830385874681471982406759969851292822277052981800,
16059128394135036782039338666398879594807812804063726366077854812555256481519531837003492496939001779975780750041593500178608124771374260073790955223523620455896070996137836846772229194431894945983637294118003591366129445637472992710055862002666189144468771044790919948376335957718711381326602870096759574919,
16182097393678332107475423855501745454517620821421922344642343057064668783766227286143842414137745827293064498408796054122651150333670857576702185146077069489877815290810804301385076747585997916300316595329034013980062292918320865245281512711447502222256236015811408397299297584340297653943346666276879959170,
16311421014248196028700306393903136873974887800334761760008663818660271360239634532562103916099532222861121110153538763410149336575980235888473322086811332731295178624983463937684196399405213489873229468384536905251673897216051288814072584576262443262007349013287407377600699671326626605697460684598293927744,
13334431856407582894536295524892497711295448143173477062734054676425490710068193225392074053327459857289862705944259043401226455507169819463157711315950814692453554526469642739783500490149024846591821073365238378706345197956395924121584755187466300087086694539004298330326075459083515430797593777315672950483,
18433708797510160394959796193265141257949017055839302443124402819893071696074458253098665407183842058030566640989049809390545860580737934708606112585059878396103188723158256244816376450550588121883754397256512305425561397313005440481647970670517411548229924094634388507717619840600935967120497003106007748819,
16204512022069481096272555965313501497841559660398478180262274853249206567922441517613712811002155788300150499873021923993505845818586904416479374394687940487524218567667526701999567887612329897679965710225118907404622203585839967792184592362471311736792412498226915815391861058343422564527644057450365200606,
14110791445780516840354823846304013420815263564066670270729293544672232716700177196298622004522034054587026408725081567620939687464879268572773352509011977668123004668134063793817801651198109152072470234413219166619630426238568469502339450680376224081803399868173167938189024545061841308857077600016720045894,
17762217446227434088278582700459100291759086687654778680098938324884912175897153087447062470133298906880022005395254997627166405147466977365343929030630927000090339375404351554235813411693787953990180043877628655718797834583184321382368055699941909538992919043534029689121700487458301202534325301630224941780,
14391088737622868323493082175457646815164260503423304614006988771015910474965477755610004392500032135567623229058060414919349096097443241971350832198202404437796866118859830767043532400276153556680566880812104522315839752531726533750769639274803270878222419498511978630693464272500878415014964163787834714692,
12300405165418716988184362609239387290630682668831837714438353216334434970864353167726008230064387979655426592646843292870272864747482791562829116648833674585811760001141270246994157332860229639984813318834252656257240283997392882257554646067697522925298034735607155612779695671619718376522555545091278624517,
12454234396764360905534365300694002979649479781748093664182851760201459387802839655153967933987005768056746802308373395328965715336421240627565407665010248124866387825056645923576670847962488296333377299833987418315453890074852660392061867213372271299396888103839985650932693336559270586362697471514160959928,
14803156154463142064822112128728252467064685879898931506768080210096923692151307325797149053281789078223740503044210700028518381496313422272064802033474985687559296674367450904637942253593834355207983303201410408931219357815221880098367128783592876647491345544492959760209692982097429615803275976515084808638,
12434454972107411679869214911283925353567576121480053293372097677609508004046439210053141917112669466249130359159314792080364718940387266192894685054985253498630957054184695574092943308933203639732058729701452454046574357553265732658538537473587055397916218721622032803753240881025127285930274807287932596671,
15119883397031714513105879085103089807705671250069488005093400412409430693340224779249541862262386986019926488050556170156960368701197458287797794346114327964470663677791854392316552751077253902158210314710276427229030051511216964922043286486254977446833403361440341231687554426183107946808491953249146415030,
18150841553875018449176736645808302245090550528096859416853700473480304254900935673407066139041764761907153000005611358452396269070427168323244729239306491114865195563803642076682739043042928578487613422373780991725240749441187508416050098532225233227912397409156369434875047817918309551196354619773746435063,
14772910142757834272104273979199719389153120050734303518755286527206089678290864969372797105766704293088624096983668210657663512713617215659584002571347256060012844602096627135085301656085028786605019427026260203879420232523677771064663218331320170428809010708280977863267532200401535500871333396005990313993,
14803156154420052719151947745523400552953480859779313971559969462492795811430298073868465371046780820567977430777250806891090638666453362540525929760596917987138405773895503230799576357986374528109222908491000283168111482532241211011031752229495087800423201338860911169841783038843631208201332985733571616775,
14262945783755400637392341138977986419813647245749412252847421765342366958392747665721786449628981274796902167916394816443962753933338737553894934901768032880907958809670576901869715067330268101734269464397668334779468978996664870600039246308960561053805735441898176142260085148918077068522779988729962078655,
13868963598385062154826418126273314058546675855637581116267097757645699856665465912403566996317436129849019587989529229027900124671763802449519914832585676895283552205738977851375386969143207297779018319988874034256384370695996881034560242839176633265759757120395873879881860011814523704312351081614550840377,
11837969498623889411356570173054682996244988637275753236697113129420795041608938112424768284197289880896898435945236351408190172783070240330929663919908124335865998860556169370733102517510536594146001981342374701642234167540988855998607676141417726153021113551855902230150036891081560083110762880329139737943,
11837969517776022411971983780290246724648696873773734094010672594304841388311803358529688632028314740791452345214373395315210246808648435056398804822781162413296489562866322950052388972940981786644495656284204089423661267477775429271205935533962299072514553375552631669258013903031868817295110259944337557782,
13220026942113932013221265638661754610669035684990872972258582832831538854463706291209728192436604619046831054519312167347485006673587853946253276890304813144453389448330607447468578313381098820501088386866199535860492810869535016599291061853621901023878162604586113128174143663111924742907075395944207730966,
11592436670864772855236495152490829676085810829976728488438134137958528369772561640344555345615424107810838211504873030560342862651573009691305860690048791575492660057653019825290553722092599326176709542530294996251125999483965420373700117728716871870619411133881775524246976865063052545251568296156475757542,
11604071384053646961961935655101969649148995762059823016089351140438657693592995653696388315161800998811486198768480058269781761170496040701017760821057321380528690793488262638371523951088762948417883804038635103636552635808063513192616133510336878324524833896243394048857837766936494753320875427180952646017,
11840613481999568363000244741771865532467516530360686536643503402007443943243571697031507686266402691099115829029150542707217518271772845839455634419495744323210365135476966797267730294748864669402930789503121372296803987172370965788774252569245013581634050078696899853324960263049786780953023415322371719549,
14771613613268961740277636807747635474744229808957723140442711366320278240914137171895793206306947477242676665415419625368269709163102762332878845266140042511219047065496286332619060006246149876680954413720760474113985947976307529654072452461424611674543855937502713223260295893287398565980274016465714411272,
15901896533229840698960587461013797663021594847775215432395895427614603213277117478069076240382931565003163887224195240079760914615734734756846746456844682267275765325600048695863956314921083747756981293105646936302345953099423370055967151226618748340693833898198315501062665672274742459782306612590710824967,
14239507835290810361003128717014329610661345294263896054781714626258112350041685318911735833788336685051596250764687461994030048308086169493816772963726327351323027394269572653499682659042657508165649504799672240383694190226440224579259721689781780023303184788082240198679162331387929215047038036348295295607,
14384944489652105245171885040020609117054575150014661498008669696102814059487348427567849462873630619309766244583416553725027836300703277199692440600407713404594701782883326371450950884985695373260070267573499061500674015263397932029259817345678596012332820122493868893718696951752987765462299234795861759724,
17885064029542333265782531312754569898770841349416851282397407247757212288520844826993561765693397410891661166829322353707074748579902019311873270572624211902163182149800378139615990153412762035223817806991547411699015172247174268839654735861029070249431670400112954999834066921832120757994462774598735701110,
12583446235339619904369005341521306326386487724721631695016449605341848712734726289387495990638472027146799609457543131253692664668007007092067589958439441426295857747766669109545703019176307141114938762320516666250879868398963601701561171668696479889474204673396236215402871171760784089971304849627007861235,
14458680011120526712788545245189605828293435645705615207887506001295049880749736763804096086200901945220236179626825791302149749137523949622601086657363368718600419538232923687356824110063713299603519702185886964766517182923247303444530503499671480505484168800068780281879659494950807931466094301843277416142,
12601701412677394719078820652356189795591606880757151078399716157005337918670809083591001192112930848250085950126084948208227316147537444968450783469723456557764462194437542615449586448530503975316110602720203385062821132591610158558169824634923420190865855209104701727667619117236537028931791586314437625288,
14462414382933429697115220224076744410893869604840038383735148573703599869342611809321589325221501935486321324560228734677082162389671072318905843763030838044864219541567574856739931426114469703417357204369661253451553763581401120215921727367820695116271932527397068868081859193254778525374267834367272002360,
12597307547285466971558390352023614617090384722861780953165083507529028938744452902813065845735280878917313302557618185125215968010692659526026540060234199388083265235880145007629371131299874390398277608961144107307635948256616734063409117442099168074026321652576607605906369906410356088794521357456940242700,
16336113325289938358810359754517277370618632226944462167961274271292125845241296001373384075746651986230139233722919004953715870833809692829945918561343485988003652843646088812448317750725216595988437562194391391543981672862676587770374260726318461955246692787489542804737262481975350395704052336016347027240,
13496237005386252720361739188576043782718231113539762631310174047521898693702334453817914604850095234432048047564014373317085860531408047191750116251401488787298005317506885354535463031534529842885201619231261762356740885563501302077249157941873231586343740652609826801820886593625385727600171869111618787088,
18501953449819236830780884590168959835362957775614874459479511526277494696999739168164079229011814350358334566656869367879374122677754039515302951452346678143019278860284649447062974461767050462350370962734050779292483127701817743173735925928386706222080608679401972714677030237640936218781202461154179981754,
15836965012669220132651128458775437178956351465470404056464170389660784240204203609162952739016147789042284951713644998597501105469222912597189397785604742292229642140655102828639401056908227740399799613954119425852244690767811929847629642743675737023391620159152964687636873099420412969465243808503312011759,
13773687587736518277543263381973042826757152768833323647442612575394370206894276355890030373207337519693943057831650576151361011689109075510420277019169980468003430710846340672537305587756672300402939174885419967686306469870245605135868738816052405246864674817176370762496839806253162925730769460879325123854,
18150841553903474805335218716423988662646982295576140945592814960370824228555495091433693303113891245706145439617999031232466763365997217356076003295630246760213384532590235973375420503346444598629584164399750898446300858930597233252032283531849711964889566524445910397495383864759677895186692586759601644879,
16173564155065986983752394753376971541666529925559766179253896104452112523295446974205574176376006542020856456794419846277011782254698139289670547854052597096118393286300732980797516224407481832043254201506403039870747908707852398617294130114788806343478841563965906898821449176050504056840560346286809325577,
15836965012669220132651128458775437178956351465470404056464170389660784240204203674122092434552085005748911486956298941694180674569753727582288593081917189361393198608343179249363693147524395119773971436474602013043629682572065068902180905823011786711304285050578274825056448554552818795948695394920403592980,
13836739057781805502167173760658134248913332149793475206998092064404797048300442518820262887761561242922947373566072253050013745324756397706648009608433332271344425717858462546528268010520389020621952770094224985051535288302510456434879824903251096302297428558448587332319126158014109192826815054442207106318,
16045409733698007929440962495798836275028830674073029912621985073407606382800182074663643200081504491558982172620211251170760533210286973324684149001306647245620031347878050643179314616671412955956854044048583387278814022037267211939839401123646515841698271356387597175910699085480517677506731966924911068825,
12462601458913291099369889832391815013355953246418745829142234312789502413614373623562537758193827502954590692676262370577229274962891308216721737669654742321104456861703752895343383441201328127016740449515508781675792501986779902550857624164525855433648056380773981841384199487759212458483535355781512676477,
12607409249068440217099889133726811011261306687648343937832001026505428282360948748974714106321725440080736760661700016153129420344792118514666976303634415412531038433818977741736163056689320319408019560153371530126203349980942603421919768981364259330773289478224004441020413777338595405399610756965171411320,
15298277536616701305587527107037528049472395182923703007416057505204598816201114438815513388118326176170143735924805797633305989594367954112121974429829950665315266147574441754811744407467622480656535296204424225538371049828995786354816372826632737005959215553966044230812991223458160070325985585848468578304,
17762217364266935008138503200417273647418591865803477904560010102948243429401779089159969350664715816906301540055857468115515645143567157942830583849390764285080136524472101965288782971422511621321726263192903487037722689373931608303830751981696871184538782508415708976316016822942961742563805292107004614136,
11393730184796863001539130752019115633444605946347262252802368561783746865450726903630600993198357697268813250451855274160204362668324013676524863097862451504615060166854070412493047542510460223821372205464074682717183594281194731123738590922558828082265503862991386877539791468107229905255855263003126265108,
12448089938762310357535286930858045908754733214363399222252406135483942988556320764937830951890918714442202510697021846713359842690884355606298237569482890054815968870748704665975659312208425171500893410347758920060958596400071305191654646746623544645894359173702195012681348336713182710197773261495243637176,
13169802016125044214270647095280345935213648191357307344311743239621162913050894988559477607029508241193304516857189271858320299955659201035250294335323330309138169171635094127995054542467604866649740912155378187539649482033291237275008585481781314306740538393564175313827380804919087319610456028406434193408,
14789404677614714475948102710209842460104823821892798525517965141307597845132034906303126447191252431663466912144476400121240218912050150823913166214289466652474953228364726055103899851691385091311991343420363524661828484895090069134070223503658003940530589036282503369237258740731498938161650488945536684572,
16308701206553739829725634227326553687679624292697175571868946315233201754062466236292191633820112664799209260516410086629743445154946339694221997776366532397774146376858890778457544506777148058371576542139723408449901462035858189873850162530388644798480403831472288496398678523722136878590382090196257661319,
15096484839508428987313904451975624478447106831674383775077043483127345128001523811050972569259522136872751950091273716143449943464325673661023008018100144488827920549694233588781198836104045289399765881986868243607190608706153693106106928384176988608481638716904335129523093990794976068020266228003115611863,
11235584523345512757517057353258676201205870902778701002365476081624998688228857522147629302939150615781094384841535731094978868695030444421480962812855106233515801003297707156393439371813893728322830351484910781929641157578650895981824642029508508320092681172665531280366466325797327677470085771367530345452,
16363547295734015240892643607814895750961251216438354603965686633712153957035900033785494442776444297781770112939912870790046881005265974539965340057165426886713230587821014946954252440893579720456873683275825616712066614825332970259747234001202372770629293437664003292273298996523887628180767947575181488132,
14322725146318818859581434567389975757833980788825172407208631468567015710398374178518670885930283151057247723588829083354639709111002381147053234518150920464448874458996827773012249236858412016232443434518256155589741089620924219580271569708382618791836892950172595607446280816304139908830572608134006175516,
16170816299932944074141089212796323617024873440516972307384072795113588627035662546133705522949500474785334055599907125786794363493754733905501836784614768653364600764127265928178864944148023800777911994756611063324873351305192626764652350325667397656412544384484990922413949059925762571793042983876630595001,
17029228674896726983681437847815028030508838926416062065258360043289227560500943072045087924386541421220974950809116389306523609075388462211510634400046209454182752894737904615781282499725894987926474443949022526326566974275969783065202166030277411145713398870615345075239144371472035621769281519904111457414,
17094804937837946589952795244329036140088394957018585147907144189215954464177164040040527197507501888229971524732423855583120991248031974843932461000193951385400105222033591848198984719290614950685322191984751427085272399364699921893689208005972947722618463689095754806699480923054377713024565832270359741823,
17901482027102964671052731449734627539335209973556932506100617037762603216031955302915913272258121976589449744606005145792385014615197088889444852210849349364940562210239575197489609088056536425900749018041686258667102494030781607597024109644506416975206256870742280558151774194593496884477851296533395632833,
12294443720918444832371680659348941342878966828989456640482911307591840914873288166809333392605136636035868498354971474146090917797184228847071118254550087710612401813338791737714747815907514540996836250629793080681906849240383032800743973977677185844757747346934040438247742382121492862894886874442696013471,
15419948615568240014088085651064137517147482399691997610808636985776139027017747840550790591613957301305623131713715883316359486627154846781558236244441827663165713818292331451610785790765393559002341722722056050051662086316413393760697310592847634462090003720532577849464754514020396719849210231534325875457,
11236597595547315315453252342218276373191415419202251672223650830491382848365459016199871958469914303515597232072065248260891806724762530012675111786947079945782440024016589735763101731991611973556628629547893143187383569893124622929516508563895509781660947025004242005630859630268333320641558934699039281548,
14394121670560957492407295143220824553920267405625046774872225522516852090890581632790547277296659602229837534540021395462659660849280752855888954280334433258682772048435162764443369122147431496727918910409975848842973709420926701275123883212818699982229742534209645681726563109412143997112363315765890807055,
15761895229473255084357552276633020275227331301980319777818527386855472420474413619788769666648013670672102229056775036996529737354375690237866668012495139514870333298705919575292352220462111584510692841729825705743009857610540133555015515430090638179125952566957186179854827257711044377576272798254886016730,
16211987589498448022726275284811337053233057838109748254154013459219003889731156965926710988487542824414585806944716735562456574544986403566873542596312070724553617974140565005361834293495125349159376396220682715014996336939733468866622146067991970342922538745924341608665021151570891807556352152864095020361,
13188752886438341105928367491360390610602773862197752933224783696383404629853927763606868940849458156414256067088219477358010752068961085685356386371296379191702191746397665588915400779240224564310596016425132081832560799961556157713529025348615892496340533483025006006843285168968860712165190406442801255710,
12589703184684626470513725284828643106201947355581861602342473178848955500148739672436098132127332790715349810867699940636022385350637903271866867161294620188239461971018196282572093722480912662440341624943651727261122536014971138144709219913763592284600813366651018799467898283179862693404573129668147982557,
12279748649990255401702942819205666694311168681557902784606766950632704478995021136895232666833534046172398786781103430561814583313047275210991100880166635476295861559508827541623705585830975071614632148912783223243081933484295708798397121236926446258168307896352439749320516788436664463316090840553597655689,
16373812316645527629417506413548355349367950805773302069777834287579664942756333047719668816073270160623090208289793230625010514182601525687559182269019715301075168527421702060937183186962207406348224993119264406514271227430403796150925092703107617223054923571240596163553372242154766681783599892798364754004,
14212054443753188801480650358172465942247592433202642513368664687433096685549985492736230507721924734238191570612117037339712671082123568057750354055852746164075322590906206570271841338883137377673126364013972332376908099920791041306470222065956009342600857207291566166880048804056253723418808511803630096446,
13066400648938882785314225088314220247018736363429967869021646245797636207158072178904730510324549410609700140739961929297682070114930199926658680658038191186047841137819983581943889328371404679922698198485117962894843044546248690607863440293529043896711045891055307089276301039078080054235768676458901361959,
14799835889450464647300481622169548176346073260960509247721352898306289204120718640719210537809834431273142444317055932441953426700408563261884125900608470323675893868245155195955179587964139142047912118823502947984177489972466298162536248210305793923618883558870138603230895919925564938934937162163981797118,
14206990877920021270730444247156483035515137435350052006031653460053933449779894357213009426085005546943417876556251212479646417136385822883059072995909607384233672001851965164065173512834496478276223287141151001719447444510464293104945002630715421272813006826870356042119860059141194908194664487551925207155,
14800413092478091520671895663346326567234594289990446337332088557703167588215944925938514215153104527798214187457974336590849690831654245330910489714860118275946817129457471956249309263096037875259682530826432428061451791945179109538665044723917934854617708479372134029615010097047160576327207052610074268659,
14176477046303698207471870450222670663699602961348330151171557460782564504134808803998060678645599977188092606229263059508240033567729317522938147018302444174491816037258940245142084146664285396215036357807348315353619056980586036637010858726548637135622685498714277035175750223240358387295724246794909499507,
14948050082359971742873768155258175872576971667643762576361646065261754944880592430412744787459771232080831465684167677333575265261867078439594738610801381257067142689269755417509187998722199067909421824634290455230139090849799107347314811653563589903435964826767873029720724853226660620400339732875201446989,
17895739391204916425694554947044378193776345131013756243225086412412667589438616966871058628781458563112762901716252610443033902400268171936934130805006211198742003929593961446613053875196872837534819723712957434809008497250013315871736678909202156560008666496326917669495015690001666048178618757582091498768,
12430324406567401651036385029708944220596524216516400583944594509403895440417390947741787472489206532160371476340075750841203296701231727210230117262212658875403783246961862295171463572634346081622060133268725338605853744414697341969279725312202584450768076930869529986126724440877393065655458696683675760280,
14394121831060124605824331240073278845667519273567710157570366806685319808454773235771583748966171426498506590932152445358878282890173506931370227875558615122645996572435160929664114299297605639773979321153028178235364486892115033427982665697287000706792441768212445340989667955982053062509346955474688817468,
11264260639179752854495048390333679311149356636353413591101274388880810097159093778785284873172155338897618476805858205854578696551240458494056596514015475629174212495257631753685853672670627419606145731110179079473290965933421622713143166662736587891029394004073599159568616979826756440589537566908537149728,
13943182800592999927001017773001248334017873577060696912089407946936805730669642055481983247068887618868355302333221140191256945871406867908930970417346392060702834665394318103229923509293523170677786973615361523838839080121008997986513208407394472661961948002264876284830191060511743851837147228121511051916,
14372073592778455491136280365060102707980942372650247433878047360009596812031214396838011482862357265814687671223924919207527778510082685941058245873754737450714666485000053591519485812309035866577781912158346483629861199196046476678987910188803969448796074331285301073194503141348838274109308505287547946764,
14009543251262591896573251918379683004529402663022972859057293893156145728472923392866034956549390087365426732589376703281358855157493985613517061327296392401343716269797422438015693434461643686815449995291998770656912878416313183801434212845369201266472312169150839872109073924430372518817968094392425322221,
14256411588548229805894615604774599386257952091260581898537117096800224664534630266834818562416955863832826077143599882813876922269664904619063008338114341689002180547894719767795509769228197953966711976747295603641665648723874080122881320586014915001694430286467547007925252546959803269708450187195260039285,
16141119613591671883748865035642415165331043233127634351090131331864897023221406760577248511116564834348754270120383591951304372026779689500362196866049649098315733272310509918169201835218716897379584440693686718852155050370988483454957519131016511867416038732424013661058988920657454259270493164701440267994,
14094318330831619608254652047568729159067498143860821002975763553695473592359195980292862645870909220649594021009638997035680764667312986154329031440402882721889755822104379922844318797850495929357521839270346367025869877267696620333124712546890623160190067766788217066070834312457013774155089224494385989433,
13411564396184687953018814756131258815112401524754731125918835441870652478585108264755646521152162333502761186074123661656109009018373887852757025342430275073885560930376334022951535590724122456091241075694697141019397334273761304889208829826897431156340643694521082099188921576900215048899701188525249423996,
14138864960643982684976396573340661573074429664588165999846335051679527509120503825288899277539005425964171280463058503303344723460870543543138679540786927126054590668149093313972211290469440541707417747416533413794029072772906534492576114873267657579909791114904062120530711355812826823997735375111730619468,
11838133047287637932824151125535532652233108268313348830891342651527267783622327528213963981893642636918396723728131770634230221127901362377883392723724547059217163660382419749339437832101203228292415437163204669990038384761329990679523270443379095154348439598354706957101976453546624814585965728330516631839,
12596471770129105705288953827298200293015358241515376316193229641877144868784620227378207749319778583250102837705042236132211826823281390703307444839815771596944269667861745246994520369234017637907176122685959844801670865333928983483164657300765055325261071736257333696098230304104260427651548085330446764310,
13489460267694958733543670546230456609546679795933079688905991265569966880131687720957378151159624051611448630840405580785063851803052146774477773878145138103770831477014549231527782435632779347970657556084014030616504213307996853955867234311552348154552245455607111083705485923998217418410502026970840847157,
12446298052891094535442569717087953157372704009241672308111024496177296887316252952096728030208496275827904604669503106948569203183030288219744701887238592013283734789059793034795413376657807139076682315085380445084001953766654038213395915243143639939482458014574331008446007497092486841169544583788861853861,
15455625235842320403207305785221461796508959044760454926332157954865523146863425961342515187424058719345305970139262869635941556444637975460845090569306538192104454325035100252478767943040802872651699123437547413255082333008327680876721527156535573157361443128314926816935435370135791979896239886763227580164,
12893161995323872468269096813853955046537139165499819750984324555973531891767536736390856982938577078413103272990945685556892400636752227921305415778516332083296394153860316269031001122335406117080306299149469815644895075809656378997760998271756865193066662860284023265752419986089966859620732031492790772141,
15298277536616705566735753552184593756335980580293290153869134033429947166031827454308667057753880852553128238317971899206017557915442968510885457703912734915542881827274738050134777471755656314131282631519118172146488778303244589895463862182568721457456149016272676595742102133077324620395430240586220286994,
14206990877920009297090074906444435209752809000256056718607381108890452894137838983153186146287225416885872012226122485411000807621860869562717931942831730909827745790815194345670021544132969733912358440412618794623253151302997831511768125915381166634953976771680734958447447113764474941241347616891855753606,
15436415023122073696504403893620215625711719614284162150738465672412116920715503560374188943540476657191615299967182557407736185207415939998510940371391581962948409833443552469515583726677409750140973718686998310988061399033774028521864114674666307701180801237865888275943904901186500094120955110181620085476,
13489460347573916034896428780533370263909092574228067366744813531751385849118188809106140838274227970586498848381815651334535976025168239382565935690525361893347423090223912520477508242031148078417510971860587733715186173172604901944560349696173699555036335322678926090435053352068324835112401122806483351295,
18444349147096903100115852127922596255878874986171799837532431640296590492775551011596238549005227284338089579891299609929912382087213044612947543689502943677663845395323791125628829416335671731166742609400976624925674969721465398029660647350844483849310768311505419946017727451504314161041440902218131556630,
11261957946955037772285958122544153883773474383760544498760167797933903673586779607851910745012843257043005568907174740769946685397013183099440084606651025629608383977386843348749136975874008459386548068506940135621283678740986791289030681899468736847531247754865662694182691591525334205543844937952205062254,
17462805375865543623294808883657882101998973593247266104838302710083967835407518528919083395461675767923234882670106628200836811369658806068580279175880215560087074442668157164721254551045111839741843025254750487243817099352244378665910544752946004645193837313647219259612111034217498223106684112285853637187,
16160143526772435007480582251183831627806812279710109558865756950963510458816353670721614891840755758463157503559846644928183783852892278983756471031997713169439003763592151523976182969871285549066500347892659717360159651399972092073535398656395875620182080789256321540835707341832619747255612859003263775101,
15397994143278155999071330351277002687796825683185924554567993289581509077607906019340013809654209826945029303980289975680452531682355788556497321823086364619455844959593101989953613831169185920266295415378320332416499963361800116535846162682955600143607051089320333535231495635849484486847692719068473401351,
16020189708769354987836727353090539210763838409974431211028082545281856645937918350194428179615291110096048790787036251203695647708598753987387290365084374774242223692261026012273259633496992653030690076668311451697457189524980727215974242605714051757799485099845252215344733337943367561544588877766098770499,
18752778374548213071685911562619644981294591915350162006761991417584031975005252238172822290805166400251141326197750694368663280479837632994928345174043828691193329548791227803633259055330472468759737579101393377976673516007973921091405272169226970922506620673328394299053890407474419191606398187617130352844,
13326090476793706612135332478001771464500301741996591488078632179802179585778458336009606682625888124531150125504805329081914015454338660813772836901270932362623891824559018098379409806617197633670351524605588186611367288238765552688651234377041456614753812735274799989643305070521037346993153185651178505721,
16056384661923619558328913817929121307047586260117828892075036988062538426968057251270311877214635666509897924816319544881196253512596212032026855176443187462228234091874971809344235123079818228312207829696288875117531187005693405617721027736722876816699003781502055274450527170194501247364929499630768034552,
13645105615824087845499166887512039828141598654368734589821678072407858206535698913188080979786287096800458946458161564687824270871517645418352628828438479689772702488592103626266045906326162039820143414245273138586559698916372544019031777684378615007606361323789975020370232862496731710296267825706990253185,
16184357688095939071794480605450973621148578621017814767719594459741508160961261004528686393001160290531945878534392552381721784827645403459342731434858499693399725361379489036592937109964391069528607421450653587228719616558488757047980499541746979182175016228918448514032591892308617534921895544972337068702,
17619056780487333952680434741542314545268074315881537512480320710333703489526547197166873046654403778606365296936845118105290827876690279986732971660050304206677218252732795898888195201473904489129521794752613424420299258660046843820518268112293071063653016908762242570751281712520318886919964679086647015232,
18685745017728800129688264850432211920404069988316707246743096117166122092696729820822026385921973056791418109208802074337821932538856067882332235349855960467568002607778557199685926765282245527040148685170409247049875713607299671579830171060375480523854619766489165938039943204509295567217465736630528361000,
12595242250395747229032687174671337882026867561262575882190985519223386696290479216905009921312420891007728364405282529888187577446553964780024908368549046015213711692518493826241407711098638539403972565739408257059219262189761942562899897117253638945567048232981299876465352180448869357874393328232866001451,
17762204703363548940921834957010224841097918729132863747190384201172597965101771002886961168131830146007076675513191991342317297490034091841741221316772953335908552190486737756964010186493036328829476872124795853553694147979617747611970772189629558531501105613285990180419656150961027238861277635814129614910,
12448567420452654567894865027114376937511807239446380211702846141849856298046300482329863382985173737224292777482267556273992012516599221720776553009016826612547139476849825829236956429907567891393823360439554748139440100921102408699632836412088633532607412088606946456093667838803795311188377184565532030228,
16064618537904336072896721360542066770356337235298703958162981339824180678642220605936454445796507782684895556618817007949796905475409753675253811619123745846130080792165147572764207874033312080991693780333588990304327291639301155251709402678136642561305752866765174486884762233190266116088227102979862299124,
17891418705429939470063557473009833940198160806187905091976969616465436757191038351130271903143017446450101504063009654958718786258678965266491372370860094547325781874590620352829955934978128661699626406424987142126343767690452362490169817314313749117476596186799926658740417789308179928903477820858878010500,
12599254343976353165494571709886742948581661447722167973404763547870468438157137571024144103719729838640237910733422728441474481448562737130732616891787732040218513782314050381260049196701949118900758577622441937103345194306721807218869216250189140203479654679732476542077492672569977904901598544891501921022,
11686609559554700411502612889406515464440217365475161491036786963970727725794525971071288686769838735615548877668668702293801687257013965262838285677019110164102463841643370324432432967428125089540765289819863364916521619972312839127538146547108790410708646781985768878640799175477762867448335595035160711662,
11695509814189718981237476952192238238024705662179331923601198338736194793094335718414940185100324909593994965988628876058274737618835436104667244114456213268550314031670547828211243708212005154256816212810246093892727771160440738214931410043899261817292350395550415053531748506593477995127328464398108357903,
13334756647659742988802854657032745976391437992363841310728658377274532801389635771657875233522561994650549321547291795526676960466742928050352657810820929436038260177262974198494455513888500979728858686824863211567751027351580421185211688038744317807121144094029351909217570604088608568401687312092048803532,
16070104661742010787791396867021322427392989095279960475727366663104881534394635862721877488740664861020767380923534824035669070440791324568656868545371317438249847459110713566178104718043740513200808004268075177521517939227600564613542052831907939443957742799494746469108952084167803304011100619513495508039,
13956915272701454583729099795865092093220495572986771879032905702376246110717633224043749974097682223570083356320183563167874188811723363758698528864022590981631548715217413902018685026113542778537660988669917131661164331084396203333819019858823478993664666952258133785982769417008094356883830418995505919112,
16025378257021550165318568152193689727671204097678742046889613259755569465600562236795711628235278320754195414594310338397206777145113380482389282008168918110251621640249914536527383325434645829186640213819711617808056922983563035588390580931132406252473851590030085040854535353678256319249150175539042853194,
13485152811609244900534725128404927506324847717215204128395627295205374887641803765369967158281279782789863535774179021628375019984674843158359628931700469155277701574525297746654351166951436726988171069247565483787970389683237052363951088687377785124535189164984761131232452821646987814043500017793766277436,
18828452810033895951875061987977798332743066182815841282121211822691434382427321900070423549849894060968220146539572589924617010427403201418942077326673973134143605358930653141295669720798193224638797594598517212478792745966330447854076857460702482556132616011042410160138821678185070495997717056090518241776,
14113314017486087689717498886358107536061441024749376538204616946151333959784990415191565355961674972194399291080160004934572776691830646329427829540146454910703028317642950797053776118311966961427755064576404290258816038691329282651673074408921282961661060572965421398339942750886080394634316787017869103873,
11235696012967812006012012895654890732203299302133823331915785242320677991492730428766937172671725630280673632854224699452482114732730859404985608386805049743906339528558278692970464544792866414612930859458967215550265934024159555632579981025974893592343092876410560076875891325636422924497094184923331760293,
18367804114924953586723624255704581364792101107001028757100890880693286496193503229239110904962114712630651694924916507364336606030824810409814039047328876412011677089265926479708404255302441463199111931991568835464225718800169656603946017752840413263409925220584186706880791312954649116137012620205926304218,
13864133440645246407107827610437541282387077580331287283533647878168951277010105341302526302506224072053719384888036477820947745885327648616699921527949101626799297550914257382394045472169867895690038172027272322671124123274597532307651477778424393346073662385426313226149339096656414945506454958917948543033,
14388534644737832168027757553952195644437785383496617652613246234956882484468327495001210114722366828585612528479431965764036151328879945383851123057449373036507317540218272022657410906244099568090027425542288236879843099550285843240055262534783587231198897665317738818889142113083884093006364710791316821334,
11532749622759751678694992029480746538290553693454141749127962199514850382225036550256583377496553444881120549516060685899411983703639463232120789375820870365359670244049232595561314283298108852962853314793499519497659045800027172276244423675376527376554357002247255365205512838691458507252933262414005933181,
11406425497777238633744167485789046136892137400303166374153942598719299493628629475909592721163162411340469585019726635200419221895417125399996912783838277059763574677262005627992414386650675295604781164127999684644565560338823647797339452156778765557186069355885005743187753601318504371578113716012383151443,
14234014344273184084173783985754460712635404712285103911720917342679166235650538140755977302535222787218172655471359076087785173756642442405929825402547885707032614187082514916692434074918399547636927529411359260657467841194082697653242012710007016611367542229331875545934206942083636567628970778931430584819,
12593606985629162855489422499689495542610359884612788647580997621115205860299091939463032272706187555765770532765114942914185648758806506567298727905043999368970688499694053425580657619144614651497917354970818402855190319714909047322318867020138491388143738622372066802921492916437272595188299711296432969459,
16151843776153812539384005256415040766870827911766155579901057188994375991015738886641125210213053512393213025441416487698877780595690360089826482316218063516548988252667580852872729695174378647356135256851444434566057273848994459209417256673553132315177199529453047069631921393179602175743684648571160016173,
18150841598181161151635512197455462576795578487180171347073292539497155895503584665704004106898141793914563347778606460564605737774869329165944310286396186095865927630265684884013784876353912779121286054497165537497791522213032925453723346142231030387544771400296107592517121252648286144001842028602488362811,
12928055137003051177333460951250278336086717157391943439315312783670511039042490189258514085927936687005496918180420146988071421978047646883967226250361865748887331537267324098671120674038994765848870009517767261200356933022222845331218638842131220997649955699440671390916030440764916418185919990983948382217,
16141414224882904301829898847634029087712219189322973358706263997934876293550698649516058806216259322158532600807600160729423335231612471979324934991894578471205853911140900070971484536728261667596646609515736644215756519417745846385567093572846742515797895538091583221903509738359366159571910916729110266848,
11409926892216511372867035936524073598415504172459269341889572617495141525881153254889894799438550127910237023502972852221356248270956179938026479265801412407166516356512250892756369107087288961745045434830042446112144140029601269399392224289264884480569130199311512116115887477603704432789728662419680528185,
18153584553868045593391040777134029108912560418551689142199823744641338695923057428982779858466428971010636936382987785573214098210677259016122631408553771564220834164309708775645606996198306903231016720773789350498941415260780171524024419832907568061772201151170911344126299647294539068758624487377532049017,
14258730031155943196468561834856179873873905075755741337339129912469307123090556898377636285738005066404567667901800475097944605262845982529279930870623154350445540921801696694935665624132972013844144128748315467063611856139780937293904671731081066601490613648781497662399249337738569430939717482916188791788,
12097566709787006453272242829514257155498074267666958858164832919231964538938441457465762216215173388926371147876426752934699910977782266840753052092480161921815665511270195801114878841528054001893456810980267568800839300137433470462890083729736572169932964668121715194333488028900491646128606301828152345296,
15472087448789191974544716979550096634661207382246066822637321995297925056692554113484138849275004565978616878850170545387962335729457090398895656733018070239686607825164703232358907236943566845662279373400829854477573283484837166563974696458062066638827527079634930840089190875488410177370966816631412139460,
18883574827304912923838674570563970891577845663106983831380765771498935545253679838992466192342555511040803169199442743366513817132758920707705508537979209501941628287665347684367488483898368935775457315327050248602445505346342165921265259761985662215948726563789162802703441280062131898317585204155139850696,
11241068450280622377450828417951076187961650316144277391371620640831620312799755622954388518511842822551706570761435718383920710970228448208058559251850140311422222740256713318176416722782306200699192548019675524527528467563011830340925369659020231828859399436240852050741437423144852214049319871807077802481,
12457372480245800629559757705678574942066148656988472536630895886004147961560446782871667090084247468095658320284968213952769519692574862761109752238352599073859023743464596590574452823867238910190400663984632451552982969154036946305163717863903752188877065115906522515973147177069022226104344787803853120572,
13935456745174004701868277935043023755826259929819871521691767442874259877226337746900531801762760292702827018350031925739226633166623084779700102191896645674955089970686067140685287198892004337003459596379161961612141171281666916706929024776823591498234463950766843349704729140361534004129211583125034531264,
16119217819267020084617222005215612751269849153139736694356651749751426293141271122008355713940385672266327585427554666217915544194052265652224989270966161406443958780410251913617672691680066086551257181725480562035228955399315365932117577353923260854435399474603332130965622741186962065004858778143345259545,
17610500238346493638283986542588232946599604946064282609224759612806681282509653356143258796355693350001388882500683519698301176710513376880887725115735824022814169291624658535531835481420130916862874149953714920552109541290544347793387582254467035606872084596697681045040352206282333529677512108846170855221,
14338750998787395457728418417085816509362338307995164295629764071501126069506852179588361878218079565429048634785781023770606030839707977718109185461168656204055607648999274858274021683725655755228788585518847501386451092037893553003877142410950879508423744917796867846642258867495874933491205965686003966507,
13946130909346355052576852819938947522683743410167460905489719048212644804277680912397053984548535233668213978711997290541961629944173904857886740586041829218736195402335921025737125168486088260960015312779830109824988643091869372921372054030852962858681489551933912448734677645016527358545751701501042939323,
14366586798689623599020969449915358303809611974063726987486155218975798521036940499614642942523543221849397755709178552748095886102969487076155241772827498534754182150269190217272292331870002419473333198427773761747352973813068649827411918335888536385457811828864541284113026815538392893445235796433638324822,
15158821837384115208323836076999407608613875690049498674047753631991299518924161555881872182115320250452073637533227855291719512176035723649645072119240907505556849680267219448936422127087092570336262020695114607676469421937570852116135414641289714899467886019196711955337358014899048523378542286290550707948,
13940815873379210339705745732534887461686096613315361388313322758091194637649504173582875661260338794821887157192289122474352272159908062468239170217109554217710742529448110417352013927602504899641323235502736259503007031070637402840734808529337495900574335690128769808560981024549931634488966905497732899584,
17669088157363961586886926072753389110907420375687832900655768897082363225273084472531373666409753252895483167738897983621833027031051744199333310447632160868781412648172648971461669431210937423941824049917718370976193258212867958864764735167470541885731358387299543937238639352228670419737773420306088452967,
12590986995749527696726987769438624429646724456694859482256901526837327153102258623989153174268301382260355740108350985385331599826657822219474828523620175457263619634398933482809920779034082470805814574532616847856964542132849887858607181803972290706277993211243693957139833338723247536397881639762564118006,
13167433262575622292923973602139014845620582563208085749657757338651292470830930862036082744319227752479281193396739793781896010714953999324427548962428042593889654024141718505285894262556593698948222887560172884248216998052678432760208846695681149885683792447154242341931448117263018459376335649623744606706,
11235917011628820161810845532360139994932100396619182250506232032005318356280311289999100478568672124231710263469198264232955547691876426265360776482542667459196591798580040257587407054171707328015016933102118821838177731720461233678126398359586620900252168703991637405952796354063486029268882847859869162224,
12759852832960413051799268096561851798839981285486117244970732922766321539092029271308611688136057506343569132837142411247604456329712729937419632405743693458580364146979518648477856406699787828172517344761833794716196826061358279966184200542731275919080723839000244462094962780134658535913867985766074849753,
11255483025447807969279597059715475785766276977927344397355532740544446060533031817085483084076364469554062610886791182630456474380244771136682690969328826261968716513539581014346001758849196722227570239887380297697781032500507565890363379171576475429662963788026764908901145474533182290724523108898224298563,
14388527073225948534643956018693830468658425718520362248718717268283374072532453338507185535345188591465553772837805715059758598014228861689637783986886408431773683172481766761928514742294768100821639670589632199819714242275805100465131028963004776846049834857964909491059811629025881936404039980672501563832,
17805215737569516651471128401998324133245679639701540691695418869429318686874228679449757552299248066548601232582825747110445310949535011452768314070406397889735846634355055390632373222279847876344807618559483833584236603865394246250801816580153334602967653951666969398521245559329472997982830839066706150849,
15879942617655068048808327829968821742150433506058978794182344678829799024113410770335128830987232184315688467585825890968050070941360354583242776010768654697785957743551958514122104350470138675584035274639405989855115949159477132533117588241331549992437788003783185616430017248847288765887507835541811729683,
11836790196769677528709299692082321127451618866110012385749906812674419047064579076327590232837343058859486449366761098170392301455910986512318047477366458585749256311221974492117671178333707174334169840001427420735147621966727568183095110830635636909551362765933575925556374531075807765835871346469684957663,
11547423252244815563836739825300710603647683939852688302133239238140873575928794389496765397578799842147639684380642110787442557783393472398239459261335616915001862478382522856276910439318234828005085490889548144134956242834061912682850577193102194916104503694609707343075429028086429529210160507422008324096,
15439160167034204574251929162469613873056178008991302438598460961457366783998600783463854026353682676323588527849024766572179422907939244118811901086935845911273994602724591103214951272528365102238190762411546077265327460480541812740625756765216818736812686048622516301951316227118960099854873277064743723009,
11545842946623883452767234090913831437826459923027992459084409043206119859952041793712928823657464360209732280197980077228300323789747718754647688296531560861401628494148052380864717886078107128372734847718948478303628254039177855513439650165871848220015464203802430993877914420453707544788561460708649195610,
15434037685053859420992574916047355238760326980815257558271409926251749964148365010538927242598504032247273663523301160745409096300573983495804939398694241345614144405678343014822923811882119458626368029695001858462039495075603285957310128197895291656041334118945749412710318023360207151778775407955220103227,
13929935499506903922883191946248265740362011397445275141091169882966958836105181195513363810228248542564926101881560243450255930711483032770309382609082289324658471486385926131548126781998078052235152666823835657905258666100573815240091316658732543872746764398113182367273836254799999036707824664445141979541,
15423065358131310969025308818981236705739235984478378310667070606604545183540976158557646844713313818086992911714094457845945246134526017228390722077970013981453598799182166916396510588729350440668563204829756688720984117710444558331860957791444719106301252906342811556084551399407153833569643812680284362400,
13349296342219666270604629993824580224807929927851816903388012260918841570797004805013236894041897719561537105657361375943975980446052769748382565465421707940685304736174669928121639919800657226392701869231570510673036356682224514672527697155189991666200684737062009738393721951516649861536650751403922936773,
14088637289686424446645523271887438739490612163077537790426979029619383666833700260273951848904671630801517814073989380822237641949261996047393090847534014900618723692399839734419323110250959384866072865459853386377100991657328187103308228298487413514274274771676538363559934620684635720028126298151108538368,
17323675301405532953762196193735369527360937001906878336290208418462523640736708988466023650849641991400241252942804768307575298037796356053096449759654089076552610536952340445787211950239855905631345152817038915410172280435545390927004813080305201886727526847904479256877970055508810752403226644668614300613,
11693933374924267939204322628107395101614917578003925745323320088634255571029814947509931120124211590330241828647476242854543619833897211016421799201711705366170247182403523049014225393097840043129250171416561205608608149226308190975541411923695825011686243880933538221078410014776296671688735136299300516986,
15455623833997856496937090717622002269508861214875715505141393033969994761355088147042721968311435671179770723547160314240396439089920178281079410252003838612287417857484066952297593174674107545645664882312599949442643163869139985774469210394622699946897705185464150184719788249049307487596089715492695871932,
11252298314200667995402258362419246552637878069308696431609666138580786587524084151022066189286454500222302226144816389715163628044132180046135876052689755085712866448871856179824386774706080636702813342428039592110245731918135891031988954684611673124457776052698272477895479641218535130067104611023422256399,
15868964949440175812121941857705305246520642311078300549758796091321521073762400451986363586084490883168499256550758122858414055834227932863807801692090740780211681446864409151845861898794017638341354638316001034201774623405750959215047549182014089190547584743185736735466092649277988094748500168624382089995,
14388534644737752810129863903232288373969716211342807460363444262202140591387319129729855298316912807398457753180822472028505227121796670034446444206260598304895278314611060766043987947897202197055519080989081716382635347383872143145718418261240697653576681894845022742195666473244947651849507273074714617969,
11555672831077059729580901804417016386304318647291088325199488136396994727385394814731674863198268352732780373169001444683375249044100328263471419127772535339705086565870443846432811884190832785965031295050253328908496845671485090805776977247167523095967719814608940061204354918657211913767472736669605303421,
12593600957902516510377363192766378814510359403421635334835952626446837235635627506655062700530528856811585409520605987164282534928140684946315851510759850539627277424389454761498910852144717939527555710996365330023115208687525568500844339623371067543186466345083654086842895322302972288956537579743161344498,
13318989400208840705321174018172856453882270659839677033583652184027639413369892556233936315316059500449835410586275405559344426244262276077454836630789866230621099300222387871826890059503674426489375363872075954350334594323648850745026746782667805570089889252095422199812473051097258771222417357423157035312,
11244392787481144084852532324117464915788706263812728611001103287922150295090610212122172591837156954963135521182861954373855993995234145228259075002023475232930919869419520888602338810493255252722485534625172549565917658223432632532059209161674669258054923314961085159374019386498792856492881215921959947022,
11400427031011084902997519948006511653161870594786418106338923984053153652239904908950525642003628139224026697562366124197548221888675749764316399573492303397524482899032214501921128947284434494915351693845472009607020739735902703906584107759003206177617562253051848511438536595411025275990317153680852271104,
12934487288593880721784810248216190860686223390795464350403706664508794648208311200998590614476327286633803627645681814890399089710565797348979089666476256760690425150642167698606927316336318057165690091779251821571515822085960982010938755262867918653733082818816087992157522805743475496071160786330704388921,
19013730889597665457111479343113281807198087885785355421133507680350039851012803835068291514107580516423079419163159525592272599515886378121746853353038234944088761218950676684001032770716236009891289736194554102068921902261220778737227902747644976899110963097137199418749701122829580097818279420666070206165,
16168740838271715680284673627740168182981591159307422824675265828345546271944524917557369712959018342216127528259808565195588985272748327302848852383650110731713363221618694994100289918428806047625627415440351685076484508089125712121141286872747998530691562817948609556661847082711318297616181629570271929089,
14236568097909198892359803840414502935973436301530216948032618359281494640566229569333238154291846381908080832999761814444187612515691287915670663245026999527053754294975450408575901562370010374526813244671975117917957268265402705136945487011080233670576032668290852307244162906894473053102899322848034019135,
16048153465961650979044590956852549673809943639018953737899694638845147797143313906014390736590790277030833493494058270602967929051731650715508371652868942488118126697031608040940087439797369704835644880807947963832671690278467660240266395880967311415634669039323146342536673447785002462062203294177675834442,
12439936408325739195398970223078442810904452878412234789120590217046167186962715123553349358380755271387025960155069111847425644221408795114897129214557323749382136768719687736981476686331702812890048657241312863670114609437231748583792041781332728670984954738133783406197352489930750512589257118839479555198,
19031836037997360033021767279329861888051247269100882319935031115402141608240316962031919217870947440366935962186310385401693304647116657194653961150268867618944492103641546489304050116034796337852804920021066217653147662284060401782636464128397450315938264896001452996759467239393804990760668209669323063303,
14108222620793996184952031742501536956848093113950421638373035398046817707736548078926162140506180452555070821065490376545843468020123238004578841219968606414151802789827805740756913162932360956176207262839926651151085993152134783976130393018572801441881038140567736963528269310166925102222560042124190662823,
13488865652392104361054613285293502896771954406944844815172265818051794309195613576812446640590239695678803523303028399574354512202419387342247156259002849700297738859813496186859020051858186199770696525283579155078988032544215764471191427995481399282953845658949645248060621535368019676606799318620885054065,
13954471178691436575043877519326665819520573012952488022448746547792334850701402287831535172550110810808641942199863195881304849486148574752311893504388397487858408531339154234662714046954751318009824705965631893529051290270078505708610312914111892330525272592969213651401521724674782076446935417084602046769,
13225513066182725701904520791664523251005782346134019703131660671257370231983919210323417265357215730077569075356195946288264651278413086195976960145220305524831793603886757360286019442700802274183687857263706762134684295898363964828073318462253438920385343938735110322580881060734808658140475589254426607729,
11261958111202149180160619116804026672907699211609382444747882615160220070380226030237107064289284642367226232783858774306930688958339496553562321316113349343299689175193429195826637675817869553734258125124716284866070945194914383877798609015897039268614007034567698651880418505934561202145527985216521073746,
12563226796335270437609787675675450143482679149046344424183824454125948379128390535117013476881510149655890343693816489993513249931519621215897728304876450637048733824785332017676661606747535004402429876099154941652406937137042634373772265756090336209582473249661227830059308996585583856364106798687030786794,
12308986610642710484896111976568865248962544099207429553063482487735998397991405460726882923816339398246395019489292234984744894879695354106286508539313253125056157661275009507645629263665177800116044078728759052763966305748775878016968930590223817822744378506444594197602442527863341211895893061482797487718,
12600793333559501258129730188064303662918147675234922181809008112551354866003736577688111933283643018936246865625443628574656767057305732975912202021472638288829309179615248802929560190939404970239911333299671269628806567346088674939530851126717965924384652646048658482919540028897718040759022834652882163022,
12453612314850085104791932185820914248408276530642867036900162673113469515812389983496685518894083631999359653326854033026961886147920724511363067536202598615775173159365519154472713336862010218618505347138565897970638280635892333437806999000650880761427262432669487268949194650881554113267261448567621357627,
13838751732420443057011344366567814378432778240417657362318075541896573514036449634917500190152896041415991217197972579357900659541914899281352447034038326180907930534770259248000227544480826607874537592360472502118514071904428860000640033386594617829402199075816551077029009779839260781427676482101756932809,
18900028964568723536706170170238363000054475458819743670327554042719759060523490154910776788578331926123591507813409730289964441808220386438623528374391948667585091853386761693707554892787902911109015208707526174389534059984476489290626938570907994940569713767898288750419602628458257121508338040430118569300,
15439160167034219624290988337154398877165899079796172664137585592313194384488397158013328020476056602902019058334073212093358626608015899200749538516745576739182798521271095345034697271270195667486569015528084979737256783914178118730795997637056543654255134124400251260105173191676584663718819390847321387563,
12382843956534099388791546780847424974587673373189668530568747833100209909125241700280290052117721041522824532696119703192165842245103332310257155252046954829043708367230148973596640729239786229120848697506907080167839287863465545990226557650661319889294509983778285211266974252743991871515295571048564701930,
18150841509416434869260004376066226690801002107821856118084982879961823245754894246252936633038576492571627131499681293569684520066354345075779278402124006983099011847626605242088027548775801917946316430715206436377042565141536860311034308910574109524057637264134208811290202275531823820698812593054122947550,
16181800056400144870396515157555408633727043885743521049667263582262260373265220428286422570951750550556766690204725511492934259633078087930881405717903926051635758279124673972500939228486003454460361897053978772571860730159923668178021884229197617982966987685070071588066803174563784548678324828918588203017,
12594673083743237535957347548629302228967640618612082185982364560017515246282027417444794572539383217745269684782649345277256684088389574832161153853133441985898016937955616983868523531057501758132017088948464601594849726962347686427740476872900842991125149586808556673973487616435301749791673778773192397519,
14165908453275230414357510971314889960688932156553166673729322827066344878674060100016166433307877164460540898644098036109658548544452981898001627197092483788485527433100392080678077455643905655690089343616418881118062575909145179162546449477862342217531930906122797800712429292944327140406412917069515186594,
19080742913848694405969535049881397534248674535657389768237457372458019410524195608961749444190895753422703919875998119276567951302687544040968665295886203565013519461680756009434766351234653352107169923890870452092434970143462423271130843362344559873330745045630783312206354433422126252192520032763043296979,
11553818899926321506689744628863687931838562918804300547220944684528070969763059402312838760309636607949076227722518758934747744152407462363673129935146594738000075646380085701801912610468060433367588368745542657051823066884207871268115176325483510052405717067953467786595921132190950425800833168457864319089,
11547464850683106289793602763963814428180015032299140664831077996368365362790349989855419037479551374631537661652843106653560933973867927743509775965884788546424811228984850749172925014162683552063494565327857941088600484803277031936810870279026188551220370610923793973215070166858150442704484579662654898620,
12604482072543341721124047355677837258617212518880733918268423141427039339073345545898534162655473133213744543350108540252748119610160531515119228943555797704592144356882645089069858648639439754752096854282367388579952791429243191274367524839426241624714731498842969882320637891835892561659154527045381259698,
11255647132611621675517194239557294391382582069027994251411113186948760767289351335117841484471060417954139986198098876022676918386647575561213799128063300361141733216891162734723439968028997613377960682913421540121531069921801309815701521670712180073007558949053494347587450368723197884135590459039922799583,
12693133869863171665043691132608043621806108548366251976824459835875451079375204631971404761476755144515832924174980828886121084543348655190176197242366568720782117222512367800308672317646013964555293079681248119791653691826939584389877068722303608895648403341912429707418760225214147758895781102129545394456,
12603541156853462880872033010796813521707432503265750276180284470788609558938858866650669968629344929753651195323939524265482051343051839104178914215360191006716412909417221114783325554506368202135034692779158619117851667494324925150421555283625600483152656940031497975259207109687726892802491205728543953607,
13346917098909572288839663320046086351756351791771824683786425396857841523380166616322953960762505067304061273765046384619411480334911658860606001235789439618107094813365750900870484824326796066196726791951045447014539708583500957675004749614793867812349788930767220011925030508570140067865815455621930711856,
19097932244770200741352543559757574975874503971344240659237097741672907427522031219664849988001622231574762391959486075051980411023176084065559221017647847801423516090322820919293889966793612832474363940774188018405580803874331392138876326432369559016300528998911703839809961529904170081859750167964079612071,
19105431150682739392556985031116875189764425265266895086594739377451593733137650949136324907413859010667175749130900579909839699830204825957045405875285326207935946538027761978423567356044844275851658344522278284588880522974638421972689402692040992114810438955782516713471574658752726032057942056698852729925,
11984766462665005570385411638217509105448056088189500776442600465594824050396575327257854904064953266263205844470672029994980320952022445845374300616619262395657027290463846876518757190442587907132405777997017767908712253352858850322071571410756283143291680555764426632048645623220718447691801319611513602544,
13814753018937828298449887761437175429047444803771098373255909232722968334016540241043647134231387584491059065192865323519616602351387154355105523866238751474206822263642186668438898480381324205154799423789896771557268537806926497253149814770424480194619358157354632416194648676083155766774186130978429717302,
13027126565799104083662401588636254724647850852112553120593386563088545424355183707138803895967486578603174376561696527283169768245237779138761462244701538237028817897153051360569730250007320738352506018084426675356616853243834489632916057304695641787846283928633859671146371733360834184686706331558283260942,
19113657595063194996879579059553556794604606521204506854330160424805042087610139883006374818775057788553367645411047959454922918551911161897552210652134240939639627632758980464656434817933295842765523589845576166406546897778128759803211344562869375233497519130512331794456174044948232522073800275873032106470,
16316935269040585062463653992468661665906590110256198795714236129711893997407305741225402742705580230313621844052549723976567173060661801405347771636481998549116079682223923256471833963895361289198421133204668967317628756029244928868980640391130698536279604019286046712640863893880898172919744001803495416801,
13225506365028811091329265827884242006134913684270891367053005438598460648280062407557348433448590307473325585103030252323585606281718058059331110115819576242858970847587409412408865564939456855341686298721659720136100994748122945620570470534343969495122593052284044363687501626355142986479794380778030753498,
19105755018338631141994911555572530424089101507787510619567294435948390780720368007648322211650063945931453233941876438522965289710844694908052378767950685484831407569095246393267346352709401748003606312918029909213375360009489099150519936653075957802326175887271947837908505300649239767983106873733059155026,
14978516420826177482516074492878555098496963143971217561356780544803231063097043409227669012843580532900172270078353287654588467089047099683743627861537782787906569178170137820434665334384972184048309035722783092335224140953514363150697588730000485819151927744479371514265339922660148048402463376208762745328,
11695599570363300471141180855470037238904033238747626396069200679630573168461325066910500166441362216139398581720224718752750096792018458450377712291539957892120999709272200471608643268064370547631135191039528291422840846658999652447368124242975493327730767060833715752261288535368476182690171019815187855567,
13096107557208953167739351231157061929037516731013962149728195825707738005440199217035229830460123202171384215392637342485870625704853356473022033070915130281877898408162804360509864511203075349769189625936039833098637074624585355027386074368245471553499180307318050261976246053561807731339381274696600929996,
15246116425867904682204221993743344432014683818985100846838814384624233808106737057439194011744990806059306704683209632471493376978520601256099970663395020914596447143963955115391358691444531091220899815738929129554372856447300395586570884584215311611115002686860369809078031830086454103574430931818475705413,
12382509814612570902450589542327128143112094354807661212043564621159495985509908036512506578727873457213554240178147862119233884801860974031474626835721742539012152278064879384049327294880418964884710840543008978856550339298375831357395038726870577749747607268594616682736689472612971040829616523349245821226,
15142423305721044593510979265523298997577979763955174019158785270568558065064031582104961429319255885000170754942852004269189460403160981653714635014813220380459456716466724742246157177720303778047578623297006898843988838632302608621428751273893400964266876463311491068030410540116729382540066465344711734238,
17177826335413494793438727194170932513448813654046842673490709467103993818793043508147032517312630710637798751717209722267546928370183966728291559422511831136432066125028776441622585627721194417996807399307064790203224428004017529823984801041543204985348141315826476130413230333201233266665775112025370338364,
15015819391349147244662213711153523764579052200153130209675797161174890841629989287628616349431341640422939884120717945250502027553489871211000474341873489769830060516927940254039403290710689791740780205290590635331990610254881625074037282121808882059882783605130120911235264607499081817072789471166195097657,
15290613570519765738103376758848931545652392941969213208716296001122569504602021033295331043722312021458878785009939389936527497586276840675658160473837258933266308045789498139667958295021291939636944337440266966302582768166867085479883065382042020120679031332285467898962857688783757465717357314403599991551,
14413036065324043145817178672234028373679589241193705335856124089679867814357597214001791810408397791395126609380907347721147535263603953836266565124848288947147044673820823482193299782134339968368438991393936973145135937500258447036650555631283199398661344327709299938380129402403942190420287315860099204252,
17764795118815218768294969347003670488409442381320262320070143067505463417647875469781208499198383684665327551051906293318459809823242991890400608728520798571458867070681611578246894981337310150775514563577458635992753931823726271098848062095470820917953666765530200722985389848992485258557376355527423661830,
13915801736959521683021554768218212666625979058418380945099747099816161228328503714057399713615604802929962339883054406107674851021142278194391441973634493890014639347615076099541639539203446360511542367612765816964524113480626061243393597047955777518989643733461773446358746884834944948550660169917065625717,
16070104661945312298726705969556389871610899977138855095514105458415569939296177101710910271240866274561027762740069719644521083554045253340378861479268037011703003189422224369388712591363385513926047867950757033290056337097055342315206391731983378046732284500881981239171169751388958729103411872959932748160,
16286746841766795291677935857479060789926820525521346264650937369221453731305737657190743327799648383574713853620491819826668410246098996125552335340364682015020992315753329373638350719865557057510349451564736139947032889770452969299232963199527219309194463805051409506065501679654516694648639854085633153866,
14056143836114266597123040237429388013898052866726114177830750357887982559746298509077960678576585596973367403911948062341148400204023379071600745295424780582139167477494518622792835687310196219771595345009478746639775085691366357742065607920160518094676455354423466248093889152545549834146679266994150651603,
14058436942263880941693075315536603408314185369386722883872066693539734842931500093176323740431666873855908851377355786675694003375454198804345859404476355870929723990288944340136866150338994494566855153718302095958934132616149944575528818666975485692953781572158017130255913046226058881903333985532011561071,
12270734033593577463781078481312183094011078012414720813178975657061336471885676726406720376085488265007670231986220835787669998902190373574263464228970647344241842171112708098240014153173474573209411716960280189800666511929733260805893935748185617202184973823138489841567761036970589715828505843112116508298,
16333402319177436960884105008254921978973485707345521782439039321383498818730135134098595234442584611680470768161044658270957491374901070039971840620227738926340859909023150397787538238611221606221580133248970854644804827715291059659140438061816745449661707085978836101830268869369212711846221496204068373513,
16138133846310013221334382376553920840642886900179593480209491430812122034960577667368044731876371361686214913116533007476273342098302355479236189876973623087140661453089242189282609445202812857193453192908943986347699409035019695691740426452351536368531509056190988983189196405681704311811417277917716580066,
16047684190892633555572436863631604717039523507699674932099649728868387189174503839295200867444525772459110271956893528419909614591832717055828394728540233266819460769227291619685089210031711761582085849597958058776162509064276327986618134095797292548256079715785976345516647837786615961433512031732633220597,
11558114397062812863706605009000996038562790930160308987706078504024487152100403058629383370372212967774538796511195795856348219877560189588352468981135785827509315679818062660603153170401224189118407532988584266327798223751369536806309748972807601506246779532480975809252385732217116405855490970226690377533,
14363439129115841005565383964430658636130108719845345095810420947256379782318705943559714382829262911684845289042308802766011141981946359687353817387060559178259936730976662288682430427607162031979096320260036085070137015004623886450074824366359674505137910285150504252648750354520191838962449065331700004616,
16149431790473255871634650878143949733322251049040536059962441133993273979497921582632013160367525769787504034950748259580337816817410074067380240186345751499021202026034138637096857195237725694955198321930056865660707869313661411551724470700326038879933184130101768545844183510502874902724896019750840345714,
14074909299158584212971163328511340371153304634902320851678159496780650617702308326263109118721631382334673440862360047905901036219661403711019554282366976913672366120354560851039527222689116841435152891938492536033490930374278448807457694631862308280081932754051668574800658914573020199094220103253056534007,
11995410411349858387367493292377636918429836988828896109689555263612322511803771495513161010283041024541456571367495266947020241041636044503134539815154075133056818003869911835673210226532266930947230168595345556432168790433243582640829043987383262138179113665917027904283235227490186238938774315573861994886,
14073357675061302344567395245484835604252086553291417928917622282329683353931039786468373466812316344036597709563336593862769538321696173965366475705831437009567353386928652624575575981100827396451140824676523935477270120543265761693812798407469950943870745642850693389655390453411057431633692677394070263226,
19199199823105652922344723434904275497065827712429357999431445085194494802308370825561851744208632682129362613632628220591124320815493628523895113113374616656393754688813088081199714028146491605324570690794579921156583275260301047259713002231668285206880571636638110866850937475282117536535137261739885185063,
15397994143605314240110998287449451015829484657190282075971643001432379997871903330462102229070426837554696992014678340354748263256962401027807358907330991809404467827571730871889001934442350353279181495103210519583145777187119078857197126014488622070751716540663038397636658352524043822984806352744718107722,
14399509572301240547408355791984865320259904022628728770799322063867397723710416403493216385006990707247529956248509772307077743806482004249383033024101478435237629031555512941117053561710156252131790916348005707812050527166128761121106471287622605593216088930474914131252804884454036185983662139509367343820,
11562921551445113371799053346906681779933255583686382988940714195567436489490108044741823990988316114917336739981929718463555488256305039696847076031726466411117344289357344010197942875028501204753334445013193352755046305930504994085491796771354770156202067022102475326984518281728910934469594961172088731392,
18441978193623783468728144196043774578663096565571758672666383534415129267514476734123352179286168086161345916276522730235607333778826787147669117331841369188336902238581536717840936071098070567819343088140626735643068669284279679832169985961237957370160847231052096874093212752701982506748069829530147459459,
16347086965512729648269093892166258442007235088614167804111971586596904594408746402897728830587012027812437394458935526657984469374270260133774109146065478147365195830123621319004407532576369077309306988024072344546452455244125476547687087187741225873464282400902008895615909980030932098807544744703809349909,
11702198715611799373735534457662650796231225780745854534134711879380677191320526431886798797896608504241950835748889427648511324521764022859055780210843713657235860996644503395232052241310821654623580403650251990223157929145784240769673013761966680115049310872227538529441906900845742334283624319457424611043,
16314190017463855257465554530148314191955006747803028631622702759775247044186484212246692647632365284612470507040200423104692090120904063251447665324020026805755190188053964264845334963622480812917744012057594510622986135466031148671298315500653340610966183360351690271160535077440907845676397789526921334784,
14870691567329665746702903344428808459294563962726518271175018973569502608624765544740501121297137570264369996824033616848468678180188263294669480861268277365378914693484378927676141367546396744731250110809930793743461698922942188960372042819998385794445933755809588713384971969548026188557392747507923539673,
16162582434351592201523211342531415921000368681340829304646133577756282584899785600245654480421340006920364766465638759934898398746148112980953252176172013181362447999222573169036393846936396873889109138268382048211216173982741286981230778053100994908868442434705584225894006207401237616555594783674009205067,
12453979190626970530265643287873958587422789276011924040713647013842212437657432924859828987153924534911206579086197684945764310891693760691866575017495429908931001587714307663346949830034680277674125874889678331622827643835428518390619417019374015560521230704679762608979170744862764802914105727825806402587,
13942191566518870091053216057317394733981876715980810372908097552682702542106941376709492515108483958622108761243512782386611135016081053157705496877620322457520799879507566537344005122603750653999913241321126434195428985400036136382371190413259875960466115024810972723016717355603260448562528936278595641786,
15128689753639028516036583562613122062569120989121516123177629651728896074847328997309801481118957789142266631439924634173664631214084661905672224128565223776643519462050772437927601888166242734947453335507125805628837424802853308946726137103780048747082397878629527602531842629449355848283396247893949866580,
16314190196782855424496279582896596219074406512273743274342455065195365278370257387835295505125215172696676995885100152691600180730857779492622546647929550988778554627176341367823594620544291621058277185167155266748042417856717852360640059993192983037109590177617014225682645217797042557002291318087104656410,
11841909392235889904127650336414245674760664483475239043287418245281882288366552458613223431073886102210823349356303551401010411178444667572287578149345053825913159448773709016089712766535280262627319114639814121992876129111485072809397939223687398835686191587351378307850997980120841839105395879063012759257,
16025482853027628826886614186989028152319685598999645063350702420583884884249589113803737896013168035155519880653754249984288500481091662954949057991810223809882641875061264015847898896038629540918844770919131576537858734379207317005049082661802794116018102150770770720355064628223586813343449975557827068729,
11235585855007089284284295078266294495803444959895701314639686843927509531671651099849987028749762326031223778852680325437141138578040412501197483951434016833642219139374266854226000184897657702923652274295288177009314868828997863379921173774291404611096353763036479792085384909074886307439307722616618209666,
12920262248943881330716042923853330051104224938002670460078013632550390322068162343013669824252133578738441732589349682465423922492583981489226199322362295130845752409385657276927260791586408815623148632530461210104736691214022837530675599682572612990559998586860391203285156245488714336623778014044584659815,
15392505272216512642367245906515449904212712903230630944906039018135986940098644938897350785044219873186484153359408480224992624353646074811345729127742096708825087010843134945509066289499460560834494310581455663605844557557427912183585157781966417516248677589744960382883347960408868803194229672582347911929,
14800413091600694246814287562218425276871138447960860398586986444409927784797541696255685007140140584073093503278359063245907857987094578337698023105449754335843236707748180217610366605329306860184656934761343468843162728272390836284153387170220810607761890437708804358649674655078985397313269200392860750188,
12297226955212009432579233353480704334300391159604914809483354293027851131075849722894398281385202837434414261371087678802527475811503901522553006424936405129974681044108668504865707640510329205987062982513130779186703686453990723921731143442773480466796683878473809167494238109557851706344906989740426698867,
14220722877559981172349616750715826156502667477065670804838882671157773343637561841958088809384031286289733762951519695374511224190359004670138081615548279645510807980462360260621744295097109219999117428760448623235657846349130333896834801521303914597184662732223286034332234707812571336458087595638796688094,
15880231201934041574354469700216294264859399384152692247119869860991940516790735492560673577868531536518899759059255720908478207877656848406608726470299599319809928792638788190297339957793478824184291857389080994268664628751805516296251534989557867175708864631876981799704551919025659081893965307155669337107,
13191645254671261254465448707012532900072719644336635363675690827493615084800536334906411567582676440462941577532920308609099844484911540755957362402600796831222690549875166423573652402859395386751895291222218325356406987582765291474241319877320416564645373477189738195664150588558898344458711292275329044892,
11241068377274150570814284814920198685496949019948794486764883244844648781286950907237468020396302084035052975873188268436950261830805309679042491490885842897220906672807511051767276870057283528713927427211934130608920938688488862567883488487021465810100671677652915289274875284487335341794249074542810742949,
12453612252077243961759366608374468447907371850761474842810002916002744727994473567745174245613215017989582830388684921382535794699956911550276879859414144993909342551209080846753640459326702577201876110779070445852159553064900443178959100738032463485703969644436410616321333655533138978110109540294448251726,
15419948606739201319993123558797069248722036425456149655223990691614686621174687802469118782928687637162163887879135292918622219193976570004640109781295036239195551149840154169133861592410883749221749947743032264558449503519933725202242823766196061236269852427370833596068837579047653981569299325517501546612,
13191645254669022151618044787832643740170186258724046523824011808827663187495626272074965360943044608274309876410225692481711148893152721851448285482844921252356386146801095582122228744561012012473254279542531927308188885630208891366304435291999515606823548841112604936204309425203460693697675762393495433611,
14154499662799900274911727023230887292267440594517317269197119641535371295378300677119708876778706208646414878638898514764716157425704606513993665426107016809187492550139760532954118840164655576419249896541172396670937631763734734921795777482040571136457770274444478366651832876887945571199391592210345349285,
13958666125497540856244382674134647010807245954070197834893499688792378499950147018433046754571644150942287293451653221595526203496819237723389747493723029572170380634405597798391023282876693663113177986555222262030373332825331595368589160232823933939264521509823290284994902708696555852449954899930816615822,
14789404892912885085184046873344512899442150374554995335192076883706537533031309959009524496731660200105494290777773252573324967544919140990432431873047803542670643840004932089289217675788706629618786700980996528314901788038444801563793527996278644636077123451721129361406292977171605477920513202224017896191,
13963524087128886185131230103806548916728409252409420208915463227802350188069542690343215980504733481495589772891003848741802019049123606968328805868676914199552988563923490372643244415983264938003388133307367636357009768025362811403846477648794881111722225711569630583954665911916058224026980157970429976967,
12366422296780061499330805562738690605699229876066835743375498398105010770429200185713994697099866266783346248867394889849284328007698343565296068483832951880786281700317943017414598922066346617434618813627661578270474725599326961351143652433764380357068819050213643913062809036004451294202696513585644702584,
17174681797078491825284330636495585870600302606695271157984220360798455766538268614937685245402464974847958936920379570071159584255683320928745686162000629789754323180051788078972574018082273369253026916710800894424453098296991201435589725460618697879295219426116851198651324715529508506781466238094599996921,
13038108196767255113852071636879426489025075821426199748998464942222788807122978630202198812724353469182925367119493664165780809047142946923870220764097390238792031055095954774959887583851985585477376067759988094382135760630586651796205766780101857145029022843934790655749930998488304433650193283696749683747,
16138955037725351884975601281247840268483128674329884450837398228214706982953492759040294801068840266828712895439405856516916244396970715271178924128203088007976355796614236474381868052565574742383603668508289606127507735498470694458300798110517126272017076769713932418322794334607739898546407424976358938846,
13833561404824403277871911413753024812692004152295815165305585671992720429676428024045316912434849304841590963980560691272276062068033253083480974757451326314554449374626561248533142750700492888758895085653042662017564653142002442106206979317133585109360586984742287690519094487733002226815078171463315400181,
19316942411583695115855446502311992657733707016516223473157995165876083502931842734664108770415836982333524231345778052911880305275477302490318828358741721298592784246060122849543032846145135858263431982224839003173887913077046685828896260330877931344736043137813772654481314824275253821176688864679330166101,
15408971080247374305474375761257431958314960267660908959583013787634458046380753104018236878551497537189144948569534898322085786478985636895415012178874433133008351849821765833292991138733622552087960147864432642468560317543425585799960180812007754080224438136115616014895117049188770394152201849034554172432,
12892691127026285667897322978338122687864463811344858240121733787799959325820453424107298773780778684435784288791520076375535362116486153636373055295596052552927141789363252585281237850905085649729127351932849210686586124254610211964298982343732186792895303794355674132806944027431482062694888509405958068803,
15425437355035587525092820915942423836320141611176194448386803059344600490920212973422538654716642507983767228173684079319206014095260129482380232397995808782471436222422370669938279861210623462881903509789803231849966108839040648169839812297697825307766929066866511002466668524385657157880701587058944263889,
12432587423857025901014650295379750472478263556636965030727370382194654264328750446592000084046776170662977638066435135757011837570640376025856163364134782014290749015798940417802371218154486172595493854421710629677210679784948895015828255087650342185029193181333047341549783905934830585093776809091452178837,
12023497910477441608463609133499098032153828102409147054617835689356146950259735953260184603261247951410664281994298216340926504248289789203398079404234478935115820544515092605474453844489860348843698846785873577314896467773739821155241384142752490187424913066701362403492789517134299834724728873807347692568,
14242445152543126751500989433152134271112114291028584946479392230409884936916136483801060224120009505466812629756661388771193190784865853236739001588640229579342383413407915437700810579463978241658160813497571932607084978185543682882486656149824789078105971571278145021149693355314506541482440484741344093145,
14426685429113313766836636747924229325520317781006478441909793159018193687862301195196345171553290566835571114694791455585309042502762020806596470819942903692382297390604423292444063010902299326461220495551021359194039151557964994769891126861504999079762596074906882883304537250984385160044046932483040686493,
16206891824426700200284830516864042526355648845744723358273172025673405374070681586835228400199963781418449132439017092418362017796703471520715199433007594724423723960000909657600269892761411749750239523100469589462749060419857121360213152266091665158170470947450577329144735060228658554034804706655973778885,
11558114925581515371118372090626354264305718002727999389313789882867522034588954341234613461269912002259254830947390878976725627483397364409471715207895839401342936898090687138626892816725457038157048508189934940711643958579995565018468119866758969876939728434133874267433145231409364726916732846926669612870,
16316935999103710875619279321954219892308001368283601048264252668338625429896018630901112253398834099320263689540538495411777333539734349678782160874659439067219874944951608636542352973827725464822446358755803789961339796055748403787143844102053168528304488628892286116647530002989023657984593190357501991818,
12155371958334115116568498621436665514160049845515547679699628412514923986927571200592753580526747899845906073819054287338584742482113869293567622516411271888531068887387824765401775009872867529799803799724403338166628926476236780874727824170620471861131144061743527797366480659626927793993037479935635613402,
14785363879730778700977037398360730744633780855796071684903547949532506239988701412480699784127142421175180263953287576060497219814584251119284704074349022926943562416677640623110900739045497150148046817932672343468478141182533987994180077913673838752609581112791827315939700281386805866009126128015906231895,
14058436784861616574070796527696482266144423509602890968214979355517649862213137449217693642235887037441082430015895133110798816593531153418532034039509413103696754964434528535695533407724603677208914111894075020146597601394345644203431180107512746178621703065419385159331579192714696394146291431498347966525,
11558114925581509485236885536765643753727820902595781677325045309567141968214075288274149263668718823604521428333481290655566261853229735126138428926144792207505292413006843837971579493988217396447519269357593297796413276156205712213433149054478186427907140663170774717836273832652075577221988363102947668339,
11836974368561756315545380868003040493094159042071494051527915762093239920835096358830253747718285886324486696956136796155624462487035576743637555443105580689512466001732954711936222780928296647341399199352286889323415325995592860211488075630928040590835208840365321253061403335991879082826046288140389043088,
16266903963396965584934621732467247093196755567153177416415486314895361564921832469737252120798429022120553561962162721759429198757747300037104891112262699452200598093668190055156242142583085201375323395771931473048192705135100921810775200583761858358171912146355956193231827867391111052203528120006433711072,
15436414478546101279325755199473675187505139187703513506891616959488569959574564998712557448666818579300522626371230098942343217683184810070201914311073319208081697188695478683050478119589375176705246112430965197955506782934559030871310409527095346019353902603783117085816375011483172300303673292226768831281,
12300361920276110987699560562938576882717596741427430826486624828106572598483622912673890090980273513553941800736473846519692073711406791229217621737931938957197321366173125111005220304572605441264714860141892272964641683649752754244974840901495939511415896921070617901160624432880332325914581316178824432187,
16269433372462126787100319169422090046973338281722746588317885653678347993065319309557872624614545897953284516557890842997214010311660590561335633895786125706959958653302196305792248739743089089852074730030260375456417468535944922093289783000490722040451487839625241995988528274428495511896509898774775137300,
14242255514547279968282343219896743572433054342285093770867169026829985505324389128937522093895858616460988332557287005766376876836441105812209868445781177389998541367429430103242442747861490754211917208057152890860457002998594643690456585175982156006652223736789783647331110294963252513308101380890520896307,
16987824241868940256345303768837715320239690757883648258550233477841949086189943608755680022330555172374322326945714470565264658142359114567027785807698256916056381455676732638699627190253011204866785676258442960704378822334722451458086130873269180625128021098190626582961167216328875174484570151014946526237,
11477013332363732795765192844581701347275536462365784551125412802765910507408592500005141596752872951774434366316497048411536340051065698588175259640621588589038929747940374555510204474935465619574474968657244305809329125188618040159488977109507138481793412537914938090504623164477928690262330510128568025151,
12150109033246342845142926513000603587517784869585524805883274788123755226959212153253485697433307763193266769975267936585958703697524610338229900879263723821403012468843150056185018622808490100960522117380797719374904167888261525230491102445600636368967871697617603565355450856730946289214403202153163871563,
19379806939561987350304423594347151553309235672949493655509645706599692850384860272297024740008911675710677566698774685150072994868601833895376285261872951528008482928370197714957392559342650556703607791890660465655986253999394449241185641805900478355833045518556564523873241993021212638451595747312664328504,
14785142892048091957327206351539554060824950680736466648643100739448727408335257080547165278357368289052999879683433654402796288469624762256109395709405271742216671709462654019360893778780691854322927230583505038516592593526778441046348103807568927566704064314508100153572596998615895249015664019356580360747,
13225539946627833888551725565839101320871526779134913880722332431734447819346030472948822977149349040963318605012923494839418358682438321541334050510516752109323317203395310352337530803800346580634360315797856955233375690633841694243523078709608741313185015308321548809768170366092389736414513617996535095357,
14391278376628724365534748627110141091616243061334509796398740984204584964174187829386056276414247315528540426902321345240389498476075871209882403639504770135789135590041925977887702629061004123867795990220972716063852631686209533898814047001750063848284569732671034452867553282721719340800341142217591596114,
11693820134355760230708084122967590485444217611904340108280982710941647330237553077747120714827506513472643341300631393509209426663933893037791493492061519522109333622322936172845459021356815206285803899816993066048973726289402097527453592339500361797015473578312165224077914270223550753137630993931172107863,
14412375877526723636122685019796273154095114470716062342901068490157101288888391839761402891896726477399841476557048637123111923735182968068862806461678697297838717779343712753829910396438050630641390059901669297715233124751994276082778276891381651159986968119730031202834134451198656674661997730194025087146,
12599550085972501519498351138506223288854367525550229705866969812205347152602918554996094444389220745664700539762927251529611835838809290596444326344286367390071196960183492559441213302526766481551486511144590696052146637050673875318371039393773060901377880033864662641837237267719800783767524937027652978114,
12857646040873753854108626714574788861929236446646704937957625696303373103604553005549302830827681667604049950471926585234913461886192035036924209517143871479135488871133296894277287789030290669085102785606204241809099701109750195003420159613539112309644041226158960086821075960338218483045785726702093619311,
12751310872836569525261101747417251922848886078781065297501691397576602089481000742639844502414829936961549566846183601775774604264988559497513863624139123984633147334690052348918913425015397582788095638370939929186317739558360826209235306357422269163397105147423099861667222317262909431730431318263834244812,
11537320274652860598094969454096105494021775034359195031608497237969498847327062548515214948755025598119773148589039512505475294321446563445818981464021101813848508234475872875116482685734258348477355659238656919903926430171907981176152270921520876955687955874113679351193497559787529471882081134731287667100,
19427151172163656641290737627962015679935064898796347642711382304775603103188510216555872585226480195142787237506334352219026782240754706845434002854100934579218213674912602768911317101317166491300287593222069057912979921824960360210224257800629868924639858304696723049740636942554147137135668431201425181607,
14385386865679763490829600855545356348908283242060516712055547446910509626788415372388958164851906022477580475520463073423226266764015224773880282939587641949317810671156940986495625375832816480369252005214602852699151229917268766977758916739106573644547134778222390872238554487229064306703367190835091067875,
14110603181403571633977658089556716957263345009330393424261641460273692501296784840917276316996467030916102121656881448969808574786163761771025635280429496110364739679762046230354760713877081057064886502270494100697971390865176616838557794386860750987413571107817859196186777549850891003856531811753321529611,
11702014513433137984184833880950254654048541004022780328422274681740729815912068623918686232652894497091698907747458446216248508417752257735185463671383113190990609753654306786285467642550991625907501676099481895560921899978009524828525641714610017017185752329061580508998699518988519286617615862405101750018,
14094128896095793559577227571051214110180577009207838217176092780601620493601617088065179926680844307665154487302105211408674780557705874422942172027076741316963456261236308339034606558740456449437763587238520481663863544192582204463878216179667748734592335185664656982843187487860942165003699849041205071872,
16176617197627572088904610905921471209088479211835339718094092378685765869471548896260497056069579265945190834782570468086583454478344699892066594629614303142364475330512228347944713783687548270597747414924322105605807642736053272188391771688217694454644875569279634985000285293774839555518835065515067832585,
16118964599357286759254199316993834632436134462726641371740491890764642003383433795261471713705236836561049467499071018496909970889259105448924547304788447791482733826379122911706496725686481489833694314574923529658225923220973064230957844535131139496199924271476396762168159563008131758672431066663779849356,
15123199716368619942559258012293529401874387799157748486127694235909571763607978662044399202141344732142571460783573688567422555288660345112763125633675017220818803515257598711372379202029888407779445790972740581703607663777277993016193774147007454415877648712632313657397706183254596188114731665011942184757,
15249430752146713966076583981154897370641640799267310462757586487443800042037229319722864732115692602837350278595338171974856171933570218258915593659792413231529460618425322747512028644383845113680760893043081465700661824390404502526622448117117578672575074519269029068768555122121862946421266309891610948633,
12816276371133494598429915737733560936945210998300582030976640461964067965902314155584277797061215965265603316846084936257127216708656901901110838287250384258316679010340647138194238250410226875013714234753590407221903987989735049175590223095605644291601337553437386077579122503036501679582333704114995630338,
14206755207789184015875005583674734966261101613808003781077314065828387747422116520939226607834990368705502480492015018817711011137463916246620863394255685710538197689023295749940532129480680339138430265554538919259353035656282500017614361724990082738515980720237105528978768963248447655128984408497624208393,
16297723778408895351857839210781136980029255731859340369661293486758657122315774418486281496664899362732853389719359212619151924906698712526308216438742999204676322110079119518378859276314521176588485720029593949359819490620681045440896317889064681941380171382795677618269584289680849751136883072491232957565,
11702014540913869589371327325272287105413726966632200993355293181892251955013265302269640333700842039378564490606876825353305897963385745414636371800663034416096765905365087695793112300430640133896025534029634663422510676301555838308543151661822645572448075672267737084508032545925783669229523140575607879381,
14355613210512000830219441127053550888429191089856993106232703936544575789754111500051510873966431945980103287291956380642835949293144459013001864216739830375165919010411952887478465144391293444370220391513140836547267514616328559905672969862417437064207869629912888947815071715340054749367521158460824457216,
12606377153539145099863995294722102230770127318313779014783684630336696862906876044864977658407295747342782722128080384480627412297440703062262726067385591391243281939963981106485588691002882950137093729332451036849768459290622945813083071434984543433067195715899883751894529094965394133528693935868100973655,
16129936847494874136620711189496209050976283247998506035880715988460920213232128179540074460183995484954191981665369162513642818158469323187054045073862943516678066705247135236421132001095738561129431461266694435193227215844010602808969704367400945194735599288486998408531054995705155640685084839527197903517,
11541609157353305329974372614228908443943576676043787620713546311812250069804497179674632818266337636212455866028545669335071976817245344833348126520823553769149854244373563503767777764740046557509947266327032639103907424458501256664068878126709934442928598470679160168017087060060104151401377565456152225591,
14355613213129233529328554470494888948526759180518953488871854534204138284853543362112667242479493433492625767450385605390478597457106518949416780187983964672792672512987986424428923192485456944907333507394354319627518722784653893417513149684335314176441121450804259329304134930736507380492892664895533769862,
11686609559565043105856187978734966983657897912166490777743782811067777283360762226310320900262407290951894883122439464234256852710547118209328076743565953820501047567527290785215885019281058494353114174267805282717689901935301775617834523854057569454741933574822892892735570136838899268316923813025425077971,
14160422493030472566088423432409623839942944006268785865976800653529679600056555441351204517439822300156122894388478418189312998311242345944137669604936902600666345284073594412382372044443134804281342787519087310824822354329031016787394868830722566195433867799615701664615950772992676957739551891908568835859,
13343333299401560732571403215343096558555019834651562222312576686612624025372860296946953632990308464169070960767607364698670351211821914502647103325907144346310943126806515936623346233359899373244504841901669223086776875595551106868402672512519736753503520888254024354005370419440793002826113504279518972859,
16344376450476839555558703969211340298534374008077059596822729858946145813218740233493848803969455546316286630914793553056377825881735693546008041538290982982451884279021321053036598232210265972677067661629951330707549547058344863256152728901126646411500306879961756842837012133162674338952029886335345440019,
17597182604031302236452971188784869091500093575605427844145169070702522309330523150524586317500021771894950865890479758454715125941934757762460312621763235249187315754694084995392089693426370622259812212293430286976090115018131726322214452451949468608185421332554862273586177146362649083600968297685667317474,
13497852268296789396778102651662228051082130178064732413212987532423153343236748282387344965125968069881914859163502261713605652855311130151692384929123822695434258408536357335178088656295694026729790957278877955843629015018269985109117608706888692814636923585736024581089261237388806107278458336656742039665,
15279627875574632598053660088601410267353500315457420965878747348294949503381109849220796685188654520164292675757383730166223517070828671897737517088137170514828395331762471483105976918909871290442533217782676840187665752060624891892663703651154327097708812775136997738512960989778532876341708677155243935491,
16159705978136719761661558259749604977265901767325946967880886195521276050106675970174272196948598416959141064406428128073954652150850946204982161611310144542125178425291072865605467268968853707970867901905555571223426744565232339806976690034080120861605750514826920509143918486648746566170149339774318616882,
14776880077927263434638485003794169677120949665214554408542740043790306903029963964607288903194826221654660042671412668364330737844532401201804523064505040236883903050366125632996293163706106452625465820997176951631123645899995111594578853807255060346468679398019397637801226002501075570770499679779262670652,
14286360265780625191094633256737563084105040439688846220252614199167263655480506331308349837524397700803045690064416733096029482513842862613524970272347487499774397776048889757151068378385980702978008522807163187121942617101900853308613236349311626433229299083197550859740233378518171571146033232828447392403,
14830514445661335017976288099071560284513159149179453471369378651993471476139152212683303862029749029747631469529511535418287192846195845031986019927839528554816679963951368303805601516042878206728219312025077789318449095092385806282402406239815953884834050008563558985796522273525463303411954754624887936082,
17762204819962180662465446991841221380592142871599246960115281416134151799180754679718484960002029720091453144133781304090564852146199490434642362130987906382598789772211313927923426270872529102112181294771311273745335132819073630646984103673457815924812744101334512588037352355929186379878541015543452858645,
16333401523567734212523889725637030147643856737067079950073187062625853776328456288555244384421261003495630654903548052251666874761250121180107375854885918541220308785644136629098818780941076260833410584357554503035539047190539409696662652116075189778717368109105267247549121608239852048978053778624004866294,
14166378652720582910261999424056913096722769534595437161916736784491512698725689086762023887106898372192765066757025287878264107309597031398435472561175438766128434116561676339006063130809447984825843795009158193950884239206475676128011038031086264860600757463934990511432715441576058642403279879194725074656,
11241144271413064975687060197709922182192420080346357155594111098911708096510319168801656145039284382617855871336799878515991978584502953386702415899194454130555718013856068706372873285484404413710680201670787867480658294893118690961409566990544625870209757843401997283358769141920651697598546967307225924682,
16213089387747529363945491177736497660824472258984995993335973314681442481730522364932822740299723127337436890083918513948132192546496048297800710627248186316740193150768630482772733233840933093359136857434087117076027968355934713350107162816054834826725904819059303747391708175295347377999945820559336849518,
13497852188012713203464449685435158620275195304212102094795121401943452986851504844422571898543806790143645905974528156778759970450160330831716386228647708289502769193444717041431463644879655944981407776009204652708003705085784459104116619160305549219997732285937066862993336616767780606745977211581697983200,
13224854379868690424188411380052492055249017506957825495807326976493043041375213323901165004699742467157073975754421790749360894436531156921375875483405733346472672251579292020596216540775609736734275176712110510538746119379327612568935494564113949404460269142840429704215596603946979709655193725640955820985,
13943117090255885782270005477904201225279534140270465460456963353780033244491755441311794928534849334685351373682745859411665403424000236050842423852993135799942225714835747638039015262840019399369135076000475522105960862047157338037894607225385465349911577596660780011011614494447558519280427384426320348945,
13941963129379899969149874469352708419547770612998383108604316127634656014130817618996092639834456738242927616944544094149648907404980011320183241015015019481634362113222697730728322260127663039458361364993870887158242850581319584336715164356658605328368875935242742798532284152933314263117156625815225586276,
17619056941170414958111883643224934410382971710189580947404350035919239500867963647970752851705155562576716061808772105262063488900604685519926016068988222438633580324418120654499563423836262949115118112372010418779539029437885123947986551321765075545588274952198803447245614820767737028127765557016458064741,
13035037646820775224840292498421568582757762093344361656583101011313334160501358003607047205443793166239764506616468160568773184895686108491462278481436300848623973858064708937825476138654454473918874769491209833989499119343798319420340643599411468892132969120618847236449829379439490710777982671607314403880,
16031689063408425150015901924576829677919029292085550788977389447016849070852419852028480535162336453126498180279832914558982662614801414803762258011136479987548785668376640207032034198985051305458171275557800467327686978839566651127855016189763778044256656344079994764364559773399531646495057665354759574382,
14832751293771630976990017142788308323689113936020945285576437537158800002298624872822808883730483966475516935995536126597483901189842817777364993159915395029073502005763180849660665773259474381274612272199147855038272641341071882750903020002820777163869596941709419697952762197138176664078493322304809784437,
12760001317276402348928599288233638040329985259229867403096334360851461825965407654648552686267552585899249331013269722861178335665904353556135596204553396775864688613969579063945960457559635460765668027066906644370295107644900921970904838658457418773573236388252696079974146852695133922630204535776039889227,
17543049753266771517219529212282823069562090441886701381652418424668997724152369554825914984014193114838717285774854691404356255538254228274740263133973872885301197146315846866899851287712919803530816378906296656085888882259780360186626224533506066449327701050654854541872770639078601230950415351824065997713,
11547571933512412703857502484542585504782007221670760914505093504655807469698167522342197860951527541560950037736424864790135568583810652624131585855047988242802159330680647476441235213855268436129190706433449289101295110755891753377408901786435513546927113329588462121948259574626294041246893657423263969337,
11557261213079172002255785062400896100165836063375080007341038204984466302782514257461655152752988482535252702279395759972033773439958217314509284447820973817715065714035428152866148503460231947072152930377248399623272326304293683659860941910720913156686920878764302071765074877126842157244557162331404427266,
16008622362158635573309400991328610100054964554857459492691816347228228453370936677762356271005318688881010414520772018350445838510129918419550106551400348350911169522673347496777245240064608884733352569690151759201225069782392719026115826762038305579915032891756716869761695692666557986137808268731068974668,
18878462183523222727503206296167531148031387172736272202718114649190926370634493804967537191838584152904221449604037014069995626675671619038510994644202478090212373099466468119225713090598972426522547943421797674540243888420339836941724601553304117931898663110464823104654462965621537621736531688656200835236,
12308986619136966925470200416039437425213136552843143312221966545204853269973119086131153599834482447428442018411068522613453885611885547215271780184002491771237622420719610525957056887051598675713367625503690051997794728817151081946419453601302156536306421842113548614084888599858733964567155749716033911764,
15562124406061178152667680646338661361476961455901069806004100710570492699178488875343744825868710648855405687508585453283763987546569933918147718368248520540826272390010199000976765578223559987134177079987600858658251933292902579451115770783620038526161246337196625785641347927599217157389379848544277280016,
19559219706815578843174505392205210382072144502233679929462536291565714442401298155183082717271762995074210361250846426812381169570659223467808844974459462050514864231049298551777123097058764167256296123054185282562934237141925729928707517436883349437509565290917661591259549525239984590845212716160074822337,
15286382398220964715704223474489882347136264117367073048971845137772806955070613036841286915764069161618457157509558737029921425509285224058426991674765773714688071568233617565058424823678694319969724357975758294985388439927374991055680439140092006236754896376395766883612843027163406548135523959579734967793,
12608670645254247211767910251559046512932006339582663523546374874084632898988482828474799955335073572929743695391627895965064026769743780173098502230921159511692307555563849557599090963399443857917472021172359955488509953933586760020948755291900284959656851563980171629666060139642985810389123438106195668992,
17763372584484286046817771070195041016189380725200667801647022713752101900428070758879362510422559971728814106866972516605900294924071790581768832277793203260710059916169914101806112741573083626355757951383516970746183209944621391625902373120030711966400710660133089465348900510563047999690461271630834204672,
19626907370420333311963014255757226555360258215231245285131372283448366786319788125219846022206144154827434885042213452965112860193214910649093607461627955216203487683976362748004191514550548775593024642242444048127792875459098800679724409082702297350708203615338810360275303598419063279014122900284709500180,
19621201585765820143690813725651694958345121660172555642552576219952298588726817261952517537965177689675481657433992031783488417611495025483753605670091607235245607202921745936160152171240967594963013290618828919399087548024884210356264039884903168526899480597686889756557732673104842470461060387009678263366,
11255646886883699701269533204818436397272374647110442233060293520235812048085609174009008624251970356539560245678761178781077197955646528687355142824366876245097301138546958339519678193168485712798636575043388020397846388926379014596519577245888608245666433062787202100014963791596749880653123639867101639738,
19547749003825194208392181066389436020010230560861059818093396120083691278160351650740738786140322327866696681074256227271465080901574561350075381369830931107811549164192192874561605167721797072508529442028041996988092581019629733359116029961313171024481983068154401283897110922306695965989900876144351720715,
11236570394647153283074610247501477198847643518849992381403564499330280846947605411032148010449056591036220146490694397447492003514252941475439613597284959644058789130384618399300470865818773388417193595684425841324735873123568724359434296596163694359396112776790844178768285877736472233239145753804117820907,
2525212072613445559334566569870238186153928909226236599510517918521195810273770274757736822959531378212334605]

def c_P : List Nat := c_P_0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_P (by decide +kernel)

/-- Every circuit of AND, OR and NOT gates of fan-in at most two computing the function on 4
inputs has at least 6 gates. -/
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => ((x 0 && x 1) && x 2) || (x 3 && ((x 0 || x 1) || x 2))) t →
    6 ≤ t :=
  size_of_unsat2 4 5 fn rows (by decide) unsat

private def order (i : Fin 7) : Fin 7 :=
  ([5, 0, 1, 4, 6, 2, 3] : List (Fin 7)).getD i 0

private def reordered (x : Fin 7 → Bool) : Bool := target (x ∘ order)

private def afterLeaf (b : Bool) (x : Fin 5 → Bool) : Bool :=
  fn (fun i => x i.castSucc) || (x 4 && (b || x 3))

private def cofactor (x : Fin 6 → Bool) : Bool :=
  afterLeaf (x 5) (fun i => x i.castSucc)

private def bits {n : ℕ} (r : ℕ) (i : Fin n) : Bool := r.testBit i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem reorder_true : (fun x => reordered (Fin.snoc x true)) = cofactor := by
  funext x
  revert x
  decide +kernel

private theorem cofactor_fixed (b : Bool) :
    (fun x => cofactor (Fin.snoc x b)) = afterLeaf b := by
  funext x
  have h : (fun i : Fin 5 => (Fin.snoc x b : Fin 6 → Bool) i.castSucc) = x := by
    funext i
    exact Fin.snoc_castSucc _ _ _
  change afterLeaf ((Fin.snoc x b : Fin 6 → Bool) (Fin.last 5)) _ = afterLeaf b x
  rw [Fin.snoc_last, h]

private theorem leaf_false (b : Bool) : (fun x => afterLeaf b (Fin.snoc x false)) = fn := by
  funext x
  have h : (fun i : Fin 4 => (Fin.snoc x false : Fin 5 → Bool) i.castSucc) = x := by
    funext i
    exact Fin.snoc_castSucc _ _ _
  change (fn _ || ((Fin.snoc x false : Fin 5 → Bool) (Fin.last 4) && _)) = fn x
  rw [Fin.snoc_last, h]
  simp

private theorem noSmall : ¬ HasCircuitSize 7 target 9 := by
  intro h
  have hr : HasCircuitSize 7 reordered 9 := relabel_size order _ _ h
  obtain ⟨a, ha, h₁⟩ := gate_elim_one 6 reordered true 9
    ⟨bits 9, by decide⟩ ⟨bits 0, bits 9, by decide⟩ hr
  rw [reorder_true] at h₁
  have hnc (b : Bool) : ∃ y y', cofactor (Fin.snoc y b) ≠ cofactor (Fin.snoc y' b) := by
    cases b <;> exact ⟨bits 0, bits 24, by decide⟩
  obtain ⟨b, c, hc, h₂⟩ := gate_elim_two 5 cofactor a ⟨bits 16, by decide⟩ hnc h₁
  rw [cofactor_fixed] at h₂
  have hdep (b : Bool) : ∃ x : Fin 5 → Bool,
      afterLeaf b (Function.update x (Fin.last 4) (!x (Fin.last 4))) ≠ afterLeaf b x := by
    cases b <;> exact ⟨bits 8, by decide⟩
  have hnc' (b : Bool) : ∃ y y', afterLeaf b (Fin.snoc y false) ≠ afterLeaf b (Fin.snoc y' false) := by
    cases b <;> exact ⟨bits 0, bits 7, by decide⟩
  obtain ⟨d, hd, h₃⟩ := gate_elim_one 4 (afterLeaf b) false c (hdep b) (hnc' b) h₂
  rw [leaf_false] at h₃
  have hfloor : 6 ≤ d := lower d h₃
  omega

private theorem exactFloor (t : ℕ) (h : HasCircuitSize 7 target t) : 10 ≤ t := by
  by_contra hn
  obtain ⟨C, hC, hsz, hev⟩ := h
  exact noSmall ⟨C, hC, by omega, hev⟩

end PEqualNP.Outside.V_meta_100758__k10

theorem PEqualNP.Outside.V_meta_100758__k10 :
PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920933627777011881049191350272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920933627777011881049191350272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  exact ⟨PEqualNP.Outside.V_meta_100758__k10.upper, PEqualNP.Outside.V_meta_100758__k10.exactFloor⟩
