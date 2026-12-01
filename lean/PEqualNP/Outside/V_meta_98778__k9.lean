import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_98778__k9_aux.DoubleElim
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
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
end PEqualNP.Outside.V_meta_98778__k9_aux.DoubleElim
namespace PEqualNP.Outside.V_meta_98778__k9_aux.TransferRelabel
lemma getD_snoc_eq {α : Type} (L : List α) (a d : α) : (L ++ [a]).getD L.length d = a := by simp

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

end PEqualNP.Outside.V_meta_98778__k9_aux.TransferRelabel
namespace PEqualNP.Outside.V_meta_98778__k9_aux.Seed0
def packedWords (xs : List Nat) : Nat := xs.foldl (fun a b => a * 2^64 + b) 0
namespace Donor.Core
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f (x : Fin 6 → Bool) : Bool := (17213016027577770208 : ℕ).testBit (tableIndex x)

def pin (_b : Bool) : ℕ := 4
def prow (b : Bool) (r : ℕ) : ℕ := r % 16 + (if b then 16 else 0) + 32*(r/16)
def pf (b : Bool) (x : Fin 5 → Bool) : Bool :=
  (if b then (4007718112 : ℕ) else 3940606176).testBit (tableIndex x)
def ps (b : Bool) (j k : ℕ) : ℕ := if k = pin b then 5 + j else if k < pin b then k else k-1

def pinMod (b : Bool) (M : Model) : Model where
  op := M.op
  s1 j := ps b j (M.s1 j)
  s2 j := ps b j (M.s2 j)
  so := ps b 6 M.so
  w j r := M.w j (prow b r)

lemma pin_lt (b : Bool) : pin b < 6 := by cases b <;> decide
lemma prow_lt (b : Bool) (r : Fin 32) : prow b r.val < 64 := by
  revert b r; decide +kernel
lemma pin_pbit (b : Bool) (r : Fin 32) : (prow b r.val).testBit (pin b) = b := by
  revert b r; decide +kernel
lemma pin_bit (b : Bool) (r : Fin 32) (k : Fin 6) (hn : k.val ≠ pin b) :
    (prow b r.val).testBit k.val = r.val.testBit (if k.val < pin b then k.val else k.val-1) := by
  revert b r k; decide +kernel
lemma pin_bnd (b : Bool) {j k : ℕ} (h : k ≤ 6+j) : ps b j k ≤ 5+j := by
  have := pin_lt b
  unfold ps
  split_ifs <;> omega

lemma pin_sv (b : Bool) {M : Model} {j k r : ℕ} (hr : r < 32) :
    (pinMod b M).sv 5 j (ps b j k) r =
      (if k = pin b then false else M.sv 6 j k (prow b r)) := by
  have hp := pin_lt b
  by_cases he : k = pin b
  · simp [ps, Model.sv, he]
  by_cases hl : k < 6
  · have hh : (if k < pin b then k else k-1) < 5 := by split_ifs <;> omega
    simp only [Model.sv, ps, if_neg he, if_pos hl, if_pos hh]
    exact (pin_bit b ⟨r,hr⟩ ⟨k,hl⟩ he).symm
  · have hg : ¬ k < pin b := by omega
    have h1 : ¬ k-1 < 5 := by omega
    have h2 : k-1-5 = k-6 := by omega
    have h3 : k-1 < 5+j ↔ k < 6+j := by omega
    simp [Model.sv, ps, if_neg he, if_neg hl, if_neg hg, if_neg h1, h2,h3,pinMod]

lemma pin_no_reads_valid (b : Bool) {M : Model}
    (hm : Valid 6 6 (fun r => rowFun 6 f r) (fun r => ∃ t < 32, prow b t = r) M)
    (hrd : ∀ j < 6, M.s1 j ≠ pin b ∧ M.s2 j ≠ pin b) (hout : M.so ≠ pin b) :
    Valid 5 6 (rowFun 5 (pf b)) (· < 32) (pinMod b M) where
  op_lt := hm.op_lt
  not_eq j hj he := by simp only [pinMod]; rw [hm.not_eq j hj he]
  s1_le j hj := pin_bnd b (hm.s1_le j hj)
  s2_le j hj := pin_bnd b (hm.s2_le j hj)
  so_le := pin_bnd b hm.so_le
  w_eq j hj r hr := by
    rw [show (pinMod b M).s1 j = ps b j (M.s1 j) by rfl,
        show (pinMod b M).s2 j = ps b j (M.s2 j) by rfl, pin_sv b hr, pin_sv b hr]
    simp only [if_neg (hrd j hj).1, if_neg (hrd j hj).2]
    exact hm.w_eq j hj _ ⟨r,hr,rfl⟩
  out_eq r hr := by
    rw [show (pinMod b M).so = ps b 6 M.so by rfl, pin_sv b hr, if_neg hout]
    have he : ∀ (c : Bool) (r : Fin 32), rowFun 6 f (prow c r.val) = rowFun 5 (pf c) r.val := by decide +kernel
    exact (hm.out_eq _ ⟨r,hr,rfl⟩).trans (he b ⟨r,hr⟩)


def PR (b : Bool) (r : ℕ) : Prop := ∃ t < 32, prow b t = r
abbrev PV (b : Bool) (M : Model) := Valid 6 6 (rowFun 6 f) (PR b) M

def readsPin (b : Bool) (M : Model) (j : ℕ) : Prop := M.s1 j = pin b ∨ M.s2 j = pin b

lemma pr_bit {b : Bool} {r : ℕ} (hr : PR b r) : r.testBit (pin b) = b := by
  obtain ⟨t, ht, rfl⟩ := hr
  exact pin_pbit b ⟨t,ht⟩

lemma pin_triv {b : Bool} {M : Model} (hv : PV b M) {j : ℕ} (hj : j < 6)
    (hh : readsPin b M j) : ∃ t, TgtOk 6 j t ∧ ∀ r, PR b r → M.w j r = tval 6 M j t r := by
  have hs : (∀ r, PR b r → M.sv 6 j (M.s1 j) r = b) ∨
      (∀ r, PR b r → M.sv 6 j (M.s2 j) r = b) := by
    rcases hh with h|h
    · exact .inl fun r hr => by rw [h]; simpa [Model.sv, pin_lt] using pr_bit hr
    · exact .inr fun r hr => by rw [h]; simpa [Model.sv, pin_lt] using pr_bit hr
  cases b
  · exact false_src hv hj hs
  · exact true_src hv hj hs

lemma two_pads_norm {b : Bool} {N : Model} (hN : PV b N) (h0 : N.pad 6 0) (h1 : N.pad 6 1) :
    ∃ M, PV b M ∧ NF 6 6 M ∧ M.pad 6 0 ∧ M.pad 6 1 ∧
      (∀ j < 6, ¬readsPin b M j) := by
  classical
  have hex : ∃ m, ∃ M, PV b M ∧ meas2 6 6 M = m := ⟨_, N, hN, rfl⟩
  obtain ⟨M, hM, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', PV b M' → meas2 6 6 M' < meas2 6 6 M → False := by
    intro M' hv hlt
    exact Nat.find_min hex (hm ▸ hlt) ⟨M', hv, rfl⟩
  have hn := nf_of_min2 hM hmin
  have hp1 : M.pad 6 1 := by
    by_contra hh
    have hpn : ∀ j, 1 ≤ j → j < 6 → ¬ M.pad 6 j := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro hj h6 hp
        rcases Nat.eq_zero_or_pos j with e|e
        · subst j; exact hh hp
        · exact ih e (by omega) (hn.pre j h6 hp)
    have hlt : muf 6 (ind 6 N) < muf 6 (ind 6 M) := by
      unfold muf
      apply Finset.sum_lt_sum
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        by_cases hz : j = 0
        · subst j; simp [ind, h0]
        · rw [show ind 6 M j = 1 by simp [ind, hpn j (by omega) hj']]
          by_cases h : N.pad 6 j <;> simp [ind, h]
      · exact ⟨1, by decide, by simp [ind, h1, hh]⟩
    have hle : lexB 6 6 ^ 6 * muf 6 (ind 6 N) + lexB 6 6 ^ 6 ≤ lexB 6 6 ^ 6 * muf 6 (ind 6 M) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
    have hlex := lexWord_lt_pow hN
    apply hmin N hN
    unfold meas2
    omega
  refine ⟨M,hM,hn,hn.pre 0 (by decide) hp1,hp1,?_⟩
  intro j hj hread
  have hnop : ¬ M.pad 6 j := by
    intro hp
    have hpin := pin_lt b
    rcases hread with h|h
    · have he := hp.2.1.symm.trans h; omega
    · have he := hp.2.2.symm.trans h; omega
  obtain ⟨t, ht, hv⟩ := pin_triv hM hj hread
  have hn := valid_mv hM hj ht (fun _ => hv)
  exact hmin _ hn (meas2_mv hM hn hj (.inl hnop))

def trim2Idx (k : ℕ) := if k < 5 then k else k-2

def trim2 (M : Model) : Model where
  op j := M.op (j+2)
  s1 j := trim2Idx (M.s1 (j+2))
  s2 j := trim2Idx (M.s2 (j+2))
  so := trim2Idx M.so
  w j := M.w (j+2)

lemma trim2_bnd {k j : ℕ} (h : k ≤ 5+(j+2)) : trim2Idx k ≤ 5+j := by
  unfold trim2Idx; split <;> omega
lemma trim2_sv {M : Model} {j k r : ℕ} (h4 : k ≠ 5) (h5 : k ≠ 6) :
    (trim2 M).sv 5 j (trim2Idx k) r = M.sv 5 (j+2) k r := by
  by_cases hk : k < 5
  · simp [Model.sv,trim2Idx,hk]
  · have h0 : ¬ k-2 < 5 := by omega
    have h1 : k-2 < 5+j ↔ k < 5+(j+2) := by omega
    simp only [Model.sv,trim2Idx,if_neg hk,if_neg h0,h1]
    split
    · simp only [trim2]; congr 2; omega
    · rfl

lemma f0so {b : Bool} {M : Model} (h : PV b M) : M.so ≠ pin b := by
  intro he
  have hr : ∀ b : Bool, ∃ t : Fin 32, rowFun 6 f (prow b t.val) ≠ b := by decide +kernel
  obtain ⟨t, ht⟩ := hr b
  have hv := h.out_eq (prow b t.val) ⟨t.val,t.isLt,rfl⟩
  simp only [he,Model.sv,if_pos (pin_lt b),pin_pbit b t] at hv
  exact ht hv.symm

lemma two_pads_contra {b : Bool} {N : Model} (hN : PV b N) (h0 : N.pad 6 0) (h1 : N.pad 6 1)
    (hU : ¬ FormulaSat (enc2 5 4 (rowFun 5 (pf b)) (List.range 32))) : False := by
  obtain ⟨M,hM,hn,hp0,hp1,hrd⟩ := two_pads_norm hN h0 h1
  have hV := pin_no_reads_valid b hM (fun j hj => not_or.mp (hrd j hj)) (f0so hM)
  let W := pinMod b M
  have padj (i : ℕ) (hi : i < 2) : W.pad 5 i := by
    have h : M.pad 6 i := by interval_cases i <;> assumption
    have he := pin_lt b
    have eq : ps b i (6+i) = 5+i := by unfold ps; split_ifs <;> omega
    refine ⟨h.1, ?_, ?_⟩
    · change ps b i (M.s1 i) = 5+i; rw [h.2.1,eq]
    · change ps b i (M.s2 i) = 5+i; rw [h.2.2,eq]
  have hread (i j : ℕ) (hi : i < 2) (hj : j < 4) :
      W.s1 (j+2) ≠ 5+i ∧ W.s2 (j+2) ≠ 5+i := by
    have h := hn.noPadRd (j+2) (by omega) i (by omega) (by interval_cases i <;> assumption)
    have p := pin_lt b
    have aux (k : ℕ) (hne : k ≠ 6+i) (hpin : k ≠ pin b) : ps b (j+2) k ≠ 5+i := by
      unfold ps; split_ifs <;> omega
    have hr := not_or.mp (hrd (j+2) (by omega))
    exact ⟨aux _ h.1 hr.1, aux _ h.2 hr.2⟩
  have hout (i : ℕ) (hi : i < 2) : W.so ≠ 5+i := by
    rcases (by decide +kernel : ∀ b : Bool, ∃ r : Fin 32, rowFun 5 (pf b) r.val = false) b with ⟨r,hr⟩
    intro he
    have hv := hV.out_eq r.val r.isLt
    rw [he, hr] at hv
    simp only [Model.sv, if_neg (by omega : ¬5+i < 5), if_pos (by omega : 5+i < 5+6), Nat.add_sub_cancel_left] at hv
    rw [pad_w hV (by omega : i < 6) (padj i hi) r.isLt] at hv
    contradiction
  have ht : Valid 5 4 (rowFun 5 (pf b)) (· ∈ List.range 32) (trim2 W) := {
    op_lt j hj := hV.op_lt (j+2) (by omega)
    not_eq j hj ho := by simp only [trim2]; rw [hV.not_eq (j+2) (by omega) ho]
    s1_le j hj := trim2_bnd (hV.s1_le (j+2) (by omega))
    s2_le j hj := trim2_bnd (hV.s2_le (j+2) (by omega))
    so_le := trim2_bnd (j := 4) hV.so_le
    w_eq j hj r hr := by
      change W.w (j+2) r = gfun (W.op (j+2))
        ((trim2 W).sv 5 j (trim2Idx (W.s1 (j+2))) r) ((trim2 W).sv 5 j (trim2Idx (W.s2 (j+2))) r)
      rw [trim2_sv (hread 0 j (by decide) hj).1 (hread 1 j (by decide) hj).1,
        trim2_sv (hread 0 j (by decide) hj).2 (hread 1 j (by decide) hj).2]
      exact hV.w_eq (j+2) (by omega) r (List.mem_range.mp hr)
    out_eq r hr := by
      change (trim2 W).sv 5 4 (trim2Idx W.so) r = rowFun 5 (pf b) r
      rw [trim2_sv (hout 0 (by decide)) (hout 1 (by decide))]
      exact hV.out_eq r (List.mem_range.mp hr) }
  obtain ⟨M',hM',hn',hl'⟩ := exists_nf2 ⟨_,ht⟩
  exact hU ⟨val 5 4 M',enc2_sat (fun _ hr => List.mem_range.mp hr) hM' hn' hl'⟩


lemma pin_reader_exists (b : Bool) {M : Model} (h : Valid 6 6 (rowFun 6 f) (· < 64) M) :
    ∃ d < 6, readsPin b M d := by
  by_contra hnone
  have hr : ∀ d < 6, ¬ readsPin b M d := fun d hd hd' => hnone ⟨d,hd,hd'⟩
  have hso : M.so ≠ pin b := f0so ⟨h.op_lt,h.not_eq,h.s1_le,h.s2_le,h.so_le,
    fun j hj r ⟨s,hs,he⟩ => h.w_eq j hj r (he ▸ prow_lt b ⟨s,hs⟩),
    fun r ⟨s,hs,he⟩ => h.out_eq r (he ▸ prow_lt b ⟨s,hs⟩)⟩
  let p : ℕ := 10
  let q : ℕ := 26
  have hbits : ∀ k : Fin 6, k.val ≠ pin b → p.testBit k.val = q.testBit k.val := by
    change ∀ k : Fin 6, k.val ≠ pin b → (10 : ℕ).testBit k.val =
      (26 : ℕ).testBit k.val
    cases b <;> decide +kernel
  have hdiff : rowFun 6 f p ≠ rowFun 6 f q := by cases b <;> decide +kernel
  have sv_eq (j k : ℕ) (hk : k ≠ pin b)
      (ih : ∀ i < j, M.w i p = M.w i q) : M.sv 6 j k p = M.sv 6 j k q := by
    unfold Model.sv
    split
    · exact hbits ⟨k,by assumption⟩ hk
    · split
      · exact ih (k-6) (by omega)
      · rfl
  have hp : p < 64 := by decide
  have hq : q < 64 := by decide
  have hw : ∀ j < 6, M.w j p = M.w j q := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hne := not_or.mp (hr j hj)
      rw [h.w_eq j hj p hp, h.w_eq j hj q hq,
        sv_eq j _ hne.1 (fun i hi => ih i hi (by omega)), sv_eq j _ hne.2 (fun i hi => ih i hi (by omega))]
  exact hdiff ((h.out_eq p hp).symm.trans ((sv_eq 6 _ hso hw).trans (h.out_eq q hq)))

lemma pv_of {b : Bool} {M : Model} (h : Valid 6 6 (rowFun 6 f) (· < 64) M) : PV b M :=
  ⟨h.op_lt,h.not_eq,h.s1_le,h.s2_le,h.so_le,
    fun j hj r ⟨s,hs,he⟩ => h.w_eq j hj r (he ▸ prow_lt b ⟨s,hs⟩),
    fun r ⟨s,hs,he⟩ => h.out_eq r (he ▸ prow_lt b ⟨s,hs⟩)⟩


lemma move_pin {b : Bool} {M : Model} (h : PV b M) {j : ℕ} (hj : j < 6)
    (hr : readsPin b M j) : ∃ t, PV b (mv 6 6 M j t) := by
  obtain ⟨t, ht, he⟩ := pin_triv h hj hr
  exact ⟨t,valid_mv h hj ht (fun _ => he)⟩

lemma two_readers_bad {b : Bool} {M : Model} (h : PV b M) {i j : ℕ} (hij : i < j) (hj : j < 6)
    (hi : readsPin b M i) (hr : readsPin b M j)
    (hu : ¬ FormulaSat (enc2 5 4 (rowFun 5 (pf b)) (List.range 32))) : False := by
  obtain ⟨t, ht⟩ := move_pin h (by omega) hi
  have hz : rd 6 i t j (pin b) = pin b := by
    have hp := pin_lt b
    simp [rd, phi, hp, show pin b ≠ 6+i by omega]
  have hr' : readsPin b (mv 6 6 M i t) j := by
    rcases hr with hr|hr
    · left; simp [mv, show j ≠ 0 by omega, show ¬j ≤ i by omega, hr,hz]
    · right; simp [mv, show j ≠ 0 by omega, show ¬j ≤ i by omega, hr,hz]
  obtain ⟨u, hu'⟩ := move_pin ht hj hr'
  exact two_pads_contra hu' pad_mv0
    ((pad_mv_shift ht (i := 0) (by omega) hj).mpr pad_mv0) hu

lemma pad_bad {b : Bool} {M : Model} (h : Valid 6 6 (rowFun 6 f) (· < 64) M) (hn : NF 6 6 M)
    (hu : ¬ FormulaSat (enc2 5 4 (rowFun 5 (pf b)) (List.range 32))) : ∀ j < 6, ¬ M.pad 6 j := by
  have down : ∀ j < 6, M.pad 6 j → M.pad 6 0 := by
    intro j
    induction j with
    | zero => exact fun _ h => h
    | succ j ih => exact fun hj hp => ih (by omega) (hn.pre j hj hp)
  intro j hj hpad
  have hp0 := down j hj hpad
  obtain ⟨d,hd,hr⟩ := pin_reader_exists b h
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hh := pin_lt b
    rcases hr with he|he
    · have eq := hp0.2.1.symm.trans he; omega
    · have eq := hp0.2.2.symm.trans he; omega
  obtain ⟨t,ht⟩ := move_pin (pv_of h) hd hr
  exact two_pads_contra ht pad_mv0 ((pad_mv_shift (pv_of (b := b) h) (i := 0) (by omega) hd).mpr hp0) hu

lemma consuming_const {b : Bool} {M : Model} (H : PV b M) {i j : ℕ} (hi : i < j) (hj : j < 6)
    {v : Bool} (hv : ∀ r, PR b r → M.w i r = v) (hr : M.s1 j = 6+i ∨ M.s2 j = 6+i)
    (hu : ¬ FormulaSat (enc2 5 4 (rowFun 5 (pf b)) (List.range 32))) : False := by
  let t : ℕ := if v then 1 else 0
  have ht : TgtOk 6 i t := by cases v <;> simp [t,TgtOk]
  have heq : ∀ r, PR b r → M.w i r = tval 6 M i t r := by
    intro r h
    cases v <;> simpa [t,tval] using hv r h
  have hN := valid_mv H (by omega : i < 6) ht (fun _ => heq)
  have hx : (∀ r, PR b r → (mv 6 6 M i t).sv 6 j ((mv 6 6 M i t).s1 j) r = v) ∨
      (∀ r, PR b r → (mv 6 6 M i t).sv 6 j ((mv 6 6 M i t).s2 j) r = v) := by
    have key (k : ℕ) (hk : k = 6+i) (r : ℕ) (h : PR b r) :
        (mv 6 6 M i t).sv 6 j (rd 6 i t j k) r = v := by
      rw [sv_rd ht hi (fun _ => heq r h), hk]
      simpa [Model.sv, show ¬ 6+i < 6 by omega, show 6+i < 6+j by omega] using hv r h
    rcases hr with hr|hr
    · exact .inl fun r h => by simpa only [mv,if_neg (by omega : j ≠ 0),if_neg (by omega : ¬j ≤ i)] using key _ hr r h
    · exact .inr fun r h => by simpa only [mv,if_neg (by omega : j ≠ 0),if_neg (by omega : ¬j ≤ i)] using key _ hr r h
  have hex : ∃ u, TgtOk 6 j u ∧ ∀ r, PR b r → (mv 6 6 M i t).w j r = tval 6 (mv 6 6 M i t) j u r := by
    cases v
    · exact false_src hN hj hx
    · exact true_src hN hj hx
  obtain ⟨u, hu',hue⟩ := hex
  have hN' := valid_mv hN hj hu' (fun _ => hue)
  exact two_pads_contra hN' pad_mv0 ((pad_mv_shift hN (i := 0) (by omega) hj).mpr pad_mv0) hu

lemma pin_wrong_const {b : Bool} {M : Model} (h : PV b M) {d : ℕ} (hd : d < 6)
    (hr : readsPin b M d) (hbad : M.op d ≠ (if b then 0 else 1)) :
    ∃ v : Bool, ∀ r, PR b r → M.w d r = v := by
  have hi := h.op_lt d hd
  have hs (r : ℕ) (hr : PR b r) : M.sv 6 d (pin b) r = b := by
    simpa [Model.sv,pin_lt] using pr_bit hr
  cases b
  · by_cases hop : M.op d = 0
    · refine ⟨false, ?_⟩
      intro r hR
      rcases hr with ha|ha <;> simp [h.w_eq d hd r hR,hop,gfun,ha,hs r hR]
    · refine ⟨true, ?_⟩
      intro r hR
      by_cases h3 : M.op d = 3
      · have ho := h.not_eq d hd h3
        have ha : M.s1 d = pin false := hr.elim id (fun h => ho.trans h)
        simp [h.w_eq d hd r hR,h3,gfun,ha,hs r hR]
      · have h2 : M.op d = 2 := by simp at hbad; omega
        simp [h.w_eq d hd r hR,h2,gfun]
  · by_cases hop : M.op d = 1
    · refine ⟨true, ?_⟩
      intro r hR
      rcases hr with ha|ha <;> simp [h.w_eq d hd r hR,hop,gfun,ha,hs r hR]
    · by_cases h3 : M.op d = 3
      · refine ⟨false, ?_⟩
        intro r hR
        have ho := h.not_eq d hd h3
        have ha : M.s1 d = pin true := hr.elim id (fun h => ho.trans h)
        simp [h.w_eq d hd r hR,h3,gfun,ha,hs r hR]
      · have h2 : M.op d = 2 := by simp at hbad; omega
        exact ⟨true, fun r hR => by simp [h.w_eq d hd r hR,h2,gfun]⟩

lemma force_reader {b : Bool} {M : Model} (h : Valid 6 6 (rowFun 6 f) (· < 64) M)
    (hn : NF 6 6 M) (hu : ¬ FormulaSat (enc2 5 4 (rowFun 5 (pf b)) (List.range 32))) :
    ∃ d < 6, M.op d = (if b then 0 else 1) ∧
      ∀ j < 6, readsPin b M j ↔ j = d := by
  have hnp : ∀ j < 6, ¬ M.pad 6 j := pad_bad h hn hu
  obtain ⟨d,hd,hr⟩ := pin_reader_exists b h
  have hP : PV b M := pv_of h
  have hop : M.op d = (if b then 0 else 1) := by
    by_contra hh
    obtain ⟨v,hv⟩ := pin_wrong_const hP hd hr hh
    by_cases hd' : d+1 < 6
    · obtain ⟨j,hij,hj,hrj⟩ := hn.used d hd' (hnp d hd)
      exact consuming_const hP hij hj hv hrj hu
    · have eq : d = 5 := by omega
      subst d
      have hout : M.so = 11 := (hn.out (by decide)).resolve_right (hnp 5 (by decide))
      have he : ∀ (b v : Bool), ∃ r : Fin 32, rowFun 6 f (prow b r.val) ≠ v := by decide +kernel
      obtain ⟨x,hx⟩ := he b v
      have R : PR b (prow b x.val) := ⟨x.val,x.isLt,rfl⟩
      have hval := hP.out_eq _ R
      rw [hout] at hval
      change M.w 5 (prow b x.val)  = rowFun 6 f (prow b x.val) at hval
      exact hx (hval.symm.trans (hv _ R))
  refine ⟨d,hd,hop,?_⟩
  intro j hj
  constructor
  · intro hread
    rcases lt_trichotomy j d with hlt|he|hgt
    · exact False.elim (two_readers_bad hP hlt hd hread hr hu)
    · exact he
    · exact False.elim (two_readers_bad hP hgt hj hr hread hu)
  · rintro rfl; exact hr

lemma lower_both
    (h0 : ¬ FormulaSat (enc2 5 4 (rowFun 5 (pf false)) (List.range 32)))
    (h1 : ¬ FormulaSat (enc2 5 4 (rowFun 5 (pf true)) (List.range 32))) :
    ∀ t, HasCircuitSize 6 f t → 7 ≤ t := by
  rintro t ⟨C,hc,hs,he⟩
  by_contra! hsmall
  have hv := valid_ofCirc 6 6 (rowFun 6 f) (· < 64) C hc (by omega : C.size ≤ 6) (fun r _ => he _)
  obtain ⟨M,hM,hn,_⟩ := exists_nf2 ⟨_,hv⟩
  obtain ⟨i,hi,hop0,hr0⟩ := force_reader hM hn h0
  obtain ⟨j,hj,hop1,hr1⟩ := force_reader hM hn h1
  have hri := (hr0 i hi).mpr rfl
  have hij : i = j := (hr1 i hi).mp (by simpa only [readsPin,pin] using hri)
  change M.op i = 1 at hop0
  change M.op j = 0 at hop1
  rw [hij,hop1] at hop0
  contradiction

end Donor.Core




namespace Donor.LowerE0
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN


def fn (x : Fin 5 → Bool) : Bool := (3940606176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)


def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]


def F : List (List ℕ) := enc2 5 4 (rowFun 5 fn) rows

def c_Kw_0 : List Nat := [
(packedWords [1152921504607064064,234243255716282368,879609302220803,1152921505412153344,211669182486413312,11776,12669397609132074,45090716713568,2666131134058865154,1161928704381804544,130635175521092000,1801862162197517825,5764608897742610449,72074090471293120,792809494940747520,6918936677452881921]),
(packedWords [1171498853070016576,283794962619826176,0,0,0,0,4123168604160,0,1037938976620544,237568,15300821888,0,0,0,3,8070450533153898496]),
(packedWords [1181638894576205824,445964141293733360,6773413839565225984,26183496552677376,1440,6413125869375586304,6048773570560,387403048996242720,5836665117156069124,16162579861641101386,328841956698750976,0,0,0,4,5764607523034513475]),
(packedWords [1152921504607342592,0,0,0,131941395333120,511101108231,6917529027641081856,527048699751170048,29447,2305843009213693952,124244813938688,1970801693715718,13835058055282163819,0,0,7286026567783]),
(packedWords [1152921504607432704,9308368,10090509071875606784,38289876210700420,2096,0,0,0,2286984185774080,36310271995674624,0,9225606244482416640,35465847066054780,0,0,34621422135410810]),
(packedWords [1152921504607576241,47244643056,182496512,2886381568,186962353324032,12036539216058908672,45891556460855296,716072383164710912,11315787310859065609,9265885066259595264,671199111668697360,0,0,0,36864,0]),
(packedWords [1152936073135915008,13828096,3695256717492224,0,0,0,58561020087500800,927966923135388848,14559170884049829888,13675176681472,0,14195346025471803392,55169098707640513,864901186191166400,13474770883956488459,9274894467575005363]),
(packedWords [1152937310087434240,1026820715040473088,238026766,2305858471095959552,3584,958010490880,0,0,3887873346502656,15049565405184,239751785352576,0,0,57713623040,0,14705968893952]),
(packedWords [1152921504606846976,0,0,246,269380348805120,255852544,68398419340689408,1090136092141686512,4186940278631680,66444243580748010,1049338713177325568,243269632,0,0,992137445376,0]),
(packedWords [1233724481475821851,1270324057704235008,1198587450641,4611686018428514304,4385,1229764173533089296,14987979559889010956,1202753641736306688,1133871366144,74045927757725696,4144,4539888074555151,16212131555123896569,1116892707587886960,0,0]),
(packedWords [1152921509807784245,1387108685230112768,78592,86131342873460736,1,3530823413528526848,0,333233110450176,0,20620860628992,79725330432,1271310319616,0,19337825,2671269147867873280,4848615712]),
(packedWords [1152921504608161792,1441151880758558720,0,21921513078784,0,5594315494522880,0,347530252124160,5506354231902208,0,0,0,0,4992,79616,0]),
(packedWords [1152921504606847312,1509073201441800192,84992,93190900239597568,359540302282752,1400159338496,0,0,0,0,0,83200,1327104,0,1387274519040,0]),
(packedWords [1152921504606846976,388222093891056,1503238553621,14987979559890436096,1563129594353554800,6016527627190293,5860309015115857920,0,0,0,0,0,23295902613504,0,86528,94857067151491072]),
(packedWords [1152947205691146613,0,0,0,0,390070272,1519616,5920,0,25357486915584,1657324662896394241,7932756492078284800,6108393472,398120114454529,7493991322213246230,4611686024383299938]),
(packedWords [1263005027624566784,1743317570653526000,0,0,0,0,1565053,417814418554880,6669062008471552,0,0,0,25907242729472,100931731456,393216000,0]),
(packedWords [1152921504606846976,1923037155240706049,12177735213919610394,5764607523034234880,0,0,7048147362,1878458552878497793,11320292010266564889,9223372043684766101,1819897460554727425,10448351135499550745,6694109184,106837311489,10160120759347839000,13946240677694706056]),
(packedWords [1152921504606846976,118111607664,27,6917529027641081856,6992,27,4611715911399768064,6944,0,0,1,12754194144713244699,7230980096,115427246081,12465963768561532954,13835058055282163712]),
(packedWords [1281586912678641664,0,0,0,0,0,0,0,1949915268380,4738662156688424960,2022608933918481361,13546827679130565376,0,0,113152,441]),
(packedWords [1294784892869018103,0,0,2056693,2252348603700944641,17221764975582899486,13973295949596754407,2188749549124984369,16285016253076078592,32985350795264,2153245088960741376,8356288868122653,10509182105227886592,2112702922037927201,15068201916821405724,16270692639720649162]),
(packedWords [1152921504606847496,2337368206639243344,0,0,0,0,0,0,2216203124736,35390530519040,33685504,0,144396671642501631,2296835809958952961,18230573473439283999,11529215046068470265]),
(packedWords [1303792101101756949,2395915001761103872,556793856,0,0,0,0,0,0,36421322670080,2382404202878992384,9288674784051232,16140901064495857664,2364389804369518784,32,12682172422244306944]),
(packedWords [1312556721107058688,619175943938818,3386709316958563328,156256691944587815,2477583426973335552,2349919772962,152840912353886208,0,0,0,0,0,37245958606848,2,2017614948049492480,537]),
(packedWords [1152963639916244992,39976960,155904,0,9730,6856134896801438757,12851625797129433088,2693808985648398338,5991232611194916644,16140941550135063114,9360,612517668,6917529027643462212,2608219856855639042,4549728800195215395,13995819446634250240]),
(packedWords [1152921504606846976,0,39,1152921504606846976,0,10977524091715584,0,685162710958082,7854277750134145024,10401873920,0,158502,11702885106698944512,2,7504811611471740928,0]),
(packedWords [1152921504606847611,0,0,178455135234555904,0,11135853766115328,0,169651208192,0,2584576,0,39,6917529027641081856,0,11068182918856704,43018392436736]),
(packedWords [1152921504606846976,0,0,182114309931794432,0,677380096,0,42270720,0,644,2896520618931388418,9234616183926455552,179018085187977216,0,0,0]),
(packedWords [1152968382715265704,44509794,11901395334024134698,3648524907608404638,3012908330069458944,698521856,186944956655468544,2977605031366240560,690131241,10991755264,42805442,10016005571272149544,10376293552333258752,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,728760320,694,3120994541767753728,725791531,2305843009213693952,757748195131392,42,17486961475967779500,0,0,2797568]),
(packedWords [1352817460180418560,190098636800,0,0,0,0,0,46268416,0,48459042258944,2,13775353186619490304,2867200,0,3002914224384,47828755808256]),
(packedWords [1359856052585103360,3301138526910557616,3136090724352,49971242815488,194394664226,15060037154682097452,16140901064498794496,3224577333197275136,0,0,0,0,2928640,0,748683264,200740598590734336]),
(packedWords [1370783136584061700,3472275312702652416,807600384,0,3459607839239045120,3289945144623,14049875839524241408,49741824,0,0,3414560847898619698,17451187903873084928,51483440493290,3355999759090778114,16586285617633034286,2513290067049448160]),
(packedWords [1375568211184975872,12640,827326464,221856377063079936,3,1238771372503597056,13136560128,0,13760444674080768,219269006857601802,3499296910466875392,0,0,50855936,0,53257594470400]),
(packedWords [1152921504610156544,0,0,0,0,206592,13522436096,0,3457448673330,4837765551188214559,214263738819,1959526640652386304,3244032,0,0,0]),
(packedWords [1152921519119138816,950209706210787,6716485525525495808,241787004994454362,3859585110493312355,6139887691642392832,238748999844418380,3797460274663928979,5202910214004884788,4846717623984202561,3746994890026726368,14587479331125811,10608228936078852918,3698357113508213523,3473105642402819122,12682192227024240640]),
(packedWords [1152982733660618752,3,8806669739951652919,8070450547116168052,971105527398400,0,60541859004416,3,8070450532247928886,17293822569106300928,235475318448,0,246009129645113344,57226880,15322794044686390,6917588759432541026]),
(packedWords [1152921504606847890,59848960,16026481486695992,15243558838746001408,996400528097283,9743643346932334592,15116271616,0,230400,0,241323474944,3856880631808,897,4036209329030823936,937655607,13835058055282163712]),
(packedWords [1152921504610706349,1033540930124467,12266274864771366970,9223372052545299365,61079552,16382320501063680,63771674411935,4171350303200772099,11257222258602776889,9223372052273037312,1009597889642496,0,0,0,0,15351152640]),
(packedWords [1152921504606846976,260382407824,0,272534229193875456,1061287555694592,0,270844967012794368,62929907,13690942867206307840,65780582166528,256087425027,13347406742644850747,6917529027641081856,1043436596887552,16659800184062011,2571901733391303599]),
(packedWords [1431581731550396416,0,0,989,1086317488242688,1035196928,4035544,4427038433705197568,4218686788608,0,4409024297725591552,250173,274438102292890574,261251415216,0,0]),
(packedWords [1152921521618944000,1114076935618560,17790039066144830,17577055458747744256,65814192,0,0,0,0,282037943458070528,0,4296014823424,16747746276,267093278723,16285016252571967806,991]),
(packedWords [1152921504606846976,4,432345564227567616,70712341561344,275951648768,1076887552,1026,4,72057594037927936,288230376151711744,1124800395214848,1071644672,1021,4593671619917922227,18014402877463724032,286048326606913536]),
(packedWords [1152921504606846976,4692750811720056832,1091567616,17448304640,4,1080863910568919040,292171025825660928,0,1087373312,1036,4,792633534417207296,291045125918818304,277293826048,1082130432,4222976]),
(packedWords [1463182607545316426,4941654149978014804,4919109469553557504,18291627072,4896607155903022004,4198362247010203203,6067548489435518000,4824531965383033524,3045159198690387522,6063043790023688192,4761466173678026752,18529091312687616,72104317907990,280583471108,1369094286720630784,0]),
(packedWords [1478104424332657791,1264438371942400,0,4707452,5166888812994447236,8574858596562501703,4611686018427387904,18228,8234572916129558086,15306686974216541288,5076795132202993204,7081369867809742405,15302182274809042008,0,4772872869189,4923354839930700879]),
(packedWords [1152921504606846976,1310617860308992,0,19981664256,319438192640,20917110452822784,19902633120,5329058298945601540,11261730917969074249,8400902174590715027,5270497206725443584,72,16140901084046083211,5234459611465449472,0,19432756356]),
(packedWords [1152921504606848171,0,0,0,0,0,20031995904,0,0,0,0,74,10376293541461622784,0,0,0]),
(packedWords [1152921504606848177,5404319552844595200,21093031067254784,337207022099367085,321048805376,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1153005019143589888,0,310347,12682136550675317946,4,13330654897016668160,0,324349132800,0,0,5431341150608818176,21198584183521280,338895871964557312,0,5162550689792,0]),
(packedWords [1152921504606846976,329182170244,14360958864893935616,0,5498895145019375616,0,0,0,76,4954887735778213888,0,5222680231936,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
((((4294967296 * 18446744073709551616 + 0) * 18446744073709551616 + 0) * 18446744073709551616 + 0) * 18446744073709551616 + 0)]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 12 c_Kw

set_option maxRecDepth 100000 in
def c_P_0 : List Nat := [
(packedWords [1153028384083622438,5525917159744618266,2759774187344416578,4379553412724233422,4768405237394320436,14790415768547754000,10722016542159839232,11701701202891783893,876154788066100801,4999608195371436996,4773917041498796762,2828009990119273025,14271407681964237064,4758641516327026506,1963422228596531007,12261401554372555978]),
(packedWords [1498291327627817990,11701700932779593188,405997739458308685,15277514389733770792,5603607832366350342,2832117664093358848,442845505163257035,1727665962787428,14627698329803554722,7262898850360030206,11701700932778347875,18276281060864432717,6051609078088599064,5567566940719480838,1679055370458548992,438341355578746059]),
(packedWords [1451673059459110092,3185396655718752532,15045528866071015750,1507370149572554752,7261186064560573616,28276042838451788,12682246797792442918,5525917173167898858,2759774187395802688,15719335868187800805,4668586074535125924,16447350512815177827,9575568332250984448,7166601674145287344,27959349121525324,12682245629427087910]),
(packedWords [1469667508786778360,3113277601215090848,220768384511615531,13004754790640219253,10903864057764785172,3543194015292992956,4910262404484830443,3185396652765548692,14727198304177017292,8415538907135227116,4159000654918582322,12826376006030919481,16337730768715866807,5134865842667201897,7792039624986246978,17491210039434824730]),
(packedWords [1834413116985905855,4824126245719786060,1892167570358035278,14151804071208343055,5544222841615895926,1751140248984748231,1470230527459684601,3122285553984568259,11173606610525478928,8334522114563085432,11084059720980900884,3543194015292992956,4910262404484830443,5058927956052500724,14920589171050735201,8418296930462862449]),
(packedWords [1154939868571997336,3131293853287852852,10771418004552942352,8344062161191477873,10903867011055175284,17169504007458450502,1507376239968244781,5103757243056110660,2614045130060214721,11827908601654080719,1194804526547100036,15296217534383812942,17295840795612116119,3122285553984568259,11173606610527565840,6029523530303382113]),
(packedWords [1281627251066115314,14345353496372744530,7588376746842393126,9225132716455261225,14345353778032682676,17365880936868240934,171741809465148430,4684890112460587188,7874619176020896072,2623144560402367587,5184876032385108100,8164160565244883278,17293900518250380401,5688046611040715244,8164727057909346625,15884564153412302064]),
(packedWords [1274879981812006920,3472778413025,13205576332273543445,8072492676374683648,13566264094335710691,7011966701633802752,9223401723735847561,1987280523700542292,3898767302619911680,8364622343187729348,5824578186878340976,591785205116797238,3566910353654018430,959368538751140,1677349060024208156,7209449863285343249]),
(packedWords [1202805601635078323,5692550322266069941,13644804925628479125,3817645391369920945,5229157766885886134,14639707087127446312,10500498809104470023,4706748975036808261,959776912109166646,2550532312657514529,1951335288496876594,11385240595484281115,10682287027174936920,32674306028077067,14146040715746172470,244126284770914327]),
(packedWords [1348547163176579721,9696630662291273300,18029656403183204405,17651577620120888566,6102648330370240960,14290274218640713552,16186025848919711750,2780116484756020148,1585394705537233985,3587751597800747464,4670733369234302544,11035561366949762853,17336085393400550291,8674902064827758307,4933309900437794961,4839529442831949826]),
(packedWords [1512365190244929713,3807660502410070917,3254823893763283459,8558249423048556977,5229157766885886129,13207017792128533265,17854304075300190172,4382295218160866744,7716288358314962197,16384964163536298853,1641695203074199302,3408631655416252236,11968400947013226938,3923311477590327361,13331624328187458376,11652299539012437723]),
(packedWords [1153496632219333416,8584067007137581876,17293828861418914853,17654110679704326319,3641002016960350544,12920545857485452380,2476223262506447986,4707512036994762516,17221765749243382848,16433706656326475780,1977096846397283120,944366192395717147,10682820065977472252,14224728757239924,1521007308007627264,198646856265658983]),
(packedWords [1203392397246927982,5709657559616539910,1390792149262802765,8516111071898936856,5568166908750482886,4057233091605150140,4856938958984778625,789018859891029616,11027966317943961867,5035629479918051505,3954353104387837239,7424606968309874779,10427061439546007554,798066268399236864,13003704768109277184,412373235119035649]),
(packedWords [1459577999077709052,9881311163642685013,242685600173644582,3819717899929351112,2735092745195912339,12909028476577972060,3539684668438123774,4697855024173236466,2324088439394410133,3817750049497002988,6737731928864939137,3133594641622963836,4876091906238186403,6602565657871453012,11605957130878981403,12976711542546797591]),
(packedWords [1397035022002938719,4887365750400007235,7357638274674025472,9225950131294286689,4873843965641294067,7584466395929470544,13958713943305237195,41249757121047472,864818762003696778,7275062257732553668,5820139573623455809,13187808223311278852,7039412464150949890,5686893940581,3967187096716153144,1202461240886198713]),
(packedWords [1687217598312382638,9202158968116904,7572081524956246863,100677059335618,6656997257545149526,14483720842281028096,891291699914011,884138240132855207,8157373525039367718,8072258502103435383,798554405081133824,12769208427130352140,364555196697315004,82972456984465152,3172895752873755,1155543290221057088]),
(packedWords [1500086892914341071,14732622686873387019,14130908877299186176,5947656146298912922,8602821376747275921,6413138807623104860,10549459902826685285,789550845531596965,1444253654762090036,5144855152573817009,5807521559449507200,522787762806456411,10427060285794443879,13566735901975445635,6788617213398284288,5947655321145098394]),
(packedWords [1577126584720274899,1402246841680466549,14200524463546941457,7330752666149086648,1153120834441395911,16662676352882169660,9785261613505009609,4267098228035697335,13851444894087232569,12757088403036656489,4717163271726301766,14412317963617088335,174319967771993656,5635743995321142726,2255588852312185421,6203793450136843795]),
(packedWords [1469621478483613199,5543931330430277281,815417800238865238,2377473733353862351,2649894741299424,55757270852178,8130212771883651950,8580286424711039733,903008504002906166,3822208172747519027,41948732442683028,18320979881821872448,17447016227644944926,10751494352493815349,154799143201866021,15348045931314377045]),
(packedWords [1213791644976296133,4670748647487717617,16663514219015091237,15038244092389127027,10543876119245787539,4284809159627722359,1390868818495468450,6670504600807169426,8401662794263753030,16497638663830762711,7004453118494773362,7353041946924952134,11860881358428291079,3167453493740645264,18026590960291714859,3789070741556040269]),
(packedWords [1712839635128977357,4284553986620341186,13480267493926099751,6452880928905568963,5536641711329922876,8164733866091097933,16582620541401003543,5563657810758290710,1246659373296517174,9710161391657013952,6639253630658023536,12973448159201394241,3778591643385525358,4671478838162409236,17221765748806193487,16314290079967236709]),
(packedWords [1257689919329284452,3896001292882446258,12431960965714711890,17440561131714343403,5850701762759639409,17102068961725384491,15069462733231567368,4688803115923554545,16663549362272696210,8314027900039983948,10498804703466846336,15742192616683387511,50233115720573870,10903870192299965427,11325234780541526363,17458088591173054738]),
(packedWords [1638185630464885443,5536077669575180452,1315337025431871020,558020235931378360,3143988629866824499,6796248536457746730,6145773778845573297,3807635203066036273,376852615998390600,6387880409857881792,123501553855693462,14700583558503135236,6083887269084440088,5566740839661784832,3169193488878268,4733564911295169383]),
(packedWords [1302456888817987584,5871596974165481093,8383526994104683041,509840655598850798,410624737569632720,7165544011989535264,6918972775614969024,2365722552933163156,12772615282378220374,13915091854649864447,419988295651033090,7504643079031733884,8631643065570906396,6256042130092278112,732909176288832336,16324793708357300482]),
(packedWords [1154936587517155261,4145017330171334404,7948631452721488205,9661713401605080623,5613208403118083382,1390792123490267470,17293834948764770567,3157499777093549009,12843054089905478715,10491200690885366539,10165462790595775570,15941427948544852229,17497455560578179179,8187646864088658192,5341374732748117280,17317502546264577049]),
(packedWords [1521744853541257221,5872693916549775445,1441210238285909056,12994926657517253452,8931655181064153937,539327638317109884,6028397478661641143,3148359727584062481,2196740319764173888,15121840372874736199,10886227753253355793,17983563124048029591,15257201032606855688,10624967190206847187,14991040609036488055,50235040675419181]),
(packedWords [1712276431842148359,4706748975093989755,14214162471094679333,16556698019571966129,3807635203173845926,1895265680568496461,17735542045873616405,5559147613228257072,12920545856684340261,15402891770693960121,72540283697692897,12898538031671259243,13049461677492408761,257187877278122438,14062954780290370858,15474695286920652052]),
(packedWords [1227039211570512133,4239498377377948998,1102521031043870287,3897950414765281460,2726298805614418752,303465244533023515,3469238948683207016,3887001321478036336,3136513737893257095,4802645223568056320,41249740827459669,1752323710123055698,17382858758015766803,5850474230709033749,1692372362598788733,17568398057659978665]),
(packedWords [1153810488670392327,4706748975093989744,52993262065357393,16514225745150734344,3904999342761850449,8013611691871918982,9406481072931713710,9724001150223384579,7516759644927503952,15472679835362731287,1275761459032701686,1751126199596840208,13050668251200640107,5205254401323585328,12335151740682284,364646174890696707]),
(packedWords [1367752557379425354,4284129664702116928,10120186969571203388,1448751757110932852,6440250962247548960,12625033075843625739,12062902393878020096,6653428582030594576,161233077870080,3641279321473789964,1946996500715615892,1657337600680463953,2674666372429119492,1986110643259054896,1376782237038710636,5954885157046474014]),
(packedWords [1508987373302621198,4684891782382365701,7374348329323668528,13321677592210707390,40632661646853379,13494178360559122244,15255174935115964942,23095594471861618,505818312700203270,10523511903689785437,4724860131706225072,54506190083010385,10764824140504909206,6207486897294606483,13626841060579275570,1788262892760469595]),
(packedWords [1152969894867117156,5072293733477650613,2666257145304103753,10572562425965011639,5292489639587348529,376917401254784291,3532856085874680935,2527756491933557497,8585524923910941731,7333326485466633658,3704054615062022807,7568899953827931977,3631389086587621985,5260872081630644450,14072852773498919501,6201822843291775595]),
(packedWords [1834718863710255528,4517791363532803844,7948631568697137741,5764625483486184458,4675886549233783424,220768380216648060,8149118394605540556,7026974832567844865,732772990377440018,197896458383067078,4234161334458666326,1751126199595352150,14031575429428232453,5935752194243111860,11037078693084436011,8401231134723945677]),
(packedWords [1482289234573661328,2725959971361587205,13709137646838878785,365396854010187780,1959142922101857136,1809127739782862447,10577666770649227264,23305842861684372,1665122493833417984,10708804552206102774,13570516821970658800,13485629499574009210,6023132614077338770,2752984864969991636,10235344955649507649,3593099622678807134]),
(packedWords [1591262843189530804,2735207986215330901,7498779717688016384,8265593379371963491,2599809692276505202,13190923157120400143,13239520444505970191,5545643412146891777,804958442677879040,10563534208518328350,13570493569329266693,1304800528970023724,2308422699397142213,166633535716086768,295888655034246922,14005993593655009893]),
(packedWords [1348565034656752323,5536171128434347350,1102521031043978573,2306009107211350718,8950111671599445161,8381463536653746448,678674379851519417,5766702140860009399,13563070138670953295,436652282554827359,1204084335699844178,6871228784514849878,17376178897955505307,8976715366264934483,11852384676506478150,16497637220565423308]),
(packedWords [2001079070564841417,8946327180752846979,7428022814966506261,9466872095445481576,2929713781368160256,227579920267718995,89219573768634,3927148027910815826,10808694667198077803,12685514272177967110,36505242075612836,11119828530903385900,1235841596522251566,3121267406156561555,12933145825690780432,6026990240775508237]),
(packedWords [1202760528843461942,4217555154849899717,7646608316951828301,3778044204990329009,1176591317765272389,13484737252978945337,14223511409237374481,5548434929642180692,1692215690063362817,1152951220333391876,1959112135239605072,2745806146436770156,187299961707201841,1987542323966712756,1585394703732374609,9304807782619361551]),
(packedWords [1211792040189628591,8715449857053783795,5054926578950411612,418938129775714908,798607182467369042,1226810915185364742,1300702473191024450,3568852217485733488,9329825772049745,9248515134949474602,10926405971349036163,6873043711788643072,197889076358117669,6013372568931309730,8383488117084222562,17644618339227534015]),
(packedWords [1155491063368765831,4301366709518154609,9528299060267601440,15009689074659266635,2337450171271442690,14853210333326351104,872015960616572219,4999576129925677203,13337959739173243654,5911262873905787835,2009648989293447282,939108304648981295,2818460725976090435,3580945826354119088,54500997590248965,13058750492116390499]),
(packedWords [1435633178132935887,3311731283202226,13642499464524551517,9312138364366618902,6611577871249005473,458101626184637307,16401964722976211883,8990233230968717235,17033956201583664737,17642677219637671121,6995445236055867393,834629111863654917,17627187147202556196,8976715840118481924,16600730936199371713,11604417197128377278]),
(packedWords [1227596787516040728,5566449210879595552,220803611831282812,13918511473565406412,7058503329836695553,732843470786463037,17367914912203171780,1234277998224494182,1679051012916295508,862376552330141,8975991248754184340,14727233492841975808,74919851495260163,2918338248378683333,5410300927260796495,7163328664824297467]),
(packedWords [1532361950440976967,6616420465087715091,12004049736441239953,9355543925284541531,2752928790947702388,7432791434233966374,13038280345364026578,7004453534822236164,738820168298267146,17527740732544565418,807534116064629173,13694041691818820635,10396871383821537351,1959142803749083910,17893980009168882448,6029332269972091161]),
(packedWords [1351453520468914437,4240549327152030405,14066067343205796172,14274243975254585344,10514026134992456437,5139384260373953873,15062852150455785841,2621382310095893765,13777690689076051251,16191643077042714476,772202453525863769,1881863981718636372,5839282798410546289,5688046610220466340,947432978481460293,10909698940416844381]),
(packedWords [1445163609087807583,3296735177414880487,1514730176771461380,11675019450722017809,5499474914099153858,813851949724209985,11555464338857874791,1199475996703277808,18411451702205820,8631566396124034377,32296306469980498,13785767753402202441,9419077902685266625,6040562010285100240,42002948731200582,7235109771669701903]),
(packedWords [1832441652688804208,2627209585357370165,13561382748657401396,49539736281575605,5253290683559316135,7496759892272897024,7088477114215977577,5103254880028804642,7153372490557379105,17951100076447062293,2050276927253073708,8164729717171204943,319279746050203913,5532135912438910294,1246659351818715980,14988051183103468560]),
(packedWords [1153209107847967443,4320270614061267892,12482734260543837809,1173786249661932092,6211074257179713780,13844299159004558880,10714422798387516443,2392565914376192436,2647083233971275563,17674794636330922908,8972208930946814016,228475501916012843,8448800408640116007,3176309944010425874,3983031742393107270,5927465751569416758]),
(packedWords [1566449843430601834,5306675301608870594,13930715331668544000,3532855727716256106,2511162668438070793,8513480842090495796,3875125059172794548,5005597106664311719,7785218966843186176,7091276889041822309,5049207283769230754,6865044192845240909,5839282805406496284,5576703525187047154,7732416678490098432,10644058380014198874]),
(packedWords [2049506098133660349,10877686503195279417,11324337595524442936,11057504043261658562,3810711590424018978,7009229526269511457,3630822631974253159,5080739082771315232,12624577517815446563,16796488610257723657,5531667528745176848,12920559536744829773,1152992915913896116,6111386940932361044,10265586614947493899,3814620031774361880]),
(packedWords [1687217989038436963,5040202285148751490,7586001367330265373,7091849021803655168,4680854258054419698,7805372792670820989,4883327650385384365,10966948539289328915,7880229872988115063,50707277352924303,812140132697903219,11699158029209722662,6080746203285722222,4670749109753635444,15785280299463922758,16497572418573907153]),
(packedWords [1253467519595877028,1977123234141014434,14082407225580757100,4800586188080976919,3312089617079168,240138030606715141,17497394899463165108,4302260612524817236,4859683387865329212,1448970597852775446,4682646462812608034,672461657044489760,6918972910182861850,2351455290812027253,7085927395337012310,9369832486003408902]),
(packedWords [1195184395219506268,816645932943615572,7144525849542553088,8364622343200068653,6616420720153878916,15304362821263089506,1502057630118532306,6995445236055871636,14719704164623249446,13038421288937325583,3171305057544306688,371775707015461889,2790825218719900940,5827660233162572593,12682210621689914135,11652223886113006437]),
(packedWords [1595767009932783616,3157689006487044181,6124895532562253137,9708444894620889091,6134387932331905445,4473329174941343506,14201275919633544463,1167854040068274919,17167185077150928699,13242054702842664895,4168008034830123057,376843365372239144,2987334925090473451,4059365270030463616,12538057308047382798,9759594200118740839]),
(packedWords [1227596787046225432,5567696325791405244,8164727058357030700,197407920233398878,6607403627146548947,11389709023895072779,6092885295028610261,6995444890847690933,5404322151579240533,7287206493036495454,10868202499801681984,220803656585380733,2391781811074245298,1203901010881633317,1948744233819370337,1499806036491539660]),
(packedWords [1351128001996144906,6160927659437133907,12428810207594879569,185581562471940096,14255518312922245,6197046912651113068,8082110029037826070,7764225664760421268,12257519080475764763,3794019581148525744,10899367645728300069,1954866550149529632,15329163192184116401,816433725336461620,1928020182667892224,8364798952631342190]),
(packedWords [1415110787978375736,3185396653839442164,14915924990242680336,13067475864007925851,3265214377646425655,1298451837239821824,5913591701041840653,5458938116721691410,1387566482599538194,3846936053341510683,4825535780904319362,13691067137793706069,7114372544476746423,6053598022274994806,1246659334636749644,15062654816239051368]),
(packedWords [1494105136901952689,2392565914376166466,6797868231252258646,14206208529016807431,1172440569836088245,4768068737636319275,3836833052270572889,10876824614194645844,10273152573965102635,15372862595074024691,7035982903700701365,5460356089940022848,17492022550977566054,1194698864947232882,13479188717644199695,10570809735710861248]),
(packedWords [1469060184858334318,4670749109753620148,17385835145516607073,9571494000792175631,2720461515775310211,9882551273893397030,1467089584992441443,2770954185647983347,9697501324214857995,3814767777105839119,2721839983456103760,6485206987223095598,16167692691444451101,447855300332094729,7792179558196034130,1301905682614452749]),
(packedWords [1227794079286597048,3666219517956662196,7431964564387029283,8605827995653470574,2590238290514564338,6866004140115518790,3631949150423540749,2114749113999644098,14072858331193937740,17613102264720606739,5553619278025019120,18281305691282443,6151085045764351857,3824223800471606709,16872777519723027518,681234118922859109]),
(packedWords [1203392397246930033,5688046610220526597,6869266424884982821,6177024188863537418,13704313482721828,7287827704173915683,17948283265112434974,2195876599376531249,670122320928838477,1152992908505991014,5045269935639320034,5356645915262526763,16142919016095560229,3149310451894463348,10892857940365257595,14095025701058421293]),
(packedWords [1154993204799496195,3149496269370633077,4623847987852158730,16141482385518302010,10876824614195840658,9171143577853656183,1203435957764124822,11084064732096126645,6567959492126137616,6150832789352338775,2752929890459395700,7504849030862918726,16497639832196175073,7139576922712465940,15591836647481987168,17640366870723859660]),
(packedWords [1796990783584108632,5547328762752336,6858198512752341511,10891400544778630934,398306904848270498,432439486870325589,1301905751333933581,5463441716646330802,1387566482599691834,16539773120434918777,1379637584877654293,7282414481415967764,11248658133467613166,4474294607154199799,15221067019433001786,6322836000606880446]),
(packedWords [1456973990657212420,3923046726083098129,6932712592191271963,3473270313792828083,9724001040167206976,161131800113947,1536572126877766944,1987542323966712756,1585394703735557203,3581860276692201899,5904685653136790497,13857964849903183931,16143499836417364378,4301387599703411730,15316270709006863245,5980935417800446685]),
(packedWords [1710305405601525939,5693230866473504502,1102519892681231141,13885818336984871468,10903870400105307187,5695646162513905527,1203435751372575177,10516441880921740578,2382531301627632454,16497542181987349711,1144663288587765,7085236480877840204,11848494737245156033,6202931203461688325,6887448729397545542,16497529877541483872]),
(packedWords [1326669579243313433,2121970949981086231,14716517505119204623,9419014268513133243,1132580787305270484,7948627303801950028,17734979054480584704,4675881076526962245,6425463616437370519,4779827542332547917,792635780505237248,13003775198782068518,1730585704150112,10489402028951348820,7216583447875448620,1540676521353573272]),
(packedWords [1533295169804915854,8575049912278132165,7210390102168804241,10509028723660690785,10746188249231985460,17312036302966017792,292242567286116649,6283192370716952261,2678468725116643398,8225620563058897445,5049138366187280194,6167295055440863324,2544634408442749125,8579556810440582688,443064222687203083,4999882155210732649]),
(packedWords [1180911842076131420,6207495578176673392,443060099518352933,15044124967601419110,8616337564458966226,7664196821511570072,3730273464516858812,798562171444485170,6129491095995085126,16497542181987448027,7076519929785618580,14727198302546765714,11037520328378450186,811319284724016473,8453773005637729365,10425833315320979631]),
(packedWords [1179380222669525081,6233552902152917557,7787222345911203090,16531325915625420180,1481684811990531831,15023137286097343008,13983150210137453930,23090873793971655,2679614398643830817,2453372052318889334,2332965034319487152,9592825941648939121,11738350962658558478,2379472178258511253,7494007763772660014,16167690902100686621]),
(packedWords [2025008864927191995,5441403106383971442,720668012047480088,11796925039293855967,3501761111055871415,1526052157157039917,3968048062103191645,4724860131706225074,958107901076050252,8244198642925105152,4711909965514298981,7085927489818957088,7308216647687651849,337770114357928162,1162042028028069152,12703564453018403539]),
(packedWords [1567310289157421451,2825403172959751538,6917637179408085557,8485949282514047236,13800228029081253,14715082015640805131,3994751114420437168,9199840177300809,8382995934912514902,6057154592192787047,5085238281804455977,2891268243557261086,9249621315450515635,5696052212605341462,1895260118577455949,10376365439500110186]),
(packedWords [1502060447935857876,1150368615798434,13643356008346745605,17500994280048697451,8169626966677913600,6653863267419686742,16141188667871179477,428637399260229920,5796432105959681110,11693976049600086611,6355267739245106738,3122809000526250846,11783831573988037173,6607683861631373681,15030467156038073462,12728739977405866572]),
(packedWords [1716218731085670780,2771343479929125513,8224916248788954634,17464959777410623346,3852200723395001113,2386628934762983476,17367006273622243710,2784856478789402656,12624915500880196694,7089587214581428839,5085238281804455977,2747082656654632991,15063228297705292041,5532148008380944176,12920559536744830797,3633084480753587745]),
(packedWords [1300139454518114075,3375193033201811472,6581606618826276950,15390302570258219538,2360464689626240768,369489092059093873,12893086115250429953,411350413676650613,7950684099333652092,2680340816061710620,6300870505250313905,1538332530248550214,15378984675664000194,2365724754093671892,1855962591324810620,7182252410792764383]),
(packedWords [1688298946419515997,839765429462509033,8519430750146289419,3994751079236514055,4321624021894182512,12682172487551009317,5292950442639491689,5112262079820416585,3179586580639194910,9883184364963386383,6197730771907202246,2543852566030103375,896584619683295851,5698771297943768454,4633753321172107329,7210556859652444165]),
(packedWords [1508424417745637556,6278019005616096690,15998354666217107057,10401750947980185674,2334395497084517317,7647416487735771680,15329726689274352665,6300870505250313905,1538332532761964374,14206090315779806561,10746188130855365429,4551860766857576747,13061138636865307568,9143397396787330291,13445428961729536892,6028234274801189702]),
(packedWords [1509058497550423279,1150368695395013,13344950104414971657,8267578752377053789,839765429462509033,8519421828982179643,17464690221523576688,3816180793457246240,12624915500880196694,7089587243234138399,2200326310128394137,2891268269336061254,4784870723749867787,6220613847421439794,7732423387440548172,14277340527573535857]),
(packedWords [1426844161787253910,3131293854361725876,11037254843040592678,13038273543612331230,14345353496429084978,6937237096143021638,9298538317282816261,4355270258614150905,7647910220365412402,16681347551383356002,27687115334699266,6866002289272884054,6056529313673966183,5085238281803210100,1105071898020423757,14271710356866806379]),
(packedWords [1227794057509638407,4149425091155403396,7431630312832262946,6080178669209035367,5089746282586263312,12920559536744499532,14271710356866805760,4684890566318921397,8441757267133754450,5962203449487645067,2826417944854607717,13994099689457676555,7089792135859855971,5265375681258669730,7586036551702354205,9421906562187929564]),
(packedWords [1509659103941842145,1146953853766469,8646947221486481717,16687541375512368585,2758871742321076153,11186344110187638351,3908929133380202496,10687331135666739056,516740903527840555,10446710049855983864,3112259110680041285,1115700403933334880,17640318277254553867,6296039040157754864,10819283020182400011,605093867771252]),
(packedWords [1446541691125735430,2760881556406806068,10459034606643656203,5005851806800466846,2770956384671383761,15389241759250051392,13063613093267969232,14345353496429084978,6922161789826391821,16311208644844171438,9679376440706649,4188586540091467590,11702963197243259281,4418226085403633481,10033115295592377167,1203392440297256046]),
(packedWords [1419081674520544634,2770956384671383761,15389241759250051392,13063613093268128995,7035983132676638484,17221769442924585047,13836788483548917941,2733882298089305859,5695646162973123986,1292856849471018096,789057449920898740,17369034596621283072,293620206903513268,6320087465860503221,8443146910270890512,8464815205883315216]),
(packedWords [1153016773795193356,2369474085191899120,369454092372696180,5990475330044141569,428637397197718933,7503126158930963801,6154830132949827676,2387484087830992421,9079274832624900398,16167690902369179421,447845399508571893,9513226813132078350,3631027644385469021,5251869280959416560,12995055232732218405,16555836178117273974]),
(packedWords [1504220506811995359,7220650519346700708,15404304067174078017,3508633711987920987,3512912362138578151,3605016160458182916,11675115864152596480,6437168174582421568,6638624761207680289,396598594557571593,411827778918821472,6773431824068663638,9223467512188282262,414914047575466242,457115384199285280,12708160148941673187]),
(packedWords [1543346356558797851,4824881676897091698,7586035075124474707,17489540048592573115,6064035579139341815,17383394963139980344,15656801040722618764,2834411472828113031,14211813428304087895,7596203429101488405,2064732244450301465,5918329175292874279,7339802692637735282,2649735287083502322,6942232929371341644,15307259277216658995]),
(packedWords [1481726082406225267,4680753359409603348,16097049136549127777,11877506815380985036,7148585103637285684,17349859106198132289,4140312487983075645,6260323812535720305,5717672984448370502,15152648829777556506,1150254677458039,14519314860965894688,13983150200174687617,2383749047145078996,13700288827809339736,5853930615612207439]),
(packedWords [1227016671917939069,2767873351466755273,7864227690999028776,4146732622760397198,2838900774183581253,14138300889200704307,6177024189534864858,4005367172466227104,12682172487551009317,5266146851842496799,2204836509510082537,3900268151463036449,6433428980413956801,6204080268322998647,7568835108589236747,14373533530473689269]),
(packedWords [1493290673749333063,2350884757816622001,12266522981283426444,1357427587872346878,405325091523752213,7711734211395544921,4791925396144091752,6260667962112693842,3771256899421636395,17371886406521132231,2374736349795073044,1954900999627086273,12980707095709730178,8958689342684823315,16392790242681401468,7182133372864476534]),
(packedWords [1302456888817989059,2689426662273076838,1751133085010112845,17739483107998660119,5563655611466468612,7948624647138970656,16289688942718050567,6368785422450449923,9083871804205826571,1390869231181452676,816436281304184576,13003704768559152277,2459690808208650729,4680753220370515684,17537989888110292992,294494523759825853]),
(packedWords [1301552342790424948,6372603624182070257,11185764559861422395,8185168091245478632,396318121536914866,15349942036657628017,2328456619783906688,6219758437253600961,2042788491560031577,4704339526958174490,3175352385278585745,2894531508365756203,3531524575017591726,9156913696986856915,14662827271829825916,1414548044212720665]),
(packedWords [1446032836469851147,6103624681482833206,4633747759181480782,8516674089850340885,5559149812654362352,18404042421398102,15390304681404925302,8918142758660366580,14935876946549389328,13080722721700116412,4157114926978521189,1665972455854162725,6636971369060018539,2504288631742483697,670126422625763406,6917600871457014286]),
(packedWords [1238022128634581253,6363935202813619172,9747709894990239003,12976565784827474970,4329115178158952931,5430252997412488993,1497201636725019838,13957821536412509844,8176004423688101244,3721518053356073935,9156913505291637203,4997889806637967888,6918391824434041640,8534487390249589202,9394143258592995702,16190230951274558853]),
(packedWords [1447093315546647492,5870367879656013031,16032521190469110272,2578079978456763,5994767558442702117,959831566051512088,14208605264346252563,1802915515874541715,13338487530520296217,10644004251278293201,3434211516570742088,17307782828502571008,1420116163264598111,3406746651310818999,2091419644681720325,391628527043609973]),
(packedWords [1639919216723902464,1992024047943155861,10088207619074514755,4733846440596714343,1689332560152565539,7139913728364307243,17911145600853428353,3123370765555280288,288230407312358209,7163328631613965588,5928201775072018565,10016005610610361681,9708444894620889091,6134387932332495557,1373867331393228047,15361518591855063047]),
(packedWords [1444341220397638241,789694541212616786,650848495778945024,1179711313108530961,6246595219367870880,54502843480150105,6154830132728063374,36982363567113057,12970441036863333654,6008107780702110135,176118683099343366,14135092798347544920,13959823365188448256,13566275090343285569,12707135064686732059,8080050574967132198]),
(packedWords [1153813987036206401,3131479670227151701,2822653628197996625,7055612171637236308,10900266977316608466,9394143258089826422,8113083961119801524,8759757602453070068,13988484765770327228,6064702267204912458,4698808300810223861,6929971982878700388,353079799178269919,7067511628334588244,15159420705918209808,10722169614852625647]),
(packedWords [1153578148315697152,28442517180390165,10472329299391262808,14990021696591512895,5856126830524518625,13281526038793423621,2452497068724650502,6405646272236425957,7570855972396425999,17691568519278556523,1249067287747362930,13643836581237824820,6179260604843169777,4487801006646574009,8303133328544351034,6322836000606880006]),
(packedWords [1423867705850397547,8638133143990604899,9898527712816128016,4612548806944257001,11106587373689010656,17585149178772033291,6093503959127901514,4698808300810223861,6937484009971962465,1499806517583615199,4662715500716909572,16601522670748879968,17640426519469847763,7166601816058454404,15332246473136150054,1350934511895519909]),
(packedWords [1715329262852956255,3257750867456317047,2091419644681720325,509193359135138310,6343283070612215024,522788896449256769,10525828925672763917,5467949717244693628,1964215698085538119,1541093044245350342,4234912049136155397,10670320466645060372,2874771460778853856,4032848182205157719,14211822697457238068,7452906482792880085]),
(packedWords [1152922134020904216,7761165724261896565,10384057379111165520,17425150107335095092,6625436460972921217,11696078620019767122,5885449698899259899,10886225691986901984,689740564062605691,16214431393176605110,4301408490960870578,7461517848658239062,4815912826345255699,10192495382939077618,15011326630995147269,11529561754125431673]),
(packedWords [1274518846603621441,41312184013647552,4611698956277234009,7224115084817825796,1978650456330476336,4395674368164938320,15170405805081736499,3312089619766016,241313654666085942,7279627757166791620,6052841544568232256,295988719636196123,3475964518851412410,1947504938969137217,13043517121935895596,2793967149219225602]),
(packedWords [1259941444470108871,9931220031704662165,10968083233911444736,8364622343191303191,1987659737495524341,4851504555513349147,5783214765612167231,7990170167802490578,14195347925255930708,123878676723499012,1978360185332898612,9944088714727835702,5867124000269144413,9926353074915215121,7099592064260904219,12976559426853142968]),
(packedWords [1542518560991514944,6291861273983548659,13445780875161790301,16392360075518517774,10547988136762102242,12467604347841419969,12980707095662215452,8963197172541783171,12707259607519846243,6116277610613236979,7207138610751299972,15276214424831135265,49869403790005610,7842703192664703107,7152705078370087936,4735258144706663269]),
(packedWords [1356552249574192487,6309879903528320307,13870228935134047127,14008267297754227555,10566009403985318434,12777242848468758919,11632522771034092570,13957821536412522209,2557063482026809954,1502028424877810901,1149130345685248,12766567370241436268,15479153601887491483,23090877015197127,3976967750675356160,1179711341931704409]),
(packedWords [1495794399374849060,13570517922361721157,5350616678731707287,2471451464656412847,1185547975142039299,10523504963055095563,6093441718462046452,7157593523466749668,17538201017264690020,4965328561383777493,7026974486285803764,14944198007786369223,1508495547583955990,2743465661339271250,650526101915248432,1664412322493370463]),
(packedWords [1153484454650028895,4841379685464802246,16141928953308172291,2795612727614280112,6455137253735348437,17088989734349828185,2684745458900887882,4114396943418593621,17161060844279534612,10767563779745105861,4218078716197879303,17167149793962083898,13908241778522190091,4156830433216643440,6719812730417027342,10924904909997072911]),
(packedWords [1420067868000347067,1928588583153577240,16659158993499375406,4611752012266128778,6243531084174940624,369454032243154035,8291251789677043713,428637397197725813,9032128758237183358,3734467002116932215,11007489485355965859,8760523883651664211,2502966626623218038,9845278037296821845,11170498519422302774,1259127261111100099]),
(packedWords [1504875197702964436,1194804101600583874,1018095753508783001,3532559300752221600,4608252417104336,6425764863005888772,11555464321760866304,13953668244272994213,873827653475502853,17440477315962165016,3341774277876341207,1249379861220430657,11799784722870149644,2369474316393535189,9968336768728172121,16143500247845007748]),
(packedWords [1847083215462408368,9199995785136388,1105079134008514637,4686361300933883463,5662271917910085388,8164731503971926081,7088995622431875161,6233552917178948793,1527483030390012691,6164042666617378156,1281673463531387943,16518473281204373050,13908241759869711469,2635189904746431051,14214105214526713423,3895416822803838519]),
(packedWords [1223338013001208056,3112259226373939444,14920589170114350336,294153554628731582,3172712657326397137,2109589647556587280,11530077422493647125,6243572911875825876,13700219181076891585,12980707095659058289,4703247029789606165,8329163747201599094,16190325496575959885,8575052256019111171,7743905270813849694,252053011383219177]),
(packedWords [1388902004030111746,789694588499556832,17616077197148213367,50796203191211121,13957821536412516677,5350616678731707200,17681210086206280912,7094536524633695092,16313169137767863340,3804715491468047567,14732622813842705204,17312036304679399168,294464700012484024,3655070467176537265,288288702071901009,15185012536351109817]),
(packedWords [1447111032002254702,6635390097999870405,13417146596508374557,2670169493016765733,1388539223764964373,4473329067531504911,15552403029704214501,4424767108832180930,13546951941127584596,2502123507342901939,6049096615200504247,13644256234608815176,8268426470058006930,2848951342925620569,8224920517785018423,17712717488723383744]),
(packedWords [1325565033693860525,41249745308445616,872297108924878161,17378404785513624506,11088571019876064963,10114138506510003831,9280230480724369744,9161418955570696545,1908509932946560595,16233082899050804455,7067511514251617284,16600695749214529536,847850823882920113,2753288240530464279,14211822328354533924,14273962431558397952]),
(packedWords [1472201222622438936,5568213093235866690,13703280538994913547,4782640766373614265,41249749604002736,872297108924878162,17382908385141060558,11088571024171949763,10114420075975995256,9285015555328450896,9161418955570696545,1908509932946560595,16233082899050804455,7139576804870939652,16600695749214529536,847850823882920113]),
(packedWords [1594640981344200209,5549681927254658844,8164731503972107084,15908768484814550554,5572668309087735392,18404443745748235,1203686506217099926,41249742085909424,872297108924878161,3535183955906802991,11088571016652742339,10113927254248582518,13883190774873727312,9161418955570696545,1908509932946560595,16233082899050804455]),
(packedWords [1330136126174909255,10881338362509548963,8672986625255777371,16375189009908400346,8611101801190422208,12260416693225236262,8388840605286851551,5863997311363603522,6816026173549946150,6171709197888765959,3149496268295187349,4695905581892190224,12941986420809450631,13957820893245848660,3044791008303088961,1545650519746483423]),
(packedWords [1325002025244177677,1141031546010221268,945308549879502353,12089414857774887611,6062607414110802962,12921938625058376505,12880655867967994907,4777128719739864852,1464976181795492183,3751311583013180427,6103155179929423020,8164733720045426765,4930965709598581438,8917414282336491687,16085986846305490206,2865197867763091852]),
(packedWords [1670843738609817361,351280795722012197,9376764548696203776,9346095416159433567,1648800162249386726,14783859328983198017,8070657522695602184,22995418168578533,12393906196692601128,14321448699371241472,27024143691160341,12322325426302533929,6917559423432058142,5854685402383263328,465862325704101413,17622316260725773734]),
(packedWords [1398721108723220574,5000048920999314771,13350133549823669573,1420680227327163419,4777128718894113045,962380563976855077,15316221664860460178,2752984864969991668,10315130944804440832,26811471124022288,4692950214252239632,864693028637748992,9468560533089522531,1550189441503401312,15349634819948805,12900567261102076627]),
(packedWords [1446266750319517790,6575256579949856146,16677392827280285696,391064539145560589,6571198515216223346,16301786310765468704,11530687642668355994,4301387599703384208,6812999486042990705,11738357001095591273,419988295651048468,1945560627330947670,17684887404837626382,423914900444676178,9944003541233571179,13091713102075303342]),
(packedWords [1719597382474135485,4144837855686310624,6719823759915162419,17828636800565148017,4208975834701762261,17088989734351671583,15648098198332696013,2785897740005282967,17167186992357043000,6312092313025033326,5707778497200541286,2543854580357535053,2745028936182068783,5613199605951974790,2255588942515933517,36286829641991]),
(packedWords [1534104120204186010,4301387599703392625,17622043332279728780,1356866631221674728,10521344437555125314,6775017844886450747,6071541830962520171,8151603636066483349,7647223700444774688,15398746456894206877,6363935359621879601,3061554631102508668,17562727315517805502,6445019948957062833,1548204357780249148,1448787944677060922]),
(packedWords [1589573791611931847,5521413492431136290,1156088849993528183,411831099989559580,2161728193257495397,7719398790988319232,148655217858123189,6540177835312743192,9019310165588141913,8071576439425249289,2938241806238568960,240135234974235457,6919571186596394271,1910950215951457285,1377509128945344799,18141979944966722580]),
(packedWords [1241400034698080511,13957833010616675281,1404106783902234751,1433409067522315211,9012756723172867283,13221534593444976656,6918391404151919188,6643735402651069460,9595857057759969067,8448800820990555458,2724882448285320932,17537479659778034631,1508466958774580429,7026974845454213908,16096697254143121762,1502058179941463251]),
(packedWords [1454459153813710037,7130568618039796788,16673193195101016930,3808182801581212176,3166223023305334980,1682470185197749557,4140561955249145801,6243518882568344741,10673945934345660968,2600358922302284821,5095003891667388050,7349982753561251675,7065403653727532817,6580338888287666592,6719816406098351892,17686500663725643139]),
(packedWords [1154652482696523965,2789119051591198210,7504793978336033320,2732339625174374727,2411658997168167814,4633751491548545067,17343098796655051276,4716879757160297785,8519448342336883030,11920843598474813971,4730977788969958373,7715044141265421587,15555218663460370417,4486165061616538053,7138196326491456275,12095890902363511835]),
(packedWords [1717345034986551697,4419591528018951538,13927470956297719131,3851442618243969551,6545246553684916613,9445077412173864257,11248658103070765673,5120600753614176930,7732423387440770639,4355349134191781423,5613190808785079676,14361036068242208078,1596330037597804065,5586178008084907490,1165289563650852624,5002726659191662011]),
(packedWords [1369722744714002559,8250722200815221585,11329879747937278267,8185046652202820335,10124910487044294016,73664432862245408,8459825950001759154,10912888597700048693,13413361639771892523,15080333681531507594,6044418361038050403,9682354930702344481,3754379296422408469,8958690276259298547,13500861940948515927,8156156448919236917]),
(packedWords [1420701175916647371,4680847871175916627,12233769930694390625,11877470739657491668,7022470140945916404,15519673487461767522,1501950477307282111,788796518563288901,13546935865295659788,12073367437202299194,2371468596413082581,2173778485758134569,15483379533821966019,139615252620794069,1592503182950737178,15257633244291602647]),
(packedWords [1603367668164720161,5586175808895012102,1102521031043979341,5532474936356977777,5689184687633730292,1611257038115071579,11580220941425518020,2731844645328606567,14507967891803105607,1446874436687508497,6283673062148627154,962421683644778042,16214430700009525779,4732187282898893751,15076891615881945871,17851487743290550221]),
(packedWords [1427496993164112805,8931655641162322016,220768385600173867,13061049789371348288,3113464172741340180,9626957136807482384,13080829455748739973,6643735632472973524,13628196788588822905,10441726649672560790,2730793423394776624,13629529344779180407,2545138613791134833,2392566721293892692,3044791008303088961,1545650519742887117]),
(packedWords [1700406309205817201,808231250516445538,7586050090046985025,12401578892094252052,6099021065454966580,1105071880544024357,16556740565875349018,5572712294382062918,3552766312551162189,9662276420227638801,5550140413916564684,14361034105459837780,13578721144198591510,2735301450075934704,6799101446264634712,11895792669147666399]),
(packedWords [1499805280475545775,4706551317198101509,13413356562475540518,9393988098500325383,3167554649423772803,12849162840193622396,7182816941814125502,9003746222697708595,11924392296106399760,6918462881158378818,3140487970067327797,4551825475119646105,15168852874790745480,6823944491440416304,11964748293609826336,15329445079746147521]),
(packedWords [1499524561518388467,1194804291396553844,14583241461324623681,7598716759526088710,2760906846720304820,17365882775126826534,7087670848892782964,4244012855055552937,2242411184170053977,1517449420156966181,1388530421764264245,1734466429838411074,12086880230123886533,4222077630295653748,7948631345335777102,2749251542003299857]),
(packedWords [1446032836469850731,5698191887097220848,18404029996620833,1568192418011210253,348765282415565762,1387568690653955926,8461720770682480591,4302453939170574450,13644789527592744274,8268969910962754227,6049098820962964519,13635071209613886779,1834977041965633629,4727683680385188516,1464976181795492183,3751311589992871439]),
(packedWords [1834977041965633801,5534017174121631542,1895272659918523220,12682148594135193029,27695639502719367,7364095367509510748,2454844673741899203,3794125851342232114,7586054174880830296,6057718854897238623,6620972389577412412,8164731503971926026,17588287598640250886,2762053637416429077,11756247093599282364,6064731614062130565]),
(packedWords [1531078535762998479,760160143826003,5942277362153467659,6422516262816727892,192463274866485,14348245315222053173,5148236150934516326,6647978651109645268,1464976181795492183,3751311626063508491,6102377542131801189,13847378463117628944,6918421919214646664,6598662368187983508,8160880184995972417,1545650519741060017]),
(packedWords [1505155023244461268,14732622686873387013,14134127855336079708,17294110182583181566,411300937250929603,11173606610527564412,10458209168196129713,6986436592081330596,15348280837345474091,17712157817040021437,1132109179448732597,14788045509366365455,11965867328625415628,6053131784202241602,13212634586186814976,315862571334349066]),
(packedWords [1711431869489869837,2225920741423275172,7144242515753067813,9421351103278474693,3834092838255805124,1611271289183583068,15184269610226340459,5698191886991183222,1679057692604633421,319279691167627552,1204097175460859954,7156257609242271055,17718027649132230083,1293200852654774407,16662676331402086202,17368774431732602424]),
(packedWords [1155233043325531385,3897012488209125696,12704936742405316726,16376344588408226608,3924047445673860097,1611093546241164844,2018517037645824,23232681542766784,11134751705084047142,6919277887172097046,32674352752344148,17585240631969618214,3501590562977738902,2724841881799915107,2923191478048360513,1541775627516658603]),
(packedWords [1590136831860339379,6670600005435874498,14072852773499357004,11529227111174586373,2337477200264372464,6062074153889976864,10399218096713835223,583114372830784,6871701387384011525,15283246862434674019,424976638674929570,938686092129997062,10523511903689787187,3514816722027883863,2102917143747456593,10764824965401654737]),
(packedWords [1453955159787770852,9102856323234561523,14951198437470878844,17562767870629000101,10868204580980489171,10965068854335636268,1478606425728742862,3131632502889386067,12773987932171294615,8241119965338162003,419988295651048468,2000077811697960518,16497639832196056276,7035983144220582772,16312905224928156514,1502057630118532306]),
(packedWords [1691115367063736924,6634471916337111415,10968615050589628968,2479602240281514599,824357971354913589,7790884235052019764,12186235594767685058,2684147577094683360,659997003218336602,17660682114222956977,6418116833438024021,1734472175757636884,1574895741511648549,1388739426147832517,1518052905405758243,7282056942519835589]),
(packedWords [1665257525150173472,6720521129947513179,14214156944175153230,7356714955481970231,5631231598794329398,1102519891773118763,15136687292489433351,6725072965815836773,7510757045510970171,15103449934306439575,2382512096490365136,6957783357577160817,11738357001095607763,411465118238005073,18182810519003690898,8314086311056670938]),
(packedWords [1320849657292088241,10899745904388016981,14452620563465958244,353076981377631444,192579371359586,1682469843454101078,13973647795892118347,11079947294090755825,5158666314188166524,8149826636931495309,1951625803788538705,4706913845700006736,15059332452411397079,9030776616554953683,10962100257520102432,8098352634381004903]),
(packedWords [1303606008044872582,10512328825038330914,6096118940000562465,3754526218945327203,2364502096027808194,17174162669562090561,7333626992369337574,7026974415081375122,1157519491119516943,14990333991120897723,6553224822456140502,1102519891773118763,15136687292490479063,6625462503509921431,10968613040490508340,11955412303478121922]),
(packedWords [1576862902018584576,10882314485364639460,17510005720808284195,7236808718817871291,6769522972403367945,7663883973036346196,12682207898944742420,4712415579108232402,13356764704846033756,10376341244391195326,3154169008252210960,10769012665508390,7088144670118654217,5530420413831843941,15708591454764924939,50677478118032788]),
(packedWords [1574956821402543347,2685409342334724,7948624645455447902,14010494914916255186,10976938219059171120,42825777626114630,16497529900762977769,2770960957126514629,14654293604707922688,682960092397958254,5706061378125913698,6793368820263535767,8495237316662472704,10900333282727315172,17510001684537271076,14154337746458977729]),
(packedWords [1710628589694678223,2178202754310034,9747730175818593946,10806431717688029184,11107549448224720612,17510001873561974312,4930965709604382189,6868695622693879813,16904777920925691471,3458868183985762937,5108475058769271125,17449060890580091033,2729567382078416115,2692008022910820,7948624646455549278,17470948278597061004]),
(packedWords [1415644674806251783,8950347057287482656,4600097192412218,2743621329114659183,6932061690323337217,539330254196839245,1152939473702942209,4176544726842899425,819659110949900288,74193764729083409,5548434811648958435,11268310626243952400,6443912004286608591,2177104795679126,1102519891865987935,12941200133810290951]),
(packedWords [1501106084236015121,4262123016709738617,8537846397856520781,5764773965992096688,7035982713966825558,1025402449415897212,8145710813309666516,289821302350019,12493412887371019280,6200113934491271168,8962450646064849268,15204153474116094266,10815197898708383685,6954587386115457025,395289219376064097,6111947648717493766]),
(packedWords [1838612509917734440,5602478474947551683,14151001463098247064,3898776105704599552,1186651642171384436,15780614217395700577,10645773073292198149,9014376185957474836,15564441444316223291,13123856001286567887,7017657574792626183,14920523960517114209,17642570098735625748,4289150112568971385,8890444002121537280,74165177745618458]),
(packedWords [1429439285395718405,9104470173034046292,16212959790678550333,3906114082441288081,9094498541328616960,4602072457946429,446223531274959245,7080731063615422465,539858161560334669,17293840545914680866,4383743298808872385,820239850689322496,74195826867222063,5611485206434111987,14511342218436511248,6205463814743113728]),
(packedWords [1604212135218411505,7152810652718268417,396063464586732132,352969654870783538,4473833985201410169,11276703616150683726,6917698081939194847,7207138191507066966,3404112460747112464,8641671990788465892,2698271699844518,4057233093436704098,14112420329737422822,1177175895848734240,4637273549428579,8422294257556936233]),
(packedWords [1508424417592907328,5097073462124495184,12981192990082756942,17293894253841474665,14345353496429143670,4415370902966894656,17467039372915557610,2246374032359094,5498508119518545251,11811363769634785274,1177191293307539088,4600311993219134,8522022706564694277,7166324750403764231,17442536147779994446,8070468646799102948]),
(packedWords [1444601209511695374,6215737514994061124,816470947143094822,2475866274857534478,4684417322483009764,816470946697338212,9549116534065755338,292659445319740,14361029234824233316,7241168577858897003,3167795559623905008,18386486093443271,1508424417693570627,5115087860633977106,7594234929858539264,292494927584484465]),
(packedWords [1364092958856163744,4310403943771363041,17623154701042566656,74884374126256217,2379428258782724277,5404324007001870164,4903105734214616510,2727241169504911541,5404324020699270182,9637229467982845517,5945889866393869249,386152942033704593,13135964797136589497,6683342033358182082,12974961495551321152,13063535161569444884]),
(packedWords [1586811152669406742,9031435231040863830,2954362498199914245,16165988648441390357,1239259958365590677,1592510399151337059,1422575192065917881,4933107594249764953,5125505081167448325,16543223951689418522,3346950110255075954,13210185888713392449,13554500929144727487,6910706971780145287,14943339247714830086,3606545894822278940]),
(packedWords [1152939786924748894,402599771558579874,6993688208316265013,2853092304957101546,6866149266048181013,4564688257490087768,11653436448565982486,1271480830172402501,1518052905405714192,3822729095289164476,6756172474096181449,8457256262767812382,14226137860442190517,5941012429928815714,7588865218223611997,5169393121366108099]),
(packedWords [1583714515440899586,8950346949112037377,775077662419868475,16408695161705526348,2365595009576935572,4836993827169638945,1608629543877600181,7295841549447216084,6141700790719632187,8381827089816097819,3406312290477360,665394021171221307,8381798167506309537,4301395295748328610,17246220263600018492,1448964684710503878]),
(packedWords [1453955032415135279,580799362965617,372627059413049344,9831121949630346087,5360239351402023488,168100759386196264,13956655549012177337,5377780960957123201,12919265376972421953,6919571186125960463,1167854040135320274,13573218977838138880,6153656183631958541,4941024129509311560,13986160370854835538,8266168008951572413]),
(packedWords [1464232844934095799,2337660864800489606,6355881644881572107,8121477983845770261,2242987585697750868,7738404353022194784,12682202392795267775,13566276190396682327,13781426450773270858,2548829787619590153,3045391342225410643,7154608765696847872,4612624046688477623,5373275162037930611,7584468296538261313,6142369434893921221]),
(packedWords [1542533404378902791,7301863519615592789,1669152217536420352,1153484456058302469,5343647497148306947,6917673472813456705,11007387758528886983,1808417462988965127,1803023556935922968,12160027624854110913,7238046916854371328,522790743286661121,13170498467317564261,5355737951037816897,13063396301962589002,8194100036796244497]),
(packedWords [1464268924980868166,2374607708534508657,10448355253326775611,8267489286973400537,798046478853292241,15821569735584531601,13135945981449926086,4698808300810207237,1247814878205688923,16435435567313958476,4703408425001173301,9601979465294305115,17717543383206401540,10877883328471923681,395227226280364560,5033430859891753685]),
(packedWords [1610882832503746992,19440901298873729,13351661853895406922,9345895504057296147,2156033736722572484,1467558505180566360,6057718862111967599,6924214129832373688,13986163660693270880,5170714105814579396,1797708511204825957,7723206175967282688,5911262476035344585,1834491602974085490,13935387440674489952,11724862591496024593]),
(packedWords [1361619327157825937,4688792849870852609,17678564929818725952,15118180848486438478,798602215588976194,15380109730959590688,10402877133839700375,6252767738097443028,5269409777317072161,3754414350976620036,8944449215172193302,5120792943997818748,7352737107149776431,10493914078733031042,16108322049633795777,11602745378956751029]),
(packedWords [1577833709063546356,11080597117334886918,4002558245439901580,10491011232119698502,2365596454320677108,5557780701980676694,14288609767720740316,3176804724255828817,1692339753849013886,16586612867831169982,13952438873456641462,6657868401519347010,10549222198009894769,3824230398374922514,7010136903248101982,4140040283928356203]),
(packedWords [1701297395301111666,3830153379467124064,12564357644203110739,5275439924372293910,2110297210076405236,1613878265636051806,16558432399296289165,7073322546799448151,16002371181057762349,6162146764441155346,361956338789473810,432444105326948704,4758340975017129922,1231481811291548949,10822771576088321345,10791291257991771588]),
(packedWords [1611168895213166883,6252767784562591188,1810785813542604331,5843186807050528303,3176804724255849574,760142515393545760,15296793842978722898,4274349855545688067,13745444581555747941,15389111112562693408,32674534677107728,17317168346251185233,3507552185289531626,5872904270327037012,2987737247806360440,10626093320683049791]),
(packedWords [1576321467198916032,3780132191623197360,12708472832099882271,3752374886553420815,2086306945200889673,4332771993816996894,5265865583007450390,1272203538144432663,14438788591534816788,8641953568456364207,7340867462721504757,7302223387201725270,16435717454976648660,4712390288506489590,6773504038278399816,15500597514700066907]),
(packedWords [1350818433942377826,3257661849696088149,7651164297882525252,5132141939772569372,452357799911032082,576550944022641765,15497268200793776655,4959040727847486562,1387574639268034144,17293888454338302903,7351440654272123473,3769883506490016592,15059331637508396569,8959356737689582549,17985448306450754199,2729910100743857630]),
(packedWords [1531809947134943239,4706265274831475111,14294603034714783252,8641953568456364032,1176210307948176965,17680784195749032825,11596908684042567941,3157218117520811573,16094637135307865462,9268825714453381297,1176210425567471136,5715302883873090304,148091443332826897,7356141973579186501,15943083002307113792,17681204113716990556]),
(packedWords [1537223713005518848,41276134661450816,2624402393003324569,14281018760169653815,32674187937206625,1881261742242219883,13091713102075303342,3932793805976814004,2647083233882563627,14257318994541327885,3121301839799790449,5079750519258416427,16167683521501663665,7372392592465723474,10190590582003339803,403446096758634082]),
(packedWords [1519421336569553337,6441623099655742192,661139607369399105,7765686616308660218,7174234276508797713,12692857227138173701,2452501239121347087,608563229303965751,1309834214305645361,16529650192075576724,2411984584473983257,5059958813318683919,2853327891043701344,6752046319683899442,6870929961140773722,6322226790918574685]),
(packedWords [1354861681059340627,9198101963061133365,5931628948983486035,16233061809951323158,9697848922048281684,3253451681714037803,14257318994541327885,3121301839799790449,5079750519258416427,16191578730905630091,6003651600067088721,1404654865687648636,6199091800344897002,10891360167278894339,7736061861126266999,16199578567032452434]),
(packedWords [1377413410983850751,10102377731351184787,1731022836641045307,6220597037281699221,5842688617134584870,7519537375387803926,122443575709116527,2987787786342306757,2239068650436288354,2868618517226211724,6839134254613421589,15724183727525707316,542698768022927212,766276444100847202,6870929961140773722,6128599335648100361]),
(packedWords [1228181781485811654,6963329272139113202,7588864439555898891,4661620064279819872,4329114828640993699,12987118786342796902,13052371608875946087,8192154374900240796,1896566501759346775,5009226955893383695,7394916227174178928,6373564412119408128,149218044765831692,2342445775837528211,13338487530547559194,11799176915042490608]),
(packedWords [1350326597003367765,5900469258259222818,10831406200400284213,17596408443948455508,2384184314664584694,7308779496218310765,14193321520689193,7800274600882564032,1304643557150581854,11958351987068731681,8972874702692614197,5931628948983486035,16233061809951323158,9697848922048234964,1810785814703252668,6065552401940354631]),
(packedWords [1761234786997843337,2374950753807982709,8439681281980458269,5276872794468488596,2412084824176539193,1960219325248167775,422035346087777728,3775647469451304469,13501221660743273826,2853327882464983421,7014762552968962004,1610766813991788051,14006297885139977063,1626755037852209399,13695501851954406746,7089609571291874610]),
(packedWords [1175534908196544517,2375202657565249283,1825705875096994053,13144072929977340036,2365835061508987250,1970450234306854998,8204033032665142138,10561899426052005589,17680522936157858139,15411487207568504357,10949966580649393921,5583901955882823548,74401764779164347,5909479523045509569,8901577374030721158,13933352195919851873]),
(packedWords [1724424490262221328,2387005847859385668,1037748062715425894,16558432399564821183,1357780392647681137,819892379206025232,5813674283641144340,3158834636297168576,4592308618048614,16562874457944117451,2733905040230131316,10626106316257792037,15440591345864999956,6675475989527337155,13719850939591146265,11007128754889590546]),
(packedWords [1226422780833403924,4685559024337184440,16803303757067828036,17814560088038653952,1178845813744797157,10104813191602112827,15112175658970378659,10282587172066790578,17310557430077227378,13868678648640050203,4275697255414629781,1803099487915576891,9370133841359990887,2364502093880062402,17174830437198011478,16222947060423099918]),
(packedWords [1572986389495146387,4050394537528812247,11040756912538360931,2042146908227441,3825177168467746994,6848769363795100766,6446446510821226385,4045888738609619654,13500368619554472789,2430071765311190294,1273328210456370626,13935387440674157841,8630691987874670574,7129874724128319202,13791994665574865729,9249601783030710272]),
(packedWords [1378229317612953841,8765005837760829942,3710686049610340635,1166270480613654528,41249625331301333,17984744536387300982,8114455415241791060,6408875535125337840,14004313492317857111,15047940278111864283,2752985053443079188,1968742873774300243,7008584422397321552,9162070215618559110,1019456497409814365,2732445025839887216]),
(packedWords [1326109095947960929,812742730575928889,8385898627452072757,10791854345417716325,1024447110589865769,10692322196010271030,17344601188970463763,4732187276599963600,12636403268050322529,14987997504536526937,4703574406662527987,13770592525442668848,7186413169064318786,605498886102712402,1109893256949512476,2453063982748571890]),
(packedWords [1152933953167971958,6751574670713490308,1470216796550358286,3629632685444122513,4046344863295419799,8157446492379223569,11579993665885291199,7422125002066301301,14005695063170335838,6446446525540120964,7049789690065740482,13192283482034979172,8145710830892130835,4732187276599963600,4593829764159847,6186580939922015859]),
(packedWords [1570366993981657638,3122624318955472530,6485184241075513926,2622950380738671939,1951471990297284818,9799867973535714442,7275120676136457239,1996244726035316884,11336880735766456614,7339502146580525267,2733891107876665619,9401285591598061862,1481789168968148466,6712029601207763189,6672793384140549272,5052360821576160840]),
(packedWords [1350620029100458685,5307904922051355284,7431630304241172810,1714007887763718410,6747156800489349044,7287503052601669682,16674306749861693545,6550128707508060739,7584468296538261313,5767222006080770048,815437570773680128,371722904683937792,9225179257763845752,2721703674063376978,13717334175467617609,12090301400469054135]),
(packedWords [1536901842018748027,8584802468299679190,5192745435164357926,7091084079718876526,6695756720347438530,13927963533814859617,561093569862395333,6801197796782450034,13212633753312034827,5937475530569533051,6625462768724166916,965164566865577565,11727675043942044253,7242075617463776640,3186823430259755,14396151625663571406]),
(packedWords [1575182163990287942,3167795325706054517,14647577868376603462,5919584399369405230,8536147768803739186,5663071903542366327,1567575998619578555,8589307167170184818,6455741273894975013,15440591325478937192,7486630913180771888,10952756888569276453,16312168101616668938,6749053464758150389,13994095867933978891,3629439446279586831]),
(packedWords [1448816947094427219,429142419295651538,6653770218040845916,4852628601530914674,6599604256716515000,15650118361075362311,7184760122082218941,1907503344980879186,1253460851099196944,6159889032821134976,1306813903737020693,1739993374731078237,11847395519295218791,2707904886349177428,7287493831336919051,6446699222502753919]),
(packedWords [1298725894955205565,1906070590032648770,1082818889602173190,14470117928901510516,7444546941341094821,2743647743458514190,14230545058113491644,6757538234500200183,8157446920459381343,5031187855529096642,6789103181581017865,9539142801510877280,16822176850559148292,7490250739033660580,7287497523979709021,16167150332974048193]),
(packedWords [1246743867904094508,5859485829622091984,18254181412881313067,14257318834426799665,9157564607909559542,1620264560390178171,15418654303892559408,11085034745418643840,17030719581383414358,2349800888168305959,3176805160952139957,9825612494292435649,12982476899006546101,2780817086464211889,12554894040917804684,10586118432601776221]),
(packedWords [1710628597389705478,6748474935347992706,1387570210633135461,4760697539538840603,4808005324244333975,8243876949716526951,10378335707064889787,4714078325721533265,300562890946413312,9468562319796009099,3136892564060193590,15853663324055233303,11772716815419529370,3184047135574796486,13500366738782644545,8195215827625137473]),
(packedWords [1190675093368369245,4292379660129170483,1977558431842888537,5831131072002888586,8580291182023957541,16400357434340019326,17386001711701947797,5869752721023703829,10448445324141956177,9304810738412638529,5976624504744727025,3193422754190790480,17366813446606980624,9157564609520565750,2557294835181950588,6199341458537575934]),
(packedWords [1207293822577816151,3131632618795734901,16527176376259084838,9691225738428798597,199081415305317,15156337450444817270,7146750357926229499,1181590242571108788,3100152878602812966,8536854571695227581,7517983325179308981,12617876790750489856,197332334760461246,42993297273603143,1250683515844148507,17562661829590151693]),
(packedWords [1542580180687037713,816989916036163731,6446663732939842854,9689098112929384071,199460527025140,11181334656855737899,15457809080938878410,5103243884374804018,6311643030739966294,16195356742277039742,2771535661611946054,9756104554870826256,6323441075635610302,6755687915264762996,964900684314186084,2599531584782878062]),
(packedWords [1677364736606486622,4604104640238837,9877528616063460194,7307462965003770256,6848128257697081093,17021572349855907380,147857728277803535,5481462716316651223,10091976791229095515,17465340016150779890,7160825943724081580,1964397027761631069,6968590907749208064,1176212624362389862,10017573510934107949,16140937494679036428]),
(packedWords [1294881864763748836,6219758686428435285,3932158375360803926,14288612379695895577,2392566721294576613,15865080081798270251,5843275819235635526,9144047770485992384,12772620372169328392,3606544610646374211,3595862813840529746,1321319828440506216,15410920683225187115,8917408261532876801,372656038286287720,13836501235397587081]),
(packedWords [1606475829022692771,2733891094504489334,10235281007879509509,11529502664729630291,2392565914376192436,3399063077576394512,13118188916886496778,3130360726840878742,9875081750055552299,14007890159406703118,6243835569798657657,9178768320986861587,393597683660818195,3265208686164403970,962417995667234664,15136416745157870963]),
(packedWords [1573486994185908411,8590206337106381654,9799833910881969729,6943179219017315257,2005156374609860920,17307853188654121736,5123132328542246894,7130242081533591568,6442120065712264001,11555464357630636032,1176212484741878083,13556000425176622350,17465820167777338861,6868654958827234098,576557440958597893,14237664059488875884]),
(packedWords [1154400647812748770,2357231164231860501,8304907508073760577,8542902162136171993,6243835210632660384,73630377257095969,3754319647890060335,816989916012817392,6782634370397289510,7391072959249388131,943380117495690933,16239722770301817698,9908870910139705300,1393171603427831858,6722580359130064903,5484050572772217007]),
(packedWords [1227892130724610782,6224777827813323104,6445003284157830465,7340094806367991356,4699011710474611637,12617876789848813110,10671090342578209679,6838142750621630517,5916487008366160505,9477085057737410096,5863888436620581925,16399653584311167243,6235233688476184667,2769906325332891971,13576392198958945566,2817289334514020872]),
(packedWords [1608917151648159344,2384184454812403156,1855962635600037888,73513280292831750,2369663514509546626,1972248936578109081,17740523361524249623,790271229768787840,660117147564293889,7039224715156587795,780548847341090999,7868905013745413471,6178760661239990687,7149870541790208025,5197637686734166557,17852850672326518720]),
(packedWords [1576645891867977153,6785116365033529753,8313778211286148116,2966781678683642140,2181928123212902693,8804596001667266884,8590625047319103256,414905112164133168,240135235086663182,11895708074028586864,3792222603128695012,1611676690691393345,6058858773645354001,7193391426112406162,7379470981157975136,13108394435176235957]),
(packedWords [1530677036328703466,6866191056004057975,8085269485259945056,13530293844790771712,1176212624517323109,4696058548191652667,17421396505679081923,10318630038296035094,10698759343857387657,13941796445221187959,3914035128243947794,13873359222979337013,17596408443944604317,7795765155896054608,16308186064899584376,17545593085628969797]),
(packedWords [1555247730233962591,7597749940190934675,3625633512456314624,10566736471541956644,10475887836761758464,312510707204925723,6100155608234795088,2334717425545453776,10104936019298296463,3684795104889247344,2384184337237614900,1928020229455353153,7340094806367991356,4699011710474611637,12617876789848813110,10670998071088485782]),
(packedWords [1623547670048797287,789702690172001187,3645336233445545083,16214366037799072791,790216079167809890,13624743880912354830,12076464342449473948,7134285932489556725,10958691598093095956,10947796550437451720,6982152913489498194,13773820409411879273,9224815353721294990,2382553877934710992,9664848510189761908,8297165651395478895]),
(packedWords [1300705510678955845,3614122297948324180,1611677430004846435,14128746287186826939,6553224822399785699,7584472174052219960,17721206491016556547,6134387961054497655,8085269485259945056,13530293843257200729,7422514262160785808,6875155215552059448,6190865407535153683,4732187282861724951,17465915466547981922,17685092817524809909]),
(packedWords [1724424514287507442,7160825943724081571,13925618348079449921,6059133514146903055,7188892224939189206,13500368619555023194,16386700719010517173,7530018647071204976,12639851993059577915,12992668958140880468,287804154067938,1110619534734151723,15061006042001043716,6221328669502165221,6003534114178901100,4621848828446830733]),
(packedWords [1627243083902711392,4319387588576185362,15452187688342821238,9268778453980731000,41276131439287045,11037145437559648377,13156280055059015322,405325089973739798,5997482247554683397,17768701184099754227,6044088335167093187,10338439028856277596,2730192126210909684,11080597117334886918,3987622062612418134,13915133726370120009]),
(packedWords [1556016863851537812,1483916711033705015,14438789347703567720,9223389984436871695,7633607007960375472,7286983137197852448,15025732874381939445,8391091711725404165,8023538327311685893,17770756502700048560,6742081510969859540,1541343861608288611,15280541740019777536,1176212624616790435,13546995664675912516,12950457687984177676]),
(packedWords [1202282302754379204,6798595271242760620,1964402421024682595,7319497937155978606,1312738134842763408,13071838656205078337,7063731109257168347,4316307881277466068,13845777894857554693,11529502664729630291,419988178655400321,17456310447244664897,3856560216301765463,8590206218714811125,15431151591461610903,7354133224190227503]),
(packedWords [1574301595718809245,2780560501737259009,372658285235788582,5826292533931053944,8616338426718936501,17175803088459915160,15430062219065742845,9070598731064048609,385131488422853462,4815881959856283755,8151603450042590704,13476353386225233953,1608635900412425886,5873241751226761461,6935883747566121874,240792181232305625]),
(packedWords [1726027800430355866,3632373202652185778,6722682069268543300,10900972755453608460,7589136473955199472,6485201439579836773,3725995593872041240,2245361303145089972,1467565944270381402,3752440032621179919,6198104726467534425,8530087547340572768,16531607881894634900,1483916711036458263,17465909733521232705,11799784774854439088]),
(packedWords [1695620272629774188,767235221043437808,12708472806369814377,15352040533142468713,6549194012899934208,678391782012439061,4033645886446051769,6441623099655742197,1590236613904959297,6612765100735074485,7530018647071204822,11769086362543126828,15475822148900189515,1990601386721901043,10531181587147912998,3800926168186347529]),
(packedWords [1629548255232427534,5824975111972869281,6016710392298936956,7352807769706837014,32674765079459476,1710334511478645003,6235233688476185185,7657716091245049361,6925181751122901638,17480559305745438035,5976624503133589809,1103646906006250108,17732215679286507005,11008467199804872453,16255397468179757148,11773073407495349537]),
(packedWords [1527950367550170763,8764265970769012197,15791334037686493990,6171662351206504056,42399368284898965,12568338948794193462,10671028302354871317,6098246991237632993,5138995417263123755,14312733210504263126,2771575778306588390,3422496257336555814,10847213643775344901,3167900876929915159,13786435110199105114,3508406985720423015]),
(packedWords [1447374659532349767,13570521313232763734,6054421200318617633,1608635900412425886,2392566721294389633,2390221576673314576,13118188916886496778,3130360726840900742,1034000653017649246,16570601230445396503,10692537681377008070,3477172289842601482,16604257214492530312,287088610531733,4689603671568675171,3823292448317069247]),
(packedWords [1202011274614559425,7238954069567102786,13192275909971981585,8645331946163108252,7135934243423150311,14294601918276698128,6243959690620473781,5368769363124289618,811901066954280712,15135763552130343871,2041182985222036531,13194446594250437426,3861592285174609389,6870697955013824263,17299686540994307677,7296417470169178555]),
(packedWords [1229331793211810051,8539002270857646562,12488804659401953645,13850940226657781414,405325089963778326,5997482247555383376,15454108678092764498,9697848690162690997,12626989561993763333,15283277139742725143,1996244726035339650,2114794169828650068,11624727290202652961,5863997585981527782,6815251977478571558,7338124548219061724]),
(packedWords [1152927850460278878,2375270865437196434,720668012048420615,11798052657254818313,401866109562591426,505820296429122352,14470399610053441303,3308110727541239143,1381854690939335967,14224933837827033399,3997269257570956281,1671721510804769630,9637525175026973069,7073322546827976777,7881255221736212493,14397465706671949762]),
(packedWords [1154428544996328735,1352508226562238661,941206947316742977,6919571197673886997,1240677240749908327,16096489304668749663,16989058634847461643,7512203638899829360,12333982783285760,1178587818347128608,479383798590232802,1110843269323971905,10376506457525233010,6351648149707497568,6803408521161541637,10587526219852533863]),
(packedWords [1575862627976590815,10868874046697805622,674578866114007900,13107893661232633325,11004018331215043062,3845025034257436736,17677796035545305377,5878764665428978709,2041241977771620958,11958351987088487818,5864427266542679584,591679507324376428,7659547762602668,7836315260401432177,8397158010417330230,10671116864815374336]),
(packedWords [1325478732282714008,4059839161633958032,10632025626273290,17774309640308840259,3593976314451154549,10673941707676292897,13079333431662331251,2271339364835728709,7141822004723261493,8739579057441032487,3907195065463551097,1671760242078167133,10425610091496331161,1055939132818547700,1397211072755162433,10525828961542489529]),
(packedWords [1520344303929624268,213573546402644403,7584471955025674079,16554491199900104129,6785081172277419641,8890446347121560418,562950043247919,1425353419976413495,14222513991741591393,7283183678709059593,2937768693624299425,458699807427836762,17418587864479914949,4815026849437804673,390247463758442858,14257030899444347112]),
(packedWords [1523645248178332949,1240677240706241559,16528944853934999133,11604483491980935785,7534809606271282128,12784265629461960742,3514256937332371620,8679407863746950899,5077442691781220618,17774342645454120436,11080598354546807138,11639308476890866998,2308136407238403600,3923044527059711505,6952591497966565511,12874813811188954163]),
(packedWords [1448225262838486043,13957821120903026357,18112270298313523035,15411483908224325090,10895906641726117814,1395436307256582238,15417398182109160948,11080598354475308021,10760244434237273088,2305843377143476540,9076480933857361142,1608120484526163200,10559904084813141498,7761302066363236468,1539146832079621244,8149916041000720044]),
(packedWords [1178585579475239430,6404696305407452467,13070924272037400410,15378700661506012567,2428991749468921733,7718683111944708892,15645000400761295894,6761997659585187492,1541342018963510048,5937166544631980643,887878776217607682,6848359150734887224,15651476860346775845,3888707876657509481,2104438228200679731,4113813173607510109]),
(packedWords [1715697069790918595,6940057096487243735,13645808719570778945,6919571196278515138,6789585872255127973,1682325020753601811,5176150708383201221,6955023559960126107,14214158529283592546,8144299922408621078,6656511966136330960,13071839778703567208,10376341715398877193,4292419985014995921,11113671777152243599,223364150397861889]),
(packedWords [1153209122764691027,4275697280244850996,1890408053035246681,4762438286144082399,10499665738135082774,456924032432038263,9279487493581297175,6364160851841611904,15734932709473395800,10524793253268078813,2721793919051965936,16728182018277606750,11958351987088486727,6049905862742212374,3747030074349955666,17382907157851271468]),
(packedWords [1518576146950518031,1167854040071103303,16528940568084469089,12091990622834034627,6942700559514165223,13645803599545416538,17367672006773981627,4710773187343509579,14214154724102419816,9296954035048011439,2018665967767269843,13349926325219101286,10645694934450594317,495968828521912568,16226707850377241391,13193064111168942170]),
(packedWords [1227911496242065539,2382497802838352080,5989981371182895476,3683505939685959342,6219986281543399040,11323674271457274406,1218546890800972311,8575780001201624163,9674125375829301515,1634063557603534324,10900413802691525745,1909228580663299411,17696080095011151872,24112292455797777,5571886504993700946,5851391912133611795]),
(packedWords [1181475628127807070,816990081730030550,12610079708356348779,2773415210594472087,2733850062971303523,2908064803839193168,15398183308527468549,8148807369875726544,9664848508837173953,12982823731173822564,2355494144659773158,6784275403834961669,17816920796581058042,3163176276284025717,4623883069157689131,15469601209395971427]),
(packedWords [1303608830675134129,4712390476700782678,12033618956053295872,5912953090906432007,362312380058775415,1381907454608372255,8458918100985387316,3974747959825150741,867406750707730450,13094796881343346117,1324832749410202242,13190923139938434890,412176706445645772,7009792763872829447,13573781189879929666,14129582457049465355]),
(packedWords [1548993040593483111,8219902773924288881,5717373853589646935,3542739375442204242,9157564607372426486,1620405340830304299,16563208322443929050,3131479670762449942,5140549316189100321,3754349619132626611,13957829804519992278,12614677831524331280,12012248748876042942,6755687915264103426,13065631643894614891,2998657680802343239]),
(packedWords [1571576298583397905,9148555217149299462,13117673482409642240,75202294859010229,7530211452402010886,13114572339436195081,3605985968425341447,650575749318779440,6511406074150871580,14033319557095133887,1315815318659338117,13283516399916399711,13910048330591055967,7724257483675091653,7955015101510237546,17293834623818048012]),
(packedWords [1152969980717623671,2721703674192282356,7805392081756799339,8388273733015598181,2478214694056305225,7664531416722617615,9635548742981588924,6900285846075740342,13283708963889006122,9225623836721721349,3226539223668903781,5408652998999126352,15233779171286147079,4707696524944292167,11040710573654766389,6194443271231812198]),
(packedWords [1715146218592560828,2660183927427174,13546836223636932112,7402791928047875587,1181838660575652901,18379303036939496812,1584722152307820479,7783903578841415689,7740550710537141035,6249355633991882425,772320594497718,13258603227547818512,6243977785329582342,7765683572999454722,13216856710837614592,195180520761505464]),
(packedWords [1152927924851372294,7764206036068819793,462674495551230563,4685550934711801553,7124983145329360598,15015741156556275865,3949483429647335424,11013216859905747904,35455734061794923,13835225966162604294,7764206298061300145,462674495521868385,8144315448533964489,7016896754272468214,14438875783973830807,13170602429737844736]),
(packedWords [1576144243708134843,7923483858320687109,13361583401028997419,16626726898313843013,9139721380768382981,10623359565887360299,16626726898011844922,9067658289172316165,9470402812467136555,16626726897743401258,8995595197576249349,8317446016103531563,16626726897575620869,8932538205723295749,7308607924054965760,872411155309934269]),
(packedWords [1202579185154777088,8536271120526699888,18285893085043565,5764673592168131611,7876795890926247769,11487873410455234911,1842936450578781928,6839153007892913590,16672002063420358749,10873482432480059392,6707800889211317392,26096789811198828,8070552335377377651,7804738549753994777,8172960201871647070,679880953457006304]),
(packedWords [1650850771080545144,794522897894277127,9903261047849399901,10873378389883839347,794522897357340679,9759110598092043868,13178658441695019871,794522893062176777,2697431180823148124,10872533957471052614,794522890914627591,8029657826408707675,17789500034990932794,794522889840754695,7741392210050332251,13177251066543006506]),
(packedWords [1323899548468008706,6021506677109517861,15091093828075153768,10547271595467968512,5861154941982568418,7021026467058444648,10548397632813764608,2767180634978086752,18356342557738863,5764649678106749221,8011904016650669143,8606132597941533706,17829591564295739131,740678787942852086,18017168632104091685,15490474793562236397]),
(packedWords [1657887620265456284,5861154539558105248,17328082218197123072,378707611152324343,2767180496129454208,14733410681326338048,369137323716564720,2767180496127619168,11634652636948922368,364633586348226285,2767180496127225926,4542819791893102592,294264729122191103,2762674861523084758,17945532282942454592,15479787773472347901]),
(packedWords [1447468373304393904,7737184566352566603,14226912185855315312,4612373350635501331,8180302442736,680342610898260520,14199128649263808512,42521803783631024,30319103375948656,13047896125043930389,8076413666989178967,1104143953753538587,10884740514808058899,8067089800937959472,18409180117058928,2305903031587269573]),
(packedWords [1662483670365140746,5825129388815230567,25973853562254913,7425597780843902698,6293456494144149590,15780613499531693937,8550401056156694234,6446583283279484598,15516649754778326359,6258039577445924958,6437173775161448165,14884980981042111809,7425639630646654677,794522495490486609,5285345902857695636,8325073055397963454]),
(packedWords [1689471604580369775,8170586830217113036,1976336715033346673,2684550616791950605,8089889280734162949,14155183822448367216,15014276863284389237,7896329042193116592,1659803547408384,10645740976502797237,7296877151146023891,13770891588308850688,1178638073326031281,6419063283561674105,2386702672475701614,13554547744423550978]),
(packedWords [1689471604580369775,8170111800327106785,13218401062429115760,2708754464150115691,7889210803559951685,4715427150019528045,13070973776041972243,7972795690467029056,536106916506546283,7333110699233693696,424910054865124288,688755074145733492,36656988938793404,4292419985017442051,1802987967710875987,17696080090268532927]),
(packedWords [1554992924700903094,6820442673134632969,5076050366922424403,17805544109401813000,3923044527059732658,13296792877548010038,1259096893777887288,7836315619812383493,10751947239580960768,2815402838476232465,13571318562291253253,4571611036256610331,3794036831631234840,2375392874687663875,1802987969023677701,13101282570443784383]),
(packedWords [17929089785632,16654311452641383828,8201639237337312613,7164048736318914592,16654361129340620894,8205559006519849365,10696559288499248673,8364997436379348992])]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_P (by decide +kernel)


theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (3940606176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 5 4 fn rows (by decide) unsat

end Donor.LowerE0




namespace Donor.LowerE1
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN


def fn (x : Fin 5 → Bool) : Bool := (4007718112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)


def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]


def F : List (List ℕ) := enc2 5 4 (rowFun 5 fn) rows

def c_Kw_0 : List Nat := [
(packedWords [1152921504606846976,61572651156336,3892042687246775043,2319638582395928576,207165594938638336,774240913598720,11261679128174629,39591816069648,2305843142389144833,13842657879653351424,117121078102327296,422212465071873,6923441376860381201,72074090471293120,792809494940747520,6918936677452881921]),
(packedWords [1152921504607162444,337851355509030912,0,0,1152,1249345856864256,4741644173312,0,1178676534181892,1170935903116587008,68186095485888,0,0,0,253403070464,973312000]),
(packedWords [1186988225122533494,128674006501152,8142508607438614022,15018386212136157184,1680,7493989780052534790,5792761823933497442,436954742478734800,6630899927059814405,8094663222809854035,369384251366244352,0,0,5111808,0,0]),
(packedWords [1194298328633380864,0,0,0,0,36864,2399142030,635007547459239936,0,9620727312384,621496785352788096,2375520781108232,3458764516002107520,571957152676055008,536870912000,8521215619194]),
(packedWords [1152921504606846976,0,43776,2852818944,11012720,0,0,10878976,708669645824,45880421204500480,10551296,11529215046068469760,44754521297641629,171565431523728,10955411358102847488,41939771529887892]),
(packedWords [1152921504607678666,905223578788560896,208666624,3322695680,12848176,833223655424,54337867849138176,208957943581632,13478043026458720011,6968488367932256256,801835394486176480,0,0,0,44298,13835058055282163712]),
(packedWords [1221601398924247040,15925248,4258344109867008,4026532079,261683767410688,4170361951283726,10441595739934031872,252887689399872,16361050647023321088,15393163702272,0,16000674694428622848,219,982023370786147680,15348268440833020429,1211482528151294156]),
(packedWords [1152921504607928583,1179943102388174848,16,4611703816771862528,69256351760,1099779014671,16140918454752358400,274877906944000,4380454585106432,16973710753792,270545627119616,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,4596957184,1229781765434900480,0,76279718688587776,0,16,16140919550035099916,1202461100507922432,1142739173376,0,0,0,0]),
(packedWords [1152943156511347000,1400960332737085440,1323171918355,1238489897528127488,4833,3247869387520081920,299,1342072768701136896,1267015352320,82773777960812835,4640,1241547611921,16221140953938895129,1261007970557235553,1513209475085893649,3458764513820540928]),
(packedWords [1152921510394986840,0,1473173870080,5721030996,22216705,5914651278159380480,94294117198069760,1504568502056058880,0,22682947027272,87778394112,1400159421716,4611708214819692544,21037057,4617297926109003776,5318377788]),
(packedWords [1152921504608313344,1607785066971267072,373293078,3458788840515305472,0,6210042042777600,0,386022533764560,6122080743456768,0,0,0,0,0,1490353651712,5804916736]),
(packedWords [1152921504606846976,0,0,25426207903744,0,1580548058880,0,0,0,0,1648317561596542976,93184,102200292998025216,0,1546188318464,0]),
(packedWords [1152921504606846976,428913956231232,1662557093912,1261034215224893440,1716289374208530320,6614662346012183,5764607523034234880,0,0,0,0,0,25563646865408,0,0,0]),
(packedWords [1152950023189692830,0,0,0,0,0,1692060,1850979446849280416,104704,114841797326274560,1828461448738963457,10671613568589234176,113152947366985728,438811976794113,10160122460569075736,11529215052663521671]),
(packedWords [1275392950995189760,1941524344583494320,0,0,114353511056,0,0,0,7459086882832410,8189232972419825664,0,0,28937946136995,0,438304768,1708448]),
(packedWords [1152921504608793050,520069030871041,15500651046087163904,7851737088,2103181151072944128,8180366510653440,7786525134,2076159428247945217,14635750774186034972,7045037199676157952,2027113633296678913,13763000461244235803,16140901064495857664,1,13626698106906196251,9223402212055273908]),
(packedWords [1291125718171779072,7840,30,10376327076566269952,130728074849,16501191113449668638,3458797636608327680,31530496,2057289334784,0,0,0,134545038867693568,1,15924728282382073856,32710470926336]),
(packedWords [1295101010900943350,550989575954209,17365880163140632576,0,0,0,0,0,0,0,2233785415208214240,126238,13835058055282163712,0,0,0]),
(packedWords [1307451266820997668,2463468996171661312,0,2236961,2450555377630904320,9499781029304865,10527200902859805204,2391411544439202048,9273341748841504,12682172422244306944,34087024,9114973410164736,8640266240,2315414395372437504,535822367,16284206737137840634]),
(packedWords [1152921514220192316,2571555540274062210,3973127276043698176,0,0,0,0,0,2422361554944,38689065402368,150860726272,0,157945954222400045,611328465043458,3108224989816422434,9223372046099022374]),
(packedWords [1321284576209089106,2671285648559711456,617611264,0,0,150528,0,38469632,0,40269613367296,2634605782011740160,10273837261258788,6917529037391020032,2607584339403219984,2473901162531,17293822569105055744]),
(packedWords [1329687800500453376,2819940729045853922,7854280413663095296,173712402148647525,2756874773595301394,6917531635321822501,14004787466238689280,0,0,0,661905999921154,6423683753687646208,0,0,0,0]),
(packedWords [1152966790742016000,43122688,689082368,184366109745479680,10466,10160123559666682664,11711892305956339712,2914539243462524930,9522916946674352167,17293866422818553856,10160,11153446616070183,8070450532247928832,10080,0,10552868864]),
(packedWords [1152921504606846976,0,0,0,0,11839541207891968,0,738871813865472,0,11260256256,3012908150710861824,171049,12682182317846822912,731175232471042,10964420756380844032,45423574123156]),
(packedWords [1152921504606847663,0,42,16333711435018272768,10928,11997870882291712,191684459139956736,182536110080,0,2781862,0,42,5764607523034235556,0,11874725579980800,46316927320064]),
(packedWords [1152921504606846976,0,0,194499208907063296,0,723517440,0,0,0,0,3102980143258271744,0,193654783976931328,0,0,0]),
(packedWords [1152972094472979166,48049602,15793455390883053613,9223422008097592020,3256896571573272576,12648781765935104,202148305143070720,3224577333197286578,14555637057973307436,8270346487824400384,3184821191806364674,13763000461244415531,14988027675250000570,3139009127153871714,13054598313607692288,0]),
(packedWords [1152921504606846976,0,0,0,203205640192,0,756,3400217921065058304,47,1152921517226389504,3377699921586040514,16946661569452834862,9432507944550793958,3337167323930034176,0,208010020173778944]),
(packedWords [1372190511467634688,208625205248,812646400,0,0,0,3171077,50593792,13566883371417600,12884901888,2,18388162094181646336,12837700347,49950608,3264971014144,52089363365888]),
(packedWords [1379001023925846016,3607383301523780096,3432515837184,224108726766797593,3567720830690734403,1369094287545012529,3207168,3521814908603727872,0,0,0,199984,13835058055282163712,0,0,0]),
(packedWords [1390204909973930826,3787527286618587136,52,9223429692495758150,54867008,14689476221813044,233962756720558908,222050254851,4121782356220575795,6917529027641081856,3697455294124929840,14393918028459776,55937657393964,3653309902268989440,14217953207854386,4611686018427387904]),
(packedWords [1152921519122677760,948878591262720,0,59181897875456,13747,6500259966853578805,9223372051202794325,3837066882519662592,14974601936240640,58274116272975,3810045511583399936,0,0,0,216064,0]),
(packedWords [1152921519324054379,0,0,0,0,223744,0,0,0,873,234075717632,15326530666233856,59731791458304,0,54,2305843009213693952]),
(packedWords [1152921504606846976,1018396130672643,11168931035838676992,259238453554283415,4134304704081443136,16100776788332544,256486253757727628,4085761262493892611,9815722407217038648,4611686018431071106,4039728865751334912,3849229401600,251357169167892480,4013686071974967168,15608075290637367,3707085999905895278]),
(packedWords [1152987491397787648,4310995976509718531,13491557123682729984,3900343,4278419900747218944,0,0,0,0,15904800768,254270389008,989855802,17293887302853645228,4229911392069171843,12033622216811979834,3458828438523741087]),
(packedWords [1152921504606846976,15664,0,0,1075322371964931,15077207127506288640,274505051387461632,0,0,0,4377499098454949891,14555638157485000764,8070450532247929798,4347033569621704704,1010024960,3936256]),
(packedWords [1152921504610984945,1108307720814323,17167387528001486910,13835058055286273002,65601536,17596477763223552,68513318306788,4482174543791652867,16230410108129238589,14987979576464900096,1085482718543235,15492382718154506240,0,0,0,67498988617728]),
(packedWords [1152921504606846976,0,4466765987840,71399536328704,1141571505094656,18207912556235264,17330865160,276756955136,18124371147359232,70592120229888,274877906947,18392670078970626111,13835058072378146816,1119575902519296,17856068835082303,7202732723159434227]),
(packedWords [1452483928630755328,0,0,298926425266716672,4779484686965555760,1109664000,4326431,4746794007248502784,4523703933696,0,4729933277756915712,268097,7211670378303718420,280046485776,0,0]),
(packedWords [1152921522776571904,1189961759981568,19004196328322371,4914345423109358641,70271728,0,0,0,0,17951621120,0,4591320039424,0,4,3170534137669102402,11529215046068470825]),
(packedWords [1152921504606846976,0,68,11529215046068469760,4940448791225434112,4707284156416,4485120,4,5044031582654955520,307652149544747008,1200666697531392,1143996416,1090,4904419994206487556,4539633088723943424,305474841643843584]),
(packedWords [1152921504611389440,0,19492142137212928,0,72548352,283136,0,0,19439365579079680,18522046464,72286208,282112,0,4958463189734916096,19351404648857600,75522704932864]),
(packedWords [1482327580027188366,5247973709687965840,0,326590638290654340,5202926715612973044,9099475202369419847,10698379480344777844,5130851525092984564,7946272154049604166,10693797315195860070,5067785431861446196,7081369867809742405,15302182274804483161,5009224343127195648,0,0]),
(packedWords [1498938659087320266,5518255674137922644,14123288431433875456,83789481776320,1336232587886596,13568131817699016704,0,324617653108,13135685871488774731,1490773891416249516,5383114691912944244,11982482823168959050,1486269192003911680,4,11333806108489062729,9554185830839960723]),
(packedWords [1152921504606848244,0,0,356628795492401152,5701557128251068176,0,355871184439399660,5670031930941918868,16739445397488198656,352211116170806495,5612854027680219136,5344242696269,11878610725109589205,5567807036290236416,0,347424873050338510]),
(packedWords [1511802121287106560,0,0,0,0,325967,9581126732254019584,0,0,0,0,5455939108864,0,0,0,0]),
(packedWords [1152921504612073472,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1513860454399606784,0,0,0,20480,0,0,5761509099267162112,0,0,0,0,0,4,18230571291595767808,0]),
(packedWords [1152921504606846976,5820070534440374400,0,0,0,0,0,0,1349846608,6126021393130717184,0,0,0,0,0,1283]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
(packedWords [1152921504606846976,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
((((72057594037927936 * 18446744073709551616 + 0) * 18446744073709551616 + 0) * 18446744073709551616 + 0) * 18446744073709551616 + 0)]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 12 c_Kw

set_option maxRecDepth 100000 in
def c_P_0 : List Nat := [
(packedWords [1153028385191201318,5823154735155397482,2760935271623364934,11297086975850779920,5083657229026995253,1100704354433761296,10740598494827954176,11701773789181264677,877069581812762181,8458377244677725124,5089169033668343642,2829223851029738054,2742197377539948808,5073893508765008794,1964636089505947459,18026013819050685708]),
(packedWords [1516868676124546123,11701773500547158532,5377972011543179089,17602779173447796264,5900921274079444998,2833279044725050624,442568566829638925,1726584172421733,936755462666470562,7281476198823203907,11701773500545782148,4801511259239750225,8376873861802624536,5864880382432575494,1680216751090240768,438345892221838605]),
(packedWords [1335201576321291383,3167285269056699460,7692610419620647184,10740570767728157975,6995518265536282636,8162234650246915664,14988090357869529638,5823154749652419898,2760935271678945349,3037203852997952807,4979334466540430325,2757621506515140707,11899993431571746816,7171177860062138576,27994817033807440,14988088777187314214]),
(packedWords [1589578327097665058,5887919201049858240,56035945779037995,5843468022668051424,1197960869543219315,16657606384217799979,8411483109628240500,3176294667871661012,8339615835289316166,1525361505197946129,1194877088144187701,1426643876370477382,3831505585943179530,14269463801446225,521910386836027723,14030766326294485367]),
(packedWords [1710310132677619975,4602966062604700713,8802594937646530887,8268405861563972548,5092474169625498292,7156998697305424720,17730479391593522719,5878913101575180480,56035954370021163,8149592644308907235,8918218049132367956,364919036589687083,10718171231386280570,3176294667871661012,8339615835289316166,1525390092983350543]),
(packedWords [1469518272226394731,5986519511387275264,12921671786653883179,10729310943317808356,3113363363126579360,220804002673324440,11718814086023512075,5077015034541721141,3190260661652583467,15308657436692051061,13566084830528547860,8629359141228711776,17658913846273963295,7027047288133386252,8165852987962497579,8423186321671664867]),
(packedWords [1324352213833433693,808227044288495648,12771550289341867846,17467570814315831915,5985481073839070096,12997225914232212033,3629409896836952668,4670896096964919668,8232954436981647937,10750655312489162036,50785673361968372,7587690604534195532,14151238791738467008,5567699632257454284,8165852958356222790,6661196514607600946]),
(packedWords [1258756595561247834,3312076194775107,6868992221617696310,5885419875013628331,3887074870431353445,4035405686082114891,8361811647720813583,2270958939427512228,1824851139249569803,5266157761599341590,45713297115531010,7441912997929556307,2480167347982910044,2729850041041961124,882956285428614483,6919260005613318326]),
(packedWords [1396175410136596484,1968103939800111924,15450780307724173312,3656108797196989569,9696665615075974068,6485196401211151616,4854376836531204100,1959091242987252722,14627832327191051547,10701708801718572157,9696664515564346292,6485196401211150592,4854376913150179004,81073589414002752,228506799822714695,17416906031187339369]),
(packedWords [1528480806446633465,4679794445098893489,17736952929995240998,1203910191136231603,8814626907274639203,11130333687158373494,9473200060032770927,783628581763425973,3533976812877363467,5024710782892152281,6875117925595093872,3250214461594981915,6113474534780731392,14281674989143697,8863211992730851840,847891506097308510]),
(packedWords [1760089638356674673,1766366637586979120,12921678556164288083,4379557974382829568,3175523955283263637,4467643093238264141,5887134219952288183,5586393384052326400,228514151994189312,9468065890266493793,6026765538855039208,11985069590822857743,6132792138826290448,879624746471000962,7349982796379810117,12806906518977223621]),
(packedWords [1444600928748511849,6052842415076612944,1016458973748923499,11726840804453400576,42007942102077632,13258725229044456070,10483254044451947367,8534997854027123443,12973484645607863671,58919336144888537,7899379082794834816,295853106039936539,6113385207833515247,6643156331055504769,6808813797816717621,17401212632147825026]),
(packedWords [1565294740262769989,9202063543056119,8795115998943425363,100677059396195,6070854544291269363,8031889342893962507,3832563307471652290,2744173215779731760,12625550674601928459,4662161298729701556,6647980814871169811,10091145575140477814,8120846876145616313,812268775557628068,1678580513120721235,3202432000783500298]),
(packedWords [1322533496482132343,9202034216296938948,1395132137203826524,86549449070592298,8936241565876452323,16432321051144540416,8383762642753971512,3932868478296401589,3550777366864530529,1518382904963593493,7058575903783085253,3053868353507891042,2673840227260302017,6601085417016393760,12771224133345710096,6298015182573731840]),
(packedWords [1373187103734010971,3312075930213173,5116161431012750597,122447050972653305,3517313507999952949,5409198322436515133,10921577094756442287,3959149268327420912,672136483611764224,7090165916223584231,4769984168938247463,15078177306195641620,561049389076066909,6058963363151953714,7589695752312721701,15280473584655774731]),
(packedWords [1158107283084490032,198305984554609,12754358294076941640,7161647355400831839,5202617742569552963,7357638562510234624,9225953704707363681,5189095958347710707,7585662664580490832,13958718547510178573,41306931726412720,1008934242137345674,7293639607336307652,5820139574701588480,229912318807832580,17778804847450361861]),
(packedWords [2000842498480312328,3883053089662325664,372643251275238411,9757672872204497070,9202176953293048,7572679659353060179,100677059335618,6656997257545149526,14483720842281045248,895002551874843,996728237528004999,8158481832760165926,8072258502103435383,798628072360195952,12770299142696563213,11893774022337226428]),
(packedWords [1522043248042976539,7058575898682352037,1684774066784114017,3824507251698234641,14732695254645014539,14130908877369457664,5962292845507297464,8602889546472851089,8863097004912654684,10549459902826685285,789624530527398885,1444693459444657720,5144860031656665265,6109262744415442848,523984031524585563,10427060285794443879]),
(packedWords [1323869322108744285,6058299535929055093,16363466235782221589,7335542620071171527,1465293943565652917,13840465161722640914,6176706683189786619,4834586996596556087,15222351257683872831,17855435206228408263,4555325322832133767,13708473189582047821,1154968328872507067,55947558103024262,14988947900313267027,1606750040927389231]),
(packedWords [1728048622488006919,4459807343909611108,7432721011279422760,73534318740305484,5954050425422303510,1752287283878628506,11057540128809750528,14337633016042032,17244688493139176823,1408512878122300751,9791275523161732661,5635715405062633728,10757734328766469440,4697920994874835186,6647544339368139413,3836264605263738180]),
(packedWords [1327245862406141487,5905942396613644592,25932012449739787,1536895723001251084,1279791954237805858,13479751667631174929,9419083262771214268,4468803554221828098,14074019381177745452,681335062063821417,5099457234222349251,16168192115623946768,12880107066928579817,6490098468831833044,16729664145759462955,8423186321671664867]),
(packedWords [1541095221545529875,5044031748050883047,13581703945240975915,17678409763769771025,5427980266826976052,813793022904893451,4785449903694708742,4697879098518946066,2532765571570860581,17348218648073908754,2742917735369118547,13220443934122286455,8330693473413280638,10516905097408830418,8473227923960271511,12969906861248132114]),
(packedWords [1792772438656018633,3654887916480841856,6341086276373393929,3972746785327613718,465859800467898448,6571193924532178181,16167155143337706433,5048535532256777925,7230112986533552672,9370338288970592257,401716493292209651,1545245354287455089,1176319524448834823,2374807818055196852,18239742302001175126,16230505494980481316]),
(packedWords [1179416253161283759,4111981312111480135,7497297881112510556,6177262218553700995,5868533665506032755,17537444753493376407,5839855487568023568,1977096846397283120,936750621322034005,10377449472251367486,1977134229256498226,14946834694142092908,1354457609713829150,5972259205997221248,665356135266636859,17422803605718266301]),
(packedWords [1445164016207995581,1177069025712231904,443060352927725350,3522701049496760511,8756072416343062419,11490568855019026699,604548240938325,2789189468432629769,5070021749872045648,17706567851366368605,41584756843814248,15290979474743515136,1178592849399714745,5261250313653143783,2452298358639018310,1153134419546445172]),
(packedWords [1711388221112100315,3046803998884177721,10178490712438959422,1719836242785956711,1793388233996767797,3327993532221256749,15352256778906080988,272132440213357126,13547148089155196947,15548747282372938102,4563589071838920773,16873590995611183955,1472205619914159665,5910430601202127478,2472957894554812416,6612410725799340358]),
(packedWords [1339640717501358391,10940370044469738595,17298396550639399184,8359102714797154634,1996319854391364197,4050588033885417243,5778148628044485353,5108545848675557765,1589934557514508800,1497516657661284,4659288912174137604,1459485950830708261,17347063742847157115,2771087225488680500,16079562463922936843,4998252120925205477]),
(packedWords [1347506714986887100,4468803559859104068,7144948066329130024,7116620854075680271,5842415920173062085,14063546515827197739,8164510664932192569,3148357175256361809,3782183679376487548,7201304410568402203,7036055700448346117,7794537710258315288,12927020366444725093,5198107556129622019,6865727482954364416,4733659106843866571]),
(packedWords [1153784019438441655,4661874605669040434,5919617985623174923,3832641233115747602,7207210079011410069,1008810807261466257,16433143286624724419,1200138202611328624,13701626673357880102,6115930302493103326,2726045733272748034,7512184568173366848,16432609886163313284,5099457237176953824,516807003070339371,13035435564963943652]),
(packedWords [1466484679195505072,6099392498544940212,7804336549028610324,15183690785973240507,5652784228618030658,12920325739952496937,4142512736411121185,5882948316819375652,7225573051187186192,13070572441071301221,932912581224631863,10969950038102866233,17464209154738163888,9206580859578165,16873586768929713470,1845423242915827972]),
(packedWords [1433066838652523120,5076242077821322802,7881145259886015354,4689755352853685605,5832936789376116372,13194337835111706688,13018851905005221038,4689565806591216452,12774149401030758242,2673838028003251470,7261256570658539285,3386711408668312427,14224149389143720377,369777876909240529,12922085886593820997,13046131828108661179]),
(packedWords [1203669544373122586,5868482032506262182,1103685847757910354,17293894391273895271,18494899346801201,13187139711611096622,12016779549364626710,938853439397443829,14783547101621616425,11057788738893845869,1415375267626352754,13929337566610505038,9420209300217684661,5639266831946563703,14357248056103077186,17609403544646689031]),
(packedWords [1154939610504877288,3149396213806541652,16441293016298419984,11530077424751506398,5094247681311000178,7297610836828382022,1324791195386733197,10854356109626137667,10762340279412397431,3519974810267722509,5878001603851332629,5795992319764210795,12685543937278709782,1977103443467442992,1399429151570811530,7293639607348647024]),
(packedWords [1396263998193697639,1712323435799189411,6996228119323806731,9756546552782305643,4458851703966094917,14644078127124651566,7160520645535786683,54053429166943044,7290013223915645227,8143989118706878889,3145191759234208085,5346028558752115013,13001420665915511049,5829430685433117762,7425116393509840936,13073690183789875902]),
(packedWords [1395913191019615933,86247115663821508,957811032915710282,17587483451994092643,3117728078821272420,7578275065393081131,9919507646077843364,1248986045442424832,240502815388120139,1154968351371658089,5024826718041624822,1536080456177815889,2625127151867983436,5953758987939158837,7638249446828107031,17537887624754529118]),
(packedWords [1430871726569595662,18014399405424788,16936706350664407434,7293639607348647024,3185469222685053077,1036132557514945479,1526549596677866517,2770194629775480449,3190453891781101356,1508472181253461224,3149396213806541652,16441293016291076880,11530077560924193395,6603792528418571957,7608570399318836086,13890879310567707771]),
(packedWords [1152993326779823468,2861309768443383442,13691069041785091918,5962007805103600313,5648276230407147063,14141004905245116222,4137725285345248698,6207580110163225671,7929898222860178476,17537377397119633090,127997452533451636,813678244062826314,16433998927407809633,3113222279902079828,7434146012768306498,17612218638011180535]),
(packedWords [1433007110997066355,1203978820170964147,11768172751951553926,13072069428386337920,3887872483385240528,1524069038697000000,15324976526651364527,4698574126799144530,13062253896428336912,6066144956506608314,6878082374049289379,1008876685278668544,10730682926795617369,9972438756950260820,8097776772320661062,16515763152301114666]),
(packedWords [1689145386512433331,5982027508725862982,1752287285621077029,17367383195570074493,798108397184834450,7752651984556252683,3832641233115755795,6986509088785273232,13003775619160698139,9224528127900472683,1960589877345517632,58716507663115,4949737965168079962,13570595577530351620,1524034640638338888,8070657515447883117]),
(packedWords [1532391508519818563,2726156783402296949,7937230618685157120,294242049431717324,6782619325157693969,8522715850587768730,9420171498097697753,6639305841335041972,3542979507437770795,8149592902912946459,8918218167597090533,3702228348752439905,9589852495714865419,3152714726648187667,14486658927000988764,2487562887092454385]),
(packedWords [1837232912096344437,2902993451290798309,13269475640543120662,11923021720288753005,1415670790412637257,7662070388634184524,10694162921720411237,5504633824004885362,7446393876848822591,8632063169507915731,4658946611037819668,7949764593990383698,5054254593237693980,5874411701127369068,8165852958262627115,17686480584220889699]),
(packedWords [1606750040306562577,5847378007022387537,817215807085964124,15083219606053803247,6643156189542644675,16175931451212298109,1443261242870564132,7072088896050782597,1612558119962154256,12880672341749002444,2742952921889711664,16367718083235909495,14100620090541577123,812181056712957138,11194913540826891868,17482512450620838571]),
(packedWords [1710619572121752796,2744062329189574196,16079527275268454182,8461743309541807407,1149267818332452,1026997415756087942,13071979530862073146,3888076526860501140,17100450528472669264,16222621928876916743,3176572844330134449,1957818004606621995,5843468006360855601,8936241704435219395,16141028992418658358,10690345211339224335]),
(packedWords [1526811670672290429,10895311803479718977,3499791756313310049,8436649494481752765,798567975019092816,3826670055646568987,3467891434926662363,7801031700564824437,1824540281013631271,6444438129741395904,1335625291089728310,1391946537488155947,15037889783419844884,2284935961857757641,7727548513759137617,1152993320841760945]),
(packedWords [1594927060643579418,5869905902106067281,363352022808891783,7125317369104994347,3312079952674897,13211280202783530859,11727492532773323194,5869610885994862480,144117083612907333,10501063509653865751,5878641173560055744,295959157374196790,8187573879202091073,1959135571847645394,18117439230638750235,12995699725269255444]),
(packedWords [1163084290651288958,3905049803773195793,9375139926910357612,3661293261972828873,19558231305945237,9030092711689287760,15068336085007007746,816688927675728114,5782958467682800960,15137603310339777108,10511991220724519329,4778742780017078353,7005098206819685467,13570595256729107587,17617136130011169918,16440684237765739815]),
(packedWords [1300450287642763877,5814819266861289586,7587294453827355975,173202641140259953,5976276986104260066,6926841349963536690,17320616942109157137,373798793858995744,6494319859580557618,10401962701722425108,441924510877168066,506004447800988486,212916248135014,2351455290812035365,9223516515677201688,15597141795350746823]),
(packedWords [1526720298431044548,5869667305496796645,1459536488910128640,1178028373187843867,510895797010169938,529192830204910405,13835064386334548492,2352408796156724645,9583677982358133554,6944323400781829912,483874199480305093,8599101676256068696,1298725887670325769,416321659727594994,1388797538339220822,17682353030401425934]),
(packedWords [1551772110912217951,5171092545234606227,7284752060462923964,4614086465806696450,798190513219598496,18047912513142861824,415278672885732743,18494904983421505,13187139711611104304,8558578404862808066,5874260321381,3540978400412384060,2970471370401071280,9199857117105527,8146132147842955606,14990609392981090483]),
(packedWords [1518072499617662885,798759214417069700,1669640341346935083,15341530410069808170,11084115799031832243,15086130358345946514,8226204409086300988,396317891203761652,15813317691650905714,3495769199928250635,6639304718416679028,979570986808750455,16208461468604150898,1194877098882713317,3702650611066626315,1447722993525154313]),
(packedWords [1713125981855691457,5553232290828731907,13926849801173055260,6033447409212490435,5833921090218512822,1896426764916296016,17061694517911171072,8813739480337892964,7498603431877281797,16166000464868840557,2901090019159384482,13912660173221601111,1349758767969755829,5639266831945908023,13564283951605445672,7116620854075680271]),
(packedWords [1152951900481623359,42094928713495509,2239596832925142848,659278276588041761,5882948316819388288,12772613546488956219,17711347561020850181,4314458479028419473,17158838233385257844,2550602008741659439,10133996746421917409,4476842411163677483,16142996334917153102,3112334975844101009,3831245193244663934,16440809370901316596]),
(packedWords [1470188352524818806,2942473681578888545,522656709847928891,1692807004177166867,5045088514448508705,13494371531022386501,8072470488504095675,2050190185562264374,5139335220404043858,8513019107058234906,5869905902123438304,10714402608452748,10522666715686952964,1959106638221417328,5412007480333967212,8277456492822287066]),
(packedWords [1155490996878880905,2337517996036602705,15524544822909289559,9381375578006004654,10557467031583740497,6292620977077656924,14022610555350647101,5864029209825738068,828350248777943191,16430676271739732980,8963271635981504693,6497504088295473527,10440038487879569645,8809343886490491939,10121559570592739935,275979484707295879]),
(packedWords [1553742435813208933,1775371634596785544,8155174517417706285,6008162213612201669,144123183483143600,52993262071318555,3859382241415168434,18963385520554723,7429412597734160131,10620359154197448827,3348088972204126408,9308719235455283501,487282594062778809,6255510159554991557,8440494637588007768,13982551295555912638]),
(packedWords [1520296742303313924,1907662450852128,228946566101628184,15596837010109995973,5129893815624471281,671289345188434257,2744751901947712788,5868199343920644161,13062657421515799365,11653440962163392520,1955037460128935158,13979665841747244032,4612580341067556979,1774426248563082657,13355092313235259580,4978537248537117541]),
(packedWords [1274865529001861907,4275191965468015636,6989599927586612027,16166550976759616015,392390434305541458,649998319144603697,3484097331940444351,1964151396085734432,6721044183513039041,11895221302939006307,4320522145801124416,12770063074843917070,8605829644921032883,5980780698234019026,7014690684323230736,8350373622341951779]),
(packedWords [1503962534182806390,2771087227104591877,13269295998880190529,2599715347166662745,3530922547016975863,1226439253335195141,16287081365592118205,5288276311074752835,13207144235949867334,1153134399126757903,6444661219293084593,12865626432257428795,8398152639441866837,4329191794640815589,7150555515376211456,10645695003170120633]),
(packedWords [1309018354313909087,6287942442462545376,73661899817196037,10599005482460094626,8228224339906883856,6270651563920091836,6077326715092243726,7067584204965693157,3678092000952890459,9587732134648762634,2374974805288885171,13626665121556445467,9491084923684396059,5092380705695411280,22768362720696832,7087833699626910307]),
(packedWords [1352013331528033843,5914967189665829270,1680218776952770897,2742499827253273623,428424230912396021,7146087839814387766,5882604987639787926,3905068611996745731,7532227029179075442,6000573717402837551,8620915060898070532,1658998192767919964,15392177837020553477,4762974598496332485,14571930833468304896,2355724799103510822]),
(packedWords [1181673530674327908,5985672388079800785,5138977917766805622,10626291424537973410,3148398067662859153,5069947609321385515,5847461988181684513,3166346639918726676,1772364444883751319,12969941226808095726,8958765200935655123,16391963422810692918,10690345210916934890,2780222427336888528,6444953528143524707,9593901017714832689]),
(packedWords [1558265274096236476,4470221918880878868,7949750545332925456,13087226071571261844,4766938230243661445,3976723084300811310,13051454774703057279,3001030512109551714,7282112115683516684,8241319138303891319,4158915068675446521,3757050079003352097,1808230778392282498,3816081825678897797,7363948363650642185,1666622232400946965]),
(packedWords [1837232980849391989,2906454784700004725,14067175651001468431,5150726642494977905,934328746524493201,13494371531021728086,14990599334335533763,5833408721021194678,2040559643972216657,15429140553472759315,5851883805958820076,14362190319014928161,1202197502885500265,3896064709127931554,14017457076561954816,245536704974360579]),
(packedWords [1363584165282332672,15094446479462656,7372639294306946642,1192171815774012192,8152391028625273427,5068521294353475926,5846894635436695888,3161534823191564992,10480724397138262931,6031830160300028251,3139367567650335569,2750346017340917372,11815924471531688977,9030856883056770131,17112574564744028688,6918421920489715103]),
(packedWords [1326921646616933649,5108545427510674980,7225573051176610320,13088305434901041851,1563515517857632994,13047599634639401746,1727767108105869261,4600362418080661095,13780488219457143117,1352013331913942575,5905942396613906774,1391953207837657424,17061694517911171072,1172519863517647013,11673402488435881218,11651659485700851407]),
(packedWords [1432989606147568218,4670896098038792466,6719707500824911962,1400185042572191140,41916391144395106,96338231472185414,16515651001621939223,428423653273654837,1013439267770314838,6267094026407641093,3521822904098902915,7585662664580270164,11935665405304111805,5657290027537092162,13786964004953045326,7112114237836495211]),
(packedWords [1517258929403458841,7022542701200630037,1324327744999601100,8434116206520564676,1200675540635310725,4614875573904520769,1492170271283532979,4662547392742278933,3386709938098433089,7324823811743711931,5652779830035304162,13208585712961762126,3657856314077738080,5054274935311582882,13839761380800096342,2718809890185931117]),
(packedWords [1277451872298357263,392390434305541458,649998319144140833,2454586134766449687,6509216800487572868,7865296012289860657,14032091050399892159,1681266915745543911,5623629560974149966,12401583663736494013,4456713420165812759,13780490070893510974,7113174923110961849,1470369477361866167,15943050519501669888,3657856341127635209]),
(packedWords [1154652777287676121,2724910919670834768,14926671676924021879,2562960520040424069,10899820901722527587,17665005811654800225,11896084164950098181,5873362464232200405,4474050355785963027,8641917954637645766,4539914298235239889,814825785353636908,485081054962677274,5869905902123438310,1103680976331999531,15396493835324407808]),
(packedWords [1522324516827690265,7022542700663693861,1973004441300829526,15185922377798530488,411249628689292000,738927052531573568,12825760746633777659,4679891202127926131,13443899773869587089,6013313090543353858,6648030581797248674,12725417907880014347,3832641233115940135,7036055281620833845,13281350305904441948,9640620897036092845]),
(packedWords [1570394480931579329,2870406114662236489,9025224078206268222,14514325446316132302,1497389789673165607,13696085850916746292,392432903078966628,3578356324084227432,14852089569665925147,14208346123184014620,3334098784313683253,1021303100081271871,1570676177989818045,87471654909117014,14628473123473120515,15162303917688305201]),
(packedWords [1713689231416776398,235897269976453942,1103687685974139473,12682343542599762181,6256273096527716449,12933165706824083223,14079685869272803432,3162478323867844608,523987012008763207,11530107603545399739,5017010793446854864,602057409414877990,5816159434428510388,2724875098569844340,16966858004811328778,17702566109395137188]),
(packedWords [1351198316198343770,13570592523453807605,7878895194155102810,10525280283579731968,41115507719363344,7093542281239594326,8154084542917963898,8940741964178223555,3717407536948828812,12812278894506939119,5878005657007771841,13009741619428065541,10597070607626936606,10859265044116369685,12187079656812603991,7012242076022006078]),
(packedWords [1277691523341148867,5835758366872195894,1752294122108364881,16582906620499030016,42048647614832899,13772220993448131158,15109606715904705296,8148604941884268820,11242625549844373697,13000410345167127487,6210562867518986322,795045927481117959,10890887210189647960,5085558038551312,6571068916287804230,872368643384235276]),
(packedWords [1517538205115616282,3154104205254228949,13114536022074526527,4016104723585409289,5829363608615145824,24265590537633627,5765763729406521402,7949702634828747617,16884665555237580942,9466159061825995039,6395508771469798368,516810945850330667,3547728971526025526,3139348875416206948,2341137394692260988,9508361481958970795]),
(packedWords [1590704386153207327,5878938392590504176,12320722527519787,16552791148274783735,1690494823708497045,13840465161722640914,6059129788798269435,4834574897672634359,14141012285044801086,5023785194554720522,14284856964365778,13479751667631175441,10571374953369794124,5955499586312163734,1680218776952770897,3226636448049455811]),
(packedWords [1358487718040732461,3158618849148582996,7943188698060927803,10498237840762827184,4274390536696328469,12194644301106666752,2628040475927056,2387484085768057511,4204696761534514987,12779856270541418798,3121317983694192084,1260115081422957948,1433969818764075011,3176393506870557653,13141773167219782604,8434134434535511314]),
(packedWords [1152987496989849020,5017496358727534384,161341984936843,17417203317565293662,415559052381155600,6485183854812707401,14104711710304654269,2252849981301530403,13195287101848969014,15136329044771668491,788702827089693400,18245990083372360027,8341025071397457920,410113627601510693,13356395286093694299,4734692858257340101]),
(packedWords [1203396811735328311,5923980986796954134,3553909856257054545,6201264341086479714,6248053078420641637,9464408656724428636,52396700910097630,8530791861632260996,882956285430206987,6178657566181753355,788702827089693392,9326126898302555,16548794659829187090,5820640129429617649,12987204518183809595,10498237565851357615]),
(packedWords [1312307613001588736,10561556379209929794,5590025183760106131,7079257576940000635,4712356609742822930,12201150122617382483,1252385193228866210,5967652440491371505,3625768443146562457,12981794375041168411,11021462217376176340,1628249256807895447,3742065040301667294,42145382156285588,6610251207160443747,9593835665865450779]),
(packedWords [2001083907550877237,5919444398301401910,1752294027609643601,8070498726278355257,10644571127713704645,16374078430698246416,7486977666939103379,6474061004394206450,7349988735999697680,9394808037481353821,1108559574618548647,10897804616334281531,15531010243239302605,4202049767937234256,13068307106738778427,8364631001760232463]),
(packedWords [1288466969662403033,13957883542344700084,3566746950909142016,10789424403191346481,807604789234065957,1973004441578966628,14207167976027866466,6248020285769732291,13644822182630613331,3559059014677304343,9093922668854155490,12004629200551181661,14105095790747452295,19558462895520899,17605135334256149504,10789306810280731632]),
(packedWords [1326606075370017381,5621164471341764050,6723249107835707725,16191566700718330031,4203007591843045604,1234958331196738851,6055972921059506460,2385001405996344361,3757044522256985385,10794048185867502880,1510326728608596055,15006074722021606400,3532893611693065608,3865643419061990693,9382376223861698078,14475728606814165216]),
(packedWords [1323862381374063635,2370038136597979316,801819315511521618,17294035470821762413,1199007908964438485,14141049345944912896,3874002781048006512,952909510600032357,13284478051364902231,7089032923081196555,2351546743315570866,7155643737363866958,293614573331768430,5994582822068637970,7733542578756611344,11580322356813115398]),
(packedWords [1326677474805670935,2383546736273349697,671289474051084113,1472205604210806784,13952727060170102481,737382469721245440,3532300199500048767,3002047341110573733,13274192200625252107,6992208845817886223,5842415920173027488,13053179695957546062,1152933953156175103,2738195451598939796,12981191269070021184,16556118801123783903]),
(packedWords [1606750014225360235,6391378975720220245,14500518424111299620,10426179913397204449,3068597496145848242,13768394198245542721,2986800143044368262,1101004834103055108,7949757378469441361,17732731461846541675,6390805947899927680,220768882727837337,5957302031434527690,6594244541480793712,13197306153210856998,8486230807015707901]),
(packedWords [1252354052132299713,9084911917687835392,187148587132877834,17548942000962797903,5873042854993285473,3998356461490271383,4895831038599643139,1186074259264061716,12268074392731560000,13017506018269532367,1203641424654128293,11817610055771255649,8436727427172095266,4725738785669712693,3486389861070739297,9589870688916149551]),
(packedWords [1448608854913262205,11025559112835816451,9754202787595664907,563248387257226,5909091397566028834,9606566371106489468,9508391031356023792,13570598023523426677,1541169103672516934,16515556581570651419,7036055700448346114,13641615152628861816,15644678641203480517,4523043767769507797,3681206437305377601,12185651085434320177]),
(packedWords [1721291740599650245,4528773214272618545,386369606326163023,16688388205993523082,1123490931751390224,523985165171779909,12757364139716199754,6503208151519938354,7590067581264205905,7236813119863064117,5919475187876057430,1391947675915930706,11529427947787563709,1973060768734914037,14652379014791246614,4985790553825134563]),
(packedWords [1350819482653854075,4605338807976672983,8506709902880715603,319284116045587999,5878912001580777893,7735267385278531420,14157406139940798468,3905086087747876465,10031224502431713415,2510253583457006991,6044235669733605092,3133489334356979863,5946263009383691146,9007245962641493,8866201724691506259,1252371580531233397]),
(packedWords [1519986683043927318,1402818783449988937,8376439972160406528,3532894445115606934,1191052628917816545,13494371531021683523,1727718993417617417,6610093787737837990,5139335323492576851,3509239820462437914,5869905902123438310,5499634020082084651,15111295860199866979,6688914218655323202,5551552527497275230,10569768635050939003]),
(packedWords [1519228292083832084,7139648273130938645,1300191399347821409,11896084164950098621,811313763738541284,8878283750222332981,17407568216002539944,1968157933391197777,11927698845146998410,1372594251468739334,5904582312463586257,7961506524257594750,15287072847178638002,11070603646447083267,15302813500527608320,5006888926843109711]),
(packedWords [1203628600651514289,82495339610707109,1374360050138004780,4018687270394529731,4510319023259324985,8225782371710496807,9911343367575180736,4068380188683941909,15725331213687238656,2307065415866888367,4113229109067524293,1734964572260388928,5293488058274891718,4539638713817974187,14215391686020264717,5149881599408432663]),
(packedWords [1350819482519599475,4532808423664651383,10236717907577171539,3906681594040111104,13953677049143240209,530580339873259019,1403254681015923315,10940372241613000800,220770727448685201,13984030219967103200,8539031673423101857,8382506930246368188,6085249944326452528,5108545848675557653,1301704181362797056,872045441408816501]),
(packedWords [1548214362791084367,5873042808800516068,395476759593874556,7201273671280784848,8710245867403572960,14347259336839147903,11634016807802672571,13570598325504401941,1900929252450444043,3832671194404988183,7027047054057563333,3026432256856394539,15111295859696550497,6706919309471976160,162522829681821278,1344683833573511805]),
(packedWords [1442367258649977840,42145730264923267,17635063095419542113,8436759931314955571,7036055700448371237,1945558050255517844,15644821694668543442,2496144671305579012,7865912555241831744,562409702876407500,207640572984624177,12923350586362238227,197901601285236677,4523836421700724697,10532395331371786300,4661225754707247108]),
(packedWords [1812435335871840692,19917846170786033,13494367783504316443,7041467558957614356,6720100018128066516,33637245359573574,16515652101267784381,2772289996649878005,15204963437991015684,15478078491497920243,3509745658134598405,4978491684167337278,14408496084700199282,2871504543626705413,13850950328659327813,11530437450133731280]),
(packedWords [1152969687279104175,5865330864853090376,8227339517195041605,11529422029268410808,5854682930166062434,9033098824900668534,16197895629216761300,1950109683581080053,15207213391150436864,5006967051308335421,5864029199890939011,17617065727969489664,10789295282519635221,807604906270351781,1684774065149230363,7041390397227325725]),
(packedWords [1468580643724809355,4284203909118763317,13427098724560038742,14063740670298334044,8322827318723179648,12321976506366833023,11634016807802672571,13570598325504401829,1660479369557385827,3828448313734108430,4725739214630495925,3559186389708856123,16288207188729254326,1983004806687841331,9986525407376101500,8158067200228427030]),
(packedWords [1274621383294152706,191315560454064,12770085605686456598,1567577941436729315,4735501204798521063,14213027297731085661,6423860028207339852,2707813467965180692,1390209382292393802,16432872889927778918,27691600085605618,7159828814631167324,10550057407220577682,3910659618219635624,17158354834312187421,2574370771532784577]),
(packedWords [1580247908316529774,5996055075015905665,363373040912000791,14079685869272802145,1698806038985193096,7592400503950113846,5871346125339234681,3887020472511889472,55784390383723,13090305593570981112,3932868549149327476,6413290502926660352,25650522839102818,4288198004798413907,10490963767195654524,10465610800267292708]),
(packedWords [1447145397662278241,1040996775405882610,7137328407339339554,12973500208869630993,2401558937611156039,8230635564750678074,6422195917393801833,6148567236286173938,7733542578858345820,15381212496728813743,6759906409882390707,17544969933419526699,16553298420015600910,7022542702542979072,6581647385938691165,13911190180945331628]),
(packedWords [1216014028777074929,2742911253749318002,6431477097492010816,17462276081095078852,8643447234304053875,11571106255050462529,10750874154286101809,3406427508661253,15014444736239225355,1576063204756182037,2488090609045682688,12682172488240640851,36299959158211,6653449727817091909,14608627292304452242,8331168241430266085]),
(packedWords [1605342597307577895,5896926400304599234,14074019419838103634,8512456088251101184,410408365397516469,16310014784877961053,16265119085209027003,5017010126687445170,13572782498770086487,5815374883006280993,6049764473300910817,12708391570569692247,13835147756065395988,13565323781930352773,16141081475856731466,15160805618095219293]),
(packedWords [1346678279463727438,6648030117089795106,9588361463663244843,10463316937040053290,10944879028913608547,17689158522937536892,7201273696398071257,6459122119998199715,5284625807965365819,10704306677483271308,4275195278772630400,11489386940077214065,11561427989782336609,13957883542344712597,3658916514518872331,3832641233115813146]),
(packedWords [1444285162801161233,2401558937571188151,10969914896703517241,1688912159439477024,4118856563038224416,12780641570470329664,173763896238457013,6662358990543008680,14996222384302963200,10645697624007189985,3068588699269801944,15146830004489917249,15673442293426079094,1515448180192581239,15282270186756139852,10573889467981829610]),
(packedWords [1527589185040815373,1284957859383296439,16231403778875655680,3533987566486482953,6606788648731624875,14215318028521183825,8517804594264413711,5841460434738565456,10821067482445905,4660962018182706486,13566497191887533811,9624687258034506323,16216426522138992848,4707582288886900240,16655948406494121766,3516790075172123179]),
(packedWords [1252892886981882172,3148357175256361809,3782482828152013948,9508361481957164516,1185600746333547573,1108788350760065889,11896084164954744115,100442466377170,13573375896331759915,16553280184810288570,7261256224913358848,6582592523556947038,4795309217237394422,8588603618431422866,15811135691714199579,1126267044443535]),
(packedWords [1262726457378411216,3915196098237242229,9102006562208459291,12995847652900246619,5882055691416895557,8958224049704797265,7005204514068272571,5873042994066930772,8301842334320009313,11896084164956529947,7045063580416020568,10110939497916625447,15547572729010480404,906938013038039856,12333243589355382,17718850276767965889]),
(packedWords [1809482543293101546,23091184374188450,939424981198178057,5914147753478758400,13566302346450706663,3845669496764340022,5874813510206554833,3887865887120911408,1888860212295990354,94431573403853111,8963271568700166529,4430561220580635446,1269512006613943783,7036055700448371237,1945558050070367259,1578512233632600931]),
(packedWords [1522239728634578198,1402807782835051445,1734967536523134279,3754123214734946923,5986531108351725990,1896426764916630097,13122453051146384935,5896926400090221521,361894563022236416,5911343199725081099,482456147074287346,1083682779683043637,14351059518374442777,3631461663787131701,7719471110278617926,11529422030664454581]),
(packedWords [1407416737061073798,10507891185102460723,17040566765840885597,1341958563278176599,5927566610078916114,12220856365123462739,4827698410412618391,10940369931145466338,16683481006849656885,17616985804127303038,5823926637962102421,15731532280312887323,10767292745534289297,1951721217006202354,18029617529440280712,15202804977929045372]),
(packedWords [1203587147987181743,4116968780790713026,7298771916879454538,170936576495433154,2907482848741304521,8520617751130303315,2049510515206731290,5869905902106054736,12700350974412458786,7210583116176475157,6315198272726977010,6773521991372077369,17953382221495677971,2630774048808713289,4412497938880212283,2479606882248728757]),
(packedWords [1487756408406155909,10899820903870928868,378502395003792678,13056229117803304239,5108545848944058757,1585268190005694302,16142631630654526684,8589373889388350195,10026865117552225574,6100167702807450785,10516489366300628803,17391849032600778048,13108895175022425392,14345424169598149029,1684774065149117707,291993813603778763]),
(packedWords [1527675496591230244,770827718711833,10330976096628331814,8141142605441650900,816154451723101744,14854543706939440247,11791680719010857866,6639015685423979586,10130675792267614871,16430581375188788531,7072088896050782597,1585268191395131402,17721383481261216351,5607647074669639936,12970402863796873547,4784875465326891619]),
(packedWords [1848801262965801997,6833103434827911956,7949757468671096914,4611704302192955568,816823891390959970,7282411166739095885,16311278945271920529,4369163836941884496,12970402864411447134,16432894880161644721,6824414781309534581,15864581746178128407,4992902367975029701,5131256023856988693,17738458097471613779,1203396811533980782]),
(packedWords [1566192828649903549,5823926176518525441,5727738717676844924,7201256447258231101,8972283626098662324,6523065874743843617,3774229468365476979,807604789234065941,1900982037566002786,2673838302920230186,770827718711829,3485539847396988454,5838114225568224478,2726046092417005843,14566389169941497182,2498540411180507834]),
(packedWords [1300236417805939647,2117273502788421714,506699837065339699,17687146262421315765,6851605787106426887,14849675420394617369,6008928367058338228,18968057639689859,7429254250881987331,17343747786716198623,3432228173558530839,18020948619590746664,6445846329391892854,4563778276719214673,13211279932084701759,9250166402448439487]),
(packedWords [1813326421211863424,4648962019022885316,1824844159901901393,13121890016166088704,3157310335760670850,1018097234110444544,9468002324813809804,3443138455681583075,7009803751205035780,490614541190017028,6324496526140784709,1590746786736114011,13049201737804499909,5131317762611237222,2472951185184720211,1276030729278493941]),
(packedWords [1548202537490646020,5864029197205242005,13497711659288097899,13090305728332600794,3932868572772090292,7691115118008086849,6920415612584222726,2724911382722061904,14926671676934804747,6021354555839062948,2733909785346457874,2035963607769029522,257369569609868277,4679850871065238722,11139622914537690001,16396300171712349169]),
(packedWords [1362177065365882336,1987615017585901284,2962090365308550763,13090305728332600794,3932868780757253283,17870359721660206973,289445754043130864,42145730264923267,17635063095412201313,9589960368044754200,7207209659675775057,12993419240375715592,2453711685764248949,2497570749550637397,7147556478143152454,1662210708083564548]),
(packedWords [1519423329432174601,6608214501739740998,13500280658696104285,11775019331866725403,5092380713309514345,10330982440343534912,562409702879613365,6860442792554484514,7733547449200288081,11968968527346492962,5886204901163599285,11604357826792874778,8315080132877960039,1767832387249515795,7009772474125959937,12804296972710373499]),
(packedWords [1422364938063311318,2382553155045704021,7966044483403071270,6919313903795475797,2742946322671995731,10387078441205812773,17351314735362011691,4697849526614769842,1979230488021406071,255176735385093029,10521414078881437507,17391849032600778076,14022687395364074261,6211329802918181908,7021417196896304640,5006967051311186948]),
(packedWords [1448280205521252971,5986531108351725990,1896426764916630097,13124705126190325760,3157310335843655568,443064300448254502,10447578669563040319,4697887893001676368,18025293783995068225,10750655278011877258,811323310696572354,7086543721681958239,1203396784904249605,6489878425408833895,3834060853687453476,2453157922412788025]),
(packedWords [1315122362944295839,10552954792131335059,13766103245499236106,17723455305680409600,8998555246073813845,17533364312797783704,17721682899813507444,6099461989189130244,578135400153027467,17707093893145761213,5823926176518525441,5727738717676844924,7201256447258231101,8972283626098662324,6523065874743843617,3774229468365476979]),
(packedWords [1399311159654671866,770827718713269,13700249898680627540,11935665555528299616,13957898502231228418,13651789232376777566,2454753932120434467,3743068902334472869,8656784993469147706,16433435098760532927,2189328902634670434,6917644352703903029,5938371409496474211,1022982380145681012,802311878410810684,172561350777607187]),
(packedWords [1421198371977971965,3938628996136786144,6341086276442261769,6943783113697138510,6891939077630082816,6584180699236476986,9762412516354926974,4635354494227262361,12124530340914183959,6339405011845005321,6610093787720258311,14213018966159638584,7452908134681629806,5996063871748690358,1752287283875218778,49918250442769916]),
(packedWords [1276585660662933179,6530706842516544931,7585668270987397695,9224594440920037328,4631132064690093829,1734967536522630746,8389409619814054939,5089840635863242565,5357665115648542023,3778048629094295063,5860955882927051126,1752294027609644113,10144165471242146053,6485764146761652322,7016555482541323067,8210409368151912906]),
(packedWords [1325873953494798431,3693049768234066437,7791677194006765112,16677688651732018971,510907900999239109,14077214883828511008,10548380187404661532,4279978140121178240,369524521246431008,8112517048201269761,10480855292075808467,16247827622466339691,13840154316713840944,8958764217632906243,9689178794100092193,3774094229917185073]),
(packedWords [1154364959767965847,2337532058875666740,6950432988391967895,7202669458209805653,2762262776247588675,17376559691541495334,1584519891670766527,792635780481127730,6935936670249433537,13000251590416769396,6099461592762268756,8313471990745018210,1520605774410593585,7261256201830162821,1612751659778358544,6169967782206850524]),
(packedWords [1349560930870420787,7261256201830162853,1684774066795649792,197331918618952206,812297612954254321,17670948409822016315,10516533440428069360,6099461592762235924,7044109662703350528,197472039246665009,6860036798651064152,18245952493246765056,1715660353392773500,2987411717673859577,2115820427774417920,7089615684573241864]),
(packedWords [1525138785508099350,7072088896587694082,13623483019032661515,5044698389565712525,3438339291735986114,7376886518263416612,2849437062115618820,6324496526140784709,1590746786736445459,15548747259184156761,3938675363505135520,6721042294158438400,2355168721433396246,6517954594782004898,13769571117352438362,4614320155244574198]),
(packedWords [1575239594461372857,6256084023768471525,949105838845442885,12135333627353740570,1452351778929792965,2311744982551434771,8630655027013474248,4557835501462300164,1610727828969668375,6339405011845005321,6608458695626474224,6773431814920404064,526463348813200411,5092380713217122228,7949757275379734353,6211398542755563084]),
(packedWords [1503680921745110470,2771337915214341813,3530823251404262464,16434204521621631525,6278927805138694672,9105313702946538903,12969277106459545706,2337484191144833411,2905317516298555783,9336685315185065992,6634502871758706483,17013262404155707772,4697284192253330919,3923092904500665136,4578140998545373779,1252420796146049702]),
(packedWords [1436737896655389684,792635782128141792,73627054809415796,16571564188548576763,4697920994337898706,6575451555857969418,17570676514805081511,5103345569370876913,8466663345488241664,10789424403195060922,11134076277074059637,1533164732062968331,3832670644582057238,7072088896587694082,13623483019031872512,7090158960460550753]),
(packedWords [2001083882453054059,5985481073941434742,1752294027609644113,9542656153118484032,5941998684274174929,385627338215595796,11895434915031812037,4524283818243401685,14571965867449984546,12185651067785323882,3640917342748739281,13355092330397633835,16625982100046456937,6747352414843180071,14573507675334975508,17856843187991312326]),
(packedWords [1323003662758359642,10750761094481397458,13343023806291471621,15303163039445988401,9196759820972356837,18054867135999673751,4895795710824768501,6008198269943960545,8106167245645983897,14135215258097845295,1978626496897379253,12257589111716960822,10690227893541053432,19558465044184324,311136740203294720,10789306947820356596]),
(packedWords [1587010718484796772,6193872445578674918,13547149966463578205,4977898876395479654,27686859247259826,7281461204783428153,5158940522271147888,4100845365765809497,4549947474723565363,5013973707374589293,3667931240981465767,4182215788898422880,2454286152887181929,6147612916093681680,6428502192628700453,17587442631282381839]),
(packedWords [1350635366244922458,9697897300564332961,4790884389167135826,94431573403853111,8963271568700166529,4430561217513259269,17541056580562511354,420065950812519508,8288230780076110690,1520570383850382615,7027047404366684613,1757746538760813840,6034085110053860508,4311241424035789716,11041547108608153404,1468455005475693073]),
(packedWords [1570131163803027320,1033521227569716741,1516771271283729920,7088963172808082025,946429977981816034,6849068461105574457,5147676911767351471,4087343367000760841,2243236913134878483,10695248968892564847,3676464735166078360,14635811247325559126,15063207148929893706,6504818715361820437,14134768940208213033,12213269959187883277]),
(packedWords [1325481687321069434,4216036726308093200,12709000571363338530,17711577206196738042,1676828187747244981,16873590995611633445,6059129804767730046,4634977063524578376,15212464444828652854,7561859198229680223,3955744183356907424,6721055213000312135,3484483956610634862,5996016588453728694,4634897036693471275,15061510040473076375]),
(packedWords [1764054752267972612,6324496526140784709,1590746786736114011,13049201737804499909,5131317762611237222,2472951185184720209,16576061730800484873,5715547723652882562,957298643282563910,149006236960518239,3955744183356907436,1965447151185035307,15061510378064220166,2769965723024586643,11483249514044981372,16233829385955053799]),
(packedWords [1548202537490646020,5864029197205242005,13497711659288097899,13090305728332600794,3932868572772049174,434020594393417076,16571770759492162675,6679567875696524513,5355314363193700678,16515652101274182935,7027047404366711925,893055410305678608,5912728660315517336,3918141054996264500,9094479026452444470,5878664200290256373]),
(packedWords [1691446877322084957,955441576088505586,7137328407339561529,5147676911767351471,4087334566881075604,1610725981731188008,5010031614088119661,3649440936654358808,16365598154592668444,14468126582966588523,5490181803534325573,5357671406913549375,1568423415969174988,3002069441394716928,6341086268129041247,13191425754152034308]),
(packedWords [1473611551538783511,7027047404366684613,1729385267956268640,16143499992344826977,4311641645755480918,873968356698582618,433881470214452330,13570598021057286227,13707662096858221896,16288192406812660231,5224759709106528352,54500996644320608,13992498729510405032,2350884642993305520,16654435126301689458,3692431010816283178]),
(packedWords [1545635745273914731,3622412738599143666,813113077869900062,15627242117743319241,2042601353963969395,13141734676034074966,15137519778941309367,6333482933172263585,13494377028981582149,13049765031388872708,6324496526140784709,1590746786736114011,13049201737804496984,4606154594017202,1252106658468175968,6291070922279791557]),
(packedWords [1561090682264131034,3932868572772090292,7691115118095144855,15276347243100963286,5901415614094657253,3702545046703511393,9589960368044950826,770827746762997,6863787249718401088,17441387140847022590,7836314566732911186,2635153448623018131,5925208178573377540,4712356320944331572,17522364003518678048,6919034617258849100]),
(packedWords [1787961372204639166,6981826626000605606,1752294208013598763,15061480632580272305,4179533114238182057,2387475246513045267,16459856972912780655,6347579618111472407,18020948619590747176,14516860084844298328,4608289012736087,5647408780211673951,13191425754152034308,6324496526140784709,1590746786736114011,13049201737804498619]),
(packedWords [1583961616068105216,8998555246075193013,3550777365079857764,371373405794256170,770827747025173,17801343530211445650,7073626633730614695,3166374989360551747,4492009853310502257,12714524539107647860,6099461592762252387,17319756224123891973,9223660054918071813,8423413581011206580,7691115116635749212,12868921397031526730]),
(packedWords [1606750014215540997,2348084048580382354,7570782287943589648,11702337903757505117,1010911033169558807,8735277592567918397,660097274422318102,6517954586035033269,10751875130859025715,14358331681264932643,594769008582596421,5357665115648150569,12213269977220450716,4800933960074868453,11556332637956103493,18166191225492156507]),
(packedWords [1428054032772432782,794312535708505202,6165975555132204843,17382002106790663013,6256389886357041584,8147209850600911956,11935665555534275568,6639015685423979586,10130675792299077785,14135116427786842990,6486878312906491348,6899994474627494661,13113176662136574976,8998555246075193013,3550777365079857764,371372855971120406]),
(packedWords [1589591115602318336,8998555246075191574,433893680994283098,433759218275500698,6648030327296333796,402900598128898428,7201262213852640352,13957897765103173537,8382506930246368188,6085336052600845617,5108545848675557925,1973039631603930724,14207167986255549971,27691272058113618,6705299545416426764,17464691908996491160]),
(packedWords [1152963846074655324,2747864440687165489,671282635361814032,5049942697613393920,810839295296536674,6993653058300435725,4785370520433259107,928408981682666119,8735285022221103160,16190545597977639209,2520081896556142996,1610725981731188008,5005526914949117293,3645423142473369511,1947597991763380577,2453161152195133959]),
(packedWords [1594600567195512832,6649977587622102757,3674947691302231848,6083891612253694325,7053337709862125577,8240485732654018131,3458930564762026613,5108545427572939734,1956590211562471574,14248089196329100595,2650216383185060,1824837459473863232,11823146407429236248,32302899736357698,13559039654862438443,16335225932193641777]),
(packedWords [1843488279400736051,2694207586970228,7949750546364489570,12873054535102237070,6761638251568452400,43001742502306374,16515544299473835560,3027666153066487081,9611370583176852224,685212443024675950,5994291503084692050,11116824737417120919,17736346812535746560,10936370892754798309,3674947717078327848,17613106658322180473]),
(packedWords [1601379407007653888,1178093156713381382,1103680977944775523,8349217364859945223,10859927190662762768,4635254926335072,17658895618283395435,7152485071385198601,12132545883307011667,3458869421238592178,5108545427576348438,3542930403745595486,12222033826935137587,2703005827672804,7949750545379071842,16333507898783040994]),
(packedWords [1436473961645868996,1204224987307135312,4637136136695137,8436649481369048642,4523328513742213209,8321621049697768785,4611704124992652265,7013533984949114647,14079365039479132928,558464728708314643,5850175986711094227,16600608057185077116,1602224038096216064,8926428459272724757,1297037824789723710,2743062845927225279]),
(packedWords [1520246353634842192,4586384406888845433,8681997040962903121,9223538617251849208,7045063580500758614,5566297519860744316,10451558153058362647,289821839353011,17681595130236728848,6217851805860196352,8971457862235808133,1585275620394682431,2745033445642107252,8963930444606755168,42574212898222177,9589852489919780421]),
(packedWords [1838424965576291613,287626306610612,676178880620464024,563624658547647771,2200194545959014,2472951184725999229,457186100865249280,10944034502783296037,1945563629232739904,2747566995310410109,7301462416646864897,539576897089446225,11529233022611945043,4608905703829044417,821102082537101568,74194728177882655]),
(packedWords [1522779628393535459,7382553603050897409,547458273771926354,1152939611675579415,7148656267421391095,16241743969100570624,74195965430552113,5908722781840696868,1469041130636117400,15555263874354836767,289827452895510,3409770275963133285,17586665349808390405,11004507644190745221,2161728953269081701,15279977365875196167]),
(packedWords [1724147706032813350,287632750634788,2694178580430129049,7487347716710966565,2225481704292918,4058376585079753574,17591732517948358919,11045049940737876869,2594083916899315009,17741739623162345875,7405077099819761665,539964023997085522,3458782490733205098,4739534284694491257,10477224428475589120,74166691017369141]),
(packedWords [2049510496176653325,2735512679638717168,18210521343106503,1526438801726026333,7477155590216220679,18091160343667952722,11529384925000606766,7261256153826988118,8737781828868374544,6459146299940976192,5940247979261460198,8593613834167517337,13908636704092456231,2232078774387334,4562814925872405351,4911003823226487047]),
(packedWords [1152933891613808266,5380800255828705554,7307253852319067904,292494653898001521,5976276983928416372,12089655016307297062,6234752563759214592,811792688654666332,8165852958256423784,4946297184556418061,2753532577048515312,18210538528219847,1526438801726042721,7499797155904684036,947469511862022482,17293893703985263775]),
(packedWords [1516587193327154838,5439347050984522066,7595695390537887488,293620828884130929,5976276985002420532,13026403738800361254,10849817175260327936,4670911663576368917,3386711365721165899,896588991573340775,7562862943850659844,1235805501274222930,17293893978963891373,14345423865173059190,10109117100681330752,12855358786537723183]),
(packedWords [1226493336800966650,1676828187747244987,14215383526112043019,1520081443161040179,14732694950169422870,11478845075430047814,15186535849929766156,1243737008983276,14362190319101067625,14181215604744127591,3176897341311897792,19794239024319436,8434116221001799321,5525009992509310482,13936816524128226304,318396536760061127]),
(packedWords [1527026040476947733,1371281645466620375,13646840383707088225,3534032372474791242,6503208151322936731,14215383526112042642,49937714142532500,10909490122644356241,4406321530742556534,17547814248151201347,2751949123881018864,13940527051859958678,17743380236050396086,6743622128393791125,6128083675223662428,13124500685893690901]),
(packedWords [1620028822387991972,42145382156319828,8286626325318494058,2746734199247947335,8579586523034767733,15428048257452876908,7123376874270909974,2780221968026445328,14350140499595338278,3522700912583275446,8571342360191858579,11464921573326461846,17743439356965107267,6680566232293662102,2925288481412349952,6159608386963781224]),
(packedWords [1727718993417617417,6606788648900052791,1370773331276929286,15499990544536807201,578471796114729938,1099283313392467777,6158109565043221514,4666870786266630998,11771901130936792834,2914441828263351574,6733073175639579729,13355090452022297943,13056804242690835761,1591988822929117959,14223534261207022947,5838460967542927627]),
(packedWords [1306959725199413762,4661786622513615506,3427892583405330577,17445134963003462148,10480439308397664115,4852403436289994582,15215788143439934238,6220341169320106932,6492947584705239446,13129772822798653023,8148627051107107252,7638140152398052179,3559108377673142625,9085560698195442774,4778549129201988880,7355803528252667515]),
(packedWords [1550985763082278274,3807188077249259013,15808366474608106850,12218096901838522771,7405581773584426823,3461305700096357385,10896470324678389760,1185026425718449792,12611687152776189459,8439768744595806150,7239484060509693113,8458298308497602402,415237944131605957,4116481792137325104,12784052564677702947,11926434275548595217]),
(packedWords [1614631800527525477,5859517900766990545,2124527172632057104,6202319487761359220,6099461592762220660,6466136019794157425,5793161360807534754,8340847953310918262,11673333245469267723,50782482498728200,2742976010025248208,17736953193385151608,17565015685048341432,8679480555245245378,5301724408797347475,4772506238654653276]),
(packedWords [1844051327804691041,896883781311741109,16374093664782279438,3629072299758909761,2646215682745442585,1738485634872972319,15388577917939610986,3640428238823764421,7075524854233979754,5813691106844823993,6255602437474312601,7738139700157202275,10791013768728163805,7109371156759665618,1388810846378918400,1503810641348579]),
(packedWords [1323792309132158840,4189019851818560098,7451804118415685985,11055038999166073213,7302797196628411927,1250827573636087139,5838460967542927627,7473717084498319936,674328365071342406,12377377423881814016,3157603062478039669,15443231486535288603,8090009084367889157,7945195917108204417,7805689680014706558,9687663251850413590]),
(packedWords [1595285639830279720,11004088292659904864,12784188826309577989,17516003298494525949,10616030581440580358,12035191210434125659,10815841689447274024,11004088778338685137,2124527172632057104,6202319487761359220,6099461592762229044,6972052068665422707,40532408409322519,7674999104849663520,13404389161033930277,15038405709587157218]),
(packedWords [1516888267786768391,5013183040729475732,1687302874806158689,3534032372474791242,6503208151519938352,12334386054081110,16313833782662759017,6148560434500013890,6993091929722588448,2476711585976558179,1022982380145681012,802319360977241915,7453237932434422041,4032809879184423417,2826578027074908003,15402699787155551691]),
(packedWords [1226493336800966650,1676828187747244987,14215383526111580010,13076573158626132285,5864029199929998470,5439334907634918551,8511969691862619044,6652820899777443760,16822968637978973734,3820783205592986884,2726088494787339925,6132693619484944923,10767365458531776102,9007200688886577,7241285072556482942,1613785450629846594]),
(packedWords [1277691480191194589,7109371156641218560,384975524185236326,9597476572724876565,1371281645466620375,13646840383707088225,3534032372474791242,6503208151322936731,14215383526111491082,17466484106520315414,2724874750632535536,16223818408018540151,9485185777593435818,2771580789201650038,12131455057899435612,13124500685893690901]),
(packedWords [1605418325789595166,6652820899744085808,15525896717795159296,2305843376354963812,9094571203504471574,7300705739630592592,15068336088195032597,1177149315105914785,8382506930246368000,8383939252219544253,788802195242439169,5715491502468183933,457252278412011079,10949979776938448726,2187856221872296284,3857183207580971224]),
(packedWords [1247305237329151576,8972942423624030070,2331971409948269431,12746906256740357211,1987615051218589398,4179375638577511251,3559108377673142625,9085560698195442774,4778549129201988880,7355803528252667515,9196759820972327061,13474898013853086464,197326331118474926,6728853941518795302,14280270947152107539,15354481384750364614]),
(packedWords [1845740314566977003,4392631659667198119,8146100682914642262,14988542509932066099,1605501821641627159,16241762655160223076,2669809772393615622,7012392009785370551,18020948619590371675,12684183410844315648,3157215916374050739,6917671629149659929,8193458753817338725,1788878036930069089,12754836792863542830,12138377227421988128]),
(packedWords [1537165309236712813,6599490439050845206,2132232609976025088,6159608386963781224,5985672573921612113,3493762253756374395,15435261328508343827,1204285738468005029,11817610052619229628,6085249812473578173,792831906146760160,584066994264975158,8181692596991258658,9917780180898049090,15363561265781895249,7005207273710315079]),
(packedWords [1600568654927746645,10085173906792083733,13641633195867125008,7355803528252667515,9196759820972327061,13484116349495306940,6085207533269223089,6093851883027498131,7429111674769092867,3957591466589468366,3361160965493101815,17178831040568466787,684373720822511053,6428775290085859682,6875574264173585258,15160641096404517481]),
(packedWords [1318873353554925103,11076168019016549875,1537471287928255323,10815841689445426857,794517483531620561,2124527172632057104,6202319487761359220,6099461592762229044,6972052068665422592,197320240902705243,3544430974087596960,6867640235352808715,3631324352803119711,1015392629140503074,7159703835617945450,2332097103727270251]),
(packedWords [1375100033939100531,6599490439050838374,12180836976329866576,15068336088195032597,1177149315105914785,8382506930246368033,3774229468365476979,770898692079698,939671271811189001,7063624673475835705,3875124507588113682,1110899841538012987,11951254447799547271,2605676789101322921,10333058043337063740,6188335980884706707]),
(packedWords [1547922368536393320,5985672573921612113,3493762252408117537,1586961966025782962,420065144410035761,18271476918141720982,13129753672823801521,8148627255600184278,3823668324291973904,13149243868456461732,42145522816958900,7691115116540116256,8553578248446019871,2419962639438131863,2091806694277404672,1178653514235506783]),
(packedWords [1420684212857520223,3554856469316056885,13358126656265655914,10425950884182349069,1285704452896350545,387644967985084951,4992902367975027219,5044611483565114908,1965447151185035307,15135351530212835765,5711042955234450581,1683609274353299714,5244497457943786860,2419867218480097817,2387476728236849989,11653440962184609797]),
(packedWords [1807411529342097771,7161873954375756567,1250827573636087139,5838460967542927627,7473717084498319936,674328365071342406,12377377422384550411,7737693838007947654,11553688119521867835,16143500112038884187,8322827314677781459,14221829054087457851,10704277524425044808,8250748825622516435,12852453266603531269,9223659794060399711]),
(packedWords [1547922368536393320,5985672573921612113,3493762252408117591,12840768400491615782,10968055478525465555,14221829054087457851,6200367030787794454,2780221852107286032,14372943019195637143,3910010617455883134,6617507037657769520,16367858906647737949,10820066013822177504,8616405732631484374,6126443609986609669,15302956600421396989]),
(packedWords [1635687058777372331,13957897974255782662,12758809984995037968,13149243868456461732,42146189074956290,13641797683401793313,10791295295140571508,7239757525635108103,14344937981316544258,7039410195552646424,2083137148142101001,2336052907240307998,10645134892930021591,3784071834362136775,4038030292232026454,15258554047074926597]),
(packedWords [1713359565302620777,6147612752650243191,8014267418150531940,3629633119406514787,1022991181665483621,15664233685752896782,538525358289467773,7302902499859322887,1370715001225086827,5001001478265501117,7041781966887280736,6859357591686419767,3871232666261219089,6617209597775930194,1388803466978727735,11942246217215615501]),
(packedWords [1152921871750075837,5994682933194674961,7015928894611399516,1593519252304549403,6608498483875369169,2125195897036236414,1613863950554224213,10895970549771704054,4437970029945173627,15435261328508343827,1204285738467998740,6998932882929770324,11935695241044145258,32748956345416788,8286626326937738844,3715073070729728208]),
(packedWords [1786296300621400352,7643660930619744664,16372068356305696584,12048265241428345352,23093503924333378,966919699517430635,2478775725786710545,6945229390500278613,9737946111724904716,8459765963192800613,2310545870130712114,6705302818495141482,11040921895787259759,4064807866843477993,1672989925696935223,3508421835033849858]),
(packedWords [1420638094935888393,759120653663221330,1388801663729537376,6917741942446220652,6207482381142873925,10522068532627683939,692542198863697903,1664439762871651095,10971174442867463275,10533799147605553988,6685070885723346918,6357816077114731133,1247281531539559146,5878001724604771440,2601679626878067308,4815844878145270220]),
(packedWords [1542785055051469502,7023668420679505330,13336392934986265874,7112048121061939181,7437665538960090711,16097597749934411621,5173902630969419715,7207942362926900121,7738134538474361670,197432156174883866,8143282532331190660,1681743748485213243,13837748506048836753,8358863567990373206,873821864407177073,3843606717270823406]),
(packedWords [1469061819583039860,7058667982255438020,1612719233056600077,1446615302789456909,7549171112346591556,1522641899091918859,1810097023524537623,6044507362365350096,11970762007043413536,8111863571412161379,8328101786327282483,5869055960921669893,10861091611645908486,428709862355982513,7446509897221496920,3557094187194675554]),
(packedWords [1351169520424797502,2765497607424712976,12835523581005926996,13208613387648103828,2384100019731846817,3532498786967787307,16579768592852816154,3130310889834031921,1692304819932772289,13000251475568364484,5819425123783157345,822986751926671659,3537343675928130791,3167412811339299782,3967853881114147654,15169327039955497601]),
(packedWords [1202902966806004145,5870090271932877442,795045927481117959,10522387194448344868,3771514219126194192,6427490924887593757,12162846983120036369,6944655314790651733,10671021438980681235,16338603643472503915,2928099605197034338,13336093859240213095,10947801371040377206,7252986059272119376,6721044183513832262,11726647202254964559]),
(packedWords [1574397871491524033,7049749019076813221,13358126793749003109,1833919671114652013,7181389155392708945,390670824053565291,14213132312280462178,36986577735719075,6996504839597879853,7163333334882047822,7774702083241100812,1965437238632472391,10378875216459450043,6530706842460695782,14051693839932376834,4981313956821020672]),
(packedWords [1401277894451107368,3148398067722627985,5069951595051036251,15427972576023655962,3112305494733701478,12220718114414157719,13137418847933380163,8959421724843932694,4365912435458455958,13129729964855263409,10512175935988919318,1596127310897017894,3521293812152791233,2724884531390085235,13148104752979215990,12933905555624719218]),
(packedWords [1831369867595436293,6199615425444602677,7863748682257397309,10670823601446127524,1248646459626318068,1254503242466069281,2598332073197179581,7746191406743310533,5416710044512600632,16677125213516849766,7019269468998686034,7282112115683516684,8241319116121294791,1409825932931709799,8591117044687530807,16674920198714783591]),
(packedWords [1466521137507841130,3158914498798129632,269162308019033638,1203910053678023270,2729852240602363510,14195436232813709063,7065874320635408905,510916889948205879,1887800278788364595,635884583155177675,2080765582840645122,1252106252774086738,366575894373298270,4320856859907282768,52993214202057766,6992801822675448419]),
(packedWords [1203931157839540835,928408981651593045,8508713041324896312,16338603656714797751,1505825575656428485,14006725609210951955,5959690870785968122,7465136831610250601,8531128073269638244,7477774530423902475,7796407619040013333,1687729600431724845,13048384847793686223,231591243447206311,5650862264970905900,363995277433676219]),
(packedWords [2025084806986265280,1182037834539204624,6571086490943971857,16167701556208428448,1680614936708322530,12903871466086512915,5959690880769296378,7464664041341346967,14295639478716513643,9223532480098461456,8427009124392081105,390817105174390565,15047783799741424532,10561554181529682244,15148973093819909637,17541035331173127509]),
(packedWords [1506831006956250647,3130310889360796596,16657571363050284156,8523198386059752063,5076261870105668566,13258600329174605840,13171102859561702765,1414902558693200242,13496851273485563726,5959755752089618364,7165519895210585204,7288769698649717303,10909983035410084967,2888048882266431986,7590061486278820408,14032490211457046814]),
(packedWords [1323790851610059791,2396017556868520899,13926844261012557419,16522117414040372493,3154414586954466722,1388810846379028844,6991675774259134464,799703395017997377,13137389778981319020,13836213849387913269,7981231128875520994,6003863645535077147,9347813670732863815,4708173661597282608,6426935735517494897,26553441130660972]),
(packedWords [1258007746391236926,2365799519826026773,690286394651945003,16579792511512258096,6685070465881221937,4335753912491521323,5851438525766354272,9198172990317434854,6304202021914691964,7369314258448856777,5049231822322228227,9673967846875532151,12747287978081388054,2726586692459120306,9442732924190728028,2561464416581595342]),
(packedWords [1226496855884956769,2875958900379826407,8173119661392551237,17924145938277209873,6617209709159733921,13494370062148836166,11726647202243352862,13995392554652002,7362266969253704980,14349040329832083974,25188034115340053,14571967353414297122,8703519177125757886,5558591396641396818,817479625694273334,16434517696505390496]),
(packedWords [1323869322041627233,6067027463255561909,14777759280660857619,13094315081826498535,7419629145384641735,14367750592946006889,15305881100864828517,7612318575275108738,13865686053632869147,10071204768812982886,7847181872011281909,11973917021939328838,10549196634301280867,3148327488440642385,1741614208530047894,11913001530582672917]),
(packedWords [1227910346906915945,7621330173113493924,7163419828412219580,4856899199649726901,6377575368646339942,14136048360191166764,363995277433676219,5017486538892643097,2161782490640004717,467107317827020447,6873576239412705857,1524018560280929280,10574540791100454314,1996319490890109408,223926280874432108,17732402730492114244]),
(packedWords [1241968916032106806,3139348875416196805,6953459390402156156,9676431602468283973,1172647914506495606,13983807415025848658,1363332646483104475,5868987809675490917,5290726972581749356,3466957416543086270,6099462075946208245,13546989033817816124,1468491462339179946,13957897812350479318,13258598065635328795,10071294675129177414]),
(packedWords [1645622886052737024,799703395103748336,600903961027103318,5888576504264941568,10511596144843582786,13577139090054364955,11842215651127066627,13571266525457370994,815013025485557072,2454268642564260369,6945219546703673058,7590063308208760076,17465817946269730208,1681379868550239200,13058476773109579361,8365191815604003507]),
(packedWords [1247592622191604997,2383821661911073138,1885725449530719275,12769441696117903668,8959420349634608390,6232003634551735568,5050020290303653443,11035556964609121795,14149188005379768950,16196951093706601578,6004143201202753858,15234604545634390326,7266911294590116569,7804776639378566102,13258598065636099099,10451208113303749217]),
(packedWords [1601760594352326170,6747440469966944384,17759717344638188581,14273637948521354581,2760934334512637424,14702937288418233920,12831389696795948128,13957898049624305088,4479980817143355713,5915567595547545635,37556206955921408,12795267243844897318,7492683795669348442,6573221480604261152,6860925406080646733,2696269854231975286]),
(packedWords [1833919671081083142,7012392037188719954,7281461204783095564,14410231763546212208,4099896811345414937,2214717379863275117,10760243440320729999,1177205829846996822,2161728581626127964,2799074803131188158,5558011488608920020,1234481152496111440,3606626846303572489,5749161829642740133,14150878942009587300,11602505555216314631]),
(packedWords [1544475141844623455,5684786730289226098,13479751667631175441,10571374953369794505,7261980059442507154,7452268885762511213,11823393242205721919,3505234470373830035,7371706530566433796,14323419849009803795,5047439272567466880,3123844541954413,13116177514219179034,41114509235332624,14350105295554053750,10626626045808981530]),
(packedWords [1565020664762397376,7021885247248098439,14511943601461127014,17488340962371535543,1266277930640282039,13574819859702743228,4760311270243460829,6620870938471642807,4266545308499164749,2705843850690291105,1685590261173011980,1965442714958292838,17868989969672393405,7746192167639451105,803438157851905932,12912389290859422930]),
(packedWords [1301114123666211077,7228567000162198663,13574819859702743045,13087760369749582351,797137276350002406,16068915716158502658,2428286852335068868,3284567850288090391,8879523351295806741,2721040253767188923,5017010032601209728,683535387149386093,16579481225885267268,2735165078956484117,4838719043541232476,15083219606059102523]),
(packedWords [1347442462295363844,7935926684951987874,13649143833350971068,4614225551161061895,7940438052918870374,12190089399415215403,15472116522810466834,410120570655764000,369524413870137888,12714260365315281721,8165905122550634289,5212478041092078204,15442979557194065337,1181655112142360758,16166237572457488171,15472116528725426267]),
(packedWords [1314278212485829127,10625041084065026483,9408428065949100380,13124434851683612186,11013097243544885014,4582085209014493308,16234487238702653732,6360016534009501315,2474238821871424370,2342559415052345435,4661808634430495668,6492949156224703062,14222379664367429150,10900477102454680433,5655683674223845163,10463317349383229748]),
(packedWords [1302461694648502216,7247063019799186204,1882786510611219777,7088144792678728198,2765782391309279445,9206198531547136,872045770562429544,2333436515543507332,1537667094809940328,16432905806554407951,2395915628358018678,16430399933473287472,11652220992645898675,145590892512423014,14136123332758933279,17660621314918024211]),
(packedWords [1713730268459983108,7936111185315304274,13047851462998340960,14105632554269405451,7927918875919674866,1388810846379097451,9223384239372517904,40635775201472113,6365736134342237042,9262945823210119173,6702395425028208608,17304525310411597099,16579768318835885654,3176901481292913155,7743067505539757355,12769441421228533473]),
(packedWords [1648072497486214250,3158914498798129643,14132577144418622318,9225970809598375346,4310446477081546499,7446198100651355424,15016192429285191848,8336340424223322544,8174385588850845222,8567008086158033265,6296402088117020309,6135680392968064549,17351291731580769168,8575854527181892465,5632649894270738006,14222507151514732118]),
(packedWords [1471877423563213174,7252360237132231409,315621787781106541,15014233660369364797,738590619712495884,1882640726079112709,16639218848373944929,5790533207582771495,3461297789707904550,9393987801892058857,7017280366296133186,6723929637204945167,15160540910666617879,2605203998889294837,15951280965101761545,10524470830689597262]),
(packedWords [1711759042938116029,7156508297938430449,817949812806219618,681558557899290053,4113408483036171586,13649143835612309622,7789580083717392031,1203848873274518501,12073008961206532411,4961376978998781674,11134643613510209654,12188560165046692212,16636052057370329291,8809342137475678562,1207424695972643845,11579157843419066733]),
(packedWords [1350353660790563432,13952816921648716741,949108051053380608,198556338252316939,7926440033557427888,6516348473533971290,11775019330390302727,5013563316972378775,5651439272013033484,12683101170389651456,10512551761382352338,507529913496377131,17678365428028248390,3130333979579132721,2412951159131490173,15447202506819262018]),
(packedWords [1686328903626465981,7746191985646027170,6732587247253952700,5110835852372996974,8423347724440927173,6222287437743589152,17654990788480460311,4715860533697194801,4335753912491521323,5851438113298498912,9198172866835020934,5295219708692665644,1630058098965116474,10864400131964865286,1444238125985477387,6114833527620403388]),
(packedWords [1325789523483148555,8002897661833971091,1185826449254623521,1587050618937807222,429229573312291124,6952368391444658944,872027837751559830,5045941622896274449,4263555447823591211,10729310943317808356,8968435404398596262,17169571640312491846,5939762140949202463,10864400134113614755,8722071786486164491,6114893239359537340]),
(packedWords [1686377196109516976,6877673304177457332,1666789659569689414,270574510444774081,7635222469060879458,13649143836413332054,3532328532079404786,7017280382938600482,7301551473852539670,13100150143055037891,1420243644966063858,13862487294549867281,12878343999996400309,1261767733224630007,15088633017809749860,9780801835197235200]),
(packedWords [1837017247124632593,2401565535513767712,54501736272954714,1565043211844870750,2747869151404884032,37882412221704704,10874001311097664602,32749762703670240,671253756726326075,12804362187497501104,405325320821705702,14557203067573595761,1560907275946759433,2375342203004659158,17232549874808966693,17351285867413963662]),
(packedWords [1807411507716124847,4081404103870867559,8146150109402501958,270574511888394612,7233921337722478932,1378498540386386113,11604182158416680376,2774891849017066995,7965730555634755956,16554758143052158217,2375342320042656113,18271476916790097674,17556228674871670399,8624647322245408262,1618611704664710945,3774082545966958116]),
(packedWords [1653384065175299427,1177024292029212150,17756743761618583387,14361537169646589197,2283906999078117764,1666289072293851231,8119770930456577035,7505091604153976306,1388801663729779297,16822180889015432209,2401565535513767712,54501736272954714,1565043211967092426,428807936932607206,16100673959775828769,1516377468850762237]),
(packedWords [1202803293774926870,7026764781486169172,1110370453612944709,17443362763677503488,13953668259044088708,882991477942581100,11556015542126757710,7923821150127071154,1247642319851884325,294739318662830357,3976872394927061156,821862509427781900,13861312134124012481,5050156282950214757,16889353594923650337,3751816609558259998]),
(packedWords [1309212074522608552,10471840049748459702,8938224214755997303,12747006846925436613,2722130369174709814,17664902194477162273,3774082545966925344,10909488909673338854,6279837534737536577,1303018938209265394,6874237520490135564,1878182889507889499,9396883232785819338,8423629545948417013,13570648685801421178,4888224683747108372]),
(packedWords [1831383508591822264,7652766274948631456,12994384750785598313,4904817141500945421,7571689419116122274,13787245145481252983,59403612495185656,6599490178320260134,2204149403554766975,11995785410557003285,6206274817544760342,11469496961792219664,11727228117933924447,3956622673547713175,5646358402368147792,8218909427250594831]),
(packedWords [1178913364802658827,8061444456989263251,2987013167725441792,25991173135262221,8056940856822924725,16317192949257493591,8219075795656685308,7017282290172497234,6993195618486686012,12066050943099667043,6656996845480468969,8386940300203488868,11953225047631908864,1198634870116806577,8456095377314445584,5049960657064760180]),
(packedWords [1301382103066518948,8427200276550256102,485355686978132570,1301944981325722445,401710365673550256,8367942091094294048,15491544834819298729,101297430877909,8023010481048749144,11930634676806373895,662602031167649047,3834059006734761989,13984334511687005574,6359663356681003238,18374704463601490228,3978941227864723456]),
(packedWords [1375129599077324545,6485594129504477492,6941789886929631493,15303163039632320023,3130369514883394582,11461861472742749483,12769441421228533317,3112335323016274064,10841100353283733504,73507057190854747,2360460632023894803,13117564640720647287,1211186827811894744,2762680195224384848,6427365867966110471,4611692342201996678]),
(packedWords [1178571697928897557,6261146324832772450,7137697843239156025,17828968166087341503,7044781160031527881,9035691386560132923,12091624897723422171,7103711753756226089,10188856641905432070,8637365333289620868,8067475339185294514,6993197474256261409,6058222659105775792,7007793677937766322,7597473350682244196,7065989646401273951]),
(packedWords [1300546280943113095,6707590871964817462,6599803433836959868,4697913720122549636,8250748824265426388,6856115578677022016,15137514318444179990,10512402133210630899,9947139838662081110,3539683995379938421,3163241263626353926,6209362859123619115,12769441421223211324,8972939643708800102,4997911599303247403,15472116524212701040]),
(packedWords [1324353855875530927,4081882363065558112,13073864409194149216,13983518674042355805,5039632648546376338,1256528073366960743,10525833743045883837,8042333027721699698,13192424090715210089,17369086900498027195,1396877928851465298,12903877020841327979,9223389982913660294,411804906825275108,822103084785360719,16312898854227874831]),
(packedWords [1302461706191108029,8042333027721699698,13192424090715210089,17369086900498027195,1396877928851465298,12903877020841327979,9223389982913660294,8103688931779880497,594882302865296788,6038868149479567569,11076166027422826177,8015246293452664153,2809467389265810576,8192174306802016439,377125776290603918,3699210202158321867]),
(packedWords [1179175576132474641,6526297983110092631,18043551043559973649,17851547214229754558,7021876069440447842,13936935553107933459,5961379846420645830,7229037249420616850,13649143833438476912,9224815354325291123,2346500141428732323,2955909472766492933,13188264804069328224,6260353502037411284,6847146081903814945,1657705100161820281]),
(packedWords [1817549836783687563,4316099233725769287,16147134773325770849,4661006423933708660,7232980492896268197,7138759277352328007,5962310102010882000,7305614206336308050,13480226639501767443,14395866783013963718,7229048621289705554,7239257156997874976,12720734839597224051,2346500141428732323,2955909472766493014,14222463148649570640]),
(packedWords [1247071612997211807,3139348877026929489,3759152449827784976,13134885091914331909,407303226829384662,13258598424607420448,13983237751705785710,4681084058759210544,16375283951605096337,8321065198867428890,10941024252047424737,5511246115217030998,4835021158911909979,407303249810105872,14790052156422624577,3609232557914288706]),
(packedWords [1672535131090786070,468946108697370821,14150883383250873430,401971658294252481,5048639847801117330,1256528073366960743,10525833757476332125,914900382034764084,1234360214017875512,16435645124584403551,1123519721428050601,10333025422817986160,8120097058594530754,7055298265720647602,7597472941319109999,11248662914994893495]),
(packedWords [1348004840660518856,7246585801818399826,13649143833438610551,148461240811536690,10891425006783781891,9767289184451694417,5009763404806682244,2748909089676732016,15101048398053518161,7046255321845649845,13570592918424295702,7438785541326651195,10515480861854126536,4301438455062040323,7446846404489850198,9449180339901837480]),
(packedWords [1637058468930537328,8124723690628075873,14523127128300783163,16543816758848832864,428709964969222423,97391946106304801,3774022702690848971,2742917854042166163,13773679989645098589,15432315257153782114,6370067941866867443,9969885587920274955,6267645736303079711,8923594322032798694,1669552668789855788,1630069492793717046]),
(packedWords [1300538240828228111,8120561258175860628,1667501240993003835,17716424989540239328,1595829460457775424,12626023809618113636,7308310854880326593,5048734673621577632,6859359439507558768,1558271137700876819,5045547886360489884,1965630740002682644,16703962492743315723,7242554643408687970,13047851462834696979,14395866780045181629]),
(packedWords [1325854215407403617,5774293600479416823,13650300636557917793,8266098626928140993,7634367810989921122,13047845882320898148,10451557894555193951,919406181010665666,13649143833438610464,15282526453814931720,2769944090396938593,14510200179046484377,13146636034445853039,10124986005143574822,18247376851084546107,8399056832734253156]),
(packedWords [1540326597974229315,8981951544527174676,6992778483107035653,17516030663573182209,6485594129504477492,6956921308133656662,3539683995379938421,3163241263626353926,6209362858673063979,10463317349383229748,8963928160139508870,5270883698511761015,507829059196027141,2756780700452012373,7944691206558486080,17765927395266705035]),
(packedWords [1277147435340509627,5018682767644385893,14655334523689310236,16507412910668730377,6569561389808183177,9468177739836276224,10949402122593339342,1496247431415346837,8805827497736850483,6397982539603170235,5265756112572336371,13062945015792609288,15501962037638448925,546935597529457129,8386940300203488868,11947031979299796332]),
(packedWords [1348004862459400883,1425328141358270210,794642056201895952,5912225373498700923,1954566868254078449,10672141532652480822,5880634800122581048,9778132195555548021,9118121340108469101,3670996944699019537,5931507143263528550,1595981702907352185,17569518459821356509,8620914943322032870,1444269685913835922,13993689417483642637]),
(packedWords [1246472515666527814,6649037734487416006,2636829368375507750,10879102618848450297,13957909976532331377,5655683674223845163,10463317349383229748,3112335323016270006,5223162114476541995,15472116524217672639,789666437865480432,9664883693209280545,1657705100161820281,13957909976532331377,5655683674223845136,13134796215888359734]),
(packedWords [1520542964488513396,4140242223226305093,14295016172106927202,5295781765239756991,3539928746372454096,674173676655459695,11248662926503314798,1433681888999793010,13192418528808995684,9419581341668958901,1389297144253584327,14439833226567206214,17491254725277930519,2771146924709841655,1251391340981591581,6448421536150067150]),
(packedWords [1643020436316278784,13566274743523627488,392154297894575484,4697918531509330727,8566069195543096294,1669552668789855788,1630039965212315957,3148357174182575206,4984131548472559877,12035918205357654277,2770768250082259238,2115569797259739537,13984094937421357863,8566069195543105861,16163966441401565271,6273544472366171516]),
(packedWords [1301945005469292538,7462564021812282787,7585664890627558151,2430068932600197129,6567764560411717532,1965633686158536211,16534426183465530039,1504977886254949506,13336093885011768595,5171931528436107208,7248491259142957952,4593814279100273,11799238884111503364,1968131427513073665,13410454917389668209,5031676852353830958]),
(packedWords [1591788758946874966,3176901596625054641,3903302786551463036,9676283649468425797,407303089345379412,8030541623854544896,73500995495556375,8188599041209627696,12145946438781633875,17512283368518693287,8233500642531380529,15723742475939146267,420583476504098580,3914061515988736880,2487995623480153433,4715689813106308192]),
(packedWords [1468268247504377593,13957909976532331377,5655683674223845136,13134796215888359734,3121333725640862513,4358506187573364779,15472116524212339735,2771146922618479929,8962787566672005689,17686818843274402000,2118132671233392640,248073005062729825,4661068453042136428,6198481493878510848,13073864409194259217,17851547214229754558]),
(packedWords [1541095253223644187,5139379450528863463,15016517115382401892,9419581341668958901,1389297144253584327,14439827647506677776,5912307415757390350,4316445390094278375,4830818376615069696,6031833662530089919,8170582079147023475,13194518625158040327,2451936242000332180,1664060714890905104,6859359439507558768,1558271137700876819]),
(packedWords [1165988376193241560,8998557350269631409,14707349027656254807,4845746356638930164,1960459037064960916,17974517609749578353,15021229203915847420,6640028335672286278,2348458200267105431,16597812701734297918,6296401740008733716,6992778483107035653,12035870503858844762,3932868685006112243,1545039963313602906,105130519286592608]),
(packedWords [1609767860016944890,407303321810615380,7998557531392778107,15490625374124426592,6260353502037421030,1669552667431968528,13134796215888359734,3121333725640862513,4358506189576099371,15472116524214481511,5869244885551885664,144124478502208814,7160723979275985759,5157579587863269139,7155944703998822701,11796616933177374412]),
(packedWords [1526455862926533919,6762024254288246784,12565395565227400034,10793828914907170235,7037311362238011337,9035691386560146787,9887129510708905248,2136903136811949289,1882671504036533792,1710824998227482834,3771048029558813493,7508104641038987785,3973591622708897565,533419297889977781,14006733002208822370,681843056854583678]),
(packedWords [1519416268489684342,1513312029791962626,1256528073366960743,10427363324310037859,1294711704950359890,13718372070602559589,7116085377430147771,1396877928766313415,14439825783373940324,6300659857442792125,7746191429179031922,7453914815404544310,8186759146504925209,3914073610080492304,3353126698768059756,1354606790388273894]),
(packedWords [1691728688564475332,7064307665157775945,9107811618596938513,17851547214229754558,7021876069440447842,13936937398581771027,7112612363694753736,7246585801818399826,6849062863997726832,14032490211457389156,2765403074127027203,9770337569589302417,13984094937416398609,6243542084394164384,369426119707269152,17326509471151793943]),
(packedWords [1348569599287059137,7633895369687503698,13480226639502100068,5959128480722752189,7746191429207526165,7742222308359783065,1614421316629045605,3163241263626353926,6209362858673063979,10463317349383229748,8963928160139508870,5272543874529690945,8120369009181942369,1040996780197553794,7216422889110076273,14273637923036713172]),
(packedWords [1197430514905026717,6248496132676940659,6438061818320917514,17805867844724285776,420065261469573399,97391946106304779,6267645736303079711,8923594322032798694,1669552668789855788,1630069492793717046,3121333376858750086,5264908386837087493,12035906112175462072,287136885993974,2115569805849674129,13984094937418556951]),
(packedWords [1300819976272249534,7021876069440447842,13936935553107933459,5961379846420645830,7229037249420616850,13649143833438610443,1300005795087312673,23097483211639250,1388799809008541719,6339493345647612606,7021876069440447842,13936935553107933459,5961379846420645830,7229037249420616850,13649143833438587936,11675145970760307215]),
(packedWords [1281556211912430702,8697504846430813152,674930699703273531,12810304848738943789,4284201373145657776,8151656085499284566,14222463148649570640,4329191843141723798,18016073157782645025,1657705100161820281,2392643225348176854,17996864001194118775,507846355167785539,10643063812082530515,13933563489266591614,2406426897064093472]),
(packedWords [1666374292013986079,8923594322032798694,1669552668789855788,1630069492793717046,3121333376858750086,5264908386837087493,12035911720295084238,8576837350536921463,2246124924936717606,4661542998555780898,6882176491813413508,1234680610400315194,417535389518346190,1496730218005536101,2193587287244145521,5766654354477823254]),
(packedWords [1710646149733896894,7021876069440447842,13936935553107933459,5961379846420645830,7229037249420616851,13338540298540924188,15185411716064237766,4271888256035017192,14515741618957807168,17765856122599678988,4684889468789023108,1537667086218956648,15160926769175991315,2617731732820665401,4268328188204650854,8638491591863277366]),
(packedWords [1233840986166244469,3163241263626353926,6209362858673063979,10463317349383229748,8963928160139508870,5261795393090407462,3516879231174891278,4717273407840321537,371055148805965426,7046510430700699909,2360458092183063685,1689506801287369553,9353502887706190281,42135741761403761,14219769891034054231,7012170678045913375]),
(packedWords [1809101424453722717,6176083680474915381,13790520942573227366,1836735520426948973,7171945117812397255,13984477004289115189,1545917715732182376,3613404440101324274,650140904598221321,3972746785377969942,465860902127039013,14150883383250898018,5295781766866657461,8048611412217377111,1250472450141298711,6339493302563636579]),
(packedWords [1323790844495193968,8125071456244036082,13649143833438610572,8726891976918724612,1968109438891006768,1809057372402014060,15196952820596097024,1988017081108922422,15389347583666627980,10890860260306744409,5904826394125095218,629470889033209920,17762639499485382166,8626394562784608562,4413829069600327488,12825850914058433440]),
(packedWords [1239148106214647560,3163241263626353926,6209362858673063979,10463317349383229748,8963928160139508870,5272543874529690918,4661661512278114839,5870187167518331366,17238637814850393632,17791841215787201902,13570594888218203697,2268643205496206635,16579768318835885654,3176901596625054641,3903302786551463036,9676283649468425797]),
(packedWords [1242004513440708168,8963928138657462023,877030638216086822,4661633151481755279,4690092471081517238,10016010064453118305,9516424132491818003,2505139833108590329,2898772643449109361,14252874988513489077,8048611412301517303,13650300636557893388,14007053454215791639,8211204654006366834,6993095640971025720,8485170759514462148]),
(packedWords [1233840986166244469,3163241263626353926,6209362859123619115,12769441421223211324,8972939643708800102,4984313498377979174,5128313968028688903,411821007365670354,752779293553201520,1558271137700876378,8107059246797386388,1689397825290529135,11917388794685266971,5139379450528863463,15016517115382511891,5961379846420644531]),
(packedWords [1575231240314853262,1168552228335717618,7238041453618836847,12855929353173734755,1293117234383504885,11535782936179994131,16698625709622908268,6197725362961607154,13192418467233776225,16216165395924738745,1392374329227503511,15016522642915685476,7477774537823322112,1177458623789363632,12786460857245898609,17344892351951119715]),
(packedWords [1207569503596507336,799157125190783063,3170536771580638322,16580073730668057973,816201637664480675,13335288966887307072,13152271051918472840,4690086765227933698,7296219186569085017,3562163349239648608,9139618380736265718,7032835016478829720,14279041062597985229,6774474170953203158,6776516749839181912,8495208313219024643]),
(packedWords [1720769060228442077,7347551751546692434,1388797935696205413,15549351678999634182,7012880230714656425,9611378117005902178,6448981259092887925,7053219036624803675,14215337153607878457,8489068375123314117,4113408482711200128,12565399285491265804,17830610225125504891,1051446540981309236,822016940744904552,9516502465479710571]),
(packedWords [1670284980880693036,3158914498826670247,3489325170256054881,5838744724687202676,7059790858301039317,13995206013606028092,12062622734560851856,1175726968126056016,13074784249078443864,12783283311318946144,6354963173969188705,5789062028891076907,16579768043197649241,3139362071168428913,6015971654352915324,7369998774740866667]),
(packedWords [1837295240665498988,1411259708412868887,14295675011439621473,16542591100118267271,1595827972600960469,7138751528355349360,3656467106257601211,1563515517857632994,13047599591687974247,4027738381699405791,7361568336248661495,14800244294793281891,14393332437468008710,7012880230636522887,8867191318376373573,17443362799547261974]),
(packedWords [1516599850948994926,4055326777271662455,7365345525150890821,12135333627353739264,6599386832083967122,7474923587077878643,1203994850511705906,6077012958883877378,13862487275804473617,11724859476683096755,1258729050302342002,13794245328050592583,2600392153019154432,2760904977961846261,11610569012385239126,16230547573297677899]),
(packedWords [1248161757086372160,6643156191691365313,3052210354294694037,3629949704333825463,3148327488440642417,1813632439192459051,17793862549473400409,8990964401142791286,5223126927795437179,16589989743618536562,2780221968131173334,13263196749096556299,4686966578409259016,3906093355284182517,4107373837530750801,4668351552464937150]),
(packedWords [1247593244733015640,10561969822225411046,1669552531339362860,1630069493084247632,3148398210534288209,2773115918231871867,17742230237628880684,3158914498855112864,12780308874532309777,5767261639501779120,7007793929478821027,7452643492689503855,1324995359420981857,6067014263716914660,1235626834306272549,12973504546316187085]),
(packedWords [1227806043742332727,3762516732134555666,432433916831467781,14344624528931963411,5045547886360486741,7282959856407243539,2454849246142125459,1655052415559233573,9734005845681944338,16700864893609964217,1470369637080962487,15953424114541642083,14029577157393749985,7372681080012097009,392590236342812865,11604093872813602614]),
(packedWords [1575523925044389141,911819737581838809,8314829305462361404,1576086943750853901,835249742454284697,7738135264782976837,10449884691110264832,4715561327503326275,7382391687736431767,7371145821674049854,3163241263624256598,4768210978365064828,15442891162997610079,3121318331135306545,2412792750335726864,6281443781485003799]),
(packedWords [1656578306801063539,2375369907343883798,7279457879028066869,17408160996270785259,5908980510677832338,3411326318023940497,16633207340357719485,2392643225348156390,1669552531339362860,1630069493084247632,3148398210534288209,2773115918231871867,17742348366957884530,6685370446507933842,13865375620004076032,6159608247779636158]),
(packedWords [1348567400079172289,7634367815638410498,13480877550371062115,14029577157393749981,7345659482259288898,7310222927436365163,9223443989167544121,4601689438630503,4830839679755618927,17685199743599088921,3298205491958978775,11029530321703223088,8314005238088765874,8161005573684007717,9589861112604748101,12831142786192822797]),
(packedWords [1222295137182708594,8697504734225725683,14157298256544250145,3774229468489880917,6599490439050845206,2132232611546147224,15448294321229985382,6770647026304114198,3213659648176828313,13147227981182916149,4661786989941511761,2612318692348920918,8154120008668140048,6246829413198172754,2618615894740449427,5925145228799108631]),
(packedWords [1715138095501129693,7346133032849466306,12903401993146533473,5839888063456690353,8327443176436362112,18419793348999705,9468382296629228832,1055947029469537013,8607335241617861665,11033376327502659593,3170638803181984423,1250822042890124101,11531261877511038221,834627249749823515,14218816640398811920,9394808037481378397]),
(packedWords [1203714285383935538,10750761477270428183,125067717341718897,222120265470030962,6210779634524957553,3349647065064316715,10468191643779182939,9067539539406781462,4335613086157650299,15435261328508368692,785337222889541719,3182873647429981963,4638553367346205605,10945533330911624465,5776963934220267132,6215578911396041030]),
(packedWords [1715138117148878785,7189925764616905575,13646841882567837281,5963163871452353125,8296401732993643200,3185330078752407,5064117682454688057,10516495940632053239,4275999870200189963,1673417003776061787,3139367567650335569,2750346017354702716,15442979832177890876,8932389653530881046,11461862488873923115,15472134486417736727]),
(packedWords [1653034044049057303,3148327488440642417,1813632439192459052,1508560491449984829,3158914498798384135,2972788337213073267,17732690097459663130,3130310889834031921,1669699598263054203,14282903053698549564,13957906677739552772,1689948247256646998,3539589547881653783,8530792049201064849,5056259449762686507,3540211482320819807]),
(packedWords [1676746469609346620,1181989293640479878,4111900005840174964,8517732305966467005,8387414515950293175,4827859927774437136,13205398544215983413,13953743048844729217,2325782232415213355,17816851115496149274,3130310889834031921,1693272626388416267,6287097060209186488,294068742570420,8430739649931461205,5815682037170214721]),
(packedWords [1152969433607759813,8403717091359068775,13939907484834026770,1711214407812069204,7679789051037512784,3121871725856372,5764776535674794246,8381199451314808449,465084624573780070,6991403358495504207,7345659563846172119,5649010395769208983,15514167621316792320,9004749976643204176,35139615914526324,5764744237386301702]),
(packedWords [1542894232153102152,3163599517923112465,2628966692552137984,388846690032670534,3163599517922850292,8443096313054894965,16579768069823125176,3123058512852757399,6281421161829455360,197724995970619200,799198718358091206,3429974154034932085,13126472251874477533,8476156569729236994,13507867736983162112,417556588555720523]),
(packedWords [1326156091481290083,8499818027087308258,7096653071663949088,10735498042821146430,13958728924185633026,442996989808614261,16140967135743970331,8493789039884256764,1978733902001825558,17865064020213878784,6428719239244510466,13724104139386348820,14397854913494634496,6293609037707965602,13724104139354891026,15547398512222523392]),
(packedWords [1152963158851638806,2744109606044640919,4694535534485651393,13213070337148715614,2747777924398668115,7313536245621106841,15433871657216685007,2365799900400788998,1595918493783459954,4846723671311890145,2384099791390449845,9536197734303160471,17736403296559019804,3163599588284506423,7497058915284639270,10899064553612924722]),
(packedWords [1216947375977205966,785697885521263639,7578405186053825285,15521587634061588319,6221547334721952055,7354579690985045537,3992545073829820248,2780762811888828418,7167163494023261014,15507588908491806121,2384493650266586374,6383841632857597047,13194463439363659570,2771753411733622887,4981323584111075265,13213016736043624285]),
(packedWords [1555209001253361866,3677409215659915856,6341092242903554866,7601624837471654839,5244234003859900087,15065950032276621912,3606661839216403743,2489300127876781029,7787730587875546209,9784180930932666463,3554487054621958665,8458295636898956604,14494617584734377411,4080843250365059172,1254344921373216104,3750205633946748792]),
(packedWords [1683824986613088779,8603287226954105207,4522097115847421696,148468526092080960,2731273744882169670,9017868292806937463,3533678533555521433,8584134830960082951,9977461968457920256,536340704413497198,666814971117655,1369258720950899604,7192352672778899907,5873202237996112326,8591707045528432955,15116397784008360493]),
(packedWords [1152928065175881195,8624393947159929865,4140954305345060449,16556208115512989565,6526300209722521472,31832494734093941,14382657864313255803,4310136664247596455,9977461094124845624,11578321191478689792,6644913161928930274,7598729375548333686,17293858953789182999,8350352606507005410,6806891770158741327,16435732781380934683]),
(packedWords [1694479390172808579,13958729295521194167,8512110576319029280,17831253095462524791,6253111743253280887,3945636363188519685,17834349939300238711,8674338790671482599,9367493360162519339,16671618179583182188,8666628559065719031,8432418006449239416,3924623636012062591,2232524642652263,5014572904483374712,1375100057055991676]),
(packedWords [1179228902383992832,398445423096985218,826236883804753783,5912513217476210688,2334992594444383319,14517529323229384293,9297246401278283776,10945872663446648327,1330954427472251909,14344660254281734027,1432917044758542448,35069516425903733,15381895406027609993,6344476168175974226,970373331944826230,149031663101764972]),
(packedWords [1386641768128546704,8225705972284357043,2379457032132977265,7463309045155865490,785698211406938121,2340063818457504860,14380275124504462182,6433256851517734920,17328007666966430725,9768307629489741980,2334992162098674000,9376608288063824505,4640713570181449494,8734204361981165573,14157388842225077504,417841975082219392]),
(packedWords [1704127452973510656,13571497840350427684,1402840546844872055,4906517742392840192,4703908658197657235,13653211723291932537,15255231476371415040,4316598133361506704,18321858620893305,9223443469159033072,8750494331927796872,14445682833887829788,8703339733121218462,2042602854639745911,11328101555196234102,6284343714555778972]),
(packedWords [1704050160482385924,8864646822856760247,12488877205745018624,2668464720074661,960401468210263,11889504920989212306,547540605652174104,8845682725472452935,11817451059275753614,6312986643724764467,8836579845352405991,11745393460940750476,6312423693771343123,8827600142209596391,11745393594082642316,9770062307685041430]),
(packedWords [1155589957914157489,8885602297665231192,8897775858456443418,1769768624672110521,1754274629469353495,13265432346064060469,17849737395109040128,1961236280415189776,7625891307134842,10377554681307576244,3451221291213028096,38552945756017530,9224633176700680114,3226006124935543552,30425347934373242,6134037610696983830]),
(((16810857 * 18446744073709551616 + 8855035072791673715) * 18446744073709551616 + 7168520480337650043) * 18446744073709551616 + 9223508125338589093)]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_P (by decide +kernel)


theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (4007718112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    5 ≤ t :=
  size_of_unsat2 5 4 fn rows (by decide) unsat

end Donor.LowerE1

namespace Donor.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.and, [2, 6]⟩,
  ⟨.and, [1, 4]⟩,
  ⟨.and, [0, 5]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.and, [3, 10]⟩,
  ⟨.or, [7, 11]⟩], 12⟩

theorem upper : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (17213016027577770208 : ℕ).testBit (tableIndex x)) 7 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [witness, FanInTwo]
  · decide
  · decide +kernel

end Donor.Witness

theorem Donor : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577770208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577770208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨Donor.Witness.upper, Donor.Core.lower_both
    Donor.LowerE0.unsat Donor.LowerE1.unsat⟩
end PEqualNP.Outside.V_meta_98778__k9_aux.Seed0
namespace PEqualNP.Outside.V_meta_98778__k9_aux.Seed1
def packedWords (xs : List Nat) : Nat := xs.foldl (fun a b => a * 2^64 + b) 0

namespace Donor.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (17213016027577772256 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (4008373480 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (60136 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 6 f0 7 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f2) (List.range (2 ^ 4))

def c_Kw : List Nat := [
(packedWords [1,11835459829000838848,131801976832,2155045537710080,4242,5348024557703790592,10698752,0,840582985416704,15903336216133640,49539838177156747,8156449088,45354854645760,0,45784326142468544,432389544825847808,6425675744,3489453910208904609,4611688102103601648,33260226740242,3458944851981151715,8682940081570323984,15123139775512445047,13835058057287119604,2161747769199433792,417989673741956,10787760160,41095346599755776,2691170304,39,17293822569102704640,10967103032256,0,2804287226773504,44684167518117440,697091036051933,2920496397419544585,16274986507503140864,0,40395,13003018024320500342,6598721743013072,127362521088,1279022294175797248,16004390583321114432,690797466877952,2197756618162914643,8149622041418137756,15957067420587353549,1513252493188923392,529172956216033280,4855443348258816,132011931849457781,2105928082769575936,32065017872384,699184137428271104,6513817923371008,174589693552849152,0,31138542535,10896700586632429626,4881901996069627543,3632153198258579991,15489488803550202270,7368899266208619280,15397079323851199849,4835902182425372233,10259861857149911153,15879694903643474304,25280727260069888,667403558680576,6449154672393931248,124407107181056,2406,6383225612760466054,10674657500186892885,10739820074265077047,455459656848991320,15429446675064718040,13073956867499951872,12692271855309952003]),
(packedWords [1,7142427534032896,0,0,2785764672,0,6940667150336,78,1063337695222169600,51087708288388096,149744687610068992,2925797982208,199286482534400,0,25796,3459105362425151488,12736746001498113,10376492278188477108,9223535770151682048,49546742726665,9250393884800844297,12970366926827245185,13258597302978740224,91017662464,46016,82445451573330637,5553840804193107968,139722622593,4611688234633445376,0,0,2720183022571003936,187433138,9223372036854778660,50102593568899072,106300675072,9250393634625580139,1441346494316675072,0,12779539,796011234137735168,981770036689507056,83202747924480,3175037737296199894,13841974903483400192,169658187514575549,9199657771279784150,3655707574553280639,3064027502585829,17870331012768443691,4235635449541951488,0,180617314,15609476308466139136,32235,687,7079663759429468160,0,0,0,140836340010,11520393216,43906429,1645771442,12369840064023363584,766738155461845671,12225683724297054762,9700938040607244288,2873333121024,35159907955113984,683008,11997589418475575392,0,1556,12714015,2305843722699407360,11946946597255905290,6341149364320376064,2974082197735236757,9367513681938971625,4014959067801470976]),
(packedWords [1,5424,23089744183380,9926452548213043200,8045748825024,46290672025600,1621295866876788736,25073813003960320,103800138249535488,18158513700109429632,125379280956,2571872046586527744,215834928611328,3284143160,39336127995314176,858718581293056,1933497600,120685694799776512,3341486841856,53417551396864,626853569312588331,3044822587916288,120281832045554176,0,51875173184,869194894632463107,1794408546567553,1308728899332536969,16312040209319104512,4089418888591906240,866661453382431051,5812711178900609,2895299095400948787,9226742758289443828,2359604729765478080,615867249042915328,5232,0,2404609352331265,5058457175211411520,0,12750692867,15564440312334972672,1900519045930635822,17671280512871715136,831230790598656,6736,197918720,622099280949985282,17437944700865609775,1763160061569401583,4377498841864217040,38302037506106449,1456078850620315762,1959891307743766720,841867811321571049,9220892131333,87798341697536,3346174523136278530,16573283443371147264,794568950177,6991429632,202859895324672,0,36724050755584,466122561765999616,7272659896762368,0,0,36608086685568,570298790299,1070062317229575955,3088770526353742670,13835058056289620770,1204307160754434521,10970221135911958528,9022755405832,3468334858449715202,9727920333704397748,3963189208595572352,0]),
(packedWords [1,6351412480731774976,0,0,0,615514112,0,0,0,0,0,0,0,0,0,0,0,164944336352444416,0,0,188743680,0,0,476,0,869,10538423142609584128,50544782354470767,4611686299463968116,15432850818713770084,8071400510294327296,9542580,1972454935937155072,258,4960633477299689088,293676879547270144,15073614369928541,6004142956607701204,0,14641505407011,17940472655737862716,15229939408516347053,2830743213315194880,2396751581,13173398569455015604,5552191962473517056,5643094,15110650576089961279,14491745050658155772,5478840057092820899,10157366534055194426,14187229999968,225679057620736,3694068832621665487,3604343220645920768,875099586560,13984413515776,228839156065763328,3571213767016451,3098476543630901248,911978924542525440,14573648394170925068,11529215046068469961,13835058055282163715,2738188573441261618,5764607523035058979,13468463628,8935361227424530432,3498877931069443,1811572950109782016,478039279403008,10178135157870271260,6052837899185946624,1899958458384384,4113780286687281152,866415162688051,4346506910450,13931041022381654016,644014746714842448,14707067546769123,2305843470922678272]),
(packedWords [1048576,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13965,11240984669916758016,0,0,0,9922665449,4035225266123964416,3826300464660480,0,0,6068127350784,0,0,0,0])]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_Sw : List Nat := [
(packedWords [1,3343883154147579997,4681898632186443831,14042917155928150403,8074832360977056643,8948062074247348648,1122601372194818362,2838657952865321258,16437112294120358029,17870286635791352912,30391541068424668,15924835675179081949,1802245316323719306,5681876112242975391,373357354656538790,957611206708314619,7516894809790932002,6755480526689685741,11713864830118640160,11531480103423051541,132650075616482453,4338874889446998044,16113725468503429265,7052940503740129983,835722494312714112,7110273416048348685,16554590077018516714,11601307828136805816,7964659930110341266,9227379498380952641,5201947471315599373,11112929938137841696,3475381570505002045,9907994035108510220,225184379870408767,9227902151563673713,16581906657752863680,8165213063925432322,1343914612317782440,1122603546272325883,9223619838411968794,9954137875198640785,12695928832062330626,16455330133219133923,10348132294632545117,7749971124470337751,10684790486548192168,10376469275471139104,53378430869323776,8010426463966027810,1356806816465776746,10020521010085418084,2405208194133708825,18103913912272693525,18358642438334128237,10094084661507171176,5847560796490768940,6338822395073488945,15037716899842552042,12485105948984447499,6226909580935856986,14413079010301724887,3266875670345227776,2169983680575874112,15787415536552031526,11588847347634842696,1345701534009563935,8476494572969663,13836122816543031168,544031590645170191,1266411746172608027,2694678682130974280,14598409398040432020,12677633977965815903,16141426296420745152,268074183106199559,7838472455151685329,10318386653485177629,7227147104966555847,15562189018856525231,17294081305083207648,132207092593983490,13070339925818213218,14274664141464702345,3676854845039640419,904408448327796631,18101201827444732372,1874836041176157317,10390303741965097832]),
(packedWords [1,4926939897554592335,4613938146429148800,2485511551898302438,16717487023967148386,288265562059293068,1931270833108525156,9652907459867081998,12427734335014355212,10463321971093373952,3946848246905414860,12543406402464745776,48492988365759077,11043542069511982098,5792192266600123937,12202282974281981019,10678105102421971376,5660675259454880061,2508560003504383744,14220229112084870016,4035475739586181111,1649737725181469844,8511878107644312225,92562369732130416,14494835849213098935,10878128086005018894,3299475391005233586,8233815388163572464,10034250484972064187,13229032396782401038,2635859269034100482,7708705763005889,12262246261386955425,6136934447318378788,253899854605124096,1194886706101561232,8172344508999959141,11241125424387966376,2318482875206464246,2078639952937302088,10657095624598061073,17050663058002018312,3564333023599499792,4055853347670853705,599386454635980832,2639233714690793517,13886942492283030,8071722670458821056,2017673591010515931,8966752966752199712,4742783015317616712,10651802601402152470,9223859700446551529,12179704166742032898,5191949054258496856,5047923956998174720,7989880234507956167,11570900834844214946,10377619925073133776,7206975283944161329,6224091067617497582,3949762533694489020,13268429418353267715,9231493146563838008,17442478361868796050,1010776891437023235,10313531340104870205,6467199855534107215,14774728180647954226,13984362705957290208,577739769915132728,64119367416181620,21033400694183246,12107393940323510091,16973308503900333016,11756084182172828037,13881804626065409368,1124668542093320708,4659001318043793982,15107852896192754186,16589705521127305218,4437206183826626833,17811668174246884230,3209114185585720756,2931843820666428994,2874425852581672704,17974710597295028354,16896943063839631208,1121765746842764160]),
(packedWords [1,1768274193769842337,5471992640255874602,14340242162966873408,7893695519900847856,3486736093223199564,7749939187341618572,285645023926648124,13995376848234612049,12107099307191631875,6352237265323239484,1261276678223562578,542975272312538742,9246512396167030278,5779256592156723936,15357868061617044115,5507804151669262064,6747528810415245494,9727924875867193351,5559033707709754560,5923983013986894624,10959875246681656440,6671174119046417183,55134645580355589,14034091999645159319,7566784379929312064,3763375298613510226,3906602354632146944,2867584050389441707,9349488588106085174,4612687675703064655,2887667054700627392,55055467866580380,1008931121406361630,742100465667357752,764241948055181323,15121431516037644578,15311962412056544545,12322029056522875240,2379425719140366,31947726774726942,1125905031108358,3488065536762314854,3082221501302734853,3466722541208173350,4092532866580234329,15078078111440442625,16211875471959720161,3174388477808219225,9024131359478804490,1610286534381400064,1930191762102036736,4880876160334430232,8868995865986666612,5766534693097516145,12981822687530242530,4332885099685085291,2713880990786589056,9430076172471832837,13292655786046151275,6152661357794717766,12219720049218979840,2631823273762012198,9295567771268115725,7540504209412238149,7398452699215760566,12978230686963034138,280437038665228509,14661955797407571747,17542261894330461990,16750610776003134122,86168485836841532,3370892064511256598,9225338917324295791,4737846834993692682,13284565444052561363,576523355887414380,184792867745565272,829533368194480673,9223669328793406848,3637888706056490407,8982484095322621408,18106339277759037788,14359543166632456593,9511662637131348825,9616479972833375561,9849695641839141808,10432181208923572781,1695908759479955640]),
(packedWords [1,6199750687235271837,558471690014797867,15315808932594397800,14524716513571555600,6132146033675335210,14292344367513148734,10660042916188145158,4708526078526231298,1733057428085049104,9535344144147334488,2798086862897442,54980713964016710,9224239977474145624,3669927374878148589,11620868276506529586,9955889257670374948,3711812557993324757,1302743261359235852,14732434992807322304,120529849837617590,3463227717320655413,10163006654313265243,7251785337183191045,5883958565005715200,241157848120323140,18251128818893326392,506310914019210502,2078641967086490624,1927903787805593955,9316134534458010372,17928267859781333446,2624192973557990018,15831408961351092230,3081368454628916753,4733782386645928963,1153024598912467086,5765745588107841568,10455599154460623860,3982415130630559915,2032187946448721972,2945616518716638921,1178082222304473587,10090501561606605,10160986049971851291,7134973463973138027,6413545882929648971,1420323019721018630,7494008343200110755,1729707008212366656,8489604839454877007,220828147746666240,422702536252644816,9224512673011800838,5620871185790574701,10089178966184757536,2585067105680974377,860217640943631025,16303672804434382444,7494019206194420744,11895730826666288112,8774387710248316129,10930490035946988043,3202074391106177032,17920203486130667860,7646268199950073856,15427829713453449597,11123430761968136,5629645774210465796,12682354550895239628,4722754011218952249,14267404806641669000,432777491909469371,12776960861355971329,533695312567893252,4118837085151888592,7499199026257371485,117906313104144597,443640072037762722,13835414326689708977,6123236175214881696,355949784382980360,2105573975678279680,6810686295961788447,13151942885257010020,11957109792938000707,12261722664502041294,4379000098548556408,7674615558754970121]),
(packedWords [1,549466278095496197,5883958573986825649,2469214587482088068,9223415763763566713,8286768229645963444,14429656832576342026,11768207221358330697,12191567055315813633,4058596767751252150,4467592714589151660,5807095830754130789,2324988255794277924,9453932245388182675,3487488262321668192,3175883057830303984,3103473533365142330,6420181195356636160,276046235000561496,10093898868667107405,10956697280976912752,12398859337622774024,4076255839378247701,5089068945394326018,4852805820196586496,3511765647326603589,694842559944395265,6269156935782809714,513774350037150,10605986181760990741,17045022894248171401,9840942178168144869,1333558174712709308,2849114196417896883,126175590779727381,9336837259754479881,11699934922572497472,6132355337296233144,12116763428253597818,8093718759199881490,10497969940679265123,13835407870492541507,6386436756995321584,629380693759124920,32974990714999625,2828526811331280563,4755928076616128794,15080949878954142564,5883710774086390856,22383705426629104,5594801072244843,108157042198853176,13835085011865980745,9799848345001003072,18313633970167800296,2310892012855017495,2235425908592880197,684612053254848561,11895914268567088901,15607365595714080056,1901153873470390712,11734375119955591351,10593603526762804244,11729785806005488713,10462742014529079667,5769533520112741480,7530850179119078178,500112825657929,401154782196701584,3949735783457882284,5196455237229302875,1885566548488224994,6776705172367223067,1671444988625420335,421717238158232973,15111876111709511680,6788148474530709684,10458419440784833400,1011582304229026926,10510075970450989736,10376324411966694465,2649829298189375624,11488403103919092350,757320639790008719,55474980882762509,12011204187727986701,6962391769860511648,14889465455747524857,2209178929062569810]),
(packedWords [1,2485988360774360171,5321634165863219869,12701977304973199624,17952232167722500320,524965726519419524,5674580641623644424,2599546771499165206,6986241913491036235,4218574877390378022,2047811650333368748,184844809737878002,3740249006227579062,10120192146522315523,16506331741708491875,12987129127555252226,8957483881887950620,1930761608299291860,2261717792178355754,9573710586022600064,711899558364355648,16003613535565439328,6054616084409069630,5847612765375778419,5220130639563257371,454404794630341250,12972930095059845248,5864672548573279338,235210956163287042,12763810769767351808,68680065125630861,7540194980146874624,4035724449354819092,14843886096144019614,3701967709594976289,5577775260798556417,8120208961569821728,13576296938123315880,2891103072639143936,11441978755038637135,9714390582571940158,5079312743446086087,1241889326694957059,13993048221526795789,396332419421598011,7065115995993541227,5492400393806170240,13913341431535963840,355950758638619297,3974925718730674242,37199991670249472,275089121664306446,10121965528331586502,10025665193259668518,2047811650317443508,2067436875405109914,4370699842298461264,10984626574981367191,5845680013860478467,9854607984586395402,6634864843213103120,14292463702056637833,405687066412917002,4624145756671991113,10462253085653865507,6496726040499538136,9990359996997724602,2485988362073310824,4623809309376552976,13129212003109187116,9799862275317647881,8430927928430842342,11139944301581181063,12817245000217672999,16485429395770845511,11126534453400410691,11297209303713480948,11426498946631230227,3633320113728699593,691358643667079936,15025718204595437670,17612335640383553664,4324266154958713146,14339804617796380823,11616098456204104010,592348234168533649,12699677217590417184,2450803391471829088,1157548309893492736]),
(packedWords [1,37454348284908032,130670811622711446,4614026915200976418,11864336802524103929,6274157220654453532,9515555282774673494,9314277670929446182,6933371344162273488,8196551469797180944,7931261509361313516,1407856736131779362,1462619315345829398,594821648910650370,148057769172664320,17582916348236254208,4490410246795499064,7620118748826971177,3593884341749958702,7650926450421309203,15610709838398761584,17005674800692887872,72480082484017206,4089268592653177374,18971212589608835,16506325169616785952,17015750813680862296,8719184729334935796,11729906705797606791,9495438300811069800,4906818128177398925,10956697147924152945,3947345118549411564,9955405343663318866,3867989889374198272,4611753279871021573,90678130416617184,14411562444757097451,9881113261642536016,1747880655305889823,2923810723835959296,2812692633782453509,7499116116410107158,4037974986315964832,14771842460498278407,488385472936186987,5564200862030767626,56904126536377290,3211367053847958498,8878180981126824502,630636447999076548,10687185218428795415,7823880655436516928,6364258911532324209,2633481128285267081,5022027339983391516,3170579334073296965,5293981703915230851,13924784850594965318,12971493046894137946,5347818192916434596,5659750599571289131,9980001070951221517,132856867944292624,10461601629435691633,1305508403019434797,1664454345007706387,7268836921699223562,6406392480103928835,9676550050898727268,5764889631719948776,8015109139939881882,4867555628515704866,81111579863657728,716421645666494729,15657331876080779440,5477294243940912528,1008931988981619018,1089916305829859852,9417052141815612316,3467427625135247392,9515149577238642857,6637675658791093186,1102680012900952276,42129284823325710,2380198043284807192,17872019201293681302,4180749109875089568,2031774446000855691]),
(packedWords [1,201654932065015813,13970212650958203271,16303813315858031394,8669573947753536051,1469313022837456916,10197091958195836989,356191311197468770,10242802625826671872,5923951540467762272,7211811907073035376,4396903424949063788,234939259926091781,11013908231247128993,13010907021006937600,581106824024097656,13127854650275160640,18016911440861352,1634870516954896391,17122775967480295362,15791058603979408898,15588508932154966088,771016673250738244,180307926149637282,13835930056091245715,12934910792203632649,2386666341614734248,88987689887577438,8792609876814596108,1378121764663594757,16229914230104274196,5218274217323856240,8649879833339473008,939757039704367126,2911041003345819227,770195838801024819,15161373648074048364,6926455434635412352,4905688184509952182,14503570674366382090,11767917665396660500,9401295642850907150,17964968196809176161,5363789459896942644,4193384610710902896,976261114265659072,558446831828744347,12914730314945658909,5299668957699152593,4181457413198275438,7875309210314272925,3796151920419249408,9453312374499049473,15224817941961807792,5045091583992612388,11709430070107031728,2296839835174214358,9358828757159521162,9226843796629882156,8361498212431430083,2666553576495480956,11691679013834883086,9319190484268817920,12414399596749400333,7096324599577253920,5191059274289424596,12502696737435050006,7161814256878392344,4663543407597143424,240554199242518368,5817964075642144104,2103040804580876864,757320640333665605,9223733136563150643,11551941475769648971,16149356637351707296,11729353691407755820,11176502024796533,3377717839134817365,700677098335639043,10380895019806561573,3799826505761262904,230844957467153976,1173935543160174737,1248104726628223516,9235802230018318035,16187084838515677648,590831989046362112,2090732985996933518]),
(packedWords [1,7081555222963922945,686866129888056104,12682152195382916524,7235596457517944137,1518841740952649862,6666190204457596949,12836690503127903594,9405135081571137991,2967880950817718272,8074569516162785524,3722366285033273856,1549445284989309978,11029647586653115136,12706922017223410124,8647779224495128907,2090374554936610896,1015888808725458955,2931955559560643938,4611717307842587466,1666072113517141203,9367698919794417868,1743372916164266075,7250819078524278353,872000809081985,12855583497554167680,12159210746866353136,9659003474453738554,12322156508512030740,10448395155882404357,16734418541219049856,6759936618992128,17733373130435297389,10089178964141724449,1720777008848355333,5884146652889540367,17552310617385543716,3775999875146810224,17663757469255132742,216369710670563653,9225116038472940003,14200109807539585051,17530840051783184053,5787696992443089584,3538230977985495097,9876782378977268368,14448067964231291791,9226843767911363750,2305904446356562626,9034996770831635598,2976476662530971742,9441293080045617758,9512869143017986443,16149066762969747968,17733373134797841680,9801422966462386176,7143430628000545872,5663426469320781083,7164756476436560480,111616103562508529,4334721052707639392,14324727822881734817,11984096701181861176,4936012839048054488,13852910869272366275,11128465151828984169,10415683231075993775,7233203259711687364,9224244037663857905,16318881253955928320,926250722915170961,4334724556947198914,3893872824355398883,1607846777264404,11275191690894000526,1289463410135695363,9518927668714880121,9732384375043686446,2756792509901469250,448369944401382537,16231551717301184710,12793055780358196889,15132100145162994309,1697410232705145909,10435502510371848482,365011586518234073,654482374705590736,2884926818975419540,222191957295618060]),
(packedWords [1,7107375337479269009,14481324634602256528,16379029725602056006,581530146125971754,3820460827719286828,14321494172712828984,3568586103934434600,4796512825692785536,10969143071382373584,2311570228800487468,4325866107422964001,270578331148496935,13959263292319355015,11529318450382909074,3792453446236330227,1297775878473778842,15079443178252264725,10340265660818944284,2885860755453248387,9242556455461750096,1730957690326163600,1491202939023343672,7251592535701753870,15623045435713390210,6957518543107999404,4125184371503845553,14195389474133533282,5638524365260718104,10520536562146118400,14130279767953506632,18091533925117637090,3026433668855014876,9730572731522490446,2431957738456089044,11007665454086466868,15021842911871184360,8099160990756985553,4334517966680940560,8235747949832060012,10665117799921331304,5563105023404552201,4094336260339929062,7252343519629780004,10988800684987553850,3694117563618442824,5206742811003685937,5767496216707533792,10957002541451706600,1533089695426274582,3765420089781360,9327144059206117987,9956332990852390339,6562878944325339472,12250636180633814469,8864861693554012190,549870459753479169,5258817130597689626,13924019351728885169,6947367780859544891,4838310279924187142,8287011661888357289,249541098316250211,951498683606648656,8733042902921576448,3461087548922012800,4433343282608646709,46299923657933474,13835528731182773977,446436094174896801,8965004535161051368,1442463409487709770,111983111851527192,3581113990976137729,11572005301661124480,3103602362234740032,597925318862425241,5008003274533104045,1720380488868328566,1238620866722940289,10394893985708638980,14412816643626354384,13267253895961354810,1442015087679387669,12836107799658962178,9265340956187609408,3583459579248870150,3915183268979097652,1369288178964951045]),
(packedWords [1,18156321465666560,155408275309112072,13959575852920562498,6661960953061902129,3465628526332793728,4198507673836876898,446131367062877715,165621850562633987,17914303659587864577,17926800145787290173,10665652283537381639,63134082221355047,11000253197167365253,4637055612453207072,2657968211256771136,4279337515863253192,7388042218273000477,838399814752293636,16501228086963606857,7564097672651117666,3033113270827368592,1491201822009960488,507943611500213953,9973407303619397019,5767638326888109004,6075930392416798617,808681339940339720,6305164922514848791,2117142701972068895,449464963766683544,17312411333458855382,4470883044172203540,1008931112338358273,4332867887331176960,9244137413461970947,11680728045855068512,111518315950130017,13053796668104184128,1207659617971077174,1686319750265204785,16512652097892663552,11025776168227969440,2595570542749656012,2595114081782632550,7179023875317092457,13997888981517699,3486004685451495234,9819731338293811368,11823111965151756980,11692253413726633111,1715894056230435585,9248169885340936194,6936438707053101264,5477178633061801985,10090898721698175820,3244395800507592901,6495112505682566708,17769603240971469828,2018601521565925529,7508880623222652940,2958138461592665089,1999725812398950150,14346216626189258757,1192718631239254563,3748262258402279833,10269351427558909963,342330890266229857,9847127420152318760,12710860299160136384,111518315950130017,8589632295961379458,4558328919816426914,3775868987031172615,9685104316327009806,8765149603932419174,11156473704740307560,6991047111480727552,1452961557023988833,9252756513571210673,16507381505789349810,1213355897296162225,13201915295264129670,4382946330207979538,186400227751245061,63492951437526727,11065402844791681552,775908148489076812,2095408449436484376]),
(packedWords [1,3497124475346942996,13983801187123141403,11568635298247542656,12217708064031326512,2189805056014426184,745600911004980271,9403640031620372067,6987360285488972104,18091522931876432899,13979822161377453188,10376300345353396284,1486918470406784515,14416305119183534468,4711358986248126493,5299108964449589426,9036944504442193682,1081366065608854535,10737111577191777024,2110369858800848457,15149589648710468144,2173354437850521828,9801699072711234424,8052912819942103752,2037944832971841299,15087623901086425447,2336414329533958896,1027638854897762406,7980484187407543531,923396317052570399,1030285628149633,17476535854642528262,3469895661900030012,7608112877429399593,7179468519656984077,123966649860625713,13837368679375243552,5769853641642770752,4063552862939045956,2684893097406262362,11507625113086007814,11642983166956537752,17477063626528297489,10953112953902597204,13934370129936561,4062313287920991755,293060584455035654,12685608311011475587,6341509387841362216,17520797194108743776,14323004913408719901,729894054466733592,884957539399916995,9344152843977235665,10952765440353060104,11386104450939729972,540504034108244008,6047349367486391307,6955250253034120138,3171402075598750986,9047874316623200610,18014480531465480,9930837656135211106,9525116005768892737,74028911415005776,2752198040527840124,4157281150953658457,7170588608337861232,524813459229609612,4667452439310247618,6938231758961411104,9156816985089564928,4546692675566624844,9890220109648174929,7106680424694819142,3608538640354547698,11873683281059671144,5444431137560125670,2739046575005293168,524813459229609612,4667452439310247618,6938231758961411104,9156816985089564928,4546693027437105223,12862421581763827530,7123678661859919109,2884860126130540707,4638229715351667853,1851631381646985545]),
(packedWords [1,10899806936357667183,9581578714957480011,11618756265133342738,16452355738854457344,11643800582611224124,12913347628452239,2656590908927587,11529878095877245528,16717384042922837606,4179346006368526693,10232188704949133372,7169730953781932054,199033595243810693,1198739253726811104,6344219132068130232,3460467021677468006,4237151792040935131,14641717229828702358,185793835600314373,987698580923514881,4840320015402442752,5754291226820188954,5269214117000902,9223549841558488753,11529259462353823498,3170636423023414450,10016021320522956880,11727379796725045509,2931844335300827442,7650490110929154953,13441837612034002129,15466135191788512048,8442191021745129519,426201494200224298,4992955969396392844,7092222458778269795,1209542711329135640,4758134559159626622,3514534539606553024,9281948118319071415,11569767408675679899,17924358583898617835,8513426976088790753,13727376484803281788,13195599711206113645,11229929204687306807,12352816328209006614,15113107631815966725,13073669480837066753,7826051848318102528,3993397755429685248,711914158045830547,16188228580454570595,6658727362268839976,370245149068599670,3316259805341944516,9223545847780737792,7110057926750637377,8981610539879057440,1378222021028495420,2252433386218093590,18484992716838152,2408433573810670785,9344695734152638882,14988413529860898981,10268559314323175464,507943611500213922,13974688425623970572,442478769699951776,2306290167822239842,1875998473380209772,7962980082631389217,10444146660135234846,4670289612434459404,7514822093344934918,4056479616381272185,10304344439916666921,7178825847008181770,126985902875053480,12896637531538007072,1481597558961739968,11400161655531778258,1694031003959547987,607994760915352332,13894759356728477315,4217680032489178274,6635433824082838400,14810622030335969765]),
(packedWords [1,3153610658878107149,4918170556426103040,7125324129629652704,2393681630922707834,7953075472306554548,1100303972836951156,10524976286596611426,2312686984352772099,3523516277825470560,8364603153661206648,13297020510450745981,550861409451330108,10049828759852554755,8315906059276256385,10107218448935583840,5836676061161862896,1966859859345572869,10007062267175113984,185079369787115408,2430902061522986773,17760940367454167224,685569972768174245,3324769231597274199,13846803186741450635,12822937297192299040,2306276149991490577,313634903923343914,6091506567811698850,1959096673633843714,24791269836594373,12201135537353329232,55734111220490284,7710215493717961043,2603212899932568065,175996715818650627,14318151625264014368,8671414313595028041,5848561609580011588,5407170195654205470,3999942007923467790,4780756349744851845,2882412655944766755,8797719234988344452,1083926403751421952,7134177522485523532,4933722003324818435,17457154234777666498,13283653536498812201,1441165494666642008,993432609969226752,716894892819234567,17123043674318990282,7657083638249986802,450601030667069108,11760454229860641197,2893854904261367403,5332896845167416474,15166593141835846886,13014448134701400961,8729960907934793952,11406396535857619968,2842591933847210240,708396182240797248,31611946278532245,1297058311184952605,4935946156309710991,1291583116297718346,5587603743538433938,8515966046833480676,10743814442756179240,4037209420756294550,1640114166276720227,10444598267164532665,8294653198745468974,4656475191278403593,9523222505786204160,5826656667187091456,1455520872445396480,359377269123206706,2306177557781680588,9799843893820327560,15088255032724419090,6113935563868503144,938510140757288217,16374402699640402114,15013422396399995889,17749980222303199892,2991857167373766078]),
(packedWords [1,1964062375697980980,14963478115254308104,12785786985835737155,14367662745944792,13332345379486195724,7836333733763738823,351637217801175559,9407023468605644634,2547456320188626065,4768827465211224660,11061035693550606579,307912489157486099,9259443777698284546,9389578102141158082,9511646215378732280,17007076466020708928,5206166346320490612,10277621511512226330,14016502762639084813,15035585261006030610,4921521421567689032,288285240207333774,1461079597058659331,182609172893552005,17293997778591683553,12697914130256415505,6996517977610543104,9944934269243641094,9225096918270677530,13836448484119427904,14420869612948462688,1340820076760149,9885648434789587323,3585094160919738880,13844151070676783379,4787372893841593185,8957668052650688608,5837933163787735364,5606703647325576,9949269965829832808,10223233319570114433,16147118418956518689,17300533919370707581,9837769179234187563,2955998099100698665,4620779033821991168,358829033428836897,12986141621325382665,9957781021406175660,56180650063761837,271942272154076436,94617400735566082,10383618087756694464,3173632323619520904,4973838829070293026,1099371253490253983,6543796314835295494,15199663889925277094,14992765396246397720,5915091598357651544,2864773371623744518,364792254240406547,17024792429557063296,2902014572521489888,1735085013453717684,6523235612147931344,1450511134332428842,5208413311265676809,17735768294699771873,13858568102415499921,3820988518962573336,1459475422935877672,1455182194746719575,14677431485787716499,4234325569555662144,3750167704502510704,11964535966468948008,2659526073484827209,5667949560040541595,10457358688161311616,577758592070322672,1478122675888364,2324518356027319356,526939240489558561,9631146344492302598,5796132763201569729,4522847989937481916,8935149541301389448]),
(packedWords [1,3107501768944177664,4220792464231112212,1208133787951636640,111060450090879056,650569986309747486,2054961450107287878,11093832660793515023,162130265505672456,17870847538781196802,8935144238388265480,4541687019738634395,1523382500163905046,9288991990479168049,1393878440237400160,9865313128609387488,14852731836396261612,2684896105463908392,1455034599139718918,4617487101411996484,16278334152723007377,1598293329860289688,72219823542786159,2597272180397988355,182506921529719173,11545620034474567820,4960188121347065769,1301893957827043464,2973320195898733986,3535676252427081065,2373461875916184322,7523544656419435664,8669503335491036512,4650708374302761162,693967776170239488,4220792464231112211,11707195203957300833,11830691322652772672,9303630515881123848,6289727104718510081,41530753230119437,16465292312491360704,1738959696222618912,14135397666674524248,10419976674794950668,730436691574208023,13835758893125357447,295578425935071268,4327548917921536136,11604017227908726960,291863983160444972,11308840349322472199,14038857532959633411,3523516265812626368,581952985254609256,8504871977102222170,1270384627866927300,4864864441935185670,15048262759607108516,9511613297031054032,576570483115885396,3567643725998018562,729642980380521478,16261479096300888198,28735325491889585,8217946689389396216,1231665583251624044,108473919718158879,9525215467546141440,18584280817074786,1481692732886976353,2243956825448240776,15463250564923556865,1378104201473279488,207300870320827587,12875267560172489361,11676369356225037012,760651722648551519,560162526882668584,4620714179808985487,3672231958053788480,1756264976975005976,17006190332623472308,14127062737259441243,1270320956848517393,11963917990630131015,3484404166131942368,2455167271267139648,11212958818700104]),
(packedWords [1,983755368011200522,4641068415347346441,3575308091165446595,3474254442662577352,10674974775686385700,1351082625005156370,9228663172641159477,7162071486896807372,13914197776857633618,18308469560658944028,1953541891568318533,279641554491042386,14677374328867392402,4757576135716382757,1743899111350632608,7870042944089604178,235059175359668297,10155720655614021145,9347291467591067204,11612821910648423537,6486452678527819777,4517462630843109665,810649625967155211,380641203422502529,11625498741100514049,8943869723893940824,13043172449036804114,8178537065091631113,9822984238109558274,14097550542503168065,6917616629161919504,13709393055833833992,8902968860513188132,2334241876623917649,9455641679965249545,8144231066510363748,5503972144896524664,9516073269514920192,4847905753979462688,324650605772031765,11549522476161221912,9344130869861613760,11687057466614096044,7496965136025233523,6198540201714215,13918713465476753548,3546047900203817474,11854748698376634416,2672750297646055492,2703400459422400830,12988546461621926421,2899360514391414274,17887750453440909200,18167946304766945048,3501128596459650,676806845734587397,9748357108436543833,8512019956969516930,616872281055118120,22426814010016388,7043937745429070976,1553750714863865382,6976193555903546564,2910750613714798067,2169755015795818640,2957793164217633033,4674749643902525548,14289939221654026880,12780091496816452065,308074383397689513,12468680713460613902,5803592842404596774,9646727997362274538,5558740479616930185,16230983789704446770,9088405335646931445,9987525197124115271,468528325222028329,14292236235683960203,17386738472114391777,9872875752914077041,3757972620902674742,1713347164450759812,9737112494965539126,7144969610827013440,3469204931721200448,44853627953390248,4648330671889582336]),
(packedWords [1,6929628131235102800,4612553954657910147,13929825605654304549,2026059425002750828,10110371126653026642,4775293619294742719,27413101238818820,11529275281994210817,16249576800631459424,13127501982245847477,13549660442695677976,2747381156408197278,10063327499014158730,9398533315787888608,7800522764697944192,6341284364017516716,1261537478022956050,9300601844201435403,16167922873038150401,2352863074961719872,9661066828483405448,2450276343947962612,1900554688836685369,9428586060674001024,7012689328478880576,8359272926799216936,1015526996548190414,558877770982131724,76562036777577518,9291107550295516234,8699588477149708672,4471019188310754688,1333769323173210219,1478572415018788361,13848903161004955799,2326676842513304544,6923018134631088401,1595083515236962362,2072447602122579014,990802956234269218,14149283647173215331,16748047978572742912,3173282539084079128,2203336091258366255,333341139601390445,5577733551862586881,8106479449167910218,12742524273945215802,18254990090407399536,961502105057309,1932675360149318663,432367563587002049,9907078053840388771,8360369764585243732,1333068711070310437,497030803752508,14438938622565083810,2308191049581748038,18160627112892515392,2892690006663786646,3261617805518213161,878542957543184943,9369896882278500993,13835145606381669712,6497218959468298964,4144895204627058975,2594258724000366751,5456137351921454214,9350685608971667939,5188320574333927689,9457946280008114282,1514714736294387871,107797304883726,2413022872538590531,10957831153685957681,3906944526447879204,1333070963289473025,3199113402166281224,1022924046038467344,16582611719332759200,16811670991856568401,11542486891972084294,1008824011863628803,9467564773316510979,16248005728588270916,6979740795774599538,5206383035391935748,11747202434987298836]),
(packedWords [1,712989396434962967,14265159518535812864,3458771952975488064,14148763361076445265,16005062501847138650,2956569703843323904,9309998178219072531,11797198472065717824,13258704832853874496,1595476895624799436,195010469314574,27967931538213386,58601800290537876,11550059865089115200,6919223444319649968,434034420650935016,2882506849094004758,9223612191493356802,9598323094168929100,639237785112187906,9374745652150812752,3935021472044802089,117529265391634470,331242196786233224,16255773108761074914,7226608963906158864,5806249526579214,2841150937373696,1463700680257044487,6917673613420217793,8198242783048860096,6630494951597727772,612494110577655825,1191911426629120,4105049858892365824,8079000640283289509,45183822069892496,1444994675164852472,738705113561995362,684870622068114447,16300891030998238023,4078311298459238640,4036422703012552844,1914153047291736064,171721801188387523,13874120627240375821,16256353912745766784,355949779182174489,14123612890443362526,1711420653025889488,9390036027654544144,4938225038088208408,12151945173705954241,14125259000030372680,9154096104336689321,712989396320019092,9491694883155744780,57484129405632578,1446091508957610257,11602574756355769898,7674205272174396443,10898847443068196868,4924839574449758017,16180337799348781698,3461166607812174004,2161991707238146830,982009030269486133,13893991900026243073,6950264514339347778,16441109730237269360,434075219590787186,7620118748868920327,9225107242707086735,9291103613135095424,17887734777314682784,8241310314694714496,1261014674917324862,2612483659939205128,9281950734505478016,444383297125156096,9803494096240066848,4323469203779276830,630636443634670693,9480143506508376581,7151821258902869441,15052169324808208640,3170957074725676592,15240237497737840701]),
(packedWords [148126309590024192,633335877468268,27149145408600576,5055291683382593536,2504565167473623072,290904869634605057,576570840930320910,37638490632238083,9637707600759358759,7063898214691897542,4621538192402415648,289286010477477920,148126524522897408,5719598031033075712,6760914191126016,4611687393238450304,60235649682128936,2895498485384290414,1747502556816491673,9223438101141005580,4619577244305458048,1733888880598843729,7643255493758263440,1585882872656982020,3377726211910296145,14724585115067089795,11533719745258742272,2619548315510964408,2233798856412733456,3102972069560756480,9457574648241236289,16262657136857973824,1155458628694835296,3900259668924317736,3423157932548194412,37753355282417769,13866636029300050068,7043687289377990752,11581290459615969552,216186526907371632,11424902227029064717,9809565705892288768,16261372405565752322,13836786764721030304,13981639413985501240,109071965793841260,5719615711261778477,4659342427055228160,1163749772277384066,8392178836649298160,16576448512808579146,198580597710143490,9259427301817886808,14461265166724899789,9235206081582697057,7350444929250026392,3283424381107603625])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨3, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨3, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end Donor.Helpers

theorem Donor : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577772256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213016027577772256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨Donor.Helpers.upperHalf, Donor.Helpers.lower_0⟩
end PEqualNP.Outside.V_meta_98778__k9_aux.Seed1
namespace PEqualNP.Outside.V_meta_98778__k9_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f7 := (fun x : Fin 7 → Bool => (18446744073709486080 * 2^64 + 18302853190032293888 : ℕ).testBit (tableIndex x))
def middle := (fun x : Fin 7 → Bool => (18446742978234990592 * 2^64 + 18446742977966555136 : ℕ).testBit (tableIndex x))
def lo := (fun x : Fin 6 → Bool => (18446742977966555136 : ℕ).testBit (tableIndex x))
def loPerm : Fin 6 → Fin 6 := ![4, 5, 3, 0, 1, 2]
theorem loLower (t : ℕ) (C : HasCircuitSize 6 lo t) : 7 ≤ t := by
  have moved := TransferRelabel.relabel_size loPerm lo t C
  have eqn : (fun x : Fin 6 → Bool => lo (x ∘ loPerm)) = (fun x : Fin 6 → Bool => (17213016027577770208 : ℕ).testBit (tableIndex x)) := by
    funext x
    exact (by decide +kernel : ∀ y : Fin 6 → Bool, lo (y ∘ loPerm) = (fun x : Fin 6 → Bool => (17213016027577770208 : ℕ).testBit (tableIndex x)) y) x
  rw [eqn] at moved
  have floor := Seed0.Donor.2 t moved
  omega
def hi := (fun x : Fin 6 → Bool => (18446742978234990592 : ℕ).testBit (tableIndex x))
def hiPerm : Fin 6 → Fin 6 := ![4, 5, 3, 0, 1, 2]
theorem hiLower (t : ℕ) (C : HasCircuitSize 6 hi t) : 7 ≤ t := by
  have moved := TransferRelabel.relabel_size hiPerm hi t C
  have eqn : (fun x : Fin 6 → Bool => hi (x ∘ hiPerm)) = (fun x : Fin 6 → Bool => (17213016027577772256 : ℕ).testBit (tableIndex x)) := by
    funext x
    exact (by decide +kernel : ∀ y : Fin 6 → Bool, hi (y ∘ hiPerm) = (fun x : Fin 6 → Bool => (17213016027577772256 : ℕ).testBit (tableIndex x)) y) x
  rw [eqn] at moved
  have floor := Seed1.Donor.2 t moved
  omega

theorem middleLower (s : ℕ) (C : HasCircuitSize 7 middle s) : 9 ≤ s := by
  have dep : ∃ x : Fin 7 → Bool, middle (Function.update x (Fin.last 6) (!(x (Fin.last 6)))) ≠ middle x :=
    ⟨(fun j => (28 : ℕ).testBit j.val), by decide⟩
  have nc : ∀ b : Bool, ∃ x y : Fin 6 → Bool, middle (Fin.snoc x b) ≠ middle (Fin.snoc y b) := by
    intro b
    cases b
    · exact ⟨(fun j => (0 : ℕ).testBit j.val), (fun j => (14 : ℕ).testBit j.val), by decide⟩
    · exact ⟨(fun j => (0 : ℕ).testBit j.val), (fun j => (14 : ℕ).testBit j.val), by decide⟩
  obtain ⟨b,t,drop,small⟩ := DoubleElim.gate_elim_two 6 middle s dep nc C
  cases b
  · have e : (fun x : Fin 6 → Bool => middle (Fin.snoc x false)) = lo := by
      funext x
      exact (by decide +kernel : ∀ y : Fin 6 → Bool, middle (Fin.snoc y false) = lo y) x
    rw [e] at small
    have floor := loLower t small
    omega
  · have e : (fun x : Fin 6 → Bool => middle (Fin.snoc x true)) = hi := by
      funext x
      exact (by decide +kernel : ∀ y : Fin 6 → Bool, middle (Fin.snoc y true) = hi y) x
    rw [e] at small
    have floor := hiLower t small
    omega

def rawPerm : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
theorem lower (t : ℕ) (h : HasCircuitSize 7 f7 t) : 9 ≤ t := by
  have moved := TransferRelabel.relabel_size rawPerm f7 t h
  have e : (fun x : Fin 7 → Bool => f7 (x ∘ rawPerm)) = middle := by
    funext x
    exact (by decide +kernel : ∀ y : Fin 7 → Bool, f7 (y ∘ rawPerm) = middle y) x
  rw [e] at moved
  have floor := middleLower t moved
  omega

def upperCircuit : Circuit := ⟨[
  ⟨.or,[3,6]⟩,
  ⟨.or,[2,6]⟩,
  ⟨.and,[4,8]⟩,
  ⟨.and,[0,4]⟩,
  ⟨.or,[1,6]⟩,
  ⟨.or,[10,11]⟩,
  ⟨.and,[5,12]⟩,
  ⟨.or,[9,13]⟩,
  ⟨.and,[7,14]⟩],15⟩
theorem upper : HasCircuitSize 7 f7 9 := by
  refine ⟨upperCircuit, ?_, by decide, by decide +kernel⟩
  simp [upperCircuit,FanInTwo]
end PEqualNP.Outside.V_meta_98778__k9_aux
theorem PEqualNP.Outside.V_meta_98778__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446744073709486080 * 2^64 + 18302853190032293888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18446744073709486080 * 2^64 + 18302853190032293888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_98778__k9_aux.upper, PEqualNP.Outside.V_meta_98778__k9_aux.lower⟩
