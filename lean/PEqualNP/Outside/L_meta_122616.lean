import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122616_aux.GateRestriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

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
variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs (x y : Fin n → Bool) :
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

abbrev Stat := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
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
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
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

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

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
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => (Sum.inr i.val : Stat)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr i.val : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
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

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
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
      (acc.1.getD C.output (Sum.inl false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Sum.inl false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length ≤ s := by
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
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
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
theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]
theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
end PEqualNP.Outside.L_meta_122616_aux.GateRestriction

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Wire := Bool × ℕ
def zero : Wire := (false,0)
def flip (a : Wire) : Wire := (!a.1,a.2)
def combine (d a b : ℕ) : ℕ :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
def opIndex (a b : Bool) : ℕ :=
  if a then (if b then 1 else 3) else (if b then 2 else 0)
def meet (a b : Wire) : Wire := (a.1 && b.1,combine (opIndex a.1 b.1) a.2 b.2)
def join (a b : Wire) : Wire := flip (meet (flip a) (flip b))
def read (j : ℕ) (a : Wire) : Bool := a.1 != a.2.testBit j
lemma read_zero (j : ℕ) : read j zero=false := by simp [read,zero]
lemma read_flip (j : ℕ) (a : Wire) : read j (flip a)=!(read j a) := by
  cases a with | mk s a => cases s <;> cases h : a.testBit j <;> simp [read,flip,h]
lemma read_meet (j : ℕ) (a b : Wire) : read j (meet a b) = (read j a && read j b) := by
  obtain ⟨s,a⟩ := a;obtain ⟨t,b⟩ := b
  cases s <;> cases t <;> cases h : a.testBit j <;> cases g : b.testBit j <;>
    simp [read,meet,combine,opIndex,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,h,g]
lemma read_join (j : ℕ) (a b : Wire) : read j (join a b) = (read j a || read j b) := by
  simp only [join,read_flip,read_meet];cases read j a <;> cases read j b <;> rfl

def gate (w : List Wire) (g : Gate) : Wire :=
  let arg := fun i => w.getD i zero
  match g.op,g.inputs with
  | .not, xs => flip (arg (xs.headD w.length))
  | .and, [] => flip zero
  | .or, [] => zero
  | .and, [i] | .or, [i] => arg i
  | .and, i::j::_ => meet (arg i) (arg j)
  | .or, i::j::_ => join (arg i) (arg j)
  | _,_ => zero
def execute (gs : List Gate) (w : List Wire) : List Wire :=
  gs.foldl (fun w g => w++[gate w g]) w
def boolRun (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma read_get (j : ℕ) (w : List Wire) (i : ℕ) :
    (w.map (read j)).getD i false = read j (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h : w[i]? with
  | none => exact (read_zero j).symm
  | some a => rfl
lemma gate_read (w : List Wire) (g : Gate) (legal : g.op ∈ ({.and,.or,.not} : Set GateOp) ∧ g.inputs.length ≤ 2) (j : ℕ) :
    read j (gate w g) = g.op.eval (g.inputs.map fun i => (w.map (read j)).getD i false) := by
  simp_rw [read_get]
  obtain ⟨op,xs⟩ := g
  obtain ⟨ops,len⟩ := legal
  change op ∈ ({.and,.or,.not} : Set GateOp) at ops
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ops
  rcases ops with rfl|rfl|rfl <;>
    rcases xs with _|⟨i,_|⟨k,_|⟨h,rest⟩⟩⟩ <;>
    simp_all [gate,GateOp.eval,read_flip,read_meet,read_join,read_get,read_zero,List.getD_eq_default]
lemma execute_read (j : ℕ) (gs : List Gate) (w : List Wire) (legal : ∀ g ∈ gs,
    g.op ∈ ({.and,.or,.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (execute gs w).map (read j) = boolRun gs (w.map (read j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gate w g])).map (read j) = boolRun gs (_++[_])
    rw [ih _ (fun v hv => legal v (.tail _ hv))]
    simp [gate_read w g (legal g List.mem_cons_self) j]

def counted (g : Gate) : Bool := match g.op with | .not => false | _ => true
def reps (w : List Wire) := w.map Prod.snd
def simple (w : List Wire) (z : ℕ) := z=0 ∨ z∈reps w
def priced (w : List Wire) (paid : Bool) (z : ℕ) := simple w z ∨
    (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a≠0 ∧ b≠0 ∧ a≠b ∧ z=combine d a b)
lemma get_simple (w : List Wire) (i : ℕ) : simple w (w.getD i zero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a,List.mem_of_getElem? eq,rfl⟩)
lemma combine_eq_cases (d a b : ℕ) (hd : d<4) (h : a=0 ∨ b=0 ∨ a=b) :
    combine d a b=0 ∨ combine d a b=a ∨ combine d a b=b := by
  rcases h with h|h|h <;> subst_vars <;> interval_cases d <;> simp [combine]
lemma made (w : List Wire) (d : ℕ) (a b : Wire) (hd : d<4) (pa : simple w a.2) (pb : simple w b.2) :
    priced w true (combine d a.2 b.2) := by
  by_cases h : a.2=0 ∨ b.2=0 ∨ a.2=b.2
  · rcases combine_eq_cases _ _ _ hd h with e|e|e
    · exact Or.inl (Or.inl e)
    · apply Or.inl; rw [e]; exact pa
    · apply Or.inl; rw [e]; exact pb
  · push Not at h
    exact Or.inr ⟨rfl,d,hd,a.2,pa.resolve_left h.1,b.2,pb.resolve_left h.2.1,h.1,h.2.1,h.2.2,rfl⟩
lemma op_lt (s t : Bool) : opIndex s t < 4 := by cases s <;> cases t <;> decide
lemma gate_priced (w : List Wire) (g : Gate) : priced w (counted g) (gate w g).2 := by
  obtain ⟨op,xs⟩ := g
  cases op with
  | and =>
    rcases xs with _|⟨i,_|⟨j,t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made w _ _ _ (op_lt _ _) (get_simple w i) (get_simple w j)
  | or =>
    rcases xs with _|⟨i,_|⟨j,t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made w _ _ _ (op_lt _ _) (get_simple w i) (get_simple w j)
  | mod _ | maj => exact Or.inl (Or.inl rfl)
  | _ => exact Or.inl (get_simple w _)

end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Good (m a : ℕ) := ∀ i<m, a.testBit i ≠ a.testBit (m+i)

inductive Live (m : ℕ) : ℕ → Finset ℕ → Prop
  | done {a} (hg : Good m a) (nonzero : a≠0) : Live m 0 {a}
  | step {k U a b d} (hd : d<4) (ha : a≠0) (hb : b≠0) (diff : a≠b)
      (fresh : combine d a b ∉ insert a (insert b U))
      (next : Live m k (insert (combine d a b) U)) :
      Live m (k+1) (insert a (insert b U))

lemma liveNonzero {m k S} (h : Live m k S) : ∀ a∈S,a≠0 := by
  induction h with
  | done hg hn => simpa using hn
  | @step k U a b d hd ha hb ne fresh tail ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hb
    exact ih x (Finset.mem_insert_of_mem hx)
lemma liveSize {m k S} (h : Live m k S) : S.card≤k+1 := by
  induction h with
  | done hg hn => simp
  | @step k U a b d hd ha hb ne fresh tail ih =>
    have z : combine d a b ∉ U := fun m => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
    rw [Finset.card_insert_of_notMem z] at ih
    have u := Finset.card_insert_le a (insert b U)
    have v := Finset.card_insert_le b U
    omega
lemma combine_congr_bits (d a b i j : ℕ) (p : a.testBit i=a.testBit j) (q : b.testBit i=b.testBit j) :
    (combine d a b).testBit i=(combine d a b).testBit j := by
  rcases d with _|(_|(_|d)) <;> simp [combine,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,p,q]
lemma liveSeparates {m k S} (h : Live m k S) (i : ℕ) (hi : i<m) :
    ∃ a∈S,a.testBit i≠a.testBit (m+i) := by
  induction h with
  | done hg hn => exact ⟨_,Finset.mem_singleton_self _,hg i hi⟩
  | @step k U a b d hd ha hb ne fresh tail ih =>
    obtain ⟨x,hx,dist⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl|hx
    · by_cases v : a.testBit i=a.testBit (m+i)
      · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),fun u => dist (combine_congr_bits _ _ _ _ _ v u)⟩
      · exact ⟨a,Finset.mem_insert_self _ _,v⟩
    · exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),dist⟩

lemma pull {m k S w z p} (h : Live m k S) (op : priced w p z)
    (sub : ∀ a∈S, a∈reps w ++ [z]) :
    ∃ l T, l ≤ k + p.toNat ∧ Live m l T ∧ ∀ a∈T, a∈reps w := by
  by_cases needed : z∈S
  · by_cases available : z∈reps w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a∈reps w ∨ a=z) with old|rfl
      · exact old
      · exact available
    · rcases op with easy|⟨rfl,d,hd,a,xa,b,xb,na,nb,ab,rfl⟩
      · rcases easy with e|e
        · exact ((liveNonzero h z needed) e).elim
        · exact (available e).elim
      · let g := combine d a b
        let U := S.erase g
        have tail : Live m k (insert g U) := by change Live m k (insert g (S.erase g)); rw [Finset.insert_erase (show g∈S from needed)]; exact h
        have old (x : ℕ) (hx : x∈U) : x∈reps w := by
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
          have h' : x∈reps w ∨ x=g := by simpa using sub x mem
          exact h'.resolve_right ne
        have fresh : g ∉ insert a (insert b U) := by
          intro eq
          rcases Finset.mem_insert.mp eq with e|h'
          · exact available (show g∈reps w by rw [e];exact xa)
          rcases Finset.mem_insert.mp h' with e|u
          · exact available (show g∈reps w by rw [e];exact xb)
          · exact available (old _ u)
        refine ⟨k+1,insert a (insert b U),by simp,Live.step hd na nb ab fresh tail,?_⟩
        simpa using And.intro xa (And.intro xb old)
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have ne : a≠z := fun e => needed (e ▸ ha)
    simpa [ne] using sub a ha

lemma extract {m out} (hg : Good m out) (hn : out≠0) (gs : List Gate) (w : List Wire)
    (found : out∈reps (execute gs w)) :
    ∃ k S, k≤gs.countP counted ∧ Live m k S ∧ ∀ a∈S, a∈reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0,{out},by simp,Live.done hg hn,by simpa [execute] using found⟩
  | cons g gs ih =>
    obtain ⟨k,S,lim,h,sub⟩ := ih (w++[gate w g]) found
    have sub' : ∀ a∈S,a∈reps w ++ [(gate w g).2] := by simpa [reps] using sub
    obtain ⟨l,T,cost,ht,raw⟩ := pull h (gate_priced w g) sub'
    refine ⟨l,T,?_,ht,raw⟩
    cases e : counted g <;> simp [e,Bool.toNat] at cost ⊢ <;> omega

def separation (m a : ℕ) := a ^^^ (a >>> m)
def cover (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::t => separation m a ||| cover m t
def full (m : ℕ) := (1 <<< m)-1
def enough (m c : ℕ) := (c &&& full m) == full m
lemma coverBit (m i : ℕ) (v : List ℕ) : (cover m v).testBit i=true ↔
    ∃ a∈v,a.testBit i≠a.testBit (m+i) := by
  induction v with
  | nil => simp [cover]
  | cons a t ih =>
    simp only [cover,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons,separation,Nat.testBit_xor,Nat.testBit_shiftRight]
    cases v1 : a.testBit i <;> cases v2 : a.testBit (m+i) <;> simp [v1,v2] <;> aesop
lemma enoughLive {m k S} (h : Live m k S) (v : List ℕ) (rep : v.toFinset=S) : enough m (cover m v)=true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have bit : (full m).testBit i=decide (i<m) := by simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  by_cases hi : i<m
  · have ⟨x,hx,good⟩ := liveSeparates h i hi
    have xc : x∈v := List.mem_toFinset.mp (rep ▸ hx)
    have mark := (coverBit m i v).2 ⟨x,xc,good⟩
    simp [mark,bit,hi]
  · simp [bit,hi]
end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

def save (keep : Bool) (a : ℕ) (rest : List ℕ) := if keep then a::rest else rest
def without (v : List ℕ) (a b : ℕ) := v.filter (fun x => x != a && x != b)
def optionStep (m fuel : ℕ) (go : List ℕ → Bool) (rest : List ℕ) (n cv a b z : ℕ) (ka kb : Bool) : Bool :=
  let len := 1+n+ka.toNat+kb.toNat
  len ≤ fuel+1 && enough m (((separation m z ||| cv) ||| (if ka then separation m a else 0)) |||
    (if kb then separation m b else 0)) && go (z::save ka a (save kb b rest))
def gateStep (m fuel : ℕ) (go : List ℕ → Bool) (v rest : List ℕ) (n cv a b z : ℕ) : Bool :=
  z != 0 && !(v.contains z) &&
  (optionStep m fuel go rest n cv a b z false false || optionStep m fuel go rest n cv a b z true false ||
   optionStep m fuel go rest n cv a b z false true || optionStep m fuel go rest n cv a b z true true)
def pairStep (m fuel : ℕ) (go : List ℕ → Bool) (v : List ℕ) (a b : ℕ) : Bool :=
  if a<b then
    let rest := without v a b
    let check := gateStep m fuel go v rest rest.length (cover m rest) a b
    check (a &&& b) || check (a ||| b) || check (a ^^^ (a &&& b)) || check (b ^^^ (a &&& b))
  else false
def anyGate (m fuel : ℕ) (go : List ℕ → Bool) (v : List ℕ) : Bool :=
  v.any (fun a => v.any (fun b => pairStep m fuel go v a b))
def terminal (m : ℕ) (v : List ℕ) := v.any (fun a => enough m (separation m a))
def search (m : ℕ) : ℕ → List ℕ → Bool
  | 0, v => terminal m v
  | fuel+1, v => terminal m v || anyGate m fuel (search m fuel) v

lemma surface (m a i : ℕ) : (separation m a).testBit i=true ↔ a.testBit i≠a.testBit (m+i) := by
  simp only [separation,Nat.testBit_xor,Nat.testBit_shiftRight]
  cases a.testBit i <;> cases a.testBit (m+i) <;> decide
lemma ends {m a} (h : Good m a) (v : List ℕ) (mem : a∈v) : terminal m v=true := by
  apply List.any_eq_true.mpr;refine ⟨a,mem,?_⟩
  apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro i;rw [Nat.testBit_and]
  have e : (full m).testBit i=decide (i<m) := by simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  by_cases l : i<m
  · simp [e,l,(surface _ _ _).2 (h i l)]
  · simp [e,l]
lemma option_ok {m fuel go rest a b z ka kb} (lim : (z::save ka a (save kb b rest)).length≤fuel+1)
    (cov : enough m (cover m (z::save ka a (save kb b rest)))=true)
    (next : go (z::save ka a (save kb b rest))=true) :
    optionStep m fuel go rest rest.length (cover m rest) a b z ka kb=true := by
  have size : 1+rest.length+ka.toNat+kb.toNat≤fuel+1 := by
    cases ka <;> cases kb <;> simp [save,Bool.toNat] at lim ⊢ <;> omega
  have eq : enough m (((separation m z ||| cover m rest) ||| (if ka then separation m a else 0)) ||| (if kb then separation m b else 0))=true := by
    cases ka <;> cases kb <;> simpa [save,cover,Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  simp [optionStep,size,eq,next]
lemma gate_ok {m fuel go v rest n cv a b z ka kb} (nz : z≠0) (fresh : z∉v)
    (which : optionStep m fuel go rest n cv a b z ka kb=true) :
    gateStep m fuel go v rest n cv a b z=true := by
  cases ka <;> cases kb <;> simp [gateStep,nz,fresh,which]
lemma pair_ok {m fuel go v a b d} (ordered : a<b) (hd : d<4)
    (step : let rest := without v a b;gateStep m fuel go v rest rest.length (cover m rest) a b (combine d a b)=true) :
    pairStep m fuel go v a b=true := by
  interval_cases d <;> simp only [combine] at step <;> simp [pairStep,ordered,step]
lemma swapOp (d a b : ℕ) (hd : d<4) : ∃ e<4,combine d a b=combine e b a := by
  interval_cases d
  · exact ⟨0,by decide,Nat.and_comm a b⟩
  · exact ⟨1,by decide,Nat.or_comm a b⟩
  · exact ⟨3,by decide,by simp [combine,Nat.and_comm]⟩
  · exact ⟨2,by decide,by simp [combine,Nat.and_comm]⟩
lemma listNext {v : List ℕ} {a b z : ℕ} {U : Finset ℕ} (rep : v.toFinset=insert a (insert b U))
    (ab : a≠b) (fz : z∉insert a (insert b U)) (nd : v.Nodup) :
    let rest := without v a b
    let next := z::save (decide (a∈U)) a (save (decide (b∈U)) b rest)
    next.toFinset=insert z U ∧ next.Nodup := by
  dsimp only
  have mem (x : ℕ) : x∈without v a b ↔ x∈U ∧ x≠a ∧ x≠b := by
    simp only [without,List.mem_filter,Bool.and_eq_true,bne_iff_ne]
    have e : x∈v ↔ x=a ∨ x=b ∨ x∈U := by rw [← List.mem_toFinset,rep];simp
    tauto
  have nr := nd.filter (fun x => x != a && x != b)
  change (without v a b).Nodup at nr
  have md (x : ℕ) : (x∈save (decide (a∈U)) a (save (decide (b∈U)) b (without v a b))) ↔ x∈U := by
    by_cases xa : x=a
    · subst x; by_cases ka : a∈U <;> by_cases kb : b∈U <;> simp [save,ka,kb,mem,ab]
    by_cases xb : x=b
    · subst x; by_cases ka : a∈U <;> by_cases kb : b∈U <;> simp [save,ka,kb,mem,Ne.symm ab]
    by_cases ka : a∈U <;> by_cases kb : b∈U <;> simp [save,ka,kb,mem,xa,xb]
  constructor
  · ext x;simp [md]
  · simp only [List.nodup_cons,md]
    refine ⟨fun m => fz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)),?_⟩
    have an : a∉without v a b := fun x => (mem _).1 x |>.2.1 rfl
    have bn : b∉without v a b := fun x => (mem _).1 x |>.2.2 rfl
    by_cases ka : a∈U <;> by_cases kb : b∈U <;> simp [save,ka,kb,nr,ab,an,bn]
lemma orderedStep {m fuel n U a b d v} {go : List ℕ→Bool} (hd : d<4)
    (lt : a<b) (nz : combine d a b≠0) (fresh : combine d a b∉insert a (insert b U))
    (rep : List.toFinset v=insert a (insert b U)) (nd : v.Nodup) (lim : n≤fuel)
    (tail : Live m n (insert (combine d a b) U))
    (nextOK : ∀ v : List ℕ, v.toFinset=insert (combine d a b) U → v.Nodup → go v=true) :
    pairStep m fuel go v a b=true := by
  let z := combine d a b
  let rest := without v a b
  let next := z::save (decide (a∈U)) a (save (decide (b∈U)) b rest)
  obtain ⟨r,nu⟩ := listNext (z:=z) rep (Nat.ne_of_lt lt) fresh nd
  have small := liveSize tail
  change (insert z U).card≤n+1 at small
  have length : next.length=(insert z U).card := by rw [←r,List.toFinset_card_of_nodup nu]
  have bound : next.length≤fuel+1 := by omega
  have coverOK := enoughLive tail next r
  have ok := option_ok bound coverOK (nextOK next r nu)
  apply pair_ok lt hd
  exact gate_ok nz (fun h => fresh (rep ▸ List.mem_toFinset.mpr h)) ok
lemma transition {m fuel n U a b d v} {go : List ℕ→Bool} (hd : d<4)
    (ab : a≠b) (fresh : combine d a b∉insert a (insert b U))
    (rep : List.toFinset v=insert a (insert b U)) (nd : v.Nodup) (lim : n≤fuel)
    (tail : Live m n (insert (combine d a b) U))
    (nextOK : ∀ v : List ℕ, v.toFinset=insert (combine d a b) U → v.Nodup → go v=true) :
    anyGate m fuel go v=true := by
  have ma : a∈v := List.mem_toFinset.mp (rep ▸ Finset.mem_insert_self _ _)
  have mb : b∈v := List.mem_toFinset.mp (rep ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have nz := liveNonzero tail _ (Finset.mem_insert_self _ _)
  rcases lt_or_gt_of_ne ab with lt|gt
  · exact List.any_eq_true.mpr ⟨a,ma,List.any_eq_true.mpr ⟨b,mb,orderedStep hd lt nz fresh rep nd lim tail nextOK⟩⟩
  · obtain ⟨e,he,eq⟩ := swapOp d a b hd
    have rev : insert a (insert b U)=insert b (insert a U) := Finset.insert_comm a b U
    rw [rev] at fresh rep
    rw [eq] at fresh nz tail nextOK
    exact List.any_eq_true.mpr ⟨b,mb,List.any_eq_true.mpr ⟨a,ma,orderedStep he gt nz fresh rep nd lim tail nextOK⟩⟩

theorem complete (m fuel : ℕ) {n S} (h : Live m n S) (lim : n≤fuel)
    (v : List ℕ) (rep : v.toFinset=S) (nd : v.Nodup) : search m fuel v=true := by
  induction fuel generalizing n S v with
  | zero =>
    cases h with
    | done hg hn => exact ends hg v (List.mem_toFinset.mp (rep ▸ Finset.mem_singleton_self _))
    | step hd _ _ _ _ _ => omega
  | succ k ih =>
    rw [search,Bool.or_eq_true]
    cases h with
    | done hg hn => exact Or.inl (ends hg v (List.mem_toFinset.mp (rep ▸ Finset.mem_singleton_self _)))
    | step hd _ _ ab fresh tail =>
      exact Or.inr (transition hd ab fresh rep nd (by omega) tail (fun v hv nv => ih tail (by omega) v hv nv))
end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

structure Projection (m h : ℕ) where
  toFun : ℕ → ℕ
  atZero : toFun 0=0
  combineEq : ∀ d a b, d<4 → toFun (combine d a b)=combine d (toFun a) (toFun b)
  good : ∀ a, Good m a → Good h (toFun a)
  someRow : 0<h

def Possible (m k : ℕ) (av : List ℕ) :=
  ∃ j S, j≤k ∧ Live m j S ∧ ∀ x∈S,x∈av
def charge (av : List ℕ) (z : ℕ) := z != 0 && !(av.contains z)
lemma pullPaid {m k d a b : ℕ} {av : List ℕ} (hd : d<4) (ha : a∈av) (hb : b∈av)
    (later : Possible m k (av++[combine d a b])) :
    Possible m (k+(charge av (combine d a b)).toNat) av := by
  let w := av.map (fun x => (false,x))
  have repr : reps w=av := by simp [w,reps,List.map_map,Function.comp_def]
  obtain ⟨j,S,lim,live,sub⟩ := later
  have needed : ∀ x∈S,x∈reps w++[combine d a b] := by simpa [repr] using sub
  have price : priced w (charge av (combine d a b)) (combine d a b) := by
    by_cases nz : combine d a b=0
    · exact Or.inl (Or.inl nz)
    by_cases old : combine d a b∈av
    · exact Or.inl (Or.inr (repr ▸ old))
    have paid : charge av (combine d a b)=true := by simp [charge,nz,old]
    have special : ¬(a=0 ∨ b=0 ∨ a=b) := by
      intro h
      rcases combine_eq_cases _ _ _ hd h with zero|rfl'|rfl'
      · exact nz zero
      · exact old (by rw [rfl'];exact ha)
      · exact old (by rw [rfl'];exact hb)
    exact Or.inr ⟨paid,d,hd,a,repr ▸ ha,b,repr ▸ hb,
      fun x => special (Or.inl x),fun x => special (Or.inr (Or.inl x)),fun x => special (Or.inr (Or.inr x)),rfl⟩
  obtain ⟨l,T,le,ok,sub'⟩ := pull live price needed
  exact ⟨l,T,by omega,ok,by simpa [repr] using sub'⟩

def dead (p : ℕ→ℕ) (S : Finset ℕ) := (S.filter (fun x => p x=0)).card
lemma deadStay {p : ℕ→ℕ} {a : ℕ} {S : Finset ℕ} (h : p a≠0) : dead p (insert a S)=dead p S := by
  simp [dead,Finset.filter_insert,h]
lemma deadLimit (p : ℕ→ℕ) (a : ℕ) (S : Finset ℕ) : dead p (insert a S)≤dead p S+1 := by
  by_cases x : p a=0
  · simpa [dead,Finset.filter_insert,x] using Finset.card_insert_le a (S.filter (fun x => p x=0))
  · simp [deadStay x]
lemma deadMono (p : ℕ→ℕ) (a : ℕ) (S : Finset ℕ) : dead p S ≤ dead p (insert a S) := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
lemma deadGrow {p : ℕ→ℕ} {a : ℕ} {S : Finset ℕ} (z : p a=0) (fresh : a∉S) :
    dead p (insert a S)=dead p S+1 := by
  have nf : a∉S.filter (fun x => p x=0) := fun h => fresh (Finset.mem_filter.mp h).1
  simp [dead,Finset.filter_insert,z,Finset.card_insert_of_notMem nf]
lemma countCharge {m h d a b : ℕ} (p : Projection m h) (hd : d<4) (U : Finset ℕ)
    (fz : combine d a b∉insert a (insert b U)) (av : List ℕ) (ma : p.toFun a∈av) (mb : p.toFun b∈av) :
    (charge av (p.toFun (combine d a b))).toNat + dead p.toFun (insert a (insert b U)) ≤
      1+dead p.toFun (insert (combine d a b) U) := by
  have up := deadMono p.toFun (combine d a b) U
  have la := deadLimit p.toFun a (insert b U)
  have lb := deadLimit p.toFun b U
  have free (bad : p.toFun a=0 ∨ p.toFun b=0) : charge av (p.toFun (combine d a b))=false := by
    rw [p.combineEq _ _ _ hd]
    rcases combine_eq_cases _ _ _ hd (bad.imp_right Or.inl) with e|e|e <;> simp [charge,e,ma,mb]
  by_cases az : p.toFun a=0
  · rw [free (Or.inl az)];simp only [Bool.toNat_false,Nat.zero_add]
    by_cases bz : p.toFun b=0
    · have zz : p.toFun (combine d a b)=0 := by
        rw [p.combineEq _ _ _ hd,az,bz];interval_cases d <;> decide
      have fresh : combine d a b∉U := fun m => fz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
      rw [deadGrow zz fresh];omega
    · rw [deadStay bz] at la;omega
  · rw [deadStay az]
    by_cases bz : p.toFun b=0
    · rw [free (Or.inr bz)];simp only [Bool.toNat_false,Nat.zero_add];omega
    · rw [deadStay bz];cases charge av (p.toFun (combine d a b)) <;> simp [Bool.toNat] <;> omega

theorem projectLive {m h k S} (p : Projection m h) (live : Live m k S) :
    ∃ j T,j+dead p.toFun S≤k ∧ Live h j T ∧ ∀ x∈T,x∈S.image p.toFun := by
  induction live with
  | @done a hg hn =>
    have gp := p.good a hg
    have nz : p.toFun a≠0 := by intro e;have x := gp 0 p.someRow;simp [e] at x
    exact ⟨0,{p.toFun a},by simp [dead,nz],Live.done gp nz,by simp⟩
  | @step k U a b d hd ha hb ab fz tail ih =>
    obtain ⟨j,T,cost,ok,raw⟩ := ih
    let av := ((insert a (insert b U)).image p.toFun).toList
    have ma : p.toFun a∈av := by simp [av]
    have mb : p.toFun b∈av := by simp [av]
    have later : Possible h j (av++[combine d (p.toFun a) (p.toFun b)]) := by
      refine ⟨j,T,le_rfl,ok,?_⟩
      intro z hz
      have has := raw _ hz
      simp only [Finset.image_insert,Finset.mem_insert] at has
      rcases has with rfl|old
      · simp [p.combineEq d a b hd]
      · have inav : z∈av := by simpa [av] using (Or.inr (Or.inr old) : z=p.toFun a ∨ z=p.toFun b ∨ z∈U.image p.toFun)
        simp [inav]
    obtain ⟨l,V,lim,good,sub⟩ := pullPaid hd ma mb later
    rw [←p.combineEq d a b hd] at lim
    have bound := countCharge p hd U fz av ma mb
    exact ⟨l,V,by omega,good,by simpa [av] using sub⟩
end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

lemma full_bit (m i : ℕ) : (full m).testBit i=decide (i<m) := by
  simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

def half (m q r a : ℕ) := (a &&& q &&& full m) |||
    (if a.testBit r then ((full m ^^^ q) &&& full m) else 0)
def slice (m q r a : ℕ) := half m q r a ||| ((half m q r (a >>> m)) <<< m)
lemma half_bit (m q r a i : ℕ) : (half m q r a).testBit i =
    (decide (i<m) && (if q.testBit i then a.testBit i else a.testBit r)) := by
  cases e : a.testBit r <;> cases f : q.testBit i <;> by_cases l : i<m <;>
    simp [half,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,full_bit,e,f,l]
lemma slice_lo {m i : ℕ} (q r a : ℕ) (hi : i<m) : (slice m q r a).testBit i =
    a.testBit (if q.testBit i then i else r) := by
  cases e : q.testBit i <;> simp [slice,Nat.testBit_or,Nat.testBit_shiftLeft,half_bit,hi,e,(show ¬ (m ≤ i) from by omega)]
lemma slice_hi {m i : ℕ} (q r a : ℕ) (hi : i<m) : (slice m q r a).testBit (m+i) =
    a.testBit (m+(if q.testBit i then i else r)) := by
  have n : ¬ (m + i < m) := by omega
  cases e : q.testBit i <;> simp [slice,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,half_bit,hi,e,n]
lemma slice_above {m i : ℕ} (q r a : ℕ) (hi : 2 * m ≤ i) : (slice m q r a).testBit i=false := by
  simp [slice,Nat.testBit_or,Nat.testBit_shiftLeft,half_bit,(show ¬ (i < m) from by omega),(show ¬ (i - m < m) from by omega)]
lemma slice_hom (m q r d a b : ℕ) (hd : d<4) : slice m q r (combine d a b)=combine d (slice m q r a) (slice m q r b) := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases lo : i<m
  · rw [slice_lo _ _ _ lo]
    interval_cases d <;> simp [combine,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,slice_lo _ _ _ lo]
  by_cases upper : i<2*m
  · let j := i-m
    have h : j<m := by dsimp [j];omega
    have e : i=m+j := by dsimp [j];omega
    rw [e,slice_hi _ _ _ h]
    interval_cases d <;> simp [combine,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,slice_hi _ _ _ h]
  · have large := slice_above (m:=m) (i:=i) (hi := (show 2 * m ≤ i from by omega))
    interval_cases d <;> simp [combine,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,large]
def projection (m q r : ℕ) (hr : r<m) : Projection m m where
  toFun := slice m q r
  atZero := by simp [slice,half]
  combineEq := slice_hom m q r
  good := by
    intro a ga i hi
    rw [slice_lo _ _ _ hi,slice_hi _ _ _ hi]
    cases q.testBit i
    · exact ga r hr
    · exact ga i hi
  someRow := by omega

lemma enoughSup {m k S} (h : Live m k S) (v : List ℕ) (sub : ∀ x∈S,x∈v) : enough m (cover m v)=true := by
  apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro i
  rw [Nat.testBit_and,full_bit]
  by_cases hi : i<m
  · obtain ⟨x,hx,g⟩ := liveSeparates h i hi
    have bit := (coverBit m i v).2 ⟨x,sub _ hx,g⟩
    simp [bit,hi]
  · simp [hi]
def start (m fuel : ℕ) (av : List ℕ) :=
  let v := av.eraseDups.filter (fun x => x != 0)
  let needed := fun a => !(enough m (cover m (v.filter (fun x => x != a))))
  let must := v.filter needed
  let extra := v.filter (fun x => !needed x)
  extra.sublists.any (fun t =>
    let s := (must++t).dedup
    s.length≤fuel+1 && enough m (cover m s) && search m fuel s)

theorem start_complete {m k S} (h : Live m k S) (av : List ℕ) (sub : ∀ x∈S,x∈av)
    (fuel : ℕ) (lim : k≤fuel) : start m fuel av=true := by
  let v := av.eraseDups.filter (fun x => x != 0)
  let needed := fun a => !(enough m (cover m (v.filter (fun x => x != a))))
  let must := v.filter needed
  let extra := v.filter (fun x => !needed x)
  let t := extra.filter (fun x => decide (x∈S))
  let s := (must++t).dedup
  have inV (x : ℕ) (hx : x∈S) : x∈v := by simp [v,sub x hx,liveNonzero h x hx]
  have fixed (a : ℕ) (ha : a∈must) : a∈S := by
    by_contra absent
    have no := (List.mem_filter.mp ha).2
    have all (x : ℕ) (hx : x∈S) : x∈v.filter (fun y => y != a) := by
      have ne : x≠a := by rintro rfl;exact absent hx
      simp [inV x hx,ne]
    have yes := enoughSup h _ all
    simpa [needed,yes] using no
  have eq : s.toFinset=S := by
    ext x
    constructor
    · intro mem
      have e : x∈must ∨ x∈t := by simpa [s] using mem
      rcases e with l|r
      · exact fixed x l
      · simpa using (List.mem_filter.mp r).2
    · intro mem
      have raw := inV x mem
      cases H : needed x <;> simp [s,must,t,extra,H,raw,mem]
  have nd : s.Nodup := List.nodup_dedup _
  have size : s.length≤fuel+1 := by
    have vsize := liveSize h
    rw [←eq,List.toFinset_card_of_nodup nd] at vsize;omega
  have test := complete m fuel h lim s eq nd
  have cov := enoughLive h s eq
  apply List.any_eq_true.mpr
  refine ⟨t,List.mem_sublists.mpr (List.filter_sublist),?_⟩
  change (decide (s.length≤fuel+1) && enough m (cover m s) && search m fuel s)=true
  simp [size,cov,test]

def cutSearch (m q fuel : ℕ) (v : List ℕ) : Bool :=
  let r := min (Nat.log2 q) (m-1)
  let xs := v.map (slice m q r)
  let gone := xs.count 0
  gone≤fuel && start m (fuel-gone) xs

theorem cut_complete {m k S} (hm : 0<m) (h : Live m k S) (v : List ℕ) (rep : v.toFinset=S) (nd : v.Nodup)
    (q fuel : ℕ) (lim : k≤fuel) : cutSearch m q fuel v=true := by
  let r := min (Nat.log2 q) (m-1)
  let p := projection m q r (show r<m by dsimp [r];omega)
  obtain ⟨l,T,cost,live,sub⟩ := projectLive p h
  let xs := v.map (slice m q r)
  have fixed : dead p.toFun S=xs.count 0 := by
    rw [←rep];dsimp [dead]
    have E : v.toFinset.filter (fun x => p.toFun x=0) = (v.filter (fun x => decide (p.toFun x=0))).toFinset := by ext x;simp
    rw [E,List.toFinset_card_of_nodup (nd.filter _)]
    simp only [xs,List.count_eq_countP,List.countP_map,p,projection,Function.comp_apply]
    rw [List.countP_eq_length_filter]
    congr 2
  rw [fixed] at cost
  have has (x : ℕ) (hx : x∈T) : x∈xs := by simpa [xs,p,projection,←rep] using sub x hx
  have test := start_complete live xs has (fuel-xs.count 0) (by omega)
  change (decide (xs.count 0≤fuel) && start m (fuel-xs.count 0) xs)=true
  simp [test,show xs.count 0≤fuel by omega]
end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

def oneOutput (m fuel : ℕ) (rest : List ℕ) (n cv a b z : ℕ) (ka kb : Bool) : List (List ℕ) :=
  if optionStep m fuel (fun _ => true) rest n cv a b z ka kb then [z::save ka a (save kb b rest)] else []
def oneGate (m fuel : ℕ) (v rest : List ℕ) (n cv a b z : ℕ) :=
  if z != 0 && !(v.contains z) then
    oneOutput m fuel rest n cv a b z false false ++ oneOutput m fuel rest n cv a b z true false ++
    oneOutput m fuel rest n cv a b z false true ++ oneOutput m fuel rest n cv a b z true true
  else []
def onePair (m fuel : ℕ) (v : List ℕ) (a b : ℕ) :=
  if a<b then
    let rest := without v a b
    let gate := oneGate m fuel v rest rest.length (cover m rest) a b
    gate (a &&& b) ++ gate (a ||| b) ++ gate (a ^^^ (a &&& b)) ++ gate (b ^^^ (a &&& b))
  else []
def successors (m fuel : ℕ) (v : List ℕ) :=
  v.flatMap (fun a => v.flatMap (fun b => onePair m fuel v a b))
lemma output_any (m fuel : ℕ) (go : List ℕ→Bool) (rest : List ℕ) (n cv a b z : ℕ) (ka kb : Bool) :
    (oneOutput m fuel rest n cv a b z ka kb).any go=optionStep m fuel go rest n cv a b z ka kb := by
  have E (t : Bool) (x : List ℕ) : ((if t then [x] else []) : List (List ℕ)).any go = (t && go x) := by cases t <;> simp
  unfold oneOutput
  rw [E]
  simp only [optionStep,Bool.and_true]
lemma gate_any (m fuel : ℕ) (go : List ℕ→Bool) (v rest : List ℕ) (n cv a b z : ℕ) :
    (oneGate m fuel v rest n cv a b z).any go=gateStep m fuel go v rest n cv a b z := by
  have E (t : Bool) (xs : List (List ℕ)) : (if t then xs else []).any go = (t && xs.any go) := by cases t <;> simp
  unfold oneGate gateStep
  rw [E]
  simp only [List.any_append,output_any,Bool.or_assoc,Bool.and_assoc]
lemma pair_any (m fuel : ℕ) (go : List ℕ→Bool) (v : List ℕ) (a b : ℕ) :
    (onePair m fuel v a b).any go=pairStep m fuel go v a b := by
  by_cases h : a<b <;> simp [onePair,pairStep,h,gate_any,Bool.or_assoc]
lemma successors_any (m fuel : ℕ) (go : List ℕ→Bool) (v : List ℕ) :
    (successors m fuel v).any go=anyGate m fuel go v := by simp [successors,anyGate,pair_any]
def feasible (m fuel : ℕ) (v : List ℕ) := ∃ k≤fuel,Live m k v.toFinset ∧ v.Nodup
theorem move {m fuel : ℕ} {v : List ℕ} (h : feasible m (fuel+1) v) :
    terminal m v=true ∨ ∃ w∈successors m fuel v,feasible m fuel w := by
  classical
  obtain ⟨k,lim,live,nd⟩ := h
  generalize e : v.toFinset=S at live
  cases live with
  | done hg hn => exact Or.inl (ends hg v (List.mem_toFinset.mp (e ▸ Finset.mem_singleton_self _)))
  | step hd ha hb ab fz tail =>
    let step := fun w => decide (feasible m fuel w)
    have hit := transition (go:=step) hd ab fz e nd (by omega : _≤fuel) tail (fun w rep nu => by
      apply decide_eq_true;exact ⟨_,by omega,rep ▸ tail,nu⟩)
    rw [←successors_any] at hit
    obtain ⟨w,hw,works⟩ := List.any_eq_true.mp hit
    exact Or.inr ⟨w,hw,of_decide_eq_true works⟩

def zeroPairs (m : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | x::xs, code, acc => zeroPairs m xs (code >>> 1)
      (if code % 2=1 then acc ^^^ (acc &&& (x ||| (x >>> m))) else acc)

end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

def flipSwap (i j a : ℕ) := if a.testBit i = a.testBit j then a else a ^^^ ((1 <<< i) ||| (1 <<< j))
lemma swapBit (i j k a : ℕ) : (flipSwap i j a).testBit k =
    a.testBit (if k=i then j else if k=j then i else k) := by
  by_cases h : a.testBit i=a.testBit j
  · by_cases x : k=i <;> by_cases y : k=j <;> simp [flipSwap,h,x,y] <;> grind
  · have n : i≠j := fun e => h (e ▸ rfl)
    by_cases x : k=i
    · subst k
      cases p : a.testBit i <;> cases q : a.testBit j <;>
        simp_all [flipSwap,Nat.testBit_xor,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow]
    by_cases y : k=j
    · subst k
      cases p : a.testBit i <;> cases q : a.testBit j <;>
        simp_all [flipSwap,Nat.testBit_xor,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow]
    · simp [flipSwap,h,x,y,Nat.testBit_xor,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow,Ne.symm x,Ne.symm y]
lemma flipSwap_twice (i j a : ℕ) : flipSwap i j (flipSwap i j a)=a := by
  apply Nat.eq_of_testBit_eq;intro k
  by_cases x : k=i <;> by_cases y : k=j <;> by_cases n : i=j <;> simp_all [swapBit]
lemma flipSwap_hom (i j d a b : ℕ) (hd : d<4) : flipSwap i j (combine d a b)=combine d (flipSwap i j a) (flipSwap i j b) := by
  apply Nat.eq_of_testBit_eq;intro k
  interval_cases d <;> simp [swapBit,combine,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]

def turn (m i j a : ℕ) := flipSwap i j (flipSwap (m+i) (m+j) a)
lemma turnGood {m i j a : ℕ} (hi : i<m) (hj : j<m) (g : Good m a) : Good m (turn m i j a) := by
  intro k hk
  have hm : m≠0 := by omega
  have ki : k≠m+i := by omega
  have kj : k≠m+j := by omega
  have ii : i≠m+i := by omega
  have ij : i≠m+j := by omega
  have ji : j≠m+i := by omega
  have jj : j≠m+j := by omega
  have ui : m+k≠i := by omega
  have uj : m+k≠j := by omega
  by_cases x : k=i
  · subst k;simp [turn,swapBit,ii,ij,ji,jj,ui,uj,hm];exact g _ hj
  by_cases y : k=j
  · subst k;simp [turn,swapBit,x,ii,ij,ji,jj,ui,uj,hm];exact g _ hi
  · simpa [turn,swapBit,x,y,ki,kj,ui,uj] using g k hk

theorem relabelLive {m k S} (f : ℕ→ℕ) (fz : f 0=0) (inj : Function.Injective f)
    (op : ∀ d a b,d<4 → f (combine d a b)=combine d (f a) (f b))
    (labels : ∀ a,Good m a → Good m (f a)) (live : Live m k S) : Live m k (S.image f) := by
  induction live with
  | done hg hn =>
    simp only [Finset.image_singleton]
    exact Live.done (labels _ hg) (fun h => hn (inj (h.trans fz.symm)))
  | @step k U a b d hd ha hb ne fresh tail ih =>
    rw [Finset.image_insert,Finset.image_insert]
    rw [Finset.image_insert,op d a b hd] at ih
    apply Live.step hd (fun h => ha (inj (h.trans fz.symm))) (fun h => hb (inj (h.trans fz.symm))) (fun h => ne (inj h)) _ ih
    rw [←op d a b hd,←Finset.image_insert,←Finset.image_insert]
    exact fun h => fresh ((Finset.mem_image.mp h).elim (fun x hh => inj hh.2 ▸ hh.1))
def permute (m : ℕ) : List (ℕ×ℕ) → ℕ → ℕ
  | [],a => a
  | (i,j)::ss,a => permute m ss (turn m i j a)
theorem perm_live {m k S} (ss : List (ℕ×ℕ)) (safe : ∀ p∈ss,p.1<m ∧ p.2<m) (h : Live m k S) :
    Live m k (S.image (permute m ss)) := by
  induction ss generalizing S with
  | nil => simpa [permute] using h
  | cons p ss ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨hi,hj⟩ := safe _ (List.mem_cons_self)
    have fi (a b : ℕ) : Function.Injective (flipSwap a b) := fun x y e =>
      (flipSwap_twice a b x).symm.trans ((congrArg (flipSwap a b) e).trans (flipSwap_twice a b y))
    have inj : Function.Injective (turn m i j) := (fi i j).comp (fi (m+i) (m+j))
    have names := relabelLive (turn m i j) (by simp [turn,flipSwap]) inj
      (fun d a b hd => by simp [turn,flipSwap_hom _ _ _ _ _ hd]) (fun _ => turnGood hi hj) h
    simpa [permute,Finset.image_image,Function.comp_def] using ih (fun p hp => safe _ (List.mem_cons_of_mem _ hp)) names
theorem perm_feasible {m fuel : ℕ} {v w : List ℕ} (ss : List (ℕ×ℕ)) (safe : ∀ p∈ss,p.1<m ∧ p.2<m)
    (eq : (v.map (permute m ss)).toFinset=w.toFinset) (nw : w.Nodup) (h : feasible m fuel v) : feasible m fuel w := by
  obtain ⟨k,lim,ok,_⟩ := h
  refine ⟨k,lim,?_,nw⟩
  have tr := perm_live ss safe ok
  have imageEq : (v.map (permute m ss)).toFinset = v.toFinset.image (permute m ss) := by ext x;simp
  rw [←eq,imageEq]
  exact tr
end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive
def Excluded (m k : ℕ) (v : List ℕ) := ¬feasible m k v
def Block (m k : ℕ) (vs : List (List ℕ)) (i n : ℕ) := ∀ v∈(vs.drop i).take n,Excluded m k v
lemma blocks_cover {m k width q : ℕ} {vs : List (List ℕ)} (pw : 0<width) (size : vs.length≤q*width)
    (all : ∀ j : Fin q,Block m k vs (j.val*width) width) : ∀ v∈vs,Excluded m k v := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  have split := Nat.div_add_mod' i width
  have within := Nat.mod_lt i pw
  have bound : i/width<q := (Nat.div_lt_iff_lt_mul pw).2 (by omega)
  apply all ⟨i/width,bound⟩ _
  apply List.mem_iff_getElem.mpr
  have ix : i % width<((vs.drop (i/width*width)).take width).length := by simp only [List.length_take,List.length_drop];omega
  refine ⟨i % width,ix,?_⟩
  simp only [List.getElem_take,List.getElem_drop]
  simp [split]
lemma join_exclusions {m k : ℕ} {v : List ℕ} (term : terminal m v=false)
    (no : ∀ w∈successors m k v,Excluded m k w) : Excluded m (k+1) v := by
  intro h
  rcases move h with e|⟨w,hw,hf⟩
  · exact Bool.noConfusion (term.symm.trans e)
  · exact no w hw hf
end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

structure FloorData where
  pairMask : ℕ
  lower : ℕ
  basis : List ℕ
deriving Inhabited
def Floor (m : ℕ) (s : FloorData) := ∀ k,Possible m k (0::s.basis) → s.lower≤k
theorem floorChecked {m : ℕ} {s : FloorData} (checked : start m (s.lower-1) (0::s.basis)=false) : Floor m s := by
  intro k poss
  by_contra small
  obtain ⟨j,S,le,live,sub⟩ := poss
  exact Bool.noConfusion (checked.symm.trans (start_complete live _ sub _ (by omega)))
lemma getMember {av : List ℕ} (zeroMem : 0∈av) (i : ℕ) : av.getD i 0∈av := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : av[i]? with
  | none => exact zeroMem
  | some t => exact List.mem_of_getElem? e

def instruction (av : List ℕ) (part : ℕ) :=
  let n := (part &&& 4095)-1
  combine (n % 4) (av.getD ((n >>> 2) &&& 15) 0) (av.getD ((n >>> 6) &&& 15) 0)
def replay : ℕ → ℕ → List ℕ → List ℕ
  | 0,_,av => av
  | k+1,code,av => if code=0 then av else replay k (code >>> 12) (av++[instruction av code])
def paidCount : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,code => if code=0 then 0 else paidCount k (code >>> 12)+1

theorem replay_back {m k : ℕ} (count code : ℕ) (av : List ℕ) (hasZero : 0∈av)
    (later : Possible m k (replay count code av)) : Possible m (k+paidCount count code) av := by
  induction count generalizing code av with
  | zero => simpa [replay,paidCount] using later
  | succ n ih =>
    by_cases stop : code=0
    · simpa [replay,paidCount,stop] using later
    rw [replay,ite_eq_right stop] at later
    have post := ih _ (av++[instruction av code]) (by simp [hasZero]) later
    let p := (code &&& 4095)-1
    have full := pullPaid (d:=p % 4) (Nat.mod_lt _ (by decide)) (getMember hasZero ((p >>> 2) &&& 15)) (getMember hasZero ((p >>> 6) &&& 15)) post
    obtain ⟨j,S,lim,live,sub⟩ := full
    refine ⟨j,S,?_,live,sub⟩
    rw [paidCount,ite_eq_right stop]
    have one (b : Bool) : b.toNat≤1 := by cases b <;> decide
    have bound := one (charge av (combine (p % 4) (av.getD ((p >>> 2) &&& 15) 0) (av.getD ((p >>> 6) &&& 15) 0)))
    omega

def contradictsFloor (m fuel : ℕ) (v : List ℕ) (s : FloorData) (code : ℕ) : Bool :=
  let r := min s.pairMask.log2 (m-1)
  let pv := v.map (slice m s.pairMask r)
  let av := replay 5 code (0::s.basis)
  fuel+paidCount 5 code<s.lower+pv.count 0 && pv.all (fun x => av.contains x)
lemma deadCount (f : ℕ→ℕ) {v : List ℕ} (nd : v.Nodup) :
    dead f v.toFinset=(v.map f).count 0 := by
  unfold dead
  have E : v.toFinset.filter (fun x => f x=0) = (v.filter (fun x => decide (f x=0))).toFinset := by ext x;simp
  rw [E,List.toFinset_card_of_nodup (nd.filter _)]
  simp only [List.count_eq_countP,List.countP_map]
  rw [List.countP_eq_length_filter]
  congr 2

theorem floor_consistent {m fuel : ℕ} (pos : 0<m) {v : List ℕ} (ok : feasible m fuel v) (s : FloorData)
    (known : Floor m s) (code : ℕ) : contradictsFloor m fuel v s code=false := by
  let r := min s.pairMask.log2 (m-1)
  let p := projection m s.pairMask r (show r<m by dsimp [r];omega)
  let pv := v.map p.toFun
  let av := replay 5 code (0::s.basis)
  obtain ⟨k,hk,live,nd⟩ := ok
  obtain ⟨l,T,lim,pr,inside⟩ := projectLive p live
  rw [deadCount _ nd] at lim
  apply Bool.eq_false_iff.mpr
  intro bad
  change (decide (fuel+paidCount 5 code < s.lower+pv.count 0) && pv.all (fun x => av.contains x))=true at bad
  simp only [Bool.and_eq_true] at bad
  obtain ⟨lo,mem⟩ := bad
  have low := of_decide_eq_true lo
  have final : Possible m l av := by
    refine ⟨l,T,le_rfl,pr,?_⟩
    intro x hx
    have active : x∈pv := by simpa [pv] using inside x hx
    exact List.contains_iff_mem.mp (List.all_eq_true.mp mem x active)
  have size := known _ (replay_back 5 code (0::s.basis) (by simp) final)
  change l+pv.count 0≤k at lim
  omega

def Memo := ℕ → FloorData × ℕ
def Certified (m : ℕ) (db : Memo) := ∀ i,Floor m (db i).1
inductive Advice where
  | plain
  | restrict (which : ℕ)
  | saved (index : ℕ)
  | fork (codes : ℕ) (nested : List Advice)
deriving Inhabited
def chooseAdvice (tag : ℕ) (gs : List Advice) : Advice :=
  if tag=1 then gs.headD .plain else if tag=0 then .plain else if tag<1024 then .restrict (tag-2) else .saved (tag-1024)
def memoRows (go : Advice → List ℕ → Bool) : List (List ℕ) → ℕ → List Advice → Bool
  | [],_,_ => false
  | v::vs,code,gs =>
    let tag := code &&& 4095
    go (chooseAdvice tag gs) v || memoRows go vs (code >>> 12) (if tag=1 then gs.tail else gs)
lemma memoRows_ok {go : Advice→List ℕ→Bool} {v : List ℕ} {vs : List (List ℕ)} (mem : v∈vs)
    (all : ∀ g,go g v=true) (code : ℕ) (gs : List Advice) : memoRows go vs code gs=true := by
  induction vs generalizing code gs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [memoRows,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl|next
    · exact Or.inl (all _)
    · exact Or.inr (ih next _ _)
def audited (m : ℕ) (db : Memo) : ℕ → Advice → List ℕ → Bool
  | 0,_,v => terminal m v
  | k+1,.plain,v => search m (k+1) v
  | k+1,.restrict which,v => cutSearch m (zeroPairs m v which (full m)) (k+1) v
  | k+1,.saved i,v => !(contradictsFloor m (k+1) v (db i).1 (db i).2)
  | k+1,.fork code gs,v => terminal m v || memoRows (audited m db k) (successors m k v) code gs
theorem audited_complete {m : ℕ} (hm : 0<m) (db : Memo) (safe : Certified m db)
    (fuel : ℕ) (v : List ℕ) (h : feasible m fuel v) (g : Advice) : audited m db fuel g v=true := by
  induction fuel generalizing v g with
  | zero =>
    obtain ⟨j,lim,live,nd⟩ := h
    exact complete m 0 live lim v rfl nd
  | succ k ih =>
    cases g with
    | plain =>
      obtain ⟨j,lim,live,nd⟩ := h
      exact complete m (k+1) live lim v rfl nd
    | restrict which =>
      obtain ⟨j,lim,live,nd⟩ := h
      exact cut_complete hm live v rfl nd _ _ lim
    | saved i => simp [audited,floor_consistent hm h _ (safe i) _]
    | fork code gs =>
      rw [audited,Bool.or_eq_true]
      rcases move h with endNow|⟨w,hw,next⟩
      · exact Or.inl endNow
      · exact Or.inr (memoRows_ok hw (fun g => ih w next g) _ _)
lemma offAudit {m k v g} {db : Memo} (safe : Certified m db) (pos : 0<m) (e : audited m db k g v=false) : Excluded m k v := by
  intro h;exact Bool.noConfusion (e.symm.trans (audited_complete pos db safe k v h g))
lemma offMemoRows {m k : ℕ} {vs : List (List ℕ)} {i n code : ℕ} {gs : List Advice} {db : Memo}
    (safe : Certified m db) (pos : 0<m)
    (e : memoRows (audited m db k) ((vs.drop i).take n) code gs=false) : Block m k vs i n := by
  intro w hw h
  exact Bool.noConfusion (e.symm.trans (memoRows_ok hw (fun g => audited_complete pos db safe k w h g) code gs))
end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def graph (x : Fin 5 → Bool) := (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 1 && x 3) || (x 1 && x 4) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 4)

def posBits : ℕ := (@OfNat.ofNat _ (98124710407 * 10000000000000000000 + 3624722723223802979) _)

def negBits : ℕ := (@OfNat.ofNat _ (64435323356 * 10000000000000000000 + 7153690140282586177) _)

def sample (bank : ℕ) (i : Fin 20) (j : Fin 5) := bank.testBit (5*i.val+j.val)

def inputs : List ℕ := [0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def seeds : List Wire := inputs.map (fun a => (false,a))
theorem listed : ∀ i : Fin 20, seeds.map (read i.val)=List.ofFn (sample posBits i) ∧
    seeds.map (read (20+i.val))=List.ofFn (sample negBits i) := by decide +kernel
theorem labels : ∀ i : Fin 20, graph (sample posBits i)=true ∧ graph (sample negBits i)=false := by decide +kernel
theorem essential : ∀ a∈inputs, ∃ i : Fin 20, ∀ b∈inputs, b.testBit i.val≠b.testBit (20+i.val) → b=a := by decide +kernel
theorem initial {k S} (live : Live 20 k S) (sub : ∀ a∈S,a∈inputs) : S=inputs.toFinset := by
  apply Finset.Subset.antisymm (fun a ha => List.mem_toFinset.mpr (sub a ha))
  intro a ha
  obtain ⟨i,h⟩ := essential a (List.mem_toFinset.mp ha)
  obtain ⟨b,hb,sep⟩ := liveSeparates live i.val i.isLt
  exact h b (sub b hb) sep ▸ hb
theorem trace (C : Circuit) (fan : FanInTwo C) (eq : circuitFun 5 C=graph) :
    ∃ k≤C.gates.countP counted, Live 20 k inputs.toFinset := by
  let final := execute C.gates seeds
  let out := final.getD C.output zero
  have ev (i : ℕ) : read i out = C.eval (seeds.map (read i)) := by
    rw [show read i out = (final.map (read i)).getD C.output false from (read_get i final C.output).symm]
    rw [show final=execute C.gates seeds from rfl,execute_read i _ _ fan];rfl
  have result (x : Fin 5 → Bool) : C.eval (List.ofFn x)=graph x := congrFun eq x
  have good : Good 20 out.2 := by
    intro i hi same
    let j : Fin 20 := ⟨i,hi⟩
    have diff : read i out=read (20+i) out := by simp [read,same]
    have p := ev i;have n := ev (20+i)
    rw [(listed j).1,result,(labels j).1] at p
    rw [(listed j).2,result,(labels j).2] at n
    rw [p,n] at diff;contradiction
  have nz : out.2≠0 := by
    intro z;have bad := good 0 (by decide);simp [z] at bad
  have found : out.2∈ reps final := (get_simple final C.output).resolve_left nz
  obtain ⟨k,S,limit,live,sub⟩ := extract good nz C.gates seeds found
  have stays : ∀ a∈S, a∈inputs := by simpa [reps,seeds,List.map_map,Function.comp_def] using sub
  exact ⟨k,limit,initial live stays ▸ live⟩

theorem rawFloor {l : ℕ} {s : FloorData}
    (eq : s.lower=l+1) (nd : s.basis.Nodup) (liveAll : ∀ a ∈ s.basis, ∃ i : Fin 20, ∀ b ∈ s.basis, b.testBit i.val ≠ b.testBit (20+i.val) → b=a)
    (no : Excluded 20 l s.basis) : Floor 20 s := by
  intro k h
  by_contra! lo
  obtain ⟨j,S,hj,live,sub⟩ := h
  have sub' : ∀ a∈S,a∈s.basis := by
    intro a ha
    rcases List.mem_cons.mp (sub a ha) with e|e
    · exact False.elim (liveNonzero live a ha e)
    · exact e
  have es : S=s.basis.toFinset := by
    apply Finset.Subset.antisymm (fun a ha => List.mem_toFinset.mpr (sub' a ha))
    intro a ha
    obtain ⟨i,hi⟩ := liveAll a (List.mem_toFinset.mp ha)
    obtain ⟨v,hv,sep⟩ := liveSeparates live i.val i.isLt
    exact hi v (sub' v hv) sep ▸ hv
  exact no ⟨j,by omega,es ▸ live,nd⟩

def fl0 : FloorData := ⟨0xcf3c3,7,[0x1041030c3,0x41020c303,0x40280f0ffc,0xbac3cffc3c]⟩

def fl0k0 : List ℕ := [0x3,0x1041030c3,0x41020c303,0x40280f0ffc,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k0off : Excluded 20 5 fl0k0 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k0 = false).symm.trans (complete 20 5 live le fl0k0 rfl nd))

def fl0k1 : List ℕ := [0x51430f3c3,0x1041030c3,0x41020c303,0x40280f0ffc,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k1off : Excluded 20 5 fl0k1 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k1 = false).symm.trans (complete 20 5 live le fl0k1 rfl nd))

def fl0k2 : List ℕ := [0x1041030c0,0x1041030c3,0x41020c303,0x40280f0ffc,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k2off : Excluded 20 5 fl0k2 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k2 = false).symm.trans (complete 20 5 live le fl0k2 rfl nd))

def fl0k3 : List ℕ := [0x41020c300,0x1041030c3,0x41020c303,0x40280f0ffc,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k3off : Excluded 20 5 fl0k3 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k3 = false).symm.trans (complete 20 5 live le fl0k3 rfl nd))

def fl0k4 : List ℕ := [0xc0,0x1041030c3,0x40280f0ffc,0x41020c303,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k4off : Excluded 20 5 fl0k4 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k4 = false).symm.trans (complete 20 5 live le fl0k4 rfl nd))

def fl0k5 : List ℕ := [0x412c1f3fff,0x1041030c3,0x40280f0ffc,0x41020c303,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k5off : Excluded 20 5 fl0k5 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k5 = false).symm.trans (complete 20 5 live le fl0k5 rfl nd))

def fl0k6 : List ℕ := [0x104103003,0x1041030c3,0x40280f0ffc,0x41020c303,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k6off : Excluded 20 5 fl0k6 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k6 = false).symm.trans (complete 20 5 live le fl0k6 rfl nd))

def fl0k7 : List ℕ := [0x40280f0f3c,0x1041030c3,0x40280f0ffc,0x41020c303,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k7off : Excluded 20 5 fl0k7 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k7 = false).symm.trans (complete 20 5 live le fl0k7 rfl nd))

def fl0k8 : List ℕ := [0x3000,0x1041030c3,0xbac3cffc3c,0x41020c303,0x40280f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k8off : Excluded 20 5 fl0k8 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k8 = false).symm.trans (complete 20 5 live le fl0k8 rfl nd))

def fl0k9 : List ℕ := [0xbbc7dffcff,0x1041030c3,0xbac3cffc3c,0x41020c303,0x40280f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k9off : Excluded 20 5 fl0k9 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k9 = false).symm.trans (complete 20 5 live le fl0k9 rfl nd))

def fl0k10 : List ℕ := [0x1041000c3,0x1041030c3,0xbac3cffc3c,0x41020c303,0x40280f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k10off : Excluded 20 5 fl0k10 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k10 = false).symm.trans (complete 20 5 live le fl0k10 rfl nd))

def fl0k11 : List ℕ := [0xbac3cfcc3c,0x1041030c3,0xbac3cffc3c,0x41020c303,0x40280f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k11off : Excluded 20 5 fl0k11 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k11 = false).symm.trans (complete 20 5 live le fl0k11 rfl nd))

def fl0k12 : List ℕ := [0x300,0x41020c303,0x40280f0ffc,0x1041030c3,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k12off : Excluded 20 5 fl0k12 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k12 = false).symm.trans (complete 20 5 live le fl0k12 rfl nd))

def fl0k13 : List ℕ := [0x44382fcfff,0x41020c303,0x40280f0ffc,0x1041030c3,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k13off : Excluded 20 5 fl0k13 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k13 = false).symm.trans (complete 20 5 live le fl0k13 rfl nd))

def fl0k14 : List ℕ := [0x41020c003,0x41020c303,0x40280f0ffc,0x1041030c3,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k14off : Excluded 20 5 fl0k14 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k14 = false).symm.trans (complete 20 5 live le fl0k14 rfl nd))

def fl0k15 : List ℕ := [0x40280f0cfc,0x41020c303,0x40280f0ffc,0x1041030c3,0xbac3cffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k15off : Excluded 20 5 fl0k15 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k15 = false).symm.trans (complete 20 5 live le fl0k15 rfl nd))

def fl0k16 : List ℕ := [0xc000,0x41020c303,0xbac3cffc3c,0x1041030c3,0x40280f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k16off : Excluded 20 5 fl0k16 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k16 = false).symm.trans (complete 20 5 live le fl0k16 rfl nd))

def fl0k17 : List ℕ := [0xbed3efff3f,0x41020c303,0xbac3cffc3c,0x1041030c3,0x40280f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k17off : Excluded 20 5 fl0k17 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k17 = false).symm.trans (complete 20 5 live le fl0k17 rfl nd))

def fl0k18 : List ℕ := [0x410200303,0x41020c303,0xbac3cffc3c,0x1041030c3,0x40280f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k18off : Excluded 20 5 fl0k18 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k18 = false).symm.trans (complete 20 5 live le fl0k18 rfl nd))

def fl0k19 : List ℕ := [0xbac3cf3c3c,0x41020c303,0xbac3cffc3c,0x1041030c3,0x40280f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k19off : Excluded 20 5 fl0k19 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k19 = false).symm.trans (complete 20 5 live le fl0k19 rfl nd))

def fl0k20 : List ℕ := [0xf0c3c,0x40280f0ffc,0xbac3cffc3c,0x1041030c3,0x41020c303]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k20off : Excluded 20 5 fl0k20 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k20 = false).symm.trans (complete 20 5 live le fl0k20 rfl nd))

def fl0k21 : List ℕ := [0xfaebcffffc,0x40280f0ffc,0xbac3cffc3c,0x1041030c3,0x41020c303]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k21off : Excluded 20 5 fl0k21 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k21 = false).symm.trans (complete 20 5 live le fl0k21 rfl nd))

def fl0k22 : List ℕ := [0x40280003c0,0x40280f0ffc,0xbac3cffc3c,0x1041030c3,0x41020c303]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k22off : Excluded 20 5 fl0k22 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k22 = false).symm.trans (complete 20 5 live le fl0k22 rfl nd))

def fl0k23 : List ℕ := [0xbac3c0f000,0x40280f0ffc,0xbac3cffc3c,0x1041030c3,0x41020c303]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl0k23off : Excluded 20 5 fl0k23 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl0k23 = false).symm.trans (complete 20 5 live le fl0k23 rfl nd))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor0 : Floor 20 fl0 := by
  apply rawFloor (l:=6) rfl (by decide +kernel) (by decide +kernel)
  apply join_exclusions (by decide +kernel)
  intro v hv
  rw [show successors 20 5 fl0.basis = [fl0k0,fl0k1,fl0k2,fl0k3,fl0k4,fl0k5,fl0k6,fl0k7,fl0k8,fl0k9,fl0k10,fl0k11,fl0k12,fl0k13,fl0k14,fl0k15,fl0k16,fl0k17,fl0k18,fl0k19,fl0k20,fl0k21,fl0k22,fl0k23] by decide +kernel] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fl0k0off
  · exact fl0k1off
  · exact fl0k2off
  · exact fl0k3off
  · exact fl0k4off
  · exact fl0k5off
  · exact fl0k6off
  · exact fl0k7off
  · exact fl0k8off
  · exact fl0k9off
  · exact fl0k10off
  · exact fl0k11off
  · exact fl0k12off
  · exact fl0k13off
  · exact fl0k14off
  · exact fl0k15off
  · exact fl0k16off
  · exact fl0k17off
  · exact fl0k18off
  · exact fl0k19off
  · exact fl0k20off
  · exact fl0k21off
  · exact fl0k22off
  · exact fl0k23off

def fl1 : FloorData := ⟨0x3f03f,7,[0x10050300f,0x40120c033,0x10028f0ffc,0xeafc0fffc0]⟩

def fl1k0 : List ℕ := [0x3,0x10050300f,0x40120c033,0x10028f0ffc,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k0off : Excluded 20 5 fl1k0 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k0 = false).symm.trans (complete 20 5 live le fl1k0 rfl nd))

def fl1k1 : List ℕ := [0x50170f03f,0x10050300f,0x40120c033,0x10028f0ffc,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k1off : Excluded 20 5 fl1k1 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k1 = false).symm.trans (complete 20 5 live le fl1k1 rfl nd))

def fl1k2 : List ℕ := [0x10050300c,0x10050300f,0x40120c033,0x10028f0ffc,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k2off : Excluded 20 5 fl1k2 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k2 = false).symm.trans (complete 20 5 live le fl1k2 rfl nd))

def fl1k3 : List ℕ := [0x40120c030,0x10050300f,0x40120c033,0x10028f0ffc,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k3off : Excluded 20 5 fl1k3 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k3 = false).symm.trans (complete 20 5 live le fl1k3 rfl nd))

def fl1k4 : List ℕ := [0xc,0x10050300f,0x10028f0ffc,0x40120c033,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k4off : Excluded 20 5 fl1k4 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k4 = false).symm.trans (complete 20 5 live le fl1k4 rfl nd))

def fl1k5 : List ℕ := [0x1102df3fff,0x10050300f,0x10028f0ffc,0x40120c033,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k5off : Excluded 20 5 fl1k5 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k5 = false).symm.trans (complete 20 5 live le fl1k5 rfl nd))

def fl1k6 : List ℕ := [0x100503003,0x10050300f,0x10028f0ffc,0x40120c033,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k6off : Excluded 20 5 fl1k6 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k6 = false).symm.trans (complete 20 5 live le fl1k6 rfl nd))

def fl1k7 : List ℕ := [0x10028f0ff0,0x10050300f,0x10028f0ffc,0x40120c033,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k7off : Excluded 20 5 fl1k7 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k7 = false).symm.trans (complete 20 5 live le fl1k7 rfl nd))

def fl1k8 : List ℕ := [0x3000,0x10050300f,0xeafc0fffc0,0x40120c033,0x10028f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k8off : Excluded 20 5 fl1k8 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k8 = false).symm.trans (complete 20 5 live le fl1k8 rfl nd))

def fl1k9 : List ℕ := [0xebfc5fffcf,0x10050300f,0xeafc0fffc0,0x40120c033,0x10028f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k9off : Excluded 20 5 fl1k9 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k9 = false).symm.trans (complete 20 5 live le fl1k9 rfl nd))

def fl1k10 : List ℕ := [0x10050000f,0x10050300f,0xeafc0fffc0,0x40120c033,0x10028f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k10off : Excluded 20 5 fl1k10 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k10 = false).symm.trans (complete 20 5 live le fl1k10 rfl nd))

def fl1k11 : List ℕ := [0xeafc0fcfc0,0x10050300f,0xeafc0fffc0,0x40120c033,0x10028f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k11off : Excluded 20 5 fl1k11 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k11 = false).symm.trans (complete 20 5 live le fl1k11 rfl nd))

def fl1k12 : List ℕ := [0x30,0x40120c033,0x10028f0ffc,0x10050300f,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k12off : Excluded 20 5 fl1k12 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k12 = false).symm.trans (complete 20 5 live le fl1k12 rfl nd))

def fl1k13 : List ℕ := [0x1403afcfff,0x40120c033,0x10028f0ffc,0x10050300f,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k13off : Excluded 20 5 fl1k13 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k13 = false).symm.trans (complete 20 5 live le fl1k13 rfl nd))

def fl1k14 : List ℕ := [0x40120c003,0x40120c033,0x10028f0ffc,0x10050300f,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k14off : Excluded 20 5 fl1k14 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k14 = false).symm.trans (complete 20 5 live le fl1k14 rfl nd))

def fl1k15 : List ℕ := [0x10028f0fcc,0x40120c033,0x10028f0ffc,0x10050300f,0xeafc0fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k15off : Excluded 20 5 fl1k15 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k15 = false).symm.trans (complete 20 5 live le fl1k15 rfl nd))

def fl1k16 : List ℕ := [0xc000,0x40120c033,0xeafc0fffc0,0x10050300f,0x10028f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k16off : Excluded 20 5 fl1k16 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k16 = false).symm.trans (complete 20 5 live le fl1k16 rfl nd))

def fl1k17 : List ℕ := [0xeefd2ffff3,0x40120c033,0xeafc0fffc0,0x10050300f,0x10028f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k17off : Excluded 20 5 fl1k17 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k17 = false).symm.trans (complete 20 5 live le fl1k17 rfl nd))

def fl1k18 : List ℕ := [0x401200033,0x40120c033,0xeafc0fffc0,0x10050300f,0x10028f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k18off : Excluded 20 5 fl1k18 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k18 = false).symm.trans (complete 20 5 live le fl1k18 rfl nd))

def fl1k19 : List ℕ := [0xeafc0f3fc0,0x40120c033,0xeafc0fffc0,0x10050300f,0x10028f0ffc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k19off : Excluded 20 5 fl1k19 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k19 = false).symm.trans (complete 20 5 live le fl1k19 rfl nd))

def fl1k20 : List ℕ := [0xf0fc0,0x10028f0ffc,0xeafc0fffc0,0x10050300f,0x40120c033]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k20off : Excluded 20 5 fl1k20 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k20 = false).symm.trans (complete 20 5 live le fl1k20 rfl nd))

def fl1k21 : List ℕ := [0xfafe8ffffc,0x10028f0ffc,0xeafc0fffc0,0x10050300f,0x40120c033]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k21off : Excluded 20 5 fl1k21 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k21 = false).symm.trans (complete 20 5 live le fl1k21 rfl nd))

def fl1k22 : List ℕ := [0x100280003c,0x10028f0ffc,0xeafc0fffc0,0x10050300f,0x40120c033]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k22off : Excluded 20 5 fl1k22 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k22 = false).symm.trans (complete 20 5 live le fl1k22 rfl nd))

def fl1k23 : List ℕ := [0xeafc00f000,0x10028f0ffc,0xeafc0fffc0,0x10050300f,0x40120c033]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl1k23off : Excluded 20 5 fl1k23 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl1k23 = false).symm.trans (complete 20 5 live le fl1k23 rfl nd))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor1 : Floor 20 fl1 := by
  apply rawFloor (l:=6) rfl (by decide +kernel) (by decide +kernel)
  apply join_exclusions (by decide +kernel)
  intro v hv
  rw [show successors 20 5 fl1.basis = [fl1k0,fl1k1,fl1k2,fl1k3,fl1k4,fl1k5,fl1k6,fl1k7,fl1k8,fl1k9,fl1k10,fl1k11,fl1k12,fl1k13,fl1k14,fl1k15,fl1k16,fl1k17,fl1k18,fl1k19,fl1k20,fl1k21,fl1k22,fl1k23] by decide +kernel] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fl1k0off
  · exact fl1k1off
  · exact fl1k2off
  · exact fl1k3off
  · exact fl1k4off
  · exact fl1k5off
  · exact fl1k6off
  · exact fl1k7off
  · exact fl1k8off
  · exact fl1k9off
  · exact fl1k10off
  · exact fl1k11off
  · exact fl1k12off
  · exact fl1k13off
  · exact fl1k14off
  · exact fl1k15off
  · exact fl1k16off
  · exact fl1k17off
  · exact fl1k18off
  · exact fl1k19off
  · exact fl1k20off
  · exact fl1k21off
  · exact fl1k22off
  · exact fl1k23off

def fl2 : FloorData := ⟨0xfff,7,[0x45000cf,0x11200333,0x428ffc3c,0xffa80fffc0]⟩

def fl2k0 : List ℕ := [0x3,0x45000cf,0x11200333,0x428ffc3c,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k0off : Excluded 20 5 fl2k0 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k0 = false).symm.trans (complete 20 5 live le fl2k0 rfl nd))

def fl2k1 : List ℕ := [0x157003ff,0x45000cf,0x11200333,0x428ffc3c,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k1off : Excluded 20 5 fl2k1 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k1 = false).symm.trans (complete 20 5 live le fl2k1 rfl nd))

def fl2k2 : List ℕ := [0x45000cc,0x45000cf,0x11200333,0x428ffc3c,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k2off : Excluded 20 5 fl2k2 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k2 = false).symm.trans (complete 20 5 live le fl2k2 rfl nd))

def fl2k3 : List ℕ := [0x11200330,0x45000cf,0x11200333,0x428ffc3c,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k3off : Excluded 20 5 fl2k3 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k3 = false).symm.trans (complete 20 5 live le fl2k3 rfl nd))

def fl2k4 : List ℕ := [0xc,0x45000cf,0x428ffc3c,0x11200333,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k4off : Excluded 20 5 fl2k4 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k4 = false).symm.trans (complete 20 5 live le fl2k4 rfl nd))

def fl2k5 : List ℕ := [0x46dffcff,0x45000cf,0x428ffc3c,0x11200333,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k5off : Excluded 20 5 fl2k5 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k5 = false).symm.trans (complete 20 5 live le fl2k5 rfl nd))

def fl2k6 : List ℕ := [0x45000c3,0x45000cf,0x428ffc3c,0x11200333,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k6off : Excluded 20 5 fl2k6 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k6 = false).symm.trans (complete 20 5 live le fl2k6 rfl nd))

def fl2k7 : List ℕ := [0x428ffc30,0x45000cf,0x428ffc3c,0x11200333,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k7off : Excluded 20 5 fl2k7 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k7 = false).symm.trans (complete 20 5 live le fl2k7 rfl nd))

def fl2k8 : List ℕ := [0xc0,0x45000cf,0xffa80fffc0,0x11200333,0x428ffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k8off : Excluded 20 5 fl2k8 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k8 = false).symm.trans (complete 20 5 live le fl2k8 rfl nd))

def fl2k9 : List ℕ := [0xffac5fffcf,0x45000cf,0xffa80fffc0,0x11200333,0x428ffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k9off : Excluded 20 5 fl2k9 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k9 = false).symm.trans (complete 20 5 live le fl2k9 rfl nd))

def fl2k10 : List ℕ := [0x450000f,0x45000cf,0xffa80fffc0,0x11200333,0x428ffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k10off : Excluded 20 5 fl2k10 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k10 = false).symm.trans (complete 20 5 live le fl2k10 rfl nd))

def fl2k11 : List ℕ := [0xffa80fff00,0x45000cf,0xffa80fffc0,0x11200333,0x428ffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k11off : Excluded 20 5 fl2k11 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k11 = false).symm.trans (complete 20 5 live le fl2k11 rfl nd))

def fl2k12 : List ℕ := [0x30,0x11200333,0x428ffc3c,0x45000cf,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k12off : Excluded 20 5 fl2k12 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k12 = false).symm.trans (complete 20 5 live le fl2k12 rfl nd))

def fl2k13 : List ℕ := [0x53afff3f,0x11200333,0x428ffc3c,0x45000cf,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k13off : Excluded 20 5 fl2k13 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k13 = false).symm.trans (complete 20 5 live le fl2k13 rfl nd))

def fl2k14 : List ℕ := [0x11200303,0x11200333,0x428ffc3c,0x45000cf,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k14off : Excluded 20 5 fl2k14 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k14 = false).symm.trans (complete 20 5 live le fl2k14 rfl nd))

def fl2k15 : List ℕ := [0x428ffc0c,0x11200333,0x428ffc3c,0x45000cf,0xffa80fffc0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k15off : Excluded 20 5 fl2k15 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k15 = false).symm.trans (complete 20 5 live le fl2k15 rfl nd))

def fl2k16 : List ℕ := [0x300,0x11200333,0xffa80fffc0,0x45000cf,0x428ffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k16off : Excluded 20 5 fl2k16 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k16 = false).symm.trans (complete 20 5 live le fl2k16 rfl nd))

def fl2k17 : List ℕ := [0xffb92ffff3,0x11200333,0xffa80fffc0,0x45000cf,0x428ffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k17off : Excluded 20 5 fl2k17 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k17 = false).symm.trans (complete 20 5 live le fl2k17 rfl nd))

def fl2k18 : List ℕ := [0x11200033,0x11200333,0xffa80fffc0,0x45000cf,0x428ffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k18off : Excluded 20 5 fl2k18 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k18 = false).symm.trans (complete 20 5 live le fl2k18 rfl nd))

def fl2k19 : List ℕ := [0xffa80ffcc0,0x11200333,0xffa80fffc0,0x45000cf,0x428ffc3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k19off : Excluded 20 5 fl2k19 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k19 = false).symm.trans (complete 20 5 live le fl2k19 rfl nd))

def fl2k20 : List ℕ := [0xffc00,0x428ffc3c,0xffa80fffc0,0x45000cf,0x11200333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k20off : Excluded 20 5 fl2k20 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k20 = false).symm.trans (complete 20 5 live le fl2k20 rfl nd))

def fl2k21 : List ℕ := [0xffea8ffffc,0x428ffc3c,0xffa80fffc0,0x45000cf,0x11200333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k21off : Excluded 20 5 fl2k21 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k21 = false).symm.trans (complete 20 5 live le fl2k21 rfl nd))

def fl2k22 : List ℕ := [0x4280003c,0x428ffc3c,0xffa80fffc0,0x45000cf,0x11200333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k22off : Excluded 20 5 fl2k22 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k22 = false).symm.trans (complete 20 5 live le fl2k22 rfl nd))

def fl2k23 : List ℕ := [0xffa80003c0,0x428ffc3c,0xffa80fffc0,0x45000cf,0x11200333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl2k23off : Excluded 20 5 fl2k23 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl2k23 = false).symm.trans (complete 20 5 live le fl2k23 rfl nd))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor2 : Floor 20 fl2 := by
  apply rawFloor (l:=6) rfl (by decide +kernel) (by decide +kernel)
  apply join_exclusions (by decide +kernel)
  intro v hv
  rw [show successors 20 5 fl2.basis = [fl2k0,fl2k1,fl2k2,fl2k3,fl2k4,fl2k5,fl2k6,fl2k7,fl2k8,fl2k9,fl2k10,fl2k11,fl2k12,fl2k13,fl2k14,fl2k15,fl2k16,fl2k17,fl2k18,fl2k19,fl2k20,fl2k21,fl2k22,fl2k23] by decide +kernel] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fl2k0off
  · exact fl2k1off
  · exact fl2k2off
  · exact fl2k3off
  · exact fl2k4off
  · exact fl2k5off
  · exact fl2k6off
  · exact fl2k7off
  · exact fl2k8off
  · exact fl2k9off
  · exact fl2k10off
  · exact fl2k11off
  · exact fl2k12off
  · exact fl2k13off
  · exact fl2k14off
  · exact fl2k15off
  · exact fl2k16off
  · exact fl2k17off
  · exact fl2k18off
  · exact fl2k19off
  · exact fl2k20off
  · exact fl2k21off
  · exact fl2k22off
  · exact fl2k23off

def fl3 : FloorData := ⟨0xfcf30,7,[0x41100c330,0x1042030c30,0x40a00c3fcf,0xab0cfff0cf]⟩

def fl3k0 : List ℕ := [0x30,0x41100c330,0x1042030c30,0x40a00c3fcf,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k0off : Excluded 20 5 fl3k0 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k0 = false).symm.trans (complete 20 5 live le fl3k0 rfl nd))

def fl3k1 : List ℕ := [0x145303cf30,0x41100c330,0x1042030c30,0x40a00c3fcf,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k1off : Excluded 20 5 fl3k1 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k1 = false).symm.trans (complete 20 5 live le fl3k1 rfl nd))

def fl3k2 : List ℕ := [0x41100c300,0x41100c330,0x1042030c30,0x40a00c3fcf,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k2off : Excluded 20 5 fl3k2 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k2 = false).symm.trans (complete 20 5 live le fl3k2 rfl nd))

def fl3k3 : List ℕ := [0x1042030c00,0x41100c330,0x1042030c30,0x40a00c3fcf,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k3off : Excluded 20 5 fl3k3 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k3 = false).symm.trans (complete 20 5 live le fl3k3 rfl nd))

def fl3k4 : List ℕ := [0x300,0x41100c330,0x40a00c3fcf,0x1042030c30,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k4off : Excluded 20 5 fl3k4 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k4 = false).symm.trans (complete 20 5 live le fl3k4 rfl nd))

def fl3k5 : List ℕ := [0x44b10cffff,0x41100c330,0x40a00c3fcf,0x1042030c30,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k5off : Excluded 20 5 fl3k5 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k5 = false).symm.trans (complete 20 5 live le fl3k5 rfl nd))

def fl3k6 : List ℕ := [0x41100c030,0x41100c330,0x40a00c3fcf,0x1042030c30,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k6off : Excluded 20 5 fl3k6 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k6 = false).symm.trans (complete 20 5 live le fl3k6 rfl nd))

def fl3k7 : List ℕ := [0x40a00c3ccf,0x41100c330,0x40a00c3fcf,0x1042030c30,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k7off : Excluded 20 5 fl3k7 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k7 = false).symm.trans (complete 20 5 live le fl3k7 rfl nd))

def fl3k8 : List ℕ := [0xc000,0x41100c330,0xab0cfff0cf,0x1042030c30,0x40a00c3fcf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k8off : Excluded 20 5 fl3k8 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k8 = false).symm.trans (complete 20 5 live le fl3k8 rfl nd))

def fl3k9 : List ℕ := [0xaf1dfff3ff,0x41100c330,0xab0cfff0cf,0x1042030c30,0x40a00c3fcf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k9off : Excluded 20 5 fl3k9 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k9 = false).symm.trans (complete 20 5 live le fl3k9 rfl nd))

def fl3k10 : List ℕ := [0x411000330,0x41100c330,0xab0cfff0cf,0x1042030c30,0x40a00c3fcf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k10off : Excluded 20 5 fl3k10 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k10 = false).symm.trans (complete 20 5 live le fl3k10 rfl nd))

def fl3k11 : List ℕ := [0xab0cff30cf,0x41100c330,0xab0cfff0cf,0x1042030c30,0x40a00c3fcf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k11off : Excluded 20 5 fl3k11 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k11 = false).symm.trans (complete 20 5 live le fl3k11 rfl nd))

def fl3k12 : List ℕ := [0xc00,0x1042030c30,0x40a00c3fcf,0x41100c330,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k12off : Excluded 20 5 fl3k12 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k12 = false).symm.trans (complete 20 5 live le fl3k12 rfl nd))

def fl3k13 : List ℕ := [0x50e20f3fff,0x1042030c30,0x40a00c3fcf,0x41100c330,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k13off : Excluded 20 5 fl3k13 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k13 = false).symm.trans (complete 20 5 live le fl3k13 rfl nd))

def fl3k14 : List ℕ := [0x1042030030,0x1042030c30,0x40a00c3fcf,0x41100c330,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k14off : Excluded 20 5 fl3k14 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k14 = false).symm.trans (complete 20 5 live le fl3k14 rfl nd))

def fl3k15 : List ℕ := [0x40a00c33cf,0x1042030c30,0x40a00c3fcf,0x41100c330,0xab0cfff0cf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k15off : Excluded 20 5 fl3k15 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k15 = false).symm.trans (complete 20 5 live le fl3k15 rfl nd))

def fl3k16 : List ℕ := [0x30000,0x1042030c30,0xab0cfff0cf,0x41100c330,0x40a00c3fcf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k16off : Excluded 20 5 fl3k16 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k16 = false).symm.trans (complete 20 5 live le fl3k16 rfl nd))

def fl3k17 : List ℕ := [0xbb4efffcff,0x1042030c30,0xab0cfff0cf,0x41100c330,0x40a00c3fcf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k17off : Excluded 20 5 fl3k17 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k17 = false).symm.trans (complete 20 5 live le fl3k17 rfl nd))

def fl3k18 : List ℕ := [0x1042000c30,0x1042030c30,0xab0cfff0cf,0x41100c330,0x40a00c3fcf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k18off : Excluded 20 5 fl3k18 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k18 = false).symm.trans (complete 20 5 live le fl3k18 rfl nd))

def fl3k19 : List ℕ := [0xab0cfcf0cf,0x1042030c30,0xab0cfff0cf,0x41100c330,0x40a00c3fcf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k19off : Excluded 20 5 fl3k19 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k19 = false).symm.trans (complete 20 5 live le fl3k19 rfl nd))

def fl3k20 : List ℕ := [0xc30cf,0x40a00c3fcf,0xab0cfff0cf,0x41100c330,0x1042030c30]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k20off : Excluded 20 5 fl3k20 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k20 = false).symm.trans (complete 20 5 live le fl3k20 rfl nd))

def fl3k21 : List ℕ := [0xebacffffcf,0x40a00c3fcf,0xab0cfff0cf,0x41100c330,0x1042030c30]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k21off : Excluded 20 5 fl3k21 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k21 = false).symm.trans (complete 20 5 live le fl3k21 rfl nd))

def fl3k22 : List ℕ := [0x40a0000f00,0x40a00c3fcf,0xab0cfff0cf,0x41100c330,0x1042030c30]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k22off : Excluded 20 5 fl3k22 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k22 = false).symm.trans (complete 20 5 live le fl3k22 rfl nd))

def fl3k23 : List ℕ := [0xab0cf3c000,0x40a00c3fcf,0xab0cfff0cf,0x41100c330,0x1042030c30]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl3k23off : Excluded 20 5 fl3k23 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl3k23 = false).symm.trans (complete 20 5 live le fl3k23 rfl nd))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor3 : Floor 20 fl3 := by
  apply rawFloor (l:=6) rfl (by decide +kernel) (by decide +kernel)
  apply join_exclusions (by decide +kernel)
  intro v hv
  rw [show successors 20 5 fl3.basis = [fl3k0,fl3k1,fl3k2,fl3k3,fl3k4,fl3k5,fl3k6,fl3k7,fl3k8,fl3k9,fl3k10,fl3k11,fl3k12,fl3k13,fl3k14,fl3k15,fl3k16,fl3k17,fl3k18,fl3k19,fl3k20,fl3k21,fl3k22,fl3k23] by decide +kernel] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fl3k0off
  · exact fl3k1off
  · exact fl3k2off
  · exact fl3k3off
  · exact fl3k4off
  · exact fl3k5off
  · exact fl3k6off
  · exact fl3k7off
  · exact fl3k8off
  · exact fl3k9off
  · exact fl3k10off
  · exact fl3k11off
  · exact fl3k12off
  · exact fl3k13off
  · exact fl3k14off
  · exact fl3k15off
  · exact fl3k16off
  · exact fl3k17off
  · exact fl3k18off
  · exact fl3k19off
  · exact fl3k20off
  · exact fl3k21off
  · exact fl3k22off
  · exact fl3k23off

def fl4 : FloorData := ⟨0xf3ccc,7,[0x1044030cc,0x1040830c0c,0x40880ccff3,0xae333ff333]⟩

def fl4k0 : List ℕ := [0xc,0x1044030cc,0x1040830c0c,0x40880ccff3,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k0off : Excluded 20 5 fl4k0 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k0 = false).symm.trans (complete 20 5 live le fl4k0 rfl nd))

def fl4k1 : List ℕ := [0x1144c33ccc,0x1044030cc,0x1040830c0c,0x40880ccff3,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k1off : Excluded 20 5 fl4k1 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k1 = false).symm.trans (complete 20 5 live le fl4k1 rfl nd))

def fl4k2 : List ℕ := [0x1044030c0,0x1044030cc,0x1040830c0c,0x40880ccff3,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k2off : Excluded 20 5 fl4k2 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k2 = false).symm.trans (complete 20 5 live le fl4k2 rfl nd))

def fl4k3 : List ℕ := [0x1040830c00,0x1044030cc,0x1040830c0c,0x40880ccff3,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k3off : Excluded 20 5 fl4k3 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k3 = false).symm.trans (complete 20 5 live le fl4k3 rfl nd))

def fl4k4 : List ℕ := [0xc0,0x1044030cc,0x40880ccff3,0x1040830c0c,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k4off : Excluded 20 5 fl4k4 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k4 = false).symm.trans (complete 20 5 live le fl4k4 rfl nd))

def fl4k5 : List ℕ := [0x418c4cffff,0x1044030cc,0x40880ccff3,0x1040830c0c,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k5off : Excluded 20 5 fl4k5 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k5 = false).symm.trans (complete 20 5 live le fl4k5 rfl nd))

def fl4k6 : List ℕ := [0x10440300c,0x1044030cc,0x40880ccff3,0x1040830c0c,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k6off : Excluded 20 5 fl4k6 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k6 = false).symm.trans (complete 20 5 live le fl4k6 rfl nd))

def fl4k7 : List ℕ := [0x40880ccf33,0x1044030cc,0x40880ccff3,0x1040830c0c,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k7off : Excluded 20 5 fl4k7 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k7 = false).symm.trans (complete 20 5 live le fl4k7 rfl nd))

def fl4k8 : List ℕ := [0x3000,0x1044030cc,0xae333ff333,0x1040830c0c,0x40880ccff3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k8off : Excluded 20 5 fl4k8 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k8 = false).symm.trans (complete 20 5 live le fl4k8 rfl nd))

def fl4k9 : List ℕ := [0xaf377ff3ff,0x1044030cc,0xae333ff333,0x1040830c0c,0x40880ccff3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k9off : Excluded 20 5 fl4k9 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k9 = false).symm.trans (complete 20 5 live le fl4k9 rfl nd))

def fl4k10 : List ℕ := [0x1044000cc,0x1044030cc,0xae333ff333,0x1040830c0c,0x40880ccff3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k10off : Excluded 20 5 fl4k10 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k10 = false).symm.trans (complete 20 5 live le fl4k10 rfl nd))

def fl4k11 : List ℕ := [0xae333fc333,0x1044030cc,0xae333ff333,0x1040830c0c,0x40880ccff3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k11off : Excluded 20 5 fl4k11 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k11 = false).symm.trans (complete 20 5 live le fl4k11 rfl nd))

def fl4k12 : List ℕ := [0xc00,0x1040830c0c,0x40880ccff3,0x1044030cc,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k12off : Excluded 20 5 fl4k12 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k12 = false).symm.trans (complete 20 5 live le fl4k12 rfl nd))

def fl4k13 : List ℕ := [0x50c88fcfff,0x1040830c0c,0x40880ccff3,0x1044030cc,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k13off : Excluded 20 5 fl4k13 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k13 = false).symm.trans (complete 20 5 live le fl4k13 rfl nd))

def fl4k14 : List ℕ := [0x104083000c,0x1040830c0c,0x40880ccff3,0x1044030cc,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k14off : Excluded 20 5 fl4k14 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k14 = false).symm.trans (complete 20 5 live le fl4k14 rfl nd))

def fl4k15 : List ℕ := [0x40880cc3f3,0x1040830c0c,0x40880ccff3,0x1044030cc,0xae333ff333]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k15off : Excluded 20 5 fl4k15 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k15 = false).symm.trans (complete 20 5 live le fl4k15 rfl nd))

def fl4k16 : List ℕ := [0x30000,0x1040830c0c,0xae333ff333,0x1044030cc,0x40880ccff3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k16off : Excluded 20 5 fl4k16 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k16 = false).symm.trans (complete 20 5 live le fl4k16 rfl nd))

def fl4k17 : List ℕ := [0xbe73bfff3f,0x1040830c0c,0xae333ff333,0x1044030cc,0x40880ccff3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k17off : Excluded 20 5 fl4k17 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k17 = false).symm.trans (complete 20 5 live le fl4k17 rfl nd))

def fl4k18 : List ℕ := [0x1040800c0c,0x1040830c0c,0xae333ff333,0x1044030cc,0x40880ccff3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k18off : Excluded 20 5 fl4k18 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k18 = false).symm.trans (complete 20 5 live le fl4k18 rfl nd))

def fl4k19 : List ℕ := [0xae333cf333,0x1040830c0c,0xae333ff333,0x1044030cc,0x40880ccff3]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k19off : Excluded 20 5 fl4k19 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k19 = false).symm.trans (complete 20 5 live le fl4k19 rfl nd))

def fl4k20 : List ℕ := [0xcc333,0x40880ccff3,0xae333ff333,0x1044030cc,0x1040830c0c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k20off : Excluded 20 5 fl4k20 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k20 = false).symm.trans (complete 20 5 live le fl4k20 rfl nd))

def fl4k21 : List ℕ := [0xeebb3ffff3,0x40880ccff3,0xae333ff333,0x1044030cc,0x1040830c0c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k21off : Excluded 20 5 fl4k21 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k21 = false).symm.trans (complete 20 5 live le fl4k21 rfl nd))

def fl4k22 : List ℕ := [0x4088000cc0,0x40880ccff3,0xae333ff333,0x1044030cc,0x1040830c0c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k22off : Excluded 20 5 fl4k22 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k22 = false).symm.trans (complete 20 5 live le fl4k22 rfl nd))

def fl4k23 : List ℕ := [0xae33333000,0x40880ccff3,0xae333ff333,0x1044030cc,0x1040830c0c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fl4k23off : Excluded 20 5 fl4k23 := by
  intro h
  obtain ⟨k,le,live,nd⟩ := h
  exact Bool.noConfusion ((by decide +kernel : search 20 5 fl4k23 = false).symm.trans (complete 20 5 live le fl4k23 rfl nd))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor4 : Floor 20 fl4 := by
  apply rawFloor (l:=6) rfl (by decide +kernel) (by decide +kernel)
  apply join_exclusions (by decide +kernel)
  intro v hv
  rw [show successors 20 5 fl4.basis = [fl4k0,fl4k1,fl4k2,fl4k3,fl4k4,fl4k5,fl4k6,fl4k7,fl4k8,fl4k9,fl4k10,fl4k11,fl4k12,fl4k13,fl4k14,fl4k15,fl4k16,fl4k17,fl4k18,fl4k19,fl4k20,fl4k21,fl4k22,fl4k23] by decide +kernel] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fl4k0off
  · exact fl4k1off
  · exact fl4k2off
  · exact fl4k3off
  · exact fl4k4off
  · exact fl4k5off
  · exact fl4k6off
  · exact fl4k7off
  · exact fl4k8off
  · exact fl4k9off
  · exact fl4k10off
  · exact fl4k11off
  · exact fl4k12off
  · exact fl4k13off
  · exact fl4k14off
  · exact fl4k15off
  · exact fl4k16off
  · exact fl4k17off
  · exact fl4k18off
  · exact fl4k19off
  · exact fl4k20off
  · exact fl4k21off
  · exact fl4k22off
  · exact fl4k23off

def fl5 : FloorData := ⟨0xf0c00,4,[0x1040030c00,0x40800cffff,0xaf3ffff3ff]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor5 : Floor 20 fl5 := floorChecked (by decide +kernel)

def fl6 : FloorData := ⟨0xc30c0,4,[0x1040030c0,0x40080fcfff,0xbef3ffff3f]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor6 : Floor 20 fl6 := floorChecked (by decide +kernel)

def fl7 : FloorData := ⟨0xcc300,4,[0x41000c300,0x40200f3fff,0xbbcffffcff]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor7 : Floor 20 fl7 := floorChecked (by decide +kernel)

def fl8 : FloorData := ⟨0xf003,4,[0x100103003,0x4002fcfff,0xfaffcffffc]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor8 : Floor 20 fl8 := floorChecked (by decide +kernel)

def fl9 : FloorData := ⟨0x3c3,4,[0x41000c3,0x102fff3f,0xffebcffffc]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor9 : Floor 20 fl9 := floorChecked (by decide +kernel)

def fl10 : FloorData := ⟨0x3c030,4,[0x40100c030,0x10020f3fff,0xebfcffffcf]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor10 : Floor 20 fl10 := floorChecked (by decide +kernel)

def fl11 : FloorData := ⟨0xf30,4,[0x11000330,0x420ffcff,0xffacffffcf]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor11 : Floor 20 fl11 := floorChecked (by decide +kernel)

def fl12 : FloorData := ⟨0x3300c,4,[0x10040300c,0x10008fcfff,0xeeff3ffff3]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor12 : Floor 20 fl12 := floorChecked (by decide +kernel)

def fl13 : FloorData := ⟨0xccc,4,[0x44000cc,0x408fff3f,0xffbb3ffff3]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor13 : Floor 20 fl13 := floorChecked (by decide +kernel)

def fl14 : FloorData := ⟨0x3f,4,[0x50000f,0x12ffff3,0xfffe8ffffc]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floor14 : Floor 20 fl14 := floorChecked (by decide +kernel)

def floorData (i : ℕ) : FloorData := if i < 7 then if i < 3 then if i < 1 then fl0 else if i < 2 then fl1 else fl2 else if i < 5 then if i < 4 then fl3 else fl4 else if i < 6 then fl5 else fl6 else if i < 11 then if i < 9 then if i < 8 then fl7 else fl8 else if i < 10 then fl9 else fl10 else if i < 13 then if i < 12 then fl11 else fl12 else if i < 14 then fl13 else fl14

def receipt (i : ℕ) : ℕ × ℕ := if i < 174 then if i < 87 then if i < 43 then if i < 21 then if i < 10 then if i < 5 then if i < 2 then if i < 1 then (0,0x86) else (1,0xd6086) else if i < 3 then (2,0x11a0d6086) else if i < 4 then (0,0xd6086) else (3,0xd6086) else if i < 7 then if i < 6 then (4,0xd6086) else (2,0x11b0d6086) else if i < 8 then (0,0xd7086) else if i < 9 then (3,0xd7086) else (4,0xd7086) else if i < 15 then if i < 12 then if i < 11 then (5,0x87) else (6,0x87) else if i < 13 then (7,0x87) else if i < 14 then (2,0xd6086) else (0,0x116086) else if i < 18 then if i < 16 then (3,0x116086) else if i < 17 then (4,0x116086) else (1,0x11a0d6086) else if i < 19 then (1,0x11b0d6086) else if i < 20 then (0,0x117086) else (3,0x117086) else if i < 32 then if i < 26 then if i < 23 then if i < 22 then (4,0x117086) else (5,0xc7) else if i < 24 then (6,0xc7) else if i < 25 then (7,0xc7) else (5,0x0) else if i < 29 then if i < 27 then (5,0x86) else if i < 28 then (6,0x86) else (4,0xc60ca086) else if i < 30 then (7,0x0) else if i < 31 then (3,0xca086) else (6,0x0) else if i < 37 then if i < 34 then if i < 33 then (7,0x86) else (3,0xc60ca086) else if i < 35 then (4,0xca086) else if i < 36 then (5,0xc6) else (6,0xc6) else if i < 40 then if i < 38 then (4,0x10610a086) else if i < 39 then (3,0x10a086) else (7,0xc6) else if i < 41 then (3,0x10610a086) else if i < 42 then (4,0x10a086) else (3,0x86) else if i < 65 then if i < 54 then if i < 48 then if i < 45 then if i < 44 then (4,0xca0c6086) else (0,0xc6086) else if i < 46 then (0,0xca0c6086) else if i < 47 then (4,0xc6086) else (4,0x10a106086) else if i < 51 then if i < 49 then (0,0x106086) else if i < 50 then (0,0x10a106086) else (4,0x106086) else if i < 52 then (4,0x86) else if i < 53 then (3,0xca0c6086) else (0,0xca086) else if i < 59 then if i < 56 then if i < 55 then (0,0xc60ca086) else (3,0xc6086) else if i < 57 then (3,0x10a106086) else if i < 58 then (0,0x10a086) else (0,0x10610a086) else if i < 62 then if i < 60 then (3,0x106086) else if i < 61 then (8,0x86) else (9,0x86) else if i < 63 then (1,0xd7086) else if i < 64 then (2,0x11a0d7086) else (3,0xd6087) else if i < 76 then if i < 70 then if i < 67 then if i < 66 then (4,0xd6087) else (2,0xd7086) else if i < 68 then (3,0x116087) else if i < 69 then (4,0x116087) else (1,0x11a0d7086) else if i < 73 then if i < 71 then (3,0x87) else if i < 72 then (4,0xc6087) else (10,0x87) else if i < 74 then (4,0x106087) else if i < 75 then (11,0x87) else (4,0x87) else if i < 81 then if i < 78 then if i < 77 then (3,0xc6087) else (12,0x87) else if i < 79 then (3,0x106087) else if i < 80 then (13,0x87) else (1,0x86) else if i < 84 then if i < 82 then (2,0x116086) else if i < 83 then (1,0x116086) else (3,0x1160c6) else if i < 85 then (4,0x1160c6) else if i < 86 then (0,0x11a0d6086) else (1,0x117086) else if i < 130 then if i < 108 then if i < 97 then if i < 92 then if i < 89 then if i < 88 then (3,0x1170c6) else (4,0x1170c6) else if i < 90 then (0,0x11b0d6086) else if i < 91 then (5,0xcb) else (12,0xc7) else if i < 94 then if i < 93 then (10,0xc7) else (5,0xca) else if i < 95 then (12,0xc6) else if i < 96 then (4,0x10610e0c6) else (10,0x0) else if i < 102 then if i < 99 then if i < 98 then (3,0x10e0c6) else (12,0x0) else if i < 100 then (10,0xc6) else if i < 101 then (3,0x10610e0c6) else (4,0x10e0c6) else if i < 105 then if i < 103 then (3,0xc6) else if i < 104 then (12,0x86) else (4,0xca0860c6) else if i < 106 then (1,0xc6086) else if i < 107 then (10,0x86) else (1,0xca0c6086) else if i < 119 then if i < 113 then if i < 110 then if i < 109 then (4,0x860c6) else (4,0x10e1060c6) else if i < 111 then (1,0x106086) else if i < 112 then (1,0x10a106086) else (4,0x1060c6) else if i < 116 then if i < 114 then (4,0xc6) else if i < 115 then (3,0xca0860c6) else (1,0xca086) else if i < 117 then (1,0xc60ca086) else if i < 118 then (3,0x860c6) else (3,0x10e1060c6) else if i < 124 then if i < 121 then if i < 120 then (1,0x10a086) else (1,0x10610a086) else if i < 122 then (3,0x1060c6) else if i < 123 then (2,0x18e116086) else (1,0x14e086) else if i < 127 then if i < 125 then (3,0x14a0c6) else if i < 126 then (4,0x14a0c6) else (2,0x190116086) else if i < 128 then (1,0x150086) else if i < 129 then (3,0x14c0c6) else (4,0x14c0c6) else if i < 152 then if i < 141 then if i < 135 then if i < 132 then if i < 131 then (5,0x88) else (12,0x4c) else if i < 133 then (10,0x4c) else if i < 134 then (4,0x860ca0c6) else (3,0xca0c6) else if i < 138 then if i < 136 then (3,0x860ca0c6) else if i < 137 then (4,0xca0c6) else (14,0x86) else if i < 139 then (2,0xda117086) else if i < 140 then (3,0x960c7) else (4,0x960c7) else if i < 146 then if i < 143 then if i < 142 then (2,0x117086) else (3,0x1160c7) else if i < 144 then (4,0x1160c7) else if i < 145 then (0,0x11a0d7086) else (3,0xc7) else if i < 149 then if i < 147 then (4,0x860c7) else if i < 148 then (4,0x1060c7) else (11,0xc7) else if i < 150 then (4,0xc7) else if i < 151 then (3,0x860c7) else (3,0x1060c7) else if i < 163 then if i < 157 then if i < 154 then if i < 153 then (13,0xc7) else (2,0x86) else if i < 155 then (3,0x106) else if i < 156 then (13,0x0) else (13,0x86) else if i < 160 then if i < 158 then (4,0x10a086106) else if i < 159 then (11,0x0) else (2,0xc6086) else if i < 161 then (11,0x86) else if i < 162 then (2,0xca0c6086) else (4,0x86106) else if i < 168 then if i < 165 then if i < 164 then (13,0xc6) else (4,0x10e0c6106) else if i < 166 then (2,0x106086) else if i < 167 then (11,0xc6) else (2,0x10a106086) else if i < 171 then if i < 169 then (4,0xc6106) else if i < 170 then (4,0x106) else (3,0x10a086106) else if i < 172 then (2,0xca086) else if i < 173 then (2,0xc60ca086) else (3,0x86106) else if i < 261 then if i < 217 then if i < 195 then if i < 184 then if i < 179 then if i < 176 then if i < 175 then (3,0x10e0c6106) else (2,0x10a086) else if i < 177 then (2,0x10610a086) else if i < 178 then (3,0xc6106) else (2,0x14e086) else if i < 181 then if i < 180 then (3,0x14a106) else (4,0x14a106) else if i < 182 then (1,0x18e116086) else if i < 183 then (2,0x150086) else (1,0x190116086) else if i < 189 then if i < 186 then if i < 185 then (3,0x14c106) else (4,0x14c106) else if i < 187 then (5,0xc8) else if i < 188 then (13,0x4c) else (11,0x4c) else if i < 192 then if i < 190 then (4,0x8610a106) else if i < 191 then (3,0x10a106) else (3,0x8610a106) else if i < 193 then (4,0x10a106) else if i < 194 then (2,0x152086) else (3,0x14e106) else if i < 206 then if i < 200 then if i < 197 then if i < 196 then (4,0x14e106) else (0,0x18e116086) else if i < 198 then (2,0x154086) else if i < 199 then (3,0x150106) else (4,0x150106) else if i < 203 then if i < 201 then (0,0x190116086) else if i < 202 then (5,0xcc) else (13,0x50) else if i < 204 then (11,0x50) else if i < 205 then (4,0xc610e106) else (3,0x10e106) else if i < 211 then if i < 208 then if i < 207 then (3,0xc610e106) else (4,0x10e106) else if i < 209 then (1,0xda117086) else if i < 210 then (3,0x96107) else (4,0x96107) else if i < 214 then if i < 212 then (3,0xd6107) else if i < 213 then (4,0xd6107) else (0,0xda117086) else if i < 215 then (3,0x107) else if i < 216 then (4,0x86107) else (4,0xc6107) else if i < 239 then if i < 228 then if i < 222 then if i < 219 then if i < 218 then (4,0x107) else (3,0x86107) else if i < 220 then (3,0xc6107) else if i < 221 then (3,0x0) else (4,0x0) else if i < 225 then if i < 223 then (3,0xca) else if i < 224 then (3,0x860ca) else (3,0xcb) else if i < 226 then (0,0xc7086) else if i < 227 then (3,0x10a) else (3,0x8610a) else if i < 233 then if i < 230 then if i < 229 then (3,0x10b) else (0,0x107086) else if i < 231 then (3,0x1460ca) else if i < 232 then (3,0x14610a) else (4,0xc7086) else if i < 236 then if i < 234 then (4,0x107086) else if i < 235 then (3,0x10e086) else (4,0x10e086) else if i < 237 then (1,0x8e0c6086) else if i < 238 then (2,0x8e0c6086) else (0,0x10e086) else if i < 250 then if i < 244 then if i < 241 then if i < 240 then (3,0x8610e) else (3,0x10e) else if i < 242 then (3,0xc610e) else if i < 243 then (3,0x10f) else (1,0x107086) else if i < 247 then if i < 245 then (3,0x14610e) else if i < 246 then (4,0x870c6) else (4,0x1070c6) else if i < 248 then (3,0x10a0c6) else if i < 249 then (4,0x10a0c6) else (1,0x4e0ca086) else if i < 255 then if i < 252 then if i < 251 then (2,0x92106086) else (1,0x4e086) else if i < 253 then (1,0xca04e086) else if i < 254 then (3,0xc60ca) else (1,0x50086) else if i < 258 then if i < 256 then (3,0xcc) else if i < 257 then (1,0x10e086) else (3,0xc610a) else if i < 259 then (4,0x87106) else if i < 260 then (4,0xc7106) else (3,0xca106) else if i < 304 then if i < 282 then if i < 271 then if i < 266 then if i < 263 then if i < 262 then (4,0xca106) else (2,0x4e0ca086) else if i < 264 then (2,0x5210a086) else if i < 265 then (2,0x4e086) else (2,0xca04e086) else if i < 268 then if i < 267 then (3,0x10610a) else (2,0x50086) else if i < 269 then (3,0x10c) else if i < 270 then (2,0x10e086) else (3,0x1060ca) else if i < 276 then if i < 273 then if i < 272 then (2,0x52086) else (2,0x10a052086) else if i < 274 then (3,0x10610e) else if i < 275 then (2,0x54086) else (3,0x110) else if i < 279 then if i < 277 then (4,0xca) else if i < 278 then (4,0x860ca) else (4,0xcb) else if i < 280 then (0,0xcb086) else if i < 281 then (4,0x10a) else (4,0x8610a) else if i < 293 then if i < 287 then if i < 284 then if i < 283 then (4,0x10b) else (0,0x10b086) else if i < 285 then (4,0x1460ca) else if i < 286 then (4,0x14610a) else (3,0xc7086) else if i < 290 then if i < 288 then (3,0x107086) else if i < 289 then (4,0x8610e) else (4,0x10e) else if i < 291 then (4,0xc610e) else if i < 292 then (4,0x10f) else (1,0x10b086) else if i < 298 then if i < 295 then if i < 294 then (4,0x14610e) else (3,0x870c6) else if i < 296 then (3,0x1070c6) else if i < 297 then (1,0x8e086) else (1,0xc608e086) else if i < 301 then if i < 299 then (4,0xc60ca) else if i < 300 then (1,0x90086) else (4,0xcc) else if i < 302 then (4,0xc610a) else if i < 303 then (3,0x87106) else (3,0xc7106) else if i < 326 then if i < 315 then if i < 309 then if i < 306 then if i < 305 then (2,0x8e086) else (2,0xc608e086) else if i < 307 then (4,0x10610a) else if i < 308 then (2,0x90086) else (4,0x10c) else if i < 312 then if i < 310 then (4,0x1060ca) else if i < 311 then (2,0x92086) else (2,0x106092086) else if i < 313 then (4,0x10610e) else if i < 314 then (2,0x94086) else (4,0x110) else if i < 320 then if i < 317 then if i < 316 then (3,0x10e10a0ca) else (3,0x10a0ca) else if i < 318 then (3,0x10a10e0ca) else if i < 319 then (3,0x10e0ca) else (2,0x19610e086) else if i < 323 then if i < 321 then (3,0x1480ca) else if i < 322 then (4,0xc60860ca) else (3,0xc60860ca) else if i < 324 then (4,0x860c60ca) else if i < 325 then (3,0x860c60ca) else (3,0x10e0ca10a) else if i < 337 then if i < 331 then if i < 328 then if i < 327 then (3,0xca10a) else (1,0x19610e086) else if i < 329 then (3,0x14810a) else if i < 330 then (4,0x10608610a) else (3,0x10608610a) else if i < 334 then if i < 332 then (4,0x8610610a) else if i < 333 then (3,0x8610610a) else (3,0xca10e10a) else if i < 335 then (3,0x10e10a) else if i < 336 then (0,0x19610e086) else (3,0x14810e) else if i < 342 then if i < 339 then if i < 338 then (4,0x1060c610e) else (3,0x1060c610e) else if i < 340 then (4,0xc610610e) else if i < 341 then (3,0xc610610e) else (3,0x10a0ca10e) else if i < 345 then if i < 343 then (3,0xca10e) else if i < 344 then (3,0xca10a10e) else (3,0x10a10e) else if i < 346 then (0,0x0) else if i < 347 then (1,0x0) else (2,0x0)

def database (i : ℕ) : FloorData × ℕ := (floorData (receipt i).1,(receipt i).2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem floorOk (i : ℕ) : Floor 20 (floorData i) := by
  unfold floorData
  repeat' split
  all_goals first | exact floor0 | exact floor1 | exact floor2 | exact floor3 | exact floor4 | exact floor5 | exact floor6 | exact floor7 | exact floor8 | exact floor9 | exact floor10 | exact floor11 | exact floor12 | exact floor13 | exact floor14

theorem certifiedDB : Certified 20 database := fun i => floorOk (receipt i).1

def s0 : List ℕ := [0x3,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def s1 : List ℕ := [0x51570f3ff,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def s2 : List ℕ := [0x1045030cc,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def s3 : List ℕ := [0x41120c330,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def s4 : List ℕ := [0xc,0x1045030cf,0x1042830c3c,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def s5 : List ℕ := [0x1146d33cff,0x1045030cf,0x1042830c3c,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def s6 : List ℕ := [0x1045030c3,0x1045030cf,0x1042830c3c,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def s7 : List ℕ := [0x1042830c30,0x1045030cf,0x1042830c3c,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def s8 : List ℕ := [0xc0,0x1045030cf,0x40a80c0fc0,0x41120c333,0x1042830c3c,0xaa000ff000]

def s9 : List ℕ := [0x41ac5c3fcf,0x1045030cf,0x40a80c0fc0,0x41120c333,0x1042830c3c,0xaa000ff000]

def s10 : List ℕ := [0x10450300f,0x1045030cf,0x40a80c0fc0,0x41120c333,0x1042830c3c,0xaa000ff000]

def s11 : List ℕ := [0x40a80c0f00,0x1045030cf,0x40a80c0fc0,0x41120c333,0x1042830c3c,0xaa000ff000]

def s12 : List ℕ := [0x3000,0x1045030cf,0xaa000ff000,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def s13 : List ℕ := [0xab045ff0cf,0x1045030cf,0xaa000ff000,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def s14 : List ℕ := [0x1045000cf,0x1045030cf,0xaa000ff000,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def s15 : List ℕ := [0xaa000fc000,0x1045030cf,0xaa000ff000,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def s16 : List ℕ := [0x30,0x41120c333,0x1042830c3c,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def s17 : List ℕ := [0x1453a3cf3f,0x41120c333,0x1042830c3c,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def s18 : List ℕ := [0x41120c303,0x41120c333,0x1042830c3c,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def s19 : List ℕ := [0x1042830c0c,0x41120c333,0x1042830c3c,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def s20 : List ℕ := [0x300,0x41120c333,0x40a80c0fc0,0x1045030cf,0x1042830c3c,0xaa000ff000]

def s21 : List ℕ := [0x44b92ccff3,0x41120c333,0x40a80c0fc0,0x1045030cf,0x1042830c3c,0xaa000ff000]

def s22 : List ℕ := [0x41120c033,0x41120c333,0x40a80c0fc0,0x1045030cf,0x1042830c3c,0xaa000ff000]

def s23 : List ℕ := [0x40a80c0cc0,0x41120c333,0x40a80c0fc0,0x1045030cf,0x1042830c3c,0xaa000ff000]

def s24 : List ℕ := [0xc000,0x41120c333,0xaa000ff000,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def s25 : List ℕ := [0xae112ff333,0x41120c333,0xaa000ff000,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def s26 : List ℕ := [0x411200333,0x41120c333,0xaa000ff000,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def s27 : List ℕ := [0xaa000f3000,0x41120c333,0xaa000ff000,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def s28 : List ℕ := [0xc00,0x1042830c3c,0x40a80c0fc0,0x1045030cf,0x41120c333,0xaa000ff000]

def s29 : List ℕ := [0x50ea8f0ffc,0x1042830c3c,0x40a80c0fc0,0x1045030cf,0x41120c333,0xaa000ff000]

def s30 : List ℕ := [0x104283003c,0x1042830c3c,0x40a80c0fc0,0x1045030cf,0x41120c333,0xaa000ff000]

def s31 : List ℕ := [0x40a80c03c0,0x1042830c3c,0x40a80c0fc0,0x1045030cf,0x41120c333,0xaa000ff000]

def s32 : List ℕ := [0x30000,0x1042830c3c,0xaa000ff000,0x1045030cf,0x41120c333,0x40a80c0fc0]

def s33 : List ℕ := [0xba428ffc3c,0x1042830c3c,0xaa000ff000,0x1045030cf,0x41120c333,0x40a80c0fc0]

def s34 : List ℕ := [0x1042800c3c,0x1042830c3c,0xaa000ff000,0x1045030cf,0x41120c333,0x40a80c0fc0]

def s35 : List ℕ := [0xaa000cf000,0x1042830c3c,0xaa000ff000,0x1045030cf,0x41120c333,0x40a80c0fc0]

def s36 : List ℕ := [0xc0000,0x40a80c0fc0,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c]

def s37 : List ℕ := [0xeaa80fffc0,0x40a80c0fc0,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c]

def s38 : List ℕ := [0x40a8000fc0,0x40a80c0fc0,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c]

def s39 : List ℕ := [0xaa0003f000,0x40a80c0fc0,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c]

def t0 : List ℕ := [0x3c,0x1042830c3c,0x1045030cf,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t1 : List ℕ := [0x3c,0x51570f3ff,0x1042830c3c,0x1045030cf,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t2 : List ℕ := [0x1557f3ffff,0x1042830c3c,0x1045030cf,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t3 : List ℕ := [0x1557f3ffff,0x51570f3ff,0x1042830c3c,0x1045030cf,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t4 : List ℕ := [0x51570f3c3,0x1042830c3c,0x1045030cf,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t5 : List ℕ := [0x51570f3c3,0x51570f3ff,0x1042830c3c,0x1045030cf,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t6 : List ℕ := [0x1042830c00,0x1042830c3c,0x1045030cf,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t7 : List ℕ := [0x1042830c00,0x51570f3ff,0x1042830c3c,0x1045030cf,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t8 : List ℕ := [0x3c0,0x40a80c0fc0,0x1045030cf,0x41120c333,0x1042830c3c,0xaa000ff000]

def t9 : List ℕ := [0x3c0,0x51570f3ff,0x40a80c0fc0,0x1045030cf,0x41120c333,0x1042830c3c,0xaa000ff000]

def t10 : List ℕ := [0x45bd7cffff,0x40a80c0fc0,0x1045030cf,0x41120c333,0x1042830c3c,0xaa000ff000]

def t11 : List ℕ := [0x45bd7cffff,0x51570f3ff,0x40a80c0fc0,0x1045030cf,0x41120c333,0x1042830c3c,0xaa000ff000]

def t12 : List ℕ := [0x51570f03f,0x40a80c0fc0,0x1045030cf,0x41120c333,0x1042830c3c,0xaa000ff000]

def t13 : List ℕ := [0x51570f03f,0x51570f3ff,0x40a80c0fc0,0x1045030cf,0x41120c333,0x1042830c3c,0xaa000ff000]

def t14 : List ℕ := [0x40a80c0c00,0x40a80c0fc0,0x1045030cf,0x41120c333,0x1042830c3c,0xaa000ff000]

def t15 : List ℕ := [0x40a80c0c00,0x51570f3ff,0x40a80c0fc0,0x1045030cf,0x41120c333,0x1042830c3c,0xaa000ff000]

def t16 : List ℕ := [0xf000,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t17 : List ℕ := [0xf000,0x51570f3ff,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t18 : List ℕ := [0xaf157ff3ff,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t19 : List ℕ := [0xaf157ff3ff,0x51570f3ff,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t20 : List ℕ := [0x5157003ff,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t21 : List ℕ := [0x5157003ff,0x51570f3ff,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t22 : List ℕ := [0xaa000f0000,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t23 : List ℕ := [0xaa000f0000,0x51570f3ff,0xaa000ff000,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t24 : List ℕ := [0x41120c330,0x1045030cf,0x41120c333,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t25 : List ℕ := [0x41120c330,0x51570f3ff,0x41120c333,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t26 : List ℕ := [0x41120c330,0x1045030cf,0x51570f3ff,0x41120c333,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t27 : List ℕ := [0x3,0x51570f3ff,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t28 : List ℕ := [0x3,0x1045030cf,0x51570f3ff,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t29 : List ℕ := [0x3,0x41120c333,0x51570f3ff,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t30 : List ℕ := [0x3,0x1045030cf,0x41120c333,0x51570f3ff,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t31 : List ℕ := [0x1045030cc,0x1045030cf,0x51570f3ff,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t32 : List ℕ := [0x1045030cc,0x1045030cf,0x41120c333,0x51570f3ff,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t33 : List ℕ := [0x41120c330,0x41120c333,0x51570f3ff,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t34 : List ℕ := [0x41120c330,0x1045030cf,0x41120c333,0x51570f3ff,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t35 : List ℕ := [0xc,0x1045030cf,0x1042830c3c,0x51570f3ff,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t36 : List ℕ := [0x1146d33cff,0x1042830c3c,0x51570f3ff,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t37 : List ℕ := [0x1146d33cff,0x1045030cf,0x1042830c3c,0x51570f3ff,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t38 : List ℕ := [0x1045030c3,0x1042830c3c,0x51570f3ff,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t39 : List ℕ := [0x1045030c3,0x1045030cf,0x1042830c3c,0x51570f3ff,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t40 : List ℕ := [0x1042830c30,0x1045030cf,0x1042830c3c,0x51570f3ff,0x41120c333,0x40a80c0fc0,0xaa000ff000]

def t41 : List ℕ := [0xc0,0x1045030cf,0x40a80c0fc0,0x51570f3ff,0x41120c333,0x1042830c3c,0xaa000ff000]

def t42 : List ℕ := [0x41ac5c3fcf,0x40a80c0fc0,0x51570f3ff,0x41120c333,0x1042830c3c,0xaa000ff000]

def t43 : List ℕ := [0x41ac5c3fcf,0x1045030cf,0x40a80c0fc0,0x51570f3ff,0x41120c333,0x1042830c3c,0xaa000ff000]

def t44 : List ℕ := [0x10450300f,0x40a80c0fc0,0x51570f3ff,0x41120c333,0x1042830c3c,0xaa000ff000]

def t45 : List ℕ := [0x10450300f,0x1045030cf,0x40a80c0fc0,0x51570f3ff,0x41120c333,0x1042830c3c,0xaa000ff000]

def t46 : List ℕ := [0x40a80c0f00,0x1045030cf,0x40a80c0fc0,0x51570f3ff,0x41120c333,0x1042830c3c,0xaa000ff000]

def t47 : List ℕ := [0x3000,0x1045030cf,0xaa000ff000,0x51570f3ff,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t48 : List ℕ := [0xab045ff0cf,0xaa000ff000,0x51570f3ff,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t49 : List ℕ := [0xab045ff0cf,0x1045030cf,0xaa000ff000,0x51570f3ff,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t50 : List ℕ := [0x1045000cf,0xaa000ff000,0x51570f3ff,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t51 : List ℕ := [0x1045000cf,0x1045030cf,0xaa000ff000,0x51570f3ff,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t52 : List ℕ := [0xaa000fc000,0x1045030cf,0xaa000ff000,0x51570f3ff,0x41120c333,0x1042830c3c,0x40a80c0fc0]

def t53 : List ℕ := [0x1045030cc,0x41120c333,0x1045030cf,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t54 : List ℕ := [0x1045030cc,0x51570f3ff,0x1045030cf,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t55 : List ℕ := [0x1045030cc,0x41120c333,0x51570f3ff,0x1045030cf,0x1042830c3c,0x40a80c0fc0,0xaa000ff000]

def t56 : List ℕ := [0x30,0x41120c333,0x1042830c3c,0x51570f3ff,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def t57 : List ℕ := [0x1453a3cf3f,0x1042830c3c,0x51570f3ff,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def t58 : List ℕ := [0x1453a3cf3f,0x41120c333,0x1042830c3c,0x51570f3ff,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def t59 : List ℕ := [0x41120c303,0x1042830c3c,0x51570f3ff,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def t60 : List ℕ := [0x41120c303,0x41120c333,0x1042830c3c,0x51570f3ff,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def t61 : List ℕ := [0x1042830c0c,0x41120c333,0x1042830c3c,0x51570f3ff,0x1045030cf,0x40a80c0fc0,0xaa000ff000]

def t62 : List ℕ := [0x300,0x41120c333,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x1042830c3c,0xaa000ff000]

def t63 : List ℕ := [0x44b92ccff3,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x1042830c3c,0xaa000ff000]

def t64 : List ℕ := [0x44b92ccff3,0x41120c333,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x1042830c3c,0xaa000ff000]

def t65 : List ℕ := [0x41120c033,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x1042830c3c,0xaa000ff000]

def t66 : List ℕ := [0x41120c033,0x41120c333,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x1042830c3c,0xaa000ff000]

def t67 : List ℕ := [0x40a80c0cc0,0x41120c333,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x1042830c3c,0xaa000ff000]

def t68 : List ℕ := [0xc000,0x41120c333,0xaa000ff000,0x51570f3ff,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def t69 : List ℕ := [0xae112ff333,0xaa000ff000,0x51570f3ff,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def t70 : List ℕ := [0xae112ff333,0x41120c333,0xaa000ff000,0x51570f3ff,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def t71 : List ℕ := [0x411200333,0xaa000ff000,0x51570f3ff,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def t72 : List ℕ := [0x411200333,0x41120c333,0xaa000ff000,0x51570f3ff,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def t73 : List ℕ := [0xaa000f3000,0x41120c333,0xaa000ff000,0x51570f3ff,0x1045030cf,0x1042830c3c,0x40a80c0fc0]

def t74 : List ℕ := [0xc00,0x1042830c3c,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x41120c333,0xaa000ff000]

def t75 : List ℕ := [0x50ea8f0ffc,0x1042830c3c,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x41120c333,0xaa000ff000]

def t76 : List ℕ := [0x104283003c,0x1042830c3c,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x41120c333,0xaa000ff000]

def t77 : List ℕ := [0x40a80c03c0,0x1042830c3c,0x40a80c0fc0,0x51570f3ff,0x1045030cf,0x41120c333,0xaa000ff000]

def t78 : List ℕ := [0x30000,0x1042830c3c,0xaa000ff000,0x51570f3ff,0x1045030cf,0x41120c333,0x40a80c0fc0]

def t79 : List ℕ := [0xba428ffc3c,0x1042830c3c,0xaa000ff000,0x51570f3ff,0x1045030cf,0x41120c333,0x40a80c0fc0]

def t80 : List ℕ := [0x1042800c3c,0x1042830c3c,0xaa000ff000,0x51570f3ff,0x1045030cf,0x41120c333,0x40a80c0fc0]

def t81 : List ℕ := [0xaa000cf000,0x1042830c3c,0xaa000ff000,0x51570f3ff,0x1045030cf,0x41120c333,0x40a80c0fc0]

def t82 : List ℕ := [0xc0000,0x40a80c0fc0,0xaa000ff000,0x51570f3ff,0x1045030cf,0x41120c333,0x1042830c3c]

def t83 : List ℕ := [0xeaa80fffc0,0x40a80c0fc0,0xaa000ff000,0x51570f3ff,0x1045030cf,0x41120c333,0x1042830c3c]

def t84 : List ℕ := [0x40a8000fc0,0x40a80c0fc0,0xaa000ff000,0x51570f3ff,0x1045030cf,0x41120c333,0x1042830c3c]

def t85 : List ℕ := [0xaa0003f000,0x40a80c0fc0,0xaa000ff000,0x51570f3ff,0x1045030cf,0x41120c333,0x1042830c3c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not0 : Excluded 20 7 t0 := offAudit (g:=(.saved 0)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not1 : Excluded 20 7 t1 := offAudit (g:=(.saved 0)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x0 : Block 20 6 (successors 20 6 t2) 0 3 := offMemoRows (code:=0x1401401) (gs:=[(.fork (@OfNat.ofNat _ ((((12493789313 * 10000000000000000000 + 3085729940367639105) * 10000000000000000000 + 8865723927684058148) * 10000000000000000000 + 8778186309397302675) * 10000000000000000000 + 9737337278543953925) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x1 : Block 20 6 (successors 20 6 t2) 3 3 := offMemoRows (code:=0x1001001) (gs:=[(.fork 0x401401000000 []),(.fork (@OfNat.ofNat _ ((((((9 * 10000000000000000000 + 9370788153106508027) * 10000000000000000000 + 5037610633539218648) * 10000000000000000000 + 9000763640925696243) * 10000000000000000000 + 5246830717386876311) * 10000000000000000000 + 9544440661682461939) * 10000000000000000000 + 1581216381008351232) _) []),(.fork (@OfNat.ofNat _ ((13 * 10000000000000000000 + 7741543131912668419) * 10000000000000000000 + 2430811219583042561) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x2 : Block 20 6 (successors 20 6 t2) 6 3 := offMemoRows (code:=0x40d401401) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x3 : Block 20 6 (successors 20 6 t2) 9 3 := offMemoRows (code:=0x100140d) (gs:=[(.fork (@OfNat.ofNat _ ((((12590922757 * 10000000000000000000 + 7380065518597720464) * 10000000000000000000 + 5626803130547525877) * 10000000000000000000 + 6591129471602650264) * 10000000000000000000 + 6722929180339602445) _) []),(.fork 0x40d40d [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x4 : Block 20 6 (successors 20 6 t2) 12 3 := offMemoRows (code:=0x40d001001) (gs:=[(.fork (@OfNat.ofNat _ ((((((10 * 10000000000000000000 + 261026771891684633) * 10000000000000000000 + 4977454785036934048) * 10000000000000000000 + 2340036900293795392) * 10000000000000000000 + 3867984970203819674) * 10000000000000000000 + 3545609809798868930) * 10000000000000000000 + 1254710537178107904) _) []),(.fork (@OfNat.ofNat _ ((13 * 10000000000000000000 + 9337006149142174621) * 10000000000000000000 + 3765075577035817997) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x5 : Block 20 6 (successors 20 6 t2) 15 3 := offMemoRows (code:=0x41940040d) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x6 : Block 20 6 (successors 20 6 t2) 18 3 := offMemoRows (code:=0x1400400) (gs:=[(.fork (@OfNat.ofNat _ ((((((2864739095216063 * 10000000000000000000 + 1276508273120545684) * 10000000000000000000 + 3073029234919026897) * 10000000000000000000 + 7416342875315963641) * 10000000000000000000 + 3423897304951730311) * 10000000000000000000 + 4211378806497999675) * 10000000000000000000 + 2448404629227569160) _) [(.fork (@OfNat.ofNat _ (((453789849381775 * 10000000000000000000 + 2497250237993092529) * 10000000000000000000 + 6877004594649629048) * 10000000000000000000 + 2524217861648416768) _) []),(.fork (@OfNat.ofNat _ (((455946645166600 * 10000000000000000000 + 7038335617827373765) * 10000000000000000000 + 512597015975959880) * 10000000000000000000 + 1470148175347056640) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x7 : Block 20 6 (successors 20 6 t2) 21 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x8 : Block 20 6 (successors 20 6 t2) 24 3 := offMemoRows (code:=0x1400400) (gs:=[(.fork (@OfNat.ofNat _ ((((((2807872907627127 * 10000000000000000000 + 4292031543888250720) * 10000000000000000000 + 1406410254818875264) * 10000000000000000000 + 8335103133263472358) * 10000000000000000000 + 7962800735555836749) * 10000000000000000000 + 6081003301742498217) * 10000000000000000000 + 939102839619716096) _) [(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6259778650674456762) * 10000000000000000000 + 1423210090248678065) * 10000000000000000000 + 7706221434096899085) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6305753518727979496) * 10000000000000000000 + 9126559862882291945) * 10000000000000000000 + 2915761548315644941) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x9 : Block 20 6 (successors 20 6 t2) 27 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x10 : Block 20 6 (successors 20 6 t2) 30 3 := offMemoRows (code:=0x41f42a400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x11 : Block 20 6 (successors 20 6 t2) 33 3 := offMemoRows (code:=0x42a42a42a) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x12 : Block 20 6 (successors 20 6 t2) 36 3 := offMemoRows (code:=0x42a42a42a) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x13 : Block 20 6 (successors 20 6 t2) 39 3 := offMemoRows (code:=0x42a42a42a) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x14 : Block 20 6 (successors 20 6 t2) 42 3 := offMemoRows (code:=0x42a00142a) (gs:=[(.fork (@OfNat.ofNat _ ((((((2897231318194514 * 10000000000000000000 + 3663246161281980880) * 10000000000000000000 + 3076470508268763966) * 10000000000000000000 + 2223577785213722931) * 10000000000000000000 + 3524673624406415743) * 10000000000000000000 + 9514188632031669583) * 10000000000000000000 + 2790842655538937864) _) [(.fork (@OfNat.ofNat _ (((460260236581985 * 10000000000000000000 + 5598017746831638959) * 10000000000000000000 + 6217159759927613466) * 10000000000000000000 + 410163983336603648) _) []),(.fork (@OfNat.ofNat _ (((461122954772502 * 10000000000000000000 + 8996460994233735226) * 10000000000000000000 + 8802216599678512405) * 10000000000000000000 + 521353886246109184) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x15 : Block 20 6 (successors 20 6 t2) 45 3 := offMemoRows (code:=0x42a42a42a) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x16 : Block 20 6 (successors 20 6 t2) 48 3 := offMemoRows (code:=0x42a00142a) (gs:=[(.fork (@OfNat.ofNat _ ((((((2807872907627127 * 10000000000000000000 + 5157798281614598242) * 10000000000000000000 + 168340145522521819) * 10000000000000000000 + 1475314955847715111) * 10000000000000000000 + 2189238012994712022) * 10000000000000000000 + 1128280710093457803) * 10000000000000000000 + 3881186564772635690) _) [(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6413028204763275722) * 10000000000000000000 + 4980087748463339219) * 10000000000000000000 + 884433795817198605) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6443678111927285421) * 10000000000000000000 + 2418890323429587381) * 10000000000000000000 + 5596454124091134989) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x17 : Block 20 6 (successors 20 6 t2) 51 3 := offMemoRows (code:=0x42a42a42a) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x18 : Block 20 6 (successors 20 6 t2) 54 3 := offMemoRows (code:=0x43341d433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x19 : Block 20 6 (successors 20 6 t2) 57 3 := offMemoRows (code:=0x43342a433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x20 : Block 20 6 (successors 20 6 t2) 60 3 := offMemoRows (code:=0x1433433) (gs:=[(.fork (@OfNat.ofNat _ ((((((2921600485751134 * 10000000000000000000 + 300908213140127176) * 10000000000000000000 + 1477534431627519254) * 10000000000000000000 + 6275278053518916520) * 10000000000000000000 + 230820302938196487) * 10000000000000000000 + 6945465384104922605) * 10000000000000000000 + 9750865539512139784) _) [(.fork (@OfNat.ofNat _ (((464142468953533 * 10000000000000000000 + 7632641129023921478) * 10000000000000000000 + 2404098053605911451) * 10000000000000000000 + 1210734257782652928) _) []),(.fork (@OfNat.ofNat _ (((465005187092629 * 10000000000000000000 + 856921499537844317) * 10000000000000000000 + 6293663173019067933) * 10000000000000000000 + 9951704455986020352) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x21 : Block 20 6 (successors 20 6 t2) 63 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x22 : Block 20 6 (successors 20 6 t2) 66 3 := offMemoRows (code:=0x1433433) (gs:=[(.fork (@OfNat.ofNat _ ((((((2807872907627127 * 10000000000000000000 + 6023565030808438843) * 10000000000000000000 + 8433845616767210174) * 10000000000000000000 + 2894753074692609642) * 10000000000000000000 + 4984324179823915166) * 10000000000000000000 + 5248710868171130103) * 10000000000000000000 + 4401207088926897203) _) [(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6550952805270089833) * 10000000000000000000 + 4817564135040508794) * 10000000000000000000 + 235311386646860813) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6581602710607222485) * 10000000000000000000 + 5620080232460696547) * 10000000000000000000 + 5411954051770799117) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x23 : Block 20 6 (successors 20 6 t2) 69 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x24 : Block 20 6 (successors 20 6 t2) 72 3 := offMemoRows (code:=0x5401433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2x25 : Block 20 6 (successors 20 6 t2) 75 3 := offMemoRows (code:=0x40d401) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not2 : Excluded 20 7 t2 := by
  apply join_exclusions (by decide +kernel)
  apply blocks_cover (width:=3) (q:=26) (by decide) (by decide +kernel)
  intro j; fin_cases j
  · exact block2x0
  · exact block2x1
  · exact block2x2
  · exact block2x3
  · exact block2x4
  · exact block2x5
  · exact block2x6
  · exact block2x7
  · exact block2x8
  · exact block2x9
  · exact block2x10
  · exact block2x11
  · exact block2x12
  · exact block2x13
  · exact block2x14
  · exact block2x15
  · exact block2x16
  · exact block2x17
  · exact block2x18
  · exact block2x19
  · exact block2x20
  · exact block2x21
  · exact block2x22
  · exact block2x23
  · exact block2x24
  · exact block2x25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x0 : Block 20 6 (successors 20 6 t3) 0 3 := offMemoRows (code:=0x16001401) (gs:=[(.fork 0x40400043c000000 [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x1 : Block 20 6 (successors 20 6 t3) 3 3 := offMemoRows (code:=0x140d401) (gs:=[(.fork 0x40f00043d [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x2 : Block 20 6 (successors 20 6 t3) 6 3 := offMemoRows (code:=0x40040d016) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x3 : Block 20 6 (successors 20 6 t3) 9 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x4 : Block 20 6 (successors 20 6 t3) 12 3 := offMemoRows (code:=0x419400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x5 : Block 20 6 (successors 20 6 t3) 15 3 := offMemoRows (code:=0x400400419) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x6 : Block 20 6 (successors 20 6 t3) 18 3 := offMemoRows (code:=0x419001401) (gs:=[(.fork (@OfNat.ofNat _ (35015559863045482 * 10000000000000000000 + 3129852371206681603) _) [(.fork 0x434403401403 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x7 : Block 20 6 (successors 20 6 t3) 21 3 := offMemoRows (code:=0x140d401) (gs:=[(.fork (@OfNat.ofNat _ (35145367284514047 * 10000000000000000000 + 6071675085925180430) _) [(.fork 0x43840e40d40e [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x8 : Block 20 6 (successors 20 6 t3) 24 3 := offMemoRows (code:=0x40040d419) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x9 : Block 20 6 (successors 20 6 t3) 27 3 := offMemoRows (code:=0x400001419) (gs:=[(.fork (@OfNat.ofNat _ ((57330 * 10000000000000000000 + 7766001011250470213) * 10000000000000000000 + 9314972452146123777) _) [(.fork 0x421401403403 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x10 : Block 20 6 (successors 20 6 t3) 30 3 := offMemoRows (code:=0x41f400001) (gs:=[(.fork (@OfNat.ofNat _ ((57330 * 10000000000000000000 + 7766260626093396956) * 10000000000000000000 + 6964296374219232269) _) [(.fork 0x42840d40e40e [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x11 : Block 20 6 (successors 20 6 t3) 33 3 := offMemoRows (code:=0x42a41f42a) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x12 : Block 20 6 (successors 20 6 t3) 36 3 := offMemoRows (code:=0x42a433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x13 : Block 20 6 (successors 20 6 t3) 39 3 := offMemoRows (code:=0x42a42a42a) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x14 : Block 20 6 (successors 20 6 t3) 42 3 := offMemoRows (code:=0x143342a) (gs:=[(.fork (@OfNat.ofNat _ ((234826915 * 10000000000000000000 + 6084465552391806757) * 10000000000000000000 + 5517167761169167361) _) [(.fork (@OfNat.ofNat _ (8313102499885 * 10000000000000000000 + 8413627678652372023) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x15 : Block 20 6 (successors 20 6 t3) 45 3 := offMemoRows (code:=0x42a00142a) (gs:=[(.fork (@OfNat.ofNat _ ((234826915 * 10000000000000000000 + 6616156750713510233) * 10000000000000000000 + 3423916224862110733) _) [(.fork (@OfNat.ofNat _ (8313110238900 * 10000000000000000000 + 4949115542383416379) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x16 : Block 20 6 (successors 20 6 t3) 48 3 := offMemoRows (code:=0x41d43341d) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x17 : Block 20 6 (successors 20 6 t3) 51 3 := offMemoRows (code:=0x42a42a42a) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x18 : Block 20 6 (successors 20 6 t3) 54 3 := offMemoRows (code:=0x433001433) (gs:=[(.fork (@OfNat.ofNat _ ((235272930 * 10000000000000000000 + 6320476873243946718) * 10000000000000000000 + 6223767902652335105) _) [(.fork (@OfNat.ofNat _ (8313119912666 * 10000000000000000000 + 7361593939955029047) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3x19 : Block 20 6 (successors 20 6 t3) 57 3 := offMemoRows (code:=0x433001) (gs:=[(.fork (@OfNat.ofNat _ ((235272930 * 10000000000000000000 + 6852168071565650194) * 10000000000000000000 + 4130516366345270285) _) [(.fork (@OfNat.ofNat _ (8313127651681 * 10000000000000000000 + 3896518853766206523) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not3 : Excluded 20 7 t3 := by
  apply join_exclusions (by decide +kernel)
  apply blocks_cover (width:=3) (q:=20) (by decide) (by decide +kernel)
  intro j; fin_cases j
  · exact block3x0
  · exact block3x1
  · exact block3x2
  · exact block3x3
  · exact block3x4
  · exact block3x5
  · exact block3x6
  · exact block3x7
  · exact block3x8
  · exact block3x9
  · exact block3x10
  · exact block3x11
  · exact block3x12
  · exact block3x13
  · exact block3x14
  · exact block3x15
  · exact block3x16
  · exact block3x17
  · exact block3x18
  · exact block3x19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x0 : Block 20 6 (successors 20 6 t4) 0 3 := offMemoRows (code:=0x400400419) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x1 : Block 20 6 (successors 20 6 t4) 3 3 := offMemoRows (code:=0x143e43e) (gs:=[(.fork (@OfNat.ofNat _ (((((6244050354298 * 10000000000000000000 + 2359039790168616833) * 10000000000000000000 + 5182693132725920020) * 10000000000000000000 + 2463445154124843475) * 10000000000000000000 + 1135176888137188486) * 10000000000000000000 + 1786874913287570495) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x2 : Block 20 6 (successors 20 6 t4) 6 3 := offMemoRows (code:=0x419419419) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x3 : Block 20 6 (successors 20 6 t4) 9 3 := offMemoRows (code:=0x44243e43e) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x4 : Block 20 6 (successors 20 6 t4) 12 3 := offMemoRows (code:=0x419001442) (gs:=[(.fork (@OfNat.ofNat _ (((((6249783728664 * 10000000000000000000 + 1415085711477665074) * 10000000000000000000 + 257229507016207348) * 10000000000000000000 + 4847735176316787342) * 10000000000000000000 + 4239685320287129730) * 10000000000000000000 + 6892185420020421698) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x5 : Block 20 6 (successors 20 6 t4) 15 3 := offMemoRows (code:=0x442419419) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x6 : Block 20 6 (successors 20 6 t4) 18 3 := offMemoRows (code:=0x400400442) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x7 : Block 20 6 (successors 20 6 t4) 21 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x8 : Block 20 6 (successors 20 6 t4) 24 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x9 : Block 20 6 (successors 20 6 t4) 27 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x10 : Block 20 6 (successors 20 6 t4) 30 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x11 : Block 20 6 (successors 20 6 t4) 33 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x12 : Block 20 6 (successors 20 6 t4) 36 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x13 : Block 20 6 (successors 20 6 t4) 39 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x14 : Block 20 6 (successors 20 6 t4) 42 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x15 : Block 20 6 (successors 20 6 t4) 45 3 := offMemoRows (code:=0x446001446) (gs:=[(.fork (@OfNat.ofNat _ (((((6278452835589 * 10000000000000000000 + 1352549754690831406) * 10000000000000000000 + 7363549580905032552) * 10000000000000000000 + 666317597287660193) * 10000000000000000000 + 1319916599681647877) * 10000000000000000000 + 8649417449717366784) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x16 : Block 20 6 (successors 20 6 t4) 48 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x17 : Block 20 6 (successors 20 6 t4) 51 3 := offMemoRows (code:=0x446001446) (gs:=[(.fork (@OfNat.ofNat _ (((((6249790727775 * 10000000000000000000 + 2865210636375886373) * 10000000000000000000 + 4454239834668381907) * 10000000000000000000 + 7550011079437050029) * 10000000000000000000 + 3332174022541322637) * 10000000000000000000 + 7658921395350168646) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x18 : Block 20 6 (successors 20 6 t4) 54 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x19 : Block 20 6 (successors 20 6 t4) 57 3 := offMemoRows (code:=0x446446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x20 : Block 20 6 (successors 20 6 t4) 60 3 := offMemoRows (code:=0x44b44b446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x21 : Block 20 6 (successors 20 6 t4) 63 3 := offMemoRows (code:=0x44b446446) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x22 : Block 20 6 (successors 20 6 t4) 66 3 := offMemoRows (code:=0x44644b44b) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x23 : Block 20 6 (successors 20 6 t4) 69 3 := offMemoRows (code:=0x44b44b44b) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x24 : Block 20 6 (successors 20 6 t4) 72 3 := offMemoRows (code:=0x44b44b001) (gs:=[(.fork (@OfNat.ofNat _ (((((6307121569998 * 10000000000000000000 + 2180848272897595746) * 10000000000000000000 + 1427548781492855079) * 10000000000000000000 + 4917156878459174483) * 10000000000000000000 + 7165554181091603382) * 10000000000000000000 + 5611824837687246848) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x25 : Block 20 6 (successors 20 6 t4) 75 3 := offMemoRows (code:=0x44b44b44b) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x26 : Block 20 6 (successors 20 6 t4) 78 3 := offMemoRows (code:=0x44b44b001) (gs:=[(.fork (@OfNat.ofNat _ (((((6249790727775 * 10000000000000000000 + 2866229154424776846) * 10000000000000000000 + 5490527715001522463) * 10000000000000000000 + 5050596650158042823) * 10000000000000000000 + 1095292012648688835) * 10000000000000000000 + 6620193017532560459) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x27 : Block 20 6 (successors 20 6 t4) 81 3 := offMemoRows (code:=0x43e44b44b) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4x28 : Block 20 6 (successors 20 6 t4) 84 3 := offMemoRows (code:=0x44243e005) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not4 : Excluded 20 7 t4 := by
  apply join_exclusions (by decide +kernel)
  apply blocks_cover (width:=3) (q:=29) (by decide) (by decide +kernel)
  intro j; fin_cases j
  · exact block4x0
  · exact block4x1
  · exact block4x2
  · exact block4x3
  · exact block4x4
  · exact block4x5
  · exact block4x6
  · exact block4x7
  · exact block4x8
  · exact block4x9
  · exact block4x10
  · exact block4x11
  · exact block4x12
  · exact block4x13
  · exact block4x14
  · exact block4x15
  · exact block4x16
  · exact block4x17
  · exact block4x18
  · exact block4x19
  · exact block4x20
  · exact block4x21
  · exact block4x22
  · exact block4x23
  · exact block4x24
  · exact block4x25
  · exact block4x26
  · exact block4x27
  · exact block4x28

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not5 : Excluded 20 7 t5 := offAudit (g:=(.saved 25)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not6 : Excluded 20 7 t6 := offAudit (g:=(.saved 0)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not7 : Excluded 20 7 t7 := offAudit (g:=(.saved 0)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not8 : Excluded 20 7 t8 := offAudit (g:=(.saved 80)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not9 : Excluded 20 7 t9 := offAudit (g:=(.saved 80)) certifiedDB (by decide) (by decide +kernel)

def cx10 : List (ℕ × ℕ) := [(2,6),(3,7),(4,8),(5,9),(10,11),(16,18),(17,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not10 : Excluded 20 7 t10 := fun h => not2 (perm_feasible cx10 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

def cx11 : List (ℕ × ℕ) := [(2,6),(3,7),(4,8),(5,9),(10,11),(16,18),(17,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not11 : Excluded 20 7 t11 := fun h => not3 (perm_feasible cx11 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

def cx12 : List (ℕ × ℕ) := [(2,6),(3,7),(4,8),(5,9),(10,11),(16,18),(17,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not12 : Excluded 20 7 t12 := fun h => not4 (perm_feasible cx12 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not13 : Excluded 20 7 t13 := offAudit (g:=(.saved 25)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not14 : Excluded 20 7 t14 := offAudit (g:=(.saved 80)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not15 : Excluded 20 7 t15 := offAudit (g:=(.saved 80)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not16 : Excluded 20 7 t16 := offAudit (g:=(.saved 153)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not17 : Excluded 20 7 t17 := offAudit (g:=(.saved 153)) certifiedDB (by decide) (by decide +kernel)

def cx18 : List (ℕ × ℕ) := [(2,12),(3,13),(4,14),(5,15),(6,12),(7,13),(8,14),(9,15),(10,17),(11,16),(16,19),(17,18)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not18 : Excluded 20 7 t18 := fun h => not2 (perm_feasible cx18 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

def cx19 : List (ℕ × ℕ) := [(2,12),(3,13),(4,14),(5,15),(6,12),(7,13),(8,14),(9,15),(10,17),(11,16),(16,19),(17,18)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not19 : Excluded 20 7 t19 := fun h => not3 (perm_feasible cx19 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

def cx20 : List (ℕ × ℕ) := [(2,12),(3,13),(4,14),(5,15),(6,12),(7,13),(8,14),(9,15),(10,17),(11,16),(16,19),(17,18)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not20 : Excluded 20 7 t20 := fun h => not4 (perm_feasible cx20 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not21 : Excluded 20 7 t21 := offAudit (g:=(.saved 25)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not22 : Excluded 20 7 t22 := offAudit (g:=(.saved 153)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not23 : Excluded 20 7 t23 := offAudit (g:=(.saved 153)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not24 : Excluded 20 7 t24 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not25 : Excluded 20 7 t25 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not26 : Excluded 20 7 t26 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not27 : Excluded 20 7 t27 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not28 : Excluded 20 7 t28 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not29 : Excluded 20 7 t29 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not30 : Excluded 20 7 t30 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not31 : Excluded 20 7 t31 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not32 : Excluded 20 7 t32 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not33 : Excluded 20 7 t33 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not34 : Excluded 20 7 t34 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not35 : Excluded 20 7 t35 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x0 : Block 20 6 (successors 20 6 t36) 0 3 := offMemoRows (code:=0x1001469) (gs:=[(.fork (@OfNat.ofNat _ ((((((2786211626783297 * 10000000000000000000 + 1588836221294576180) * 10000000000000000000 + 3428103401048510012) * 10000000000000000000 + 645635862466208728) * 10000000000000000000 + 5747032074872055475) * 10000000000000000000 + 6468904117494739) * 10000000000000000000 + 5766222920477573120) _) [(.fork (@OfNat.ofNat _ (((27877194 * 10000000000000000000 + 1546366404084812175) * 10000000000000000000 + 2795101200367798485) * 10000000000000000000 + 2678723205161047045) _) []),(.fork (@OfNat.ofNat _ (((27877194 * 10000000000000000000 + 1546366404098638636) * 10000000000000000000 + 4122175507119065835) * 10000000000000000000 + 8109233401301062661) _) [])]),(.fork (@OfNat.ofNat _ ((223021 * 10000000000000000000 + 4520953979628127035) * 10000000000000000000 + 6041727741668742249) _) [(.fork (@OfNat.ofNat _ (8154675169734 * 10000000000000000000 + 6499972165622211589) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x1 : Block 20 6 (successors 20 6 t36) 3 3 := offMemoRows (code:=0x46941d001) (gs:=[(.fork (@OfNat.ofNat _ (((((5922967601614 * 10000000000000000000 + 7207327820739427477) * 10000000000000000000 + 117607174212578832) * 10000000000000000000 + 5540845214066197038) * 10000000000000000000 + 3562543001264349176) * 10000000000000000000 + 9199319864849110045) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x2 : Block 20 6 (successors 20 6 t36) 6 3 := offMemoRows (code:=0x100149f) (gs:=[(.fork (@OfNat.ofNat _ ((((((3203215446593913 * 10000000000000000000 + 7765038920337975405) * 10000000000000000000 + 2443875936221075335) * 10000000000000000000 + 9766745334262180961) * 10000000000000000000 + 4369014321892437736) * 10000000000000000000 + 4616465043045848866) * 10000000000000000000 + 790509321026917535) _) [(.fork (@OfNat.ofNat _ ((991312782201 * 10000000000000000000 + 8964625309454812862) * 10000000000000000000 + 5979099582541399056) _) []),(.fork (@OfNat.ofNat _ (((511160588809176 * 10000000000000000000 + 1305069857373281123) * 10000000000000000000 + 8721841179115189806) * 10000000000000000000 + 593973422809220112) _) [])]),(.fork (@OfNat.ofNat _ ((223021 * 10000000000000000000 + 4521310950058430289) * 10000000000000000000 + 6436867453830681759) _) [(.fork (@OfNat.ofNat _ (8241828087976 * 10000000000000000000 + 7164521056844776464) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x3 : Block 20 6 (successors 20 6 t36) 9 3 := offMemoRows (code:=0x49f41d001) (gs:=[(.fork (@OfNat.ofNat _ (((((5991772561461 * 10000000000000000000 + 7885735981444732768) * 10000000000000000000 + 2040560548243799325) * 10000000000000000000 + 2645651131908858061) * 10000000000000000000 + 148209472755473347) * 10000000000000000000 + 9488182881849308189) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x4 : Block 20 6 (successors 20 6 t36) 12 3 := offMemoRows (code:=0x4dc4dc4dc) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x5 : Block 20 6 (successors 20 6 t36) 15 3 := offMemoRows (code:=0x400001400) (gs:=[(.fork (@OfNat.ofNat _ (((((((1352831369330968623 * 10000000000000000000 + 3957281127108311313) * 10000000000000000000 + 2165494056622554301) * 10000000000000000000 + 207494344942107623) * 10000000000000000000 + 1665490451281091941) * 10000000000000000000 + 6139049444679063085) * 10000000000000000000 + 8723353977585043147) * 10000000000000000000 + 5482077750490066994) _) [(.fork 0x0 []),(.fork (@OfNat.ofNat _ (((453789851104412 * 10000000000000000000 + 8331706706912502680) * 10000000000000000000 + 6839443674214284325) * 10000000000000000000 + 4166841952076575747) _) []),(.fork (@OfNat.ofNat _ (((27878606 * 10000000000000000000 + 8474228021293156120) * 10000000000000000000 + 7724562946412073307) * 10000000000000000000 + 6306377090007040000) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6616181169788897971) * 10000000000000000000 + 2554489202784594642) * 10000000000000000000 + 3462630949944033280) _) []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x6 : Block 20 6 (successors 20 6 t36) 18 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x7 : Block 20 6 (successors 20 6 t36) 21 3 := offMemoRows (code:=0x400001400) (gs:=[(.fork (@OfNat.ofNat _ (((((((1512664800655048357 * 10000000000000000000 + 1680472549583497538) * 10000000000000000000 + 9079619124635385672) * 10000000000000000000 + 6757276745459360054) * 10000000000000000000 + 8914298639297934941) * 10000000000000000000 + 3552369472040557667) * 10000000000000000000 + 3715239853754741733) * 10000000000000000000 + 2175994595697492992) _) [(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6259778768508026271) * 10000000000000000000 + 9468328340909683419) * 10000000000000000000 + 1750489103893849102) _) []),(.fork (@OfNat.ofNat _ (((511160588809176 * 10000000000000000000 + 1305069857421239434) * 10000000000000000000 + 6209841092751907869) * 10000000000000000000 + 7585251744317830305) _) []),(.fork (@OfNat.ofNat _ ((59087 * 10000000000000000000 + 989438156135315763) * 10000000000000000000 + 2483643919914135555) _) []),(.fork 0x0 []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x8 : Block 20 6 (successors 20 6 t36) 24 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x9 : Block 20 6 (successors 20 6 t36) 27 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x10 : Block 20 6 (successors 20 6 t36) 30 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x11 : Block 20 6 (successors 20 6 t36) 33 3 := offMemoRows (code:=0x400400433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x12 : Block 20 6 (successors 20 6 t36) 36 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x13 : Block 20 6 (successors 20 6 t36) 39 3 := offMemoRows (code:=0x419433400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x14 : Block 20 6 (successors 20 6 t36) 42 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x15 : Block 20 6 (successors 20 6 t36) 45 3 := offMemoRows (code:=0x1001469) (gs:=[(.fork (@OfNat.ofNat _ ((((((2897247186281405 * 10000000000000000000 + 4141136362032752386) * 10000000000000000000 + 1695958489084265134) * 10000000000000000000 + 7417553558485891060) * 10000000000000000000 + 5809182404946343011) * 10000000000000000000 + 7152768323782491918) * 10000000000000000000 + 9326988847752413184) _) [(.fork (@OfNat.ofNat _ (((460260238304623 * 10000000000000000000 + 1432474215750826103) * 10000000000000000000 + 1659745777180534560) * 10000000000000000000 + 7839459161325699072) _) []),(.fork (@OfNat.ofNat _ (((28982754 * 10000000000000000000 + 9718176153928174100) * 10000000000000000000 + 7848303742685786512) * 10000000000000000000 + 7826758026504713219) _) [])]),(.fork (@OfNat.ofNat _ ((281278 * 10000000000000000000 + 6805557238861219870) * 10000000000000000000 + 3095291510859601001) _) [(.fork (@OfNat.ofNat _ (8931000961209 * 10000000000000000000 + 7894363708764103683) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x16 : Block 20 6 (successors 20 6 t36) 48 3 := offMemoRows (code:=0x469419001) (gs:=[(.fork (@OfNat.ofNat _ (((((7201586083561 * 10000000000000000000 + 5971571612336505322) * 10000000000000000000 + 5997117415599014693) * 10000000000000000000 + 3498986885429191504) * 10000000000000000000 + 4260039850426576074) * 10000000000000000000 + 9728854796205986841) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x17 : Block 20 6 (successors 20 6 t36) 51 3 := offMemoRows (code:=0x100149f) (gs:=[(.fork (@OfNat.ofNat _ ((((((3203204869698413 * 10000000000000000000 + 4596664469320573476) * 10000000000000000000 + 8178399860390400385) * 10000000000000000000 + 9217278154063865187) * 10000000000000000000 + 454186414284592936) * 10000000000000000000 + 8675318386262249372) * 10000000000000000000 + 9570051211720234143) _) [(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6413028322596845232) * 10000000000000000000 + 3025205991201528321) * 10000000000000000000 + 664363940789675022) _) []),(.fork (@OfNat.ofNat _ (((511160588809176 * 10000000000000000000 + 1305069944149494716) * 10000000000000000000 + 5736258056362689139) * 10000000000000000000 + 2673137146063807502) _) [])]),(.fork (@OfNat.ofNat _ ((281497 * 10000000000000000000 + 2853919106755166572) * 10000000000000000000 + 1464109014007780511) _) [(.fork (@OfNat.ofNat _ (9350931526075 * 10000000000000000000 + 5291161331692602382) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x18 : Block 20 6 (successors 20 6 t36) 54 3 := offMemoRows (code:=0x49f419001) (gs:=[(.fork (@OfNat.ofNat _ (((((7207319830443 * 10000000000000000000 + 4139431304873693027) * 10000000000000000000 + 4177360913734936895) * 10000000000000000000 + 5541918871449204646) * 10000000000000000000 + 3563891806872069883) * 10000000000000000000 + 1574552788704293913) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x19 : Block 20 6 (successors 20 6 t36) 57 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x20 : Block 20 6 (successors 20 6 t36) 60 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x21 : Block 20 6 (successors 20 6 t36) 63 3 := offMemoRows (code:=0x43341d433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x22 : Block 20 6 (successors 20 6 t36) 66 3 := offMemoRows (code:=0x433001433) (gs:=[(.fork (@OfNat.ofNat _ ((((((((((((30872805843483 * 10000000000000000000 + 347960358017365993) * 10000000000000000000 + 6222968809498206037) * 10000000000000000000 + 3155601823734498687) * 10000000000000000000 + 9472506425965156889) * 10000000000000000000 + 8059544573662163499) * 10000000000000000000 + 2985770421662233448) * 10000000000000000000 + 7162397494154137339) * 10000000000000000000 + 1371213580073450501) * 10000000000000000000 + 4584153068984448227) * 10000000000000000000 + 8755093658209765265) * 10000000000000000000 + 9644074937309835792) * 10000000000000000000 + 6723995104354243691) _) [(.fork (@OfNat.ofNat _ (((27877187 * 10000000000000000000 + 8760020352213320591) * 10000000000000000000 + 8153688527574684737) * 10000000000000000000 + 5713103294320607232) _) []),(.fork (@OfNat.ofNat _ (8384328547220 * 10000000000000000000 + 3450765806477112427) _) []),(.fork (@OfNat.ofNat _ (((511160588809176 * 10000000000000000000 + 1305069857373058061) * 10000000000000000000 + 9617237446848558515) * 10000000000000000000 + 8750576310009066657) _) []),(.fork (@OfNat.ofNat _ (8439809538548 * 10000000000000000000 + 2605022983414215841) _) []),(.fork (@OfNat.ofNat _ (((27877194 * 10000000000000000000 + 1546366403846417209) * 10000000000000000000 + 2400115662676696617) * 10000000000000000000 + 90866257172627456) _) []),(.fork (@OfNat.ofNat _ (8352639216496 * 10000000000000000000 + 688874717255423083) _) []),(.fork (@OfNat.ofNat _ (((511160588809176 * 10000000000000000000 + 1305069857373281123) * 10000000000000000000 + 8721832834098112948) * 10000000000000000000 + 1266668323008009377) _) []),(.fork (@OfNat.ofNat _ (8416043024075 * 10000000000000000000 + 4119570025466680481) _) []),(.fork (@OfNat.ofNat _ (((28982754 * 10000000000000000000 + 9718176153675952673) * 10000000000000000000 + 6657870176997149947) * 10000000000000000000 + 8480743614082187264) _) []),(.fork (@OfNat.ofNat _ (8550899155444 * 10000000000000000000 + 3979612392624591979) _) []),(.fork (@OfNat.ofNat _ (((511160588809176 * 10000000000000000000 + 1305069944149494716) * 10000000000000000000 + 5736249743036877286) * 10000000000000000000 + 8096776461271274657) _) []),(.fork (@OfNat.ofNat _ (8582692942560 * 10000000000000000000 + 4362337621507151009) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 9298825596294532152) * 10000000000000000000 + 9656881181574817651) * 10000000000000000000 + 2199918866640405611) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x23 : Block 20 6 (successors 20 6 t36) 69 3 := offMemoRows (code:=0x433433400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x24 : Block 20 6 (successors 20 6 t36) 72 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x25 : Block 20 6 (successors 20 6 t36) 75 3 := offMemoRows (code:=0x4dc4dc4dc) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x26 : Block 20 6 (successors 20 6 t36) 78 3 := offMemoRows (code:=0x433001433) (gs:=[(.fork (@OfNat.ofNat _ (((((((13191313033890 * 10000000000000000000 + 9601632915253034548) * 10000000000000000000 + 731325117598711423) * 10000000000000000000 + 4348086965566104094) * 10000000000000000000 + 7101128109118459) * 10000000000000000000 + 5390850903211108983) * 10000000000000000000 + 6144273796687900215) * 10000000000000000000 + 6029158193499238426) _) [(.fork 0x0 []),(.fork (@OfNat.ofNat _ (((27877194 * 10000000000000000000 + 1546366404086819242) * 10000000000000000000 + 3474070827893972016) * 10000000000000000000 + 3028145624315854848) _) []),(.fork (@OfNat.ofNat _ (((27877941 * 10000000000000000000 + 3121546548184914677) * 10000000000000000000 + 9872736891559138860) * 10000000000000000000 + 4401007724760924160) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6616181169788897971) * 10000000000000000000 + 2554489202784594642) * 10000000000000000000 + 3462630949944033280) _) []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x27 : Block 20 6 (successors 20 6 t36) 81 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x28 : Block 20 6 (successors 20 6 t36) 84 3 := offMemoRows (code:=0x433001433) (gs:=[(.fork (@OfNat.ofNat _ (((((((1512664800654596949 * 10000000000000000000 + 4809987887900335066) * 10000000000000000000 + 4234539562876406198) * 10000000000000000000 + 3609033878333997322) * 10000000000000000000 + 8274041735642660060) * 10000000000000000000 + 1413304264127478316) * 10000000000000000000 + 7630938096214206703) * 10000000000000000000 + 7255060822377575475) _) [(.fork (@OfNat.ofNat _ ((991312782201 * 10000000000000000000 + 8964625380760159126) * 10000000000000000000 + 4734431465898574864) _) []),(.fork (@OfNat.ofNat _ (((543943883956431 * 10000000000000000000 + 3084973008313098373) * 10000000000000000000 + 9860795232536956551) * 10000000000000000000 + 5113925944639878381) _) []),(.fork (@OfNat.ofNat _ ((59087 * 10000000000000000000 + 989438156135315763) * 10000000000000000000 + 2483643919914135555) _) []),(.fork 0x0 []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x29 : Block 20 6 (successors 20 6 t36) 87 3 := offMemoRows (code:=0x433433433) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x30 : Block 20 6 (successors 20 6 t36) 90 3 := offMemoRows (code:=0x469001469) (gs:=[(.fork (@OfNat.ofNat _ (((2309928335787372 * 10000000000000000000 + 4062744215479539137) * 10000000000000000000 + 2624006959001661780) * 10000000000000000000 + 9865188255708742761) _) [(.fork 0x0 []),(.fork 0x0 []),(.fork 0x0 []),(.fork 0x0 []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 9294118859501540743) * 10000000000000000000 + 5197386585858801110) * 10000000000000000000 + 9959080480337821696) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36x31 : Block 20 6 (successors 20 6 t36) 93 3 := offMemoRows (code:=0x49f) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not36 : Excluded 20 7 t36 := by
  apply join_exclusions (by decide +kernel)
  apply blocks_cover (width:=3) (q:=32) (by decide) (by decide +kernel)
  intro j; fin_cases j
  · exact block36x0
  · exact block36x1
  · exact block36x2
  · exact block36x3
  · exact block36x4
  · exact block36x5
  · exact block36x6
  · exact block36x7
  · exact block36x8
  · exact block36x9
  · exact block36x10
  · exact block36x11
  · exact block36x12
  · exact block36x13
  · exact block36x14
  · exact block36x15
  · exact block36x16
  · exact block36x17
  · exact block36x18
  · exact block36x19
  · exact block36x20
  · exact block36x21
  · exact block36x22
  · exact block36x23
  · exact block36x24
  · exact block36x25
  · exact block36x26
  · exact block36x27
  · exact block36x28
  · exact block36x29
  · exact block36x30
  · exact block36x31

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not37 : Excluded 20 7 t37 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not38 : Excluded 20 7 t38 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not39 : Excluded 20 7 t39 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not40 : Excluded 20 7 t40 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not41 : Excluded 20 7 t41 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

def cx42 : List (ℕ × ℕ) := [(2,6),(3,7),(4,8),(5,9),(10,11),(16,18),(17,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not42 : Excluded 20 7 t42 := fun h => not36 (perm_feasible cx42 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not43 : Excluded 20 7 t43 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not44 : Excluded 20 7 t44 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not45 : Excluded 20 7 t45 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not46 : Excluded 20 7 t46 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not47 : Excluded 20 7 t47 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

def cx48 : List (ℕ × ℕ) := [(2,12),(3,13),(4,14),(5,15),(6,12),(7,13),(8,14),(9,15),(10,17),(11,16),(16,19),(17,18)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not48 : Excluded 20 7 t48 := fun h => not36 (perm_feasible cx48 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not49 : Excluded 20 7 t49 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not50 : Excluded 20 7 t50 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not51 : Excluded 20 7 t51 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not52 : Excluded 20 7 t52 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not53 : Excluded 20 7 t53 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not54 : Excluded 20 7 t54 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not55 : Excluded 20 7 t55 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not56 : Excluded 20 7 t56 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

def cx57 : List (ℕ × ℕ) := [(0,1),(2,4),(3,5),(6,8),(7,9),(12,14),(13,15)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not57 : Excluded 20 7 t57 := fun h => not36 (perm_feasible cx57 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not58 : Excluded 20 7 t58 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not59 : Excluded 20 7 t59 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not60 : Excluded 20 7 t60 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not61 : Excluded 20 7 t61 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not62 : Excluded 20 7 t62 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

def cx63 : List (ℕ × ℕ) := [(0,1),(2,8),(3,9),(4,6),(5,7),(10,11),(12,14),(13,15),(16,18),(17,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not63 : Excluded 20 7 t63 := fun h => not36 (perm_feasible cx63 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not64 : Excluded 20 7 t64 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not65 : Excluded 20 7 t65 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not66 : Excluded 20 7 t66 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not67 : Excluded 20 7 t67 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not68 : Excluded 20 7 t68 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

def cx69 : List (ℕ × ℕ) := [(0,1),(2,14),(3,15),(4,12),(5,13),(6,12),(7,13),(8,14),(9,15),(10,17),(11,16),(12,14),(13,15),(16,19),(17,18)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not69 : Excluded 20 7 t69 := fun h => not36 (perm_feasible cx69 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not70 : Excluded 20 7 t70 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not71 : Excluded 20 7 t71 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not72 : Excluded 20 7 t72 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not73 : Excluded 20 7 t73 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not74 : Excluded 20 7 t74 := offAudit (g:=(.saved 0)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x0 : Block 20 6 (successors 20 6 t75) 0 3 := offMemoRows (code:=0x3203250d) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x1 : Block 20 6 (successors 20 6 t75) 3 3 := offMemoRows (code:=0x45040050d) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x2 : Block 20 6 (successors 20 6 t75) 6 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x3 : Block 20 6 (successors 20 6 t75) 9 3 := offMemoRows (code:=0x1450400) (gs:=[(.fork (@OfNat.ofNat _ (((1783238818752577 * 10000000000000000000 + 2707498144823028891) * 10000000000000000000 + 2580256298537127235) * 10000000000000000000 + 6418586714680907008) _) [(.fork (@OfNat.ofNat _ ((298606978 * 10000000000000000000 + 2083250438651632676) * 10000000000000000000 + 7076156077987783918) _) []),(.fork 0x0 []),(.fork 0x0 []),(.fork 0x0 []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x4 : Block 20 6 (successors 20 6 t75) 12 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x5 : Block 20 6 (successors 20 6 t75) 15 3 := offMemoRows (code:=0x5450001) (gs:=[(.fork (@OfNat.ofNat _ (((1783238818752589 * 10000000000000000000 + 8249532852556643187) * 10000000000000000000 + 9605973617042662710) * 10000000000000000000 + 9242535293203043566) _) [(.fork (@OfNat.ofNat _ ((299052993 * 10000000000000000000 + 1122956563279939820) * 10000000000000000000 + 3621452800697828590) _) []),(.fork 0x0 []),(.fork 0x0 []),(.fork 0x0 []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x6 : Block 20 6 (successors 20 6 t75) 18 3 := offMemoRows (code:=0x143c41a) (gs:=[(.fork (@OfNat.ofNat _ ((((15881318194 * 10000000000000000000 + 1764928432766075169) * 10000000000000000000 + 4108480522872802583) * 10000000000000000000 + 3018027533162669455) * 10000000000000000000 + 49797447188742149) _) [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x7 : Block 20 6 (successors 20 6 t75) 21 3 := offMemoRows (code:=0x1a001001) (gs:=[(.fork 0x4e600043c000000 []),(.fork 0x40300041a000000 [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x8 : Block 20 6 (successors 20 6 t75) 24 3 := offMemoRows (code:=0x800141a) (gs:=[(.fork 0x407000000000 [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x9 : Block 20 6 (successors 20 6 t75) 27 3 := offMemoRows (code:=0x40043c001) (gs:=[(.fork 0x540000000 [])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x10 : Block 20 6 (successors 20 6 t75) 30 3 := offMemoRows (code:=0x400001001) (gs:=[(.fork (@OfNat.ofNat _ ((((((3522711939002321 * 10000000000000000000 + 4881123427681453737) * 10000000000000000000 + 7669177362199566758) * 10000000000000000000 + 762270877720337893) * 10000000000000000000 + 4012416870709162554) * 10000000000000000000 + 3156458388601628196) * 10000000000000000000 + 842410805967197185) _) [(.fork (@OfNat.ofNat _ (((580178079359216 * 10000000000000000000 + 6398907974126365809) * 10000000000000000000 + 4747440489775696231) * 10000000000000000000 + 4910653603920216064) _) []),(.fork (@OfNat.ofNat _ (((580609438557319 * 10000000000000000000 + 3446455351603760798) * 10000000000000000000 + 8430952350301484956) * 10000000000000000000 + 7991452619482595328) _) [])]),(.fork (@OfNat.ofNat _ ((14 * 10000000000000000000 + 8175421833998055) * 10000000000000000000 + 8195854291033396225) _) [(.fork 0x542401403403 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x11 : Block 20 6 (successors 20 6 t75) 33 3 := offMemoRows (code:=0x400400400) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x12 : Block 20 6 (successors 20 6 t75) 36 3 := offMemoRows (code:=0x1450400) (gs:=[(.fork (@OfNat.ofNat _ ((((((3579573332603813 * 10000000000000000000 + 9380075627649691137) * 10000000000000000000 + 3403063417440227425) * 10000000000000000000 + 4592407613061851183) * 10000000000000000000 + 2161519739657927368) * 10000000000000000000 + 471411756785924466) * 10000000000000000000 + 7037029912526468099) _) [(.fork (@OfNat.ofNat _ (((581040799375215 * 10000000000000000000 + 5980133351058618874) * 10000000000000000000 + 9926092467724343412) * 10000000000000000000 + 6136707073223701507) _) []),(.fork (@OfNat.ofNat _ (((581472158573318 * 10000000000000000000 + 3027680728536013864) * 10000000000000000000 + 3609604328250132137) * 10000000000000000000 + 3453742990681977859) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x13 : Block 20 6 (successors 20 6 t75) 39 3 := offMemoRows (code:=0x450450001) (gs:=[(.fork (@OfNat.ofNat _ ((14 * 10000000000000000000 + 8914976549383507595) * 10000000000000000000 + 516466701501268995) _) [(.fork 0x544403401403 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x14 : Block 20 6 (successors 20 6 t75) 42 3 := offMemoRows (code:=0x450450450) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x15 : Block 20 6 (successors 20 6 t75) 45 3 := offMemoRows (code:=0xe00e50d) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x16 : Block 20 6 (successors 20 6 t75) 48 3 := offMemoRows (code:=0x14de50d) (gs:=[(.fork (@OfNat.ofNat _ ((((((3541655811021295 * 10000000000000000000 + 2983204530209481163) * 10000000000000000000 + 4407009393611029395) * 10000000000000000000 + 6874923437272592906) * 10000000000000000000 + 4166700068652931183) * 10000000000000000000 + 6321280088443571988) * 10000000000000000000 + 8525952493415301120) _) [(.fork (@OfNat.ofNat _ (((27878945 * 10000000000000000000 + 8936914809732594886) * 10000000000000000000 + 7609906674730321143) * 10000000000000000000 + 3487533709844399388) _) []),(.fork (@OfNat.ofNat _ (((27878945 * 10000000000000000000 + 8936914809718768425) * 10000000000000000000 + 6282832367979053792) * 10000000000000000000 + 8057023513704383772) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x17 : Block 20 6 (successors 20 6 t75) 51 3 := offMemoRows (code:=0x4de0014de) (gs:=[(.fork (@OfNat.ofNat _ (42447037271890452 * 10000000000000000000 + 1194248375011509470) _) [(.fork 0x51c4e642d4e6 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x18 : Block 20 6 (successors 20 6 t75) 54 3 := offMemoRows (code:=0x4de4de4de) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x19 : Block 20 6 (successors 20 6 t75) 57 3 := offMemoRows (code:=0x4004de001) (gs:=[(.fork (@OfNat.ofNat _ (((((((1663547743439861341 * 10000000000000000000 + 8329317465343300595) * 10000000000000000000 + 7663068886991158711) * 10000000000000000000 + 3421477937786297041) * 10000000000000000000 + 8605880987112613232) * 10000000000000000000 + 5799403853626231284) * 10000000000000000000 + 3913423320507514451) * 10000000000000000000 + 9577885765016610014) _) [(.fork 0x0 []),(.fork (@OfNat.ofNat _ (((580178081081854 * 10000000000000000000 + 2233364349880181196) * 10000000000000000000 + 2071535147177755694) * 10000000000000000000 + 5662605355194004483) _) []),(.fork (@OfNat.ofNat _ (((27878606 * 10000000000000000000 + 8474228021545377548) * 10000000000000000000 + 103933338221142097) * 10000000000000000000 + 5594979276871434240) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6616181169788897971) * 10000000000000000000 + 2554480271728078219) * 10000000000000000000 + 9661838931716997120) _) []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x20 : Block 20 6 (successors 20 6 t75) 60 3 := offMemoRows (code:=0x14de4de) (gs:=[(.fork (@OfNat.ofNat _ (((((((1690399775770259476 * 10000000000000000000 + 312401670033419998) * 10000000000000000000 + 7990861743763815532) * 10000000000000000000 + 2790640710427174609) * 10000000000000000000 + 1343574643783330503) * 10000000000000000000 + 2985187235677424487) * 10000000000000000000 + 9278692798814544132) * 10000000000000000000 + 1149418980699399390) _) [(.fork 0x0 []),(.fork (@OfNat.ofNat _ (((581040797652578 * 10000000000000000000 + 145676975304753112) * 10000000000000000000 + 2072791071745291275) * 10000000000000000000 + 2014126060018865153) _) []),(.fork (@OfNat.ofNat _ (((27878606 * 10000000000000000000 + 8474228021531551086) * 10000000000000000000 + 8776859031469838857) * 10000000000000000000 + 332600135971766272) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6616181169788897971) * 10000000000000000000 + 2554480271727545887) * 10000000000000000000 + 5151380076975730691) _) []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x21 : Block 20 6 (successors 20 6 t75) 63 3 := offMemoRows (code:=0x4de4504de) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x22 : Block 20 6 (successors 20 6 t75) 66 3 := offMemoRows (code:=0x5144de4de) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x23 : Block 20 6 (successors 20 6 t75) 69 3 := offMemoRows (code:=0x4de4de4de) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x24 : Block 20 6 (successors 20 6 t75) 72 3 := offMemoRows (code:=0x15144de) (gs:=[(.fork (@OfNat.ofNat _ (((1767418805415549 * 10000000000000000000 + 3161415558006813970) * 10000000000000000000 + 3224143993551298101) * 10000000000000000000 + 3945664797553983488) _) [(.fork 0x0 []),(.fork 0x0 []),(.fork (@OfNat.ofNat _ ((72592 * 10000000000000000000 + 6234271634198472486) * 10000000000000000000 + 2297594426535445774) _) []),(.fork 0x0 []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x25 : Block 20 6 (successors 20 6 t75) 75 3 := offMemoRows (code:=0x15144de) (gs:=[(.fork (@OfNat.ofNat _ ((((((3395440816335800 * 10000000000000000000 + 9872159020298487067) * 10000000000000000000 + 7367498049183278) * 10000000000000000000 + 7003181086081323937) * 10000000000000000000 + 1868162168353432116) * 10000000000000000000 + 5012403191696285855) * 10000000000000000000 + 2751973990618103808) _) [(.fork (@OfNat.ofNat _ (((27878606 * 10000000000000000000 + 8474228021547384615) * 10000000000000000000 + 782902965746284472) * 10000000000000000000 + 7764354745431385318) _) []),(.fork (@OfNat.ofNat _ (((27878606 * 10000000000000000000 + 8474228021533558153) * 10000000000000000000 + 9455828658995017122) * 10000000000000000000 + 2333281599337948390) _) [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x26 : Block 20 6 (successors 20 6 t75) 78 3 := offMemoRows (code:=0x514001514) (gs:=[(.fork (@OfNat.ofNat _ (40694636977683756 * 10000000000000000000 + 9785718831801836820) _) [(.fork 0x4e651c4364e6 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x27 : Block 20 6 (successors 20 6 t75) 81 3 := offMemoRows (code:=0x514514514) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x28 : Block 20 6 (successors 20 6 t75) 84 3 := offMemoRows (code:=0x400514001) (gs:=[(.fork (@OfNat.ofNat _ (((((((1594499664420156928 * 10000000000000000000 + 6674741535275794222) * 10000000000000000000 + 2535343498155335945) * 10000000000000000000 + 3012115424222698778) * 10000000000000000000 + 3945532295488266546) * 10000000000000000000 + 7822491031219132741) * 10000000000000000000 + 6689107236787899829) * 10000000000000000000 + 1159650172880897300) _) [(.fork 0x0 []),(.fork (@OfNat.ofNat _ (((580609440279956 * 10000000000000000000 + 9280911727357576348) * 10000000000000000000 + 9110408228208169043) * 10000000000000000000 + 4959953572596298755) _) []),(.fork (@OfNat.ofNat _ (((27878945 * 10000000000000000000 + 8936914809734601953) * 10000000000000000000 + 8288876302256529652) * 10000000000000000000 + 679490638279868416) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6616181169788897971) * 10000000000000000000 + 2554480271728079636) * 10000000000000000000 + 997524098951151616) _) []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x29 : Block 20 6 (successors 20 6 t75) 87 3 := offMemoRows (code:=0x1514514) (gs:=[(.fork (@OfNat.ofNat _ (((((((1632859710606998189 * 10000000000000000000 + 6624663024695908892) * 10000000000000000000 + 7240832098837337807) * 10000000000000000000 + 6793359883961277094) * 10000000000000000000 + 6223699081644588811) * 10000000000000000000 + 5504064840022194669) * 10000000000000000000 + 6196215581418993141) * 10000000000000000000 + 9978389196085740820) _) [(.fork 0x0 []),(.fork (@OfNat.ofNat _ (((581472156850680 * 10000000000000000000 + 7193224352782148101) * 10000000000000000000 + 5756302932271079999) * 10000000000000000000 + 9330317896144393217) _) []),(.fork (@OfNat.ofNat _ (((27878945 * 10000000000000000000 + 8936914809720775492) * 10000000000000000000 + 6961801995505227356) * 10000000000000000000 + 150077236670627840) _) []),(.fork (@OfNat.ofNat _ (((1 * 10000000000000000000 + 6616181169788897971) * 10000000000000000000 + 2554480271727545887) * 10000000000000000000 + 5150535995592671235) _) []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x30 : Block 20 6 (successors 20 6 t75) 90 3 := offMemoRows (code:=0x514450514) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x31 : Block 20 6 (successors 20 6 t75) 93 3 := offMemoRows (code:=0x4de4de514) (gs:=[]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75x32 : Block 20 6 (successors 20 6 t75) 96 3 := offMemoRows (code:=0x514001) (gs:=[(.fork (@OfNat.ofNat _ (((1767414698236174 * 10000000000000000000 + 1826439484881086518) * 10000000000000000000 + 9310638921614956609) * 10000000000000000000 + 353302856269824000) _) [(.fork 0x0 []),(.fork 0x0 []),(.fork (@OfNat.ofNat _ ((70469 * 10000000000000000000 + 7798564951216932807) * 10000000000000000000 + 7815538955262625038) _) []),(.fork 0x0 []),(.fork 0x0 [])])]) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not75 : Excluded 20 7 t75 := by
  apply join_exclusions (by decide +kernel)
  apply blocks_cover (width:=3) (q:=33) (by decide) (by decide +kernel)
  intro j; fin_cases j
  · exact block75x0
  · exact block75x1
  · exact block75x2
  · exact block75x3
  · exact block75x4
  · exact block75x5
  · exact block75x6
  · exact block75x7
  · exact block75x8
  · exact block75x9
  · exact block75x10
  · exact block75x11
  · exact block75x12
  · exact block75x13
  · exact block75x14
  · exact block75x15
  · exact block75x16
  · exact block75x17
  · exact block75x18
  · exact block75x19
  · exact block75x20
  · exact block75x21
  · exact block75x22
  · exact block75x23
  · exact block75x24
  · exact block75x25
  · exact block75x26
  · exact block75x27
  · exact block75x28
  · exact block75x29
  · exact block75x30
  · exact block75x31
  · exact block75x32

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not76 : Excluded 20 7 t76 := offAudit (g:=(.saved 0)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not77 : Excluded 20 7 t77 := offAudit (g:=(.saved 80)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not78 : Excluded 20 7 t78 := offAudit (g:=(.saved 0)) certifiedDB (by decide) (by decide +kernel)

def cx79 : List (ℕ × ℕ) := [(6,12),(7,13),(8,14),(9,15),(10,16),(11,17),(18,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not79 : Excluded 20 7 t79 := fun h => not75 (perm_feasible cx79 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not80 : Excluded 20 7 t80 := offAudit (g:=(.saved 0)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not81 : Excluded 20 7 t81 := offAudit (g:=(.saved 153)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not82 : Excluded 20 7 t82 := offAudit (g:=(.saved 80)) certifiedDB (by decide) (by decide +kernel)

def cx83 : List (ℕ × ℕ) := [(2,6),(3,7),(4,8),(5,9),(6,12),(7,13),(8,14),(9,15),(10,18),(11,19),(16,19),(17,18)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not83 : Excluded 20 7 t83 := fun h => not75 (perm_feasible cx83 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not84 : Excluded 20 7 t84 := offAudit (g:=(.saved 80)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem not85 : Excluded 20 7 t85 := offAudit (g:=(.saved 153)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem secondLayer : successors 20 7 s1 = [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52,t53,t54,t55,t56,t57,t58,t59,t60,t61,t62,t63,t64,t65,t66,t67,t68,t69,t70,t71,t72,t73,t74,t75,t76,t77,t78,t79,t80,t81,t82,t83,t84,t85] := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos1 : Excluded 20 8 s1 := by
  apply join_exclusions (by decide +kernel)
  intro v hv
  rw [secondLayer] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact not0
  · exact not1
  · exact not2
  · exact not3
  · exact not4
  · exact not5
  · exact not6
  · exact not7
  · exact not8
  · exact not9
  · exact not10
  · exact not11
  · exact not12
  · exact not13
  · exact not14
  · exact not15
  · exact not16
  · exact not17
  · exact not18
  · exact not19
  · exact not20
  · exact not21
  · exact not22
  · exact not23
  · exact not24
  · exact not25
  · exact not26
  · exact not27
  · exact not28
  · exact not29
  · exact not30
  · exact not31
  · exact not32
  · exact not33
  · exact not34
  · exact not35
  · exact not36
  · exact not37
  · exact not38
  · exact not39
  · exact not40
  · exact not41
  · exact not42
  · exact not43
  · exact not44
  · exact not45
  · exact not46
  · exact not47
  · exact not48
  · exact not49
  · exact not50
  · exact not51
  · exact not52
  · exact not53
  · exact not54
  · exact not55
  · exact not56
  · exact not57
  · exact not58
  · exact not59
  · exact not60
  · exact not61
  · exact not62
  · exact not63
  · exact not64
  · exact not65
  · exact not66
  · exact not67
  · exact not68
  · exact not69
  · exact not70
  · exact not71
  · exact not72
  · exact not73
  · exact not74
  · exact not75
  · exact not76
  · exact not77
  · exact not78
  · exact not79
  · exact not80
  · exact not81
  · exact not82
  · exact not83
  · exact not84
  · exact not85

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos0 : Excluded 20 8 s0 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos2 : Excluded 20 8 s2 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos3 : Excluded 20 8 s3 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos4 : Excluded 20 8 s4 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

def swaps5 : List (ℕ × ℕ) := [(0,2),(1,3),(4,5),(8,10),(9,11),(14,16),(15,17)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos5 : Excluded 20 8 s5 := fun h => nos1 (perm_feasible swaps5 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos6 : Excluded 20 8 s6 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos7 : Excluded 20 8 s7 := offAudit (g:=(.saved 345)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos8 : Excluded 20 8 s8 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

def swaps9 : List (ℕ × ℕ) := [(0,6),(1,7),(2,6),(3,7),(4,9),(5,8),(8,11),(9,10),(14,18),(15,19),(16,18),(17,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos9 : Excluded 20 8 s9 := fun h => nos1 (perm_feasible swaps9 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos10 : Excluded 20 8 s10 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos11 : Excluded 20 8 s11 := offAudit (g:=(.saved 346)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos12 : Excluded 20 8 s12 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

def swaps13 : List (ℕ × ℕ) := [(0,12),(1,13),(2,12),(3,13),(4,15),(5,14),(6,12),(7,13),(8,17),(9,16),(10,15),(11,14),(14,19),(15,18),(16,17)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos13 : Excluded 20 8 s13 := fun h => nos1 (perm_feasible swaps13 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos14 : Excluded 20 8 s14 := offAudit (g:=(.saved 220)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos15 : Excluded 20 8 s15 := offAudit (g:=(.saved 347)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos16 : Excluded 20 8 s16 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

def swaps17 : List (ℕ × ℕ) := [(0,4),(1,5),(2,5),(3,4),(6,8),(7,9),(8,10),(9,11),(12,14),(13,15),(14,16),(15,17)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos17 : Excluded 20 8 s17 := fun h => nos1 (perm_feasible swaps17 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos18 : Excluded 20 8 s18 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos19 : Excluded 20 8 s19 := offAudit (g:=(.saved 345)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos20 : Excluded 20 8 s20 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

def swaps21 : List (ℕ × ℕ) := [(0,8),(1,9),(2,9),(3,8),(4,7),(5,6),(6,7),(8,11),(9,10),(12,14),(13,15),(14,18),(15,19),(16,18),(17,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos21 : Excluded 20 8 s21 := fun h => nos1 (perm_feasible swaps21 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos22 : Excluded 20 8 s22 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos23 : Excluded 20 8 s23 := offAudit (g:=(.saved 346)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos24 : Excluded 20 8 s24 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

def swaps25 : List (ℕ × ℕ) := [(0,14),(1,15),(2,15),(3,14),(4,13),(5,12),(6,13),(7,12),(8,17),(9,16),(10,15),(11,14),(12,17),(13,16),(14,19),(15,18)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos25 : Excluded 20 8 s25 := fun h => nos1 (perm_feasible swaps25 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos26 : Excluded 20 8 s26 := offAudit (g:=(.saved 221)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos27 : Excluded 20 8 s27 := offAudit (g:=(.saved 347)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos28 : Excluded 20 8 s28 := offAudit (g:=(.saved 345)) certifiedDB (by decide) (by decide +kernel)

def swaps29 : List (ℕ × ℕ) := [(0,10),(1,11),(2,3),(4,7),(5,6),(8,9),(12,16),(13,17),(14,18),(15,19)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos29 : Excluded 20 8 s29 := fun h => nos1 (perm_feasible swaps29 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos30 : Excluded 20 8 s30 := offAudit (g:=(.saved 345)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos31 : Excluded 20 8 s31 := offAudit (g:=(.saved 346)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos32 : Excluded 20 8 s32 := offAudit (g:=(.saved 345)) certifiedDB (by decide) (by decide +kernel)

def swaps33 : List (ℕ × ℕ) := [(0,16),(1,17),(2,3),(4,13),(5,12),(6,12),(7,13),(8,15),(9,14),(10,16),(11,17),(12,16),(13,17),(14,19),(15,18)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos33 : Excluded 20 8 s33 := fun h => nos1 (perm_feasible swaps33 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos34 : Excluded 20 8 s34 := offAudit (g:=(.saved 345)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos35 : Excluded 20 8 s35 := offAudit (g:=(.saved 347)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos36 : Excluded 20 8 s36 := offAudit (g:=(.saved 346)) certifiedDB (by decide) (by decide +kernel)

def swaps37 : List (ℕ × ℕ) := [(0,18),(1,19),(2,7),(3,6),(4,13),(5,12),(6,9),(7,8),(8,15),(9,14),(10,18),(11,19),(12,19),(13,18),(14,17),(15,16)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos37 : Excluded 20 8 s37 := fun h => nos1 (perm_feasible swaps37 (by decide +kernel) (by decide +kernel) (by decide +kernel) h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos38 : Excluded 20 8 s38 := offAudit (g:=(.saved 346)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nos39 : Excluded 20 8 s39 := offAudit (g:=(.saved 347)) certifiedDB (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem firstLayer : successors 20 8 inputs = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39] := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem noinputs : Excluded 20 9 inputs := by
  apply join_exclusions (by decide +kernel)
  intro v hv
  rw [firstLayer] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact nos0
  · exact nos1
  · exact nos2
  · exact nos3
  · exact nos4
  · exact nos5
  · exact nos6
  · exact nos7
  · exact nos8
  · exact nos9
  · exact nos10
  · exact nos11
  · exact nos12
  · exact nos13
  · exact nos14
  · exact nos15
  · exact nos16
  · exact nos17
  · exact nos18
  · exact nos19
  · exact nos20
  · exact nos21
  · exact nos22
  · exact nos23
  · exact nos24
  · exact nos25
  · exact nos26
  · exact nos27
  · exact nos28
  · exact nos29
  · exact nos30
  · exact nos31
  · exact nos32
  · exact nos33
  · exact nos34
  · exact nos35
  · exact nos36
  · exact nos37
  · exact nos38
  · exact nos39

theorem floorK5 (C : Circuit) (fan : FanInTwo C) (eq : circuitFun 5 C = graph) : 10 ≤ C.gates.countP counted := by
  by_contra! small
  obtain ⟨k,lim,live⟩ := trace C fan eq
  exact noinputs ⟨k,by omega,live,by decide +kernel⟩

end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.KFive

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate

namespace Elimination

open PEqualNP.MetaComplexity
namespace Helpers
open PEqualNP.CircuitLowerBounds
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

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

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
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

abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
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

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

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

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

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
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

noncomputable def charged (g : Gate) : Bool :=
  GateOp.rec true true false (fun _ => true) true g.op

noncomputable def cost (gs : List Gate) : ℕ := gs.countP charged

theorem step_account (op : GateOp) (m : ℕ) (ins : List ℕ)
    (M : ℕ → Stat) (u v : ℕ → Bool)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (hlen : ins.length ≤ 2) (hag : ∀ i j, M i = Sum.inr j → u i = v i) :
    let r := simplify op m (ins.map M)
    let original := cost [⟨op, ins⟩]
    cost r.1.toList ≤ original ∧
      (cost r.1.toList = original → ∀ j, r.2 = Sum.inr j →
        op.eval (ins.map u) = op.eval (ins.map v)) := by
  rcases hop with rfl | rfl | rfl <;>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    (try have ha := hag a; cases hma : M a) <;>
    (try have hb := hag b; cases hmb : M b) <;>
    simp_all [simplify, simpAnd, simpOr, simpNot, cost, charged, GateOp.eval]

theorem weakCost (n : ℕ) (gs : List Gate) : ∀ (acc : List Stat × List Gate),
    (∀ g ∈ gs, Ok g) → cost (elim n gs acc).2 ≤ cost acc.2 + cost gs := by
  induction gs with
  | nil => intros; simp [elim,cost]
  | cons g gs ih =>
    intro acc hok
    have hg := hok g List.mem_cons_self
    have h := (step_account g.op (n + acc.2.length) g.inputs
        (fun i => acc.1.getD i (Sum.inl false)) (fun _ => false) (fun _ => false)
        hg.1 hg.2 (fun _ _ _ => rfl)).1
    change cost (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList ≤ cost [g] at h
    have ht := ih (elimStep n acc g) (fun g' h' => hok g' (List.mem_cons_of_mem _ h'))
    show cost (elim n gs (elimStep n acc g)).2 ≤ _
    have hcons : cost (g::gs) = cost [g] + cost gs := List.countP_append
      (p := charged) (l₁ := [g]) (l₂ := gs)
    rw [hcons]
    have hadd : cost (elimStep n acc g).2 = cost acc.2 +
        cost (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList :=
      List.countP_append
    rw [hadd] at ht
    omega

theorem strictCost (n : ℕ) (gs : List Gate) (out j : ℕ) :
    ∀ (acc : List Stat × List Gate) (u v : List Bool),
      (∀ g ∈ gs, Ok g) → u.length = acc.1.length → v.length = acc.1.length →
      (∀ i k, acc.1.getD i (Sum.inl false) = Sum.inr k → u.getD i false = v.getD i false) →
      (elim n gs acc).1.getD out (Sum.inl false) = Sum.inr j →
      (wiresFrom gs u).getD out false ≠ (wiresFrom gs v).getD out false →
      cost (elim n gs acc).2 + 1 ≤ cost acc.2 + cost gs := by
  induction gs with
  | nil =>
    intro acc u v _ _ _ hag hj hdiff
    exact (hdiff (hag out j hj)).elim
  | cons g gs ih =>
    intro acc u v hok hu hv hag hj hdiff
    let M := fun i => acc.1.getD i (Sum.inl false)
    let r := simplify g.op (n + acc.2.length) (g.inputs.map M)
    have hg := hok g List.mem_cons_self
    have ha := step_account g.op (n + acc.2.length) g.inputs M
      (fun i => u.getD i false) (fun i => v.getD i false) hg.1 hg.2 hag
    change cost r.1.toList ≤ cost [g] ∧ _ at ha
    have hcost : cost (elimStep n acc g).2 = cost acc.2 + cost r.1.toList := by
      apply List.countP_append
    have hcons : cost (g::gs) = cost [g] + cost gs := List.countP_append
      (p := charged) (l₁ := [g]) (l₂ := gs)
    have htail (g' : Gate) (h' : g' ∈ gs) := hok g' (List.mem_cons_of_mem _ h')
    change cost (elim n gs (elimStep n acc g)).2 + 1 ≤ _
    rw [hcons]
    by_cases heq : cost r.1.toList = cost [g]
    · let U := g.op.eval (g.inputs.map fun i => u.getD i false)
      let V := g.op.eval (g.inputs.map fun i => v.getD i false)
      have hnext := ih (elimStep n acc g) (u ++ [U]) (v ++ [V]) htail
        (by simp [elimStep,hu]) (by simp [elimStep,hv]) (by
          intro i k h
          change (acc.1 ++ [r.2]).getD i (Sum.inl false) = Sum.inr k at h
          by_cases hi : i = acc.1.length
          · subst i
            rw [getD_snoc_eq] at h
            rw [← hu, getD_snoc_eq, hu, ← hv, getD_snoc_eq]
            exact ha.2 heq k h
          · rw [getD_snoc_ne _ _ _ _ hi] at h
            rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
            exact hag i k h) hj hdiff
      omega
    · have hweak := weakCost n gs (elimStep n acc g) htail
      omega

def pinStat {n : ℕ} (p : Fin (n+1)) : Fin (n+1) → Stat :=
  Fin.insertNth (α := fun _ => Stat) p (Sum.inl false) (fun j => Sum.inr j.val)

theorem pinStat_valid {n : ℕ} (p i : Fin (n+1)) : (pinStat p i).Valid n := by
  cases i using Fin.succAboveCases p
  · simp [pinStat, Stat.Valid]
  · rename_i j
    simpa [pinStat, Stat.Valid] using j.isLt

theorem pinStat_val {n : ℕ} (p i : Fin (n+1)) (y : Fin n → Bool) :
    (pinStat p i).val (List.ofFn y) = Fin.insertNth (α := fun _ => Bool) p false y i := by
  cases i using Fin.succAboveCases p
  · simp [pinStat, Stat.val]
  · rename_i j
    simp only [pinStat, Fin.insertNth_apply_succAbove, Stat.val]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]

theorem getMap {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d : β) :
    (l.map f).getD i d = if h : i < l.length then f l[i] else d := by
  by_cases h : i < l.length
  · rw [dite_eq_left h,List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map]
  · rw [dite_eq_right h,List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]

theorem pinValid {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (k : ℕ) :
    ((l.map (pinStat p)).getD k (Sum.inl false)).Valid n := by
  rw [getMap]; split
  · exact pinStat_valid _ _
  · trivial

theorem pinMap {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (y : Fin n → Bool) (k : ℕ) :
    ((l.map (pinStat p)).getD k (Sum.inl false)).val (List.ofFn y) =
      (l.map (Fin.insertNth (α := fun _ => Bool) p false y)).getD k false := by
  rw [getMap,getMap]; split
  · exact pinStat_val _ _ _
  · rfl

theorem pinAgree {n : ℕ} (p : Fin (n+1)) (l : List (Fin (n+1))) (x : Fin (n+1) → Bool) (k j : ℕ)
    (h : (l.map (pinStat p)).getD k (Sum.inl false) = Sum.inr j) :
    (l.map (Function.update x p true)).getD k false = (l.map (Function.update x p false)).getD k false := by
  rw [getMap] at h
  rw [getMap,getMap]
  by_cases hk : k < l.length
  · simp only [dite_eq_left hk] at h ⊢
    have e : l[k] ≠ p := by
      intro e
      simp [e,pinStat] at h
    simp [Function.update_of_ne e]
  · simp [hk]

theorem restrict2958 : have x1 : List PEqualNP.CircuitLowerBounds.Gate → ℕ := fun (x1 : List PEqualNP.CircuitLowerBounds.Gate) => List.countP (fun (x2 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.rec Bool.true Bool.true Bool.false (fun (x3 : ℕ) => Bool.true) Bool.true x2.op) x1; ∀ (x2 : ℕ) (x3 : Fin (x2 + (1 : ℕ))) (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 : List (Fin (x2 + (1 : ℕ)))),   PEqualNP.MetaComplexity.FanInTwo x4 →     have x7 : (Fin (x2 + (1 : ℕ)) → Bool) → Bool := fun (x7 : Fin (x2 + (1 : ℕ)) → Bool) => x4.eval (List.map x7 x5);     (∃ (x8 : Fin (x2 + (1 : ℕ)) → Bool), x7 (Function.update x8 x3 Bool.true) ≠ x7 (Function.update x8 x3 Bool.false)) → (∃ (x9 : Fin x2 → Bool) (x10 : Fin x2 → Bool), x7 (x3.insertNth Bool.false x9) ≠ x7 (x3.insertNth Bool.false x10)) → ∃ (x10 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo x10 ∧ x1 x10.gates + (1 : ℕ) ≤ x1 x4.gates ∧ PEqualNP.MetaComplexity.circuitFun x2 x10 = fun (x11 : Fin x2 → Bool) => x7 (x3.insertNth Bool.false x11) := by
  dsimp only
  intro n p C l hfan
  intro hprobe hnc
  obtain ⟨x, hx⟩ := hprobe
  let M := l.map (pinStat p)
  let gs := C.gates
  let acc := elim n gs (M,[])
  have hok (g) (hg : g ∈ gs) : Ok g := hfan g hg
  have hval (y : Fin n → Bool) : (acc.1.getD C.output (Sum.inl false)).val
      (wiresFrom acc.2 (List.ofFn y)) = C.eval (l.map (p.insertNth false y)) := by
    let z := l.map (p.insertNth false y)
    have hi : Inv n (List.ofFn y) z (M,[]) := by
      refine ⟨by simp [M,z],?_⟩
      intro k
      exact ⟨pinValid p l k,pinMap p l y k⟩
    have he := ((inv_elim n (List.ofFn y) (by simp) gs z (M,[]) hok hi).2 C.output).2
    exact he
  cases ho : acc.1.getD C.output (Sum.inl false) with
  | inl b =>
    obtain ⟨a,c,hac⟩ := hnc
    exact (hac (by rw [← hval a, ← hval c, ho]; rfl)).elim
  | inr j =>
    let u := l.map (Function.update x p true)
    let v := l.map (Function.update x p false)
    have hdiff : (wiresFrom gs u).getD C.output false ≠ (wiresFrom gs v).getD C.output false := by
      exact hx
    have hs := strictCost n gs C.output j (M,[]) u v hok
      (by simp [u,M]) (by simp [v,M]) (pinAgree p l x) ho hdiff
    refine ⟨⟨acc.2,j⟩, elim_ok n gs (M,[]) (by simp), ?_, ?_⟩
    · change cost acc.2 + 1 ≤ cost gs
      simpa only [show cost [] = 0 from rfl, Nat.zero_add] using hs
    · funext y
      have h := hval y
      rw [ho] at h
      exact h

end Helpers
end Elimination

theorem eliminateSensitive : have x1 : List PEqualNP.CircuitLowerBounds.Gate → ℕ := fun (x1 : List PEqualNP.CircuitLowerBounds.Gate) => List.countP (fun (x2 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.rec Bool.true Bool.true Bool.false (fun (x3 : ℕ) => Bool.true) Bool.true x2.op) x1; ∀ (x2 : ℕ) (x3 : Fin (x2 + (1 : ℕ))) (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 : List (Fin (x2 + (1 : ℕ)))),   PEqualNP.MetaComplexity.FanInTwo x4 →     have x7 : (Fin (x2 + (1 : ℕ)) → Bool) → Bool := fun (x7 : Fin (x2 + (1 : ℕ)) → Bool) => x4.eval (List.map x7 x5);     (∃ (x8 : Fin (x2 + (1 : ℕ)) → Bool), x7 (Function.update x8 x3 Bool.true) ≠ x7 (Function.update x8 x3 Bool.false)) → (∃ (x9 : Fin x2 → Bool) (x10 : Fin x2 → Bool), x7 (x3.insertNth Bool.false x9) ≠ x7 (x3.insertNth Bool.false x10)) → ∃ (x10 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo x10 ∧ x1 x10.gates + (1 : ℕ) ≤ x1 x4.gates ∧ PEqualNP.MetaComplexity.circuitFun x2 x10 = fun (x11 : Fin x2 → Bool) => x7 (x3.insertNth Bool.false x11) :=
  PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.Elimination.Helpers.restrict2958

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
noncomputable def counted (g : Gate) : Bool := GateOp.rec (motive := fun _ => Bool) true true false (fun _ => true) true g.op
def edge (x : Fin 7 → Bool) : Bool := (x 0 && x 2) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 4 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)
def kfive (x : Fin 5 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 1 && x 3) || (x 1 && x 4) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 4)
def K5Bound := ∀ C : Circuit, FanInTwo C → circuitFun 5 C = kfive → 10 ≤ C.gates.countP counted
theorem reduction (lower : K5Bound) (C : Circuit) (fan : FanInTwo C) (correct : circuitFun 7 C = edge) :
    12 ≤ C.gates.countP counted := by
  let i : Fin 7 := 1
  let j : Fin 6 := 2
  let middle (x : Fin 6 → Bool) := edge (i.insertNth false x)
  have val (x : Fin 7 → Bool) : C.eval ((List.ofFn (id : Fin 7 → Fin 7)).map x) = edge x := by
    rw [List.map_ofFn]; exact congrFun correct x
  have dep : ∃ x, edge (Function.update x i true) ≠ edge (Function.update x i false) :=
    ⟨fun q => decide (q = 4), by decide⟩
  have nonconst : ∃ y z, edge (i.insertNth false y) ≠ edge (i.insertNth false z) :=
    ⟨fun _ => true, fun _ => false, by decide⟩
  obtain ⟨D, fd, c1, eqD⟩ := eliminateSensitive 6 i C (List.ofFn id) fan
    (by simpa only [val] using dep) (by simpa only [val] using nonconst)
  have vd (x : Fin 6 → Bool) : D.eval ((List.ofFn (id : Fin 6 → Fin 6)).map x) = middle x := by
    rw [List.map_ofFn]; exact (congrFun eqD x).trans (val _)
  have dj : ∃ x, middle (Function.update x j true) ≠ middle (Function.update x j false) :=
    ⟨fun q => decide (q = 4), by decide⟩
  have nc : ∃ y z, middle (j.insertNth false y) ≠ middle (j.insertNth false z) :=
    ⟨fun _ => true, fun _ => false, by decide⟩
  obtain ⟨T, ft, c2, eqT⟩ := eliminateSensitive 5 j D (List.ofFn id) fd
    (by simpa only [vd] using dj) (by simpa only [vd] using nc)
  have sm := lower T ft (eqT.trans (by
    funext y
    dsimp only
    rw [vd]
    exact (by decide +kernel : ∀ z : Fin 5 → Bool, middle (j.insertNth false z) = kfive z) y))
  change D.gates.countP counted + 1 ≤ C.gates.countP counted at c1
  change T.gates.countP counted + 1 ≤ D.gates.countP counted at c2
  omega
theorem bridge : ∀ x : Fin 7 → Bool, decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) = ((x 0 && x 2) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 4 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)) := by
  decide +kernel

def wg : List PEqualNP.CircuitLowerBounds.Gate := [⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩]

theorem wfits : ∀ g ∈ wg, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem weval : ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨wg, 19⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate

namespace PEqualNP.Outside.L_meta_122616_aux.SmallCertificate
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem certified : K5Bound := by
  intro C hc eqC
  have h := KFive.floorK5 C hc eqC
  have eq : counted = KFive.counted := by funext g; cases g with | mk op ins => cases op <;> rfl
  simpa only [eq] using h
end PEqualNP.Outside.L_meta_122616_aux.SmallCertificate

namespace PEqualNP.Outside.L_meta_122616_aux.Seven

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_122616_aux.SmallCertificate

abbrev target := PEqualNP.Outside.L_meta_122616_aux.SmallCertificate.edge

theorem smallMonotonize (s : ℕ) (h : HasCircuitSize 7 target s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧
      ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = target x := by
  obtain ⟨C, fit, size, computes⟩ := h
  by_cases hn : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hg, hop⟩ := hn
    have hb := reduction certified C fit (funext computes)
    have fewer : C.gates.countP counted < C.gates.length := by
      rw [List.countP_eq_length_filter]
      exact (List.length_filter_lt_length_iff_exists (p := counted)).mpr
        ⟨g, hg, by simp [counted, hop]⟩
    refine ⟨⟨wg,19⟩, ?_, ?_, fun x => (weval x).trans (bridge x)⟩
    · intro u hu
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using wfits u hu
    · change 13 ≤ s
      change C.gates.length ≤ s at size
      omega
  · refine ⟨C, ?_, size, computes⟩
    intro u hu
    obtain ⟨ops, arity⟩ := fit u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops ⊢
    exact ⟨ops.imp_right (fun k => k.resolve_right (fun he => hn ⟨u, hu, he⟩)), arity⟩

end PEqualNP.Outside.L_meta_122616_aux.Seven

namespace PEqualNP.Outside.L_meta_122616_aux.Twin

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def quotientInput (x : Fin 8 → Bool) (i : Fin 7) : Bool :=
  [x 1 || x 2, x 0, x 4, x 3, x 5, x 6, x 7].getD i.val false

def wire (i : ℕ) : ℕ :=
  if i < 7 then [8, 0, 4, 3, 5, 6, 7].getD i 0 else i + 2

def remapGate (g : Gate) : Gate := ⟨g.op, g.inputs.map wire⟩

def expand (c : Circuit) : Circuit := ⟨⟨.or, [1,2]⟩ :: c.gates.map remapGate, wire c.output⟩

theorem expand_size (c : Circuit) : (expand c).size = c.size + 1 := by simp [expand, Circuit.size]

theorem expand_mono (c : Circuit) (hc : Monotone2 c) : Monotone2 (expand c) := by
  intro g h
  change g ∈ (⟨.or, [1,2]⟩ : Gate) :: c.gates.map remapGate at h
  rcases List.mem_cons.mp h with rfl | hm
  · simp
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    simpa [remapGate] using hc a ha

def advance (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wire_lt_nine {i : ℕ} (hi : i < 7) : wire i < 9 := by
  interval_cases i <;> decide

theorem getD_append_one_ne (w : List Bool) (b : Bool) (i : ℕ) (h : i ≠ w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  by_cases hi : i < w.length
  · exact List.getD_append _ _ _ _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem sim_fold (gs : List Gate) (a b : List Bool)
    (ha : 7 ≤ a.length) (hb : b.length = a.length + 2)
    (hv : ∀ i, b.getD (wire i) false = a.getD i false) :
    ∀ i, ((gs.map remapGate).foldl advance b).getD (wire i) false =
      (gs.foldl advance a).getD i false := by
  induction gs generalizing a b with
  | nil => exact hv
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · simp [advance]; omega
    · simp [advance, hb]
    · intro i
      have vals : (g.inputs.map wire).map (fun k => b.getD k false) = g.inputs.map (fun k => a.getD k false) := by
        rw [List.map_map]
        apply congrArg (fun f : ℕ → Bool => g.inputs.map f)
        funext j
        exact hv j
      unfold advance remapGate
      dsimp only
      rw [vals]
      by_cases h : i = a.length
      · subst i
        have hidx : wire a.length = b.length := by simp [wire, Nat.not_lt.mpr ha, hb]
        rw [hidx]
        simp
      · have hidx : wire i ≠ b.length := by
          by_cases h7 : i < 7
          · have := wire_lt_nine h7; omega
          · simp [wire, h7]; omega
        rw [getD_append_one_ne _ _ _ hidx, getD_append_one_ne _ _ _ h, hv]

theorem expand_eval (c : Circuit) (x : Fin 8 → Bool) :
    (expand c).eval (List.ofFn x) = c.eval (List.ofFn (quotientInput x)) := by
  let a := List.ofFn (quotientInput x)
  let b := advance (List.ofFn x) ⟨.or,[1,2]⟩
  have ha : a.length = 7 := by simp [a]
  have hb : b.length = 9 := by simp [b,advance]
  have init_small : ∀ (z : Fin 8 → Bool) (i : Fin 7),
      (advance (List.ofFn z) ⟨.or, [1,2]⟩).getD (wire i.val) false =
        (List.ofFn (quotientInput z)).getD i.val false := by
    intro z i
    fin_cases i <;> first | rfl | simp [advance, GateOp.eval, wire, quotientInput, List.ofFn_succ, List.getD]
  have hv : ∀ i, b.getD (wire i) false = a.getD i false := by
    intro i
    by_cases h : i < 7
    · exact init_small x ⟨i,h⟩
    · rw [List.getD_eq_default _ _ (by simp [wire, h]; omega), List.getD_eq_default _ _ (by omega)]
  exact sim_fold c.gates a b (by omega) (by omega) hv c.output

def edgeFn {n : ℕ} (edges : List ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i < edges.length / 2, (List.ofFn x).getD (edges.getD (2*i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2*i+1) 0) false = true)
def large : (Fin 8 → Bool) → Bool := edgeFn [0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]
def small (x : Fin 7 → Bool) : Bool := (x 0 && x 2) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 4 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)
def project : Fin 8 → Fin 7 := ![1,0,0,3,2,4,5,6]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem restriction : ∀ x : Fin 7 → Bool,
    large (Function.update (x ∘ project) 2 false) = small x := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem expansion : ∀ x : Fin 8 → Bool, small (quotientInput x) = large x := by decide +kernel

theorem depends : ∃ x : Fin 8 → Bool, large (Function.update x 2 (!x 2)) ≠ large x := by
  refine ⟨fun i => decide (i = 4), ?_⟩
  decide +kernel

theorem nonconstant : ∃ x y : Fin 8 → Bool,
    large (Function.update x 2 false) ≠ large (Function.update y 2 false) := by
  refine ⟨fun _ => false, fun i => decide (i = 0 ∨ i = 3), ?_⟩
  decide +kernel

theorem zero_impossible (hc : HasCircuitSize 8 large 0) : False := by
  obtain ⟨⟨gs,o⟩, _, hs, ev⟩ := hc
  change gs.length ≤ 0 at hs
  have hn : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  have impossible : ∀ j : Fin 8, ∃ x : Fin 8 → Bool, x j ≠ large x := by decide +kernel
  by_cases ho : o < 8
  · obtain ⟨x, hx⟩ := impossible ⟨o,ho⟩
    have e := ev x
    change (List.ofFn x).getD o false = large x at e
    have read : (List.ofFn x).getD o false = x ⟨o,ho⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ho)]
      simp only [Option.getD_some, List.getElem_ofFn]
    exact hx (read.symm.trans e)
  · let x : Fin 8 → Bool := fun _ => true
    have e := ev x
    have one : large x = true := by decide +kernel
    change (List.ofFn x).getD o false = large x at e
    rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt ho), one] at e
    contradiction

theorem transfer (sm : ∀ s, HasCircuitSize 7 small s → ∃ D : Circuit,
    Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = small x)
    (s : ℕ) (hc : HasCircuitSize 8 large s) : ∃ E : Circuit, Monotone2 E ∧ E.size ≤ s ∧
    ∀ x : Fin 8 → Bool, E.eval (List.ofFn x) = large x := by
  cases s with
  | zero => exact (zero_impossible hc).elim
  | succ t =>
    have h := PEqualNP.Outside.L_meta_122616_aux.GateRestriction.one_gate_at 7 large 2 false t depends nonconstant hc
    obtain ⟨Q,hq,hs,he⟩ := PEqualNP.Outside.L_meta_122616_aux.GateRestriction.relabel_size project _ _ h
    obtain ⟨D,hm,hl,hev⟩ := sm t ⟨Q,hq,hs,fun x => (he x).trans (restriction x)⟩
    refine ⟨expand D, expand_mono D hm, ?_, ?_⟩
    · rw [expand_size]; omega
    · intro x
      exact ((expand_eval D x).trans (hev (quotientInput x))).trans (expansion x)

end PEqualNP.Outside.L_meta_122616_aux.Twin

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_122616_aux.Twin in
theorem PEqualNP.Outside.L_meta_122616 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o legal _ computes
  have h : HasCircuitSize 8 large gates.length := by
    refine ⟨⟨gates, o⟩, ?_, le_rfl, computes⟩
    intro g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using legal g hg
  obtain ⟨D, hm, hs, hd⟩ := transfer PEqualNP.Outside.L_meta_122616_aux.Seven.smallMonotonize gates.length h
  refine ⟨D.gates, D.output, ?_, hs, hd⟩
  intro g hg
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm g hg
