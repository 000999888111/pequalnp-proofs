import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_121900_aux.GateRestriction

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
end PEqualNP.Outside.L_meta_121900_aux.GateRestriction

namespace PEqualNP.Outside.L_meta_121900_aux.SmallCertificate
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [(@OfNat.ofNat _ ((((((((89 * 10000000000000000000 + 3853861996173139971) * 10000000000000000000 + 6016665470564084986) * 10000000000000000000 + 2438803949289184823) * 10000000000000000000 + 7429581450935338236) * 10000000000000000000 + 4651201249532111268) * 10000000000000000000 + 9517933545721243240) * 10000000000000000000 + 3390250258854129771) * 10000000000000000000 + 3297622432670722730) _),(@OfNat.ofNat _ ((((((((107 * 10000000000000000000 + 2624634395407767965) * 10000000000000000000 + 9219998564676901983) * 10000000000000000000 + 4926564739147021788) * 10000000000000000000 + 4915497741122405883) * 10000000000000000000 + 7581441499438533522) * 10000000000000000000 + 7421520254865491888) * 10000000000000000000 + 4068300310624955725) * 10000000000000000000 + 5957146919204867276) _),(@OfNat.ofNat _ ((((((((126 * 10000000000000000000 + 1911334582832668195) * 10000000000000000000 + 2023527723149296451) * 10000000000000000000 + 1678311457820025633) * 10000000000000000000 + 5194703224849889275) * 10000000000000000000 + 95813528751215909) * 10000000000000000000 + 1084141476312343398) * 10000000000000000000 + 1256823894852889088) * 10000000000000000000 + 9361349316711608560) _),(@OfNat.ofNat _ ((((((((133 * 10000000000000000000 + 5563747107122512642) * 10000000000000000000 + 3931515722554897411) * 10000000000000000000 + 3527240142128587440) * 10000000000000000000 + 9233304580385875030) * 10000000000000000000 + 3603351283347590378) * 10000000000000000000 + 5116289811505670833) * 10000000000000000000 + 8139517896497999347) * 10000000000000000000 + 452478654262869760) _),(@OfNat.ofNat _ ((((((((134 * 10000000000000000000 + 760334615130450764) * 10000000000000000000 + 7333602124270744930) * 10000000000000000000 + 1572915809861971480) * 10000000000000000000 + 4343768786376359766) * 10000000000000000000 + 2002711256755796972) * 10000000000000000000 + 4436134386355510558) * 10000000000000000000 + 8947848718226290081) * 10000000000000000000 + 351549134401372160) _),(@OfNat.ofNat _ ((((((((134 * 10000000000000000000 + 780792682084854998) * 10000000000000000000 + 4871490950625460264) * 10000000000000000000 + 6216875873299353062) * 10000000000000000000 + 9700844297744896078) * 10000000000000000000 + 1863686381587396241) * 10000000000000000000 + 1154347347423141665) * 10000000000000000000 + 5594084860048477501) * 10000000000000000000 + 5044616064818216960) _),(@OfNat.ofNat _ ((((((((134 * 10000000000000000000 + 780792994259709884) * 10000000000000000000 + 7186273910239236969) * 10000000000000000000 + 4440189007833225800) * 10000000000000000000 + 6313609866867351485) * 10000000000000000000 + 7287274768220802268) * 10000000000000000000 + 3871290031777013624) * 10000000000000000000 + 2877419276157087146) * 10000000000000000000 + 7260109520434626560) _),(@OfNat.ofNat _ ((((((((134 * 10000000000000000000 + 780792994259709957) * 10000000000000000000 + 4024998205846127439) * 10000000000000000000 + 9638143959988985112) * 10000000000000000000 + 8240362162041626858) * 10000000000000000000 + 3029620646167694378) * 10000000000000000000 + 7052707948243228417) * 10000000000000000000 + 6994463833618263764) * 10000000000000000000 + 8515027502377205760) _),(@OfNat.ofNat _ ((((((((134 * 10000000000000000000 + 780792994259709957) * 10000000000000000000 + 4024998205846127479) * 10000000000000000000 + 3658205923933777235) * 10000000000000000000 + 6144372176403007343) * 10000000000000000000 + 1184712636981971479) * 10000000000000000000 + 8567050231702786327) * 10000000000000000000 + 8086908824224790711) * 10000000000000000000 + 2362425735876444160) _)]
def graph : Sig := (@OfNat.ofNat _ ((((((((134 * 10000000000000000000 + 780792994259691277) * 10000000000000000000 + 6461763386194296290) * 10000000000000000000 + 1820084555352312241) * 10000000000000000000 + 4938685107176550231) * 10000000000000000000 + 5939399204263191568) * 10000000000000000000 + 8111587405519682763) * 10000000000000000000 + 6513397343072996166) * 10000000000000000000 + 1603724254070369792) _)
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩

def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => (@OfNat.ofNat _ (((((((72 * 10000000000000000000 + 6838724295606890588) * 10000000000000000000 + 7258140843990135680) * 10000000000000000000 + 5638782338258416908) * 10000000000000000000 + 752246511603091378) * 10000000000000000000 + 7693395374998438252) * 10000000000000000000 + 6383645477675585077) * 10000000000000000000 + 5885168074347773953) _)
  | 1 => (@OfNat.ofNat _ ((((((39 * 10000000000000000000 + 4020061963944792122) * 10000000000000000000 + 7904010014361380519) * 10000000000000000000 + 5531359702762863371) * 10000000000000000000 + 8643892544096793508) * 10000000000000000000 + 2087844682775738783) * 10000000000000000000 + 6599421972888158209) _)
  | 2 => (@OfNat.ofNat _ (((((21 * 10000000000000000000 + 3598703592091008251) * 10000000000000000000 + 813795406868310026) * 10000000000000000000 + 2755073653406778003) * 10000000000000000000 + 1159248786028982011) * 10000000000000000000 + 6580774948926128129) _)
  | 3 => (@OfNat.ofNat _ ((((11 * 10000000000000000000 + 5792089237316195423) * 10000000000000000000 + 5709850086879078532) * 10000000000000000000 + 6998466564056403945) * 10000000000000000000 + 7584007913129639937) _)
  | 4 => (@OfNat.ofNat _ (((6 * 10000000000000000000 + 2771017353866807641) * 10000000000000000000 + 7607179012860487958) * 10000000000000000000 + 4176795969512275969) _)
  | 5 => (@OfNat.ofNat _ ((3 * 10000000000000000000 + 4028236692093846346) * 10000000000000000000 + 3374607431768211457) _)
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he

abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he

abbrev Bits := BitVec 663
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 663 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 663 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 663 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 663 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 663) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 663) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 663) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 663) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 663 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 663) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 663 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)

def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none

abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 663) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 663) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))

def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h

def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 663) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
def g42Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1786051207 * 10000000000000000000 + 104894301372371255) * 10000000000000000000 + 1101443914873033741) * 10000000000000000000 + 4221965033016086162) * 10000000000000000000 + 2001335529089437135) * 10000000000000000000 + 8763862823830561386) * 10000000000000000000 + 8131670618096249679) * 10000000000000000000 + 4151836504959424634) * 10000000000000000000 + 9216916924177347326) * 10000000000000000000 + 2131927142627311290) * 10000000000000000000 + 6252300919257152443) _), (@OfNat.ofNat _ ((((((((((3348955513 * 10000000000000000000 + 3903317650727483557) * 10000000000000000000 + 183183510394471435) * 10000000000000000000 + 1716920668943774677) * 10000000000000000000 + 8068423173515801999) * 10000000000000000000 + 7002050604341089583) * 10000000000000000000 + 3241037556640271976) * 10000000000000000000 + 7865711812997358195) * 10000000000000000000 + 3890857699275740850) * 10000000000000000000 + 2009461530718476472) * 10000000000000000000 + 5796625452532498672) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2806651896 * 10000000000000000000 + 7307691045013726258) * 10000000000000000000 + 302269009086195879) * 10000000000000000000 + 3777373623310992540) * 10000000000000000000 + 6002098688569115499) * 10000000000000000000 + 2343213008876596464) * 10000000000000000000 + 9921196685579820924) * 10000000000000000000 + 7952885936364810140) * 10000000000000000000 + 5912298023707260084) * 10000000000000000000 + 493028366985774885) * 10000000000000000000 + 2682187158832668125) _), (@OfNat.ofNat _ ((((((((((1752003 * 10000000000000000000 + 9306253370468599258) * 10000000000000000000 + 9887618720120530720) * 10000000000000000000 + 811779712617809978) * 10000000000000000000 + 9054704903569717918) * 10000000000000000000 + 9116924954540591728) * 10000000000000000000 + 7906482363356861246) * 10000000000000000000 + 1296293859174992078) * 10000000000000000000 + 5746215463091433816) * 10000000000000000000 + 8193570212676284842) * 10000000000000000000 + 5176979662805405440) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3316952241 * 10000000000000000000 + 5909089416834403759) * 10000000000000000000 + 4902681556192776948) * 10000000000000000000 + 3555077918458445729) * 10000000000000000000 + 8002480268308954680) * 10000000000000000000 + 9132888101399614004) * 10000000000000000000 + 815959719321606547) * 10000000000000000000 + 4853410652067502893) * 10000000000000000000 + 4259988573472216462) * 10000000000000000000 + 9673578979165006682) * 10000000000000000000 + 5897130278620425966) _), (@OfNat.ofNat _ ((((((((((28032062 * 10000000000000000000 + 8900053927497588143) * 10000000000000000000 + 8201899521928491521) * 10000000000000000000 + 2988475401884959662) * 10000000000000000000 + 4875278457115486702) * 10000000000000000000 + 5870799272649467660) * 10000000000000000000 + 6503717813709779938) * 10000000000000000000 + 740701746799873257) * 10000000000000000000 + 1939447409462941069) * 10000000000000000000 + 1097123402820557480) * 10000000000000000000 + 2831674604886487040) _)),
    (0x0, 0x0)]
def g42C : List ColumnInfo := []
def g42D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g42L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g42D3)
  | _ => emptyPacking
def g42I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g42 : Forest := ⟨42, 3, fun i => (g42Y[i]?).getD (0,0), g42C, [[]], g42L, g42I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42P3n0 : block g42 3 0 1 = true := by decide +kernel
theorem g42B3 : block g42 3 0 1 = true := g42P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42T : checkedTables g42 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g42 0 0 0 = true)
  · exact (rfl : block g42 1 0 0 = true)
  · exact (rfl : block g42 2 0 0 = true)
  · exact g42B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g42G : graphValid g42 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low42 : Lower true (varsX 42) (graphGoal 42) 4 := lower_forest (g:=g42) (i:=0) (hints:=1052720) (before_sound [] baseKnown) g42G g42T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K42 := extendKnown [] 4 [(42,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V42 : Known true K42 := extend_ok (m:=42) baseKnown low42 (by decide +kernel)

def g84Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1786051207 * 10000000000000000000 + 104894301372371255) * 10000000000000000000 + 1101443914873033741) * 10000000000000000000 + 4221965033016086162) * 10000000000000000000 + 2001335529089437135) * 10000000000000000000 + 8763862823830561386) * 10000000000000000000 + 8131670618096249679) * 10000000000000000000 + 4151836504959424634) * 10000000000000000000 + 9216916924177347326) * 10000000000000000000 + 2131927142627311290) * 10000000000000000000 + 6252300919257152443) _), (@OfNat.ofNat _ ((((((((((3348955513 * 10000000000000000000 + 3903317650727483557) * 10000000000000000000 + 183183510394471435) * 10000000000000000000 + 1716920668943774677) * 10000000000000000000 + 8068423173515801999) * 10000000000000000000 + 7002050604341089583) * 10000000000000000000 + 3241037556640271976) * 10000000000000000000 + 7865711812997358195) * 10000000000000000000 + 3890857699275740850) * 10000000000000000000 + 2009461530718476472) * 10000000000000000000 + 5796625452532498672) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2806651896 * 10000000000000000000 + 7307691045013726258) * 10000000000000000000 + 302269009086195879) * 10000000000000000000 + 3777373623310992540) * 10000000000000000000 + 6002098688569115499) * 10000000000000000000 + 2343213008876596464) * 10000000000000000000 + 9921196685579820924) * 10000000000000000000 + 7952885936364810140) * 10000000000000000000 + 5912298023707260084) * 10000000000000000000 + 493028366985774885) * 10000000000000000000 + 2682187158832668125) _), (@OfNat.ofNat _ ((((((((((1752003 * 10000000000000000000 + 9306253370468599258) * 10000000000000000000 + 9887618720120530720) * 10000000000000000000 + 811779712617809978) * 10000000000000000000 + 9054704903569717918) * 10000000000000000000 + 9116924954540591728) * 10000000000000000000 + 7906482363356861246) * 10000000000000000000 + 1296293859174992078) * 10000000000000000000 + 5746215463091433816) * 10000000000000000000 + 8193570212676284842) * 10000000000000000000 + 5176979662805405440) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3316952241 * 10000000000000000000 + 5909089416834403759) * 10000000000000000000 + 4902681556192776948) * 10000000000000000000 + 3555077918458445729) * 10000000000000000000 + 8002480268308954680) * 10000000000000000000 + 9132888101399614004) * 10000000000000000000 + 815959719321606547) * 10000000000000000000 + 4853410652067502893) * 10000000000000000000 + 4259988573472216462) * 10000000000000000000 + 9673578979165006682) * 10000000000000000000 + 5897130278620425966) _), (@OfNat.ofNat _ ((((((((((28032062 * 10000000000000000000 + 8900053927497588143) * 10000000000000000000 + 8201899521928491521) * 10000000000000000000 + 2988475401884959662) * 10000000000000000000 + 4875278457115486702) * 10000000000000000000 + 5870799272649467660) * 10000000000000000000 + 6503717813709779938) * 10000000000000000000 + 740701746799873257) * 10000000000000000000 + 1939447409462941069) * 10000000000000000000 + 1097123402820557480) * 10000000000000000000 + 2831674604886487040) _))]
def g84C : List ColumnInfo := []
def g84D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g84L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g84D3)
  | _ => emptyPacking
def g84I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g84 : Forest := ⟨84, 3, fun i => (g84Y[i]?).getD (0,0), g84C, [[]], g84L, g84I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84P3n0 : block g84 3 0 1 = true := by decide +kernel
theorem g84B3 : block g84 3 0 1 = true := g84P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84T : checkedTables g84 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g84 0 0 0 = true)
  · exact (rfl : block g84 1 0 0 = true)
  · exact (rfl : block g84 2 0 0 = true)
  · exact g84B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g84G : graphValid g84 (boundsBefore K42) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low84 : Lower true (varsX 84) (graphGoal 84) 4 := lower_forest (g:=g84) (i:=0) (hints:=33686528) (before_sound K42 V42) g84G g84T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K84 := extendKnown K42 4 [(84,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V84 : Known true K84 := extend_ok (m:=84) V42 low84 (by decide +kernel)

def g98Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1786051207 * 10000000000000000000 + 104894301372371255) * 10000000000000000000 + 1101443914873033741) * 10000000000000000000 + 4221965033016086162) * 10000000000000000000 + 2001335529089437135) * 10000000000000000000 + 8763862823830561386) * 10000000000000000000 + 8131670618096249679) * 10000000000000000000 + 4151836504959424634) * 10000000000000000000 + 9216916924177347326) * 10000000000000000000 + 2131927142627311290) * 10000000000000000000 + 6252300919257152443) _), (@OfNat.ofNat _ ((((((((((3348955513 * 10000000000000000000 + 3903317650727483557) * 10000000000000000000 + 183183510394471435) * 10000000000000000000 + 1716920668943774677) * 10000000000000000000 + 8068423173515801999) * 10000000000000000000 + 7002050604341089583) * 10000000000000000000 + 3241037556640271976) * 10000000000000000000 + 7865711812997358195) * 10000000000000000000 + 3890857699275740850) * 10000000000000000000 + 2009461530718476472) * 10000000000000000000 + 5796625452532498672) _)),
    (0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2806651896 * 10000000000000000000 + 7307691045013726258) * 10000000000000000000 + 302269009086195879) * 10000000000000000000 + 3777373623310992540) * 10000000000000000000 + 6002098688569115499) * 10000000000000000000 + 2343213008876596464) * 10000000000000000000 + 9921196685579820924) * 10000000000000000000 + 7952885936364810140) * 10000000000000000000 + 5912298023707260084) * 10000000000000000000 + 493028366985774885) * 10000000000000000000 + 2682187158832668125) _), (@OfNat.ofNat _ ((((((((((1752003 * 10000000000000000000 + 9306253370468599258) * 10000000000000000000 + 9887618720120530720) * 10000000000000000000 + 811779712617809978) * 10000000000000000000 + 9054704903569717918) * 10000000000000000000 + 9116924954540591728) * 10000000000000000000 + 7906482363356861246) * 10000000000000000000 + 1296293859174992078) * 10000000000000000000 + 5746215463091433816) * 10000000000000000000 + 8193570212676284842) * 10000000000000000000 + 5176979662805405440) _)),
    ((@OfNat.ofNat _ ((((((((((3316952241 * 10000000000000000000 + 5909089416834403759) * 10000000000000000000 + 4902681556192776948) * 10000000000000000000 + 3555077918458445729) * 10000000000000000000 + 8002480268308954680) * 10000000000000000000 + 9132888101399614004) * 10000000000000000000 + 815959719321606547) * 10000000000000000000 + 4853410652067502893) * 10000000000000000000 + 4259988573472216462) * 10000000000000000000 + 9673578979165006682) * 10000000000000000000 + 5897130278620425966) _), (@OfNat.ofNat _ ((((((((((28032062 * 10000000000000000000 + 8900053927497588143) * 10000000000000000000 + 8201899521928491521) * 10000000000000000000 + 2988475401884959662) * 10000000000000000000 + 4875278457115486702) * 10000000000000000000 + 5870799272649467660) * 10000000000000000000 + 6503717813709779938) * 10000000000000000000 + 740701746799873257) * 10000000000000000000 + 1939447409462941069) * 10000000000000000000 + 1097123402820557480) * 10000000000000000000 + 2831674604886487040) _))]
def g98C : List ColumnInfo := []
def g98D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g98L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g98D3)
  | _ => emptyPacking
def g98I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g98 : Forest := ⟨98, 3, fun i => (g98Y[i]?).getD (0,0), g98C, [[]], g98L, g98I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98P3n0 : block g98 3 0 1 = true := by decide +kernel
theorem g98B3 : block g98 3 0 1 = true := g98P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98T : checkedTables g98 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g98 0 0 0 = true)
  · exact (rfl : block g98 1 0 0 = true)
  · exact (rfl : block g98 2 0 0 = true)
  · exact g98B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g98G : graphValid g98 (boundsBefore K84) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low98 : Lower true (varsX 98) (graphGoal 98) 4 := lower_forest (g:=g98) (i:=0) (hints:=17825872) (before_sound K84 V84) g98G g98T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K98 := extendKnown K84 4 [(98,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V98 : Known true K98 := extend_ok (m:=98) V84 low98 (by decide +kernel)

def g100Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1786051207 * 10000000000000000000 + 104894301372371255) * 10000000000000000000 + 1101443914873033741) * 10000000000000000000 + 4221965033016086162) * 10000000000000000000 + 2001335529089437135) * 10000000000000000000 + 8763862823830561386) * 10000000000000000000 + 8131670618096249679) * 10000000000000000000 + 4151836504959424634) * 10000000000000000000 + 9216916924177347326) * 10000000000000000000 + 2131927142627311290) * 10000000000000000000 + 6252300919257152443) _), (@OfNat.ofNat _ ((((((((((3348955513 * 10000000000000000000 + 3903317650727483557) * 10000000000000000000 + 183183510394471435) * 10000000000000000000 + 1716920668943774677) * 10000000000000000000 + 8068423173515801999) * 10000000000000000000 + 7002050604341089583) * 10000000000000000000 + 3241037556640271976) * 10000000000000000000 + 7865711812997358195) * 10000000000000000000 + 3890857699275740850) * 10000000000000000000 + 2009461530718476472) * 10000000000000000000 + 5796625452532498672) _)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2806651896 * 10000000000000000000 + 7307691045013726258) * 10000000000000000000 + 302269009086195879) * 10000000000000000000 + 3777373623310992540) * 10000000000000000000 + 6002098688569115499) * 10000000000000000000 + 2343213008876596464) * 10000000000000000000 + 9921196685579820924) * 10000000000000000000 + 7952885936364810140) * 10000000000000000000 + 5912298023707260084) * 10000000000000000000 + 493028366985774885) * 10000000000000000000 + 2682187158832668125) _), (@OfNat.ofNat _ ((((((((((1752003 * 10000000000000000000 + 9306253370468599258) * 10000000000000000000 + 9887618720120530720) * 10000000000000000000 + 811779712617809978) * 10000000000000000000 + 9054704903569717918) * 10000000000000000000 + 9116924954540591728) * 10000000000000000000 + 7906482363356861246) * 10000000000000000000 + 1296293859174992078) * 10000000000000000000 + 5746215463091433816) * 10000000000000000000 + 8193570212676284842) * 10000000000000000000 + 5176979662805405440) _)),
    ((@OfNat.ofNat _ ((((((((((3316952241 * 10000000000000000000 + 5909089416834403759) * 10000000000000000000 + 4902681556192776948) * 10000000000000000000 + 3555077918458445729) * 10000000000000000000 + 8002480268308954680) * 10000000000000000000 + 9132888101399614004) * 10000000000000000000 + 815959719321606547) * 10000000000000000000 + 4853410652067502893) * 10000000000000000000 + 4259988573472216462) * 10000000000000000000 + 9673578979165006682) * 10000000000000000000 + 5897130278620425966) _), (@OfNat.ofNat _ ((((((((((28032062 * 10000000000000000000 + 8900053927497588143) * 10000000000000000000 + 8201899521928491521) * 10000000000000000000 + 2988475401884959662) * 10000000000000000000 + 4875278457115486702) * 10000000000000000000 + 5870799272649467660) * 10000000000000000000 + 6503717813709779938) * 10000000000000000000 + 740701746799873257) * 10000000000000000000 + 1939447409462941069) * 10000000000000000000 + 1097123402820557480) * 10000000000000000000 + 2831674604886487040) _))]
def g100C : List ColumnInfo := []
def g100D3 (j : Nat) : Nat := if j = 0 then 0x7 else 0
def g100L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g100D3)
  | _ => emptyPacking
def g100I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g100 : Forest := ⟨100, 3, fun i => (g100Y[i]?).getD (0,0), g100C, [[]], g100L, g100I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100P3n0 : block g100 3 0 1 = true := by decide +kernel
theorem g100B3 : block g100 3 0 1 = true := g100P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100T : checkedTables g100 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g100 0 0 0 = true)
  · exact (rfl : block g100 1 0 0 = true)
  · exact (rfl : block g100 2 0 0 = true)
  · exact g100B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g100G : graphValid g100 (boundsBefore K98) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low100 : Lower true (varsX 100) (graphGoal 100) 4 := lower_forest (g:=g100) (i:=0) (hints:=35652864) (before_sound K98 V98) g100G g100T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K100 := extendKnown K98 4 [(100,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V100 : Known true K100 := extend_ok (m:=100) V98 low100 (by decide +kernel)

def g46Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1415559175 * 10000000000000000000 + 8106618771146399918) * 10000000000000000000 + 4336760832727159814) * 10000000000000000000 + 6301166024210400970) * 10000000000000000000 + 412017395853663483) * 10000000000000000000 + 4245331592272754132) * 10000000000000000000 + 4057390607297419021) * 10000000000000000000 + 8456934999038291540) * 10000000000000000000 + 3978182689416488585) * 10000000000000000000 + 3548787657072526561) * 10000000000000000000 + 630492900781109079) _), (@OfNat.ofNat _ ((((((((((3767568335 * 10000000000000000000 + 1455313920967123191) * 10000000000000000000 + 7125481633585674137) * 10000000000000000000 + 7249020043053740204) * 10000000000000000000 + 2088980300477903169) * 10000000000000000000 + 9738309925690762633) * 10000000000000000000 + 808868090180069736) * 10000000000000000000 + 7511477558105505214) * 10000000000000000000 + 4969486810296726384) * 10000000000000000000 + 9530656749408231250) * 10000000000000000000 + 7993537119919537664) _)),
    ((@OfNat.ofNat _ ((((((((((1602802453 * 10000000000000000000 + 342944005425024246) * 10000000000000000000 + 2688184223299535451) * 10000000000000000000 + 4859521318418125966) * 10000000000000000000 + 783977368850179817) * 10000000000000000000 + 2108470691779732192) * 10000000000000000000 + 2477680370167447992) * 10000000000000000000 + 9893037512138594654) * 10000000000000000000 + 2070534897011262207) * 10000000000000000000 + 7563177558801696741) * 10000000000000000000 + 978441697180726682) _), (@OfNat.ofNat _ ((((((((((3827135787 * 10000000000000000000 + 9721061708333646814) * 10000000000000000000 + 5003533721323654809) * 10000000000000000000 + 5225377472565678842) * 10000000000000000000 + 7818343377999501088) * 10000000000000000000 + 3508687626453504801) * 10000000000000000000 + 6442078844669336189) * 10000000000000000000 + 9288217530981932770) * 10000000000000000000 + 7574581804968675832) * 10000000000000000000 + 5282929401146144094) * 10000000000000000000 + 4644062368090554368) _)),
    ((@OfNat.ofNat _ ((((((((((2149552822 * 10000000000000000000 + 5273013689518607283) * 10000000000000000000 + 5474340523770872311) * 10000000000000000000 + 1049918777504682954) * 10000000000000000000 + 5070100490000007511) * 10000000000000000000 + 8668836862340108126) * 10000000000000000000 + 9864926477747932588) * 10000000000000000000 + 7286456850391479746) * 10000000000000000000 + 5300203343188001185) * 10000000000000000000 + 1685196071850873666) * 10000000000000000000 + 7994452182667610083) _), (@OfNat.ofNat _ (((((((((8702131678185361 * 10000000000000000000 + 979300320839670861) * 10000000000000000000 + 6448442100436427980) * 10000000000000000000 + 8098209896158299871) * 10000000000000000000 + 3230445546236687234) * 10000000000000000000 + 8412267319102819998) * 10000000000000000000 + 7889343439326900777) * 10000000000000000000 + 925505265642924242) * 10000000000000000000 + 3659448441763049846) * 10000000000000000000 + 2270644751614083072) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3647499040 * 10000000000000000000 + 3163615563747601906) * 10000000000000000000 + 2285727648349877405) * 10000000000000000000 + 9516761131166482922) * 10000000000000000000 + 8045780273972138182) * 10000000000000000000 + 1573949658395932605) * 10000000000000000000 + 7227244580708164357) * 10000000000000000000 + 8775276955193904657) * 10000000000000000000 + 39021003946190164) * 10000000000000000000 + 3800315285684235107) * 10000000000000000000 + 778042553864550908) _), (@OfNat.ofNat _ (((((((((4446806250772365106 * 10000000000000000000 + 5414626327864870087) * 10000000000000000000 + 7700596446017498248) * 10000000000000000000 + 3620146234934427813) * 10000000000000000000 + 763971291754655926) * 10000000000000000000 + 3519306235652330921) * 10000000000000000000 + 1041026430625881696) * 10000000000000000000 + 1979829155358153198) * 10000000000000000000 + 3981388533202609920) * 10000000000000000000 + 7555356271193358336) _)),
    (0x0, 0x0)]
def g46C : List ColumnInfo := [(4,0,42,0,4)]
def g46D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g46L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g46D4)
  | _ => emptyPacking
def g46I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g46 : Forest := ⟨46, 4, fun i => (g46Y[i]?).getD (0,0), g46C, [[]], g46L, g46I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46P4n0 : block g46 4 0 1 = true := by decide +kernel
theorem g46B4 : block g46 4 0 1 = true := g46P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46T : checkedTables g46 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g46 0 0 0 = true)
  · exact (rfl : block g46 1 0 0 = true)
  · exact (rfl : block g46 2 0 0 = true)
  · exact (rfl : block g46 3 0 0 = true)
  · exact g46B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g46G : graphValid g46 (boundsBefore K100) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low46 : Lower true (varsX 46) (graphGoal 46) 5 := lower_forest (g:=g46) (i:=0) (hints:=1054000) (before_sound K100 V100) g46G g46T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K46 := extendKnown K100 5 [(46,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V46 : Known true K46 := extend_ok (m:=46) V100 low46 (by decide +kernel)

def g54Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1635962870 * 10000000000000000000 + 2869188897895701401) * 10000000000000000000 + 7395440224547568721) * 10000000000000000000 + 1346169652090364635) * 10000000000000000000 + 9648282123283602082) * 10000000000000000000 + 4413958384853203287) * 10000000000000000000 + 809681490525136260) * 10000000000000000000 + 9769329235635103237) * 10000000000000000000 + 291125586011183685) * 10000000000000000000 + 3549412256692243114) * 10000000000000000000 + 9424376472260753078) _), (@OfNat.ofNat _ ((((((((((29783612 * 10000000000000000000 + 3587723338357668588) * 10000000000000000000 + 901556163301208310) * 10000000000000000000 + 8955243189433231661) * 10000000000000000000 + 1952114758898736237) * 10000000000000000000 + 9978757854481158034) * 10000000000000000000 + 1434017175660971098) * 10000000000000000000 + 1070275432840468014) * 10000000000000000000 + 7477398540266284434) * 10000000000000000000 + 2965699037487999102) * 10000000000000000000 + 7708161746691751680) _)),
    ((@OfNat.ofNat _ ((((((((((2746616562 * 10000000000000000000 + 413408883623058316) * 10000000000000000000 + 6819867532956009871) * 10000000000000000000 + 2627055470940703930) * 10000000000000000000 + 1060877326246781477) * 10000000000000000000 + 8603251233285653225) * 10000000000000000000 + 992401034551375557) * 10000000000000000000 + 4199883028635081581) * 10000000000000000000 + 4341981488440794627) * 10000000000000000000 + 7060022412611747614) * 10000000000000000000 + 9951017380034108379) _), (@OfNat.ofNat _ ((((((((((3797352175 * 10000000000000000000 + 6194000665065990026) * 10000000000000000000 + 9423911760791750660) * 10000000000000000000 + 5441424451879024559) * 10000000000000000000 + 7747514095487838638) * 10000000000000000000 + 1890359897789149271) * 10000000000000000000 + 8839259464016494112) * 10000000000000000000 + 4890954556769075371) * 10000000000000000000 + 9264486433590708774) * 10000000000000000000 + 5699164464527110103) * 10000000000000000000 + 2049895263340265472) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2986757900 * 10000000000000000000 + 7990537529185730082) * 10000000000000000000 + 749473437476753903) * 10000000000000000000 + 7228328080421858372) * 10000000000000000000 + 825762775536117563) * 10000000000000000000 + 3563098335649426184) * 10000000000000000000 + 6707583638665157026) * 10000000000000000000 + 9211894659553995818) * 10000000000000000000 + 623247629506656453) * 10000000000000000000 + 792046230107856696) * 10000000000000000000 + 875696495228347363) _), (@OfNat.ofNat _ ((((((((((454 * 10000000000000000000 + 4688200216327012478) * 10000000000000000000 + 3478144389463384272) * 10000000000000000000 + 3207232758851778303) * 10000000000000000000 + 6972822968007339541) * 10000000000000000000 + 2886106257202120384) * 10000000000000000000 + 4648121592351352686) * 10000000000000000000 + 6671198702056269432) * 10000000000000000000 + 5863866759051469908) * 10000000000000000000 + 5844794258933649115) * 10000000000000000000 + 8775812694894182400) _)),
    ((@OfNat.ofNat _ ((((((((((3737199584 * 10000000000000000000 + 4169064546569079348) * 10000000000000000000 + 9279491889104079005) * 10000000000000000000 + 1607304985050466003) * 10000000000000000000 + 2591029804565292830) * 10000000000000000000 + 5312620530536216683) * 10000000000000000000 + 3317529276520724119) * 10000000000000000000 + 1124431006175602807) * 10000000000000000000 + 5252204320337474657) * 10000000000000000000 + 3704620659783197574) * 10000000000000000000 + 5015318730210344188) _), (@OfNat.ofNat _ ((((((((((456 * 10000000000000000000 + 2371000303200739591) * 10000000000000000000 + 3387915055617922578) * 10000000000000000000 + 6504562752901840862) * 10000000000000000000 + 9329344651012196775) * 10000000000000000000 + 6239470147602295501) * 10000000000000000000 + 2167496216254910984) * 10000000000000000000 + 8704871423810703560) * 10000000000000000000 + 5560640364836090804) * 10000000000000000000 + 9591889088079190263) * 10000000000000000000 + 8582916319910297600) _)),
    (0x0, 0x0)]
def g54C : List ColumnInfo := []
def g54D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g54L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g54D3)
  | _ => emptyPacking
def g54I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g54 : Forest := ⟨54, 3, fun i => (g54Y[i]?).getD (0,0), g54C, [[]], g54L, g54I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54P3n0 : block g54 3 0 1 = true := by decide +kernel
theorem g54B3 : block g54 3 0 1 = true := g54P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54T : checkedTables g54 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g54 0 0 0 = true)
  · exact (rfl : block g54 1 0 0 = true)
  · exact (rfl : block g54 2 0 0 = true)
  · exact g54B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g54G : graphValid g54 (boundsBefore K46) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low54 : Lower true (varsX 54) (graphGoal 54) 4 := lower_forest (g:=g54) (i:=0) (hints:=1180752) (before_sound K46 V46) g54G g54T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K54 := extendKnown K46 4 [(54,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V54 : Known true K54 := extend_ok (m:=54) V46 low54 (by decide +kernel)

def g60Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1665980537 * 10000000000000000000 + 6316329978591035372) * 10000000000000000000 + 4136640962612661725) * 10000000000000000000 + 1921328728275508941) * 10000000000000000000 + 2118892804444769093) * 10000000000000000000 + 1283939272648674907) * 10000000000000000000 + 274079316039358944) * 10000000000000000000 + 6645830689499967516) * 10000000000000000000 + 6076283853644416413) * 10000000000000000000 + 5265915233879256750) * 10000000000000000000 + 789961361660032951) _), (@OfNat.ofNat _ ((((((((((29783612 * 10000000000000000000 + 3518377962015511475) * 10000000000000000000 + 6814837596985309448) * 10000000000000000000 + 9886260569012011728) * 10000000000000000000 + 595273055581448236) * 10000000000000000000 + 4661451199110480713) * 10000000000000000000 + 2609051108415466250) * 10000000000000000000 + 8461923279517513693) * 10000000000000000000 + 4995553321389143807) * 10000000000000000000 + 9163875230808036809) * 10000000000000000000 + 6308621028727258880) _)),
    ((@OfNat.ofNat _ ((((((((((2716598894 * 10000000000000000000 + 6966267802927724346) * 10000000000000000000 + 78666794890916867) * 10000000000000000000 + 2051896394755559624) * 10000000000000000000 + 8590266645085614467) * 10000000000000000000 + 1733270345490181605) * 10000000000000000000 + 1528003209037152873) * 10000000000000000000 + 7323381574770217301) * 10000000000000000000 + 8556823220807561899) * 10000000000000000000 + 5343519435424733979) * 10000000000000000000 + 8585432490634828506) _), (@OfNat.ofNat _ ((((((((((3797352175 * 10000000000000000000 + 6263346041408147139) * 10000000000000000000 + 3510630327107649522) * 10000000000000000000 + 4510407072300244492) * 10000000000000000000 + 9104355798805126639) * 10000000000000000000 + 7207666553159826592) * 10000000000000000000 + 7664225531261998959) * 10000000000000000000 + 7499306710092029693) * 10000000000000000000 + 1746331652467849400) * 10000000000000000000 + 9500988271207072396) * 10000000000000000000 + 3449435981304758272) _)),
    ((@OfNat.ofNat _ ((((((((((2986757900 * 10000000000000000000 + 7990537529185730082) * 10000000000000000000 + 749473437476753903) * 10000000000000000000 + 7228328080421858372) * 10000000000000000000 + 825762775536117563) * 10000000000000000000 + 3563098335649426184) * 10000000000000000000 + 6707583638665157026) * 10000000000000000000 + 9211894659553995818) * 10000000000000000000 + 623247629506656453) * 10000000000000000000 + 792046230107856696) * 10000000000000000000 + 875696495228347363) _), (@OfNat.ofNat _ ((((((((((454 * 10000000000000000000 + 4688200216327012478) * 10000000000000000000 + 3478144389463384272) * 10000000000000000000 + 3207232758851778303) * 10000000000000000000 + 6972822968007339541) * 10000000000000000000 + 2886106257202120384) * 10000000000000000000 + 4648121592351352686) * 10000000000000000000 + 6671198702056269432) * 10000000000000000000 + 5863866759051469908) * 10000000000000000000 + 5844794258933649115) * 10000000000000000000 + 8775812694894182400) _)),
    ((@OfNat.ofNat _ ((((((((((3737199584 * 10000000000000000000 + 4169064546569079348) * 10000000000000000000 + 9279491889104079005) * 10000000000000000000 + 1607304985050466003) * 10000000000000000000 + 2591029804565292830) * 10000000000000000000 + 5312620530536216683) * 10000000000000000000 + 3317529276520724119) * 10000000000000000000 + 1124431006175602807) * 10000000000000000000 + 5252204320337474657) * 10000000000000000000 + 3704620659783197574) * 10000000000000000000 + 5015318730210344188) _), (@OfNat.ofNat _ ((((((((((456 * 10000000000000000000 + 2371000303200739591) * 10000000000000000000 + 3387915055617922578) * 10000000000000000000 + 6504562752901840862) * 10000000000000000000 + 9329344651012196775) * 10000000000000000000 + 6239470147602295501) * 10000000000000000000 + 2167496216254910984) * 10000000000000000000 + 8704871423810703560) * 10000000000000000000 + 5560640364836090804) * 10000000000000000000 + 9591889088079190263) * 10000000000000000000 + 8582916319910297600) _)),
    (0x0, 0x0)]
def g60C : List ColumnInfo := []
def g60D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g60L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g60D3)
  | _ => emptyPacking
def g60I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g60 : Forest := ⟨60, 3, fun i => (g60Y[i]?).getD (0,0), g60C, [[]], g60L, g60I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60P3n0 : block g60 3 0 1 = true := by decide +kernel
theorem g60B3 : block g60 3 0 1 = true := g60P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60T : checkedTables g60 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g60 0 0 0 = true)
  · exact (rfl : block g60 1 0 0 = true)
  · exact (rfl : block g60 2 0 0 = true)
  · exact g60B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60G : graphValid g60 (boundsBefore K54) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low60 : Lower true (varsX 60) (graphGoal 60) 4 := lower_forest (g:=g60) (i:=0) (hints:=2249728) (before_sound K54 V54) g60G g60T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K60 := extendKnown K54 4 [(60,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V60 : Known true K60 := extend_ok (m:=60) V54 low60 (by decide +kernel)

def g78Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1665980537 * 10000000000000000000 + 6316329978591035372) * 10000000000000000000 + 4136640962612661725) * 10000000000000000000 + 1921328728275508941) * 10000000000000000000 + 2118892804444769093) * 10000000000000000000 + 1283939272648674907) * 10000000000000000000 + 274079316039358944) * 10000000000000000000 + 6645830689499967516) * 10000000000000000000 + 6076283853644416413) * 10000000000000000000 + 5265915233879256750) * 10000000000000000000 + 789961361660032951) _), (@OfNat.ofNat _ ((((((((((29783612 * 10000000000000000000 + 3518377962015511475) * 10000000000000000000 + 6814837596985309448) * 10000000000000000000 + 9886260569012011728) * 10000000000000000000 + 595273055581448236) * 10000000000000000000 + 4661451199110480713) * 10000000000000000000 + 2609051108415466250) * 10000000000000000000 + 8461923279517513693) * 10000000000000000000 + 4995553321389143807) * 10000000000000000000 + 9163875230808036809) * 10000000000000000000 + 6308621028727258880) _)),
    ((@OfNat.ofNat _ ((((((((((2716598894 * 10000000000000000000 + 6966267802927724346) * 10000000000000000000 + 78666794890916867) * 10000000000000000000 + 2051896394755559624) * 10000000000000000000 + 8590266645085614467) * 10000000000000000000 + 1733270345490181605) * 10000000000000000000 + 1528003209037152873) * 10000000000000000000 + 7323381574770217301) * 10000000000000000000 + 8556823220807561899) * 10000000000000000000 + 5343519435424733979) * 10000000000000000000 + 8585432490634828506) _), (@OfNat.ofNat _ ((((((((((3797352175 * 10000000000000000000 + 6263346041408147139) * 10000000000000000000 + 3510630327107649522) * 10000000000000000000 + 4510407072300244492) * 10000000000000000000 + 9104355798805126639) * 10000000000000000000 + 7207666553159826592) * 10000000000000000000 + 7664225531261998959) * 10000000000000000000 + 7499306710092029693) * 10000000000000000000 + 1746331652467849400) * 10000000000000000000 + 9500988271207072396) * 10000000000000000000 + 3449435981304758272) _)),
    ((@OfNat.ofNat _ ((((((((((2986757900 * 10000000000000000000 + 7990537529185730082) * 10000000000000000000 + 749473437476753903) * 10000000000000000000 + 7228328080421858372) * 10000000000000000000 + 825762775536117563) * 10000000000000000000 + 3563098335649426184) * 10000000000000000000 + 6707583638665157026) * 10000000000000000000 + 9211894659553995818) * 10000000000000000000 + 623247629506656453) * 10000000000000000000 + 792046230107856696) * 10000000000000000000 + 875696495228347363) _), (@OfNat.ofNat _ ((((((((((454 * 10000000000000000000 + 4688200216327012478) * 10000000000000000000 + 3478144389463384272) * 10000000000000000000 + 3207232758851778303) * 10000000000000000000 + 6972822968007339541) * 10000000000000000000 + 2886106257202120384) * 10000000000000000000 + 4648121592351352686) * 10000000000000000000 + 6671198702056269432) * 10000000000000000000 + 5863866759051469908) * 10000000000000000000 + 5844794258933649115) * 10000000000000000000 + 8775812694894182400) _)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3737199584 * 10000000000000000000 + 4169064546569079348) * 10000000000000000000 + 9279491889104079005) * 10000000000000000000 + 1607304985050466003) * 10000000000000000000 + 2591029804565292830) * 10000000000000000000 + 5312620530536216683) * 10000000000000000000 + 3317529276520724119) * 10000000000000000000 + 1124431006175602807) * 10000000000000000000 + 5252204320337474657) * 10000000000000000000 + 3704620659783197574) * 10000000000000000000 + 5015318730210344188) _), (@OfNat.ofNat _ ((((((((((456 * 10000000000000000000 + 2371000303200739591) * 10000000000000000000 + 3387915055617922578) * 10000000000000000000 + 6504562752901840862) * 10000000000000000000 + 9329344651012196775) * 10000000000000000000 + 6239470147602295501) * 10000000000000000000 + 2167496216254910984) * 10000000000000000000 + 8704871423810703560) * 10000000000000000000 + 5560640364836090804) * 10000000000000000000 + 9591889088079190263) * 10000000000000000000 + 8582916319910297600) _))]
def g78C : List ColumnInfo := []
def g78D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g78L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g78D3)
  | _ => emptyPacking
def g78I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g78 : Forest := ⟨78, 3, fun i => (g78Y[i]?).getD (0,0), g78C, [[]], g78L, g78I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78P3n0 : block g78 3 0 1 = true := by decide +kernel
theorem g78B3 : block g78 3 0 1 = true := g78P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78T : checkedTables g78 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g78 0 0 0 = true)
  · exact (rfl : block g78 1 0 0 = true)
  · exact (rfl : block g78 2 0 0 = true)
  · exact g78B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g78G : graphValid g78 (boundsBefore K60) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low78 : Lower true (varsX 78) (graphGoal 78) 4 := lower_forest (g:=g78) (i:=0) (hints:=16782896) (before_sound K60 V60) g78G g78T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K78 := extendKnown K60 4 [(78,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V78 : Known true K78 := extend_ok (m:=78) V60 low78 (by decide +kernel)

def g86Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1355641327 * 10000000000000000000 + 990994696177240133) * 10000000000000000000 + 5264305347743999610) * 10000000000000000000 + 8362492330063928971) * 10000000000000000000 + 3092990204494778256) * 10000000000000000000 + 6129127080430521153) * 10000000000000000000 + 2562897883179009751) * 10000000000000000000 + 797382194846194543) * 10000000000000000000 + 9788629982986161026) * 10000000000000000000 + 1864182888519192103) * 10000000000000000000 + 4519149285933231446) _), (@OfNat.ofNat _ ((((((((((3767568335 * 10000000000000000000 + 1463999089425662967) * 10000000000000000000 + 3112619575632285212) * 10000000000000000000 + 1150779020487368130) * 10000000000000000000 + 4752300898593009474) * 10000000000000000000 + 2962458307119970945) * 10000000000000000000 + 4370429235171578195) * 10000000000000000000 + 5814292062852821389) * 10000000000000000000 + 6848353664115785277) * 10000000000000000000 + 9186870398887142598) * 10000000000000000000 + 3008293675136712192) _)),
    ((@OfNat.ofNat _ ((((((((((1662720301 * 10000000000000000000 + 7458568080394184031) * 10000000000000000000 + 1760639708282695655) * 10000000000000000000 + 2798195012564597964) * 10000000000000000000 + 8103004560209065044) * 10000000000000000000 + 224675203621965171) * 10000000000000000000 + 3972173094285857263) * 10000000000000000000 + 7552590316330691650) * 10000000000000000000 + 6260087603441589766) * 10000000000000000000 + 9247782327355031198) * 10000000000000000000 + 7089785312028604315) _), (@OfNat.ofNat _ ((((((((((3827135787 * 10000000000000000000 + 9712376539875107038) * 10000000000000000000 + 9016395779277043735) * 10000000000000000000 + 1323618495132050916) * 10000000000000000000 + 5155022779884394784) * 10000000000000000000 + 284539245024296489) * 10000000000000000000 + 2880517699677827731) * 10000000000000000000 + 985403026234616595) * 10000000000000000000 + 5695714951149616939) * 10000000000000000000 + 5626715751667232746) * 10000000000000000000 + 9629305812873379840) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2149552822 * 10000000000000000000 + 5273013689518607283) * 10000000000000000000 + 5474340523770872311) * 10000000000000000000 + 1049918777504682954) * 10000000000000000000 + 5070100490000007511) * 10000000000000000000 + 8668836862340108126) * 10000000000000000000 + 9864926477747932588) * 10000000000000000000 + 7286456850391479746) * 10000000000000000000 + 5300203343188001185) * 10000000000000000000 + 1685196071850873666) * 10000000000000000000 + 7994452182667610083) _), (@OfNat.ofNat _ (((((((((8702131678185361 * 10000000000000000000 + 979300320839670861) * 10000000000000000000 + 6448442100436427980) * 10000000000000000000 + 8098209896158299871) * 10000000000000000000 + 3230445546236687234) * 10000000000000000000 + 8412267319102819998) * 10000000000000000000 + 7889343439326900777) * 10000000000000000000 + 925505265642924242) * 10000000000000000000 + 3659448441763049846) * 10000000000000000000 + 2270644751614083072) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3647499040 * 10000000000000000000 + 3163615563747601906) * 10000000000000000000 + 2285727648349877405) * 10000000000000000000 + 9516761131166482922) * 10000000000000000000 + 8045780273972138182) * 10000000000000000000 + 1573949658395932605) * 10000000000000000000 + 7227244580708164357) * 10000000000000000000 + 8775276955193904657) * 10000000000000000000 + 39021003946190164) * 10000000000000000000 + 3800315285684235107) * 10000000000000000000 + 778042553864550908) _), (@OfNat.ofNat _ (((((((((4446806250772365106 * 10000000000000000000 + 5414626327864870087) * 10000000000000000000 + 7700596446017498248) * 10000000000000000000 + 3620146234934427813) * 10000000000000000000 + 763971291754655926) * 10000000000000000000 + 3519306235652330921) * 10000000000000000000 + 1041026430625881696) * 10000000000000000000 + 1979829155358153198) * 10000000000000000000 + 3981388533202609920) * 10000000000000000000 + 7555356271193358336) _))]
def g86C : List ColumnInfo := [(2,0,84,0,4)]
def g86D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g86L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g86D4)
  | _ => emptyPacking
def g86I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g86 : Forest := ⟨86, 4, fun i => (g86Y[i]?).getD (0,0), g86C, [[]], g86L, g86I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86P4n0 : block g86 4 0 1 = true := by decide +kernel
theorem g86B4 : block g86 4 0 1 = true := g86P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86T : checkedTables g86 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g86 0 0 0 = true)
  · exact (rfl : block g86 1 0 0 = true)
  · exact (rfl : block g86 2 0 0 = true)
  · exact (rfl : block g86 3 0 0 = true)
  · exact g86B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g86G : graphValid g86 (boundsBefore K78) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low86 : Lower true (varsX 86) (graphGoal 86) 5 := lower_forest (g:=g86) (i:=0) (hints:=16909408) (before_sound K78 V78) g86G g86T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K86 := extendKnown K78 5 [(86,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V86 : Known true K86 := extend_ok (m:=86) V78 low86 (by decide +kernel)

def g90Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1425839198 * 10000000000000000000 + 8739201333028363607) * 10000000000000000000 + 207035058091917692) * 10000000000000000000 + 7320056118794354499) * 10000000000000000000 + 2354007355155433007) * 10000000000000000000 + 6324092170284901947) * 10000000000000000000 + 4558896711925577475) * 10000000000000000000 + 1633819058581053279) * 10000000000000000000 + 9795017712578554588) * 10000000000000000000 + 1533891416383147668) * 10000000000000000000 + 9865282246465793967) _), (@OfNat.ofNat _ ((((((((((29783612 * 10000000000000000000 + 3518647784265377962) * 10000000000000000000 + 2486256561133419712) * 10000000000000000000 + 1994759570602090632) * 10000000000000000000 + 5234799340895564271) * 10000000000000000000 + 180035079681762492) * 10000000000000000000 + 9976152645694940184) * 10000000000000000000 + 8069392911461748211) * 10000000000000000000 + 1985038040182077018) * 10000000000000000000 + 562640261794111492) * 10000000000000000000 + 153635721157082880) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2266333884 * 10000000000000000000 + 5259151592497714785) * 10000000000000000000 + 8960655723914521806) * 10000000000000000000 + 3424510251978395046) * 10000000000000000000 + 1531106427668109306) * 10000000000000000000 + 8683557028558107305) * 10000000000000000000 + 9562035826323812618) * 10000000000000000000 + 4175859766797253108) * 10000000000000000000 + 1779449206309070976) * 10000000000000000000 + 9595974777619529452) * 10000000000000000000 + 8101659149645630411) _), (@OfNat.ofNat _ ((((((((((3797352630 * 10000000000000000000 + 881928942890195889) * 10000000000000000000 + 4166547625603902236) * 10000000000000000000 + 2170679785598840987) * 10000000000000000000 + 2083638023002127901) * 10000000000000000000 + 5175383577317468019) * 10000000000000000000 + 5160537546246965226) * 10000000000000000000 + 4977370139571743741) * 10000000000000000000 + 5770323495662634232) * 10000000000000000000 + 1506772005957146696) * 10000000000000000000 + 519163738805174272) _)),
    ((@OfNat.ofNat _ ((((((((((3437022910 * 10000000000000000000 + 9697653739615739642) * 10000000000000000000 + 1867484508453148964) * 10000000000000000000 + 5855714223199022950) * 10000000000000000000 + 7884922992953622723) * 10000000000000000000 + 6612811652581500483) * 10000000000000000000 + 8673551021378497282) * 10000000000000000000 + 2359416467526960011) * 10000000000000000000 + 7400621644005147375) * 10000000000000000000 + 6539590887913061223) * 10000000000000000000 + 1359469836217545458) _), (@OfNat.ofNat _ (((((((((69617314844963728 * 10000000000000000000 + 2822227090967131558) * 10000000000000000000 + 5546960045553181809) * 10000000000000000000 + 3993540743810338279) * 10000000000000000000 + 4918389233044478957) * 10000000000000000000 + 7151809577366386419) * 10000000000000000000 + 9193135272576555384) * 10000000000000000000 + 1839874915856685077) * 10000000000000000000 + 3839010524183574816) * 10000000000000000000 + 1706084937393766400) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3737199584 * 10000000000000000000 + 4169064546569079348) * 10000000000000000000 + 9279491889104079005) * 10000000000000000000 + 1607304985050466003) * 10000000000000000000 + 2591029804565292830) * 10000000000000000000 + 5312620530536216683) * 10000000000000000000 + 3317529276520724119) * 10000000000000000000 + 1124431006175602807) * 10000000000000000000 + 5252204320337474657) * 10000000000000000000 + 3704620659783197574) * 10000000000000000000 + 5015318730210344188) _), (@OfNat.ofNat _ ((((((((((456 * 10000000000000000000 + 2371000303200739591) * 10000000000000000000 + 3387915055617922578) * 10000000000000000000 + 6504562752901840862) * 10000000000000000000 + 9329344651012196775) * 10000000000000000000 + 6239470147602295501) * 10000000000000000000 + 2167496216254910984) * 10000000000000000000 + 8704871423810703560) * 10000000000000000000 + 5560640364836090804) * 10000000000000000000 + 9591889088079190263) * 10000000000000000000 + 8582916319910297600) _))]
def g90C : List ColumnInfo := []
def g90D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g90L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g90D3)
  | _ => emptyPacking
def g90I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g90 : Forest := ⟨90, 3, fun i => (g90Y[i]?).getD (0,0), g90C, [[]], g90L, g90I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g90P3n0 : block g90 3 0 1 = true := by decide +kernel
theorem g90B3 : block g90 3 0 1 = true := g90P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g90T : checkedTables g90 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g90 0 0 0 = true)
  · exact (rfl : block g90 1 0 0 = true)
  · exact (rfl : block g90 2 0 0 = true)
  · exact g90B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g90G : graphValid g90 (boundsBefore K86) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low90 : Lower true (varsX 90) (graphGoal 90) 4 := lower_forest (g:=g90) (i:=0) (hints:=17174576) (before_sound K86 V86) g90G g90T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K90 := extendKnown K86 4 [(90,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V90 : Known true K90 := extend_ok (m:=90) V86 low90 (by decide +kernel)

def g102Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2712373533 * 10000000000000000000 + 8973708354618703728) * 10000000000000000000 + 4349700122084100256) * 10000000000000000000 + 6633692184618061306) * 10000000000000000000 + 2318743733954423802) * 10000000000000000000 + 9124006173601082960) * 10000000000000000000 + 7028615831838669915) * 10000000000000000000 + 3246923892114752535) * 10000000000000000000 + 2287944637680303333) * 10000000000000000000 + 6920082066201928541) * 10000000000000000000 + 4815496787728185005) _), (@OfNat.ofNat _ ((((((((((455 * 10000000000000000000 + 7989456039881759998) * 10000000000000000000 + 3286684675519906534) * 10000000000000000000 + 6942663089297460016) * 10000000000000000000 + 733686495624854746) * 10000000000000000000 + 7049937031706430805) * 10000000000000000000 + 8659379456428621189) * 10000000000000000000 + 9700610202524137102) * 10000000000000000000 + 511861878219553556) * 10000000000000000000 + 6533986683148229495) * 10000000000000000000 + 1086250667900140544) _)),
    ((@OfNat.ofNat _ ((((((((((3254848240 * 10000000000000000000 + 6768450025542444474) * 10000000000000000000 + 1219640146500920307) * 10000000000000000000 + 9960430621541673567) * 10000000000000000000 + 4782492480745308563) * 10000000000000000000 + 4948807408321299552) * 10000000000000000000 + 8434338998206403898) * 10000000000000000000 + 3896308670537703042) * 10000000000000000000 + 2745533565216364000) * 10000000000000000000 + 4304098479442314249) * 10000000000000000000 + 7778596145273822006) _), (@OfNat.ofNat _ ((((((((((456 * 10000000000000000000 + 2436266539758067642) * 10000000000000000000 + 3817902009509739293) * 10000000000000000000 + 1707465621052735309) * 10000000000000000000 + 7298603102879280722) * 10000000000000000000 + 4853886656372464562) * 10000000000000000000 + 7711541143347108320) * 10000000000000000000 + 1258238993006078048) * 10000000000000000000 + 9300499846343419141) * 10000000000000000000 + 4301546212278527640) * 10000000000000000000 + 8561439647281971200) _)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3801064152 * 10000000000000000000 + 3306603707989797224) * 10000000000000000000 + 9516269412465442566) * 10000000000000000000 + 5792870702857862465) * 10000000000000000000 + 90818805100268391) * 10000000000000000000 + 3917227961901655569) * 10000000000000000000 + 7573894738135294667) * 10000000000000000000 + 5446723688811846311) * 10000000000000000000 + 4378692071563018189) * 10000000000000000000 + 83866730015392273) * 10000000000000000000 + 3037992739768049607) _), (@OfNat.ofNat _ ((((((((((466737 * 10000000000000000000 + 6751827505712718222) * 10000000000000000000 + 5639431730423794220) * 10000000000000000000 + 3012166888773639156) * 10000000000000000000 + 3882972882677719864) * 10000000000000000000 + 2330784968208196460) * 10000000000000000000 + 8055576513499955009) * 10000000000000000000 + 301668614967118277) * 10000000000000000000 + 9278953053070311848) * 10000000000000000000 + 642069352360389793) * 10000000000000000000 + 5336721549600227328) _)),
    ((@OfNat.ofNat _ ((((((((((475133019 * 10000000000000000000 + 413325463498724653) * 10000000000000000000 + 1189533676558180320) * 10000000000000000000 + 8224108837857232808) * 10000000000000000000 + 1261352350637533548) * 10000000000000000000 + 9239653495237706946) * 10000000000000000000 + 2196736842266911833) * 10000000000000000000 + 4430840461101480788) * 10000000000000000000 + 9297336508945377273) * 10000000000000000000 + 6260483341251924034) * 10000000000000000000 + 1629749092471006200) _), (@OfNat.ofNat _ ((((((((((477939379 * 10000000000000000000 + 3871365849823459905) * 10000000000000000000 + 4778091953965281588) * 10000000000000000000 + 4458894104206496141) * 10000000000000000000 + 6164231861985140974) * 10000000000000000000 + 6723807445193175864) * 10000000000000000000 + 8910349823953929246) * 10000000000000000000 + 8908661726329116598) * 10000000000000000000 + 1647926343999332417) * 10000000000000000000 + 7479016817039148578) * 10000000000000000000 + 4802866790632783872) _))]
def g102C : List ColumnInfo := [(2,0,100,0,4)]
def g102D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g102L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g102D4)
  | _ => emptyPacking
def g102I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g102 : Forest := ⟨102, 4, fun i => (g102Y[i]?).getD (0,0), g102C, [[]], g102L, g102I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102P4n0 : block g102 4 0 1 = true := by decide +kernel
theorem g102B4 : block g102 4 0 1 = true := g102P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102T : checkedTables g102 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g102 0 0 0 = true)
  · exact (rfl : block g102 1 0 0 = true)
  · exact (rfl : block g102 2 0 0 = true)
  · exact (rfl : block g102 3 0 0 = true)
  · exact g102B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102G : graphValid g102 (boundsBefore K90) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low102 : Lower true (varsX 102) (graphGoal 102) 5 := lower_forest (g:=g102) (i:=0) (hints:=17827152) (before_sound K90 V90) g102G g102T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K102 := extendKnown K90 5 [(102,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V102 : Known true K102 := extend_ok (m:=102) V90 low102 (by decide +kernel)

def g106Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1762107495 * 10000000000000000000 + 8147057427621254422) * 10000000000000000000 + 1970632768967739615) * 10000000000000000000 + 185474508903595689) * 10000000000000000000 + 9796039032679356705) * 10000000000000000000 + 644699183125669068) * 10000000000000000000 + 2635142147304846248) * 10000000000000000000 + 4385242969911790957) * 10000000000000000000 + 3693271619789548786) * 10000000000000000000 + 4399115383698080473) * 10000000000000000000 + 1555998602786172603) _), (@OfNat.ofNat _ (((((((((4346833333212421 * 10000000000000000000 + 9394458667970664548) * 10000000000000000000 + 1510034020070142009) * 10000000000000000000 + 847082029919114785) * 10000000000000000000 + 9000785874510914989) * 10000000000000000000 + 96825182489656390) * 10000000000000000000 + 1565549979267333275) * 10000000000000000000 + 6078972275628664580) * 10000000000000000000 + 2392734662296315051) * 10000000000000000000 + 9508773400761859072) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2772232811 * 10000000000000000000 + 8868300538996495810) * 10000000000000000000 + 7176727986847335572) * 10000000000000000000 + 6724918494899287486) * 10000000000000000000 + 7831984974979624879) * 10000000000000000000 + 9421915275363313757) * 10000000000000000000 + 769937008817178492) * 10000000000000000000 + 7663407729733836729) * 10000000000000000000 + 1097057898649799683) * 10000000000000000000 + 1252111463525005585) * 10000000000000000000 + 1556252578905634605) _), (@OfNat.ofNat _ ((((((((((477939379 * 10000000000000000000 + 8322523183032979971) * 10000000000000000000 + 4703767955925778895) * 10000000000000000000 + 733730656031913444) * 10000000000000000000 + 3576230499158681736) * 10000000000000000000 + 3528542944370124610) * 10000000000000000000 + 8059336693362072767) * 10000000000000000000 + 2031840496078390820) * 10000000000000000000 + 6515536587751862582) * 10000000000000000000 + 7639311008465761776) * 10000000000000000000 + 1786829170776473600) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3325931133 * 10000000000000000000 + 2893278244491072571) * 10000000000000000000 + 8326735735907262245) * 10000000000000000000 + 7568761865000629656) * 10000000000000000000 + 8829466454462734842) * 10000000000000000000 + 4677574466663948623) * 10000000000000000000 + 5377157895868382834) * 10000000000000000000 + 1015883227710365522) * 10000000000000000000 + 5081355562617640915) * 10000000000000000000 + 3823383388763468239) * 10000000000000000000 + 1408243647297043406) _), (@OfNat.ofNat _ ((((((((((455 * 10000000000000000000 + 7985109206548547576) * 10000000000000000000 + 3892226007549241986) * 10000000000000000000 + 5432629069227318006) * 10000000000000000000 + 9886604465705739960) * 10000000000000000000 + 8049151157195515816) * 10000000000000000000 + 8562554273938964799) * 10000000000000000000 + 8135060223256803826) * 10000000000000000000 + 4432889602590888976) * 10000000000000000000 + 4141252020851914443) * 10000000000000000000 + 1577477267138281472) _)),
    ((@OfNat.ofNat _ ((((((((((471391814 * 10000000000000000000 + 1669913451975112647) * 10000000000000000000 + 9762844435010478113) * 10000000000000000000 + 5718407193464656171) * 10000000000000000000 + 8416774773073458481) * 10000000000000000000 + 6096034176377567521) * 10000000000000000000 + 4462904268705755047) * 10000000000000000000 + 3529810221250288026) * 10000000000000000000 + 8121766930134783751) * 10000000000000000000 + 7864731503919231718) * 10000000000000000000 + 9333451855522415600) _), (@OfNat.ofNat _ ((((((((((478406117 * 10000000000000000000 + 623193355536178128) * 10000000000000000000 + 417523684389075808) * 10000000000000000000 + 7471060992980135298) * 10000000000000000000 + 47204744662860838) * 10000000000000000000 + 9054592413401372325) * 10000000000000000000 + 6965926337453884255) * 10000000000000000000 + 9210330341296234876) * 10000000000000000000 + 926879397069644265) * 10000000000000000000 + 8121086169399538372) * 10000000000000000000 + 139588340233011200) _))]
def g106C : List ColumnInfo := [(8,0,98,0,4)]
def g106D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g106L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g106D4)
  | _ => emptyPacking
def g106I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g106 : Forest := ⟨106, 4, fun i => (g106Y[i]?).getD (0,0), g106C, [[]], g106L, g106I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106P4n0 : block g106 4 0 1 = true := by decide +kernel
theorem g106B4 : block g106 4 0 1 = true := g106P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106T : checkedTables g106 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g106 0 0 0 = true)
  · exact (rfl : block g106 1 0 0 = true)
  · exact (rfl : block g106 2 0 0 = true)
  · exact (rfl : block g106 3 0 0 = true)
  · exact g106B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g106G : graphValid g106 (boundsBefore K102) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low106 : Lower true (varsX 106) (graphGoal 106) 5 := lower_forest (g:=g106) (i:=0) (hints:=17829936) (before_sound K102 V102) g106G g106T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K106 := extendKnown K102 5 [(106,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V106 : Known true K106 := extend_ok (m:=106) V102 low106 (by decide +kernel)

def g108Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1775066268 * 10000000000000000000 + 800363220961358627) * 10000000000000000000 + 8771493742626121037) * 10000000000000000000 + 3933208189089232962) * 10000000000000000000 + 4326180544006974844) * 10000000000000000000 + 2942558663326152007) * 10000000000000000000 + 3024346952007874646) * 10000000000000000000 + 4414251824190873518) * 10000000000000000000 + 9115498927998453940) * 10000000000000000000 + 3656416268392533306) * 10000000000000000000 + 7298554589868374877) _), (@OfNat.ofNat _ ((((((((((3767568335 * 10000000000000000000 + 1455313920967123191) * 10000000000000000000 + 7125481633585674137) * 10000000000000000000 + 7249020043053740204) * 10000000000000000000 + 2088980300477903169) * 10000000000000000000 + 9738309925690762633) * 10000000000000000000 + 808868090180069736) * 10000000000000000000 + 7511477558105505214) * 10000000000000000000 + 4969486810296726384) * 10000000000000000000 + 9530656749408231250) * 10000000000000000000 + 7993537119919537664) _)),
    ((@OfNat.ofNat _ ((((((((((1363131058 * 10000000000000000000 + 1880447705548385106) * 10000000000000000000 + 6398362283366894636) * 10000000000000000000 + 3104826541832237971) * 10000000000000000000 + 1507868603414638909) * 10000000000000000000 + 9643652644410800275) * 10000000000000000000 + 6499709473693810909) * 10000000000000000000 + 9254826295370206668) * 10000000000000000000 + 5312324071289951971) * 10000000000000000000 + 824758484588358910) * 10000000000000000000 + 6533067237789216150) _), (@OfNat.ofNat _ ((((((((((3827135788 * 10000000000000000000 + 4159182790647472145) * 10000000000000000000 + 4431022107141913822) * 10000000000000000000 + 9024214941149549164) * 10000000000000000000 + 8775169014818822597) * 10000000000000000000 + 1048510536778952415) * 10000000000000000000 + 6399823935330158652) * 10000000000000000000 + 2026429456860498291) * 10000000000000000000 + 7675544106507770137) * 10000000000000000000 + 9608104284869842667) * 10000000000000000000 + 7184662084066738176) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2389224217 * 10000000000000000000 + 3735509989395246423) * 10000000000000000000 + 1764162463703513126) * 10000000000000000000 + 2804613554090570949) * 10000000000000000000 + 4346209255435548419) * 10000000000000000000 + 1133654909709040043) * 10000000000000000000 + 5842897374221569671) * 10000000000000000000 + 7924668067159867732) * 10000000000000000000 + 2058414168909311421) * 10000000000000000000 + 8423615146064211497) * 10000000000000000000 + 2439826642059120615) _), (@OfNat.ofNat _ (((((((((16963219645585 * 10000000000000000000 + 4992162378793059787) * 10000000000000000000 + 2546683123002800054) * 10000000000000000000 + 5434889298043193567) * 10000000000000000000 + 6297164807478922) * 10000000000000000000 + 4850706174111311539) * 10000000000000000000 + 9586528934579584601) * 10000000000000000000 + 9046638411823865349) * 10000000000000000000 + 4003234792284138498) * 10000000000000000000 + 7255888196396908544) _)),
    ((@OfNat.ofNat _ ((((((((((3407827645 * 10000000000000000000 + 4701119263870962766) * 10000000000000000000 + 5995905708417236590) * 10000000000000000000 + 7762066354580594927) * 10000000000000000000 + 8769671508536597274) * 10000000000000000000 + 9109131611027000689) * 10000000000000000000 + 1249273684234527274) * 10000000000000000000 + 8137065738425516671) * 10000000000000000000 + 3280810178224879927) * 10000000000000000000 + 7061896211470897276) * 10000000000000000000 + 6332668094473040376) _), (@OfNat.ofNat _ (((((((((4455491419230904882 * 10000000000000000000 + 1401764269911481162) * 10000000000000000000 + 1602355423451126174) * 10000000000000000000 + 6283466833049534117) * 10000000000000000000 + 3988119673183864238) * 10000000000000000000 + 7080867380643839379) * 10000000000000000000 + 9343840935373197871) * 10000000000000000000 + 3858696009177212091) * 10000000000000000000 + 3637602182681521268) * 10000000000000000000 + 2570112826410532864) _))]
def g108C : List ColumnInfo := [(8,0,100,0,4)]
def g108D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g108L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g108D4)
  | _ => emptyPacking
def g108I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g108 : Forest := ⟨108, 4, fun i => (g108Y[i]?).getD (0,0), g108C, [[]], g108L, g108I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108P4n0 : block g108 4 0 1 = true := by decide +kernel
theorem g108B4 : block g108 4 0 1 = true := g108P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108T : checkedTables g108 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g108 0 0 0 = true)
  · exact (rfl : block g108 1 0 0 = true)
  · exact (rfl : block g108 2 0 0 = true)
  · exact (rfl : block g108 3 0 0 = true)
  · exact g108B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g108G : graphValid g108 (boundsBefore K106) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low108 : Lower true (varsX 108) (graphGoal 108) 5 := lower_forest (g:=g108) (i:=0) (hints:=35673344) (before_sound K106 V106) g108G g108T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K108 := extendKnown K106 5 [(108,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V108 : Known true K108 := extend_ok (m:=108) V106 low108 (by decide +kernel)

def g114Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1415559175 * 10000000000000000000 + 8106618771146399918) * 10000000000000000000 + 4336760832727159814) * 10000000000000000000 + 6301166024210400970) * 10000000000000000000 + 412017395853663483) * 10000000000000000000 + 4245331592272754132) * 10000000000000000000 + 4057390607297419021) * 10000000000000000000 + 8456934999038291540) * 10000000000000000000 + 3978182689416488585) * 10000000000000000000 + 3548787657072526561) * 10000000000000000000 + 630492900781109079) _), (@OfNat.ofNat _ ((((((((((3767568335 * 10000000000000000000 + 1455313920967123191) * 10000000000000000000 + 7125481633585674137) * 10000000000000000000 + 7249020043053740204) * 10000000000000000000 + 2088980300477903169) * 10000000000000000000 + 9738309925690762633) * 10000000000000000000 + 808868090180069736) * 10000000000000000000 + 7511477558105505214) * 10000000000000000000 + 4969486810296726384) * 10000000000000000000 + 9530656749408231250) * 10000000000000000000 + 7993537119919537664) _)),
    (0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1602802453 * 10000000000000000000 + 342944005425024246) * 10000000000000000000 + 2688184223299535451) * 10000000000000000000 + 4859521318418125966) * 10000000000000000000 + 783977368850179817) * 10000000000000000000 + 2108470691779732192) * 10000000000000000000 + 2477680370167447992) * 10000000000000000000 + 9893037512138594654) * 10000000000000000000 + 2070534897011262207) * 10000000000000000000 + 7563177558801696741) * 10000000000000000000 + 978441697180726682) _), (@OfNat.ofNat _ ((((((((((3827135787 * 10000000000000000000 + 9721061708333646814) * 10000000000000000000 + 5003533721323654809) * 10000000000000000000 + 5225377472565678842) * 10000000000000000000 + 7818343377999501088) * 10000000000000000000 + 3508687626453504801) * 10000000000000000000 + 6442078844669336189) * 10000000000000000000 + 9288217530981932770) * 10000000000000000000 + 7574581804968675832) * 10000000000000000000 + 5282929401146144094) * 10000000000000000000 + 4644062368090554368) _)),
    ((@OfNat.ofNat _ ((((((((((2149552822 * 10000000000000000000 + 5273013689518607283) * 10000000000000000000 + 5474340523770872311) * 10000000000000000000 + 1049918777504682954) * 10000000000000000000 + 5070100490000007511) * 10000000000000000000 + 8668836862340108126) * 10000000000000000000 + 9864926477747932588) * 10000000000000000000 + 7286456850391479746) * 10000000000000000000 + 5300203343188001185) * 10000000000000000000 + 1685196071850873666) * 10000000000000000000 + 7994452182667610083) _), (@OfNat.ofNat _ (((((((((8702131678185361 * 10000000000000000000 + 979300320839670861) * 10000000000000000000 + 6448442100436427980) * 10000000000000000000 + 8098209896158299871) * 10000000000000000000 + 3230445546236687234) * 10000000000000000000 + 8412267319102819998) * 10000000000000000000 + 7889343439326900777) * 10000000000000000000 + 925505265642924242) * 10000000000000000000 + 3659448441763049846) * 10000000000000000000 + 2270644751614083072) _)),
    ((@OfNat.ofNat _ ((((((((((3647499040 * 10000000000000000000 + 3163615563747601906) * 10000000000000000000 + 2285727648349877405) * 10000000000000000000 + 9516761131166482922) * 10000000000000000000 + 8045780273972138182) * 10000000000000000000 + 1573949658395932605) * 10000000000000000000 + 7227244580708164357) * 10000000000000000000 + 8775276955193904657) * 10000000000000000000 + 39021003946190164) * 10000000000000000000 + 3800315285684235107) * 10000000000000000000 + 778042553864550908) _), (@OfNat.ofNat _ (((((((((4446806250772365106 * 10000000000000000000 + 5414626327864870087) * 10000000000000000000 + 7700596446017498248) * 10000000000000000000 + 3620146234934427813) * 10000000000000000000 + 763971291754655926) * 10000000000000000000 + 3519306235652330921) * 10000000000000000000 + 1041026430625881696) * 10000000000000000000 + 1979829155358153198) * 10000000000000000000 + 3981388533202609920) * 10000000000000000000 + 7555356271193358336) _))]
def g114C : List ColumnInfo := [(16,0,98,0,4)]
def g114D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g114L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g114D4)
  | _ => emptyPacking
def g114I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g114 : Forest := ⟨114, 4, fun i => (g114Y[i]?).getD (0,0), g114C, [[]], g114L, g114I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114P4n0 : block g114 4 0 1 = true := by decide +kernel
theorem g114B4 : block g114 4 0 1 = true := g114P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114T : checkedTables g114 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g114 0 0 0 = true)
  · exact (rfl : block g114 1 0 0 = true)
  · exact (rfl : block g114 2 0 0 = true)
  · exact (rfl : block g114 3 0 0 = true)
  · exact g114B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g114G : graphValid g114 (boundsBefore K108) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low114 : Lower true (varsX 114) (graphGoal 114) 5 := lower_forest (g:=g114) (i:=0) (hints:=18219088) (before_sound K108 V108) g114G g114T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K114 := extendKnown K108 5 [(114,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V114 : Known true K114 := extend_ok (m:=114) V108 low114 (by decide +kernel)

def g116Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3670121981 * 10000000000000000000 + 7287183304663377044) * 10000000000000000000 + 9582145958295865312) * 10000000000000000000 + 8093313149117680195) * 10000000000000000000 + 530603590357641035) * 10000000000000000000 + 3890551801796775702) * 10000000000000000000 + 6889754663494807154) * 10000000000000000000 + 3910665294020099637) * 10000000000000000000 + 3233756813192244924) * 10000000000000000000 + 6232552423371161240) * 10000000000000000000 + 2667589446567378607) _), (@OfNat.ofNat _ (((((((((4346833333212421 * 10000000000000000000 + 9394458667970664548) * 10000000000000000000 + 1510034020070142009) * 10000000000000000000 + 847082029919114785) * 10000000000000000000 + 9000785874510914989) * 10000000000000000000 + 96825182489656390) * 10000000000000000000 + 1565549979267333275) * 10000000000000000000 + 6078972275628664580) * 10000000000000000000 + 2392734662296315051) * 10000000000000000000 + 9508773400761859072) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2775974016 * 10000000000000000000 + 7611712550520107815) * 10000000000000000000 + 8603417228395037779) * 10000000000000000000 + 9230620139291864123) * 10000000000000000000 + 676562552543699947) * 10000000000000000000 + 2565534594223453181) * 10000000000000000000 + 8503769582378335278) * 10000000000000000000 + 8564437969585029491) * 10000000000000000000 + 2272627477460393204) * 10000000000000000000 + 9647863300857697900) * 10000000000000000000 + 3852549815854225205) _), (@OfNat.ofNat _ ((((((((((466738 * 10000000000000000000 + 1202984838922238288) * 10000000000000000000 + 5565107732384291526) * 10000000000000000000 + 9287003440599056459) * 10000000000000000000 + 1294971519851260625) * 10000000000000000000 + 9135520467385145206) * 10000000000000000000 + 7204563382908098529) * 10000000000000000000 + 3424847384716392500) * 10000000000000000000 + 4146563296822842013) * 10000000000000000000 + 802363543787002991) * 10000000000000000000 + 2320683929743917056) _)),
    ((@OfNat.ofNat _ ((((((((((3322189928 * 10000000000000000000 + 4149866232967460566) * 10000000000000000000 + 6900046494359560038) * 10000000000000000000 + 5063060220608053020) * 10000000000000000000 + 5984888876898659775) * 10000000000000000000 + 1533955147803809198) * 10000000000000000000 + 7643325322307226048) * 10000000000000000000 + 114852987859172760) * 10000000000000000000 + 3905785983807047393) * 10000000000000000000 + 5427631551430775923) * 10000000000000000000 + 9111946410348452806) _), (@OfNat.ofNat _ ((((((((((467193 * 10000000000000000000 + 4736936712261265798) * 10000000000000000000 + 9531657737973036206) * 10000000000000000000 + 8444795958000957163) * 10000000000000000000 + 3769577348383459825) * 10000000000000000000 + 379936125403712277) * 10000000000000000000 + 6618130787438919808) * 10000000000000000000 + 8436728838223922104) * 10000000000000000000 + 3711842655661200824) * 10000000000000000000 + 4783321373212304236) * 10000000000000000000 + 6914198816738508800) _)),
    ((@OfNat.ofNat _ ((((((((((475133019 * 10000000000000000000 + 413325463498724653) * 10000000000000000000 + 1189533676558180320) * 10000000000000000000 + 8224108837857232808) * 10000000000000000000 + 1261352350637533548) * 10000000000000000000 + 9239653495237706946) * 10000000000000000000 + 2196736842266911833) * 10000000000000000000 + 4430840461101480788) * 10000000000000000000 + 9297336508945377273) * 10000000000000000000 + 6260483341251924034) * 10000000000000000000 + 1629749092471006200) _), (@OfNat.ofNat _ ((((((((((477939379 * 10000000000000000000 + 3871365849823459905) * 10000000000000000000 + 4778091953965281588) * 10000000000000000000 + 4458894104206496141) * 10000000000000000000 + 6164231861985140974) * 10000000000000000000 + 6723807445193175864) * 10000000000000000000 + 8910349823953929246) * 10000000000000000000 + 8908661726329116598) * 10000000000000000000 + 1647926343999332417) * 10000000000000000000 + 7479016817039148578) * 10000000000000000000 + 4802866790632783872) _))]
def g116C : List ColumnInfo := [(16,0,100,0,4)]
def g116D4 (j : Nat) : Nat := if j = 0 then 0x2f else 0
def g116L : Nat → Packing
  | 4 => (1, 0, 1, 0, 0, 1, 0, g116D4)
  | _ => emptyPacking
def g116I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g116 : Forest := ⟨116, 4, fun i => (g116Y[i]?).getD (0,0), g116C, [[]], g116L, g116I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116P4n0 : block g116 4 0 1 = true := by decide +kernel
theorem g116B4 : block g116 4 0 1 = true := g116P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116T : checkedTables g116 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g116 0 0 0 = true)
  · exact (rfl : block g116 1 0 0 = true)
  · exact (rfl : block g116 2 0 0 = true)
  · exact (rfl : block g116 3 0 0 = true)
  · exact g116B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g116G : graphValid g116 (boundsBefore K114) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low116 : Lower true (varsX 116) (graphGoal 116) 5 := lower_forest (g:=g116) (i:=0) (hints:=35783680) (before_sound K114 V114) g116G g116T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K116 := extendKnown K114 5 [(116,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V116 : Known true K116 := extend_ok (m:=116) V114 low116 (by decide +kernel)

def g120Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1305768529 * 10000000000000000000 + 4950637010247027724) * 10000000000000000000 + 3242232105831545676) * 10000000000000000000 + 5019419814053777278) * 10000000000000000000 + 2471564630510764964) * 10000000000000000000 + 8844168619103015467) * 10000000000000000000 + 6701305409868686740) * 10000000000000000000 + 4127813243121596161) * 10000000000000000000 + 6654384642045623675) * 10000000000000000000 + 4667879507635093128) * 10000000000000000000 + 4402942688868674475) _), (@OfNat.ofNat _ ((((((((((29784066 * 10000000000000000000 + 8136961921624030290) * 10000000000000000000 + 4002799675733123379) * 10000000000000000000 + 4731272494081549708) * 10000000000000000000 + 2573141657367916619) * 10000000000000000000 + 9670417571819382068) * 10000000000000000000 + 5585234109821136336) * 10000000000000000000 + 9428643452651911014) * 10000000000000000000 + 5203817653677234259) * 10000000000000000000 + 5488869808816880029) * 10000000000000000000 + 6609113549727399680) _)),
    ((@OfNat.ofNat _ ((((((((((2356386886 * 10000000000000000000 + 5600574834583716697) * 10000000000000000000 + 9184257938109800818) * 10000000000000000000 + 5149987480533827961) * 10000000000000000000 + 8942938471151610338) * 10000000000000000000 + 9293499691944522165) * 10000000000000000000 + 7955229302866480669) * 10000000000000000000 + 4805364128391845946) * 10000000000000000000 + 9134924009208769161) * 10000000000000000000 + 4745483709180570358) * 10000000000000000000 + 2198413817843470030) _), (@OfNat.ofNat _ ((((((((((3797352175 * 10000000000000000000 + 6263346041408147139) * 10000000000000000000 + 3510630327107649522) * 10000000000000000000 + 4510407072300244492) * 10000000000000000000 + 9104355798805126639) * 10000000000000000000 + 7207666553159826592) * 10000000000000000000 + 7664225531261998959) * 10000000000000000000 + 7499306710092029693) * 10000000000000000000 + 1746331652467849400) * 10000000000000000000 + 9500988271207072396) * 10000000000000000000 + 3449435981304758272) _)),
    ((@OfNat.ofNat _ ((((((((((3467040578 * 10000000000000000000 + 3144794820311073612) * 10000000000000000000 + 8608685246518241968) * 10000000000000000000 + 6430873299384167256) * 10000000000000000000 + 355533674114789734) * 10000000000000000000 + 3482792540376972103) * 10000000000000000000 + 8137948846892719965) * 10000000000000000000 + 9235917921391824291) * 10000000000000000000 + 3185779911638380103) * 10000000000000000000 + 8256093865100074858) * 10000000000000000000 + 2725054725616825331) _), (@OfNat.ofNat _ (((((((((69616256718493663 * 10000000000000000000 + 6290182310715570341) * 10000000000000000000 + 8362220833782240323) * 10000000000000000000 + 4994954366220871157) * 10000000000000000000 + 7877139884493219029) * 10000000000000000000 + 1671938590945682600) * 10000000000000000000 + 5704478528921872111) * 10000000000000000000 + 5655602426763379456) * 10000000000000000000 + 9519799680924805895) * 10000000000000000000 + 8475320173894041600) _)),
    ((@OfNat.ofNat _ ((((((((((3737199584 * 10000000000000000000 + 4169064546569079348) * 10000000000000000000 + 9279491889104079005) * 10000000000000000000 + 1607304985050466003) * 10000000000000000000 + 2591029804565292830) * 10000000000000000000 + 5312620530536216683) * 10000000000000000000 + 3317529276520724119) * 10000000000000000000 + 1124431006175602807) * 10000000000000000000 + 5252204320337474657) * 10000000000000000000 + 3704620659783197574) * 10000000000000000000 + 5015318730210344188) _), (@OfNat.ofNat _ ((((((((((456 * 10000000000000000000 + 2371000303200739591) * 10000000000000000000 + 3387915055617922578) * 10000000000000000000 + 6504562752901840862) * 10000000000000000000 + 9329344651012196775) * 10000000000000000000 + 6239470147602295501) * 10000000000000000000 + 2167496216254910984) * 10000000000000000000 + 8704871423810703560) * 10000000000000000000 + 5560640364836090804) * 10000000000000000000 + 9591889088079190263) * 10000000000000000000 + 8582916319910297600) _))]
def g120C : List ColumnInfo := []
def g120D3 (j : Nat) : Nat := if j = 0 then 0xf else 0
def g120L : Nat → Packing
  | 3 => (1, 0, 1, 0, 0, 1, 0, g120D3)
  | _ => emptyPacking
def g120I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g120 : Forest := ⟨120, 3, fun i => (g120Y[i]?).getD (0,0), g120C, [[]], g120L, g120I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120P3n0 : block g120 3 0 1 = true := by decide +kernel
theorem g120B3 : block g120 3 0 1 = true := g120P3n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120T : checkedTables g120 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g120 0 0 0 = true)
  · exact (rfl : block g120 1 0 0 = true)
  · exact (rfl : block g120 2 0 0 = true)
  · exact g120B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g120G : graphValid g120 (boundsBefore K116) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low120 : Lower true (varsX 120) (graphGoal 120) 4 := lower_forest (g:=g120) (i:=0) (hints:=70668288) (before_sound K116 V116) g120G g120T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K120 := extendKnown K116 4 [(120,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V120 : Known true K120 := extend_ok (m:=120) V116 low120 (by decide +kernel)

def g62Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2597289183 * 10000000000000000000 + 5214861073874043929) * 10000000000000000000 + 122031506970462945) * 10000000000000000000 + 5335110499235286005) * 10000000000000000000 + 8870426094031647190) * 10000000000000000000 + 5469245043374916725) * 10000000000000000000 + 5603618201518292723) * 10000000000000000000 + 1620032737774659403) * 10000000000000000000 + 672384988682222699) * 10000000000000000000 + 6734621728766887440) * 10000000000000000000 + 2581555519788772059) _), (@OfNat.ofNat _ (((((((((4455506291094703751 * 10000000000000000000 + 1358746181831409809) * 10000000000000000000 + 9300108063393264958) * 10000000000000000000 + 308951417939289170) * 10000000000000000000 + 7731025782245889967) * 10000000000000000000 + 7295445213104383732) * 10000000000000000000 + 9419812268801779746) * 10000000000000000000 + 331229223213701830) * 10000000000000000000 + 6230180167977865618) * 10000000000000000000 + 9330718288840228864) _)),
    ((@OfNat.ofNat _ ((((((((((821142978 * 10000000000000000000 + 9823861252261753134) * 10000000000000000000 + 6673696210953448865) * 10000000000000000000 + 5442819977514892061) * 10000000000000000000 + 1379065064911401540) * 10000000000000000000 + 5146305412159594752) * 10000000000000000000 + 5739417223925513287) * 10000000000000000000 + 6907327110409358324) * 10000000000000000000 + 9122708569131739301) * 10000000000000000000 + 8851841878451559316) * 10000000000000000000 + 1010380315672818542) _), (@OfNat.ofNat _ (((((((((1013064 * 10000000000000000000 + 8413668761387408057) * 10000000000000000000 + 9845803869711880357) * 10000000000000000000 + 612786462234498068) * 10000000000000000000 + 2674429181604256988) * 10000000000000000000 + 3554837065787830344) * 10000000000000000000 + 4122266934942657513) * 10000000000000000000 + 9630962631564300127) * 10000000000000000000 + 3244553380843703507) * 10000000000000000000 + 341079611402616832) _)),
    ((@OfNat.ofNat _ ((((((((((2978776925 * 10000000000000000000 + 1833730595371109338) * 10000000000000000000 + 9637373169097504776) * 10000000000000000000 + 308364592805818739) * 10000000000000000000 + 2624947457600877886) * 10000000000000000000 + 2167630063036355091) * 10000000000000000000 + 1763100447733330318) * 10000000000000000000 + 9655261191745107113) * 10000000000000000000 + 9413778155356500755) * 10000000000000000000 + 6404388325156859158) * 10000000000000000000 + 6156791869952900211) _), (@OfNat.ofNat _ ((((((((((934387 * 10000000000000000000 + 3929381840162115166) * 10000000000000000000 + 5686386562688161227) * 10000000000000000000 + 3124326161871668355) * 10000000000000000000 + 4062414556911968069) * 10000000000000000000 + 8842095995666302157) * 10000000000000000000 + 7821897476519480799) * 10000000000000000000 + 5009192681584947582) * 10000000000000000000 + 8635746756357070909) * 10000000000000000000 + 4794430967014036694) * 10000000000000000000 + 6002106735879258112) _)),
    ((@OfNat.ofNat _ ((((((((((116791235 * 10000000000000000000 + 5965408869710750718) * 10000000000000000000 + 6539147638980095241) * 10000000000000000000 + 4381513172175929681) * 10000000000000000000 + 3726538120921064154) * 10000000000000000000 + 1932145255233539563) * 10000000000000000000 + 723662441714995651) * 10000000000000000000 + 3968448074457118939) * 10000000000000000000 + 2552582543255438503) * 10000000000000000000 + 5647403967252556389) * 10000000000000000000 + 9597108767658852476) _), (@OfNat.ofNat _ ((((((((((934387 * 10000000000000000000 + 8384890255806764054) * 10000000000000000000 + 1240403604618695136) * 10000000000000000000 + 5674857584745419679) * 10000000000000000000 + 719586243575948463) * 10000000000000000000 + 5177082341847155897) * 10000000000000000000 + 3374701095035624639) * 10000000000000000000 + 7877589518138621793) * 10000000000000000000 + 9395731394575299719) * 10000000000000000000 + 8508696130386301899) * 10000000000000000000 + 6071994030680965120) _)),
    ((@OfNat.ofNat _ ((((((((((3708585274 * 10000000000000000000 + 3779586695710649503) * 10000000000000000000 + 8131109353048690585) * 10000000000000000000 + 3176155041476896300) * 10000000000000000000 + 619862679744973693) * 10000000000000000000 + 1713615555377946304) * 10000000000000000000 + 2621163614834817302) * 10000000000000000000 + 4269649356246042544) * 10000000000000000000 + 4085597629196269765) * 10000000000000000000 + 8213827141712539206) * 10000000000000000000 + 5075533606729809792) _), (@OfNat.ofNat _ ((((((((((3826318198 * 10000000000000000000 + 6125597532847304141) * 10000000000000000000 + 5018352136965544697) * 10000000000000000000 + 5048277139824471143) * 10000000000000000000 + 9004002821214934531) * 10000000000000000000 + 4383226410600348853) * 10000000000000000000 + 9376965947798308925) * 10000000000000000000 + 6964875724250939629) * 10000000000000000000 + 9919837736090209528) * 10000000000000000000 + 2328083066747687586) * 10000000000000000000 + 8445295789079527424) _)),
    (0x0, 0x0)]
def g62C : List ColumnInfo := [(0,16,42,4,5), (2,0,60,0,4), (4,0,42,0,4), (4,16,42,0,4), (8,0,54,0,4), (16,0,46,0,5)]
def g62D4 (j : Nat) : Nat := if j = 0 then 0xc2f40a925b89504 else 0
def g62D5 (j : Nat) : Nat := if j = 0 then (@OfNat.ofNat _ ((1169672594331 * 10000000000000000000 + 2355901222162837636) * 10000000000000000000 + 1189427757594246402) _) else 0
def g62D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g62L : Nat → Packing
  | 4 => (2, 2, 3, 0, 0, 3, 0, g62D4)
  | 5 => (5, 1, 3, 0, 0, 6, 0, g62D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g62D6)
  | _ => emptyPacking
def g62I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => some ((0x1 >>> (1 * (tag % 2))) &&& 1, 0)
  | 6, tag => some ((0x888c0 >>> (3 * (tag % 9))) &&& 7, 0)
  | _, _ => none
def g62 : Forest := ⟨62, 6, fun i => (g62Y[i]?).getD (0,0), g62C, [[]], g62L, g62I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P4n0 : block g62 4 0 2 = true := by decide +kernel
theorem g62B4 : block g62 4 0 2 = true := g62P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P5n0 : block g62 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P5n2 : block g62 5 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P5n4 : block g62 5 4 1 = true := by decide +kernel
theorem g62B5 : block g62 5 0 5 = true := (@block_merge g62 5 0 2 3 g62P5n0 (@block_merge g62 5 2 2 1 g62P5n2 g62P5n4))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62P6n0 : block g62 6 0 1 = true := by decide +kernel
theorem g62B6 : block g62 6 0 1 = true := g62P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62T : checkedTables g62 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g62 0 0 0 = true)
  · exact (rfl : block g62 1 0 0 = true)
  · exact (rfl : block g62 2 0 0 = true)
  · exact (rfl : block g62 3 0 0 = true)
  · exact g62B4
  · exact g62B5
  · exact g62B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g62G : graphValid g62 (boundsBefore K120) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low62 : Lower true (varsX 62) (graphGoal 62) 7 := lower_forest (g:=g62) (i:=0) (hints:=1184816) (before_sound K120 V120) g62G g62T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K62 := extendKnown K120 7 [(62,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V62 : Known true K62 := extend_ok (m:=62) V120 low62 (by decide +kernel)

def g94Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1640473755 * 10000000000000000000 + 6873273304454396083) * 10000000000000000000 + 3289992371817716617) * 10000000000000000000 + 384970497876669893) * 10000000000000000000 + 6739778164792572805) * 10000000000000000000 + 6196438872346458322) * 10000000000000000000 + 1656523728358824083) * 10000000000000000000 + 3220075357484509525) * 10000000000000000000 + 8374101517514484128) * 10000000000000000000 + 5837975397951281197) * 10000000000000000000 + 1244150702501877467) _), (@OfNat.ofNat _ (((((((((4455506291094703751 * 10000000000000000000 + 1358746181831409809) * 10000000000000000000 + 9300108063393264958) * 10000000000000000000 + 308951417939289170) * 10000000000000000000 + 7731025782245889967) * 10000000000000000000 + 7295445213104383732) * 10000000000000000000 + 9419812268801779746) * 10000000000000000000 + 331229223213701830) * 10000000000000000000 + 6230180167977865618) * 10000000000000000000 + 9330718288840228864) _)),
    ((@OfNat.ofNat _ ((((((((((2734766534 * 10000000000000000000 + 7422346159882240728) * 10000000000000000000 + 6077724531409639685) * 10000000000000000000 + 2168877746769271861) * 10000000000000000000 + 6824577028263547368) * 10000000000000000000 + 6756988562063549903) * 10000000000000000000 + 371482058584864656) * 10000000000000000000 + 230526548277334989) * 10000000000000000000 + 2450911702320191290) * 10000000000000000000 + 859169954548222608) * 10000000000000000000 + 2695153253655092078) _), (@OfNat.ofNat _ (((((((((1013064 * 10000000000000000000 + 8413668761387408057) * 10000000000000000000 + 9845803869711880357) * 10000000000000000000 + 612786462234498068) * 10000000000000000000 + 2674429181604256988) * 10000000000000000000 + 3554837065787830344) * 10000000000000000000 + 4122266934942657513) * 10000000000000000000 + 9630962631564300127) * 10000000000000000000 + 3244553380843703507) * 10000000000000000000 + 341079611402616832) _)),
    ((@OfNat.ofNat _ ((((((((((2978773275 * 10000000000000000000 + 2291385279761705290) * 10000000000000000000 + 2507348194172853857) * 10000000000000000000 + 3721253476074392527) * 10000000000000000000 + 3217055510037876415) * 10000000000000000000 + 3700165466959874263) * 10000000000000000000 + 132038391903537363) * 10000000000000000000 + 2916903530388945568) * 10000000000000000000 + 8779596250782988178) * 10000000000000000000 + 6511406032389584561) * 10000000000000000000 + 5661773521657142387) _), (@OfNat.ofNat _ ((((((((((934387 * 10000000000000000000 + 3929381840162115166) * 10000000000000000000 + 5686386562688161227) * 10000000000000000000 + 3124326161872859207) * 10000000000000000000 + 4042846246647299358) * 10000000000000000000 + 7360544167324448511) * 10000000000000000000 + 9389686349517439746) * 10000000000000000000 + 9242609130161948663) * 10000000000000000000 + 4431853759982018171) * 10000000000000000000 + 4779039525950872658) * 10000000000000000000 + 2161915478789849088) _)),
    ((@OfNat.ofNat _ ((((((((((116794885 * 10000000000000000000 + 5507754185320154767) * 10000000000000000000 + 3669172613904746160) * 10000000000000000000 + 968624288907355893) * 10000000000000000000 + 3134430068484065625) * 10000000000000000000 + 399609851310020391) * 10000000000000000000 + 2354724497544788607) * 10000000000000000000 + 706805735813280484) * 10000000000000000000 + 3186764447828951080) * 10000000000000000000 + 5540386260019830987) * 10000000000000000000 + 92127115954610300) _), (@OfNat.ofNat _ ((((((((((934387 * 10000000000000000000 + 8384890255806764054) * 10000000000000000000 + 1240403604618695136) * 10000000000000000000 + 5674857584744228827) * 10000000000000000000 + 739154553840617174) * 10000000000000000000 + 6658634170189009543) * 10000000000000000000 + 1806912222037665692) * 10000000000000000000 + 3644173069561620713) * 10000000000000000000 + 3599624390950352457) * 10000000000000000000 + 8524087571449465935) * 10000000000000000000 + 9912185287770374144) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3708585274 * 10000000000000000000 + 3779586695710649503) * 10000000000000000000 + 8131109353048690585) * 10000000000000000000 + 3176155041476896300) * 10000000000000000000 + 619862679744973693) * 10000000000000000000 + 1713615555377946304) * 10000000000000000000 + 2621163614834817302) * 10000000000000000000 + 4269649356246042544) * 10000000000000000000 + 4085597629196269765) * 10000000000000000000 + 8213827141712539206) * 10000000000000000000 + 5075533606729809792) _), (@OfNat.ofNat _ ((((((((((3826318198 * 10000000000000000000 + 6125597532847304141) * 10000000000000000000 + 5018352136965544697) * 10000000000000000000 + 5048277139824471143) * 10000000000000000000 + 9004002821214934531) * 10000000000000000000 + 4383226410600348853) * 10000000000000000000 + 9376965947798308925) * 10000000000000000000 + 6964875724250939629) * 10000000000000000000 + 9919837736090209528) * 10000000000000000000 + 2328083066747687586) * 10000000000000000000 + 8445295789079527424) _))]
def g94C : List ColumnInfo := [(0,8,84,2,5), (2,0,84,0,4), (2,8,84,0,4), (4,0,90,0,4), (8,0,86,0,5), (16,0,78,0,4)]
def g94D4 (j : Nat) : Nat := if j = 0 then 0xc2ec2a9a578d514 else 0
def g94D5 (j : Nat) : Nat := if j = 0 then (@OfNat.ofNat _ ((935860863375 * 10000000000000000000 + 318607779054900950) * 10000000000000000000 + 2277099601022745875) _) else 0
def g94D6 (j : Nat) : Nat := if j = 0 then 0x2c68819f else 0
def g94L : Nat → Packing
  | 4 => (2, 2, 3, 0, 0, 3, 0, g94D4)
  | 5 => (5, 1, 3, 0, 0, 6, 0, g94D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g94D6)
  | _ => emptyPacking
def g94I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => some ((0x10 >>> (1 * (tag % 5))) &&& 1, 0)
  | 6, tag => some ((0x1a220 >>> (3 * (tag % 6))) &&& 7, 0)
  | _, _ => none
def g94 : Forest := ⟨94, 6, fun i => (g94Y[i]?).getD (0,0), g94C, [[]], g94L, g94I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P4n0 : block g94 4 0 2 = true := by decide +kernel
theorem g94B4 : block g94 4 0 2 = true := g94P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P5n0 : block g94 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P5n2 : block g94 5 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P5n4 : block g94 5 4 1 = true := by decide +kernel
theorem g94B5 : block g94 5 0 5 = true := (@block_merge g94 5 0 2 3 g94P5n0 (@block_merge g94 5 2 2 1 g94P5n2 g94P5n4))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94P6n0 : block g94 6 0 1 = true := by decide +kernel
theorem g94B6 : block g94 6 0 1 = true := g94P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94T : checkedTables g94 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g94 0 0 0 = true)
  · exact (rfl : block g94 1 0 0 = true)
  · exact (rfl : block g94 2 0 0 = true)
  · exact (rfl : block g94 3 0 0 = true)
  · exact g94B4
  · exact g94B5
  · exact g94B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g94G : graphValid g94 (boundsBefore K62) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low94 : Lower true (varsX 94) (graphGoal 94) 7 := lower_forest (g:=g94) (i:=0) (hints:=16913456) (before_sound K62 V62) g94G g94T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K94 := extendKnown K62 7 [(94,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V94 : Known true K94 := extend_ok (m:=94) V62 low94 (by decide +kernel)

def g110Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2562731412 * 10000000000000000000 + 8128898051566343164) * 10000000000000000000 + 5111739128311333856) * 10000000000000000000 + 9568625361028854866) * 10000000000000000000 + 3926143524425848058) * 10000000000000000000 + 5000859387786424132) * 10000000000000000000 + 7981737670743977988) * 10000000000000000000 + 3518501526129643313) * 10000000000000000000 + 6715507184142422946) * 10000000000000000000 + 244732562738155660) * 10000000000000000000 + 1654947036639091543) _), (@OfNat.ofNat _ ((((((((((3827245286 * 10000000000000000000 + 5460605833531583002) * 10000000000000000000 + 2046182056687375102) * 10000000000000000000 + 8670881910853737639) * 10000000000000000000 + 3682576074538188149) * 10000000000000000000 + 2338789233845882200) * 10000000000000000000 + 5560196311901759079) * 10000000000000000000 + 5819418287133761592) * 10000000000000000000 + 3637559167222244418) * 10000000000000000000 + 6604433065734289715) * 10000000000000000000 + 7212869223369408512) _)),
    ((@OfNat.ofNat _ ((((((((((3075266015 * 10000000000000000000 + 5260943068223312298) * 10000000000000000000 + 5716724777010364126) * 10000000000000000000 + 3205153358771050622) * 10000000000000000000 + 5925058831477109126) * 10000000000000000000 + 2519979927783400743) * 10000000000000000000 + 7783320735118175917) * 10000000000000000000 + 6799606768701496643) * 10000000000000000000 + 3966324794039266218) * 10000000000000000000 + 4261427395630566513) * 10000000000000000000 + 9682407709210471834) _), (@OfNat.ofNat _ ((((((((147420389645711 * 10000000000000000000 + 5441075639089672137) * 10000000000000000000 + 219733351038931995) * 10000000000000000000 + 1346400513104576589) * 10000000000000000000 + 5586018945349745984) * 10000000000000000000 + 6850090846413803491) * 10000000000000000000 + 5228929642442540656) * 10000000000000000000 + 565685927555884175) * 10000000000000000000 + 379988247908450304) _)),
    ((@OfNat.ofNat _ ((((((((((212835598 * 10000000000000000000 + 9637471394352918444) * 10000000000000000000 + 3647216502539531774) * 10000000000000000000 + 2619111401778159808) * 10000000000000000000 + 4424551661295555041) * 10000000000000000000 + 8478270124843008857) * 10000000000000000000 + 3384817480505441145) * 10000000000000000000 + 4042334094252830942) * 10000000000000000000 + 9685306424844378207) * 10000000000000000000 + 8329972686014988010) * 10000000000000000000 + 4868637507990352355) _), (@OfNat.ofNat _ (((((((((8702163836931019 * 10000000000000000000 + 9246967155887756390) * 10000000000000000000 + 378796055495703871) * 10000000000000000000 + 3601471430219562439) * 10000000000000000000 + 7743710954165021537) * 10000000000000000000 + 7035359977921531011) * 10000000000000000000 + 6763234159062069342) * 10000000000000000000 + 3003504461773079724) * 10000000000000000000 + 8961654372616470150) * 10000000000000000000 + 8640536142733639680) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3591764923 * 10000000000000000000 + 3645327314551623051) * 10000000000000000000 + 2199052442645408697) * 10000000000000000000 + 2020016513310319081) * 10000000000000000000 + 7700423895513969348) * 10000000000000000000 + 8900626720183427556) * 10000000000000000000 + 7143828716347027762) * 10000000000000000000 + 820106519135090930) * 10000000000000000000 + 8242696005851398619) * 10000000000000000000 + 8599795842749891334) * 10000000000000000000 + 3153664330949427708) _), (@OfNat.ofNat _ (((((((((123 * 10000000000000000000 + 6651859945115450711) * 10000000000000000000 + 535331625101303214) * 10000000000000000000 + 319406382402705311) * 10000000000000000000 + 1053031195817370661) * 10000000000000000000 + 589079904200910630) * 10000000000000000000 + 3087527107632021205) * 10000000000000000000 + 980357882130217351) * 10000000000000000000 + 9500204498454761437) * 10000000000000000000 + 4688366931533103104) _)),
    ((@OfNat.ofNat _ ((((((((((3823522334 * 10000000000000000000 + 5574001939674428818) * 10000000000000000000 + 3708048835665700182) * 10000000000000000000 + 2302966556801563964) * 10000000000000000000 + 5124020414844252639) * 10000000000000000000 + 1661792260599195192) * 10000000000000000000 + 4757820218801261843) * 10000000000000000000 + 3662637232624886166) * 10000000000000000000 + 4384531896944227287) * 10000000000000000000 + 8553749401458262120) * 10000000000000000000 + 922583735570791936) _), (@OfNat.ofNat _ (((((((((8702164874309788 * 10000000000000000000 + 4797294766238886157) * 10000000000000000000 + 3890754381724467346) * 10000000000000000000 + 4025142196663036895) * 10000000000000000000 + 8074658024472747839) * 10000000000000000000 + 7093830018367379221) * 10000000000000000000 + 5157733284727921161) * 10000000000000000000 + 5715175110145753546) * 10000000000000000000 + 7292561382745707358) * 10000000000000000000 + 4831168919568908288) _))]
def g110C : List ColumnInfo := [(2,0,108,0,5), (4,0,106,0,5), (8,0,102,0,5), (64,0,46,0,5)]
def g110D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g110L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g110D6)
  | _ => emptyPacking
def g110I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g110 : Forest := ⟨110, 6, fun i => (g110Y[i]?).getD (0,0), g110C, [[]], g110L, g110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P6n0 : block g110 6 0 1 = true := by decide +kernel
theorem g110B6 : block g110 6 0 1 = true := g110P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110T : checkedTables g110 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g110 0 0 0 = true)
  · exact (rfl : block g110 1 0 0 = true)
  · exact (rfl : block g110 2 0 0 = true)
  · exact (rfl : block g110 3 0 0 = true)
  · exact (rfl : block g110 4 0 0 = true)
  · exact (rfl : block g110 5 0 0 = true)
  · exact g110B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110G : graphValid g110 (boundsBefore K94) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low110 : Lower true (varsX 110) (graphGoal 110) 7 := lower_forest (g:=g110) (i:=0) (hints:=17831216) (before_sound K94 V94) g110G g110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K110 := extendKnown K94 7 [(110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V110 : Known true K110 := extend_ok (m:=110) V94 low110 (by decide +kernel)

def g118Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2552212248 * 10000000000000000000 + 4709179639861607020) * 10000000000000000000 + 1724928500796459218) * 10000000000000000000 + 2418010172271424984) * 10000000000000000000 + 9502639600261965665) * 10000000000000000000 + 2378998497533837476) * 10000000000000000000 + 5321987079996952937) * 10000000000000000000 + 6043823223303046522) * 10000000000000000000 + 2352385553832962000) * 10000000000000000000 + 1198063573255392578) * 10000000000000000000 + 9539380296622101942) _), (@OfNat.ofNat _ ((((((((((3827245286 * 10000000000000000000 + 5460605833531583002) * 10000000000000000000 + 2046329477077020812) * 10000000000000000000 + 3162257659408399521) * 10000000000000000000 + 4472883634434464432) * 10000000000000000000 + 8205372945116118670) * 10000000000000000000 + 9418883067687689737) * 10000000000000000000 + 772772060194453858) * 10000000000000000000 + 8305171598314254216) * 10000000000000000000 + 9746990150319062118) * 10000000000000000000 + 3370054621514956800) _)),
    ((@OfNat.ofNat _ ((((((((((3062659078 * 10000000000000000000 + 1086166040455040736) * 10000000000000000000 + 2726425017316964750) * 10000000000000000000 + 1505561109649550688) * 10000000000000000000 + 3448035044502074502) * 10000000000000000000 + 2660192448625720552) * 10000000000000000000 + 6809421172161817650) * 10000000000000000000 + 7536061016458934076) * 10000000000000000000 + 5607469099698919893) * 10000000000000000000 + 9449770667777178699) * 10000000000000000000 + 811079631480186587) _), (@OfNat.ofNat _ ((((((((2 * 10000000000000000000 + 949699890535010254) * 10000000000000000000 + 9429425791142655711) * 10000000000000000000 + 5479816801834340119) * 10000000000000000000 + 1727332189563815327) * 10000000000000000000 + 1896737073353111225) * 10000000000000000000 + 561317211350530857) * 10000000000000000000 + 7423128842971111772) * 10000000000000000000 + 4222802849762902016) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((225917030 * 10000000000000000000 + 2620216289408357147) * 10000000000000000000 + 1092854701364414045) * 10000000000000000000 + 3079834800982402936) * 10000000000000000000 + 5095557235273124263) * 10000000000000000000 + 7255768192388210306) * 10000000000000000000 + 3521023628054829688) * 10000000000000000000 + 7348804266817203913) * 10000000000000000000 + 3043192588282653027) * 10000000000000000000 + 4451853899861699628) * 10000000000000000000 + 4820820435200932067) _), (@OfNat.ofNat _ (((((((((1037378768 * 10000000000000000000 + 5550622451165568946) * 10000000000000000000 + 793997259674544623) * 10000000000000000000 + 9445678019545286413) * 10000000000000000000 + 1496019253824921786) * 10000000000000000000 + 735567944595537881) * 10000000000000000000 + 796098542608658228) * 10000000000000000000 + 3234130548267939692) * 10000000000000000000 + 4583840188735647958) * 10000000000000000000 + 8506955305090809856) _)),
    ((@OfNat.ofNat _ ((((((((((3589896147 * 10000000000000000000 + 4647792329543703236) * 10000000000000000000 + 5421104128527568372) * 10000000000000000000 + 7668484599138284349) * 10000000000000000000 + 1890280242088602317) * 10000000000000000000 + 1932412710534113063) * 10000000000000000000 + 9981513552411400827) * 10000000000000000000 + 3204896494483037649) * 10000000000000000000 + 3477283696788787931) * 10000000000000000000 + 3439527097914646817) * 10000000000000000000 + 4589066769919344892) _), (@OfNat.ofNat _ (((((((((1037378892 * 10000000000000000000 + 2202334975873800067) * 10000000000000000000 + 7688309418052957263) * 10000000000000000000 + 5254080775397085745) * 10000000000000000000 + 6966514357883694705) * 10000000000000000000 + 986098896721603675) * 10000000000000000000 + 7682825941769276228) * 10000000000000000000 + 8953258480450524109) * 10000000000000000000 + 957578097887204020) * 10000000000000000000 + 7037160972496142336) _)),
    ((@OfNat.ofNat _ ((((((((((3825391110 * 10000000000000000000 + 4571536924682348633) * 10000000000000000000 + 485997149783540506) * 10000000000000000000 + 6654498470973598697) * 10000000000000000000 + 934164068269619670) * 10000000000000000000 + 8630006270248509685) * 10000000000000000000 + 1920135382736888778) * 10000000000000000000 + 1277847257276939447) * 10000000000000000000 + 9149944206006837976) * 10000000000000000000 + 3714018146293506636) * 10000000000000000000 + 9487181296600874752) _), (@OfNat.ofNat _ (((((((((8702163836931019 * 10000000000000000000 + 9246819735480536800) * 10000000000000000000 + 6737776588772813296) * 10000000000000000000 + 9090467803668656461) * 10000000000000000000 + 2161174862406423795) * 10000000000000000000 + 6696811025846686176) * 10000000000000000000 + 562434450590666137) * 10000000000000000000 + 7742274511825446789) * 10000000000000000000 + 5835187783313264775) * 10000000000000000000 + 2482374878605869056) _))]
def g118C : List ColumnInfo := [(2,0,116,0,5), (4,0,114,0,5), (16,0,102,0,5), (32,0,86,0,5)]
def g118D6 (j : Nat) : Nat := if j = 0 then 0xe411f else 0
def g118L : Nat → Packing
  | 6 => (1, 0, 2, 0, 0, 1, 0, g118D6)
  | _ => emptyPacking
def g118I : Nat → Nat → Option (Nat × Nat)
  | _, _ => none
def g118 : Forest := ⟨118, 6, fun i => (g118Y[i]?).getD (0,0), g118C, [[]], g118L, g118I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g118P6n0 : block g118 6 0 1 = true := by decide +kernel
theorem g118B6 : block g118 6 0 1 = true := g118P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g118T : checkedTables g118 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g118 0 0 0 = true)
  · exact (rfl : block g118 1 0 0 = true)
  · exact (rfl : block g118 2 0 0 = true)
  · exact (rfl : block g118 3 0 0 = true)
  · exact (rfl : block g118 4 0 0 = true)
  · exact (rfl : block g118 5 0 0 = true)
  · exact g118B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g118G : graphValid g118 (boundsBefore K110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low118 : Lower true (varsX 118) (graphGoal 118) 7 := lower_forest (g:=g118) (i:=0) (hints:=17957968) (before_sound K110 V110) g118G g118T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K118 := extendKnown K110 7 [(118,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V118 : Known true K118 := extend_ok (m:=118) V110 low118 (by decide +kernel)

def g122Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3667814411 * 10000000000000000000 + 1027238481005177643) * 10000000000000000000 + 1991391651288763282) * 10000000000000000000 + 7586358146627155344) * 10000000000000000000 + 1517354232636240763) * 10000000000000000000 + 1102011711516399211) * 10000000000000000000 + 6235569223163427038) * 10000000000000000000 + 7810769274887750454) * 10000000000000000000 + 5148454750194951530) * 10000000000000000000 + 3850763547125213901) * 10000000000000000000 + 7258913654624660407) _), (@OfNat.ofNat _ ((((((((36855093017956 * 10000000000000000000 + 8598013029759270958) * 10000000000000000000 + 4273210606329741781) * 10000000000000000000 + 799479578420270613) * 10000000000000000000 + 545258460215022768) * 10000000000000000000 + 9724368428802512751) * 10000000000000000000 + 8253004935790222090) * 10000000000000000000 + 4777958274604201316) * 10000000000000000000 + 4441542946707210240) _)),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((1817935009 * 10000000000000000000 + 6291218861165993792) * 10000000000000000000 + 102256043352984962) * 10000000000000000000 + 9001041495301937202) * 10000000000000000000 + 9256463257713187431) * 10000000000000000000 + 3674734984019457377) * 10000000000000000000 + 9537371014597990212) * 10000000000000000000 + 6702681140658485734) * 10000000000000000000 + 7500505992695407179) * 10000000000000000000 + 9176159153173262273) * 10000000000000000000 + 100662476316291803) _), (@OfNat.ofNat _ ((((((((((478406459 * 10000000000000000000 + 2453656568033080512) * 10000000000000000000 + 7840336577772636411) * 10000000000000000000 + 1396687991920488431) * 10000000000000000000 + 7799067263344050188) * 10000000000000000000 + 5105050049937875431) * 10000000000000000000 + 9846766087097658083) * 10000000000000000000 + 8892512909926816927) * 10000000000000000000 + 8372692234128184594) * 10000000000000000000 + 717625340916088861) * 10000000000000000000 + 7897099786878713856) _)),
    ((@OfNat.ofNat _ ((((((((((1407097171 * 10000000000000000000 + 4302283509696089225) * 10000000000000000000 + 7809840930287619953) * 10000000000000000000 + 6563471169297424337) * 10000000000000000000 + 8818548182048973162) * 10000000000000000000 + 6559200190784793190) * 10000000000000000000 + 9920892638663655323) * 10000000000000000000 + 8204165390592387716) * 10000000000000000000 + 1813392104936897252) * 10000000000000000000 + 7240759051397773332) * 10000000000000000000 + 6648546400099122402) _), (@OfNat.ofNat _ (((((((((271942587486019 * 10000000000000000000 + 4489136462540318696) * 10000000000000000000 + 3892892351430306548) * 10000000000000000000 + 755217065100271123) * 10000000000000000000 + 8871229485608655202) * 10000000000000000000 + 7822032554977978959) * 10000000000000000000 + 6436313779113232881) * 10000000000000000000 + 3315182618176729674) * 10000000000000000000 + 5820482291611594786) * 10000000000000000000 + 617721662094180352) _)),
    ((@OfNat.ofNat _ ((((((((((2390192947 * 10000000000000000000 + 8531630989659607072) * 10000000000000000000 + 2125326488178539861) * 10000000000000000000 + 2921354605117990894) * 10000000000000000000 + 8172048226034579706) * 10000000000000000000 + 3142543170847313912) * 10000000000000000000 + 3968391536328579482) * 10000000000000000000 + 3543601557362620008) * 10000000000000000000 + 6916275403094932578) * 10000000000000000000 + 731659276057952701) * 10000000000000000000 + 9780055145629335804) _), (@OfNat.ofNat _ (((((((((271942652322169 * 10000000000000000000 + 2963789770927214851) * 10000000000000000000 + 5578518794832686314) * 10000000000000000000 + 8968796573018773384) * 10000000000000000000 + 3251309648187410739) * 10000000000000000000 + 606339128626703441) * 10000000000000000000 + 350421948685282148) * 10000000000000000000 + 8288679532550291967) * 10000000000000000000 + 5984775915550555564) * 10000000000000000000 + 5240500253381099520) _)),
    ((@OfNat.ofNat _ ((((((((((478377487 * 10000000000000000000 + 7405092165761309633) * 10000000000000000000 + 9345930444753111121) * 10000000000000000000 + 6178409397741692515) * 10000000000000000000 + 7003235183774436056) * 10000000000000000000 + 5336280972021597658) * 10000000000000000000 + 1321601388271186351) * 10000000000000000000 + 21739283062223136) * 10000000000000000000 + 6513304219182979218) * 10000000000000000000 + 5723060676121816923) * 10000000000000000000 + 6996778523524857600) _), (@OfNat.ofNat _ ((((((((((478406573 * 10000000000000000000 + 3063539030929562972) * 10000000000000000000 + 8642596071294871112) * 10000000000000000000 + 7947322609073113330) * 10000000000000000000 + 6911456099027045635) * 10000000000000000000 + 7661913844172459105) * 10000000000000000000 + 50238612154846987) * 10000000000000000000 + 8280297482619125484) * 10000000000000000000 + 7780766052159140322) * 10000000000000000000 + 5472959535565472952) * 10000000000000000000 + 9490894525636280320) _))]
def g122C : List ColumnInfo := [(0,16,42,64,5), (2,0,120,0,4), (8,0,114,0,5), (16,0,106,0,5), (32,0,90,0,4), (64,0,42,0,4), (64,16,42,0,4)]
def g122D4 (j : Nat) : Nat := if j = 0 then 0x5d85503 else 0
def g122D5 (j : Nat) : Nat := if j = 0 then 0x190808fd03 else 0
def g122D6 (j : Nat) : Nat := if j = 0 then 0x1ac6881df else 0
def g122L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g122D4)
  | 5 => (1, 1, 3, 0, 0, 1, 0, g122D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g122D6)
  | _ => emptyPacking
def g122I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => some ((0x0 >>> (1 * (tag % 1))) &&& 1, 0)
  | 6, tag => some ((0x0 >>> (1 * (tag % 1))) &&& 1, 0)
  | _, _ => none
def g122 : Forest := ⟨122, 6, fun i => (g122Y[i]?).getD (0,0), g122C, [[]], g122L, g122I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122P4n0 : block g122 4 0 1 = true := by decide +kernel
theorem g122B4 : block g122 4 0 1 = true := g122P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122P5n0 : block g122 5 0 1 = true := by decide +kernel
theorem g122B5 : block g122 5 0 1 = true := g122P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122P6n0 : block g122 6 0 1 = true := by decide +kernel
theorem g122B6 : block g122 6 0 1 = true := g122P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122T : checkedTables g122 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g122 0 0 0 = true)
  · exact (rfl : block g122 1 0 0 = true)
  · exact (rfl : block g122 2 0 0 = true)
  · exact (rfl : block g122 3 0 0 = true)
  · exact g122B4
  · exact g122B5
  · exact g122B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122G : graphValid g122 (boundsBefore K118) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low122 : Lower true (varsX 122) (graphGoal 122) 7 := lower_forest (g:=g122) (i:=0) (hints:=18223152) (before_sound K118 V118) g122G g122T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K122 := extendKnown K118 7 [(122,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V122 : Known true K122 := extend_ok (m:=122) V118 low122 (by decide +kernel)

def g124Y : Array (Bits × Bits) := #[(0x0, 0x0),
    (0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((3667814411 * 10000000000000000000 + 1027238481005177643) * 10000000000000000000 + 1991391651288763282) * 10000000000000000000 + 7586358146627155344) * 10000000000000000000 + 1517354232636240763) * 10000000000000000000 + 1102011711516399211) * 10000000000000000000 + 6235569223163427038) * 10000000000000000000 + 7810769274887750454) * 10000000000000000000 + 5148454750194951530) * 10000000000000000000 + 3850763547125213901) * 10000000000000000000 + 7258913654624660407) _), (@OfNat.ofNat _ ((((((((8786938 * 10000000000000000000 + 9099976908612950015) * 10000000000000000000 + 1655120617105058545) * 10000000000000000000 + 9457070569257773753) * 10000000000000000000 + 3053617781964992427) * 10000000000000000000 + 5367482550926441170) * 10000000000000000000 + 4783668157719013815) * 10000000000000000000 + 3616628934450207938) * 10000000000000000000 + 6751838690331328512) _)),
    ((@OfNat.ofNat _ ((((((((((1339528322 * 10000000000000000000 + 2616981539318145593) * 10000000000000000000 + 1220871412526214980) * 10000000000000000000 + 8097235136722929073) * 10000000000000000000 + 9361999163776767950) * 10000000000000000000 + 7932830116437094194) * 10000000000000000000 + 7249443458873451533) * 10000000000000000000 + 8678743130911097352) * 10000000000000000000 + 2257633727109499133) * 10000000000000000000 + 9499260775734463000) * 10000000000000000000 + 7219919063667127002) _), (@OfNat.ofNat _ ((((((((((478406459 * 10000000000000000000 + 2453656568033080512) * 10000000000000000000 + 7840336577781423350) * 10000000000000000000 + 496659905736948793) * 10000000000000000000 + 9237344998188192165) * 10000000000000000000 + 637571506401323390) * 10000000000000000000 + 4409111127892440494) * 10000000000000000000 + 7046695942694329879) * 10000000000000000000 + 5891053084390261051) * 10000000000000000000 + 4016872238750923434) * 10000000000000000000 + 7791620447332728832) _)),
    ((@OfNat.ofNat _ ((((((((((1885503858 * 10000000000000000000 + 7976520831543937424) * 10000000000000000000 + 6691225561114389935) * 10000000000000000000 + 7467277527876432466) * 10000000000000000000 + 8713012275985392643) * 10000000000000000000 + 2301105058367156374) * 10000000000000000000 + 2208820194388194002) * 10000000000000000000 + 6228103400339776098) * 10000000000000000000 + 7056264370522805298) * 10000000000000000000 + 6917657428836572604) * 10000000000000000000 + 9529289812748287203) _), (@OfNat.ofNat _ (((((((((271942587486019 * 10000000000000000000 + 4489136462531531757) * 10000000000000000000 + 4792920437613846185) * 10000000000000000000 + 9316939330256129147) * 10000000000000000000 + 3338708029145207244) * 10000000000000000000 + 3259687514183196548) * 10000000000000000000 + 8282130746345719929) * 10000000000000000000 + 5796821767914653217) * 10000000000000000000 + 2521235393776760213) * 10000000000000000000 + 723201001640165376) _)),
    ((@OfNat.ofNat _ ((((((((((2390192947 * 10000000000000000000 + 8531630989659607072) * 10000000000000000000 + 2125326488178539861) * 10000000000000000000 + 2921354605117990894) * 10000000000000000000 + 8172048226034579706) * 10000000000000000000 + 3142543170847313912) * 10000000000000000000 + 3968391536328579482) * 10000000000000000000 + 3543601557362620008) * 10000000000000000000 + 6916275403094932578) * 10000000000000000000 + 731659276057952701) * 10000000000000000000 + 9780055145629335804) _), (@OfNat.ofNat _ (((((((((271942652322169 * 10000000000000000000 + 2963789770927214851) * 10000000000000000000 + 5578518794832686314) * 10000000000000000000 + 8968796573018773384) * 10000000000000000000 + 3251309648187410739) * 10000000000000000000 + 606339128626703441) * 10000000000000000000 + 350421948685282148) * 10000000000000000000 + 8288679532550291967) * 10000000000000000000 + 5984775915550555564) * 10000000000000000000 + 5240500253381099520) _)),
    ((@OfNat.ofNat _ ((((((((((478377487 * 10000000000000000000 + 7405092165761309633) * 10000000000000000000 + 9345930444753111121) * 10000000000000000000 + 6178409397741692515) * 10000000000000000000 + 7003235183774436056) * 10000000000000000000 + 5336280972021597658) * 10000000000000000000 + 1321601388271186351) * 10000000000000000000 + 21739283062223136) * 10000000000000000000 + 6513304219182979218) * 10000000000000000000 + 5723060676121816923) * 10000000000000000000 + 6996778523524857600) _), (@OfNat.ofNat _ ((((((((((478406573 * 10000000000000000000 + 3063539030929562972) * 10000000000000000000 + 8642596071294871112) * 10000000000000000000 + 7947322609073113330) * 10000000000000000000 + 6911456099027045635) * 10000000000000000000 + 7661913844172459105) * 10000000000000000000 + 50238612154846987) * 10000000000000000000 + 8280297482619125484) * 10000000000000000000 + 7780766052159140322) * 10000000000000000000 + 5472959535565472952) * 10000000000000000000 + 9490894525636280320) _))]
def g124C : List ColumnInfo := [(0,8,84,32,5), (4,0,120,0,4), (8,0,116,0,5), (16,0,108,0,5), (32,0,84,0,4), (32,8,84,0,4), (64,0,60,0,4)]
def g124D4 (j : Nat) : Nat := if j = 0 then 0x5b89504 else 0
def g124D5 (j : Nat) : Nat := if j = 0 then 0x190808fd04 else 0
def g124D6 (j : Nat) : Nat := if j = 0 then 0x1ac6881df else 0
def g124L : Nat → Packing
  | 4 => (1, 2, 3, 0, 0, 1, 0, g124D4)
  | 5 => (1, 1, 3, 0, 0, 1, 0, g124D5)
  | 6 => (1, 0, 3, 0, 0, 1, 0, g124D6)
  | _ => emptyPacking
def g124I : Nat → Nat → Option (Nat × Nat)
  | 5, tag => some ((0x0 >>> (1 * (tag % 1))) &&& 1, 0)
  | 6, tag => some ((0x0 >>> (1 * (tag % 1))) &&& 1, 0)
  | _, _ => none
def g124 : Forest := ⟨124, 6, fun i => (g124Y[i]?).getD (0,0), g124C, [[]], g124L, g124I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P4n0 : block g124 4 0 1 = true := by decide +kernel
theorem g124B4 : block g124 4 0 1 = true := g124P4n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P5n0 : block g124 5 0 1 = true := by decide +kernel
theorem g124B5 : block g124 5 0 1 = true := g124P5n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P6n0 : block g124 6 0 1 = true := by decide +kernel
theorem g124B6 : block g124 6 0 1 = true := g124P6n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124T : checkedTables g124 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g124 0 0 0 = true)
  · exact (rfl : block g124 1 0 0 = true)
  · exact (rfl : block g124 2 0 0 = true)
  · exact (rfl : block g124 3 0 0 = true)
  · exact g124B4
  · exact g124B5
  · exact g124B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124G : graphValid g124 (boundsBefore K122) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low124 : Lower true (varsX 124) (graphGoal 124) 7 := lower_forest (g:=g124) (i:=0) (hints:=35804160) (before_sound K122 V122) g124G g124T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K124 := extendKnown K122 7 [(124,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V124 : Known true K124 := extend_ok (m:=124) V122 low124 (by decide +kernel)

def g126Y : Array (Bits × Bits) := #[(0x0, 0x0),
    ((@OfNat.ofNat _ ((((((((((2551501735 * 10000000000000000000 + 32849750989011226) * 10000000000000000000 + 9213313962489830975) * 10000000000000000000 + 8216408455217779012) * 10000000000000000000 + 2448310828165946287) * 10000000000000000000 + 1533370463931124295) * 10000000000000000000 + 3239170930216070804) * 10000000000000000000 + 552711643849462587) * 10000000000000000000 + 1966225083683199141) * 10000000000000000000 + 4771929091373291671) * 10000000000000000000 + 3630194595425250011) _), (@OfNat.ofNat _ ((((((661055968 * 10000000000000000000 + 7902483053840924613) * 10000000000000000000 + 361755364333008429) * 10000000000000000000 + 7152797324330207445) * 10000000000000000000 + 4306609687728949889) * 10000000000000000000 + 1290089828362835362) * 10000000000000000000 + 1633846716781297664) _)),
    ((@OfNat.ofNat _ ((((((((((3061802082 * 10000000000000000000 + 39433298319429581) * 10000000000000000000 + 5493624688365819291) * 10000000000000000000 + 4060461236452900115) * 10000000000000000000 + 7009838280430916844) * 10000000000000000000 + 1505792926024072098) * 10000000000000000000 + 5158084752906213605) * 10000000000000000000 + 8559605359613238074) * 10000000000000000000 + 7580769973266208200) * 10000000000000000000 + 8082424763711669955) * 10000000000000000000 + 9205962060152812398) _), (@OfNat.ofNat _ ((((13037030248540705 * 10000000000000000000 + 1625135905400128201) * 10000000000000000000 + 5305096166950746647) * 10000000000000000000 + 9919810946943633779) * 10000000000000000000 + 1044463937724612608) _)),
    ((@OfNat.ofNat _ ((((((((((3602120069 * 10000000000000000000 + 6373169660136921376) * 10000000000000000000 + 6625769437350341091) * 10000000000000000000 + 8575828877013475127) * 10000000000000000000 + 1585503260651972426) * 10000000000000000000 + 212369835210706582) * 10000000000000000000 + 1267589152004293209) * 10000000000000000000 + 6694386801177581851) * 10000000000000000000 + 2778940704589812942) * 10000000000000000000 + 8015455430578256430) * 10000000000000000000 + 6432804018752207987) _), (@OfNat.ofNat _ ((((((((((3827252586 * 10000000000000000000 + 4510470792239311124) * 10000000000000000000 + 4031513435073261227) * 10000000000000000000 + 3725327515629321273) * 10000000000000000000 + 4167837037877169995) * 10000000000000000000 + 450150819590509037) * 10000000000000000000 + 1866684825076667923) * 10000000000000000000 + 1355957836744723271) * 10000000000000000000 + 3207151495632658505) * 10000000000000000000 + 9447723534262811688) * 10000000000000000000 + 5999354011810004992) _)),
    ((@OfNat.ofNat _ ((((((((((3812360555 * 10000000000000000000 + 6898713060653872386) * 10000000000000000000 + 6042894185906324852) * 10000000000000000000 + 2460691656024154964) * 10000000000000000000 + 5125474158692007922) * 10000000000000000000 + 490954506500958135) * 10000000000000000000 + 5626268463868976101) * 10000000000000000000 + 3281268291701549187) * 10000000000000000000 + 8386488955474782150) * 10000000000000000000 + 3193554017552030370) * 10000000000000000000 + 4627430136471339132) _), (@OfNat.ofNat _ ((((((((75479248496430793 * 10000000000000000000 + 5253112667632875145) * 10000000000000000000 + 4034950292283194002) * 10000000000000000000 + 695120856792601514) * 10000000000000000000 + 49403081621701678) * 10000000000000000000 + 6974103352360247080) * 10000000000000000000 + 3355125862437905005) * 10000000000000000000 + 6460048214311824544) * 10000000000000000000 + 5930793826204516352) _)),
    ((@OfNat.ofNat _ ((((((((((3827194190 * 10000000000000000000 + 7753340927778359100) * 10000000000000000000 + 2619041038157650757) * 10000000000000000000 + 2276649993894959647) * 10000000000000000000 + 3619568853395269364) * 10000000000000000000 + 8013192602687377018) * 10000000000000000000 + 8828306041018026325) * 10000000000000000000 + 3458402839805536883) * 10000000000000000000 + 3223855898646889470) * 10000000000000000000 + 567428190988128505) * 10000000000000000000 + 3994015885415677824) _), (@OfNat.ofNat _ ((((((((75479248496430827 * 10000000000000000000 + 448310916197504921) * 10000000000000000000 + 6126485037921035841) * 10000000000000000000 + 5938579672048920672) * 10000000000000000000 + 7761007678479695842) * 10000000000000000000 + 7395585820880511114) * 10000000000000000000 + 5556505276793814775) * 10000000000000000000 + 8114362087323537045) * 10000000000000000000 + 7513223163387838464) _)),
    ((@OfNat.ofNat _ ((((((((((3827252582 * 10000000000000000000 + 8866437459897435422) * 10000000000000000000 + 7251679537714531660) * 10000000000000000000 + 9217074299402683266) * 10000000000000000000 + 2055705439568584685) * 10000000000000000000 + 1099513239761382657) * 10000000000000000000 + 4296880574255417102) * 10000000000000000000 + 2744453356939352402) * 10000000000000000000 + 4795629578138128388) * 10000000000000000000 + 6183430110897413378) * 10000000000000000000 + 5275544972795314176) _), (@OfNat.ofNat _ ((((((((((3827252586 * 10000000000000000000 + 4510487788655081260) * 10000000000000000000 + 9427614854802927190) * 10000000000000000000 + 2884471297408245140) * 10000000000000000000 + 8169019407215913005) * 10000000000000000000 + 8398437189010148295) * 10000000000000000000 + 3280952335838047134) * 10000000000000000000 + 6436400284833445584) * 10000000000000000000 + 7330781127825480243) * 10000000000000000000 + 3895603079057388193) * 10000000000000000000 + 3719986099617529856) _))]
def g126C : List ColumnInfo := [(0,8,84,34,6), (0,16,42,68,6), (2,0,124,0,7), (2,8,84,32,5), (4,0,122,0,7), (4,16,42,64,5), (6,0,120,0,4), (8,0,118,0,7), (10,0,116,0,5), (12,0,114,0,5), (16,0,110,0,7), (18,0,108,0,5), (20,0,106,0,5), (24,0,102,0,5), (26,0,100,0,4), (28,0,98,0,4), (32,0,94,0,7), (32,8,84,2,5), (34,0,84,0,4), (34,8,84,0,4), (36,0,90,0,4), (40,0,86,0,5), (42,0,84,0,4), (48,0,78,0,4), (64,0,62,0,7), (64,16,42,4,5), (66,0,60,0,4), (68,0,42,0,4), (68,16,42,0,4), (72,0,54,0,4), (80,0,46,0,5), (84,0,42,0,4)]
def g126D5 (j : Nat) : Nat := if j = 0 then (@OfNat.ofNat _ ((((((((((47059897806655 * 10000000000000000000 + 6468707172502810167) * 10000000000000000000 + 5349490582644717016) * 10000000000000000000 + 4820715419669116685) * 10000000000000000000 + 7090449290927737574) * 10000000000000000000 + 3187150865570164579) * 10000000000000000000 + 3609508579321462406) * 10000000000000000000 + 5547888460970162781) * 10000000000000000000 + 7850078809660124750) * 10000000000000000000 + 3669589383423269649) * 10000000000000000000 + 8686819917475614977) _) else 0
def g126D6 (j : Nat) : Nat := if j = 0 then (@OfNat.ofNat _ (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((119159157941 * 10000000000000000000 + 2521582689267049775) * 10000000000000000000 + 4600460365684911916) * 10000000000000000000 + 217550778593820329) * 10000000000000000000 + 5436109226890877345) * 10000000000000000000 + 5164072661780207651) * 10000000000000000000 + 869018280976757516) * 10000000000000000000 + 7422252786208038340) * 10000000000000000000 + 6998795444375987930) * 10000000000000000000 + 9788630134432919041) * 10000000000000000000 + 6397074218635164356) * 10000000000000000000 + 752968108436507318) * 10000000000000000000 + 5304449110890525957) * 10000000000000000000 + 3130083894153108025) * 10000000000000000000 + 1663761572872743408) * 10000000000000000000 + 8661102697959801319) * 10000000000000000000 + 6043390820115224458) * 10000000000000000000 + 2145673645695887547) * 10000000000000000000 + 8560893841544192147) * 10000000000000000000 + 548532609082855846) * 10000000000000000000 + 5756142655181028399) * 10000000000000000000 + 440783932629216931) * 10000000000000000000 + 5191060879587314921) * 10000000000000000000 + 7184249336204251884) * 10000000000000000000 + 9658967113640787661) * 10000000000000000000 + 8037407379708189576) * 10000000000000000000 + 2054793988560125554) * 10000000000000000000 + 7713034072697808180) * 10000000000000000000 + 127568250275762179) * 10000000000000000000 + 6141780270182559881) * 10000000000000000000 + 957282886528265401) * 10000000000000000000 + 439449406219762928) * 10000000000000000000 + 2075733398834743086) * 10000000000000000000 + 7477247583029363579) * 10000000000000000000 + 9895653615528693552) * 10000000000000000000 + 575933470868049592) * 10000000000000000000 + 5579024969200800481) * 10000000000000000000 + 8055630217011158716) * 10000000000000000000 + 7563421779722823627) * 10000000000000000000 + 2874176885100911871) * 10000000000000000000 + 777367581624045045) * 10000000000000000000 + 1016573128432413532) * 10000000000000000000 + 6453452278256014638) * 10000000000000000000 + 7138107725462190832) * 10000000000000000000 + 9440669603465311889) * 10000000000000000000 + 3270974583739512501) * 10000000000000000000 + 5052250631333370036) * 10000000000000000000 + 483255477157098144) * 10000000000000000000 + 2306180992655450529) * 10000000000000000000 + 2612850199443005555) * 10000000000000000000 + 4561598569159308164) * 10000000000000000000 + 1056069268833326641) * 10000000000000000000 + 3878502826288187420) * 10000000000000000000 + 6674799547927928208) * 10000000000000000000 + 2303298012770739760) * 10000000000000000000 + 316606244486163770) * 10000000000000000000 + 5972660546159023225) * 10000000000000000000 + 5817287844284902644) * 10000000000000000000 + 1143425197444555133) * 10000000000000000000 + 3287699619108506173) * 10000000000000000000 + 2126709825030522041) * 10000000000000000000 + 3176712432456846878) * 10000000000000000000 + 9828150509680266142) * 10000000000000000000 + 3143739925071358254) * 10000000000000000000 + 2792593108177479993) * 10000000000000000000 + 4821703038411680245) * 10000000000000000000 + 351134691234505106) * 10000000000000000000 + 7106238452818227036) * 10000000000000000000 + 356833331670960478) * 10000000000000000000 + 6541165701635137453) * 10000000000000000000 + 7557985817711196224) * 10000000000000000000 + 5570283612027117425) * 10000000000000000000 + 1319163713137848802) * 10000000000000000000 + 537976738122303921) * 10000000000000000000 + 5051733034174899360) * 10000000000000000000 + 7056033851257978568) * 10000000000000000000 + 762694976213866232) * 10000000000000000000 + 9354317053346366230) * 10000000000000000000 + 2813319526465927649) * 10000000000000000000 + 1835469767062430059) * 10000000000000000000 + 1394681983531962644) * 10000000000000000000 + 940504583655488338) * 10000000000000000000 + 3061141366401844382) * 10000000000000000000 + 4408409776266889724) * 10000000000000000000 + 7624355720237700696) * 10000000000000000000 + 6229680277157710098) * 10000000000000000000 + 8999889042468803322) * 10000000000000000000 + 5379234045135218513) * 10000000000000000000 + 8636874940672088623) * 10000000000000000000 + 5607332772941236977) * 10000000000000000000 + 6368725151130838441) * 10000000000000000000 + 7889049938777277539) * 10000000000000000000 + 2915541271772994234) * 10000000000000000000 + 3478982399252436279) * 10000000000000000000 + 8963244657031738769) * 10000000000000000000 + 1419912877483058981) * 10000000000000000000 + 6161240794509639610) * 10000000000000000000 + 7667089394147048088) * 10000000000000000000 + 8638400831437909035) * 10000000000000000000 + 4994876788126141179) * 10000000000000000000 + 6887496024504178984) * 10000000000000000000 + 3430613420905604592) * 10000000000000000000 + 2571486009182358895) * 10000000000000000000 + 4181571202193297665) _) else 0
def g126D7 (j : Nat) : Nat := if j = 0 then (@OfNat.ofNat _ ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((9576775874760766807 * 10000000000000000000 + 2317891538415168983) * 10000000000000000000 + 9463223978063688955) * 10000000000000000000 + 5981949201730748666) * 10000000000000000000 + 9197490425897308618) * 10000000000000000000 + 4412291432284074938) * 10000000000000000000 + 617647397487961628) * 10000000000000000000 + 7756124083722168742) * 10000000000000000000 + 6185954617440676571) * 10000000000000000000 + 1061497747535177102) * 10000000000000000000 + 6663888193912732410) * 10000000000000000000 + 2630204224595130660) * 10000000000000000000 + 4070175740051192308) * 10000000000000000000 + 907577015331192079) * 10000000000000000000 + 1297788744283277229) * 10000000000000000000 + 5319887817015277029) * 10000000000000000000 + 2275621462890257942) * 10000000000000000000 + 6254977258119816360) * 10000000000000000000 + 1763291536275090772) * 10000000000000000000 + 8420177021412654902) * 10000000000000000000 + 9771970410041655628) * 10000000000000000000 + 6324916474956038226) * 10000000000000000000 + 2164479775646784364) * 10000000000000000000 + 2387493132046973788) * 10000000000000000000 + 1552969531986291371) * 10000000000000000000 + 6918457260235802928) * 10000000000000000000 + 5633916901326561539) * 10000000000000000000 + 9607126854226826627) * 10000000000000000000 + 7322584224331023413) * 10000000000000000000 + 7329449462245987826) * 10000000000000000000 + 3371638049341693860) * 10000000000000000000 + 5565911224417308725) * 10000000000000000000 + 5411301836329900407) * 10000000000000000000 + 7218508516692513300) * 10000000000000000000 + 6032264991968625724) * 10000000000000000000 + 7433759739994406861) * 10000000000000000000 + 8885344256457599017) * 10000000000000000000 + 6260835460977382768) * 10000000000000000000 + 5002026239386505823) * 10000000000000000000 + 2960762082935640205) * 10000000000000000000 + 9110498023837292799) * 10000000000000000000 + 3387623101126985146) * 10000000000000000000 + 5554442745428990909) * 10000000000000000000 + 4945379958744343430) * 10000000000000000000 + 4526590205079835912) * 10000000000000000000 + 2145796589585576604) * 10000000000000000000 + 742907564635113168) * 10000000000000000000 + 9502001571493545130) * 10000000000000000000 + 5096764332557697246) * 10000000000000000000 + 3628653185333717716) * 10000000000000000000 + 4711455845047230545) * 10000000000000000000 + 3857188418044668491) * 10000000000000000000 + 9300869819593273727) * 10000000000000000000 + 9576114749769154413) * 10000000000000000000 + 4318125400338092625) * 10000000000000000000 + 8353291354018121604) * 10000000000000000000 + 3931886864323957272) * 10000000000000000000 + 9333827143577467787) * 10000000000000000000 + 1851630045743853050) * 10000000000000000000 + 6650034095872573762) * 10000000000000000000 + 7227566773582315221) * 10000000000000000000 + 8630885829009342778) * 10000000000000000000 + 3264812043367442711) * 10000000000000000000 + 7979294051136726903) * 10000000000000000000 + 5395508529740235950) * 10000000000000000000 + 7110508879770635333) * 10000000000000000000 + 5858019832140256462) * 10000000000000000000 + 6574039289773990350) * 10000000000000000000 + 2094667671600563247) * 10000000000000000000 + 1949905975108725917) * 10000000000000000000 + 2491586719734813706) * 10000000000000000000 + 8915203997339521964) * 10000000000000000000 + 134159447994619453) * 10000000000000000000 + 3467747799558348791) * 10000000000000000000 + 9695468074362753254) * 10000000000000000000 + 7545088388738435463) * 10000000000000000000 + 3950442833621867113) * 10000000000000000000 + 730847577219868766) * 10000000000000000000 + 685560861977481720) * 10000000000000000000 + 5921877792108653401) * 10000000000000000000 + 8875387736705593747) * 10000000000000000000 + 6392743267040087790) * 10000000000000000000 + 9520531693458828420) * 10000000000000000000 + 5824033167600661481) * 10000000000000000000 + 3106814991341851788) * 10000000000000000000 + 8926835901807887304) * 10000000000000000000 + 7508074432447111080) * 10000000000000000000 + 9370345843155315659) * 10000000000000000000 + 2403940987366642372) * 10000000000000000000 + 6803322147272126020) * 10000000000000000000 + 9580413955657709161) * 10000000000000000000 + 7392531566013779186) * 10000000000000000000 + 2426206255963088954) * 10000000000000000000 + 5265398042833682174) * 10000000000000000000 + 3547458005105843154) * 10000000000000000000 + 574857048199514822) * 10000000000000000000 + 9164033490206044116) * 10000000000000000000 + 2099235341258186885) * 10000000000000000000 + 4703161336838567994) * 10000000000000000000 + 325287005441165813) * 10000000000000000000 + 7514977072289216620) * 10000000000000000000 + 5516358917724805982) * 10000000000000000000 + 8627293369984704966) * 10000000000000000000 + 1127585384946373913) * 10000000000000000000 + 6460831366200483567) * 10000000000000000000 + 8370218454898307617) * 10000000000000000000 + 9739112126973631760) * 10000000000000000000 + 3828105594591054437) * 10000000000000000000 + 9983011058882593014) * 10000000000000000000 + 5383533178465748886) * 10000000000000000000 + 1455958086657515500) * 10000000000000000000 + 1326346964227900741) * 10000000000000000000 + 8873187274906791561) * 10000000000000000000 + 34014298205586800) * 10000000000000000000 + 8727135156690513998) * 10000000000000000000 + 9202843860855171148) * 10000000000000000000 + 251540957348474598) * 10000000000000000000 + 6026818133181608390) * 10000000000000000000 + 4026648835151630593) _) else 0
def g126D8 (j : Nat) : Nat := if j = 0 then (@OfNat.ofNat _ ((((((((((((((((((((((((((((((((((((22 * 10000000000000000000 + 1120147447631480716) * 10000000000000000000 + 3597712586490585757) * 10000000000000000000 + 876985934683995726) * 10000000000000000000 + 2058690671519883142) * 10000000000000000000 + 495800947878908729) * 10000000000000000000 + 5163656200037849464) * 10000000000000000000 + 9196014664865294545) * 10000000000000000000 + 9348953454938677762) * 10000000000000000000 + 813453948182879157) * 10000000000000000000 + 2727279425121048318) * 10000000000000000000 + 1019805817785495778) * 10000000000000000000 + 2251059229020528638) * 10000000000000000000 + 9458080819754463819) * 10000000000000000000 + 3515498310810205656) * 10000000000000000000 + 1625885885214913130) * 10000000000000000000 + 5423750866782012513) * 10000000000000000000 + 2502531110616594736) * 10000000000000000000 + 6681119962893553996) * 10000000000000000000 + 8874834722425144409) * 10000000000000000000 + 1164168370579491733) * 10000000000000000000 + 2244704041333022521) * 10000000000000000000 + 8920212878870592414) * 10000000000000000000 + 4204397789245450232) * 10000000000000000000 + 3198255198200051204) * 10000000000000000000 + 1806335839377267304) * 10000000000000000000 + 5214875274830203919) * 10000000000000000000 + 1898317380063510647) * 10000000000000000000 + 3112185765337132699) * 10000000000000000000 + 4441465069940210363) * 10000000000000000000 + 8833134929585372550) * 10000000000000000000 + 7115902496385270673) * 10000000000000000000 + 7907005212933062627) * 10000000000000000000 + 7815942139052076055) * 10000000000000000000 + 2572753711373111122) * 10000000000000000000 + 2033477919482050254) * 10000000000000000000 + 5182608977629150465) _) else 0
def g126D9 (j : Nat) : Nat := if j = 0 then 0x620a390433f else 0
def g126L : Nat → Packing
  | 5 => (11, 4, 5, 0, 0, 7, 0, g126D5)
  | 6 => (87, 3, 5, 0, 0, 12, 0, g126D6)
  | 7 => (62, 2, 5, 0, 0, 13, 0, g126D7)
  | 8 => (19, 1, 5, 0, 0, 11, 0, g126D8)
  | 9 => (1, 0, 5, 0, 0, 1, 0, g126D9)
  | _ => emptyPacking
def g126I : Nat → Nat → Option (Nat × Nat)
  | 6, tag => some (((@OfNat.ofNat _ (23974449865 * 10000000000000000000 + 2049354940947121920) _) >>> (4 * (tag % 27))) &&& 15, 0)
  | 7, tag => some (((@OfNat.ofNat _ (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((183761464 * 10000000000000000000 + 7130081074458228970) * 10000000000000000000 + 5233130216259764688) * 10000000000000000000 + 4541343357136354043) * 10000000000000000000 + 1250587786768546286) * 10000000000000000000 + 1110080215487349817) * 10000000000000000000 + 2253764313311810674) * 10000000000000000000 + 2259435441751515048) * 10000000000000000000 + 6421315309356835257) * 10000000000000000000 + 2190292022697582733) * 10000000000000000000 + 2193713326167239059) * 10000000000000000000 + 7193606307258430938) * 10000000000000000000 + 7388870084477584429) * 10000000000000000000 + 6353688120065299680) * 10000000000000000000 + 1723667687035998746) * 10000000000000000000 + 2030864018523725849) * 10000000000000000000 + 2515910170261258411) * 10000000000000000000 + 9201515116673849174) * 10000000000000000000 + 5069647089343270388) * 10000000000000000000 + 2085071835657274973) * 10000000000000000000 + 6451566766102309539) * 10000000000000000000 + 6151877666297381391) * 10000000000000000000 + 3732256561265958791) * 10000000000000000000 + 6692516274620468598) * 10000000000000000000 + 2710810731354486382) * 10000000000000000000 + 8106023266943699905) * 10000000000000000000 + 2154596876984054369) * 10000000000000000000 + 8477962197327910944) * 10000000000000000000 + 4314446441785915401) * 10000000000000000000 + 6827238111497760700) * 10000000000000000000 + 4235726919696267782) * 10000000000000000000 + 8055896733981437817) * 10000000000000000000 + 1665887318030606856) * 10000000000000000000 + 9760126883636804298) * 10000000000000000000 + 3679601545400263796) * 10000000000000000000 + 5654096266214937666) * 10000000000000000000 + 5454680295063868777) * 10000000000000000000 + 9547915679928997072) * 10000000000000000000 + 8456809212552632636) * 10000000000000000000 + 8600364020892998917) * 10000000000000000000 + 4858468861819126283) * 10000000000000000000 + 2863498238942169500) * 10000000000000000000 + 4752840373058535076) * 10000000000000000000 + 1299949157483458227) * 10000000000000000000 + 5127582338220274513) * 10000000000000000000 + 2471235293778673351) * 10000000000000000000 + 3481648927063644843) * 10000000000000000000 + 7704625280963132850) * 10000000000000000000 + 1895845884644462055) * 10000000000000000000 + 5305318876947898287) * 10000000000000000000 + 1039406553654141397) * 10000000000000000000 + 276502250495683560) * 10000000000000000000 + 1258851619749384889) * 10000000000000000000 + 6880324431615692139) * 10000000000000000000 + 8150695591568707989) * 10000000000000000000 + 8912087003433963577) * 10000000000000000000 + 1594898446535489419) * 10000000000000000000 + 206562263680354105) * 10000000000000000000 + 4237839134250627262) * 10000000000000000000 + 4997641483476186888) * 10000000000000000000 + 9316802715884117903) * 10000000000000000000 + 747584159397582542) * 10000000000000000000 + 6430662164258789445) * 10000000000000000000 + 4085061114764385656) * 10000000000000000000 + 4060771045557263316) * 10000000000000000000 + 6977383507042495525) * 10000000000000000000 + 8990914275023568291) * 10000000000000000000 + 9613819288644068962) * 10000000000000000000 + 4738133121249344129) * 10000000000000000000 + 4316466594072093862) * 10000000000000000000 + 6894634840412452003) * 10000000000000000000 + 4657836999567322892) * 10000000000000000000 + 9927794279042438754) * 10000000000000000000 + 7093880425116935894) * 10000000000000000000 + 5754712547517741597) * 10000000000000000000 + 6051843793328349755) * 10000000000000000000 + 9574941954229703132) * 10000000000000000000 + 1729076552692074607) * 10000000000000000000 + 5477464069576504724) * 10000000000000000000 + 611748154845221687) * 10000000000000000000 + 4490831176816459199) * 10000000000000000000 + 2677804965251927439) * 10000000000000000000 + 9088873279511516414) * 10000000000000000000 + 9425780692870675488) * 10000000000000000000 + 9269591811760862754) * 10000000000000000000 + 4024774823617320028) * 10000000000000000000 + 4681321358520525370) * 10000000000000000000 + 7245373480891063148) * 10000000000000000000 + 9132103377363152124) * 10000000000000000000 + 1313151049049633681) * 10000000000000000000 + 2712981985419315252) * 10000000000000000000 + 2338236902993626651) * 10000000000000000000 + 4642986574116291660) * 10000000000000000000 + 3075320285991199236) * 10000000000000000000 + 7421514258381164806) * 10000000000000000000 + 7679095661709441364) * 10000000000000000000 + 6553809139985774497) * 10000000000000000000 + 9263966683272395170) * 10000000000000000000 + 5670391612867577491) * 10000000000000000000 + 5457150525525458944) _) >>> (7 * (tag % 897))) &&& 127, 0)
  | 8, tag => some (((@OfNat.ofNat _ ((((((((((((((((((((((((((((((((((40 * 10000000000000000000 + 9666721441155813899) * 10000000000000000000 + 5922644786897883617) * 10000000000000000000 + 4960892041808236914) * 10000000000000000000 + 6827094696610221830) * 10000000000000000000 + 5272642998301444679) * 10000000000000000000 + 7051746560877741603) * 10000000000000000000 + 7213554400802943643) * 10000000000000000000 + 6879094196745471070) * 10000000000000000000 + 3973118769997338642) * 10000000000000000000 + 1694039953481204767) * 10000000000000000000 + 5983259592710134334) * 10000000000000000000 + 4737791948238633438) * 10000000000000000000 + 615200236491400468) * 10000000000000000000 + 4167002120829671769) * 10000000000000000000 + 652744202147392595) * 10000000000000000000 + 6792945041847386060) * 10000000000000000000 + 80049493834164384) * 10000000000000000000 + 9756315516980131330) * 10000000000000000000 + 560738279077555834) * 10000000000000000000 + 9686093279887627524) * 10000000000000000000 + 2665237786057912541) * 10000000000000000000 + 6038660034788181836) * 10000000000000000000 + 602137382695594779) * 10000000000000000000 + 465144055476620345) * 10000000000000000000 + 4378176557611050489) * 10000000000000000000 + 2087012248225576947) * 10000000000000000000 + 1977175285802245015) * 10000000000000000000 + 1649603680630962348) * 10000000000000000000 + 1319328949645929125) * 10000000000000000000 + 6889581682000958318) * 10000000000000000000 + 123620976408628937) * 10000000000000000000 + 6416625653767801988) * 10000000000000000000 + 7946334250781942943) * 10000000000000000000 + 9419586305541013504) _) >>> (6 * (tag % 368))) &&& 63, 0)
  | 9, tag => some (((@OfNat.ofNat _ ((((2387151540695 * 10000000000000000000 + 5308789034936463966) * 10000000000000000000 + 9475088284463154862) * 10000000000000000000 + 2708696670563233713) * 10000000000000000000 + 5494817851205747232) _) >>> (5 * (tag % 60))) &&& 31, 0)
  | _, _ => none
def g126 : Forest := ⟨126, 9, fun i => (g126Y[i]?).getD (0,0), g126C, [[]], g126L, g126I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5n0 : block g126 5 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5n2 : block g126 5 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5n4 : block g126 5 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5n6 : block g126 5 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5n8 : block g126 5 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P5n10 : block g126 5 10 1 = true := by decide +kernel
theorem g126B5 : block g126 5 0 11 = true := (@block_merge g126 5 0 6 5 (@block_merge g126 5 0 2 4 g126P5n0 (@block_merge g126 5 2 2 2 g126P5n2 g126P5n4)) (@block_merge g126 5 6 2 3 g126P5n6 (@block_merge g126 5 8 2 1 g126P5n8 g126P5n10)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n0 : block g126 6 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n2 : block g126 6 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n4 : block g126 6 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n6 : block g126 6 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n8 : block g126 6 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n10 : block g126 6 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n12 : block g126 6 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n14 : block g126 6 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n16 : block g126 6 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n18 : block g126 6 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n20 : block g126 6 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n22 : block g126 6 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n24 : block g126 6 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n26 : block g126 6 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n28 : block g126 6 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n30 : block g126 6 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n32 : block g126 6 32 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n34 : block g126 6 34 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n36 : block g126 6 36 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n38 : block g126 6 38 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n40 : block g126 6 40 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n42 : block g126 6 42 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n44 : block g126 6 44 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n46 : block g126 6 46 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n48 : block g126 6 48 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n50 : block g126 6 50 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n52 : block g126 6 52 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n54 : block g126 6 54 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n56 : block g126 6 56 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n58 : block g126 6 58 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n60 : block g126 6 60 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n62 : block g126 6 62 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n64 : block g126 6 64 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n66 : block g126 6 66 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n68 : block g126 6 68 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n70 : block g126 6 70 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n72 : block g126 6 72 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n74 : block g126 6 74 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n76 : block g126 6 76 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n78 : block g126 6 78 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n80 : block g126 6 80 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n82 : block g126 6 82 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n84 : block g126 6 84 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P6n86 : block g126 6 86 1 = true := by decide +kernel
theorem g126B6 : block g126 6 0 87 = true := (@block_merge g126 6 0 44 43 (@block_merge g126 6 0 22 22 (@block_merge g126 6 0 10 12 (@block_merge g126 6 0 4 6 (@block_merge g126 6 0 2 2 g126P6n0 g126P6n2) (@block_merge g126 6 4 2 4 g126P6n4 (@block_merge g126 6 6 2 2 g126P6n6 g126P6n8))) (@block_merge g126 6 10 6 6 (@block_merge g126 6 10 2 4 g126P6n10 (@block_merge g126 6 12 2 2 g126P6n12 g126P6n14)) (@block_merge g126 6 16 2 4 g126P6n16 (@block_merge g126 6 18 2 2 g126P6n18 g126P6n20)))) (@block_merge g126 6 22 10 12 (@block_merge g126 6 22 4 6 (@block_merge g126 6 22 2 2 g126P6n22 g126P6n24) (@block_merge g126 6 26 2 4 g126P6n26 (@block_merge g126 6 28 2 2 g126P6n28 g126P6n30))) (@block_merge g126 6 32 6 6 (@block_merge g126 6 32 2 4 g126P6n32 (@block_merge g126 6 34 2 2 g126P6n34 g126P6n36)) (@block_merge g126 6 38 2 4 g126P6n38 (@block_merge g126 6 40 2 2 g126P6n40 g126P6n42))))) (@block_merge g126 6 44 22 21 (@block_merge g126 6 44 10 12 (@block_merge g126 6 44 4 6 (@block_merge g126 6 44 2 2 g126P6n44 g126P6n46) (@block_merge g126 6 48 2 4 g126P6n48 (@block_merge g126 6 50 2 2 g126P6n50 g126P6n52))) (@block_merge g126 6 54 6 6 (@block_merge g126 6 54 2 4 g126P6n54 (@block_merge g126 6 56 2 2 g126P6n56 g126P6n58)) (@block_merge g126 6 60 2 4 g126P6n60 (@block_merge g126 6 62 2 2 g126P6n62 g126P6n64)))) (@block_merge g126 6 66 10 11 (@block_merge g126 6 66 4 6 (@block_merge g126 6 66 2 2 g126P6n66 g126P6n68) (@block_merge g126 6 70 2 4 g126P6n70 (@block_merge g126 6 72 2 2 g126P6n72 g126P6n74))) (@block_merge g126 6 76 6 5 (@block_merge g126 6 76 2 4 g126P6n76 (@block_merge g126 6 78 2 2 g126P6n78 g126P6n80)) (@block_merge g126 6 82 2 3 g126P6n82 (@block_merge g126 6 84 2 1 g126P6n84 g126P6n86))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n0 : block g126 7 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n2 : block g126 7 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n4 : block g126 7 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n6 : block g126 7 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n8 : block g126 7 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n10 : block g126 7 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n12 : block g126 7 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n14 : block g126 7 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n16 : block g126 7 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n18 : block g126 7 18 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n20 : block g126 7 20 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n22 : block g126 7 22 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n24 : block g126 7 24 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n26 : block g126 7 26 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n28 : block g126 7 28 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n30 : block g126 7 30 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n32 : block g126 7 32 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n34 : block g126 7 34 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n36 : block g126 7 36 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n38 : block g126 7 38 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n40 : block g126 7 40 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n42 : block g126 7 42 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n44 : block g126 7 44 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n46 : block g126 7 46 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n48 : block g126 7 48 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n50 : block g126 7 50 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n52 : block g126 7 52 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n54 : block g126 7 54 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n56 : block g126 7 56 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n58 : block g126 7 58 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7n60 : block g126 7 60 2 = true := by decide +kernel
theorem g126B7 : block g126 7 0 62 = true := (@block_merge g126 7 0 30 32 (@block_merge g126 7 0 14 16 (@block_merge g126 7 0 6 8 (@block_merge g126 7 0 2 4 g126P7n0 (@block_merge g126 7 2 2 2 g126P7n2 g126P7n4)) (@block_merge g126 7 6 4 4 (@block_merge g126 7 6 2 2 g126P7n6 g126P7n8) (@block_merge g126 7 10 2 2 g126P7n10 g126P7n12))) (@block_merge g126 7 14 8 8 (@block_merge g126 7 14 4 4 (@block_merge g126 7 14 2 2 g126P7n14 g126P7n16) (@block_merge g126 7 18 2 2 g126P7n18 g126P7n20)) (@block_merge g126 7 22 4 4 (@block_merge g126 7 22 2 2 g126P7n22 g126P7n24) (@block_merge g126 7 26 2 2 g126P7n26 g126P7n28)))) (@block_merge g126 7 30 16 16 (@block_merge g126 7 30 8 8 (@block_merge g126 7 30 4 4 (@block_merge g126 7 30 2 2 g126P7n30 g126P7n32) (@block_merge g126 7 34 2 2 g126P7n34 g126P7n36)) (@block_merge g126 7 38 4 4 (@block_merge g126 7 38 2 2 g126P7n38 g126P7n40) (@block_merge g126 7 42 2 2 g126P7n42 g126P7n44))) (@block_merge g126 7 46 8 8 (@block_merge g126 7 46 4 4 (@block_merge g126 7 46 2 2 g126P7n46 g126P7n48) (@block_merge g126 7 50 2 2 g126P7n50 g126P7n52)) (@block_merge g126 7 54 4 4 (@block_merge g126 7 54 2 2 g126P7n54 g126P7n56) (@block_merge g126 7 58 2 2 g126P7n58 g126P7n60)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n0 : block g126 8 0 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n2 : block g126 8 2 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n4 : block g126 8 4 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n6 : block g126 8 6 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n8 : block g126 8 8 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n10 : block g126 8 10 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n12 : block g126 8 12 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n14 : block g126 8 14 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n16 : block g126 8 16 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P8n18 : block g126 8 18 1 = true := by decide +kernel
theorem g126B8 : block g126 8 0 19 = true := (@block_merge g126 8 0 10 9 (@block_merge g126 8 0 4 6 (@block_merge g126 8 0 2 2 g126P8n0 g126P8n2) (@block_merge g126 8 4 2 4 g126P8n4 (@block_merge g126 8 6 2 2 g126P8n6 g126P8n8))) (@block_merge g126 8 10 4 5 (@block_merge g126 8 10 2 2 g126P8n10 g126P8n12) (@block_merge g126 8 14 2 3 g126P8n14 (@block_merge g126 8 16 2 1 g126P8n16 g126P8n18))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P9n0 : block g126 9 0 1 = true := by decide +kernel
theorem g126B9 : block g126 9 0 1 = true := g126P9n0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126T : checkedTables g126 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g126 0 0 0 = true)
  · exact (rfl : block g126 1 0 0 = true)
  · exact (rfl : block g126 2 0 0 = true)
  · exact (rfl : block g126 3 0 0 = true)
  · exact (rfl : block g126 4 0 0 = true)
  · exact g126B5
  · exact g126B6
  · exact g126B7
  · exact g126B8
  · exact g126B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126G : graphValid g126 (boundsBefore K124) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low126 : Lower true (varsX 126) (graphGoal 126) 10 := lower_forest (g:=g126) (i:=0) (hints:=17962032) (before_sound K124 V124) g126G g126T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def edgeSignature : Sig := (@OfNat.ofNat _ ((((((((134 * 10000000000000000000 + 780792682084854853) * 10000000000000000000 + 1182951341500391103) * 10000000000000000000 + 3032393635432514614) * 10000000000000000000 + 4019470151009129982) * 10000000000000000000 + 842281237573860900) * 10000000000000000000 + 6934397793961739058) * 10000000000000000000 + 8714172253467074256) * 10000000000000000000 + 1909302395867426304) _)
theorem edgeProper : proper edgeSignature := by unfold proper; decide +kernel
def target (x : Fin 7 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[
  ⟨.or, [5, 6]⟩,
  ⟨.or, [3, 6]⟩,
  ⟨.or, [0, 1]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.or, [2, 10]⟩,
  ⟨.or, [1, 3]⟩,
  ⟨.or, [2, 12]⟩,
  ⟨.and, [7, 13]⟩,
  ⟨.and, [8, 9]⟩,
  ⟨.and, [4, 11]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.or, [16, 17]⟩], 18⟩
theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 7 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel
theorem witnessSize : smallCircuit.gates.length = 12 := rfl

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim

def sevenInputs : List Sig := vars 127
def sampleSeven (r : Row) (i : Fin 7) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 7 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r edgeSignature = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 7) : Row := Fin.ofNat 512 (1 <<< ([3, 3, 4, 0, 0, 1, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 7) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 3, 4, 0, 0, 1, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 7, bit (lowRow i) edgeSignature ≠ bit (highRow i) edgeSignature) ∧
    (∀ i j : Fin 7, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true edgeSignature k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = edgeSignature := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 edgeSignature = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) edgeProper
    (out.resolve_right (fun h => h edgeProper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 7, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort
    (lower : Impossible true edgeSignature 10 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 7 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 7 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 12 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,(by simpa only [witnessSize] using big),witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim

def toMinor : List Move := ([16, 33, 99, 100, 101] : List Nat).map swapRows ++ fixRows 4 0
def removed : List (Sig × Row × Row) := [(sevenInputs.getD 2 zero, 16, 20)]
theorem restricted : Lower true sevenInputs edgeSignature 11 := by
  have h := lift_ok (u := true) (ms := toMinor) (T := edgeSignature) (raw := sevenInputs)
    (base := varsX 126) (G := graphGoal 126) (xs := removed)
    (by decide +kernel) edgeProper (proper_of _ (by decide +kernel)) low126
  exact h

theorem shortImpossible : Impossible true edgeSignature 10 sevenInputs.toFinset := by
  intro k small run
  have steps := list_run run sevenInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper edgeProper)
    steps (sevenInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := restricted q bank built hit
  omega

end PEqualNP.Outside.L_meta_121900_aux.SmallCertificate

namespace PEqualNP.Outside.L_meta_121900_aux.Seven

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_121900_aux.SmallCertificate

abbrev target := PEqualNP.Outside.L_meta_121900_aux.SmallCertificate.target

theorem smallMonotonize (s : ℕ) (h : HasCircuitSize 7 target s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧
      ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = target x := by
  obtain ⟨C, fit, size, computes⟩ := h
  obtain ⟨gs, out, legal, length, evaluates⟩ :=
    PEqualNP.Outside.L_meta_121900_aux.SmallCertificate.replaceShort PEqualNP.Outside.L_meta_121900_aux.SmallCertificate.shortImpossible
      C.gates C.output (fun g hg => by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using fit g hg) computes
  refine ⟨⟨gs, out⟩, ?_, length.trans size, evaluates⟩
  intro g hg
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using legal g hg

end PEqualNP.Outside.L_meta_121900_aux.Seven

namespace PEqualNP.Outside.L_meta_121900_aux.Twin

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def quotientInput (x : Fin 8 → Bool) (i : Fin 7) : Bool :=
  [x 0, x 1, x 2, x 3, x 4, x 5, x 6 || x 7].getD i.val false

def wire (i : ℕ) : ℕ :=
  if i < 7 then [0, 1, 2, 3, 4, 5, 8].getD i 0 else i + 2

def remapGate (g : Gate) : Gate := ⟨g.op, g.inputs.map wire⟩

def expand (c : Circuit) : Circuit := ⟨⟨.or, [6,7]⟩ :: c.gates.map remapGate, wire c.output⟩

theorem expand_size (c : Circuit) : (expand c).size = c.size + 1 := by simp [expand, Circuit.size]

theorem expand_mono (c : Circuit) (hc : Monotone2 c) : Monotone2 (expand c) := by
  intro g h
  change g ∈ (⟨.or, [6,7]⟩ : Gate) :: c.gates.map remapGate at h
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
  let b := advance (List.ofFn x) ⟨.or,[6,7]⟩
  have ha : a.length = 7 := by simp [a]
  have hb : b.length = 9 := by simp [b,advance]
  have init_small : ∀ (z : Fin 8 → Bool) (i : Fin 7),
      (advance (List.ofFn z) ⟨.or, [6,7]⟩).getD (wire i.val) false =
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
def large : (Fin 8 → Bool) → Bool := edgeFn [0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7]
def small : (Fin 7 → Bool) → Bool := edgeFn [0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6]
def project : Fin 8 → Fin 7 := ![0,1,2,3,4,5,6,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem restriction : ∀ x : Fin 7 → Bool,
    large (Function.update (x ∘ project) 7 false) = small x := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem expansion : ∀ x : Fin 8 → Bool, small (quotientInput x) = large x := by decide +kernel

theorem depends : ∃ x : Fin 8 → Bool, large (Function.update x 7 (!x 7)) ≠ large x := by
  refine ⟨fun i => decide (i = 1), ?_⟩
  decide +kernel

theorem nonconstant : ∃ x y : Fin 8 → Bool,
    large (Function.update x 7 false) ≠ large (Function.update y 7 false) := by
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
    have h := PEqualNP.Outside.L_meta_121900_aux.GateRestriction.one_gate_at 7 large 7 false t depends nonconstant hc
    obtain ⟨Q,hq,hs,he⟩ := PEqualNP.Outside.L_meta_121900_aux.GateRestriction.relabel_size project _ _ h
    obtain ⟨D,hm,hl,hev⟩ := sm t ⟨Q,hq,hs,fun x => (he x).trans (restriction x)⟩
    refine ⟨expand D, expand_mono D hm, ?_, ?_⟩
    · rw [expand_size]; omega
    · intro x
      exact ((expand_eval D x).trans (hev (quotientInput x))).trans (expansion x)

end PEqualNP.Outside.L_meta_121900_aux.Twin

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_121900_aux.Twin in
theorem PEqualNP.Outside.L_meta_121900 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o legal _ computes
  have h : HasCircuitSize 8 large gates.length := by
    refine ⟨⟨gates, o⟩, ?_, le_rfl, computes⟩
    intro g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using legal g hg
  obtain ⟨D, hm, hs, hd⟩ := transfer PEqualNP.Outside.L_meta_121900_aux.Seven.smallMonotonize gates.length h
  refine ⟨D.gates, D.output, ?_, hs, hd⟩
  intro g hg
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm g hg
