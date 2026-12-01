import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116477_aux.GateRestriction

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
end PEqualNP.Outside.L_meta_116477_aux.GateRestriction

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits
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
lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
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
lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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

lemma extract {u target} (gs : List Gate) (w : List Sig)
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

lemma b_read (i) (w : List Sig) (j : Nat) :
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

lemma execute_bits (gs : List Gate) (i) (w : List Sig)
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

def inputs : List Sig := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000]
def graph : Sig := 0xffffffffffffffffffffffffffeaeae8fffefefcfffafaf8ffeeeeecffeaeae8ffffffffffffffffffffffffffeaeae8fffefefcfffafaf8ffeeeeecffeaeae8
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 1 && x 5) || (x 2 && x 6) || (x 3 && x 4) || (x 5 && x 7) || (x 6 && x 7)
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl

theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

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

end PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.FiveInputBounds

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 512

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 256 := ((x >>> 256) ^^^ x).setWidth 256
def cuts (ws : List W) : BitVec 256 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 256) ++ (0 : BitVec 256)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 256) (w : W) : Prop :=
  w.getLsbD (256+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 256) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 256+i.val < 512 := by omega
  have hi' : i.val < 512 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 256) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 256)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_mono {av av' : Finset W} (sub : av ⊆ av') {x : W} (h : holds av x) :
    holds av' x :=
  h.imp_right (Or.imp_right fun ⟨a,ha,e⟩ => ⟨a,sub ha,e⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 512 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 512)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

def ins_fffefee8 : List W := [0xfc0fc0fff03f03f03ffc0ffffc0fc0fc0fc0fc0fc0fc0fff03f03f03ffc0fff2082082082082082082082082082082082082082082082082082082082082082, 0xf000fff03ffc003ffc0fff03ffff000fff000fff000fff03ffc003ffc0fff03f4104104104104104104104104104104104104104104104104104104104104104, 0xffff00003fffffc0000ffffc0ffffff000000ffffff00003fffffc0000ffffc08208208208208208208208208208208208208208208208208208208208208208, 0x3ffffffffff000000ffffffffffff00000000003ffffffffff0000000410410410410410410410410410410410410410410410410410410410410410, 0xffffffffc0000000000000000ffffffffffffffffffffffc00000000000000000820820820820820820820820820820820820820820820820820820820820820]

theorem spec_fffefee8 : ∀ j : Fin 512, Nat.testBit 0xfffefee8 (∑ i : Fin 5, if (ins_fffefee8.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel

def SignedBuild (k : ℕ) (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ build basicOps z k av ∨ build basicOps (~~~z) k av

theorem sb_zero {av : Finset W} {z : W} (h : holds av z) : SignedBuild 0 av z := by
  rcases h with h | h | ⟨a,ha,rfl | rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ha))
  · exact .inr (.inr (.inr (by simpa only [BitVec.not_not,build] using ha)))

theorem sb_wait {av : Finset W} {z : W} {k : ℕ} (h : SignedBuild k av z) :
    SignedBuild (k+1) av z :=
  h.imp_right (Or.imp_right (Or.imp .inl .inl))

theorem sb_le {av : Finset W} {z : W} {k l : ℕ} (hkl : k ≤ l) (h : SignedBuild k av z) :
    SignedBuild l av z := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact sb_wait ih

theorem sb_step {av : Finset W} {t a b z : W} {k : ℕ} (ha : a ∈ av) (hb : b ∈ av)
    (hne : a ≠ b) (hz : z ∈ basicOps a b) (h : SignedBuild k (insert z av) t) :
    SignedBuild (k+1) av t :=
  h.imp_right (Or.imp_right (Or.imp (.inr ⟨a,ha,b,hb,hne,z,hz,·⟩) (.inr ⟨a,ha,b,hb,hne,z,hz,·⟩)))

theorem sb_advance {av : Finset W} {z t : W} {k : ℕ} (hz : reachable av z)
    (next : ∀ av' : Finset W, av ⊆ av' → holds av' z → SignedBuild k av' t) :
    SignedBuild (k+1) av t := by
  rcases hz with h | ⟨a,ha,b,hb,hn,w,hw,ok⟩
  · exact sb_wait (next av (fun _ h => h) h)
  · exact sb_step ha hb hn hw (next (insert w av) (fun _ h => Finset.mem_insert_of_mem h) ok)

theorem mem_ops_reach {av : Finset W} {x y z : W} (hx : holds av x) (hy : holds av y)
    (hz : z ∈ basicOps x y) : reachable av z := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact and_reach hx hy
  · exact or_reach hx hy
  · exact and_reach hx (holds_not hy)
  · exact and_reach hy (holds_not hx)

set_option maxRecDepth 5000 in
theorem mem_ops_zero {av : Finset W} {x y z : W} (hx : holds av x) (hy : holds av y)
    (hzero : x = 0 ∨ y = 0) (hz : z ∈ basicOps x y) : holds av z := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
  have hc : holds av (0 : W) := .inl rfl
  have absorb (v : W) : v &&& (~~~(0 : W)) = v := by
    exact (congrArg (fun u : W => v &&& u) (BitVec.not_zero (n := 512))).trans BitVec.and_allOnes
  rcases hzero with rfl | rfl <;> rcases hz with rfl|rfl|rfl|rfl <;>
    first | rwa [absorb] | simp_all

theorem live_transport {f : W → W} (hm : ∀ a b z, z ∈ basicOps a b → f z ∈ basicOps (f a) (f b))
    {g : W} {k : ℕ} {s av : Finset W} (run : live basicOps g k s)
    (hav : ∀ w ∈ s, holds av (f w)) : SignedBuild k av (f g) := by
  induction k generalizing s av with
  | zero =>
      change s = {g} at run
      exact sb_zero (hav g (by simp [run]))
  | succ k ih =>
      rcases run with skip | ⟨a,ha,b,hb,hn,z,hz,hout,r,he,tail⟩
      · exact sb_wait (ih skip hav)
      · apply sb_advance (mem_ops_reach (hav a ha) (hav b hb) (hm a b z hz))
        intro av' sub ok
        apply ih tail
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hr
        · exact ok
        · exact holds_mono sub (hav u (by simp [he,hr]))

theorem live_transport_save {f : W → W}
    (hm : ∀ a b z, z ∈ basicOps a b → f z ∈ basicOps (f a) (f b))
    {g p : W} {k : ℕ} {s av : Finset W} (run : live basicOps g k s)
    (hp : p ∈ s) (hpg : p ≠ g) (hzero : f p = 0)
    (hav : ∀ w ∈ s, holds av (f w)) : SignedBuild (k-1) av (f g) := by
  induction k generalizing s av with
  | zero =>
      change s = {g} at run
      exact False.elim (hpg (by simpa [run] using hp))
  | succ k ih =>
      simp only [Nat.add_sub_cancel] at *
      rcases run with skip | ⟨a,ha,b,hb,hn,z,hz,hout,r,he,tail⟩
      · exact sb_le (Nat.sub_le _ _) (ih skip hp hav)
      · have mapped := hm a b z hz
        have inOld : ∀ u ∈ r, holds av (f u) := fun u hu => hav u (by simp [he,hu])
        by_cases touches : p = a ∨ p = b
        · have zz : f a = 0 ∨ f b = 0 := touches.elim (fun h => .inl (h ▸ hzero)) (fun h => .inr (h ▸ hzero))
          have collapsed := mem_ops_zero (hav a ha) (hav b hb) zz mapped
          apply live_transport hm tail
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hr
          · exact collapsed
          · exact inOld u hr
        · have pr : p ∈ r := by
            rw [he] at hp
            simpa [Finset.mem_insert, touches, not_or.mp touches |>.1, not_or.mp touches |>.2] using hp
          have pt : p ∈ insert z r := Finset.mem_insert_of_mem pr
          have pos : 0 < k := by
            by_contra! hk
            have eq : k = 0 := by omega
            subst k
            change insert z r = {g} at tail
            exact hpg (by simpa [tail] using pt)
          have cost : (k-1)+1 = k := by omega
          rw [← cost]
          apply sb_advance (mem_ops_reach (hav a ha) (hav b hb) mapped)
          intro av' sub ok
          apply ih tail pt
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hr
          · exact ok
          · exact holds_mono sub (inOld u hr)

def k4inputs : List W := [0x7c1ff83fff83e0f83ff07fff07c1f07fe0fffe0f83e0ffc1fffc1f07c1ff83ff0842108421084210842108421084210842108421084210842108421084210842, 0x7fe0ffc1fffc00ffc1ff83fff801ff83ff07fff003ff07fe0fffe007fe0ffc1f1084210842108421084210842108421084210842108421084210842108421084, 0x8000fffe0fffff0001fffc1ffffe0003fff83ffffc0007fff07ffff8000fffe02108421084210842108421084210842108421084210842108421084210842108, 0xffff00000ffffffffe00001ffffffffc00003ffffffff800007ffffffff000004210842108421084210842108421084210842108421084210842108421084210]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
theorem k4exact : search 6 k4inputs = false := by decide +kernel

def vinput (i : Fin 5) : W := ins_fffefee8.getD i.val 0

def pairIx : Fin 5 → List ℕ := ![[12, 14, 15, 16, 17, 30, 32, 33, 34, 35, 42, 44, 45, 46, 47, 54, 56, 57, 58, 59, 72, 74, 75, 76, 77, 84, 86, 87, 88, 89, 96, 98, 99, 100, 101, 108, 110, 111, 112, 113, 120, 122, 123, 124, 125, 132, 134, 135, 136, 137, 144, 146, 147, 148, 149],
[6, 7, 9, 10, 11, 24, 25, 27, 28, 29, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 66, 67, 69, 70, 71, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 132, 133, 135, 136, 137, 138, 139, 141, 142, 143],
[0, 1, 2, 4, 5, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 108, 109, 110, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 130, 131],
[0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107],
[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64]]

def sourceRow (i : Fin 5) (j : Fin 512) : Fin 512 :=
  ⟨((if j.val < 256 then 0 else 256) + (pairIx i).getD ((j.val % 256) % 55) 0) % 512,
    Nat.mod_lt _ (by decide)⟩

def restriction (i : Fin 5) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun k : Fin 512 => w[(sourceRow i k).val]))).cast List.length_ofFn

theorem restriction_bit (i : Fin 5) (w : W) (j : ℕ) (hj : j < 512) :
    (restriction i w)[j] = w[(sourceRow i ⟨j, hj⟩).val] := by
  rw [← BitVec.getLsbD_eq_getElem hj]
  simp only [restriction, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dite_true, Option.getD_some]

theorem restriction_not (i : Fin 5) (u : W) : restriction i (~~~u) = ~~~restriction i u :=
  BitVec.eq_of_getElem_eq fun j hj => by simp only [restriction_bit, BitVec.getElem_not]

theorem restriction_ops (i : Fin 5) (a b z : W) (hz : z ∈ basicOps a b) :
    restriction i z ∈ basicOps (restriction i a) (restriction i b) := by
  have hand (u v : W) : restriction i (u &&& v) = (restriction i u &&& restriction i v) :=
    BitVec.eq_of_getElem_eq fun j hj => by simp only [restriction_bit, BitVec.getElem_and]
  have hor (u v : W) : restriction i (u ||| v) = (restriction i u ||| restriction i v) :=
    BitVec.eq_of_getElem_eq fun j hj => by simp only [restriction_bit, BitVec.getElem_or]
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl <;> simp [hand, hor, restriction_not]

def remaining (i : Fin 5) : List W :=
  ((List.finRange 5).filter (· != i)).map fun j => restriction i (vinput j)

set_option maxRecDepth 8000 in
theorem projected_input : ∀ i : Fin 5, restriction i (vinput i) = 0 := by decide +kernel
set_option maxRecDepth 8000 in
theorem projected_goal : ∀ i : Fin 5, restriction i goal = goal := by decide +kernel

set_option maxRecDepth 8000 in
theorem remaining_nd : ∀ i : Fin 5, (remaining i).Nodup := by decide +kernel

set_option maxRecDepth 8000 in
theorem remaining_same : ∀ i : Fin 5, remaining i = k4inputs := by decide +kernel

theorem remaining_reject (i : Fin 5) : search 6 (remaining i) = false := by
  rw [remaining_same]
  exact k4exact

set_option maxRecDepth 8000 in
theorem input_index : ∀ w ∈ ins_fffefee8, ∃ i : Fin 5, vinput i = w := by
  intro w hw
  simp only [ins_fffefee8, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩

theorem restricted_available : ∀ i j : Fin 5, holds (remaining i).toFinset (restriction i (vinput j)) := by
  intro i j
  by_cases h : i = j
  · subst j
    exact Or.inl (projected_input i)
  · right; right
    exact ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, by simp [Ne.symm h],rfl⟩), Or.inl rfl⟩

def changes (w : W) (r : Fin 256) : Bool :=
  w.getLsbD (256+r.val) != w.getLsbD r.val

set_option maxRecDepth 8000 in
theorem separating_pair : ∀ i j : Fin 5, i ≠ j → ∀ op : Fin 4, ∃ r : Fin 256,
    changes ((ops (vinput i) (vinput j)).getD op.val 0) r = false ∧
    ∀ q : Fin 5, q ≠ i → changes (vinput q) r = false := by decide +kernel

theorem index_of_op (a b z : W) (hz : z ∈ basicOps a b) :
    ∃ o : Fin 4, (ops a b).getD o.val 0 = z := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩

theorem unchanged (w : W) (r : Fin 256) (h : changes w r = false) : ¬ differs r w := by
  simpa [changes, differs] using h

theorem input_not_goal : ∀ i : Fin 5, vinput i ≠ goal ∧ vinput i ≠ ~~~goal := by decide +kernel

theorem goal_changes : ∀ k : Fin 256, differs k goal ∧ differs k (~~~goal) := by
  unfold differs
  decide +kernel

theorem restricted_new (i j : Fin 5) (z : W) (hz : z ∈ basicOps (vinput i) (vinput j)) :
    holds (remaining i).toFinset (restriction i z) := by
  exact mem_ops_zero (restricted_available i i) (restricted_available i j)
    (Or.inl (projected_input i))
    (restriction_ops i _ _ _ hz)

theorem raw_present {t : W} (ht : t = goal ∨ t = ~~~goal) (i j : Fin 5) (hij : i ≠ j)
    {z : W} (hz : z ∈ basicOps (vinput i) (vinput j)) (rest : Finset W)
    (hsub : rest ⊆ ins_fffefee8.toFinset)
    (h : live basicOps t 7 (insert z rest)) : vinput i ∈ rest := by
  obtain ⟨o, ho⟩ := index_of_op _ _ _ hz
  obtain ⟨r, hrz, hrq⟩ := separating_pair i j hij o
  rw [ho] at hrz
  have hd : differs r t := by
    rcases ht with rfl|rfl
    · exact (goal_changes r).1
    · exact (goal_changes r).2
  obtain ⟨w, hw, hdw⟩ := live_separates (differs r) hd (ops_differs r) h
  rcases Finset.mem_insert.mp hw with rfl|hw
  · exact False.elim (unchanged _ _ hrz hdw)
  · obtain ⟨q,rfl⟩ := input_index _ (List.mem_toFinset.mp (hsub hw))
    by_contra hn
    have qi : q ≠ i := by intro eq; exact hn (eq ▸ hw)
    exact unchanged _ _ (hrq q qi) hdw

set_option maxRecDepth 4000 in
theorem projected_impossible (i : Fin 5) (t : W) (ht : t = goal ∨ t = ~~~goal)
    (h : SignedBuild 6 (remaining i).toFinset (restriction i t)) : False := by
  have ne : goal ≠ 0 ∧ goal ≠ ~~~0 ∧ ~~~goal ≠ 0 ∧ ~~~goal ≠ ~~~0 := by decide +kernel
  have signs : restriction i t = goal ∨ restriction i t = ~~~goal := by
    rcases ht with rfl|rfl
    · exact Or.inl (projected_goal i)
    · exact Or.inr (by rw [restriction_not, projected_goal])
  have opposite : ~~~restriction i t = goal ∨ ~~~restriction i t = ~~~goal := by
    rcases signs with h|h <;> simp [h]
  have no {u : W} (hu : u = goal ∨ u = ~~~goal) (run : build basicOps u 6 (remaining i).toFinset) : False := by
    have hit := search_complete hu 6 (remaining i) (remaining_nd i) run
    exact Bool.noConfusion ((remaining_reject i).symm.trans hit)
  rcases h with c | c | run | run
  · rcases signs with h|h
    · exact ne.1 (h.symm.trans c)
    · exact ne.2.2.1 (h.symm.trans c)
  · rcases signs with h|h
    · exact ne.2.1 (h.symm.trans c)
    · exact ne.2.2.2 (h.symm.trans c)
  · exact no signs run
  · exact no opposite run

theorem no_eight_binary (t : W) (ht : t = goal ∨ t = ~~~goal)
    (run : build basicOps t 8 ins_fffefee8.toFinset) : False := by
  obtain ⟨s, hs, hl⟩ := compress run
  rcases first_live (k := 7) hl with endcase | ⟨a,ha,b,hb,hab,z,hz,_,rest,he,tail⟩
  · have tx : t ∈ s := by simp [endcase]
    obtain ⟨i, hi⟩ := input_index _ (List.mem_toFinset.mp (hs tx))
    rcases ht with rfl|rfl
    · exact (input_not_goal i).1 hi
    · exact (input_not_goal i).2 hi
  · obtain ⟨i, rfl⟩ := input_index _ (List.mem_toFinset.mp (hs ha))
    obtain ⟨j, rfl⟩ := input_index _ (List.mem_toFinset.mp (hs hb))
    have hij : i ≠ j := fun eq => hab (congrArg vinput eq)
    have sub : rest ⊆ ins_fffefee8.toFinset := by
      intro u hu
      exact hs (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
    have keep := raw_present ht i j hij hz rest sub tail
    have pg : vinput i ≠ t := by rcases ht with rfl|rfl; exact (input_not_goal i).1; exact (input_not_goal i).2
    apply projected_impossible i t ht
    apply live_transport_save (restriction_ops i)
      tail (Finset.mem_insert_of_mem keep) pg (projected_input i)
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact restricted_new i j w hz
    · obtain ⟨k,rfl⟩ := input_index _ (List.mem_toFinset.mp (sub hw))
      exact restricted_available i k

end PEqualNP.Outside.L_meta_116477_aux.Seven.FiveInputBounds

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueBounds
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits
open PEqualNP.Outside.L_meta_116477_aux.Seven.FiveInputBounds

theorem convert {T : Sig} {k : Nat} {S : Finset Sig}
    (h : Live true T k S) {av : Finset Sig} (sub : S ⊆ av) : build basicOps T k av := by
  induction h using Live.ind generalizing av with
  | stop hp => exact sub (Finset.mem_singleton_self T)
  | @binary k U a b d hd ha hb hab hf ht ih =>
    have op : bin d a b ∈ basicOps a b := by
      rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [bin,basicOps,ops,BitVec.and_comm]
    apply Or.inr
    refine ⟨a,sub (by simp),b,sub (by simp),hab,bin d a b,op,ih ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (sub (by simp [hw]))

theorem buildLift {T : Sig} {A : Finset Sig} {k l : Nat} (h : k ≤ l)
    (g : build basicOps T k A) : build basicOps T l A := by
  induction h with
  | refl => exact g
  | step _ ih => exact Or.inl ih

theorem packedLower5 : Lower true ins_fffefee8 goal 9 := by
  intro p bank h hit
  have pT : proper goal := by unfold proper; decide +kernel
  have gT : plainWord goal = true := by decide +kernel
  have pR : ins_fffefee8.all plainWord = true := by decide +kernel
  obtain ⟨k,S,hk,run,hs⟩ := reach_live pT gT pR h hit
  by_contra! hlow
  apply no_eight_binary goal (.inl rfl)
  apply buildLift (by omega : k ≤ 8)
  exact convert run (fun w hw => List.mem_toFinset.mpr (hs w hw))

def k5 : Sig := 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8
def packedRow (j : Row) : Row :=
  ⟨(List.range 5 |>.foldl (fun acc q => acc + if bit j (ins_fffefee8.getD q 0) then 2^q else 0) 0) % 512, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4000 in
theorem rowTable : ∀ j : Row, bit (packedRow j) k5 = bit j goal := by decide +kernel

set_option maxRecDepth 4000 in
theorem rowInputs : ∀ q : Fin 5, ∀ j : Row, bit (packedRow j) (inputs.getD q.val 0) = bit j (ins_fffefee8.getD q.val 0) := by decide +kernel

set_option maxRecDepth 12000 in
theorem standardLower5 : Lower true (inputs.take 5) k5 9 := by
  have hT : proper k5 := by unfold proper; decide +kernel
  have hN : plainWord k5=true := by decide +kernel
  have hR : (inputs.take 5).all plainWord =true := by decide +kernel
  have pT : proper goal := by unfold proper; decide +kernel
  have eq : rename packedRow k5 = goal := bit_ext fun j => (bit_rename _ _ _).trans (rowTable j)
  have supp : ∀ a ∈ inputs.take 5, Available true (ins_fffefee8.map observe) (observe (rename packedRow a)) := by
    intro a ha
    have asList : inputs.take 5 = List.ofFn (fun q : Fin 5 => inputs.getD q.val 0) := rfl
    rw [asList, List.mem_ofFn] at ha
    obtain ⟨q,rfl⟩ := ha
    have same : rename packedRow (inputs.getD q.val 0) = ins_fffefee8.getD q.val 0 :=
      bit_ext fun j => (bit_rename _ _ _).trans (rowInputs q j)
    have mem : ∀ q : Fin 5, ins_fffefee8.getD q.val 0 ∈ ins_fffefee8 := by decide +kernel
    rw [same]
    exact Or.inl (List.mem_map_of_mem (mem q))
  simpa using lower_slice hT hN hR pT packedRow eq supp ∅ (by simp) (by simp) 9 packedLower5

theorem packedLower4 : Lower true k4inputs goal 7 := by
  intro p bank h hit
  have pT : proper goal := by unfold proper; decide +kernel
  have gT : plainWord goal = true := by decide +kernel
  have pR : k4inputs.all plainWord = true := by decide +kernel
  obtain ⟨k,S,hk,run,hs⟩ := reach_live pT gT pR h hit
  by_contra! hlow
  have hb := convert run (av := k4inputs.toFinset) (fun w hw => List.mem_toFinset.mpr (hs w hw))
  have hbad := search_complete (Or.inl (Eq.refl goal)) 6 k4inputs (by decide +kernel) (buildLift (by omega : k ≤ 6) hb)
  exact Bool.noConfusion (k4exact.symm.trans hbad)

def k4 : Sig := 0xfee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8
def packedRow4 (j : Row) : Row :=
  ⟨(List.range 4 |>.foldl (fun acc q => acc + if bit j (k4inputs.getD q 0) then 2^q else 0) 0) % 512, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4000 in
theorem rowTable4 : ∀ j : Row, bit (packedRow4 j) k4 = bit j goal := by decide +kernel

set_option maxRecDepth 4000 in
theorem rowInputs4 : ∀ q : Fin 4, ∀ j : Row, bit (packedRow4 j) (inputs.getD q.val 0) = bit j (k4inputs.getD q.val 0) := by decide +kernel

set_option maxRecDepth 12000 in
theorem standardLower4 : Lower true (inputs.take 4) k4 7 := by
  have hT : proper k4 := by unfold proper; decide +kernel
  have hN : plainWord k4=true := by decide +kernel
  have hR : (inputs.take 4).all plainWord =true := by decide +kernel
  have pT : proper goal := by unfold proper; decide +kernel
  have eq : rename packedRow4 k4 = goal := bit_ext fun j => (bit_rename _ _ _).trans (rowTable4 j)
  have supp : ∀ a ∈ inputs.take 4, Available true (k4inputs.map observe) (observe (rename packedRow4 a)) := by
    intro a ha
    have asList : inputs.take 4 = List.ofFn (fun q : Fin 4 => inputs.getD q.val 0) := rfl
    rw [asList, List.mem_ofFn] at ha
    obtain ⟨q,rfl⟩ := ha
    have same : rename packedRow4 (inputs.getD q.val 0) = k4inputs.getD q.val 0 :=
      bit_ext fun j => (bit_rename _ _ _).trans (rowInputs4 q j)
    have mem : ∀ q : Fin 4, k4inputs.getD q.val 0 ∈ k4inputs := by decide +kernel
    rw [same]
    exact Or.inl (List.mem_map_of_mem (mem q))
  simpa using lower_slice hT hN hR pT packedRow4 eq supp ∅ (by simp) (by simp) 7 packedLower4

end PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueBounds

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.TriangleBound
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueBounds PEqualNP.Outside.L_meta_116477_aux.Seven.FiveInputBounds

def k3 : Sig := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8

def blocked (T : Sig) : Nat → List Sig → Bool
  | 0, ws => !ws.contains T
  | k+1, ws => !ws.contains T && ws.all fun a => ws.all fun b =>
      (ops a b).all fun z => blocked T k (z::ws)

theorem blockedSound (T : Sig) (k) (ws : List Sig) (h : blocked T k ws = true) :
    ∀ l ≤ k, ¬build basicOps T l ws.toFinset := by
  induction k generalizing ws with
  | zero =>
    intro l hl; have e : l=0 := by omega
    subst l
    simpa [blocked,build] using h
  | succ k ih =>
    simp only [blocked,Bool.and_eq_true,List.all_eq_true] at h
    intro l le
    induction l with
    | zero => simpa [build] using h.1
    | succ l hl =>
      rintro (prev|⟨a,ha,b,hb,_,z,hz,htail⟩)
      · exact hl (by omega) prev
      · have v := h.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) z (List.mem_toFinset.mp hz)
        exact ih (z::ws) v l (by omega) (by simpa using htail)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem standardLower3 : Lower true (inputs.take 3) k3 4 := by
  intro p bank h hit
  have pT : proper k3 := by unfold proper; decide +kernel
  have gT : plainWord k3 = true := by decide +kernel
  have pR : (inputs.take 3).all plainWord=true := by decide +kernel
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT gT pR h hit
  by_contra! bad
  have no := blockedSound k3 3 (inputs.take 3) (by decide +kernel) k (by omega)
  exact no (convert run (fun w hw => List.mem_toFinset.mpr (sub w hw)))

end PEqualNP.Outside.L_meta_116477_aux.Seven.TriangleBound

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits
def full : Sig := 0xfffffffefffffffefffefffafefeee00fffffffefffffffefffefffafefeee00fffffffefffffffefffefffafefeee00fffffffefffffffefffefffafefeee00
def cols7 : List Sig := inputs.take 7
end PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.ExplicitCircuit
open PEqualNP.CircuitLowerBounds

def upper : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

def target (x : Fin 7 → Bool) : Bool :=
  decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6] : List ℕ).getD (2 * i + 1) 0) false = true)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem upperComputes : ∀ x : Fin 7 → Bool, upper.eval (List.ofFn x) = target x := by decide +kernel

theorem upperLegal : ∀ g ∈ upper.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [upper, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp

theorem upperSize : upper.gates.length = 12 := rfl
end PEqualNP.Outside.L_meta_116477_aux.Seven.ExplicitCircuit

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sample7 (r : Row) (j : Fin 7) := bit r (cols7.getD j.val zero)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sevenTable : ∀ r : Row, bit r full = PEqualNP.Outside.L_meta_116477_aux.Seven.ExplicitCircuit.target (sample7 r) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sevenList : List.ofFn (fun i : Fin 7 => cols7.getD i.val zero) = cols7 := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sevenSampled (r : Row) : List.ofFn (sample7 r) = cols7.map (bit r) := by
  rw [←sevenList,List.map_ofFn]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem eval7 (C : Circuit) (h : FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates cols7).getD i zero) =
      (C.wires (List.ofFn (sample7 r))).getD i false := by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem binaryLower (low : Lower true cols7 full 11) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = PEqualNP.Outside.L_meta_116477_aux.Seven.ExplicitCircuit.target x) :
    11 ≤ C.gates.countP (fun g => !isNot g) := by
  classical
  have goalEq : (execute C.gates cols7).getD C.output zero = full := by
    apply bit_ext
    intro r
    exact (eval7 C legal C.output r).trans ((computes (sample7 r)).trans (sevenTable r).symm)
  have rep := get_rep (u:=true) (execute C.gates cols7) C.output
  rw [goalEq] at rep
  unfold PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits.Repr at rep
  have pg : bit 0 full = false := by decide +kernel
  have pfull : proper full := by unfold proper; decide +kernel
  rw [nrm_id pg] at rep
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates cols7 legal (by simp) pfull (rep.resolve_right (fun h => h pfull))
  have plain : cols7.all plainWord = true := by decide +kernel
  rw [nrm_map plain] at sub
  have rs := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have hs : supply true (cols7.map observe) ((S.toList.map observe).map (restrictRows (id : Row → Row))) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact Or.inl (List.mem_map_of_mem (sub _ (Finset.mem_toList.mp ha)))
  have b := projected_bound (id : Row → Row) rs (observe_proper pfull) Reach.start hs (L:=11) low
  omega
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem gateLower (low : Lower true cols7 full 11) (C : Circuit) (legal : FanInTwo C)
    (negUsed : ∃ g ∈ C.gates, g.op = GateOp.not)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = PEqualNP.Outside.L_meta_116477_aux.Seven.ExplicitCircuit.target x) :
    12 ≤ C.gates.length := by
  obtain ⟨g,hg,ng⟩ := negUsed
  have hc := binaryLower low C legal computes
  by_contra! h
  have all := (List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length (by omega : C.gates.length ≤ C.gates.countP (fun g => !isNot g)))) g hg
  simp [isNot,ng] at all

end PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.GraphSymmetry
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits
abbrev T := PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full
abbrev ws0 := PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7

def low (s : Fin 1) : Sig :=
  match s.val with
  | _ => 0x22222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222

def high (s : Fin 1) : Sig :=
  match s.val with
  | _ => 0x44444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444

def shiftN (s : Fin 1) : Nat :=
  match s.val with
  | _ => 1

def groupSize : Nat := 1
def codes : Array Nat := #[0]

def decode : Nat → Nat → List (Fin 1)
  | 0, _ => []
  | n+1, code =>
    if code = 0 then [] else
      ⟨((code % 32 - 1) % 1), Nat.mod_lt _ (by decide)⟩ :: decode n (code / 32)

def plan (p : Fin groupSize) := decode 6 (codes[p.val]?.getD 0)

def stepWord (s : Fin 1) (w : Sig) : Sig :=
  (w &&& ~~~(low s ||| high s)) ||| ((w >>> shiftN s) &&& low s) |||
    ((w <<< shiftN s) &&& high s)

def stepRow (s : Fin 1) (r : Row) : Row :=
  if bit r (low s) then ⟨(shiftN s + r.val) % 512, Nat.mod_lt _ (by decide)⟩
  else if bit r (high s) then ⟨r.val - shiftN s, by have := r.isLt; omega⟩ else r

def permWord (p : Fin groupSize) (w : Sig) : Sig :=
  (plan p).foldl (fun v s => stepWord s v) w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem stepChecks : ∀ s : Fin 1, ∀ r : Row,
    (bit r (low s) = true → bit r (high s) = false ∧ shiftN s + r.val < 512) ∧
    (bit r (high s) = true → shiftN s ≤ r.val) ∧ stepRow s (stepRow s r) = r := by
  decide +kernel

theorem stepEq (s : Fin 1) (w : Sig) : stepWord s w = rename (stepRow s) w := by
  apply bit_ext
  intro r
  rw [bit_rename]
  obtain ⟨safeL,safeH,inv⟩ := stepChecks s r
  cases hL : bit r (low s)
  · cases hH : bit r (high s)
    · simp [bit] at hL hH
      simp only [bit]
      simp [stepWord,stepRow,bit,hL,hH,r.isLt, BitVec.getLsbD_or, BitVec.getLsbD_and]
    · have cut := safeH hH
      have left : r.val - shiftN s < 512 := Nat.lt_of_le_of_lt (Nat.sub_le ..) r.isLt
      simp [bit] at hL hH
      simp only [bit]
      simp [stepWord,stepRow,bit,hL,hH,r.isLt, Nat.not_lt.mpr cut, left, BitVec.getLsbD_or, BitVec.getLsbD_and]
  · obtain ⟨hH,lt⟩ := safeL hL
    simp [bit] at hL hH
    simp only [bit]
    simp [stepWord,stepRow,bit,hL,hH,lt,r.isLt,Nat.mod_eq_of_lt lt, BitVec.getLsbD_or, BitVec.getLsbD_and]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
theorem permTarget : ∀ p : Fin groupSize, permWord p T = T := by decide +kernel

theorem stepLive {target k ws} (s : Fin 1) (h : Live true target k (List.toFinset ws)) :
    Live true (stepWord s target) k (ws.map (stepWord s)).toFinset := by
  have hr := live_rename h (stepRow s) (fun y => ⟨stepRow s y,(stepChecks s y).2.2⟩)
  have e : rename (stepRow s) = stepWord s := funext (fun w => (stepEq s w).symm)
  rw [e] at hr
  have he : ws.toFinset.image (stepWord s) = (ws.map (stepWord s)).toFinset := by
    ext t
    simp
  exact he ▸ hr

theorem planLive {target : Sig} {k : Nat} (ss : List (Fin 1)) {ws : List Sig} (h : Live true target k ws.toFinset) :
    Live true (ss.foldl (fun v s => stepWord s v) target) k (ws.map fun w => ss.foldl (fun v s => stepWord s v) w).toFinset := by
  induction ss generalizing target ws with
  | nil => simpa using h
  | cons s ss ih =>
    have v := ih (stepLive s h)
    simpa only [List.map_map,List.foldl_cons,Function.comp_def] using v

theorem isoTransfer (p : Fin groupSize) (ws : List Sig) (k : Nat)
    (h : Impossible true T k (ws.map (permWord p)).toFinset) : Impossible true T k ws.toFinset := by
  intro n hn bad
  have moved := planLive (plan p) bad
  change Live true (permWord p T) n (ws.map (permWord p)).toFinset at moved
  rw [permTarget] at moved
  exact h n hn moved

theorem isoTransferOf (p : Fin groupSize) (ws rep : List Sig) (k : Nat)
    (equal : (ws.map (permWord p)).toFinset = rep.toFinset)
    (h : Impossible true T k rep.toFinset) : Impossible true T k ws.toFinset :=
  isoTransfer p ws k (equal.symm ▸ h)

end PEqualNP.Outside.L_meta_116477_aux.Seven.GraphSymmetry

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueRestrictions
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits
def masks : List Nat := [41, 73, 74, 81, 82, 84]
def cliqueDomain : Nat → Sig
  | 41 => 0x30300000303000000000000000000000303000003030000000000000000000003030000030300000000000000000000030300000303
  | 73 => 0x3030000000000000303000000000000030300000000000003030000000000000303000000000000030300000000000003030000000000000303
  | 74 => 0x5050000000000000505000000000000050500000000000005050000000000000505000000000000050500000000000005050000000000000505
  | 81 => 0x300030000000000030003000000000003000300000000000300030000000000030003000000000003000300000000000300030000000000030003
  | 82 => 0x500050000000000050005000000000005000500000000000500050000000000050005000000000005000500000000000500050000000000050005
  | 84 => 0x1100110000000000110011000000000011001100000000001100110000000000110011000000000011001100000000001100110000000000110011
  | _ => 0

def cliqueSize : Nat → Nat
  | 41 => 3
  | 73 => 3
  | 74 => 3
  | 81 => 3
  | 82 => 3
  | 84 => 3
  | _ => 0

def cliqueBound (m : Nat) := match cliqueSize m with | 5 => 9 | 4 => 7 | 3 => 4 | _ => 0
def embeds : Nat → List Row
  | 41 => [0, 1, 8, 9, 32, 33, 40, 41, 0, 1, 8, 9, 32, 33, 40, 41, 0, 1, 8, 9, 32, 33, 40, 41, 0, 1, 8, 9, 32, 33, 40, 41]
  | 73 => [0, 1, 8, 9, 64, 65, 72, 73, 0, 1, 8, 9, 64, 65, 72, 73, 0, 1, 8, 9, 64, 65, 72, 73, 0, 1, 8, 9, 64, 65, 72, 73]
  | 74 => [0, 2, 8, 10, 64, 66, 72, 74, 0, 2, 8, 10, 64, 66, 72, 74, 0, 2, 8, 10, 64, 66, 72, 74, 0, 2, 8, 10, 64, 66, 72, 74]
  | 81 => [0, 1, 16, 17, 64, 65, 80, 81, 0, 1, 16, 17, 64, 65, 80, 81, 0, 1, 16, 17, 64, 65, 80, 81, 0, 1, 16, 17, 64, 65, 80, 81]
  | 82 => [0, 2, 16, 18, 64, 66, 80, 82, 0, 2, 16, 18, 64, 66, 80, 82, 0, 2, 16, 18, 64, 66, 80, 82, 0, 2, 16, 18, 64, 66, 80, 82]
  | 84 => [0, 4, 16, 20, 64, 68, 80, 84, 0, 4, 16, 20, 64, 68, 80, 84, 0, 4, 16, 20, 64, 68, 80, 84, 0, 4, 16, 20, 64, 68, 80, 84]
  | _ => []

def ranks : Nat → List Nat
  | 41 => [0, 7, 7, 1, 7, 2, 7]
  | 73 => [0, 7, 7, 1, 7, 7, 2]
  | 74 => [7, 0, 7, 1, 7, 7, 2]
  | 81 => [0, 7, 7, 7, 1, 7, 2]
  | 82 => [7, 0, 7, 7, 1, 7, 2]
  | 84 => [7, 7, 0, 7, 1, 7, 2]
  | _ => []

def k3 : Sig := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def k4 : Sig := 0xfee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8
def k5 : Sig := 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8
def standard : Nat → Sig | 5 => k5 | 4 => k4 | _ => k3
def embed (m : Nat) (r : Fin 32) : Row := (embeds m).getD r.val 0
def arg (m : Nat) (i : Fin 7) := (inputs.take (cliqueSize m)).getD ((ranks m).getD i.val 7) zero
def low (r : Row) : Fin 32 := ⟨r.val % 32,Nat.mod_lt _ (by decide)⟩
def toRow (j : Fin 32) : Row := ⟨j.val,by omega⟩
def ref (m : Nat) (r : Row) : Row := embed m (low r)

def cert (m : Nat) : Bool := decide (∀ j : Fin 32,
  bit (embed m j) (cliqueDomain m) = true ∧
    bit (embed m j) PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full = bit (toRow j) (standard (cliqueSize m)) ∧
    ∀ i : Fin 7, bit (embed m j) (PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7.getD i.val zero) = bit (toRow j) (arg m i))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem certs : masks.all cert = true := by decide +kernel

end PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueRestrictions

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueRestrictions
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits
def smalls := zero :: k3 :: k4 :: k5 :: inputs.take 5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem periods : smalls.all (fun w => decide (∀ r : Row, bit (toRow (low r)) w = bit r w)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem facts : masks.all (fun m => decide (
    (cliqueSize m=3 ∨ cliqueSize m=4 ∨ cliqueSize m=5) ∧ standard (cliqueSize m) ∈ smalls ∧
    ∀ i : Fin 7, arg m i ∈ smalls)) = true := by decide +kernel

theorem fromWord {xs : List Sig} (j : Nat) :
    Available true (xs.map observe) (observe (xs.getD j zero)) := by
  by_cases h : j < xs.length
  · apply Or.inl
    apply List.mem_map_of_mem
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using (List.getElem_mem h)
  · have hz : xs.getD j zero = zero := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : xs.length ≤ j)]
    rw [hz]; exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem validParam (m : Nat) (hm : m ∈ masks)
    (lower : Lower true (inputs.take (cliqueSize m)) (standard (cliqueSize m)) (cliqueBound m)) :
    Slice true PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7 PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full (cliqueDomain m) (cliqueBound m) := by
  have tbl0 := List.all_eq_true.mp certs m hm
  unfold cert at tbl0
  have tbl := of_decide_eq_true tbl0
  have info := of_decide_eq_true (List.all_eq_true.mp facts m hm)
  have periodic (x : Sig) (hx : x ∈ smalls) : ∀ r, bit (toRow (low r)) x = bit r x :=
    of_decide_eq_true (List.all_eq_true.mp periods x hx)
  have tgt : restrictRows (ref m) (observe PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full) = observe (standard (cliqueSize m)) :=
    funext fun r => ((tbl (low r)).2.1).trans (periodic _ info.2.1 r)
  refine ⟨ref m,inputs.take (cliqueSize m),fun r => (tbl (low r)).1,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    let i : Fin 7 := ⟨j,by exact hj⟩
    have eq : restrictRows (ref m) (observe (PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7.getD i.val zero)) = observe (arg m i) :=
      funext fun r => ((tbl (low r)).2.2 i).trans (periodic _ (info.2.2 i) r)
    have same : PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7.getD i.val zero = PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7[j] := by
      simp [i,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rw [← same,eq]; exact fromWord _
  · rw [tgt]
    apply observe_proper
    rcases info.1 with e|e|e <;> rw [e] <;> unfold proper <;> decide +kernel
  · rw [tgt]; exact lower
theorem validWithBounds
    (h3 : Lower true (inputs.take 3) k3 4)
    (h4 : Lower true (inputs.take 4) k4 7)
    (h5 : Lower true (inputs.take 5) k5 9)
    (m : Nat) (hm : m ∈ masks) :
    Slice true PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7 PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full (cliqueDomain m) (cliqueBound m) := by
  apply validParam m hm
  have info := of_decide_eq_true (List.all_eq_true.mp facts m hm)
  unfold cliqueBound
  rcases info.1 with h | h | h <;> rw [h]
  · exact h3
  · exact h4
  · exact h5

end PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueRestrictions

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Identifications
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits
def masks : List Nat := [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 20, 21, 27, 28, 29, 30, 31, 35, 36, 38, 41, 42, 44, 48, 53, 59, 60, 64, 71, 72, 91]
def cliqueDomain : Nat → Sig
  | 1 => 0xc00cc00c30033003c00cc00c30033003c00cc00c30033003c00cc00c30033003c00cc00c30033003c00cc00c30033003c00cc00c30033003c00cc00c30033003
  | 2 => 0x5050000000005050505000000000505050500000000050505050000000005050505000000000505050500000000050505050000000005050505000000000505
  | 3 => 0x41410000000041414141000000004141414100000000414141410000000041414141000000004141414100000000414141410000000041414141000000004141
  | 4 => 0x440044001100110044004400110011004400440011001100440044001100110044004400110011004400440011001100440044001100110044004400110011
  | 5 => 0x500550050000000050055005000000005005500500000000500550050000000050055005000000005005500500000000500550050000000050055005
  | 7 => 0x50050000000050055005000000005005500500000000500550050000000050055005000000005005500500000000500550050000000050055005000000005005
  | 8 => 0x50055005000000000000000050055005500550050000000000000000500550055005500500000000000000005005500550055005000000000000000050055005
  | 9 => 0x44000044110000114400004411000011440000441100001144000044110000114400004411000011440000441100001144000044110000114400004411000011
  | 10 => 0x3030000000003030303000000000303030300000000030303030000000003030303000000000303030300000000030303030000000003030303000000000303
  | 12 => 0x300330030000000030033003000000003003300300000000300330030000000030033003000000003003300300000000300330030000000030033003
  | 14 => 0x30033003000000000000000030033003300330030000000000000000300330033003300300000000000000003003300330033003000000000000000030033003
  | 20 => 0xc000c00030003000c000c00030003000c000c00030003000c000c00030003000c000c00030003000c000c00030003000c000c00030003000c000c00030003
  | 21 => 0xc0c0000030300000c0c0000030300000c0c0000030300000c0c0000030300000c0c0000030300000c0c0000030300000c0c0000030300000c0c00000303
  | 27 => 0xc00cc00c300330030000000000000000c00cc00c300330030000000000000000c00cc00c300330030000000000000000c00cc00c30033003
  | 28 => 0x1010000000001010101000000000101010100000000010101010000000001010101000000000101010100000000010101010000000001010101000000000101
  | 29 => 0x1100110000000000110011000000000011001100000000001100110000000000110011000000000011001100000000001100110000000000110011
  | 30 => 0x110000000000110011000000000011001100000000001100110000000000110011000000000011001100000000001100110000000000110011000000000011
  | 31 => 0x110011000000000000000000110011001100110000000000000000001100110011001100000000000000000011001100110011000000000000000000110011
  | 35 => 0x110000110000000011000011000000001100001100000000110000110000000011000011000000001100001100000000110000110000000011000011
  | 36 => 0x1100001111000011000000000000000011000011110000110000000000000000110000111100001100000000000000001100001111000011
  | 38 => 0x500050000000000050005000000000005000500000000000500050000000000050005000000000005000500000000000500050000000000050005
  | 41 => 0x50005000000000000000000050005000500050000000000000000000500050005000500000000000000000005000500050005000000000000000000050005
  | 42 => 0x5050000000000000505000000000000050500000000000005050000000000000505000000000000050500000000000005050000000000000505
  | 44 => 0x505000000000000000000000505000005050000000000000000000005050000050500000000000000000000050500000505000000000000000000000505
  | 48 => 0x505000000000505000000000000000005050000000005050000000000000000050500000000050500000000000000000505000000000505
  | 53 => 0x414100004141000000000000000000004141000041410000000000000000000041410000414100000000000000000000414100004141
  | 59 => 0x44000000110000004400000011000000440000001100000044000000110000004400000011000000440000001100000044000000110000004400000011
  | 60 => 0x44004400110011000000000000000000440044001100110000000000000000004400440011001100000000000000000044004400110011
  | 64 => 0x50055005000000000000000000000000500550050000000000000000000000005005500500000000000000000000000050055005
  | 71 => 0x3030000000000000303000000000000030300000000000003030000000000000303000000000000030300000000000003030000000000000303
  | 72 => 0x30300000303000000000000000000000303000003030000000000000000000003030000030300000000000000000000030300000303
  | 91 => 0x30033003000000000000000000000000300330030000000000000000000000003003300300000000000000000000000030033003
  | _ => 0

def cliqueSize : Nat → Nat
  | 1 => 5
  | 2 => 4
  | 3 => 4
  | 4 => 4
  | 5 => 4
  | 7 => 4
  | 8 => 4
  | 9 => 4
  | 10 => 4
  | 12 => 4
  | 14 => 4
  | 20 => 4
  | 21 => 4
  | 27 => 4
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 35 => 3
  | 36 => 3
  | 38 => 3
  | 41 => 3
  | 42 => 3
  | 44 => 3
  | 48 => 3
  | 53 => 3
  | 59 => 3
  | 60 => 3
  | 64 => 3
  | 71 => 3
  | 72 => 3
  | 91 => 3
  | _ => 0

def cliqueBound (m : Nat) := match cliqueSize m with | 5 => 9 | 4 => 7 | 3 => 4 | _ => 0
def embeds : Nat → List Row
  | 1 => [0, 1, 34, 35, 12, 13, 46, 47, 16, 17, 50, 51, 28, 29, 62, 63, 64, 65, 98, 99, 76, 77, 110, 111, 80, 81, 114, 115, 92, 93, 126, 127]
  | 2 => [0, 2, 8, 10, 48, 50, 56, 58, 64, 66, 72, 74, 112, 114, 120, 122, 0, 2, 8, 10, 48, 50, 56, 58, 64, 66, 72, 74, 112, 114, 120, 122]
  | 3 => [0, 6, 8, 14, 48, 54, 56, 62, 64, 70, 72, 78, 112, 118, 120, 126, 0, 6, 8, 14, 48, 54, 56, 62, 64, 70, 72, 78, 112, 118, 120, 126]
  | 4 => [0, 34, 4, 38, 16, 50, 20, 54, 64, 98, 68, 102, 80, 114, 84, 118, 0, 34, 4, 38, 16, 50, 20, 54, 64, 98, 68, 102, 80, 114, 84, 118]
  | 5 => [0, 2, 12, 14, 16, 18, 28, 30, 64, 66, 76, 78, 80, 82, 92, 94, 0, 2, 12, 14, 16, 18, 28, 30, 64, 66, 76, 78, 80, 82, 92, 94]
  | 7 => [0, 2, 12, 14, 48, 50, 60, 62, 64, 66, 76, 78, 112, 114, 124, 126, 0, 2, 12, 14, 48, 50, 60, 62, 64, 66, 76, 78, 112, 114, 124, 126]
  | 8 => [0, 2, 12, 14, 16, 18, 28, 30, 96, 98, 108, 110, 112, 114, 124, 126, 0, 2, 12, 14, 16, 18, 28, 30, 96, 98, 108, 110, 112, 114, 124, 126]
  | 9 => [0, 34, 4, 38, 24, 58, 28, 62, 64, 98, 68, 102, 88, 122, 92, 126, 0, 34, 4, 38, 24, 58, 28, 62, 64, 98, 68, 102, 88, 122, 92, 126]
  | 10 => [0, 1, 8, 9, 48, 49, 56, 57, 64, 65, 72, 73, 112, 113, 120, 121, 0, 1, 8, 9, 48, 49, 56, 57, 64, 65, 72, 73, 112, 113, 120, 121]
  | 12 => [0, 1, 12, 13, 16, 17, 28, 29, 64, 65, 76, 77, 80, 81, 92, 93, 0, 1, 12, 13, 16, 17, 28, 29, 64, 65, 76, 77, 80, 81, 92, 93]
  | 14 => [0, 1, 12, 13, 16, 17, 28, 29, 96, 97, 108, 109, 112, 113, 124, 125, 0, 1, 12, 13, 16, 17, 28, 29, 96, 97, 108, 109, 112, 113, 124, 125]
  | 20 => [0, 1, 34, 35, 16, 17, 50, 51, 64, 65, 98, 99, 80, 81, 114, 115, 0, 1, 34, 35, 16, 17, 50, 51, 64, 65, 98, 99, 80, 81, 114, 115]
  | 21 => [0, 1, 34, 35, 8, 9, 42, 43, 64, 65, 98, 99, 72, 73, 106, 107, 0, 1, 34, 35, 8, 9, 42, 43, 64, 65, 98, 99, 72, 73, 106, 107]
  | 27 => [0, 1, 34, 35, 12, 13, 46, 47, 16, 17, 50, 51, 28, 29, 62, 63, 0, 1, 34, 35, 12, 13, 46, 47, 16, 17, 50, 51, 28, 29, 62, 63]
  | 28 => [0, 8, 48, 56, 64, 72, 112, 120, 0, 8, 48, 56, 64, 72, 112, 120, 0, 8, 48, 56, 64, 72, 112, 120, 0, 8, 48, 56, 64, 72, 112, 120]
  | 29 => [0, 4, 16, 20, 64, 68, 80, 84, 0, 4, 16, 20, 64, 68, 80, 84, 0, 4, 16, 20, 64, 68, 80, 84, 0, 4, 16, 20, 64, 68, 80, 84]
  | 30 => [0, 4, 48, 52, 64, 68, 112, 116, 0, 4, 48, 52, 64, 68, 112, 116, 0, 4, 48, 52, 64, 68, 112, 116, 0, 4, 48, 52, 64, 68, 112, 116]
  | 31 => [0, 4, 16, 20, 96, 100, 112, 116, 0, 4, 16, 20, 96, 100, 112, 116, 0, 4, 16, 20, 96, 100, 112, 116, 0, 4, 16, 20, 96, 100, 112, 116]
  | 35 => [0, 4, 24, 28, 64, 68, 88, 92, 0, 4, 24, 28, 64, 68, 88, 92, 0, 4, 24, 28, 64, 68, 88, 92, 0, 4, 24, 28, 64, 68, 88, 92]
  | 36 => [0, 4, 24, 28, 32, 36, 56, 60, 0, 4, 24, 28, 32, 36, 56, 60, 0, 4, 24, 28, 32, 36, 56, 60, 0, 4, 24, 28, 32, 36, 56, 60]
  | 38 => [0, 2, 16, 18, 64, 66, 80, 82, 0, 2, 16, 18, 64, 66, 80, 82, 0, 2, 16, 18, 64, 66, 80, 82, 0, 2, 16, 18, 64, 66, 80, 82]
  | 41 => [0, 2, 16, 18, 96, 98, 112, 114, 0, 2, 16, 18, 96, 98, 112, 114, 0, 2, 16, 18, 96, 98, 112, 114, 0, 2, 16, 18, 96, 98, 112, 114]
  | 42 => [0, 2, 8, 10, 64, 66, 72, 74, 0, 2, 8, 10, 64, 66, 72, 74, 0, 2, 8, 10, 64, 66, 72, 74, 0, 2, 8, 10, 64, 66, 72, 74]
  | 44 => [0, 2, 8, 10, 96, 98, 104, 106, 0, 2, 8, 10, 96, 98, 104, 106, 0, 2, 8, 10, 96, 98, 104, 106, 0, 2, 8, 10, 96, 98, 104, 106]
  | 48 => [0, 2, 8, 10, 48, 50, 56, 58, 0, 2, 8, 10, 48, 50, 56, 58, 0, 2, 8, 10, 48, 50, 56, 58, 0, 2, 8, 10, 48, 50, 56, 58]
  | 53 => [0, 6, 8, 14, 32, 38, 40, 46, 0, 6, 8, 14, 32, 38, 40, 46, 0, 6, 8, 14, 32, 38, 40, 46, 0, 6, 8, 14, 32, 38, 40, 46]
  | 59 => [0, 34, 4, 38, 64, 98, 68, 102, 0, 34, 4, 38, 64, 98, 68, 102, 0, 34, 4, 38, 64, 98, 68, 102, 0, 34, 4, 38, 64, 98, 68, 102]
  | 60 => [0, 34, 4, 38, 16, 50, 20, 54, 0, 34, 4, 38, 16, 50, 20, 54, 0, 34, 4, 38, 16, 50, 20, 54, 0, 34, 4, 38, 16, 50, 20, 54]
  | 64 => [0, 2, 12, 14, 16, 18, 28, 30, 0, 2, 12, 14, 16, 18, 28, 30, 0, 2, 12, 14, 16, 18, 28, 30, 0, 2, 12, 14, 16, 18, 28, 30]
  | 71 => [0, 1, 8, 9, 64, 65, 72, 73, 0, 1, 8, 9, 64, 65, 72, 73, 0, 1, 8, 9, 64, 65, 72, 73, 0, 1, 8, 9, 64, 65, 72, 73]
  | 72 => [0, 1, 8, 9, 32, 33, 40, 41, 0, 1, 8, 9, 32, 33, 40, 41, 0, 1, 8, 9, 32, 33, 40, 41, 0, 1, 8, 9, 32, 33, 40, 41]
  | 91 => [0, 1, 12, 13, 16, 17, 28, 29, 0, 1, 12, 13, 16, 17, 28, 29, 0, 1, 12, 13, 16, 17, 28, 29, 0, 1, 12, 13, 16, 17, 28, 29]
  | _ => []

def ranks : Nat → List Nat
  | 1 => [0, 1, 2, 2, 3, 1, 4]
  | 2 => [7, 0, 7, 1, 2, 2, 3]
  | 3 => [7, 0, 0, 1, 2, 2, 3]
  | 4 => [7, 0, 1, 7, 2, 0, 3]
  | 5 => [7, 0, 1, 1, 2, 7, 3]
  | 7 => [7, 0, 1, 1, 2, 2, 3]
  | 8 => [7, 0, 1, 1, 2, 3, 3]
  | 9 => [7, 0, 1, 2, 2, 0, 3]
  | 10 => [0, 7, 7, 1, 2, 2, 3]
  | 12 => [0, 7, 1, 1, 2, 7, 3]
  | 14 => [0, 7, 1, 1, 2, 3, 3]
  | 20 => [0, 1, 7, 7, 2, 1, 3]
  | 21 => [0, 1, 7, 2, 7, 1, 3]
  | 27 => [0, 1, 2, 2, 3, 1, 7]
  | 28 => [7, 7, 7, 0, 1, 1, 2]
  | 29 => [7, 7, 0, 7, 1, 7, 2]
  | 30 => [7, 7, 0, 7, 1, 1, 2]
  | 31 => [7, 7, 0, 7, 1, 2, 2]
  | 35 => [7, 7, 0, 1, 1, 7, 2]
  | 36 => [7, 7, 0, 1, 1, 2, 7]
  | 38 => [7, 0, 7, 7, 1, 7, 2]
  | 41 => [7, 0, 7, 7, 1, 2, 2]
  | 42 => [7, 0, 7, 1, 7, 7, 2]
  | 44 => [7, 0, 7, 1, 7, 2, 2]
  | 48 => [7, 0, 7, 1, 2, 2, 7]
  | 53 => [7, 0, 0, 1, 7, 2, 7]
  | 59 => [7, 0, 1, 7, 7, 0, 2]
  | 60 => [7, 0, 1, 7, 2, 0, 7]
  | 64 => [7, 0, 1, 1, 2, 7, 7]
  | 71 => [0, 7, 7, 1, 7, 7, 2]
  | 72 => [0, 7, 7, 1, 7, 2, 7]
  | 91 => [0, 7, 1, 1, 2, 7, 7]
  | _ => []

def k3 : Sig := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def k4 : Sig := 0xfee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8
def k5 : Sig := 0xfffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8
def standard : Nat → Sig | 5 => k5 | 4 => k4 | _ => k3
def embed (m : Nat) (r : Fin 32) : Row := (embeds m).getD r.val 0
def arg (m : Nat) (i : Fin 7) := (inputs.take (cliqueSize m)).getD ((ranks m).getD i.val 7) zero
def low (r : Row) : Fin 32 := ⟨r.val % 32,Nat.mod_lt _ (by decide)⟩
def toRow (j : Fin 32) : Row := ⟨j.val,by omega⟩
def ref (m : Nat) (r : Row) : Row := embed m (low r)

def cert (m : Nat) : Bool := decide (∀ j : Fin 32,
  bit (embed m j) (cliqueDomain m) = true ∧
    bit (embed m j) PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full = bit (toRow j) (standard (cliqueSize m)) ∧
    ∀ i : Fin 7, bit (embed m j) (PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7.getD i.val zero) = bit (toRow j) (arg m i))

end PEqualNP.Outside.L_meta_116477_aux.Seven.Identifications

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Identifications
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem certs : masks.all cert = true := by decide +kernel

def smalls := zero :: k3 :: k4 :: k5 :: inputs.take 5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem periods : smalls.all (fun w => decide (∀ r : Row, bit (toRow (low r)) w = bit r w)) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem facts : masks.all (fun m => decide (
    (cliqueSize m=3 ∨ cliqueSize m=4 ∨ cliqueSize m=5) ∧ standard (cliqueSize m) ∈ smalls ∧
    ∀ i : Fin 7, arg m i ∈ smalls)) = true := by decide +kernel

theorem fromWord {xs : List Sig} (j : Nat) :
    Available true (xs.map observe) (observe (xs.getD j zero)) := by
  by_cases h : j < xs.length
  · apply Or.inl
    apply List.mem_map_of_mem
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using (List.getElem_mem h)
  · have hz : xs.getD j zero = zero := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : xs.length ≤ j)]
    rw [hz]; exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem validParam (m : Nat) (hm : m ∈ masks)
    (lower : Lower true (inputs.take (cliqueSize m)) (standard (cliqueSize m)) (cliqueBound m)) :
    Slice true PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7 PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full (cliqueDomain m) (cliqueBound m) := by
  have tbl0 := List.all_eq_true.mp certs m hm
  unfold cert at tbl0
  have tbl := of_decide_eq_true tbl0
  have info := of_decide_eq_true (List.all_eq_true.mp facts m hm)
  have periodic (x : Sig) (hx : x ∈ smalls) : ∀ r, bit (toRow (low r)) x = bit r x :=
    of_decide_eq_true (List.all_eq_true.mp periods x hx)
  have tgt : restrictRows (ref m) (observe PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full) = observe (standard (cliqueSize m)) :=
    funext fun r => ((tbl (low r)).2.1).trans (periodic _ info.2.1 r)
  refine ⟨ref m,inputs.take (cliqueSize m),fun r => (tbl (low r)).1,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    let i : Fin 7 := ⟨j,by exact hj⟩
    have eq : restrictRows (ref m) (observe (PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7.getD i.val zero)) = observe (arg m i) :=
      funext fun r => ((tbl (low r)).2.2 i).trans (periodic _ (info.2.2 i) r)
    have same : PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7.getD i.val zero = PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7[j] := by
      simp [i,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rw [← same,eq]; exact fromWord _
  · rw [tgt]
    apply observe_proper
    rcases info.1 with e|e|e <;> rw [e] <;> unfold proper <;> decide +kernel
  · rw [tgt]; exact lower
theorem validWithBounds
    (h3 : Lower true (inputs.take 3) k3 4)
    (h4 : Lower true (inputs.take 4) k4 7)
    (h5 : Lower true (inputs.take 5) k5 9)
    (m : Nat) (hm : m ∈ masks) :
    Slice true PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.cols7 PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget.full (cliqueDomain m) (cliqueBound m) := by
  apply validParam m hm
  have info := of_decide_eq_true (List.all_eq_true.mp facts m hm)
  unfold cliqueBound
  rcases info.1 with h | h | h <;> rw [h]
  · exact h3
  · exact h4
  · exact h5

end PEqualNP.Outside.L_meta_116477_aux.Seven.Identifications

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget

abbrev Entry := Nat × List Nat × Nat × List Nat
def Entry.cap (x : Entry) : Nat := x.1
def Entry.program (x : Entry) : List Nat := x.2.1
def Entry.livingMask (x : Entry) : Nat := x.2.2.1
def Entry.codes (x : Entry) : List Nat := x.2.2.2

def unpackGates (ws : List Sig) : List Nat → List Choice
  | [] => []
  | g :: gs =>
    let c : Choice := (g / 256, ws.getD (g % 16) 0, ws.getD ((g / 16) % 16) 0)
    c :: unpackGates (ws ++ [choiceVal c]) gs

def selectMask {α : Type} (m : Nat) (ws : List α) : List α :=
  (ws.zipIdx.filter fun p => m.testBit p.2).map Prod.fst

def choicesOf (e : Entry) := unpackGates cols7 e.program

def stateOf (e : Entry) : List Sig :=
  selectMask e.livingMask (cols7 ++ (choicesOf e).map choiceVal)

def negativeRows : List Row := [0,1,2,3,4,5,6,7,8,12,16,24,32,34,48,64,96]

def candidates (r : Row) : List Sig → Sig
  | [] => full
  | w :: ws => (if bit r w then w else ~~~w) &&& candidates r ws

def indist (ws : List Sig) := negativeRows.any fun r => candidates r ws != 0

def pop (x : Nat) : Nat := (BitVec.ofNat 16 x).cpop.toNat

def readCode (e : Entry) (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : Nat :=
  let ia := ws.idxOf a
  let ib := ws.idxOf b
  let lo := min ia ib
  let hi := max ia ib
  let block := e.codes.getD (hi*(hi-1)/2+lo) 0
  let dir := ia < ib
  let slot := 4 * (if dir then d else flipOp d) +
    (if dir then ka.toNat + 2*kb.toNat else kb.toNat + 2*ka.toNat)
  if block.testBit slot then
    let rank := pop (block % (2^slot))
    (block >>> (16+20*rank)) % (2^20)
  else 0

theorem candBit (r s : Row) (ws : List Sig) :
    bit s (candidates r ws) = true ↔ bit s full = true ∧ ∀ w ∈ ws, bit r w = bit s w := by
  induction ws with
  | nil => simp [candidates]
  | cons a ws ih =>
    have ba (x y : Sig) : bit s (x &&& y) = (bit s x && bit s y) := BitVec.getLsbD_and
    have bn (x : Sig) : bit s (~~~x) = !bit s x := by
      simp only [bit,BitVec.getLsbD_not,s.isLt,decide_true,Bool.true_and]
    cases hr : bit r a <;> cases hs : bit s a <;>
      simp only [candidates,hr,Bool.false_eq_true,ite_false,ite_true,ba,bn,hs,Bool.and_eq_true,
        ih,List.forall_mem_cons] <;> simp_all

set_option maxRecDepth 8192 in
theorem indistSound {ws : List Sig} (bad : indist ws = true) (k : Nat) :
    Impossible true full k ws.toFinset := by
  obtain ⟨s,hs,hbad⟩ := List.any_eq_true.mp bad
  have hn : bit s full = false := (by decide +kernel : ∀ r ∈ negativeRows, bit r full = false) s hs
  intro l _ run
  have z : candidates s ws = 0 := by
    apply bit_ext
    intro r
    cases e : bit r (candidates s ws)
    · exact (bit_zero _).symm
    · obtain ⟨yes,all⟩ := (candBit _ _ _).mp e
      obtain ⟨w,hw,sep⟩ := live_row_difference run (show bit r full ≠ bit s full by simp [yes,hn])
      exact False.elim (sep (all w (List.mem_toFinset.mp hw)).symm)
  simp [z] at hbad
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits

theorem childSwap {u : Bool} {d : Nat} (hd : allowed u d) (ws : List Sig)
    (a b : Sig) (ka kb : Bool) :
    (childTwo ws a b d ka kb).Perm (childTwo ws b a (flipOp d) kb ka) := by
  unfold childTwo
  rw [bin_flip hd a b, List.erase_comm a b]
  apply List.Perm.cons
  cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ↓reduceIte]
  all_goals first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

theorem enumStepOrdered {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a.toNat < b.toNat → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  apply enum_step hn out
  intro a ha b hb d hd ka kb ne fresh pr sz
  rcases lt_or_gt_of_ne (fun eq => ne (BitVec.toNat_inj.mp eq)) with lt | gt
  · exact twoStep a ha b hb d hd ka kb lt fresh pr sz
  · have eq := bin_flip hd a b
    have perm := childSwap hd ws a b ka kb
    have hs := twoStep b hb a ha (flipOp d) (flip_flip hd).1 kb ka gt
      (eq ▸ fresh) (eq ▸ pr) (perm.length_eq ▸ sz)
    have eqSet : (childTwo ws a b d ka kb).toFinset = (childTwo ws b a (flipOp d) kb ka).toFinset := by
      ext x
      simpa only [List.mem_toFinset] using (perm.mem_iff : x ∈ _ ↔ x ∈ _)
    exact eqSet.symm ▸ hs

end PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget PEqualNP.Outside.L_meta_116477_aux.Seven.Identifications PEqualNP.Outside.L_meta_116477_aux.Seven.GraphSymmetry

def verifyCut (cap : Nat) (cs : List Choice) (ch : List Sig) (code : Nat) : Bool :=
  let m := (code-1) / 256
  let witness := selectMask ((code-1) % 256) cs
  let mask := cliqueDomain m
  masks.contains m &&
    match makePool true mask cols7 witness with
    | none => false
    | some pool => poolCut true mask (cliqueBound m) cap witness.length pool ch

def verifyIso (db : Array Entry) (cap : Nat) (ch : List Sig) (code : Nat) : Bool :=
  let key := code-65536
  let j := key/1
  let p : Fin 1 := Fin.ofNat 1 (key % 1)
  let dest := db[j]?.getD default
  decide (j < db.size) && (dest.cap==cap) &&
    decide ((ch.map (permWord p)).toFinset = (stateOf dest).toFinset)

def verifyChild (db : Array Entry) (e : Entry) (steps : List Choice) (ws : List Sig)
    (a b : Sig) (d : Nat) (ka kb : Bool) : Bool :=
  let y := bin d a b
  let ch := childTwo ws a b d ka kb
  if b.toNat ≤ a.toNat then true else
  if a == b || ws.contains y || y == zero || y == one || decide (e.cap < ch.length) then true
  else if indist ch then true
  else
    let code := readCode e ws a b d ka kb
    if code==0 then false else if 65536 ≤ code then verifyIso db (e.cap-1) ch code
      else verifyCut (e.cap-1) (steps++[(d,a,b)]) ch code

def verify (db : Array Entry) (e : Entry) : Bool :=
  let ws := stateOf e
  let cs := choicesOf e
  if e.cap = 0 then !ws.contains full else
  decide (0 < e.cap) && decide ws.Nodup && !ws.contains full &&
    ws.all fun a => ws.all fun b => [0,1,2,3].all fun d =>
      [false,true].all fun ka => [false,true].all fun kb => verifyChild db e cs ws a b d ka kb
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
def n0 : Entry := ⟨10, [], 127, [0x00a011004300201100321000100201a8a8,0x002011005a00201002011004500201a8a8,0x0020100a0100a01002018888,0x004010020100401002018888,0x0040100a011006e004018888,0x001010010101401002018888,0x01501002011005c002018888,0x0150100a011007700a018888,0x015010020101501002018888,0x01501004011008e004018888,0x005010020100501002018888,0x001010010100c01005018888,0x005010020110082002018888,0x0050100401100bb004018888,0x0020100201100e5005018888,0x1006b0020110063002018888,0x1007b00a011007900a018888,0x100890020110085002018888,0x100e000401100c3004018888,0x100ec01501100eb015018888,0x10111005011010e10103100f2005018cc8]⟩
def n1 : Entry := ⟨9, [272], 253, [0x002010020100201002010020100201002011000200201acf8,0x0020100201002010020100401002018cc8,0x001020010200201002018888,0x0020100201002010020110011002018cc8,0x002010020100201002018888,0x004010040100401004018888,0x002010050100201002010020100201c88c,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x0020100201002010020110017002018cc8,0x002010020100201002018888,0x004010040100401004018888,0x100260150210021015028888,0x005010050100501005011002d005018cc8,0x0020100a0100201e000,0x002010020100201002018888,0x004010040100401004018888,0x01d010150210028015028888,0x004010010200401004018888,0x01d01100301002f01d018888]⟩
def n2 : Entry := ⟨8, [272,288], 504, [0x004010040100401004018888,0x004010040100401004018888,0x002010020100201002018888,0x004010040100401004018888,0x100080150210003015028888,0x005010050100501005011000e005018cc8,0x004010040100401004018888,0x01d010150210009015028888,0x004010010400401004018888,0x01d01100101000f01d018888,0x002010010400201002018888,0x002010020100201002018888,0x002010020100201002018888,0x002010020100201002018888,0x002010020100201002018888]⟩
def n3 : Entry := ⟨7, [272,288,356], 1016, [0x00405004052020,0x0000,0x0000,0x0000,0x01b040150201502015024206,0x00505002050440,0x0000,0x01502100040440,0x0000,0x03501100060440,0x0000,0x00205002050440,0x0000,0x00205002050440,0x0000,0x004050040100405004012222,0x01b04015026000,0x005050020100205002012222,0x01502015026000,0x0350101c011000701c012222,0x002050020100205002012222]⟩
def n4 : Entry := ⟨6, [272,288,356,372], 2024, [0x0000,0x0000,0x0000,0x0000,0x0000,0x100050010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b040001]⟩
def n5 : Entry := ⟨5, [272,288,356,372,374], 3880, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n6 : Entry := ⟨6, [272,288,356,374], 1976, [0x0000,0x0000,0x0000,0x0000,0x100050010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x015020001]⟩
def n7 : Entry := ⟨6, [272,288,356,407], 1528, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n8 : Entry := ⟨7, [272,288,868], 1016, [0x0000,0x0000,0x0000,0x0000,0x015020150201b04015020642,0x0050501b040440,0x0000,0x0000,0x0000,0x01b04024010440,0x0000,0x0000,0x0000,0x00205002050440,0x0000,0x004050040100405004012222,0x01b04015020060,0x0020500205002010020101b040050500801002012772,0x01502015020600,0x01b0401c010240101b042222,0x002050020100205002012222]⟩
def n9 : Entry := ⟨7, [272,288,372], 1016, [0x00405004052020,0x0000,0x0000,0x0000,0x01502100040440,0x005051000a0440,0x0000,0x01c010150201502015024206,0x0000,0x01d011000c2020,0x0000,0x0000,0x0000,0x0000,0x00205002050440,0x004050040100405004012222,0x01c01015026000,0x005050010400205001042222,0x1000d01b041000701b042222,0x01502015026000,0x002050020100205002012222]⟩
def n10 : Entry := ⟨6, [272,288,372,357], 2008, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x1000b01b041001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n11 : Entry := ⟨5, [272,288,372,357,918], 3480, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n12 : Entry := ⟨6, [272,288,372,374], 1912, [0x0000,0x0000,0x0000,0x0000,0x100050010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x015020001]⟩
def n13 : Entry := ⟨6, [272,288,372,918], 1528, [0x0000,0x0000,0x0000,0x0000,0x0000,0x1000b0010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n14 : Entry := ⟨7, [272,288,357], 984, [0x004050040500405004058888,0x004050040500405004050040500405a8a8,0x01b040150600205015068888,0x004050040500405004058888,0x01d01015061000a015068888,0x01d0101b040040501b048888,0x002050010800205002058888,0x002050020500205002058888,0x0020500205002050020500205002058cc8,0x002050020500205002058888,0x004050040500405004058888,0x030010020500205002058888,0x005010050100501e000,0x01b040040500405004058888,0x002050020500205002058888]⟩
def n15 : Entry := ⟨7, [272,288,374], 1016, [0x0000,0x0000,0x0000,0x00405004052020,0x02401100062020,0x00505004050440,0x00405004052020,0x01d011000c2020,0x0000,0x01c0101b0401c0101b044206,0x0000,0x0000,0x0000,0x0000,0x00205002050440,0x004050040100405004012222,0x024010150210007015022222,0x005050010400405001042222,0x01c0101c016000,0x01b0401b046000,0x002050020100205002012222]⟩
def n16 : Entry := ⟨7, [272,288,630], 1016, [0x0000,0x0000,0x0000,0x00405004052020,0x01b04035012020,0x0050501b040440,0x0000,0x0000,0x0000,0x01c0101b0401b0401b046024,0x0000,0x0000,0x0000,0x0000,0x0000,0x004050040100405004012222,0x01b040150203501015022222,0x0040500405001040010401b040050500801001042772,0x01b0401b040600,0x01b0401d010060,0x002050020100205002012222]⟩
def n17 : Entry := ⟨8, [272,320], 508, [0x001040010400201002018888,0x002010020100201002018888,0x004010040100401004010040100401a8a8,0x002010020100201002018888,0x004010040100401004018888,0x0020100201002010020100201002018cc8,0x002010020100201002018888,0x004010040100401004018888,0x0150201502015020150210012015028cc8,0x0050100501005010050110014005018cc8,0x002010020100201002018888,0x004010040100401004018888,0x0150201d0101502015020150201502c88c,0x004010010400401004018888,0x01d01035011001501d018888,0x002010020100201002010020100201a8a8,0x004010040100401004010040100401a8a8,0x002010020100201e000,0x0020100201002010020100201002018a8a,0x02a0102a0102a0102a011001602a01a8a8,0x0150200a0300a01015020150200a018a8a]⟩
def n18 : Entry := ⟨7, [272,320,356], 1004, [0x0000,0x0000,0x0000,0x00205002052020,0x0000,0x00505002050440,0x0000,0x0000,0x0000,0x03501100130440,0x00205002052020,0x00405004052020,0x0000,0x02a0102a014004,0x0000,0x0000,0x00405004052020,0x00505002052020,0x01502015026000,0x01c0101c010202,0x00201002010202]⟩
def n19 : Entry := ⟨6, [272,320,356,374], 1964, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x015020001]⟩
def n20 : Entry := ⟨7, [272,320,357], 988, [0x0000,0x0000,0x00405004052020,0x00205002052020,0x00405004052020,0x01506002050440,0x0000,0x0000,0x01d01015064004,0x0000,0x00205002052020,0x00405004052020,0x00205002056000,0x02a01002052020,0x00a0500a050202,0x0000,0x0000,0x00205002050440,0x00501005016000,0x0000,0x03001002054004]⟩
def n21 : Entry := ⟨7, [272,320,374], 1020, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100130010,0x0000,0x0000,0x0000,0x01d011000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x02401015021001,0x0000,0x0000,0x0000,0x02401015021001]⟩
def n22 : Entry := ⟨7, [272,320,390], 764, [0x0000,0x0000,0x00405004052020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00505002050440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00205002052020,0x00405004052020,0x02401015066000,0x00201002010202,0x02a0102a016000,0x00a0100a010202]⟩
def n23 : Entry := ⟨8, [272,352], 508, [0x001040010400201002018888,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x002010020100201002018888,0x004010040100401004010040100401a8a8,0x01b021001a01504035011001801504a8a8,0x005010050100501005010050110020005011001f00501acf8,0x002010020100201002018888,0x004010040100401004018888,0x01d01015041001b015048888,0x004010010400401004018888,0x01d0101d0101b020240101b0201d01c88c,0x002010020100201002010020100201a8a8,0x004010040100401004010040100401a8a8,0x024011001e01504035011001601504a8a8,0x0050100501005010050100501005018a8a,0x002010020100201e000,0x01b0200a0300a010240101d0100a018a8a]⟩
def n24 : Entry := ⟨7, [272,352,356], 956, [0x0000,0x00205002052020,0x00405004052020,0x0000,0x0000,0x0000,0x0000,0x0000,0x01504100190440,0x0000,0x00205002052020,0x0000,0x02401015044004,0x0000,0x0000,0x0000,0x00405004052020,0x01b02015046000,0x00505002052020,0x01c0101c010202,0x00201002010202]⟩
def n25 : Entry := ⟨6, [272,352,356,372], 1964, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b020001]⟩
def n26 : Entry := ⟨7, [272,352,868], 956, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00205002052020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00405004052020,0x01b02015040060,0x002050020501b0200505008012470,0x01c0101b020202,0x01b02024010600]⟩
def n27 : Entry := ⟨7, [272,352,372], 1020, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100190010,0x1001c0010,0x0000,0x0000,0x0000,0x0000,0x01d011000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x1001d01b021001,0x0000,0x0470101b021001]⟩
def n28 : Entry := ⟨6, [272,352,372,357], 1948, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0470101b021001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n29 : Entry := ⟨6, [272,352,372,918], 1468, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n30 : Entry := ⟨7, [272,352,900], 764, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01504024010440,0x00505024010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00205002052020,0x00405004052020,0x02401015040060,0x00201002010202,0x00201002012020,0x01c0101c010202]⟩
def n31 : Entry := ⟨7, [272,352,357], 924, [0x001080010800205002058888,0x002050020500205002058888,0x004050040500405004058888,0x002050020500205002058888,0x004050040500405004058888,0x01d01015081001c015088888,0x002050020500205002050020500205a8a8,0x004050040500405004050040500405a8a8,0x024010150800205015088888,0x01b0200a070040501d018888,0x002050020500205002058888,0x004050040500405004058888,0x030010020500205002058888,0x01b020040500405004058888,0x005010050100205002050020500205c88c]⟩
def n32 : Entry := ⟨7, [272,352,357], 988, [0x0000,0x0000,0x0000,0x002050020500205002052222,0x004050040500405004052222,0x01b020150800205015082222,0x0000,0x0000,0x0000,0x01d0101b020040501b024444,0x00205002052020,0x00405004052020,0x02401002052020,0x00205002056000,0x00a0500a050202,0x0000,0x0000,0x0000,0x00501005016000,0x0000,0x00501002054004]⟩
def n33 : Entry := ⟨8, [272,356], 509, [0x00203002030020300203100032470,0x00203004030440,0x0000,0x00203002030150200203100122470,0x00203002032020,0x00403004032020,0x00503002034004,0x0000,0x0000,0x0000,0x00203002030350100203100182470,0x00203002032020,0x0000,0x01b020150201502015024206,0x00503002030440,0x00a03002036000,0x0000,0x0000,0x01502100220440,0x0000,0x03501100240440,0x00203002030020100201035010020310016002012772,0x002030020100203002012222,0x004030040100403004012222,0x01b02015026000,0x005030020100203002012222,0x01502015026000,0x0350101c011002501c012222]⟩
def n34 : Entry := ⟨7, [272,356,372], 1005, [0x100040010,0x0000,0x0000,0x0000,0x0000,0x0000,0x100190010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100230010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x047011000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b020001]⟩
def n35 : Entry := ⟨6, [272,356,372,374], 1837, [0x100050010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n36 : Entry := ⟨7, [272,356,374], 957, [0x100060010,0x0000,0x0000,0x100130010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100230010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x048011000,0x0000,0x0000,0x0000,0x0000,0x0000,0x015020001]⟩
def n37 : Entry := ⟨7, [272,356,391], 765, [0x100070010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x048011000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n38 : Entry := ⟨8, [272,868], 509, [0x00203002030020300203100082470,0x00203004030440,0x0000,0x00203015020440,0x0000,0x0000,0x00503002034004,0x0000,0x0000,0x0000,0x002030020301b02002031001a2470,0x00203002032020,0x0000,0x015020150201b02015020642,0x0050301b020440,0x00a03002036000,0x0000,0x0000,0x0000,0x0000,0x01b02024010440,0x0020300203002010020101b020020310027002012772,0x002030020100203002012222,0x004030040100403004012222,0x01b02015020060,0x0020300203002010020101b020050300801002012772,0x01502015020600,0x01b0201c010240101b022222]⟩
def n39 : Entry := ⟨7, [272,868,384], 764, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0150601b020440,0x0050301b020440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00203002032020,0x00403004032020,0x00203015062020,0x00201002010202,0x00201002012020,0x00a0100a010202]⟩
def n40 : Entry := ⟨8, [272,372], 509, [0x00203002030020300203100092470,0x00203004030440,0x0000,0x00203015020440,0x0000,0x00403004032020,0x00503002034004,0x0000,0x0000,0x0000,0x002031001b0440,0x0000,0x0000,0x01502100220440,0x00503100290440,0x00a03002036000,0x00203002032020,0x0000,0x01c010150201502015024206,0x0000,0x01d011002b2020,0x0470100203047017000,0x002030020100203002012222,0x004030040100403004012222,0x01c01015026000,0x005030010200203001022222,0x1002c01b021002501b022222,0x01502015026000]⟩
def n41 : Entry := ⟨7, [272,372,357], 989, [0x1000a0010,0x0000,0x0000,0x0000,0x0000,0x0000,0x1001c0010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x047011000,0x0000,0x0000,0x0000,0x1002a01b021001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n42 : Entry := ⟨6, [272,372,357,902], 1693, [0x1000b0010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x047011000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n43 : Entry := ⟨7, [272,372,374], 893, [0x1000c0010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100230010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x015020001]⟩
def n44 : Entry := ⟨7, [272,372,902], 765, [0x1000d0010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x1001d0010,0x0000,0x0000,0x0000,0x1002a0010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x04701002011001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n45 : Entry := ⟨8, [272,357], 477, [0x002030020300203002030020300203002031000e00203acf8,0x0020300203002030020300403002038cc8,0x001040010400203002038888,0x0020300203002030020310014002038cc8,0x002030020300203002038888,0x004030040300403004038888,0x002030020300203002030020310020002031001f00203acf8,0x002030020300203002030020300203a8a8,0x004030040300403004030040300403a8a8,0x01b020150400203015048888,0x0020300a0300203e000,0x002030020300203002038888,0x004030040300403004038888,0x01d010150410029015048888,0x01d0101b020040301b028888,0x002031002e00203002030020300203c88c,0x002030020300203002038888,0x004030040300403004038888,0x030010020300203002038888,0x005010050100501e000,0x01b020040300403004038888]⟩
def n46 : Entry := ⟨7, [272,357,896], 988, [0x0000,0x0000,0x0000,0x00203002032020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x03001002032020,0x00501005016000,0x00403004030202,0x00203002032020,0x00403004032020,0x03001002032020,0x00501005010050100203002037024,0x00104004030202,0x00203002030600]⟩
def n47 : Entry := ⟨8, [272,374], 509, [0x002030020300203002031000f2470,0x00203004030440,0x0000,0x00203100150440,0x0000,0x0000,0x00503002034004,0x0000,0x0000,0x0000,0x00203024010440,0x0000,0x00403004032020,0x02401100242020,0x00503004030440,0x00a03002036000,0x00203002032020,0x00403004032020,0x01d011002b2020,0x0000,0x01c0101b0201c0101b024206,0x0240100203048017000,0x002030020100203002012222,0x004030040100403004012222,0x024010150210025015022222,0x005030010200403001022222,0x01c0101c016000,0x01b0201b026000]⟩
def n48 : Entry := ⟨8, [272,630], 509, [0x00203002030020300203100102470,0x00203004030440,0x0000,0x00203035010440,0x0000,0x0000,0x00503002034004,0x0000,0x0000,0x0000,0x0020301b020440,0x0000,0x00403004032020,0x01b02035012020,0x0050301b020440,0x00a03002036000,0x0000,0x0000,0x0000,0x0000,0x01c0101b0201b0201b026024,0x01b0200203100310070,0x002030020100203002012222,0x004030040100403004012222,0x01b020150203501015022222,0x0040300403001020010201b020050300801001022772,0x01b0201b020600,0x01b0201d010060]⟩
def n49 : Entry := ⟨7, [272,630,384], 764, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x01b02035012020,0x0050301b020440,0x0000,0x0000,0x0000,0x0000,0x01c0101b024004,0x00203002032020,0x00403004032020,0x02401035012020,0x00401004010202,0x00201002012020,0x00201001020202]⟩
def n50 : Entry := ⟨9, [272], 255, [0x0020100a010020100a010020100201002010020100201fa0e,0x002010020100201002010020100201002011003300201acf8,0x0020100201002010020100201002010020100201cccc,0x0020100201002010020100401002018cc8,0x0040100401004010040100401004010040100401cccc,0x001020010200201002018888,0x002010020100201002011003a002018cc8,0x00a010150200a0100a0100a011003d00a0100a01cccc,0x002010020100201002018888,0x004010040100401004018888,0x002010050100201002010020100201c88c,0x0010200102001020010200401004010040100401cccc,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x002010020100201002011003b002018cc8,0x00a011003f00a0100a0100a011003e00a0100a01cccc,0x002010020100201002018888,0x004010040100401004018888,0x024010150204801015028888,0x0050100501005010050110041005018cc8,0x0020100a0100201e000,0x002010020100201e000,0x0020100201002010020100201002010020100201aaaa,0x0040100401004010040100401004010040100401aaaa,0x01c0101d01015020150101d01100400150201501aaaa,0x0040100401001020010100401004010040100101aaaa,0x01c0101d0101d0101b0101d011004201c0101b01aaaa]⟩
def n51 : Entry := ⟨8, [272,288], 506, [0x0040100401004010040100401004010040100401cccc,0x00a010150200a0100a0100a011003400a0100a01cccc,0x004010040100401004018888,0x0010400104001040010400401004010040100401cccc,0x004010040100401004018888,0x002010020100201002018888,0x00a011003600a0100a0100a011003500a0100a01cccc,0x004010040100401004018888,0x024010150204801015028888,0x0050100501005010050110038005018cc8,0x002010020100201e000,0x0040100401004010040100401004018a8a,0x01c0101d010150201d011003701502a8a8,0x004010040100104004010040100401a8a8,0x01c0101d0101d0101d011003901c01a8a8,0x0020100201002010020100201002010020100201cccc,0x002010010400201002018888,0x002010020100201002018888,0x002010020100201002018888,0x002010020100201002018888,0x002010020100201002010020100201c88c]⟩
def n52 : Entry := ⟨7, [272,288,321], 1016, [0x00405004052020,0x0000,0x0000,0x0000,0x01502048010440,0x00505048010440,0x0000,0x01c01015024004,0x0000,0x01d01048012020,0x0000,0x0000,0x0000,0x0000,0x0000,0x004050040100405004012222,0x00a0100a016000,0x005050010400205001042222,0x0470101b040480101b042222,0x015020020100205002012222,0x002050020100205002012222]⟩
def n53 : Entry := ⟨7, [272,288,353], 1016, [0x0000,0x0000,0x0000,0x00405004052020,0x02401048012020,0x00505004050440,0x0000,0x01d01048012020,0x0000,0x01c0101c014004,0x0000,0x0000,0x0000,0x0000,0x0000,0x004050040100405004012222,0x024010150204801015022222,0x005050010400405001042222,0x00a0100a016000,0x01b040020100205002012222,0x002050020100205002012222]⟩
def n54 : Entry := ⟨7, [272,288,865], 1016, [0x0000,0x0000,0x0000,0x00405004052020,0x01b04035012020,0x0050501b040440,0x0000,0x0000,0x0000,0x01c0101b0401b0401b046024,0x0000,0x0000,0x0000,0x0000,0x0000,0x004050040100405004012222,0x01b040150203501015022222,0x0040500405001040010401b040050500801001042772,0x00a0100a010600,0x0020500205002010020101b0401d01002012762,0x002050020100205002012222]⟩
def n55 : Entry := ⟨7, [272,288,372], 890, [0x0000,0x0150200a054004,0x00405004052020,0x0000,0x0000,0x0000,0x00a05048010440,0x0000,0x01502048010440,0x00505048010440,0x00205002050440,0x0000,0x0000,0x0000,0x0000,0x02a0100a056000,0x00401004010202,0x01c01015026000,0x00505002052020,0x04801048012020,0x00201002010202]⟩
def n56 : Entry := ⟨7, [272,288,357], 986, [0x004050040500405004054444,0x0150600a050480100a054444,0x0000,0x01b0400a050040500a054444,0x00405004052020,0x0000,0x00205002056000,0x00405004050202,0x01d01048012020,0x01d01004052020,0x002050020500205002054444,0x0000,0x0000,0x00205002050440,0x00205002054004,0x01b040010800405004054444,0x0000,0x0000,0x00501005016000,0x00405004050440,0x0000]⟩
def n57 : Entry := ⟨7, [272,288,374], 890, [0x00405004050440,0x00a05048010440,0x0000,0x0000,0x0000,0x0000,0x01b0400a054004,0x00405004052020,0x02401048012020,0x00505004050440,0x00205002050440,0x0000,0x0000,0x0000,0x0000,0x0240100a056000,0x00401004010202,0x02401048012020,0x00505004052020,0x01c0101c016000,0x00201002010202]⟩
def n58 : Entry := ⟨8, [272,320], 510, [0x002010020100201002014444,0x004010040100401004014444,0x0000,0x0150200a030150200a034444,0x0000,0x00401004012020,0x001040010400401004014444,0x0000,0x0000,0x00201002010440,0x0350100a030480100a034444,0x0000,0x0000,0x01502048010440,0x00501048010440,0x00201002016000,0x00201002012020,0x0000,0x01c010150101502015014206,0x0000,0x01d01048012020,0x02a0100a0300a0100a010150200a0300a014746,0x00201002012020,0x00401004012020,0x00201002016000,0x00201002010202,0x02a01048012020,0x0150100a0100a0300a0100a014207]⟩
def n59 : Entry := ⟨8, [272,352], 510, [0x002010020100201002014444,0x004010040100401004014444,0x0000,0x0150400a030480100a034444,0x0000,0x0000,0x001040010400401004014444,0x0000,0x0000,0x0000,0x01b0200a030240100a034444,0x0000,0x00401004012020,0x02401048012020,0x005010050102401005011003c2470,0x00201002016000,0x00201002012020,0x00401004012020,0x01d01048012020,0x0000,0x01c0101b0101c0101b014206,0x0240100a0300a0100a010240100a0300a014746,0x00201002012020,0x00401004012020,0x02401048012020,0x00501005010202,0x00201002016000,0x01b0100a0100a0300a0100a014207]⟩
def n60 : Entry := ⟨7, [272,352,357], 926, [0x002050020500205002054444,0x004050040500405004054444,0x0000,0x0150800a070480100a074444,0x0000,0x0000,0x00205002056000,0x00205002052020,0x00405004052020,0x01d01048012020,0x0240100a070040500a074444,0x00205002052020,0x00405004052020,0x0000,0x01b0100a074004,0x01b020010800405004054444,0x0000,0x0000,0x0000,0x01b01004054004,0x00501002054004]⟩
def n61 : Entry := ⟨8, [272,321], 509, [0x00203002030020300203100342470,0x00203004030440,0x0000,0x00203015020440,0x0000,0x00403004032020,0x00503002034004,0x0000,0x0000,0x0000,0x00203048010440,0x0000,0x0000,0x01502048010440,0x00503048010440,0x00a01002036000,0x00203002032020,0x0000,0x01c010150101502015014206,0x0000,0x01d01048012020,0x047010020304701002010020300203002017226,0x002030020100203002012222,0x004030040100403004012222,0x00a0100a016000,0x005030010200203001022222,0x0470101b020480101b022222,0x015010150200201002030020300201002016227]⟩
def n62 : Entry := ⟨8, [272,353], 509, [0x00203002030020300203100352470,0x00203004030440,0x0000,0x00203048010440,0x0000,0x0000,0x00503002034004,0x0000,0x0000,0x0000,0x00203024010440,0x0000,0x00403004032020,0x02401048012020,0x00503004030440,0x00a01002036000,0x00203002032020,0x00403004032020,0x01d01048012020,0x0000,0x01c0101b0101c0101b014206,0x024010020304801002010020300203002017226,0x002030020100203002012222,0x004030040100403004012222,0x024010150204801015022222,0x005030010200403001022222,0x00a0100a016000,0x01b0101b0200201002030020300201002016227]⟩
def n63 : Entry := ⟨8, [272,865], 509, [0x00203002030020300203100362470,0x00203004030440,0x0000,0x00203035010440,0x0000,0x0000,0x00503002034004,0x0000,0x0000,0x0000,0x0020301b020440,0x0000,0x00403004032020,0x01b02035012020,0x0050301b020440,0x00a01002036000,0x0000,0x0000,0x0000,0x0000,0x01c0101b0201b0201b026024,0x0020300203002010020101b020020310031002012772,0x002030020100203002012222,0x004030040100403004012222,0x01b020150203501015022222,0x0040300403001020010201b020050300801001022772,0x00a0100a010600,0x0020300203002010020101b0201d01002012762]⟩
def n64 : Entry := ⟨8, [272,372], 383, [0x00203002032020,0x00203002030020300203100372470,0x00203002030440,0x0000,0x0000,0x0000,0x0000,0x0150200a034004,0x0000,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00203048010440,0x00a03048010440,0x0000,0x0000,0x01502048010440,0x00503048010440,0x04701002036000,0x02a0100a036000,0x002030020100203002012222,0x004030040100403004012222,0x01c01015026000,0x005030010100203001012222,0x0480101b010480101b012222]⟩
def n65 : Entry := ⟨8, [272,357], 479, [0x00a030020300a030020300203002037206,0x00203002030020300203100382470,0x002030020300203002034444,0x00203004030440,0x004030040300403004034444,0x0000,0x00203048010440,0x0150400a030480100a034444,0x0000,0x0000,0x002030020302401002031003c2470,0x01b0200a030040300a034444,0x00203002032020,0x00403004032020,0x0000,0x00a03002036000,0x00203002036000,0x002030020300203002032222,0x004030040300403004032222,0x01d010150304801015032222,0x01d0101b010040301b012222,0x05b01002034004,0x01b020010400403004034444,0x0000,0x0000,0x0000,0x00501005016000,0x01b010040300403004034444]⟩
def n66 : Entry := ⟨8, [272,374], 383, [0x00203002032020,0x00203002030020300203100392470,0x00203002030440,0x00203004030440,0x00403004030440,0x0000,0x00203048010440,0x00a03048010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b0200a034004,0x0000,0x00403004032020,0x02401048012020,0x00503004030440,0x02401002036000,0x0240100a036000,0x002030020100203002012222,0x004030040100403004012222,0x024010150104801015012222,0x005030010100403001012222,0x01c0101c016000]⟩
def n67 : Entry := ⟨9, [784], 253, [0x002010020100201002010020100201a8a8,0x002010020100201002018888,0x001020010200201002018888,0x002010020100201002018888,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x002010020100201002018888,0x002010020100201002018888,0x004010040100401004018888,0x048010150204801015028888,0x0050100501005010050110044005018cc8,0x0020100a010020100e0,0x002010020100201002018888,0x004010040100401004018888,0x00a0100a0100a0100a018888,0x001020040100401004018888,0x00a0100a0100a0100a018888]⟩
def n68 : Entry := ⟨8, [784,357], 477, [0x002030020300203002030020300203a8a8,0x002030020300203002038888,0x001040010400203002038888,0x002030020300203002038888,0x002030020300203002038888,0x004030040300403004038888,0x002030020300203002030020300203a8a8,0x002030020300203002030020300203a8a8,0x004030040300403004030040300403a8a8,0x01b020150400203015048888,0x0020300a030020300e0,0x002030020300203002038888,0x004030040300403004038888,0x00a0300a0300a0300a038888,0x00a0300a030040300a038888,0x002030020300203002038888,0x002030020300203002038888,0x004030040300403004038888,0x030010020300203002038888,0x005010050100501e000,0x00a030010400403004038888]⟩
def n69 : Entry := ⟨9, [288], 251, [0x002010020100201002010020110033002011000200201acf8,0x002010040100201002010020100201c88c,0x004010040100401004018888,0x0020100201002010020110046002018cc8,0x0150100a011005100a018888,0x004010040100401004018888,0x0020100201002010020100501002018cc8,0x001020010200401004018888,0x004010040100401004018888,0x002010020100201002018888,0x002010020100201002011004a002018cc8,0x1005300a011005200a018888,0x004010040100401004018888,0x100560150110055015018888,0x0050100501005010050110058005018cc8,0x002010020100201e000,0x002010020100201002018888,0x002010010200201002018888,0x002010020100201002018888,0x002010020100201002018888,0x002010020100201002018888]⟩
def n70 : Entry := ⟨8, [288,320], 506, [0x004010040100401004018888,0x0150100a030150100a038888,0x004010040100401004010040100401a8a8,0x001040010400401004018888,0x004010040100401004018888,0x0020100201002010020100201002018cc8,0x0350100a030480100a038888,0x004010040100401004018888,0x0150101501015010150110047015018cc8,0x0050100501005010050110048005018cc8,0x002010020100201002018888,0x002010010400201002018888,0x002010020100201002010020100201c88c,0x002010020100201002018888,0x002010020100201002018888,0x02a0102a0100a0302a011003700a03a8a8,0x0040100401004010040100401004018a8a,0x002010020100201e000,0x002010020100201002010020100201a8a8,0x02a0102a0102a0102a011004902a01a8a8,0x0020100201002010020100201002018a8a]⟩
def n71 : Entry := ⟨7, [288,320,356], 1002, [0x0000,0x0000,0x0000,0x03501048012020,0x0000,0x00505002050440,0x0000,0x0000,0x0000,0x00205002050440,0x02a01048012020,0x0000,0x0000,0x02a0102a014004,0x0000,0x0000,0x00405004052020,0x00505002052020,0x01501015016000,0x00201002010202,0x00201002010202]⟩
def n72 : Entry := ⟨7, [288,320,357], 986, [0x0000,0x0000,0x00405004052020,0x0000,0x00405004052020,0x01505002050440,0x0000,0x0000,0x00205002054004,0x00205002050440,0x02a01048012020,0x00405004050202,0x00205002056000,0x02a01002052020,0x00205002050202,0x0000,0x0000,0x00205002050440,0x00501005016000,0x0000,0x00205002050440]⟩
def n73 : Entry := ⟨7, [288,320,390], 762, [0x0000,0x0000,0x00405004052020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00505002050440,0x0000,0x0000,0x0000,0x0000,0x0000,0x03501048012020,0x00401004010202,0x02401015056000,0x00505002052020,0x02a0102a016000,0x00201002010202]⟩
def n74 : Entry := ⟨8, [288,352], 506, [0x004010040100401004018888,0x0150300a030480100a038888,0x004010040100401004018888,0x001040010400401004018888,0x004010040100401004018888,0x002010020100201002018888,0x01b0200a030240100a038888,0x004010040100401004010040100401a8a8,0x01b021004d01503035011004c01503a8a8,0x005010050100501005010050110050005011004f00501acf8,0x002010020100201002018888,0x002010010400201002018888,0x002010020100201002018888,0x002010020100201002018888,0x002010020100201002010020100201c88c,0x024011004b00a03024011003900a03a8a8,0x0040100401004010040100401004018a8a,0x024011004e01503035011004901503a8a8,0x005010050100501005010050100501a8a8,0x002010020100201e000,0x0020100201002010020100201002018a8a]⟩
def n75 : Entry := ⟨7, [288,352,897], 762, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00a03024010440,0x00405004052020,0x02401035012020,0x00505024010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0240100a030060,0x00401004010202,0x02401035012020,0x00405005052020,0x00201002012020,0x00201002010202]⟩
def n76 : Entry := ⟨7, [288,352,356], 954, [0x0000,0x01503048012020,0x00405004052020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00205002050440,0x0000,0x03501048012020,0x0000,0x02401015034004,0x0000,0x0000,0x0000,0x00405004052020,0x01b02015036000,0x00505002052020,0x00201002010202,0x00201002010202]⟩
def n77 : Entry := ⟨7, [288,352,868], 954, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x02401024012020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00405004052020,0x01b02015030060,0x002050020501b0200505008012470,0x00201002010202,0x01b02024010600]⟩
def n78 : Entry := ⟨7, [288,352,900], 762, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01503024010440,0x00505024010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x02401024012020,0x00401004010202,0x02401015030060,0x00205005052020,0x00201002012020,0x00201002010202]⟩
def n79 : Entry := ⟨7, [288,352,357], 922, [0x004050040500405004058888,0x0150700a070480100a078888,0x004050040500405004058888,0x002050020500205002058888,0x002050010800205002058888,0x002050020500205002058888,0x0240100a070040500a078888,0x004050040500405004058888,0x024010150700205015078888,0x002050020500205002058888,0x01b020010800405004058888,0x004050040500405004058888,0x030010020500205002058888,0x002050020500205002058888,0x005010020500205002058888]⟩
def n80 : Entry := ⟨7, [288,352,357], 986, [0x0000,0x0000,0x0000,0x01b0200a070040500a072222,0x004050040500405004052222,0x01b020150700205015072222,0x0000,0x0000,0x0000,0x002050020500205002054444,0x02401004052020,0x00405004050202,0x02401002052020,0x00205002056000,0x00205002050202,0x0000,0x0000,0x0000,0x00501005016000,0x0000,0x00205002050440]⟩
def n81 : Entry := ⟨8, [288,321], 507, [0x002030020300a0100203100342470,0x00403002034004,0x0000,0x00203015010440,0x0150100a0100a0100a014206,0x00403004032020,0x00203005030440,0x0000,0x0000,0x0000,0x00203048010440,0x00a01048010440,0x0000,0x01501048010440,0x00503048010440,0x00203002036000,0x00203002030440,0x0000,0x0000,0x0000,0x0000,0x00203002030020100201047010020310037002012772,0x0150100a016000,0x004030040100403004012222,0x00a0100a016000,0x005030010200203001022222,0x0470101b020480101b022222,0x002030020100203002012222]⟩
def n82 : Entry := ⟨8, [288,353], 507, [0x002030020300a0100203100352470,0x00403002034004,0x00403004030440,0x00203048010440,0x00a01048010440,0x0000,0x00203005030440,0x0000,0x0000,0x0000,0x00203024010440,0x01b0200a0100a0100a014206,0x00403004032020,0x02401048012020,0x00503004030440,0x00203002036000,0x00203002030440,0x0000,0x0000,0x0000,0x0000,0x00203002030020100201024010020310039002012772,0x01b0200a016000,0x004030040100403004012222,0x024010150104801015012222,0x005030010200403001022222,0x00a0100a016000,0x002030020100203002012222]⟩
def n83 : Entry := ⟨8, [288,865], 507, [0x002030020300a0100203100362470,0x00403002034004,0x0000,0x00203035010440,0x0000,0x0000,0x00203005030440,0x0000,0x0000,0x0000,0x0020301b020440,0x00a0100a0101b0200a010642,0x00403004032020,0x01b02035012020,0x0050301b020440,0x00203002036000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0020300203002010020101b020020310054002012772,0x01b0200a010060,0x004030040100403004012222,0x01b020150103501015012222,0x0040300403001020010201b020050300801001022772,0x00a0100a010600,0x002030020100203002012222]⟩
def n84 : Entry := ⟨7, [288,865,384], 762, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00a0501b020440,0x00403004032020,0x01b02035012020,0x0050301b020440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00203002030240100a052460,0x00401004010202,0x02401035012020,0x00403005032020,0x00201002012020,0x00201002010202]⟩
def n85 : Entry := ⟨8, [288,356], 507, [0x00203002030480100203100032470,0x00403002034004,0x0000,0x00203002030150100203100472470,0x01501048012020,0x00403004032020,0x00203005030440,0x0000,0x0000,0x0000,0x002030020303501002031004c2470,0x03501048012020,0x0000,0x01b020150101501015014206,0x00503002030440,0x00203002036000,0x0000,0x0000,0x00203002030440,0x0000,0x00203002030440,0x00203002030020100201035010020310049002012772,0x0350100a010480100a012222,0x004030040100403004012222,0x01b02015016000,0x005030020100203002012222,0x01501015016000,0x002030020100203002012222]⟩
def n86 : Entry := ⟨8, [288,868], 507, [0x00203002030240100203100082470,0x00403002034004,0x0000,0x00203015010440,0x0000,0x0000,0x00203005030440,0x0000,0x0000,0x0000,0x002030020301b02002031004d2470,0x01b02024012020,0x0000,0x015010150101b02015010642,0x0050301b020440,0x00203002036000,0x0000,0x0000,0x0000,0x0000,0x00203002030440,0x0020300203002010020101b020020310057002012772,0x01b0200a010240100a012222,0x004030040100403004012222,0x01b02015010060,0x0020300203002010020101b020050300801002012772,0x01501015010600,0x002030020100203002012222]⟩
def n87 : Entry := ⟨7, [288,868,384], 762, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0150501b020440,0x0050301b020440,0x0000,0x0000,0x0000,0x0000,0x0000,0x02401024012020,0x00401004010202,0x00203015052020,0x00203005032020,0x00201002012020,0x00201002010202]⟩
def n88 : Entry := ⟨8, [288,357], 475, [0x002030020300203002030020310038002031000e00203acf8,0x002030040300203002030020300203c88c,0x004030040300403004038888,0x0020300203002030020310048002038cc8,0x0150300a030480100a038888,0x004030040300403004038888,0x002030020300203002030020310050002031004f00203acf8,0x01b0200a030040300a038888,0x004030040300403004030040300403a8a8,0x01b020150300203015038888,0x002030020300203e000,0x002030020300203002038888,0x002030010400203002038888,0x002030020300203002038888,0x0020300203002030020300203002038cc8,0x0020300203002030020310059002038cc8,0x01b020010400403004038888,0x004030040300403004038888,0x030010020300203002038888,0x005010050100501e000,0x002030020300203002038888]⟩
def n89 : Entry := ⟨7, [288,357,384], 986, [0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x00203002030440,0x0000,0x00403004032020,0x03001002032020,0x00501005016000,0x00203002030202,0x03c01004032020,0x00403004030202,0x03001002032020,0x0050100501005017000,0x00203002030202,0x00203002036000]⟩
def n90 : Entry := ⟨9, [800], 251, [0x002010020100201002010020100201a8a8,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x004010040100401004018888,0x002010020100201002018888,0x001020010200401004018888,0x004010040100401004018888,0x002010020100201002018888,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x004010040100401004018888,0x015010150101501015018888,0x005010050100501005011005b005018cc8,0x00201002010020100e0,0x002010020100201002018888,0x001020020100201002018888,0x002010020100201002018888,0x002010020100201002018888,0x002010020100201002018888]⟩
def n91 : Entry := ⟨8, [800,357], 475, [0x002030020300203002030020300203a8a8,0x002030020300203002038888,0x004030040300403004038888,0x002030020300203002038888,0x00a0300a0300a0300a038888,0x004030040300403004038888,0x002030020300203002030020300203a8a8,0x00a0300a030040300a038888,0x004030040300403004030040300403a8a8,0x015030150300203015038888,0x00203002030020300e0,0x002030020300203002038888,0x001040020300203002038888,0x002030020300203002038888,0x0020300203002030020300203002038cc8,0x002030020300203002038888,0x00a030010400403004038888,0x004030040300403004038888,0x015030020300203002038888,0x005010050100501e000,0x002030020300203002038888]⟩
def n92 : Entry := ⟨9, [320], 255, [0x00201002010020100201002011003a002011001100201acf8,0x002010020100201002010020100201002011004600201acf8,0x002010020100201002018888,0x002010020100201002018888,0x004010040100401004018888,0x001020010200201002018888,0x00201015010020100201002010020100201ca0e,0x0150100a020150100a028888,0x002010020100201002018888,0x004010040100401004010040100401a8a8,0x002010020100201002018888,0x001020010200401004018888,0x002010020100201002018888,0x004010040100401004018888,0x0020100201002010020100201002018cc8,0x002010020100201002011005d002018cc8,0x0350100a020480100a028888,0x002010020100201002018888,0x004010040100401004018888,0x0150101501015010150110060015018cc8,0x0050100501005010050110061005018cc8,0x002010150100201e000,0x02a0102a0100a0200a0102a011004000a0200a01aaaa,0x0020100201002010020100201002010020100201aaaa,0x0040100401004010040100401004010040100401aaaa,0x002010020100201e000,0x0020100201002010020100201002010020100201aaaa,0x02a0102a0102a0101b0102a011006202a0101b01aaaa]⟩
def n93 : Entry := ⟨8, [320,352], 510, [0x0000,0x0000,0x0000,0x0000,0x0000,0x00401004012020,0x0000,0x0000,0x0000,0x00201002010440,0x0000,0x0000,0x00401004012020,0x015030150303501015031005e2470,0x005010050103501005011005f2470,0x02a01048012020,0x00201002012020,0x00401004012020,0x00201002016000,0x0000,0x02a0101b0102a0101b014206,0x03501048012020,0x00201002012020,0x0000,0x024010150101503015014206,0x0000,0x00201002016000,0x01b01015010150301501015014207]⟩
def n94 : Entry := ⟨7, [320,352,356], 942, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x02a01048012020,0x00205002052020,0x00405004052020,0x0000,0x03501048012020,0x00205002052020,0x0000,0x0000,0x01b010150101503015014206,0x0000,0x0000,0x00405004052020,0x00505002052020,0x01b010020100205002014206,0x015010020100205002014206]⟩
def n95 : Entry := ⟨7, [320,352,357], 926, [0x0000,0x0000,0x0000,0x0000,0x0000,0x00405004052020,0x02a01048012020,0x00205002052020,0x00405004052020,0x00205002056000,0x0000,0x00205002052020,0x0000,0x02401015074004,0x01b01015074004,0x0000,0x0000,0x0000,0x00205002050440,0x03001002054004,0x0000]⟩
def n96 : Entry := ⟨8, [320,356], 495, [0x00203002030480100203100122470,0x00203002030020300203100472470,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002030020303501002031005e2470,0x03501048012020,0x00203002032020,0x0000,0x00503002030440,0x01501002036000,0x02a01048012020,0x00203002032020,0x00403004032020,0x0000,0x02a0101b0102a0101b014206,0x035010020100203002014206,0x0000,0x0000,0x00403004032020,0x00503002032020,0x01501015016000,0x01b01002010020300201002014207]⟩
def n97 : Entry := ⟨8, [320,357], 479, [0x00203002030480100203100142470,0x00203002030020300203100482470,0x0000,0x0000,0x0000,0x0000,0x015030020300203002034206,0x0000,0x0000,0x00403004032020,0x002030020303501002031005f2470,0x0000,0x00203002032020,0x00403004032020,0x01503002030440,0x01503002036000,0x02a0100a030480100a032222,0x002030020300203002032222,0x004030040300403004032222,0x00203002036000,0x02a0101b010020301b012222,0x0000,0x0000,0x0000,0x0000,0x00203002030440,0x00501005016000,0x030010020300203002034444]⟩
def n98 : Entry := ⟨8, [320,374], 383, [0x00203002030480100203100162470,0x00203002030020300203100492470,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00503002030440,0x03501002036000,0x0350100a010480100a012222,0x002030020100203002012222,0x004030040100403004012222,0x02401015036000,0x005030020100203002012222,0x02a0102a016000]⟩
def n99 : Entry := ⟨9, [352], 255, [0x00201002010020100201002011003b002011001700201acf8,0x002010020100201002010020100201002011004a00201acf8,0x002010020100201002018888,0x0020100201002010020100401002018cc8,0x004010040100401004018888,0x001020010200201002018888,0x002010020100201002011005d002018cc8,0x0150200a020480100a028888,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x001020010200401004018888,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x0020101b010020100201002010020100201ca0e,0x01b0100a020240100a028888,0x002010020100201002018888,0x004010040100401004010040100401a8a8,0x01b011006601502035011006501502a8a8,0x00501005010050100501005011006a005011006800501acf8,0x0020101b0100201e000,0x024011006400a0200a01024011004200a0200a01aaaa,0x0020100201002010020100201002010020100201aaaa,0x0040100401004010040100401004010040100401aaaa,0x0240110067015020150103501100620150201501aaaa,0x0050100501005010050100501005010050100501aaaa,0x002010020100201e000]⟩
def n100 : Entry := ⟨8, [352,881], 383, [0x00203002032020,0x002030020300203002031004b2470,0x0000,0x00203004030440,0x0000,0x0000,0x00203035010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00a02024010440,0x0000,0x00403004032020,0x02401035012020,0x00503024010440,0x002030020100203002012222,0x0240100a020060,0x002030020100203002012222,0x004030040100403004012222,0x024010150103501015012222,0x004030010100503001012222,0x0020100a0100201002032222]⟩
def n101 : Entry := ⟨8, [352,356], 447, [0x00203002030480100203100182470,0x002030020300203002031004c2470,0x0000,0x00203004030440,0x0000,0x0000,0x002030020301502002031005e2470,0x01502048012020,0x00203002032020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b01002036000,0x03501048012020,0x00203002032020,0x0000,0x024010150101502015014206,0x0000,0x035010020100203002014206,0x0000,0x0000,0x00403004032020,0x01b01015026000,0x00503002032020,0x01501002010020300201002014207]⟩
def n102 : Entry := ⟨8, [352,868], 447, [0x002030020302401002031001a2470,0x002030020300203002031004d2470,0x0000,0x00203004030440,0x0000,0x0000,0x00203015020440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b01002036000,0x02401024012020,0x00203002032020,0x0000,0x01501015010202,0x0000,0x01b010020100203002014206,0x0000,0x0000,0x00403004032020,0x01b01015020060,0x002030020301b0100503008012470,0x01b01024010600]⟩
def n103 : Entry := ⟨8, [352,884], 383, [0x002030020302401002031001e2470,0x002030020300203002031004e2470,0x0000,0x0000,0x0000,0x0000,0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01502024010440,0x00503024010440,0x002030020100203002012222,0x0240100a010240100a012222,0x002030020100203002012222,0x004030040100403004012222,0x02401015020060,0x002030020100503002012222,0x002010150100201002032222]⟩
def n104 : Entry := ⟨8, [352,357], 415, [0x00203002030020300203002031003c002031001f00203acf8,0x002030020300203002030020300203002031004f00203acf8,0x002030020300203002038888,0x0020300203002030020300403002038cc8,0x004030040300403004038888,0x001040010400203002038888,0x002030020300203002031005f002038cc8,0x0150400a040480100a048888,0x002030020300203002038888,0x004030040300403004038888,0x0020301b0100203e000,0x0240100a040040300a048888,0x002030020300203002030020300203a8a8,0x004030040300403004030040300403a8a8,0x024010150400203015048888,0x002031006900203002030020300203c88c,0x01b010010400403004038888,0x002030020300203002038888,0x004030040300403004038888,0x030010020300203002038888,0x005010050100203002030020300203c88c]⟩
def n105 : Entry := ⟨7, [352,357,896], 926, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x03001002032020,0x00203002030202,0x01b01004032020,0x00203002032020,0x00403004032020,0x03001002032020,0x00104002030202,0x00203002030600]⟩
def n106 : Entry := ⟨8, [352,357], 479, [0x00203002030240100203100202470,0x00203002030020300203100502470,0x0000,0x00203004030440,0x0000,0x0000,0x00203035010440,0x0000,0x0000,0x0000,0x01b010020301b010020300203002037206,0x01b0100a040040300a042222,0x002030020300203002032222,0x004030040300403004032222,0x01b010150400203015042222,0x01b01002036000,0x0240100a030040300a032222,0x002030020300203002032222,0x004030040300403004032222,0x024010150300203015032222,0x00203002036000,0x04001002034004,0x0000,0x0000,0x0000,0x0000,0x00501005016000,0x005010020300203002034444]⟩
def n107 : Entry := ⟨9, [864], 255, [0x002010020100201002010020100201a8a8,0x002010020100201002010020100201a8a8,0x002010020100201002018888,0x002010020100201002018888,0x004010040100401004018888,0x001020010200201002018888,0x002010020100201002018888,0x0150200a020480100a028888,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x001020010200401004018888,0x002010020100201002018888,0x004010040100401004018888,0x002010020100201002018888,0x0020100201002010020101b0100201002010eca,0x01b0100a0201b0100a028888,0x002010020100201002018888,0x004010040100401004010040100401a8a8,0x01b0101b010150201b010480101502a8a8,0x005010050100501005010050101b01005011006c00501acf8,0x0020101b010020100e0,0x01b0101b0100a0200a0101b010480100a0200a01aaaa,0x0020100201002010020100201002010020100201aaaa,0x0040100401004010040100401004010040100401aaaa,0x01b0101b01015020150101b01048010150201501aaaa,0x0050100501005010050100501005010050101b01005011006d0050100501affa,0x0020100201002010e00]⟩
def n108 : Entry := ⟨8, [864,357], 415, [0x002030020300203002030020300203a8a8,0x002030020300203002030020300203a8a8,0x002030020300203002038888,0x002030020300203002038888,0x004030040300403004038888,0x001040010400203002038888,0x002030020300203002038888,0x0150400a040480100a048888,0x002030020300203002038888,0x004030040300403004038888,0x0020301b010020300e0,0x01b0100a040040300a048888,0x002030020300203002030020300203a8a8,0x004030040300403004030040300403a8a8,0x01b010150400203015048888,0x002030020300203002038888,0x01b010010400403004038888,0x002030020300203002038888,0x004030040300403004038888,0x030010020300203002038888,0x005010050100501e000]⟩
def n109 : Entry := ⟨8, [864,373], 351, [0x002030020300203002030020300203a8a8,0x002030020300203002030020300203a8a8,0x002030020300203002038888,0x002030020300203002038888,0x004030040300403004038888,0x001040010400203002038888,0x002030020300203002038888,0x00e0100a0400e0100a048888,0x002030020300203002038888,0x004030040300403004038888,0x002030020300203002038888,0x00e0100a040040300a048888,0x002030020300203002038888,0x004030040300403004030040300403a8a8,0x01b010150400203015048888,0x002030020300203002038888,0x00e010010400403004038888,0x002030020300203002038888,0x004030040300403004038888,0x030010020300203002038888,0x005010050100203002030020300203a8a8]⟩
def n110 : Entry := ⟨9, [305], 255, [0x004010040100202004010040100202a8a8,0x002020040100202002020040100202a8a8,0x0020200a0100a01002028888,0x004010020200401002028888,0x00401004010040100a01004010040100401ca0e,0x001020010200401002028888,0x004010020200401002028888,0x00a0100a0100a0100a018888,0x00a010020200a01002028888,0x0040100401004010040110071004018cc8,0x004010020200401002028888,0x0010200102001020040100401004018cc8,0x005020020200a01002028888,0x004010040100401004018888,0x002020020200a01005028888,0x004010020200401002028888,0x00a0100a0100a0100a011006f00a018cc8,0x00a010020200a01002028888,0x0040100401004010040110072004018cc8,0x048010150204801015028888,0x00c010050200c0100c0110075005028cc8,0x0040100401002020020100401004010020200201aaaa,0x004010040100401e000,0x00a0100a01001020010100a0100a010020200101aaaa,0x0040100a0100401e000,0x01d0101d01015020090101d01100740150201501aaaa,0x0040100401001020010100401004010040100101aaaa,0x01d0101d0101d0101b0101d011007601d0101b01aaaa]⟩
def n111 : Entry := ⟨8, [305,353], 509, [0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x00403048010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004030480100403100702470,0x04801048012020,0x00c01004030440,0x00403004032020,0x00a0100a012020,0x00a01004036000,0x01d01048012020,0x0000,0x01d0101b0101d0101b014206,0x00403004032020,0x0000,0x024010040100403004014206,0x0000,0x00c01004032020,0x00a0100a016000,0x01b01004010040300401004014207]⟩
def n112 : Entry := ⟨7, [305,353,355], 949, [0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x00a0500a052020,0x01d01048012020,0x0000,0x00403004032020,0x0000,0x0000,0x00c05004032020,0x01b010040100403004014206,0x0000,0x0000,0x02401048012020,0x0000,0x01b0100a0100a0500a014206,0x0040100a0100401004034206]⟩
def n113 : Entry := ⟨8, [305,323], 503, [0x00401004012020,0x00401004012020,0x0000,0x00401004012020,0x00a0300a032020,0x00204002040202,0x0000,0x00104004010440,0x0000,0x0020400a030440,0x0000,0x00a03048010440,0x0000,0x01502048010440,0x00c03048010440,0x00401004012020,0x00401004016000,0x00a0300a032020,0x01d010090101502009014206,0x00103001030202,0x01d01048012020,0x0000,0x03b0100a0100a0300a014206,0x0000,0x00401004016000,0x0000,0x04801048012020,0x0090100a010090100a01009014207]⟩
def n114 : Entry := ⟨8, [305,355], 503, [0x00401004012020,0x00401004012020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00104004010440,0x0000,0x0000,0x00401004012020,0x00a0300a030480100a03100702470,0x0000,0x0000,0x00c0300c030480100c03100732470,0x00401004012020,0x00401004016000,0x00a0300a032020,0x01d01048012020,0x0000,0x01d0101b0101d0101b014206,0x0000,0x03c0100a0100a0300a014206,0x0000,0x02401048012020,0x0000,0x00401004016000,0x01b0100a0100a0300a0100a014207]⟩
def n115 : Entry := ⟨7, [305,355,357], 919, [0x00405004052020,0x00405004052020,0x0000,0x0000,0x0000,0x0000,0x00405004052020,0x00405004056000,0x00a0700a072020,0x01d01048012020,0x0000,0x03c0100a074004,0x0000,0x0000,0x01b0100a074004,0x0000,0x00108004050440,0x0000,0x0000,0x01b01004054004,0x0000]⟩
def n116 : Entry := ⟨8, [305,372], 383, [0x00403004032020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00a03048010440,0x0000,0x00403048010440,0x01502048010440,0x00c03048010440,0x004030020100403002012222,0x03b0100a036000,0x00a030010100a03001012222,0x02301004036000,0x01d01015026000,0x00c030010100403001012222,0x0480101b010480101b012222]⟩
def n117 : Entry := ⟨8, [305,357], 479, [0x00403004032020,0x00403004032020,0x0000,0x0000,0x0040300a0300403004034206,0x0000,0x0000,0x0000,0x0000,0x00403048010440,0x00403004032020,0x00a03004030440,0x00a0300a032020,0x00403004030480100403100732470,0x0000,0x004030020300403002032222,0x00403004036000,0x00a030010300a03001032222,0x00a03004036000,0x01d010090304801015032222,0x01d0101b010040301b012222,0x0000,0x00104004030440,0x0000,0x0000,0x0000,0x00502005026000,0x01b010040300403004034444]⟩
def n118 : Entry := ⟨8, [305,374], 383, [0x00403004032020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403048010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00c03004030440,0x004030020100403002012222,0x03c0100a036000,0x00a030010100a03001012222,0x02401004036000,0x024010090104801009012222,0x00c030010100403001012222,0x01d0101d016000]⟩
def n119 : Entry := ⟨9, [321], 255, [0x00a0100a010020200a011003d00202a8a8,0x0020200a0100202002021005100202a8a8,0x0020200a0100a0100a0100a01002028cc8,0x004020020200402002028888,0x0040200a0100a01004028888,0x001020010200a01002028888,0x015010020201501002028888,0x00a010150100a0100a0100a0100a0100a01ca0e,0x00a010020200a01002028888,0x015010150100402015011007800402a8a8,0x005020020200502002028888,0x001020010200a01005028888,0x005020020200a01002028888,0x005020040200c01004028888,0x002020020200a01005028888,0x048010020204801002028888,0x00a0100a0100a0100a010480100a018cc8,0x00a010020200a01002028888,0x048010040204801004028888,0x0150101501015010150104801015018cc8,0x00c010050200c0100c0104801005028cc8,0x0470104701002020020104701100400020200201aaaa,0x00a010150100a01e000,0x00a0100a01002020020100a0100a010020200201aaaa,0x0470104701004020040104701100740040200401aaaa,0x00a0100a0100a01e000,0x00a0100a01001020010100a0100a010050200101aaaa,0x04701047010470101b0104701048010470101b01aaaa]⟩
def n120 : Entry := ⟨8, [321,323], 495, [0x00402004022020,0x00402004022020,0x00a0300a030440,0x00402004022020,0x0040200a032020,0x0010400a032020,0x0000,0x0000,0x0000,0x00504004024004,0x0000,0x00a03048010440,0x0000,0x00402048010440,0x00c03048010440,0x00402004022020,0x0150100a036000,0x00203002030202,0x023010040100402004014206,0x00a03004022020,0x04701048012020,0x0000,0x03b0100a0100a0300a014206,0x0000,0x00902004026000,0x0000,0x04801048012020,0x0040100a010040100402004014207]⟩
def n121 : Entry := ⟨9, [353], 255, [0x00a0100a010020200a011003e00202a8a8,0x0020200a0100202002021005200202a8a8,0x0020200a0100a0100a0100a01002028cc8,0x004020020200402002028888,0x0040200a0100a0100a011006f004028cc8,0x001020010200a01002028888,0x015020020204801002028888,0x00a0100a0100a0100a010480100a018cc8,0x00a010020200a01002028888,0x015020040204801004028888,0x005020020200502002028888,0x001020010200a01005028888,0x005020020200a01002028888,0x005020040200c01004028888,0x002020020200a01005028888,0x01b010020202401002028888,0x00a0101b0100a0100a0100a0100a0100a01ca0e,0x00a010020200a01002028888,0x01b010480100402048011007a00402a8a8,0x01b010480101502048010480101502a8a8,0x00c010050200c0100c0104801005028cc8,0x0240104801002020020102401100420020200201aaaa,0x00a0101b0100a01e000,0x00a0100a01002020020100a0100a010020200201aaaa,0x0240104801004020040104801100760040200401aaaa,0x0240104801015020150104801048010150201501aaaa,0x00c0100c01001020010100c0100c010050200101aaaa,0x00a0100a0100a01e000]⟩
def n122 : Entry := ⟨8, [353,355], 447, [0x00402004022020,0x00402004022020,0x00a0300a030440,0x00402004022020,0x00402004020040200a03100702470,0x0010400a032020,0x0000,0x00a03048010440,0x0000,0x00402048010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00402004022020,0x01b0100a036000,0x0000,0x024010040100402004014206,0x0000,0x00c03004022020,0x0000,0x03c0100a0100a0300a014206,0x0000,0x01b01004026000,0x02401048012020,0x0000,0x0040100a010040100402004014207]⟩
def n123 : Entry := ⟨9, [865], 255, [0x00a0100a010020200a011003f00202a8a8,0x0020200a0100202002021005300202a8a8,0x0020200a0100a01002028888,0x004020020200402002028888,0x0040200a0100a01004028888,0x001020010200a01002028888,0x015020020203501002028888,0x00a0100a0100a0100a018888,0x00a010020200a01002028888,0x015020040204801004028888,0x005020020200502002028888,0x001020010200a01005028888,0x005020020200a01002028888,0x005020040200c01004028888,0x002020020200a01005028888,0x01b010020201b01002028888,0x00a0100a0100a0100a0101b0100a0100a010eca,0x00a010020200a01002028888,0x01b0101b010040201b011007d00402a8a8,0x01b0101b010150201b010480101502a8a8,0x00c010050200c0100c0101b01005028cc8,0x01b0101b01002020020101b011007c0020200201aaaa,0x00a0101b0100a0100e0,0x00a0100a01002020020100a0100a010020200201aaaa,0x01b0101b01004020040101b011007f0040200401aaaa,0x01b0101b01015020150101b01048010150201501aaaa,0x00c01008010050200c01001010010100c0101b0100c01100800010200101affa,0x00a0100a0100a010e00]⟩
def n124 : Entry := ⟨8, [865,368], 383, [0x002020020200a0300202100312470,0x00202002020020200202100542470,0x0000,0x00202004020440,0x0000,0x0000,0x00202035010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b01002024004,0x00a0301b010440,0x0000,0x00402004022020,0x01b01035012020,0x0050201b010440,0x01b01002026000,0x002020020200201002010240100a03002012762,0x002020020100202002012222,0x004020040100402004012222,0x024010150103501015012222,0x004020040100502004012222,0x0020100a0100201002022222]⟩
def n125 : Entry := ⟨8, [865,355], 447, [0x00402004022020,0x00402004022020,0x0000,0x00402004022020,0x0040200a032020,0x0010400a032020,0x0000,0x0000,0x0000,0x00402048010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00402004022020,0x01b0100a030060,0x0000,0x01b010040100402004014206,0x0000,0x004020040201b0100c031007e2470,0x0000,0x00a0100a010202,0x0000,0x01b01004026000,0x02401048012020,0x0000,0x01d0101b016000]⟩
def n126 : Entry := ⟨7, [865,355,373], 799, [0x00406004062020,0x00406004062020,0x0000,0x00406004062020,0x0040600a072020,0x00108008032020,0x0000,0x0000,0x0000,0x00406048010440,0x0000,0x0000,0x0000,0x01b01004066000,0x0000,0x0000,0x0000,0x0000,0x04001004064004,0x0000,0x0000]⟩
def n127 : Entry := ⟨8, [865,371], 383, [0x00402004022020,0x00402004022020,0x0000,0x00402004022020,0x0040200a032020,0x0010400a032020,0x0000,0x0000,0x0000,0x00402048010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00a0301b010440,0x0000,0x01b01004024004,0x0000,0x00c0301b010440,0x004020020100402002012222,0x004020040100a03004012222,0x00a030010100a03001012222,0x01b01004026000,0x024010090104801009012222,0x004020040100c03004012222,0x0040100a0100401004022222]⟩
def n128 : Entry := ⟨8, [865,373], 351, [0x008010080100204008010080100204a8a8,0x002040080100204002040080100204a8a8,0x0020400a0300a03002048888,0x004040020400404002048888,0x0040400a0300a03004048888,0x001040010400801002048888,0x008010020400801002048888,0x00a0300a0300a0300a038888,0x00a030020400a03002048888,0x015040040404801004048888,0x008010020400801002048888,0x00a0300a0300a0300a038888,0x00a030020400a03002048888,0x01b0101b010040401b011007e00404a8a8,0x01b010150400a03015048888,0x008010020400801002048888,0x00a030010400a03005028888,0x00a030020400a03002048888,0x040010040410081004048888,0x030010020400a0300a038888,0x005020050100104008010050100801a8a8]⟩
def n129 : Entry := ⟨7, [865,373,387], 863, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n130 : Entry := ⟨9, [338], 255, [0x002010020100201002010020100201a8a8,0x002010020100201002010020100201a8a8,0x002010020100201002018888,0x002010020100201002018888,0x0040200a0100a01004028888,0x0010200102001020020100501002018cc8,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x002010020100201002018888,0x014010040201401004028888,0x002010020100201002018888,0x001020010200501005018888,0x00201005010020100201002010020100201ca0e,0x005010040200501004028888,0x002010020100201002010020100201a8a8,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x002010020100201002018888,0x014010040201401004028888,0x015010150101501015018888,0x0050100501005010050110083005018cc8,0x0020100201002010020100201002010020100201aaaa,0x00a0100a01001020010100a0100a0100a0100101aaaa,0x002010050100201e000,0x0050100501001020010100501005010040200101aaaa,0x0020100201002010020100201002010020100201aaaa,0x002010020100201e000,0x0260102601026010080102601100840260101b01aaaa]⟩
def n131 : Entry := ⟨8, [338,357], 479, [0x00203002032020,0x00203002032020,0x0000,0x0000,0x0000,0x00104005010440,0x0000,0x0000,0x0000,0x0000,0x00203002032020,0x0000,0x00203002032020,0x01403014032020,0x0000,0x002030020300203002032222,0x00a030010300a03001032222,0x00501002036000,0x005010010300501001032222,0x002030020300203002032222,0x026010260102601008010020302601008017226,0x0000,0x0000,0x040010020100203002014206,0x0000,0x01503002032020,0x00501005016000,0x008010020300201002030020300201002014647]⟩
def n132 : Entry := ⟨8, [338,374], 383, [0x00203002032020,0x00203002032020,0x0000,0x0000,0x0000,0x00104005030440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00203002030202,0x0000,0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00503002030440,0x002030020100203002012222,0x00a030010100a03001012222,0x04001002036000,0x014030010100503001012222,0x015030020100203002012222,0x02901005036000,0x02601026016000]⟩
def n133 : Entry := ⟨9, [354], 255, [0x002010020100201002010020100201a8a8,0x002010020100201002010020100201a8a8,0x0020100201002010020100a0100201a8a8,0x002010020100201002018888,0x0040200a0100a01004028888,0x0010200102001020020101401002018cc8,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x0020100201002010020101501002018cc8,0x014010040201401004028888,0x002010020100201002018888,0x001020010200a01005028888,0x002010020100201002018888,0x005020040201401004028888,0x002010020100201002018888,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x0020101b010020100201002010020100201ca0e,0x014010040201401004028888,0x015010150101501015010150101501a8a8,0x01b010480100502048010480104801100881008600502acf8,0x0020100201002010020100201002010020100201aaaa,0x00a0100a0100a010030100a0100a0100a0100a01aaaa,0x0020101b0100201e000,0x0140101401001020010101401014010040200101aaaa,0x0150101501015010150101501015010150101501aaaa,0x0300104801005020050104801100840050200501aaaa,0x002010020100201e000]⟩
def n134 : Entry := ⟨8, [354,357], 415, [0x002030020300203002030020300203a8a8,0x002030020300203002030020300203a8a8,0x0020300203002030020300a0300203a8a8,0x002030020300203002038888,0x0040400a0300a03004048888,0x0010400104001040020301403002038cc8,0x002030020300203002038888,0x00a0300a0300a0300a038888,0x0020300203002030020301503002038cc8,0x014030040401403004048888,0x002030020300203002030020300203a8a8,0x00a0300a0300a0300a038888,0x0020301b0100203e000,0x014030140300104014030140300404a8a8,0x015030150300203015038888,0x002030020300203002038888,0x00a030010400a0300a038888,0x002031008700203002030020300203c88c,0x014030040401403004048888,0x015030020300203002038888,0x005020050100203002030020300203c88c]⟩
def n135 : Entry := ⟨7, [354,357,898], 923, [0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01503002032020,0x00203002030202,0x00203002032020,0x00a0300a032020,0x01403005022020,0x01503002032020,0x00104002030202,0x00203002030600]⟩
def n136 : Entry := ⟨8, [354,357], 447, [0x00203002032020,0x00203002032020,0x0020300a032020,0x0000,0x0000,0x00104005020440,0x0000,0x0000,0x00203015030440,0x0000,0x002030020300203002032222,0x001040010400a03005022222,0x002030020300203002032222,0x005020040401403004042222,0x002030020300203002032222,0x00203002032020,0x0000,0x01b01002036000,0x01403005022020,0x0000,0x029010050200501005010020300502005014746,0x0000,0x0000,0x040010020100203002014206,0x0000,0x01503002032020,0x00802005026000,0x00501002010020300201002014207]⟩
def n137 : Entry := ⟨9, [866], 255, [0x002010020100201002010020100201a8a8,0x002010020100201002010020100201a8a8,0x002010020100201002018888,0x002010020100201002018888,0x0040200a0100a01004028888,0x001020010200201002018888,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x002010020100201002018888,0x014010040201401004028888,0x002010020100201002018888,0x001020010200a01005028888,0x002010020100201002018888,0x005020040201401004028888,0x002010020100201002018888,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x0020100201002010020101b0100201002010eca,0x014010040201401004028888,0x015010150101501015010150101501a8a8,0x01b0101b010050201b0101b0101b011008b1008a00502acf8,0x0020100201002010020100201002010020100201aaaa,0x00a0100a0100a0100a0100a0100a0100a0100301aaaa,0x0020101b010020100e0,0x0140101401004020010101401014010010200101aaaa,0x0150101501015010150101501015010150101501aaaa,0x01b01008010050201b01005010050101b0101b011008d1008c0050200501affa,0x0020100201002010e00]⟩
def n138 : Entry := ⟨8, [866,357], 415, [0x002030020300203002030020300203a8a8,0x002030020300203002030020300203a8a8,0x002030020300203002038888,0x002030020300203002038888,0x0040400a0300a03004048888,0x001040010400203002038888,0x002030020300203002038888,0x00a0300a0300a0300a038888,0x002030020300203002038888,0x014030040401403004048888,0x002030020300203002030020300203a8a8,0x00a0300a0300a0300a038888,0x0020301b010020300e0,0x014030140300404014030140300104a8a8,0x015030150300203015038888,0x002030020300203002038888,0x00a030010400a0300a038888,0x002030020300203002038888,0x014030040401403004048888,0x015030020300203002038888,0x01b010260101b01e000]⟩
def n139 : Entry := ⟨8, [866,357], 447, [0x00203002032020,0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002030020300203002032222,0x001040010400a03005022222,0x002030020300203002032222,0x005020040401403004042222,0x002030020300203002032222,0x00203002032020,0x0000,0x01b01002030060,0x00502014032020,0x0000,0x008020050200501005010020300502005014746,0x0000,0x0000,0x00201002010202,0x0000,0x01503002032020,0x00802005026000,0x0260101b016000]⟩
def n140 : Entry := ⟨8, [866,373], 351, [0x002030020300203002030020300203a8a8,0x002030020300203002030020300203a8a8,0x002030020300203002038888,0x002030020300203002038888,0x0040400a0300a03004048888,0x001040010400203002038888,0x002030020300203002038888,0x00a0300a0300a0300a038888,0x002030020300203002038888,0x014030040401403004048888,0x002030020300203002038888,0x00a0300a0300a0300a038888,0x002030020300203002038888,0x014030040401403004048888,0x015030150300203015038888,0x002030020300203002038888,0x00a030010400a0300a038888,0x002030020300203002038888,0x014030040401403004048888,0x015030020300203002038888,0x005020050100203002030020300203a8a8]⟩
def n141 : Entry := ⟨8, [866,373], 383, [0x00203002032020,0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002030020300203002032222,0x001040010400a03005022222,0x002030020300203002032222,0x005020040401403004042222,0x002030020300203002032222,0x0000,0x0000,0x0000,0x0000,0x0000,0x008010050200203005024444,0x002030020100203002012222,0x00a030010100a03001012222,0x002030020100203002012222,0x005020040101403004012222,0x015030020100203002012222,0x00801005026000,0x005010020100203002012222]⟩
def n142 : Entry := ⟨9, [323], 255, [0x004010040100202004010040100202a8a8,0x002020040100202002020040100202a8a8,0x0020200a0200a02002028888,0x004010040100202004010040100202a8a8,0x004010040100401004011007100401a8a8,0x001020010200102004010140100202a8a8,0x004010040100202004010040100202a8a8,0x015010150100a02015011007800a02a8a8,0x0140100202002020140100202002028a8a,0x00401009010040100401004010040100401ca0e,0x004010020200401002028888,0x001020010200401004018888,0x005020020201401002028888,0x004010050200401004010040100401c88c,0x0020200202002020150110097005028cc8,0x004010020200401002028888,0x0480100a020480100a028888,0x014010020201401002028888,0x0040100401004010040110091004018cc8,0x015010150101501015011009a015018cc8,0x0480100502100ad100a51009b005028cc8,0x0040100401002020020100401004010020200201aaaa,0x03b011009000a0200a011008f1007400a0200a01aaaa,0x0140101401001020010101401014010020200101aaaa,0x004010090100401e000,0x004010040100401e000,0x03b01100b10020200201100b0100ae0050200201aaaa,0x03b01100b90480101b01100b7100b303b0101b01aaaa]⟩
def n143 : Entry := ⟨8, [323,369], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x03b0100a021001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x023011000,0x01d011000,0x0000,0x0000,0x00a011000]⟩
def n144 : Entry := ⟨8, [323,881], 383, [0x00403004032020,0x00403004032020,0x00a0200a020440,0x0000,0x00403004030440,0x0000,0x0000,0x00a02015030440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0480100a024004,0x0000,0x00403048010440,0x01503048010440,0x00c02048010440,0x004030020100403002012222,0x03b0100a020060,0x00a020020100a02002012222,0x004030040100403004012222,0x0040100a0100401004032222,0x004030010100a02001012222,0x03b0101b010480101b012222]⟩
def n145 : Entry := ⟨8, [323,355], 503, [0x00401004012020,0x00401004012020,0x0000,0x00401004012020,0x01503048012020,0x00204002040202,0x0000,0x0000,0x0000,0x00204100920440,0x00401004012020,0x04801048012020,0x0000,0x01503048010440,0x04801048010480110096100942470,0x00401004012020,0x04801048012020,0x01401014012020,0x00401004016000,0x0000,0x03b0101b0103b0101b014206,0x00401004012020,0x04801048012020,0x01401014012020,0x024010090101503009014206,0x00502005020202,0x00401004016000,0x01b01009010150300901009014207]⟩
def n146 : Entry := ⟨7, [323,355,340], 999, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100930010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005020001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n147 : Entry := ⟨6, [323,355,340,357], 1927, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004050001,0x0000]⟩
def n148 : Entry := ⟨7, [323,355,357], 919, [0x00405004052020,0x00405004052020,0x0000,0x00405004052020,0x01507048012020,0x00208002080202,0x00405004052020,0x04801048012020,0x01405014052020,0x00405004056000,0x00405004052020,0x0000,0x01405014052020,0x02401015074004,0x01b01015074004,0x0000,0x0000,0x0000,0x00208100950440,0x03001040014004,0x00502004054004]⟩
def n149 : Entry := ⟨6, [323,355,357,404], 1927, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0040d0001,0x0000,0x0000,0x002080001,0x004050001,0x0000,0x0000]⟩
def n150 : Entry := ⟨7, [323,355,357], 951, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00208100930110,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005020100,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004010001]⟩
def n151 : Entry := ⟨8, [323,340], 495, [0x00202002022020,0x00202002022020,0x0000,0x00202002022020,0x0040300a022020,0x00104002022020,0x00202002022020,0x00104004032020,0x00202002022020,0x00502004030040300403004034207,0x0000,0x0000,0x0000,0x00403100920440,0x00502100980440,0x00202002022020,0x0000,0x00202002022020,0x00903004036000,0x01e010020100202002014206,0x0000,0x00202002022020,0x00a02004032020,0x00202002020202,0x023010040100403004014206,0x00202002026000,0x02a01100992020,0x00201004010020100202002014207]⟩
def n152 : Entry := ⟨7, [323,340,357], 975, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100930010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x02a011000,0x002050001,0x0000,0x0000,0x0000,0x004030001,0x0000,0x0000,0x0000]⟩
def n153 : Entry := ⟨7, [323,340,390], 751, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004070001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002020001,0x0000,0x0000,0x0000,0x004010001]⟩
def n154 : Entry := ⟨8, [323,356], 495, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x00403048012020,0x00104014032020,0x0000,0x0000,0x0000,0x00504004034004,0x00403004032020,0x04801048012020,0x01403014032020,0x00403048010440,0x04801048010440,0x00403004032020,0x04801048012020,0x01403014032020,0x00903004036000,0x0000,0x03b0101b0103b0101b0101b014207,0x00403004032020,0x04801048012020,0x00202002020202,0x024010040100403004014206,0x04801100992020,0x01501015016000,0x01b01004010040300401004014207]⟩
def n155 : Entry := ⟨8, [323,357], 479, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x00403048012020,0x00104014032020,0x00403004032020,0x01503048012020,0x00204002040202,0x009030040300403004034206,0x00403004032020,0x0000,0x01403014032020,0x00403004030480100403100942470,0x01503048010440,0x004030020300403002032222,0x0480100a030480100a032222,0x014030010301403001032222,0x00903004036000,0x00403004036000,0x0480101b010480101b012222,0x0000,0x0000,0x0000,0x1009c004034004,0x002041009d0440,0x00502005026000,0x03001100a31009e040014444]⟩
def n156 : Entry := ⟨7, [323,357,899], 983, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005021000,0x002030100,0x0000]⟩
def n157 : Entry := ⟨7, [323,357,388], 975, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100950010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004070001,0x0000,0x0000,0x0000,0x0000,0x002040001,0x0000,0x02a011000,0x004030001,0x0000]⟩
def n158 : Entry := ⟨7, [323,357,391], 863, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x1009f002031001,0x100a0001031001,0x100a1001031001,0x0000,0x0000,0x100a21000,0x0000]⟩
def n159 : Entry := ⟨6, [323,357,391,912], 1374, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n160 : Entry := ⟨6, [323,357,391,913], 1373, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n161 : Entry := ⟨6, [323,357,391,914], 1371, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n162 : Entry := ⟨6, [323,357,391,918], 1311, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n163 : Entry := ⟨7, [323,357,647], 863, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002030010,0x0000,0x100a40010,0x0000]⟩
def n164 : Entry := ⟨6, [323,357,647,406], 1311, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n165 : Entry := ⟨8, [323,357], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00502004031001,0x00204100980110,0x0000,0x0000,0x0000,0x100960010,0x0000,0x005020100,0x0000,0x0000,0x0000,0x0000,0x0000,0x100a800203100a7002031111,0x0000,0x0000,0x0000,0x0000,0x100a6004011001,0x00202100990110,0x0000,0x0000,0x0300101e01100a903b011111]⟩
def n166 : Entry := ⟨7, [323,357,899], 759, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002010100]⟩
def n167 : Entry := ⟨7, [323,357,373], 863, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100a21000,0x008010001]⟩
def n168 : Entry := ⟨7, [323,357,885], 863, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002030010,0x0000,0x100a40010,0x008010100]⟩
def n169 : Entry := ⟨7, [323,357,391], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100aa002011001,0x100ab001011001,0x100ac001011001,0x0000,0x0000,0x0000,0x0000]⟩
def n170 : Entry := ⟨6, [323,357,391,912], 1150, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n171 : Entry := ⟨6, [323,357,391,913], 1149, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n172 : Entry := ⟨6, [323,357,391,914], 1147, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n173 : Entry := ⟨8, [323,613], 479, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x0040300c022020,0x00104005022020,0x00403004032020,0x00c0200c022020,0x00204002040202,0x009030040300403004034206,0x0000,0x0000,0x0000,0x00403048010440,0x01503048010440,0x004030020300403002032222,0x00c0200a0300c0200a032222,0x014030010300502001032222,0x00903004036000,0x00403004036000,0x0480101b010480101b012222,0x0000,0x0000,0x0000,0x00502004034004,0x00502005020440,0x00502048010060,0x002030050200502002034444]⟩
def n174 : Entry := ⟨8, [323,373], 383, [0x00202002022020,0x00202002022020,0x0000,0x00202002022020,0x0000,0x00104002022020,0x00202002022020,0x0000,0x0000,0x0000,0x00202002022020,0x00104004032020,0x0000,0x005020040300403004034206,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00502100a70440,0x002020020100202002012222,0x00a020010100403001012222,0x002020010100202001012222,0x02301004036000,0x01d01015036000,0x01e01005026000,0x100af00801100a9008012222]⟩
def n175 : Entry := ⟨7, [323,373,902], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100a20010,0x0000,0x0000,0x0000,0x0000,0x0000,0x005010001,0x0000]⟩
def n176 : Entry := ⟨8, [323,373], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004030001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01e01002021001,0x0000,0x0000,0x0000,0x0000,0x023011000,0x01d011000,0x0000,0x0000,0x002011000]⟩
def n177 : Entry := ⟨8, [323,885], 383, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x0000,0x00104005022020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005020040300403004036024,0x00204015032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00502100a80440,0x004030020100403002012222,0x004030010100c02001012222,0x007010020100502002012222,0x002010040300401005020020100201004012672,0x004010020100202002012222,0x01e01002020060,0x01e0100801100b2008012222]⟩
def n178 : Entry := ⟨7, [323,885,390], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100a40010,0x0000,0x0000,0x0000,0x0000,0x0000,0x005010100,0x0000]⟩
def n179 : Entry := ⟨8, [323,374], 383, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x00403048012020,0x00104014032020,0x00403004032020,0x01503048012020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x04801048012020,0x0000,0x0000,0x0000,0x04801048010440,0x004030020100403002012222,0x100b504801100b400a01048010480100a0100a017227,0x014030010101403001012222,0x02401004036000,0x02401015036000,0x100b600201100a9002012222,0x03b0103b016000]⟩
def n180 : Entry := ⟨7, [323,374,897], 637, [0x00407004072020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x04801048010440,0x00407004072020,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n181 : Entry := ⟨7, [323,374,897], 893, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00a010100]⟩
def n182 : Entry := ⟨7, [323,374,901], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n183 : Entry := ⟨8, [323,374], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x03b0103b011001,0x0000,0x100b800a021001,0x0000,0x024011000,0x024011000,0x0000,0x0000,0x01b011000]⟩
def n184 : Entry := ⟨7, [323,374,897], 765, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n185 : Entry := ⟨8, [323,886], 383, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x00403048012020,0x00104014032020,0x00403004032020,0x01503048012020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x01503015032020,0x04801048010440,0x004030020100403002012222,0x03b0100a010480100a012222,0x014030020101403002012222,0x004030040100403004012222,0x004010150100401004032222,0x01e0100501100ba005012222,0x03b01048010060]⟩
def n186 : Entry := ⟨7, [323,886,389], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n187 : Entry := ⟨9, [339], 255, [0x004010040100202004010040100202a8a8,0x002020040100202002020040100202a8a8,0x0020200a0200a02002028888,0x004010040100202004010040100202a8a8,0x004010040100401004018888,0x001020010200102004010050100202a8a8,0x004010020200401002028888,0x00c0100a0200c0100a028888,0x014010020201401002028888,0x004010040100401004018888,0x004010040100202004010040100202a8a8,0x001020010200102004010040100401a8a8,0x005010020200501002028888,0x00401005010040100401004010040100401ca0e,0x002020020200501005018888,0x004010020200401002028888,0x00c0100a0200c0100a028888,0x014010020201401002028888,0x004010040100401004018888,0x100bd01502100bc015028888,0x00501005010050100501100c0005018cc8,0x0040100401002020020100401004010020200201aaaa,0x0040100401001020010100401004010040100101aaaa,0x0050100501001020010100501005010020200101aaaa,0x004010050100401e000,0x01d0101d01002020020101d01100ae0150200201aaaa,0x004010040100401e000,0x01d0101d0101d010080101d01100c101d0101b01aaaa]⟩
def n188 : Entry := ⟨8, [339,356], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0240101d01100a901d011111]⟩
def n189 : Entry := ⟨8, [339,868], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00202100be0110,0x0000,0x0080101d01100bf01b011111]⟩
def n190 : Entry := ⟨7, [339,868,389], 735, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004010001]⟩
def n191 : Entry := ⟨7, [339,868,391], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n192 : Entry := ⟨8, [339,357], 479, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x0000,0x00104005012020,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x0000,0x01403014032020,0x00403004032020,0x0000,0x004030020300403002032222,0x004030010300403001032222,0x005010010300501001032222,0x00501004036000,0x01d0100203100a7002032222,0x01d0101d0101d01008010040301d01008017226,0x00403004032020,0x00c01004032020,0x0000,0x040010040100403004014206,0x0000,0x00501005016000,0x008010040300401004030040300401004014647]⟩
def n193 : Entry := ⟨8, [339,374], 383, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x0000,0x00104005032020,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x00104004032020,0x0000,0x00403004030202,0x0000,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x00503004030440,0x004030020100403002012222,0x00c030010100403001012222,0x014030010100503001012222,0x04001004036000,0x100c200201100a9002012222,0x01f01005036000,0x01d0101d016000]⟩
def n194 : Entry := ⟨7, [339,374,900], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n195 : Entry := ⟨9, [355], 255, [0x004010040100202004010040100202a8a8,0x002020040100202002020040100202a8a8,0x0020200a0200a02002028888,0x004010040100202004010040100202a8a8,0x004010040100401004011007200401a8a8,0x001020010200102004010140100202a8a8,0x004010020200401002028888,0x0150200a020480100a028888,0x014010020201401002028888,0x0040100401004010040110091004018cc8,0x004010020200401002028888,0x001020010200401004018888,0x005020020201401002028888,0x004010040100401004018888,0x0020200202100c6005028888,0x004010040100202004010040100202a8a8,0x01b011007d00a02048011007a00a02a8a8,0x014010020201401002028888,0x0040101b010040100401004010040100401ca0e,0x01b010150204801015028888,0x01b01100dc00502100da100d9100d8100d7100cf00502acf8,0x0040100401002020020100401004010020200201aaaa,0x03c01100c500a0200a01100c41007600a0200a01aaaa,0x0140101401001020010101401014010020200101aaaa,0x0040101b0100401e000,0x03c01100cd0150200901100c9100b30150201501aaaa,0x03c01100de0050200501100dd100c10050200501aaaa,0x004010040100401e000]⟩
def n196 : Entry := ⟨8, [355,369], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004030010,0x0000,0x03c0100a021001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x024011000,0x0000,0x0000,0x01d011000,0x00a011000]⟩
def n197 : Entry := ⟨8, [355,881], 383, [0x00403004032020,0x00403004032020,0x00a0200a020440,0x0000,0x00403004030440,0x0000,0x0000,0x0150400a024004,0x0000,0x00403048010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00a0203c010440,0x0000,0x0000,0x0000,0x00c0203c010440,0x004030020100403002012222,0x03c0100a020060,0x00a020020100a02002012222,0x004030040100403004012222,0x024010150104801015012222,0x004030010100c02001012222,0x0040100a0100401004032222]⟩
def n198 : Entry := ⟨8, [355,340], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100920010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100c70010,0x0000,0x0000,0x0000,0x0000,0x0000,0x100c8005011001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0230101f01100a902a011111]⟩
def n199 : Entry := ⟨7, [355,340,357], 927, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100930010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x023011000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004030001,0x0000]⟩
def n200 : Entry := ⟨7, [355,340,885], 863, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002010100]⟩
def n201 : Entry := ⟨8, [355,372], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100cc0010,0x0000,0x0000,0x0000,0x0000,0x02401015021001,0x0000,0x0000,0x0000,0x100ca00a021001,0x0000,0x024011000,0x0000,0x0000,0x03b011000,0x009011000]⟩
def n202 : Entry := ⟨7, [355,372,897], 765, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100cb0010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n203 : Entry := ⟨6, [355,372,897,357], 1693, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n204 : Entry := ⟨7, [355,372,357], 927, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x015060001,0x0000,0x100cb00a061001,0x0000,0x024011000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n205 : Entry := ⟨8, [355,884], 383, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x00403024012020,0x00104014032020,0x0000,0x0000,0x0000,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x02401024012020,0x0000,0x0000,0x01502024010440,0x02401024010440,0x004030020100403002012222,0x0240100a010240100a012222,0x014030020101403002012222,0x004030040100403004012222,0x02401015020060,0x01f0100201100ce002012222,0x004010150100401004032222]⟩
def n206 : Entry := ⟨7, [355,884,389], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002010001,0x0000,0x0000,0x0000]⟩
def n207 : Entry := ⟨8, [355,357], 415, [0x004030040300204004030040300204a8a8,0x002040040300204002040040300204a8a8,0x0020400a0400a04002048888,0x004030040300204004030040300204a8a8,0x004030040300403004031007300403a8a8,0x001040010400104004030140300204a8a8,0x004030020400403002048888,0x0150400a040480100a048888,0x014030020401403002048888,0x0040300403004030040310094004038cc8,0x004030040300204004030040300204a8a8,0x03c0100a040040300a048888,0x014030140300104014030140300204a8a8,0x0040301b0100403e000,0x03c0101504100cc015048888,0x004030020400403002048888,0x01b010010400403004038888,0x014030020401403002048888,0x00403100d000403004030040300403c88c,0x100d600204100d3015048888,0x005020050100403004030040300403c88c]⟩
def n208 : Entry := ⟨7, [355,357,899], 919, [0x00403004032020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x01b05004032020,0x0000,0x0000,0x00403004030202,0x00403004032020,0x01b01004032020,0x01403005022020,0x03001100d12020,0x00104004030202,0x00403004030600]⟩
def n209 : Entry := ⟨6, [355,357,899,404], 1431, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100d21000,0x0000,0x0000,0x0000]⟩
def n210 : Entry := ⟨5, [355,357,899,404,930], 2451, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n211 : Entry := ⟨7, [355,357,388], 927, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100950010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004070001,0x0000,0x0000,0x100d4002041001,0x100d5004031001,0x0000,0x02301004031001,0x0000]⟩
def n212 : Entry := ⟨6, [355,357,388,914], 1435, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n213 : Entry := ⟨6, [355,357,388,915], 1431, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n214 : Entry := ⟨7, [355,357,900], 927, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004070001,0x0000,0x0000,0x0000,0x03001004031001,0x0000,0x0000,0x0000]⟩
def n215 : Entry := ⟨8, [355,357], 447, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x0040300c022020,0x00104005022020,0x0000,0x0000,0x0000,0x00403100960440,0x004030020400403002042222,0x001040010400403004032222,0x005020020401403002042222,0x004030040300403004032222,0x0020400204100c7005022222,0x00403004032020,0x0000,0x01403005022020,0x01b01004036000,0x0000,0x01f010050200501005010040300502005014746,0x00403004032020,0x00c02004032020,0x0000,0x040010040100403004014206,0x0000,0x00802005026000,0x00501004010040300401004014207]⟩
def n216 : Entry := ⟨8, [355,357], 479, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x00403048012020,0x00104014032020,0x0000,0x0000,0x0000,0x00403048010440,0x004030020400403002042222,0x01b0100a040040300a042222,0x014030020401403002042222,0x01b010040301b010040300403004037206,0x01b010150404801015042222,0x004030020300403002032222,0x03c0100a030040300a032222,0x014030010301403001032222,0x01b01004036000,0x024010090304801015032222,0x00403004036000,0x0000,0x0000,0x0000,0x04001004034004,0x0000,0x00502005026000,0x005010040300403004034444]⟩
def n217 : Entry := ⟨8, [355,357], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b011000,0x0000,0x0080200502005021101,0x0000,0x0000,0x0000,0x0000,0x0000,0x01f010050100403005011111,0x0000,0x0000,0x0000,0x0000,0x04001004011001,0x0000,0x0000,0x0000,0x005010040100403004011111]⟩
def n218 : Entry := ⟨8, [355,613], 479, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x0040300c022020,0x00104005022020,0x0000,0x0000,0x0000,0x00403048010440,0x00403004032020,0x00c0200c022020,0x0000,0x01b010040300403004034206,0x0000,0x004030020300403002032222,0x00c020040300c0200a032222,0x014030010300502001032222,0x01b01004036000,0x024010090304801015032222,0x00403004036000,0x0000,0x0000,0x0000,0x00403005020440,0x0000,0x0050201b01100db0070,0x004030040300502004034444]⟩
def n219 : Entry := ⟨7, [355,613,390], 671, [0x00407004072020,0x00407004072020,0x0000,0x00407004072020,0x0040700c022020,0x00108005022020,0x0000,0x0000,0x0000,0x00407048010440,0x00407004072020,0x0000,0x01407005022020,0x01b01004076000,0x0000,0x0000,0x0000,0x0000,0x04001004074004,0x0000,0x00407004074004]⟩
def n220 : Entry := ⟨8, [355,869], 447, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x0040300c022020,0x00104005022020,0x0000,0x0000,0x0000,0x00403048010440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x0000,0x01403005022020,0x01b01004036000,0x0000,0x00501005010202,0x00403004032020,0x0040300c022020,0x0000,0x00401004010202,0x0000,0x0080200502100db0070,0x0080201d010600]⟩
def n221 : Entry := ⟨8, [355,373], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004030010,0x0000,0x0000,0x0000,0x0000,0x0000,0x01f01005021001,0x0000,0x0000,0x0000,0x0000,0x040011000,0x0000,0x0000,0x01d011000,0x005011000]⟩
def n222 : Entry := ⟨8, [355,885], 383, [0x00403004032020,0x00403004032020,0x0000,0x00403004032020,0x0000,0x00104005022020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00403004032020,0x00204100c82020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0050201f010440,0x004030020100403002012222,0x004030010100c02001012222,0x008010020100502002012222,0x004030040100403004012222,0x01f0100201100df002012222,0x01f01005020060,0x004010050100401004032222]⟩
def n223 : Entry := ⟨7, [355,885,388], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n224 : Entry := ⟨9, [867], 255, [0x004010040100202004010040100202a8a8,0x002020040100202002020040100202a8a8,0x0020200a0200a02002028888,0x004010020200401002028888,0x004010040100401004018888,0x001020010200401002028888,0x004010020200401002028888,0x0150200a020480100a028888,0x014010020201401002028888,0x004010040100401004018888,0x004010020200401002028888,0x001020010200401004018888,0x005020020201401002028888,0x004010040100401004018888,0x002020020204801005028888,0x004010040100202004010040100202a8a8,0x01b0101b0100a0201b010480100a02a8a8,0x014010020201401002028888,0x0040100401004010040101b0100401004010eca,0x01b010150201b01015028888,0x01b0101b010050201b0101b0101b01100e2100e100502acf8,0x0040100401002020020100401004010020200201aaaa,0x01b0101b0100a0200a0101b010480100a0200a01aaaa,0x0140101401002020010101401014010010200101aaaa,0x0040101b010040100e0,0x01b0101b01015020150101b01048010150200901aaaa,0x01b01008010050201b01005010050101b0101b01100e4100e30050200501affa,0x0040100401004010e00]⟩
def n225 : Entry := ⟨8, [867,357], 415, [0x004030040300204004030040300204a8a8,0x002040040300204002040040300204a8a8,0x0020400a0400a04002048888,0x004030020400403002048888,0x004030040300403004038888,0x001040010400403002048888,0x004030020400403002048888,0x0150400a040480100a048888,0x014030020401403002048888,0x004030040300403004038888,0x004030040300204004030040300204a8a8,0x01b0100a040040300a048888,0x014030140300204014030140300104a8a8,0x0040301b010040300e0,0x01b010150401b01015048888,0x004030020400403002048888,0x01b010010400403004038888,0x014030020401403002048888,0x004030040300403004038888,0x030010020404801015048888,0x01b0101d0101b01e000]⟩
def n226 : Entry := ⟨8, [867,357], 447, [0x00403004032020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004030020400403002042222,0x001040010400403004032222,0x005020020401403002042222,0x004030040300403004032222,0x002040020404801005022222,0x00403004032020,0x0000,0x00502014032020,0x01b01004030060,0x0000,0x008020050200501005010040300502005014746,0x00403004032020,0x00c02004032020,0x0000,0x00401004010202,0x0000,0x00802005026000,0x01d0101b016000]⟩
def n227 : Entry := ⟨8, [867,373], 351, [0x004030040300204004030040300204a8a8,0x002040040300204002040040300204a8a8,0x0020400a0400a04002048888,0x004030020400403002048888,0x004030040300403004038888,0x001040010400403002048888,0x004030020400403002048888,0x00e0100a0400e0100a048888,0x014030020401403002048888,0x004030040300403004038888,0x004030040300204004030040300204a8a8,0x00e0100a040040300a048888,0x014030020401403002048888,0x004030040300403004038888,0x01b010150401b01015048888,0x004030020400403002048888,0x00e010010400403004038888,0x014030020401403002048888,0x004030040300403004038888,0x030010020404801015048888,0x005020050100403004030040300403a8a8]⟩
def n228 : Entry := ⟨8, [867,373], 383, [0x00403004032020,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004030020400403002042222,0x001040010400403004032222,0x005020020401403002042222,0x004030040300403004032222,0x002040020404801005022222,0x00403004032020,0x0000,0x0000,0x0000,0x0000,0x008010050200403005024444,0x004030020100403002012222,0x00c020010100403001012222,0x005020020101403002012222,0x004030040100403004012222,0x030010020104801002012222,0x00801005026000,0x005010040100403004012222]⟩
def n229 : Entry := ⟨9, [340], 255, [0x002010020100201002010020100201a8a8,0x002010020100201002010020100201a8a8,0x002010020100201002018888,0x002010020100201002018888,0x0040200a0100a01004028888,0x001020010200201002018888,0x002010020100201002010020100201a8a8,0x00a0100a0100a0100a018888,0x002010020100201002010020100201a8a8,0x015010150100402015011009700402a8a8,0x002010020100201002010020100201a8a8,0x0010200102001020050100a0100501a8a8,0x002010020100201002010020100201a8a8,0x0050100402004020050100402004028a8a,0x00201002010020100201002010020100201ca0e,0x002010020100201002018888,0x00a0100a0100a0100a018888,0x002010020100201002018888,0x0480100402100c6004028888,0x015010150101501015018888,0x00501005010050100501100e6005018cc8,0x0020100201002010020100201002010020100201aaaa,0x00a0100a01001020010100a0100a0100a0100101aaaa,0x0020100201002010020100201002010020100201aaaa,0x02a0102a01004020040102a01100ae0040200401aaaa,0x002010020100201e000,0x002010020100201e000,0x02a0102a0102a010080102a01100e702a0101b01aaaa]⟩
def n230 : Entry := ⟨8, [340,357], 479, [0x00203002032020,0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x00203002032020,0x0000,0x00203002032020,0x01503100982020,0x00203002032020,0x0000,0x00203002032020,0x04801100c72020,0x0000,0x002030020300203002032222,0x00a030010300a03001032222,0x002030020300203002032222,0x02a0100403100a7004032222,0x00203002036000,0x02a0102a0102a01008010020302a01008017226,0x00203002032020,0x00a0300a032020,0x00203002032020,0x00402004020202,0x030010020100203002014206,0x00501005016000,0x008010020300201002030020300201002014647]⟩
def n231 : Entry := ⟨8, [340,374], 383, [0x00203002032020,0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x00203002032020,0x0000,0x00203002032020,0x01503100992020,0x00203002032020,0x0010400a032020,0x00203002032020,0x00404004040202,0x00203002030202,0x00203002032020,0x0000,0x00203002032020,0x0000,0x0000,0x00503002030440,0x002030020100203002012222,0x00a030010100a03001012222,0x100e900203100e800201002030020300201002017227,0x100ea00401100a9004012222,0x03001015036000,0x02c01005036000,0x02a0102a016000]⟩
def n232 : Entry := ⟨7, [340,374,898], 635, [0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00507002030440,0x00203002032020,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n233 : Entry := ⟨7, [340,374,898], 891, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002010100]⟩
def n234 : Entry := ⟨7, [340,374,899], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004040010,0x0000]⟩
def n235 : Entry := ⟨9, [356], 255, [0x00a020480100202048011002100202a8a8,0x002020150100202002021005500202a8a8,0x0020200a0200a02002028888,0x004020020200402002028888,0x0040200a0204801004028888,0x001020010201402002028888,0x015010150100202015011006000202a8a8,0x015010150100a02015010480100a02a8a8,0x015010150100202015010150100202a8a8,0x015010150100402015011009a00402a8a8,0x005020020200502002028888,0x001020010200c02005028888,0x005020020201501002028888,0x0050200402100bc004028888,0x002020020201501005028888,0x01b010480100202035011006500202a8a8,0x01b010480100a02048010480100a02a8a8,0x015010150100202015010150100202a8a8,0x01b010040204801004028888,0x0150101b010150101501015010150101501ca0e,0x01b0100502048010480104801005028cc8,0x0350104801002020020103501100620020200201aaaa,0x035010480100a0200a01048010480100a0200a01aaaa,0x0150101501002020020101501015010020200201aaaa,0x0350104801004020040104801100b30040200401aaaa,0x0150101b0101501e000,0x0350104801002020020104801100e70050200201aaaa,0x015010150101501e000]⟩
def n236 : Entry := ⟨9, [868], 255, [0x00a020480100202024011002600202a8a8,0x002020150100202002021005600202a8a8,0x0020200a0200a02002028888,0x004020020200402002028888,0x0040200a0204801004028888,0x001020010201402002028888,0x015010020201501002028888,0x0150100a020150100a028888,0x015010020201501002028888,0x015010040201501004028888,0x005020020200502002028888,0x001020010200c02005028888,0x005020020201501002028888,0x0050200402100bd004028888,0x002020020201501005028888,0x01b0101b010020201b011006600202a8a8,0x01b0101b0100a0201b010480100a02a8a8,0x015010150100202015010150100202a8a8,0x01b010040201b01004028888,0x0150101501015010150101b0101501015010eca,0x01b010050201b0101b0101b01005028cc8,0x01b0101b01002020020101b01100ed0020200201aaaa,0x01b0101b0100a0200a0101b010480100a0200a01aaaa,0x0150101501002020020101501015010020200201aaaa,0x01b0101b01004020040101b01100ee0040200401aaaa,0x0150101b010150100e0,0x01b01008010050201b01002010020101b0101b01100f1100ef0020200201affa,0x0150101501015010e00]⟩
def n237 : Entry := ⟨8, [868,368], 383, [0x00202002020240100202100272470,0x00202002020020200202100572470,0x0000,0x00202004020440,0x0000,0x0000,0x00202015030440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01b01002024004,0x0000,0x0000,0x0000,0x0150301b010440,0x0050201b010440,0x01b01002026000,0x0240100a010240100a012222,0x002020020100202002012222,0x004020040100402004012222,0x002020020101503002012222,0x002020020100502002012222,0x002010150100201002022222]⟩
def n238 : Entry := ⟨8, [868,371], 383, [0x00402004022020,0x00402004022020,0x0000,0x00402004022020,0x00402048012020,0x00104014022020,0x0000,0x0000,0x0000,0x00402015030440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00402004022020,0x01b01048012020,0x0000,0x01b01004024004,0x0150301b010440,0x01b0101b010440,0x004020020100402002012222,0x03c0100a010480100a012222,0x014020010101402001012222,0x01b01004026000,0x004020040101503004012222,0x01f0100501100bf005012222,0x004010090100401004022222]⟩
def n239 : Entry := ⟨8, [868,373], 351, [0x008010080100204008010080100204a8a8,0x002040080100204002040080100204a8a8,0x0020400a0400a04002048888,0x004040020400404002048888,0x0040400a0400e01004048888,0x001040010400801002048888,0x008010020400801002048888,0x00e0100a0400e0100a048888,0x015030020401503002048888,0x015030040401503004048888,0x008010080100204008010080100204a8a8,0x00e0100a0400e0100a048888,0x015030150300204015030150300204a8a8,0x01b010040401b01004048888,0x015030150301503015038888,0x008010020400801002048888,0x00e010010400e0100a048888,0x015030020401503002048888,0x0400100404100f0004048888,0x015030020401503005028888,0x005020050100204008010050100801a8a8]⟩
def n240 : Entry := ⟨7, [868,373,387], 863, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n241 : Entry := ⟨8, [868,373], 383, [0x00502005022020,0x00502005022020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005020020400502002042222,0x001040010400c02005022222,0x005020020401503002042222,0x0050200404100be004042222,0x002040020401503005022222,0x00502005022020,0x0000,0x01503015032020,0x0000,0x0000,0x008010050200801005024444,0x005020020100502002012222,0x00c020010100c02001012222,0x015030020101503002012222,0x0400100401100bf004012222,0x002020020101503002012222,0x00801002026000,0x005010020100501002012222]⟩
def n242 : Entry := ⟨9, [357], 223, [0x00a021004400202100411002d00202a8a8,0x002021005b00202002021005800202a8a8,0x0020200a0200a02002028888,0x004020020200402002028888,0x0040200a0210075004028888,0x001020010201402002028888,0x015020020210061002028888,0x0150200a020480100a028888,0x015020020201502002028888,0x01502004021009b004028888,0x01b011006c002021006a1006800202a8a8,0x01b0100a020480100a028888,0x01b011008a00202048011008600202a8a8,0x01b01100e100402100d8100cf00402a8a8,0x01b010150204801015028888,0x100f400202100f3002028888,0x01b0100102100f500a028888,0x100f700202100f6002028888,0x100fa00402100f8004028888,0x1010100202100fd015028888,0x005010050100501e000]⟩
def n243 : Entry := ⟨8, [357,368], 479, [0x00202002022020,0x00202002020020200202100592470,0x0000,0x00202004020440,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00202002022020,0x0000,0x00202002022020,0x00402004022020,0x0000,0x040010020200202002024206,0x0000,0x0000,0x00402004022020,0x03001002022020,0x00501005016000,0x04001002026000,0x03c010010200402001022222,0x002020020200202002022222,0x004020040200402004022222,0x030010020200202002022222,0x0050100501005017000,0x00202002026000]⟩
def n244 : Entry := ⟨8, [357,880], 479, [0x002020020205b01002021002e2470,0x00202002022020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00202002020400100202100692470,0x0000,0x00202002022020,0x00402004022020,0x0000,0x002020020204001002020642,0x0000,0x0000,0x00402004022020,0x03001002022020,0x00501005016000,0x04001002020060,0x01b010040200402004022222,0x002020020200202002022222,0x004020040200402004022222,0x030010020200202002022222,0x00501005010050100202002020020200202002027227,0x00202002020600]⟩
def n245 : Entry := ⟨8, [357,369], 479, [0x00402004022020,0x00402004022020,0x00a0200a020440,0x0000,0x00402004020440,0x0000,0x0000,0x0000,0x0000,0x0000,0x00402004022020,0x0000,0x00a0200a022020,0x00402004022020,0x0000,0x0000,0x01b010010200102001024206,0x0000,0x00402004022020,0x0150200a022020,0x00503005036000,0x004020020200402002022222,0x01b0100a026000,0x00a020020200a02002022222,0x004020040200402004022222,0x015020020200a02002022222,0x00c0100c0100c017000,0x00102001026000]⟩
def n246 : Entry := ⟨8, [357,370], 479, [0x00202002022020,0x00202002022020,0x0000,0x0000,0x0000,0x00104014020440,0x0000,0x0000,0x0000,0x0000,0x00202002022020,0x0000,0x00202002022020,0x01402014022020,0x0000,0x0000,0x0000,0x040010020200202002024206,0x0000,0x01502002022020,0x00503005036000,0x002020020200202002022222,0x00a020010200a02001022222,0x04001002026000,0x014020010201402001022222,0x015020020200202002022222,0x0260102601026017000,0x00202002026000]⟩
def n247 : Entry := ⟨8, [357,882], 479, [0x00202002022020,0x00202002022020,0x0020200a022020,0x0000,0x0000,0x0000,0x0000,0x0000,0x01502002024004,0x0000,0x00202002022020,0x0000,0x00202002020400100202100872470,0x01402014022020,0x0000,0x0000,0x0000,0x002020020204001002020642,0x0000,0x01502002022020,0x00503005036000,0x002020020200202002022222,0x00a0200a0200a02003022222,0x04001002020060,0x014020010201402001022222,0x015020020200202002022222,0x00503005010050100202002020020200202002027227,0x00202002020600]⟩
def n248 : Entry := ⟨8, [357,371], 479, [0x00402004022020,0x00402004022020,0x0000,0x00402004022020,0x0000,0x00104014022020,0x0000,0x0000,0x0000,0x0000,0x00402004022020,0x0000,0x01402014022020,0x00402004022020,0x0000,0x00402004022020,0x01b03004022020,0x0000,0x040010040200402004024206,0x0000,0x00503005036000,0x004020020200402002022222,0x03c010010200402001022222,0x014020010201402001022222,0x04001004026000,0x100f9002021009e002022222,0x01d0101d0101d017000,0x00402004026000]⟩
def n249 : Entry := ⟨7, [357,371,900], 735, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n250 : Entry := ⟨8, [357,883], 479, [0x00402004022020,0x00402004022020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004021009c0440,0x00402004022020,0x0000,0x01402014022020,0x00402004020400100402100d02470,0x0000,0x00402004022020,0x01b03004022020,0x0000,0x004020040204001004020642,0x0000,0x00503005036000,0x004020020200402002022222,0x01b010040200402004022222,0x014020010201402001022222,0x04001004020060,0x0300101502100fb009022222,0x00503005010050100402004020040200402004027227,0x00402004020600]⟩
def n251 : Entry := ⟨7, [357,883,388], 735, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100d10010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100fc002021001,0x0000,0x0000,0x02a01004021001,0x0000]⟩
def n252 : Entry := ⟨6, [357,883,388,914], 1243, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100d20010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n253 : Entry := ⟨8, [357,372], 479, [0x00202002022020,0x00202002022020,0x0000,0x0000,0x0000,0x0000,0x00202002022020,0x0000,0x00202002022020,0x015021009d2020,0x00202002022020,0x0000,0x00202002022020,0x04801100d32020,0x0000,0x00202002022020,0x00a0200a022020,0x00202002022020,0x00404004040202,0x030010020200202002024206,0x00503005036000,0x002020020200202002022222,0x00a020010200a02001022222,0x100ff00202100fe00202002020020200202002027227,0x10100004021009e004022222,0x03001015026000,0x02a0102a0102a017000,0x00202002026000]⟩
def n254 : Entry := ⟨7, [357,372,898], 731, [0x00202002022020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00202002022020,0x0000,0x04801100d42020,0x0000,0x0000,0x0000,0x0000,0x0000,0x00507005076000,0x00202002022020,0x0000,0x0000,0x0000,0x02a01002024004,0x0000]⟩
def n255 : Entry := ⟨7, [357,372,898], 987, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x02a011000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x002020100]⟩
def n256 : Entry := ⟨7, [357,372,899], 735, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x100d50010,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x02301004021001,0x002020010]⟩
def n257 : Entry := ⟨8, [357,884], 479, [0x03001030012020,0x01502030012020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x03001030012020,0x0000,0x01502015022020,0x03001100d62020,0x01502030010440,0x03001030012020,0x01b03015022020,0x01502015022020,0x00404004040202,0x002040020403001015020642,0x00503005036000,0x030010020203001002022222,0x01b0100a020150200a022222,0x015020020201502002022222,0x030010040210102004022222,0x03001002020060,0x002020150200202015022222,0x01502002020600]⟩
def n258 : Entry := ⟨7, [357,884,387], 735, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004040001]⟩
def n259 : Entry := ⟨9, [357], 255, [0x005010050100202005010050100202a8a8,0x002020050100202002020050100202a8a8,0x0020200a0200a02002028888,0x004020020200402002028888,0x0040200a0200c01004028888,0x001020010200501002028888,0x005010020200501002028888,0x00c0100a0200c0100a028888,0x015020020201502002028888,0x0150200402100a5004028888,0x0050100501002020020200501005010020200202aaaa,0x001020010200102001020050100c010050100501aaaa,0x0050100501002020020200501100830020200202aaaa,0x0050100501004020040200501100c00040200402aaaa,0x0020200202002020020200501100e60050100501aaaa,0x005010050100202005010050100202a8a8,0x00c0100a0200c0100a028888,0x01b011008b00202048011008800202a8a8,0x01b01100e200402100d9100d700402a8a8,0x01b010150204801015028888,0x005010080100501005010050100501005010050100501cf0e,0x0050100501002020020100501005010020200201aaaa,0x00c0100c01001020010100c0100c0100a0200101aaaa,0x0400110105002020020110104100840020200201aaaa,0x0400110107004020040110106100c10040200401aaaa,0x040011010c00202002011010a100e70150200201aaaa,0x005010080100501e000,0x005010050100501e000]⟩
def n260 : Entry := ⟨8, [357,370], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005030100,0x0000,0x0000,0x04001002021001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x029011000,0x026011000,0x002011000]⟩
def n261 : Entry := ⟨8, [357,882], 383, [0x00202002022020,0x00202002022020,0x0020200a022020,0x0000,0x0000,0x0000,0x0000,0x0000,0x01502002024004,0x0000,0x0000,0x0000,0x002020020200503002020642,0x0000,0x00202002022020,0x0000,0x0000,0x00202040010440,0x0000,0x0000,0x00503002020440,0x002020020100202002012222,0x00a020030100a02003012222,0x04001002020060,0x005030010101402001012222,0x015020020100202002012222,0x005030020200201002020020200202002012672,0x005010020100202002012222]⟩
def n262 : Entry := ⟨8, [357,371], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005030100,0x0000,0x0000,0x0000,0x04001004021001,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x01f011000,0x01d011000,0x004011000]⟩
def n263 : Entry := ⟨8, [357,883], 383, [0x00402004022020,0x00402004022020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00402100a60440,0x00402004022020,0x00104004022020,0x0000,0x004020040200503004020642,0x0000,0x00402004022020,0x0000,0x0000,0x00402040010440,0x0000,0x00503004020440,0x004020020100402002012222,0x00c030040100402004012222,0x005030010101402001012222,0x04001004020060,0x030010090110108009012222,0x005030040200401004020040200402004012672,0x005010040100402004012222]⟩
def n264 : Entry := ⟨7, [357,883,388], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x10109002011001,0x0000,0x0000,0x0000,0x0000]⟩
def n265 : Entry := ⟨6, [357,883,388,914], 1147, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n266 : Entry := ⟨8, [357,372], 511, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005030100,0x0000,0x0000,0x0000,0x0000,0x03001002021001,0x0000,0x0000,0x0000,0x0000,0x1010b002021001,0x0000,0x0000,0x02c011000,0x02a011000,0x002011000]⟩
def n267 : Entry := ⟨7, [357,372,898], 763, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005070100,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000]⟩
def n268 : Entry := ⟨8, [357,884], 383, [0x00503005032020,0x00503005032020,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x00503005032020,0x0010400c032020,0x00503015022020,0x00404004040202,0x002040020400503005030642,0x00503005032020,0x0000,0x01502015022020,0x0000,0x01502030010440,0x00503015020440,0x005030020100503002012222,0x00c0300a0100c0300a012222,0x015020020101502002012222,0x03001004011010d004012222,0x03001002020060,0x005030050300201015020020200202002012672,0x002010150100201005032222]⟩
def n269 : Entry := ⟨7, [357,884,387], 639, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x005010001,0x0000]⟩
def n270 : Entry := ⟨9, [613], 223, [0x005010050100202005010050100202a8a8,0x002020050100202002020050100202a8a8,0x0020200a0200a02002028888,0x004020020200402002028888,0x0040200a0200c01004028888,0x001020010200501002028888,0x005010020200501002028888,0x00c0100a0200c0100a028888,0x015020020201502002028888,0x0150200402100ad004028888,0x005010020200501002028888,0x00c0100a0200c0100a028888,0x01b010020204801002028888,0x01b0100402100da004028888,0x01b010150204801015028888,0x005010020200501002028888,0x001020050100501005018888,0x005010020200501002028888,0x005010040200501004028888,0x002020050100501005018888,0x00501005011010f00e0]⟩
def n271 : Entry := ⟨8, [613,374], 351, [0x005010050100204005010050100204a8a8,0x002040050100204002040050100204a8a8,0x0020400a0400a04002048888,0x004040020400404002048888,0x0040400a0400c01004048888,0x001040010400501002048888,0x005010020400501002048888,0x00c0100a0400c0100a048888,0x015040020401504002048888,0x015040040404801004048888,0x005010050100204005010050100204a8a8,0x00c0100a0400c0100a048888,0x01b0101b010020401b010480100204a8a8,0x01b0101b010040401b01100db00404a8a8,0x01b010150401b01015048888,0x005010020400501002048888,0x00c010010400c0100a048888,0x040010020404801002048888,0x040010040410110004048888,0x030010020404801015048888,0x005010050100102e000]⟩
def n272 : Entry := ⟨7, [613,374,387], 863, [0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x0000,0x004041000,0x0000]⟩
def n273 : Entry := ⟨9, [869], 255, [0x005010050100202005010050100202a8a8,0x002020050100202002020050100202a8a8,0x0020200a0200a02002028888,0x004020020200402002028888,0x0040200a0200c01004028888,0x001020010200501002028888,0x005010020200501002028888,0x00c0100a0200c0100a028888,0x015020020201502002028888,0x015020040204801004028888,0x005010020200501002028888,0x001020010200501005018888,0x005010020200501002028888,0x005010040200501004028888,0x002020020200501005018888,0x005010050100202005010050100202a8a8,0x00c0100a0200c0100a028888,0x01b0101b010020201b010480100202a8a8,0x01b0101b010040201b01100dc00402a8a8,0x01b010150201b01015028888,0x005010050100501005010080100501005010eca,0x0050100501002020020100501005010020200201aaaa,0x008010080100801001010080100c010010200101aaaa,0x0080100801002020020100801048010020200201aaaa,0x0080100801004020040100801101120040200401aaaa,0x0080100801008010020100801048010020200201aaaa,0x0050100801005011010f00f0,0x0050100501005010e00]⟩
def n274 : Entry := ⟨8, [869,371], 383, [0x00402004022020,0x00402004022020,0x0000,0x00402004022020,0x0040200c032020,0x00104005032020,0x0000,0x0000,0x0000,0x00402048010440,0x0000,0x0000,0x0000,0x00402005030440,0x0000,0x00402004022020,0x0000,0x0000,0x01b01004024004,0x0000,0x00503008010440,0x004020020100402002012222,0x004020040100c03004012222,0x008010010100503001012222,0x00801004026000,0x01f010090104801009012222,0x004020040100503004012222,0x004010050100401004022222]⟩
def nodes : Array Entry := #[n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25,n26,n27,n28,n29,n30,n31,n32,n33,n34,n35,n36,n37,n38,n39,n40,n41,n42,n43,n44,n45,n46,n47,n48,n49,n50,n51,n52,n53,n54,n55,n56,n57,n58,n59,n60,n61,n62,n63,n64,n65,n66,n67,n68,n69,n70,n71,n72,n73,n74,n75,n76,n77,n78,n79,n80,n81,n82,n83,n84,n85,n86,n87,n88,n89,n90,n91,n92,n93,n94,n95,n96,n97,n98,n99,n100,n101,n102,n103,n104,n105,n106,n107,n108,n109,n110,n111,n112,n113,n114,n115,n116,n117,n118,n119,n120,n121,n122,n123,n124,n125,n126,n127,n128,n129,n130,n131,n132,n133,n134,n135,n136,n137,n138,n139,n140,n141,n142,n143,n144,n145,n146,n147,n148,n149,n150,n151,n152,n153,n154,n155,n156,n157,n158,n159,n160,n161,n162,n163,n164,n165,n166,n167,n168,n169,n170,n171,n172,n173,n174,n175,n176,n177,n178,n179,n180,n181,n182,n183,n184,n185,n186,n187,n188,n189,n190,n191,n192,n193,n194,n195,n196,n197,n198,n199,n200,n201,n202,n203,n204,n205,n206,n207,n208,n209,n210,n211,n212,n213,n214,n215,n216,n217,n218,n219,n220,n221,n222,n223,n224,n225,n226,n227,n228,n229,n230,n231,n232,n233,n234,n235,n236,n237,n238,n239,n240,n241,n242,n243,n244,n245,n246,n247,n248,n249,n250,n251,n252,n253,n254,n255,n256,n257,n258,n259,n260,n261,n262,n263,n264,n265,n266,n267,n268,n269,n270,n271,n272,n273,n274]
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget PEqualNP.Outside.L_meta_116477_aux.Seven.Identifications PEqualNP.Outside.L_meta_116477_aux.Seven.GraphSymmetry

theorem verifiedCut {cap cs ch code} (validSlice : ∀ m ∈ masks, Slice true cols7 full (cliqueDomain m) (cliqueBound m))
    (nd : ch.Nodup) (ok : verifyCut cap cs ch code = true) : Impossible true full cap ch.toFinset := by
  let m := (code-1) / 256
  let witness := selectMask ((code-1) % 256) cs
  unfold verifyCut at ok
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ok
  obtain ⟨hm,h⟩ := ok
  change (match makePool true (cliqueDomain m) cols7 witness with
    | none => false
    | some pool => poolCut true (cliqueDomain m) (cliqueBound m) cap witness.length pool ch) = true at h
  cases hp : makePool true (cliqueDomain m) cols7 witness with
  | none => rw [hp] at h; contradiction
  | some pool =>
    apply poolCut_sound (validSlice m hm) witness hp nd
    rw [hp] at h
    exact h

theorem verifiedIso {db cap ch code} (ok : verifyIso db cap ch code = true)
    (prev : ∀ j, j < db.size →
      (db[j]?.getD default).cap = cap →
      Impossible true full (db[j]?.getD default).cap (stateOf (db[j]?.getD default)).toFinset) :
    Impossible true full cap ch.toFinset := by
  let j := (code-65536)/1
  let p : Fin 1 := Fin.ofNat 1 ((code-65536) % 1)
  let dest := db[j]?.getD default
  simp only [verifyIso,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨hj,hcap⟩,eq⟩ := ok
  apply isoTransferOf p ch (stateOf dest) cap eq
  exact hcap ▸ prev j hj hcap

set_option maxRecDepth 8192 in
theorem nodeSound {db e}
    (slices : ∀ m ∈ masks, Slice true cols7 full (cliqueDomain m) (cliqueBound m))
    (ok : verify db e = true)
    (prev : ∀ j, j < db.size → (db[j]?.getD default).cap < e.cap →
      Impossible true full (db[j]?.getD default).cap (stateOf (db[j]?.getD default)).toFinset) :
    Impossible true full e.cap (stateOf e).toFinset := by
  let ws := stateOf e
  let cs := choicesOf e
  by_cases zeroCap : e.cap = 0
  · have missing : full ∉ ws := by simpa [verify,zeroCap,ws] using ok
    intro k hk run
    have ez : k = 0 := by omega
    subst k
    have singleton : ws.toFinset = {full} := run.1
    exact missing (List.mem_toFinset.mp (singleton.symm ▸ Finset.mem_singleton_self _))
  simp only [verify,zeroCap,ite_false,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at ok
  obtain ⟨⟨⟨pos,nd⟩,notout⟩,all⟩ := ok
  apply enumStepOrdered nd (by simpa using notout)
  intro a ha b hb d hd ka kb lt fresh prop len
  have reverse : ¬b.toNat ≤ a.toNat := Nat.not_le.mpr lt
  have ne : a ≠ b := fun eq => (Nat.lt_irrefl _) (eq ▸ lt)
  have op : d ∈ [0,1,2,3] := by rcases allowed_four hd with h|h|h|h <;> simp_all
  have ka' : ka ∈ [false,true] := by cases ka <;> simp
  have kb' : kb ∈ [false,true] := by cases kb <;> simp
  have chk := all a ha b hb d op ka ka' kb kb'
  have nz := prop.1
  have no := prop.2
  simp only [verifyChild,beq_iff_eq,List.contains_iff_mem,Bool.or_eq_true,decide_eq_true_eq,
    reverse,ne,fresh,nz,no,Nat.not_lt.mpr len,or_self,ite_false] at chk
  split at chk
  next bad => exact indistSound bad _
  next =>
    split at chk
    next => contradiction
    next =>
      split at chk
      next =>
        have dec : e.cap-1 < e.cap := by omega
        exact verifiedIso chk (fun j hj heq => prev j hj (heq.trans_lt dec))
      next =>
        apply verifiedCut slices _ chk
        unfold childTwo kept
        have nodup := nd
        have rn : ((ws.erase a).erase b).Nodup := (nodup.erase a).erase b
        have notA : a ∉ (ws.erase a).erase b := fun h => ((nodup.mem_erase_iff).mp (List.mem_of_mem_erase h)).1 rfl
        have notB : b ∉ (ws.erase a).erase b := fun h => (((nodup.erase a).mem_erase_iff).mp h).1 rfl
        have old : ∀ x ∈ (ws.erase a).erase b, x ∈ ws := fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
        have ya : bin d a b ≠ a := by intro eq; apply fresh; rw [eq]; exact ha
        have yb : bin d a b ≠ b := by intro eq; apply fresh; rw [eq]; exact hb
        have yr : bin d a b ∉ (ws.erase a).erase b := fun h => fresh (old _ h)
        change (bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))).Nodup
        cases ka <;> cases kb <;> simp [kept,ya,yb,yr,notA,notB,rn,ne]

theorem forestSound (db : Array Entry)
    (slices : ∀ m ∈ masks, Slice true cols7 full (cliqueDomain m) (cliqueBound m))
    (good : ∀ j, j < db.size → verify db (db[j]?.getD default) = true)
    (j : Nat) (hj : j < db.size) :
    Impossible true full (db[j]?.getD default).cap (stateOf (db[j]?.getD default)).toFinset := by
  suffices ∀ k i, i < db.size → (db[i]?.getD default).cap = k →
      Impossible true full (db[i]?.getD default).cap (stateOf (db[i]?.getD default)).toFinset from this _ j hj rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi hc
    apply nodeSound slices (good i hi)
    intro j hj lt
    exact ih _ (hc ▸ lt) j hj rfl
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok0 : verify nodes n0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok8 : verify nodes n8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok16 : verify nodes n16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok24 : verify nodes n24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok32 : verify nodes n32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok40 : verify nodes n40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok48 : verify nodes n48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok56 : verify nodes n56 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok64 : verify nodes n64 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok72 : verify nodes n72 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok80 : verify nodes n80 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok88 : verify nodes n88 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok96 : verify nodes n96 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok104 : verify nodes n104 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok112 : verify nodes n112 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok120 : verify nodes n120 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok128 : verify nodes n128 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok136 : verify nodes n136 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok144 : verify nodes n144 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok152 : verify nodes n152 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok160 : verify nodes n160 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok168 : verify nodes n168 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok176 : verify nodes n176 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok184 : verify nodes n184 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok192 : verify nodes n192 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok200 : verify nodes n200 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok208 : verify nodes n208 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok216 : verify nodes n216 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok224 : verify nodes n224 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok232 : verify nodes n232 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok240 : verify nodes n240 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok248 : verify nodes n248 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok256 : verify nodes n256 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok264 : verify nodes n264 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok272 : verify nodes n272 = true := by decide +kernel
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok1 : verify nodes n1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok9 : verify nodes n9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok17 : verify nodes n17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok25 : verify nodes n25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok33 : verify nodes n33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok41 : verify nodes n41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok49 : verify nodes n49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok57 : verify nodes n57 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok65 : verify nodes n65 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok73 : verify nodes n73 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok81 : verify nodes n81 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok89 : verify nodes n89 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok97 : verify nodes n97 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok105 : verify nodes n105 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok113 : verify nodes n113 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok121 : verify nodes n121 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok129 : verify nodes n129 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok137 : verify nodes n137 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok145 : verify nodes n145 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok153 : verify nodes n153 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok161 : verify nodes n161 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok169 : verify nodes n169 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok177 : verify nodes n177 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok185 : verify nodes n185 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok193 : verify nodes n193 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok201 : verify nodes n201 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok209 : verify nodes n209 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok217 : verify nodes n217 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok225 : verify nodes n225 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok233 : verify nodes n233 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok241 : verify nodes n241 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok249 : verify nodes n249 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok257 : verify nodes n257 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok265 : verify nodes n265 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok273 : verify nodes n273 = true := by decide +kernel
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok2 : verify nodes n2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok10 : verify nodes n10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok18 : verify nodes n18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok26 : verify nodes n26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok34 : verify nodes n34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok42 : verify nodes n42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok50 : verify nodes n50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok58 : verify nodes n58 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok66 : verify nodes n66 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok74 : verify nodes n74 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok82 : verify nodes n82 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok90 : verify nodes n90 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok98 : verify nodes n98 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok106 : verify nodes n106 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok114 : verify nodes n114 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok122 : verify nodes n122 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok130 : verify nodes n130 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok138 : verify nodes n138 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok146 : verify nodes n146 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok154 : verify nodes n154 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok162 : verify nodes n162 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok170 : verify nodes n170 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok178 : verify nodes n178 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok186 : verify nodes n186 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok194 : verify nodes n194 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok202 : verify nodes n202 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok210 : verify nodes n210 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok218 : verify nodes n218 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok226 : verify nodes n226 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok234 : verify nodes n234 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok242 : verify nodes n242 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok250 : verify nodes n250 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok258 : verify nodes n258 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok266 : verify nodes n266 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok274 : verify nodes n274 = true := by decide +kernel
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok3 : verify nodes n3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok11 : verify nodes n11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok19 : verify nodes n19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok27 : verify nodes n27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok35 : verify nodes n35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok43 : verify nodes n43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok51 : verify nodes n51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok59 : verify nodes n59 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok67 : verify nodes n67 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok75 : verify nodes n75 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok83 : verify nodes n83 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok91 : verify nodes n91 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok99 : verify nodes n99 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok107 : verify nodes n107 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok115 : verify nodes n115 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok123 : verify nodes n123 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok131 : verify nodes n131 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok139 : verify nodes n139 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok147 : verify nodes n147 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok155 : verify nodes n155 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok163 : verify nodes n163 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok171 : verify nodes n171 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok179 : verify nodes n179 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok187 : verify nodes n187 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok195 : verify nodes n195 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok203 : verify nodes n203 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok211 : verify nodes n211 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok219 : verify nodes n219 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok227 : verify nodes n227 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok235 : verify nodes n235 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok243 : verify nodes n243 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok251 : verify nodes n251 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok259 : verify nodes n259 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok267 : verify nodes n267 = true := by decide +kernel
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok4 : verify nodes n4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok12 : verify nodes n12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok20 : verify nodes n20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok28 : verify nodes n28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok36 : verify nodes n36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok44 : verify nodes n44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok52 : verify nodes n52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok60 : verify nodes n60 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok68 : verify nodes n68 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok76 : verify nodes n76 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok84 : verify nodes n84 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok92 : verify nodes n92 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok100 : verify nodes n100 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok108 : verify nodes n108 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok116 : verify nodes n116 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok124 : verify nodes n124 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok132 : verify nodes n132 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok140 : verify nodes n140 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok148 : verify nodes n148 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok156 : verify nodes n156 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok164 : verify nodes n164 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok172 : verify nodes n172 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok180 : verify nodes n180 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok188 : verify nodes n188 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok196 : verify nodes n196 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok204 : verify nodes n204 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok212 : verify nodes n212 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok220 : verify nodes n220 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok228 : verify nodes n228 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok236 : verify nodes n236 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok244 : verify nodes n244 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok252 : verify nodes n252 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok260 : verify nodes n260 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok268 : verify nodes n268 = true := by decide +kernel
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok5 : verify nodes n5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok13 : verify nodes n13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok21 : verify nodes n21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok29 : verify nodes n29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok37 : verify nodes n37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok45 : verify nodes n45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok53 : verify nodes n53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok61 : verify nodes n61 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok69 : verify nodes n69 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok77 : verify nodes n77 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok85 : verify nodes n85 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok93 : verify nodes n93 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok101 : verify nodes n101 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok109 : verify nodes n109 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok117 : verify nodes n117 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok125 : verify nodes n125 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok133 : verify nodes n133 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok141 : verify nodes n141 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok149 : verify nodes n149 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok157 : verify nodes n157 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok165 : verify nodes n165 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok173 : verify nodes n173 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok181 : verify nodes n181 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok189 : verify nodes n189 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok197 : verify nodes n197 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok205 : verify nodes n205 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok213 : verify nodes n213 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok221 : verify nodes n221 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok229 : verify nodes n229 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok237 : verify nodes n237 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok245 : verify nodes n245 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok253 : verify nodes n253 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok261 : verify nodes n261 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok269 : verify nodes n269 = true := by decide +kernel
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok6 : verify nodes n6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok14 : verify nodes n14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok22 : verify nodes n22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok30 : verify nodes n30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok38 : verify nodes n38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok46 : verify nodes n46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok54 : verify nodes n54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok62 : verify nodes n62 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok70 : verify nodes n70 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok78 : verify nodes n78 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok86 : verify nodes n86 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok94 : verify nodes n94 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok102 : verify nodes n102 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok110 : verify nodes n110 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok118 : verify nodes n118 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok126 : verify nodes n126 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok134 : verify nodes n134 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok142 : verify nodes n142 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok150 : verify nodes n150 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok158 : verify nodes n158 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok166 : verify nodes n166 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok174 : verify nodes n174 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok182 : verify nodes n182 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok190 : verify nodes n190 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok198 : verify nodes n198 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok206 : verify nodes n206 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok214 : verify nodes n214 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok222 : verify nodes n222 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok230 : verify nodes n230 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok238 : verify nodes n238 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok246 : verify nodes n246 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok254 : verify nodes n254 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok262 : verify nodes n262 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok270 : verify nodes n270 = true := by decide +kernel
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok7 : verify nodes n7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok15 : verify nodes n15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok23 : verify nodes n23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok31 : verify nodes n31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok39 : verify nodes n39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok47 : verify nodes n47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok55 : verify nodes n55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok63 : verify nodes n63 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok71 : verify nodes n71 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok79 : verify nodes n79 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok87 : verify nodes n87 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok95 : verify nodes n95 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok103 : verify nodes n103 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok111 : verify nodes n111 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok119 : verify nodes n119 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok127 : verify nodes n127 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok135 : verify nodes n135 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok143 : verify nodes n143 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok151 : verify nodes n151 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok159 : verify nodes n159 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok167 : verify nodes n167 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok175 : verify nodes n175 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok183 : verify nodes n183 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok191 : verify nodes n191 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok199 : verify nodes n199 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok207 : verify nodes n207 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok215 : verify nodes n215 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok223 : verify nodes n223 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok231 : verify nodes n231 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok239 : verify nodes n239 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok247 : verify nodes n247 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok255 : verify nodes n255 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok263 : verify nodes n263 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000000 in
theorem ok271 : verify nodes n271 = true := by decide +kernel
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate
open PEqualNP.Outside.L_meta_116477_aux.Seven.LiveCircuits PEqualNP.Outside.L_meta_116477_aux.Seven.GraphTarget
set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem allChecks : ∀ j : Nat, j < nodes.size → verify nodes (nodes[j]?.getD default) = true
  | 0, _ => ok0
  | 1, _ => ok1
  | 2, _ => ok2
  | 3, _ => ok3
  | 4, _ => ok4
  | 5, _ => ok5
  | 6, _ => ok6
  | 7, _ => ok7
  | 8, _ => ok8
  | 9, _ => ok9
  | 10, _ => ok10
  | 11, _ => ok11
  | 12, _ => ok12
  | 13, _ => ok13
  | 14, _ => ok14
  | 15, _ => ok15
  | 16, _ => ok16
  | 17, _ => ok17
  | 18, _ => ok18
  | 19, _ => ok19
  | 20, _ => ok20
  | 21, _ => ok21
  | 22, _ => ok22
  | 23, _ => ok23
  | 24, _ => ok24
  | 25, _ => ok25
  | 26, _ => ok26
  | 27, _ => ok27
  | 28, _ => ok28
  | 29, _ => ok29
  | 30, _ => ok30
  | 31, _ => ok31
  | 32, _ => ok32
  | 33, _ => ok33
  | 34, _ => ok34
  | 35, _ => ok35
  | 36, _ => ok36
  | 37, _ => ok37
  | 38, _ => ok38
  | 39, _ => ok39
  | 40, _ => ok40
  | 41, _ => ok41
  | 42, _ => ok42
  | 43, _ => ok43
  | 44, _ => ok44
  | 45, _ => ok45
  | 46, _ => ok46
  | 47, _ => ok47
  | 48, _ => ok48
  | 49, _ => ok49
  | 50, _ => ok50
  | 51, _ => ok51
  | 52, _ => ok52
  | 53, _ => ok53
  | 54, _ => ok54
  | 55, _ => ok55
  | 56, _ => ok56
  | 57, _ => ok57
  | 58, _ => ok58
  | 59, _ => ok59
  | 60, _ => ok60
  | 61, _ => ok61
  | 62, _ => ok62
  | 63, _ => ok63
  | 64, _ => ok64
  | 65, _ => ok65
  | 66, _ => ok66
  | 67, _ => ok67
  | 68, _ => ok68
  | 69, _ => ok69
  | 70, _ => ok70
  | 71, _ => ok71
  | 72, _ => ok72
  | 73, _ => ok73
  | 74, _ => ok74
  | 75, _ => ok75
  | 76, _ => ok76
  | 77, _ => ok77
  | 78, _ => ok78
  | 79, _ => ok79
  | 80, _ => ok80
  | 81, _ => ok81
  | 82, _ => ok82
  | 83, _ => ok83
  | 84, _ => ok84
  | 85, _ => ok85
  | 86, _ => ok86
  | 87, _ => ok87
  | 88, _ => ok88
  | 89, _ => ok89
  | 90, _ => ok90
  | 91, _ => ok91
  | 92, _ => ok92
  | 93, _ => ok93
  | 94, _ => ok94
  | 95, _ => ok95
  | 96, _ => ok96
  | 97, _ => ok97
  | 98, _ => ok98
  | 99, _ => ok99
  | 100, _ => ok100
  | 101, _ => ok101
  | 102, _ => ok102
  | 103, _ => ok103
  | 104, _ => ok104
  | 105, _ => ok105
  | 106, _ => ok106
  | 107, _ => ok107
  | 108, _ => ok108
  | 109, _ => ok109
  | 110, _ => ok110
  | 111, _ => ok111
  | 112, _ => ok112
  | 113, _ => ok113
  | 114, _ => ok114
  | 115, _ => ok115
  | 116, _ => ok116
  | 117, _ => ok117
  | 118, _ => ok118
  | 119, _ => ok119
  | 120, _ => ok120
  | 121, _ => ok121
  | 122, _ => ok122
  | 123, _ => ok123
  | 124, _ => ok124
  | 125, _ => ok125
  | 126, _ => ok126
  | 127, _ => ok127
  | 128, _ => ok128
  | 129, _ => ok129
  | 130, _ => ok130
  | 131, _ => ok131
  | 132, _ => ok132
  | 133, _ => ok133
  | 134, _ => ok134
  | 135, _ => ok135
  | 136, _ => ok136
  | 137, _ => ok137
  | 138, _ => ok138
  | 139, _ => ok139
  | 140, _ => ok140
  | 141, _ => ok141
  | 142, _ => ok142
  | 143, _ => ok143
  | 144, _ => ok144
  | 145, _ => ok145
  | 146, _ => ok146
  | 147, _ => ok147
  | 148, _ => ok148
  | 149, _ => ok149
  | 150, _ => ok150
  | 151, _ => ok151
  | 152, _ => ok152
  | 153, _ => ok153
  | 154, _ => ok154
  | 155, _ => ok155
  | 156, _ => ok156
  | 157, _ => ok157
  | 158, _ => ok158
  | 159, _ => ok159
  | 160, _ => ok160
  | 161, _ => ok161
  | 162, _ => ok162
  | 163, _ => ok163
  | 164, _ => ok164
  | 165, _ => ok165
  | 166, _ => ok166
  | 167, _ => ok167
  | 168, _ => ok168
  | 169, _ => ok169
  | 170, _ => ok170
  | 171, _ => ok171
  | 172, _ => ok172
  | 173, _ => ok173
  | 174, _ => ok174
  | 175, _ => ok175
  | 176, _ => ok176
  | 177, _ => ok177
  | 178, _ => ok178
  | 179, _ => ok179
  | 180, _ => ok180
  | 181, _ => ok181
  | 182, _ => ok182
  | 183, _ => ok183
  | 184, _ => ok184
  | 185, _ => ok185
  | 186, _ => ok186
  | 187, _ => ok187
  | 188, _ => ok188
  | 189, _ => ok189
  | 190, _ => ok190
  | 191, _ => ok191
  | 192, _ => ok192
  | 193, _ => ok193
  | 194, _ => ok194
  | 195, _ => ok195
  | 196, _ => ok196
  | 197, _ => ok197
  | 198, _ => ok198
  | 199, _ => ok199
  | 200, _ => ok200
  | 201, _ => ok201
  | 202, _ => ok202
  | 203, _ => ok203
  | 204, _ => ok204
  | 205, _ => ok205
  | 206, _ => ok206
  | 207, _ => ok207
  | 208, _ => ok208
  | 209, _ => ok209
  | 210, _ => ok210
  | 211, _ => ok211
  | 212, _ => ok212
  | 213, _ => ok213
  | 214, _ => ok214
  | 215, _ => ok215
  | 216, _ => ok216
  | 217, _ => ok217
  | 218, _ => ok218
  | 219, _ => ok219
  | 220, _ => ok220
  | 221, _ => ok221
  | 222, _ => ok222
  | 223, _ => ok223
  | 224, _ => ok224
  | 225, _ => ok225
  | 226, _ => ok226
  | 227, _ => ok227
  | 228, _ => ok228
  | 229, _ => ok229
  | 230, _ => ok230
  | 231, _ => ok231
  | 232, _ => ok232
  | 233, _ => ok233
  | 234, _ => ok234
  | 235, _ => ok235
  | 236, _ => ok236
  | 237, _ => ok237
  | 238, _ => ok238
  | 239, _ => ok239
  | 240, _ => ok240
  | 241, _ => ok241
  | 242, _ => ok242
  | 243, _ => ok243
  | 244, _ => ok244
  | 245, _ => ok245
  | 246, _ => ok246
  | 247, _ => ok247
  | 248, _ => ok248
  | 249, _ => ok249
  | 250, _ => ok250
  | 251, _ => ok251
  | 252, _ => ok252
  | 253, _ => ok253
  | 254, _ => ok254
  | 255, _ => ok255
  | 256, _ => ok256
  | 257, _ => ok257
  | 258, _ => ok258
  | 259, _ => ok259
  | 260, _ => ok260
  | 261, _ => ok261
  | 262, _ => ok262
  | 263, _ => ok263
  | 264, _ => ok264
  | 265, _ => ok265
  | 266, _ => ok266
  | 267, _ => ok267
  | 268, _ => ok268
  | 269, _ => ok269
  | 270, _ => ok270
  | 271, _ => ok271
  | 272, _ => ok272
  | 273, _ => ok273
  | 274, _ => ok274
  | j+275,h => by change j+275 < 275 at h; omega

set_option maxRecDepth 16384 in
theorem complete
    (h3 : Lower true (inputs.take 3) PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueRestrictions.k3 4)
    (h4 : Lower true (inputs.take 4) PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueRestrictions.k4 7)
    (h5 : Lower true (inputs.take 5) PEqualNP.Outside.L_meta_116477_aux.Seven.CliqueRestrictions.k5 9) : Lower true cols7 full 11 := by
  have impossible := forestSound nodes (PEqualNP.Outside.L_meta_116477_aux.Seven.Identifications.validWithBounds h3 h4 h5) allChecks 0 (by decide +kernel)
  have home : stateOf n0 = cols7 := by decide +kernel
  change Impossible true full 10 (stateOf n0).toFinset at impossible
  rw [home] at impossible
  let xs : List (Sig × Row × Row) := [(cols7.getD 0 zero,8,9),(cols7.getD 1 zero,8,10),(cols7.getD 2 zero,16,20),(cols7.getD 3 zero,1,9),(cols7.getD 4 zero,1,17),(cols7.getD 5 zero,1,33),(cols7.getD 6 zero,1,65)]
  have er := essential_ok (T:=full) (raw:=cols7) (xs:=xs) (by decide +kernel)
  have eq : (xs.map Prod.fst).toFinset = cols7.toFinset := by decide +kernel
  rw [eq] at er
  exact lower_impossible (by unfold proper; decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a h => er a (List.mem_toFinset.mpr h)) impossible
end PEqualNP.Outside.L_meta_116477_aux.Seven.Certificate

namespace PEqualNP.Outside.L_meta_116477_aux.Restricted

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_116477_aux.Seven

def projection : Fin 8 → Fin 7 := ![0,6,5,1,0,2,3,4]

theorem quotient (f : (Fin 8 → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin 8 → Bool, f (Function.update x 0 (!x 0)) ≠ f x)
    (hnc : ∃ x y : Fin 8 → Bool, f (Function.update x 0 false) ≠ f (Function.update y 0 false))
    (hcf : ∀ x : Fin 7 → Bool, f (Function.update (x ∘ projection) 0 false) = ExplicitCircuit.target x)
    (hc : HasCircuitSize 8 f s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 ≤ s ∧
      ∀ x : Fin 7 → Bool, D.eval (List.ofFn x) = ExplicitCircuit.target x := by
  obtain ⟨C, ok, hsize, hev⟩ := hc
  have hc' : HasCircuitSize 8 f (s-1+1) := ⟨C, ok, by omega, hev⟩
  have hr := PEqualNP.Outside.L_meta_116477_aux.GateRestriction.one_gate_at 7 f 0 false (s-1) hdep hnc hc'
  obtain ⟨Q, hQ, hqsz, hqev⟩ := PEqualNP.Outside.L_meta_116477_aux.GateRestriction.relabel_size projection _ _ hr
  have comp (x : Fin 7 → Bool) : Q.eval (List.ofFn x) = ExplicitCircuit.target x :=
    (hqev x).trans (hcf x)
  have low := Certificate.complete TriangleBound.standardLower3 CliqueBounds.standardLower4
    CliqueBounds.standardLower5
  have hbin := GraphTarget.binaryLower low Q hQ comp
  have hmin : 11 ≤ Q.size :=
    Nat.le_trans hbin List.countP_le_length
  by_cases hn : ∃ g ∈ Q.gates, g.op = GateOp.not
  · have hs : 12 ≤ Q.size := GraphTarget.gateLower low Q hQ hn comp
    refine ⟨ExplicitCircuit.upper, ?_, ?_, ExplicitCircuit.upperComputes⟩
    · intro g hg
      obtain ⟨hg1,hg2⟩ := ExplicitCircuit.upperLegal g hg
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg1, hg2⟩
    · have hsize' : ExplicitCircuit.upper.size = 12 := ExplicitCircuit.upperSize
      omega
  · refine ⟨Q, ?_, by omega, comp⟩
    intro g hg
    obtain ⟨hg1,hg2⟩ := hQ g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg1 ⊢
    refine ⟨?_, hg2⟩
    rcases hg1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hn ⟨g,hg,h⟩)

end PEqualNP.Outside.L_meta_116477_aux.Restricted

namespace PEqualNP.Outside.L_meta_116477_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def quotientInput (x : Fin 8 → Bool) (i : Fin 7) : Bool :=
  [x 4, x 3, x 5, x 6, x 7, x 2, x 0 || x 1].getD i.val false

def wire (i : ℕ) : ℕ :=
  if i < 7 then [4, 3, 5, 6, 7, 2, 8].getD i 0 else i + 2

def remapGate (g : Gate) : Gate := ⟨g.op, g.inputs.map wire⟩

def expand (c : Circuit) : Circuit := ⟨⟨.or, [0,1]⟩ :: c.gates.map remapGate, wire c.output⟩

theorem expand_size (c : Circuit) : (expand c).size = c.size + 1 := by simp [expand, Circuit.size]

theorem expand_mono (c : Circuit) (hc : Monotone2 c) : Monotone2 (expand c) := by
  intro g h
  change g ∈ (⟨.or, [0,1]⟩ : Gate) :: c.gates.map remapGate at h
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
  let b := advance (List.ofFn x) ⟨.or,[0,1]⟩
  have ha : a.length = 7 := by simp [a]
  have hb : b.length = 9 := by simp [b,advance]
  have init_small : ∀ (z : Fin 8 → Bool) (i : Fin 7),
      (advance (List.ofFn z) ⟨.or, [0,1]⟩).getD (wire i.val) false =
        (List.ofFn (quotientInput z)).getD i.val false := by
    intro z i
    fin_cases i <;> first | rfl | simp [advance, GateOp.eval, wire, quotientInput, List.ofFn_succ, List.getD]
  have hv : ∀ i, b.getD (wire i) false = a.getD i false := by
    intro i
    by_cases h : i < 7
    · exact init_small x ⟨i,h⟩
    · rw [List.getD_eq_default _ _ (by simp [wire, h]; omega), List.getD_eq_default _ _ (by omega)]
  exact sim_fold c.gates a b (by omega) (by omega) hv c.output

end PEqualNP.Outside.L_meta_116477_aux

namespace PEqualNP.Outside.L_meta_116477_aux

def edges : List ℕ := [0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7]

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < edges.length / 2, (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

theorem depends : ∃ x : Fin 8 → Bool, target (Function.update x 0 (!x 0)) ≠ target x := by
  refine ⟨fun i => decide (i = 3), ?_⟩
  decide +kernel

theorem nonconstant : ∃ x y : Fin 8 → Bool,
    target (Function.update x 0 false) ≠ target (Function.update y 0 false) := by
  refine ⟨fun _ => false, fun i => decide (i = 2 ∨ i = 4), ?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem restriction_table : ∀ x : Fin 7 → Bool,
    target (Function.update (x ∘ Restricted.projection) 0 false) = PEqualNP.Outside.L_meta_116477_aux.Seven.ExplicitCircuit.target x := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem expansion_table : ∀ x : Fin 8 → Bool,
    PEqualNP.Outside.L_meta_116477_aux.Seven.ExplicitCircuit.target (quotientInput x) = target x := by
  decide +kernel

end PEqualNP.Outside.L_meta_116477_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_116477_aux in
theorem PEqualNP.Outside.L_meta_116477 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o legal _ computes
  have hc : HasCircuitSize 8 target gates.length := by
    refine ⟨⟨gates, o⟩, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨ops, cap⟩ := legal g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ops, cap⟩
  obtain ⟨D, hm, hs, hev⟩ := Restricted.quotient target gates.length depends nonconstant restriction_table hc
  refine ⟨(expand D).gates, (expand D).output, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨ops, cap⟩ := expand_mono D hm g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ops, cap⟩
  · change (expand D).size ≤ gates.length
    rw [expand_size]
    exact hs
  · intro x
    exact ((expand_eval D x).trans (hev (quotientInput x))).trans (expansion_table x)
