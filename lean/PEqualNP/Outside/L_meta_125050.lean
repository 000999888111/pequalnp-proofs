import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_125050.Wires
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

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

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

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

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

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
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

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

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

end PEqualNP.Outside.L_meta_125050.Wires

namespace PEqualNP.Outside.L_meta_125050
theorem ignoreLast {n : ℕ} {F : (Fin (n+1) → Bool) → Bool}
    (h : ¬ ∃ v, F (Function.update v (Fin.last n) (!v (Fin.last n))) ≠ F v)
    {a b : Fin (n+1) → Bool} (agr : ∀ j : Fin n, a j.castSucc = b j.castSucc) : F a = F b := by
  by_cases eqv : a (Fin.last n) = b (Fin.last n)
  · apply congrArg F
    funext j
    exact Fin.lastCases eqv agr j
  · have hlast : (!a (Fin.last n)) = b (Fin.last n) := by
      cases ha : a (Fin.last n) <;> cases hb : b (Fin.last n) <;> simp_all
    have eqb : Function.update a (Fin.last n) (!a (Fin.last n)) = b := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Function.update_self] using hlast
      · simpa [Function.update_of_ne (Fin.castSucc_ne_last i)] using agr i
    by_contra hh
    exact h ⟨a, by rwa [eqb, ne_comm]⟩
end PEqualNP.Outside.L_meta_125050
namespace PEqualNP.Outside.L_meta_125050.Engine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 150
def M60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def P60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400000 64) 0x0) 64) 0x0)
def M2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def NGOAL : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffff 64) 0xffffffffffffffff) 64) 0xffffffffffc00000) 64) 0x0) 64) 0x0)
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

end CircP
theorem all_cut {β : Type} (f : β → Bool) (l : List β) (n : ℕ) (h1 : (l.take n).all f = true)
    (h2 : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

end PEqualNP.Outside.L_meta_125050.Engine


namespace PEqualNP.Outside.L_meta_125050.Root
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def x (i : Fin 21) (j : Fin 6) : Bool := (![1, 3, 5, 9, 17, 33, 2, 6, 10, 18, 34, 4, 12, 20, 36, 8, 24, 40, 16, 48, 32] : Fin 21 → Nat) i |>.testBit j.val
def y (i : Fin 21) : Bool := (79032 : Nat).testBit i.val
open PEqualNP.Outside.L_meta_125050.Engine
def rows2P : List (Fin 21) := [3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,7,7,7,7,7,7,7,7,7,7,7,7,7,10,10,10,10,10,10,10,10,10,10,10,10,10,12,12,12,12,12,12,12,12,12,12,12,12,12,13,13,13,13,13,13,13,13,13,13,13,13,13,16,16,16,16,16,16,16,16,16,16,16,16,16,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,7,7,7,7,7,7,7,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11,14,15,17,18,19,20,0,1,2,6,8,9,11]
def oneRow (i : Fin 21) := List.ofFn (x i)
def X2P := rows2P.map oneRow
def INP2P : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a80d406a0 64) 0x3501a80d406a0350) 64) 0x1a80d406a0007ffc) 64) 0x1) 64) 0xfff0007ffc000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe007003801 64) 0xc00e007003801c00) 64) 0xe007003801c07fff) 64) 0xffffff0000000000) 64) 0x7fffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x203101880c4 64) 0x6203101880c4062) 64) 0x3101880c4000000) 64) 0x1ffffff8003ffe) 64) 0x1fff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40c20610308 64) 0x1840c20610308184) 64) 0xc20610308000003) 64) 0xffe000ffffffc000) 64) 0x3ffe000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7403a01d00e 64) 0x807403a01d00e807) 64) 0x403a01d00ebf8000) 64) 0x1) 64) 0xffffff8000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x880c4062031 64) 0x1880c4062031018) 64) 0x80c40620313f8000) 64) 0x7fffffe) 64) 0xfff8000000000)]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 6 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 6).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map y) = M60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref9 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).take 9).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref11 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).take 9).drop 4).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref12 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).take 9).drop 4).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref10 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).take 9).drop 4).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref11 ref12

lemma ref8 : (((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).take 9).all (fun l => !nopt 7 l) = true := all_cut _ _ 4 ref9 ref10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref15 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).take 8).take 3).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref16 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).take 8).drop 3).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref14 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).take 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 3 ref15 ref16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref18 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).drop 8).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref20 : ((((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).drop 8).drop 4).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref21 : ((((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).drop 8).drop 4).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref19 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).drop 8).drop 4).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref20 ref21

lemma ref17 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).drop 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 4 ref18 ref19

lemma ref13 : (((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).drop 9).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref14 ref17

lemma ref7 : ((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).take 26).all (fun l => !nopt 7 l) = true := all_cut _ _ 9 ref8 ref13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref26 : ((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).take 10).take 1)).take 14).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref27 : ((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).take 10).take 1)).drop 14).all (fun l => !nopt 6 l) = true := by decide +kernel

lemma ref25 : (expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).take 10).take 1)).all (fun l => !nopt 6 l) = true := all_cut _ _ 14 ref26 ref27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref24 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).take 10).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).take 10).take 1) (by decide +kernel) ref25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref28 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).take 10).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref23 : (((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).take 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref24 ref28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref31 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).take 10).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref32 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).take 10).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref30 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).take 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref31 ref32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref34 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).drop 10).take 2).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref36 : ((((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).drop 10).drop 2).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref37 : ((((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).drop 10).drop 2).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref35 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).drop 10).drop 2).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref36 ref37

lemma ref33 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).drop 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 2 ref34 ref35

lemma ref29 : (((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).drop 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 10 ref30 ref33

lemma ref22 : ((expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).drop 26).all (fun l => !nopt 7 l) = true := all_cut _ _ 10 ref23 ref29

lemma ref6 : (expand 7 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 26 ref7 ref22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref5 : (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((expand 8 (ROOTS)).take 27).take 15).take 6).take 1) (by decide +kernel) ref6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref42 : ((expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).take 3).take 1)).take 38).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref43 : ((expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).take 3).take 1)).drop 38).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref41 : (expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).take 3).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 38 ref42 ref43

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref40 : (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).take 3).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).take 3).take 1) (by decide +kernel) ref41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref44 : (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).take 3).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref39 : ((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).take 3).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref40 ref44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref46 : (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).drop 3).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref49 : ((expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).drop 3).drop 1)).take 23).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref50 : ((expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).drop 3).drop 1)).drop 23).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref48 : (expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).drop 3).drop 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 23 ref49 ref50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref47 : (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).drop 3).drop 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).drop 3).drop 1) (by decide +kernel) ref48

lemma ref45 : ((((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).drop 3).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref46 ref47

lemma ref38 : (((((expand 8 (ROOTS)).take 27).take 15).take 6).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 3 ref39 ref45

lemma ref4 : ((((expand 8 (ROOTS)).take 27).take 15).take 6).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref5 ref38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref54 : (((((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).take 3).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref55 : (((((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).take 3).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref53 : ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).take 3).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref54 ref55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref58 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).drop 3)).take 22).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref59 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).drop 3)).drop 22).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref57 : (expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).drop 3)).all (fun l => !nopt 7 l) = true := all_cut _ _ 22 ref58 ref59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref56 : ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).drop 3).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).drop 3) (by decide +kernel) ref57

lemma ref52 : (((((expand 8 (ROOTS)).take 27).take 15).drop 6).take 4).all (fun l => !nopt 8 l) = true := all_cut _ _ 3 ref53 ref56

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref65 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).take 8).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref67 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).take 8).drop 1).take 3).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref68 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).take 8).drop 1).drop 3).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref66 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).take 8).drop 1).all (fun l => !nopt 7 l) = true := all_cut _ _ 3 ref67 ref68

lemma ref64 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).take 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref65 ref66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref70 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).drop 8).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref72 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).drop 8).drop 4).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref73 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).drop 8).drop 4).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref71 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).drop 8).drop 4).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref72 ref73

lemma ref69 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).drop 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 4 ref70 ref71

lemma ref63 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).take 16).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref64 ref69

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref77 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).take 23).take 5).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref78 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).take 23).take 5).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref76 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).take 23).take 5).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref77 ref78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref80 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).take 23).drop 5).take 9).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref81 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).take 23).drop 5).drop 9).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref79 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).take 23).drop 5).all (fun l => !nopt 7 l) = true := all_cut _ _ 9 ref80 ref81

lemma ref75 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).take 23).all (fun l => !nopt 7 l) = true := all_cut _ _ 5 ref76 ref79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref83 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).drop 23).take 13).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref85 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).drop 23).drop 13).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref86 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).drop 23).drop 13).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref84 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).drop 23).drop 13).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref85 ref86

lemma ref82 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).drop 23).all (fun l => !nopt 7 l) = true := all_cut _ _ 13 ref83 ref84

lemma ref74 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).drop 16).all (fun l => !nopt 7 l) = true := all_cut _ _ 23 ref75 ref82

lemma ref62 : (expand 7 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 16 ref63 ref74

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref61 : ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).take 1) (by decide +kernel) ref62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref90 : ((expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).take 1)).take 30).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref91 : ((expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).take 1)).drop 30).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref89 : (expand 7 (((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 30 ref90 ref91

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref88 : (((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).take 1) (by decide +kernel) ref89

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref93 : ((((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).drop 1).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref94 : ((((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).drop 1).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref92 : (((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref93 ref94

lemma ref87 : ((((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref88 ref92

lemma ref60 : (((((expand 8 (ROOTS)).take 27).take 15).drop 6).drop 4).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref61 ref87

lemma ref51 : ((((expand 8 (ROOTS)).take 27).take 15).drop 6).all (fun l => !nopt 8 l) = true := all_cut _ _ 4 ref52 ref60

lemma ref3 : (((expand 8 (ROOTS)).take 27).take 15).all (fun l => !nopt 8 l) = true := all_cut _ _ 6 ref4 ref51

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref103 : ((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).take 10).take 1)).take 14).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref104 : ((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).take 10).take 1)).drop 14).all (fun l => !nopt 6 l) = true := by decide +kernel

lemma ref102 : (expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).take 10).take 1)).all (fun l => !nopt 6 l) = true := all_cut _ _ 14 ref103 ref104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref101 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).take 10).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).take 10).take 1) (by decide +kernel) ref102

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref105 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).take 10).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref100 : (((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).take 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref101 ref105

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref108 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).drop 10).take 14).take 7).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref109 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).drop 10).take 14).drop 7).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref107 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).drop 10).take 14).all (fun l => !nopt 7 l) = true := all_cut _ _ 7 ref108 ref109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref111 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).drop 10).drop 14).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref112 : (((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).drop 10).drop 14).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref110 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).drop 10).drop 14).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref111 ref112

lemma ref106 : (((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).drop 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 14 ref107 ref110

lemma ref99 : ((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).take 33).all (fun l => !nopt 7 l) = true := all_cut _ _ 10 ref100 ref106

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref114 : (((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).take 21).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref119 : (((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1)).take 15).take 6).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref120 : (((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1)).take 15).drop 6).all (fun l => !nopt 6 l) = true := by decide +kernel

lemma ref118 : ((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1)).take 15).all (fun l => !nopt 6 l) = true := all_cut _ _ 6 ref119 ref120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref122 : (((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1)).drop 15).take 1).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref123 : (((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1)).drop 15).drop 1).all (fun l => !nopt 6 l) = true := by decide +kernel

lemma ref121 : ((expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1)).drop 15).all (fun l => !nopt 6 l) = true := all_cut _ _ 1 ref122 ref123

lemma ref117 : (expand 6 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1)).all (fun l => !nopt 6 l) = true := all_cut _ _ 15 ref118 ref121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref116 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).take 1) (by decide +kernel) ref117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref124 : ((((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref115 : (((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).drop 21).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref116 ref124

lemma ref113 : ((expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).drop 33).all (fun l => !nopt 7 l) = true := all_cut _ _ 21 ref114 ref115

lemma ref98 : (expand 7 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 33 ref99 ref113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref97 : (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((expand 8 (ROOTS)).take 27).drop 15).take 3).take 1) (by decide +kernel) ref98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref129 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1)).take 20).take 8).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref130 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1)).take 20).drop 8).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref128 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1)).take 20).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref129 ref130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref132 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1)).drop 20).take 18).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref133 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1)).drop 20).drop 18).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref131 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1)).drop 20).all (fun l => !nopt 7 l) = true := all_cut _ _ 18 ref132 ref133

lemma ref127 : (expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 20 ref128 ref131

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref126 : ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).take 1) (by decide +kernel) ref127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref136 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).drop 1)).take 32).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref137 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).drop 1)).drop 32).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref135 : (expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).drop 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 32 ref136 ref137

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref134 : ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).drop 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).drop 1) (by decide +kernel) ref135

lemma ref125 : (((((expand 8 (ROOTS)).take 27).drop 15).take 3).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref126 ref134

lemma ref96 : ((((expand 8 (ROOTS)).take 27).drop 15).take 3).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref97 ref125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref143 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1)).take 19).take 8).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref144 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1)).take 19).drop 8).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref142 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1)).take 19).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref143 ref144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref146 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1)).drop 19).take 19).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref147 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1)).drop 19).drop 19).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref145 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1)).drop 19).all (fun l => !nopt 7 l) = true := all_cut _ _ 19 ref146 ref147

lemma ref141 : (expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 19 ref142 ref145

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref140 : ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).take 1) (by decide +kernel) ref141

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref151 : ((expand 7 (((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).take 1)).take 32).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref152 : ((expand 7 (((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).take 1)).drop 32).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref150 : (expand 7 (((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 32 ref151 ref152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref149 : (((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).take 1) (by decide +kernel) ref150

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref154 : ((((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).drop 1).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref155 : ((((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).drop 1).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref153 : (((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref154 ref155

lemma ref148 : ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref149 ref153

lemma ref139 : (((((expand 8 (ROOTS)).take 27).drop 15).drop 3).take 5).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref140 ref148

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref160 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).take 10).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref165 : (((expand 6 ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1)).take 23).take 6).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref166 : (((expand 6 ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1)).take 23).drop 6).all (fun l => !nopt 6 l) = true := by decide +kernel

lemma ref164 : ((expand 6 ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1)).take 23).all (fun l => !nopt 6 l) = true := all_cut _ _ 6 ref165 ref166

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref168 : (((expand 6 ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1)).drop 23).take 16).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref169 : (((expand 6 ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1)).drop 23).drop 16).all (fun l => !nopt 6 l) = true := by decide +kernel

lemma ref167 : ((expand 6 ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1)).drop 23).all (fun l => !nopt 6 l) = true := all_cut _ _ 16 ref168 ref169

lemma ref163 : (expand 6 ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1)).all (fun l => !nopt 6 l) = true := all_cut _ _ 23 ref164 ref167

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref162 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).take 1) (by decide +kernel) ref163

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref170 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref161 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).drop 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref162 ref170

lemma ref159 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).take 17).all (fun l => !nopt 7 l) = true := all_cut _ _ 10 ref160 ref161

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref173 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).take 34).take 11).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref175 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).take 34).drop 11).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref176 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).take 34).drop 11).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref174 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).take 34).drop 11).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref175 ref176

lemma ref172 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).take 34).all (fun l => !nopt 7 l) = true := all_cut _ _ 11 ref173 ref174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref178 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref182 : ((expand 6 (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).take 1)).take 11).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref184 : (((expand 6 (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).take 1)).drop 11).take 1).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref185 : (((expand 6 (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).take 1)).drop 11).drop 1).all (fun l => !nopt 6 l) = true := by decide +kernel

lemma ref183 : ((expand 6 (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).take 1)).drop 11).all (fun l => !nopt 6 l) = true := all_cut _ _ 1 ref184 ref185

lemma ref181 : (expand 6 (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).take 1)).all (fun l => !nopt 6 l) = true := all_cut _ _ 11 ref182 ref183

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref180 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).take 1) (by decide +kernel) ref181

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref186 : (((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref179 : ((((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).drop 1).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref180 ref186

lemma ref177 : (((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).drop 34).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref178 ref179

lemma ref171 : ((expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).drop 17).all (fun l => !nopt 7 l) = true := all_cut _ _ 34 ref172 ref177

lemma ref158 : (expand 7 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 17 ref159 ref171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref157 : ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).take 1) (by decide +kernel) ref158

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref188 : (((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).drop 1).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref189 : (((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).drop 1).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref187 : ((((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref188 ref189

lemma ref156 : (((((expand 8 (ROOTS)).take 27).drop 15).drop 3).drop 5).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref157 ref187

lemma ref138 : ((((expand 8 (ROOTS)).take 27).drop 15).drop 3).all (fun l => !nopt 8 l) = true := all_cut _ _ 5 ref139 ref156

lemma ref95 : (((expand 8 (ROOTS)).take 27).drop 15).all (fun l => !nopt 8 l) = true := all_cut _ _ 3 ref96 ref138

lemma ref2 : ((expand 8 (ROOTS)).take 27).all (fun l => !nopt 8 l) = true := all_cut _ _ 15 ref3 ref95

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref197 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).take 9).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref198 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).take 9).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref196 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).take 9).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref197 ref198

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref200 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).drop 9).take 3).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref202 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).drop 9).drop 3).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref203 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).drop 9).drop 3).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref201 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).drop 9).drop 3).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref202 ref203

lemma ref199 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).drop 9).all (fun l => !nopt 7 l) = true := all_cut _ _ 3 ref200 ref201

lemma ref195 : ((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).take 28).all (fun l => !nopt 7 l) = true := all_cut _ _ 9 ref196 ref199

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref206 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).take 15).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref207 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).take 15).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref205 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).take 15).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref206 ref207

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref209 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).drop 15).take 8).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref211 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).drop 15).drop 8).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref212 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).drop 15).drop 8).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref210 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).drop 15).drop 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref211 ref212

lemma ref208 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).drop 15).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref209 ref210

lemma ref204 : ((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).drop 28).all (fun l => !nopt 7 l) = true := all_cut _ _ 15 ref205 ref208

lemma ref194 : (expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 28 ref195 ref204

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref193 : (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).take 1) (by decide +kernel) ref194

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref217 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).take 12).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref219 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).take 12).drop 4).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref220 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).take 12).drop 4).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref218 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).take 12).drop 4).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref219 ref220

lemma ref216 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).take 12).all (fun l => !nopt 7 l) = true := all_cut _ _ 4 ref217 ref218

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref222 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).drop 12).take 2).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref223 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).drop 12).drop 2).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref221 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).drop 12).all (fun l => !nopt 7 l) = true := all_cut _ _ 2 ref222 ref223

lemma ref215 : ((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).take 28).all (fun l => !nopt 7 l) = true := all_cut _ _ 12 ref216 ref221

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref226 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).take 8).take 6).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref228 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).take 8).drop 6).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref229 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).take 8).drop 6).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref227 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).take 8).drop 6).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref228 ref229

lemma ref225 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).take 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 6 ref226 ref227

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref231 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).drop 8).take 12).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref232 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).drop 8).drop 12).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref230 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).drop 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 12 ref231 ref232

lemma ref224 : ((expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).drop 28).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref225 ref230

lemma ref214 : (expand 7 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 28 ref215 ref224

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref213 : (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((expand 8 (ROOTS)).drop 27).take 15).take 2).drop 1) (by decide +kernel) ref214

lemma ref192 : ((((expand 8 (ROOTS)).drop 27).take 15).take 2).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref193 ref213

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref238 : (((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).take 34).take 21).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref239 : (((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).take 34).drop 21).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref237 : ((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).take 34).all (fun l => !nopt 7 l) = true := all_cut _ _ 21 ref238 ref239

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref242 : ((((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).drop 34).take 8).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref243 : ((((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).drop 34).take 8).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref241 : (((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).drop 34).take 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref242 ref243

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref245 : ((((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).drop 34).drop 8).take 17).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref246 : ((((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).drop 34).drop 8).drop 17).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref244 : (((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).drop 34).drop 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 17 ref245 ref246

lemma ref240 : ((expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).drop 34).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref241 ref244

lemma ref236 : (expand 7 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 34 ref237 ref240

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref235 : ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).take 1) (by decide +kernel) ref236

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref249 : ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).take 3).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref250 : ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).take 3).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref248 : (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).take 3).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref249 ref250

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref253 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).drop 3)).take 30).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref254 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).drop 3)).drop 30).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref252 : (expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).drop 3)).all (fun l => !nopt 7 l) = true := all_cut _ _ 30 ref253 ref254

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref251 : (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).drop 3).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).drop 3) (by decide +kernel) ref252

lemma ref247 : ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 3 ref248 ref251

lemma ref234 : (((((expand 8 (ROOTS)).drop 27).take 15).drop 2).take 5).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref235 ref247

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref260 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1)).take 19).take 8).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref261 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1)).take 19).drop 8).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref259 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1)).take 19).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref260 ref261

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref263 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1)).drop 19).take 18).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref264 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1)).drop 19).drop 18).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref262 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1)).drop 19).all (fun l => !nopt 7 l) = true := all_cut _ _ 18 ref263 ref264

lemma ref258 : (expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 19 ref259 ref262

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref257 : (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).take 1) (by decide +kernel) ref258

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref268 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).take 1)).take 39).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref269 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).take 1)).drop 39).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref267 : (expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 39 ref268 ref269

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref266 : ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).take 1) (by decide +kernel) ref267

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref271 : (((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).drop 1).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref272 : (((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).drop 1).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref270 : ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref271 ref272

lemma ref265 : (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref266 ref270

lemma ref256 : ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).take 5).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref257 ref265

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref276 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).take 1)).take 30).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref277 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).take 1)).drop 30).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref275 : (expand 7 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 30 ref276 ref277

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref274 : (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).take 1) (by decide +kernel) ref275

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref282 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1)).take 19).take 8).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref283 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1)).take 19).drop 8).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref281 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1)).take 19).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref282 ref283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref285 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1)).drop 19).take 17).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref286 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1)).drop 19).drop 17).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref284 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1)).drop 19).all (fun l => !nopt 7 l) = true := all_cut _ _ 17 ref285 ref286

lemma ref280 : (expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 19 ref281 ref284

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref279 : ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).take 1) (by decide +kernel) ref280

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref289 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).drop 1)).take 38).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref290 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).drop 1)).drop 38).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref288 : (expand 7 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).drop 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 38 ref289 ref290

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref287 : ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).drop 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).drop 1) (by decide +kernel) ref288

lemma ref278 : (((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref279 ref287

lemma ref273 : ((((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).drop 5).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref274 ref278

lemma ref255 : (((((expand 8 (ROOTS)).drop 27).take 15).drop 2).drop 5).all (fun l => !nopt 8 l) = true := all_cut _ _ 5 ref256 ref273

lemma ref233 : ((((expand 8 (ROOTS)).drop 27).take 15).drop 2).all (fun l => !nopt 8 l) = true := all_cut _ _ 5 ref234 ref255

lemma ref191 : (((expand 8 (ROOTS)).drop 27).take 15).all (fun l => !nopt 8 l) = true := all_cut _ _ 2 ref192 ref233

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref297 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).take 8).take 2).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref298 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).take 8).drop 2).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref296 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).take 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 2 ref297 ref298

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref300 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).drop 8).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref302 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).drop 8).drop 4).take 4).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref303 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).drop 8).drop 4).drop 4).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref301 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).drop 8).drop 4).all (fun l => !nopt 7 l) = true := all_cut _ _ 4 ref302 ref303

lemma ref299 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).drop 8).all (fun l => !nopt 7 l) = true := all_cut _ _ 4 ref300 ref301

lemma ref295 : ((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).take 22).all (fun l => !nopt 7 l) = true := all_cut _ _ 8 ref296 ref299

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref306 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).take 10).take 1).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref307 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).take 10).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref305 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).take 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref306 ref307

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref312 : ((expand 6 (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).take 1)).take 11).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref314 : (((expand 6 (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).take 1)).drop 11).take 1).all (fun l => !nopt 6 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref315 : (((expand 6 (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).take 1)).drop 11).drop 1).all (fun l => !nopt 6 l) = true := by decide +kernel

lemma ref313 : ((expand 6 (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).take 1)).drop 11).all (fun l => !nopt 6 l) = true := all_cut _ _ 1 ref314 ref315

lemma ref311 : (expand 6 (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).take 1)).all (fun l => !nopt 6 l) = true := all_cut _ _ 11 ref312 ref313

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref310 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).take 1).all (fun l => !nopt 7 l) = true := expand_refute 5 (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).take 1) (by decide +kernel) ref311

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref316 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).drop 1).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref309 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).take 2).all (fun l => !nopt 7 l) = true := all_cut _ _ 1 ref310 ref316

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref318 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).drop 2).take 3).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref319 : (((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).drop 2).drop 3).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref317 : ((((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).drop 2).all (fun l => !nopt 7 l) = true := all_cut _ _ 3 ref318 ref319

lemma ref308 : (((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).drop 10).all (fun l => !nopt 7 l) = true := all_cut _ _ 2 ref309 ref317

lemma ref304 : ((expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).drop 22).all (fun l => !nopt 7 l) = true := all_cut _ _ 10 ref305 ref308

lemma ref294 : (expand 7 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 22 ref295 ref304

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref293 : (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).take 1) (by decide +kernel) ref294

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref324 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).take 2).take 1)).take 33).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref325 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).take 2).take 1)).drop 33).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref323 : (expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).take 2).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 33 ref324 ref325

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref322 : (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).take 2).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).take 2).take 1) (by decide +kernel) ref323

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref326 : (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).take 2).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref321 : ((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).take 2).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref322 ref326

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref331 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1)).take 46).take 29).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref332 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1)).take 46).drop 29).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref330 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1)).take 46).all (fun l => !nopt 7 l) = true := all_cut _ _ 29 ref331 ref332

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref334 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1)).drop 46).take 18).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref335 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1)).drop 46).drop 18).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref333 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1)).drop 46).all (fun l => !nopt 7 l) = true := all_cut _ _ 18 ref334 ref335

lemma ref329 : (expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 46 ref330 ref333

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref328 : (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).take 1) (by decide +kernel) ref329

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref336 : (((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref327 : ((((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).drop 2).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref328 ref336

lemma ref320 : (((((expand 8 (ROOTS)).drop 27).drop 15).take 5).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 2 ref321 ref327

lemma ref292 : ((((expand 8 (ROOTS)).drop 27).drop 15).take 5).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref293 ref320

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref342 : (((expand 7 ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1)).take 45).take 27).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref343 : (((expand 7 ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1)).take 45).drop 27).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref341 : ((expand 7 ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1)).take 45).all (fun l => !nopt 7 l) = true := all_cut _ _ 27 ref342 ref343

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref345 : (((expand 7 ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1)).drop 45).take 17).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref346 : (((expand 7 ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1)).drop 45).drop 17).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref344 : ((expand 7 ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1)).drop 45).all (fun l => !nopt 7 l) = true := all_cut _ _ 17 ref345 ref346

lemma ref340 : (expand 7 ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 45 ref341 ref344

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref339 : ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).take 1) (by decide +kernel) ref340

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref348 : (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref353 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1)).take 39).take 17).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref354 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1)).take 39).drop 17).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref352 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1)).take 39).all (fun l => !nopt 7 l) = true := all_cut _ _ 17 ref353 ref354

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref356 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1)).drop 39).take 19).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref357 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1)).drop 39).drop 19).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref355 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1)).drop 39).all (fun l => !nopt 7 l) = true := all_cut _ _ 19 ref356 ref357

lemma ref351 : (expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 39 ref352 ref355

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref350 : ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).take 1) (by decide +kernel) ref351

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref358 : ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref349 : (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref350 ref358

lemma ref347 : ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref348 ref349

lemma ref338 : (((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).take 4).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref339 ref347

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref364 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1)).take 40).take 18).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref365 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1)).take 40).drop 18).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref363 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1)).take 40).all (fun l => !nopt 7 l) = true := all_cut _ _ 18 ref364 ref365

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref367 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1)).drop 40).take 18).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref368 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1)).drop 40).drop 18).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref366 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1)).drop 40).all (fun l => !nopt 7 l) = true := all_cut _ _ 18 ref367 ref368

lemma ref362 : (expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 40 ref363 ref366

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref361 : (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).take 1) (by decide +kernel) ref362

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref369 : (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).drop 1).all (fun l => !nopt 8 l) = true := by decide +kernel

lemma ref360 : ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).take 2).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref361 ref369

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref374 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1)).take 43).take 28).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref375 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1)).take 43).drop 28).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref373 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1)).take 43).all (fun l => !nopt 7 l) = true := all_cut _ _ 28 ref374 ref375

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref377 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1)).drop 43).take 16).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref378 : (((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1)).drop 43).drop 16).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref376 : ((expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1)).drop 43).all (fun l => !nopt 7 l) = true := all_cut _ _ 16 ref377 ref378

lemma ref372 : (expand 7 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 43 ref373 ref376

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref371 : (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1).all (fun l => !nopt 8 l) = true := expand_refute 6 (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).take 1) (by decide +kernel) ref372

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref380 : ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref384 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1)).take 33).take 18).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref385 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1)).take 33).drop 18).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref383 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1)).take 33).all (fun l => !nopt 7 l) = true := all_cut _ _ 18 ref384 ref385

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref387 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1)).drop 33).take 21).all (fun l => !nopt 7 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref388 : (((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1)).drop 33).drop 21).all (fun l => !nopt 7 l) = true := by decide +kernel

lemma ref386 : ((expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1)).drop 33).all (fun l => !nopt 7 l) = true := all_cut _ _ 21 ref387 ref388

lemma ref382 : (expand 7 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1)).all (fun l => !nopt 7 l) = true := all_cut _ _ 33 ref383 ref386

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref381 : ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1).all (fun l => !nopt 8 l) = true := expand_refute 6 ((((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).drop 1) (by decide +kernel) ref382

lemma ref379 : (((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).drop 1).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref380 ref381

lemma ref370 : ((((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).drop 2).all (fun l => !nopt 8 l) = true := all_cut _ _ 1 ref371 ref379

lemma ref359 : (((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).drop 4).all (fun l => !nopt 8 l) = true := all_cut _ _ 2 ref360 ref370

lemma ref337 : ((((expand 8 (ROOTS)).drop 27).drop 15).drop 5).all (fun l => !nopt 8 l) = true := all_cut _ _ 4 ref338 ref359

lemma ref291 : (((expand 8 (ROOTS)).drop 27).drop 15).all (fun l => !nopt 8 l) = true := all_cut _ _ 5 ref292 ref337

lemma ref190 : ((expand 8 (ROOTS)).drop 27).all (fun l => !nopt 8 l) = true := all_cut _ _ 15 ref191 ref291

lemma ref1 : (expand 8 (ROOTS)).all (fun l => !nopt 8 l) = true := all_cut _ _ 27 ref2 ref190

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ref0 : (ROOTS).all (fun l => !nopt 9 l) = true := expand_refute 7 (ROOTS) (by decide +kernel) ref1

lemma roots_ok : ROOTS.all (fun l => !nopt 9 l) = true := ref0
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 9 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : ∀ i, C.eval (List.ofFn (x i)) = y i) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 6
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildP C.gates hF 6 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 9 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 9 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (9 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem impossible (f : (Fin 6 → Bool) → Bool) (sz : HasCircuitSize 6 f 9) (fits : ∀ i, f (x i) = y i) : False := by
  obtain ⟨C, basis, hs, hv⟩ := sz
  apply refute_core C (fun g hg => ⟨(basis g hg).1, (basis g hg).2, by simp [NT]⟩) hs
  exact fun i => (hv (x i)).trans (fits i)
end PEqualNP.Outside.L_meta_125050.Root

namespace PEqualNP.Outside.L_meta_125050.Finish
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def pi : Fin 21 → Fin 6 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5]
def pj : Fin 21 → Fin 6 := ![0, 1, 2, 3, 4, 5, 1, 2, 3, 4, 5, 2, 3, 4, 5, 3, 4, 5, 4, 5, 5]
theorem xb : ∀ t, List.ofFn (Root.x t) = List.ofFn (fun k : Fin 6 => decide (k = pi t ∨ k = pj t)) := by decide +kernel
theorem yb : ∀ t, (4294968 : ℕ).testBit (6 * min (pi t).val (pj t).val + max (pi t).val (pj t).val) = Root.y t := by decide +kernel
end PEqualNP.Outside.L_meta_125050.Finish

open PEqualNP.Outside.L_meta_125050 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_125050 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4294968 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, hF, hs, hv⟩
  apply Root.impossible (fun u => C.eval (List.ofFn u)) ⟨C, hF, hs, fun _ => rfl⟩
  intro t
  change C.eval (List.ofFn (Root.x t)) = _
  rw [Finish.xb, hv]
  exact Finish.yb t
