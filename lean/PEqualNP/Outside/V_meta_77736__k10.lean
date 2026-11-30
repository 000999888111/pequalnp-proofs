import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77736__k10

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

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

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 24 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 16 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def f_U : BFn 6 := fun x : Fin 6 → Bool => (17215267689986580672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows_U : List ℕ := [2, 3, 3, 4, 5, 5, 5, 9, 9, 9, 10, 10, 11, 11, 11, 12, 12, 17, 17, 17, 18, 18, 18, 20, 20, 24, 24, 28, 28, 33, 34, 35, 35, 35, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60, 6, 7, 19, 6, 7, 13, 21, 13, 25, 41, 14, 26, 15, 27, 43, 13, 14, 19, 21, 25, 19, 22, 26, 21, 22, 25, 26, 29, 30, 41, 38, 39, 43, 51, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def xs_U : List ℕ := [0x54f4fbaa9ef3f600703ba00e73f6, 0xab9b8fd5737c1f038383c0707c07, 0xcd2d3cd9a594fbcc0c3c19818078, 0xf24fd13e49ffa0f00fc01e01ff80, 0xfff2221ffe2944fff0001ffe0000, 0xffffffe0004200ffffffe0000000]
def pool_U : List ℕ := [0xc42d0d83e1503a, 0x84230b43e1303b, 0x70360d84110c52, 0x9c1f0c0611905e, 0xdc370dc4f0e03e]
def NN_U : ℕ → ℕ
  | 3 => 0x11
  | 4 => 0x59
  | 5 => 0x246
  | 6 => 0x823
  | 7 => 0x4ba
  | 8 => 0x35
  | 9 => 0x1
  | _ => 0
def HT_U : ℕ → ℕ
  | 3 => 0xe4a27887de8e5720d7663593cf40d5f7cb3d6fb1978bc72696140c649324ba506d87e95b5d2db2135ae3144b4512310e2d3b359a297c95000e22558d0dc1924300faf516
  | 4 => 0xfa920919fa54cedaf98e8bccf481df29f3931c80f03f595cea3f6040e6530298e2bfc47ce1f64158e19752f5dcf081b8dca316f4d9580908d854eeb6d5e3ae60d2dbe0f7d02fc812cc4b29edca44a568bca340ffbc584c35b5f13b3cb472cd52af9ff43bad1082ebac788973ac316bd5ac2d2021a61922f7a3868b529dbe1bce9bb019209afd6879978e5d6f939707a090ee24528ad4c4398713f2e97e42a5ed7d8b83d37c8d7c337a79b22a786be3df715efe6f6ffb4df86a0347786931c4e568f52d006497b4da648a305f63f9f752531f22025202656951f5acd14ec24d9a4d7fab1249034c2a4834968f48223d9f421ef46541b585ba3e22984d3aa5a98433662f78335c347832493fb131cf748b2cc03b812be3dbcb2a46650c29eee25025436e7825125710242ae45e1f0323e81e1faf071ba90794168c41d116027f4c15d9912a148110fc11c6e0f40afdac310ad1691909715bdd0963ffc20750d2b306ecb66e
  | 5 => 0xffc9ef36ffc13877fdb8bd07fdb70288fdb0985ffd7883fefd7407f1fd43390cfd34f9cafd349074fcf82816fc009684fb15b520fb045669fa8f3c92fa3174bffa27bf48f9e736ccf97e973af96c047ef955c4fdf93c8daff8f16c0bf8cb64bdf8602400f81b6a33f7954e4af784379cf7153a8bf6b0b4f2f5d2f6faf4b2a8f8f4b1be70f4b195bbf48ec8aaf4594a9af40235edf3fd0185f3b827b8f23e0b05f22bc77ff218eac2f16a1cb9f0959744f05cb892efd0f799ef8ae51deed378aeee9866edee7aa2e1ecf0f2c3eca383bfec7af3e3ebe69bbaeb224d9beb16b963ea9e9856ea66ce5bea4cce87e9db69b7e9c51124e99dc676e93b297be8207976e81275b5e7b2c041e79005d0e751c835e6d934cfe6705378e6070c46e58ecd74e57c04b5e47c020ee3f07ee4e34f8f70e34a98fde339100ae33211cce2c71a7ce2730f21e1e71aeae1dfe06ae1dd1feae1d2c82be1c392a3e146a5c5e132cb42e079ce53e0505ffddfee6ab7dde736aedda22052dd5ffbf1dcff4ad6dcf0fe43dcf081b8dc5ca3b2dc3427f1dbe6b6b2db71542cdb4126f3dab5a0e0da1dabddd9b6dee8d9531224d9081274d8c7507ed7d0130bd752eb7ed7247659d62f32edd612ffe8d5b6f918d552281ed50edd6fd4a8e97cd4218810d3e844add3e2a788d3c9f039d34cb2ecd34b16a7d2abcfd0d1fc1917d19fd174d17530d5d1510d27d0a3cf9ed03212aecfc9dbffcfac4b06cf24c1d3cec2d305ce72196ace2b5e9bce0a3dbecdfdfb7dcdccc3ffcd9d1ebfcd0061a1ccdecaafcca576f4cc0c5db1cbd1ac2acb4bbd06cad78c29cab4227dca620312ca29f306c9e1d1b6c9ae5b51c89e7ef2c85406edc802607fc7d16927c778baf7c70910c1c6a03a73c5d4c2e8c58b9550c5356f95c50c4512c4836abec4715d4cc4576ddfc42909f4c40877d5c38e3c35c3616a65c319b5d4c301fc6ec2d56722c28413c7c2700812c2290085c1749e45bfc165edbfb1a85cbfac4661bf5dc4c8bed94f36bcc432e8bc4718d9bbda7d64bb7cd638bb7814e5bb6bf291baa5ec8fba0487efb9ec060eb9d8bcdfb952548bb8cae5cbb8ab7209b7e29ff7b7709046b73e7feeb6ee278fb69be42fb66ca433b56da1e0b50f6481b4da5d86b4819d3bb3b878b2b389e676b347fb17b2e62349b2c90026b2c04a80b22ad581b1b6a999b186d0f6b08e960fb085167bb054e00cb012418bafec4982ae98b2a0aca3b925ac702d61abce296faba10e7fab75ae0eab7518d9ab3ed8eaaaee0117aad2d3fdaac370d0aaac8f70aa8fdce4aa3215eca8db86f9a8d5ba51a87b047da875e878a8500d7aa7f8454da74e8824a741ee36a663f6bca61c204ca5d9ba26a518bd33a481224ea463f2d4a456dd65a42cd18da427e5fea3f6ae80a3d407e2a3365192a29b043ea144912ca1180b38a0b9708b9fe935979fdc47269fd845d29eeadbbb9ec044d39ebb07789d570e829cafa10c9ca7c32b9c34aefc9b6fb5c99a2f64889a0c432499e64d1f99e228a7996388149959927d994118a698c04bb797b713fa9784811197788b52956a82a2955345d694f2ab5794daf21d937d159d9365dc35932664b892136e879198ccad9184945d914a971b90e43fd090e383bd904d3165904506f68f21e2f28d9e09648b8246d28b716d2f8b5041508b3ec9038a37d1fd896e062c8922f8f68916a29788da35ee88a53a5a889b8c368893fb9c87d8d94a8721f17786af00fc8692615e864e8cd68617701b84905ffb8449ee258363f78682d3bc9082d186428273f8b0815ccc6e80d7fb25808fea48801655177fa2b2bb7fa0e7e47d7d3d077d588f4b7d253f467ccddeeb7c7f88837c4362a67c03a4a77bd187d47b6dd8f97b5576507b27aa787a25f152788343a978814867785bba4377c6a94a77abe2ba7772e873776900ed76ebcfce76cb4b7e76979680762d92087593465e750654e074b2999774b2375873e51ecf72f5243571a5a8aa718e8ebe70a77524709b4852706d9b486fc5400c6fc26faa6fa392f66e5f65886dbcdfd46d5b1a7f6d32f0bd6cd6f6db6cb85f826c301fe76ba37f046b42eb896b10b0376b094a3c6ad937ac69d0f40b69a48d9c69a412356962adef6791a5b866c0be1c665b8ba665c3623665c2b76465c02dcc6523e0e16512df0f64a710686408723463d04522638f600463564ba06347c9816310429a62f3b8c96275e42f602eef845e9f57855e8b8fba5e14acf85d908fb35be370005a930a9e5a6a1a9959f6444a59ada1de59963ac159451bca592345a0591c6cd158805a6358708a40585e82c6579143c056891fa45647b4b25609b2f055f0de0554f8073f54a55933549548a65337194b52e788a852d7c7d251cc51a851531f815054ba6650034ef94ffad3aa4fb66cc54f91e6414f17cb724ee1bc584e6742f14e50e20b4d83e5784d15ba4f4c8e0f7b4b40f7034a05380a49e5857848b166ef485375d7483784924830e2b1481ca9c54698a70d45b22ace4550465c453214754520a2df4514a531433953cb41c2ab9a41678252414d61ca41105a9640a9520f4040d10840329a913fbabed93f3abc3f3efedcb93eb3ce083d1c08e53cd4c5e03be20d983b974d6b3b1163a73955afb0380ebbf038002dec37de1c48377f5a4c3686f0043621a31f35e4ad0934b57a3b347ed2d733f1d35a3254cb15324aff0d31f97ba9315f4def30c7e9673017ae832fe147912fb16d2d2f8a73902f312e182f09f2a92ebb74952eac22672e6af1e92e30bad32e2bb9812e0eeeaa2d6e6fbf2c7dd39b2b382feb2b2f793e2b0e67aa2ad5c0962a30ea882844f39a2840d3ae27d3f09f278aa0f12756f84b2706d97d262f5bd925487701253870da2529d9ce24a00ba1248c066323e6e8a023772e112367e59320b3adf920ab9d5220a60f051f40b4351e64effa1e2f601e1cce76411ab3b5bb1ab35e201a7c085c1a3bc26919d5c58b18c35a86188432ef186d2dda183666e917c7ead517512d191715784716cc0ab216be1b41167589fd164bde7a1635794f15d6254b1599b1c6154b6bda1508aa831432759913a5271e13a2fb2c131218f0130b1bd612fea556120824ea11f1d5ad11e3741f11b9a51a115cb3e50fbf237e0f86be700eff5b5c0d7558de0d0f258e0cf6c4d40ccb421e0a82a55a09d6f31309c699bf09587ebe08dd94040733b8c706f8ab9406abd54e04a0030d049b870002c10f9401a00d790188209600fa8bdd005ad50900405aad00054871
  | 6 => 0xfff6f038ffe13630ffd506bcffc25ae0ffa9bd76ff9d35baff8d2562ff8ae376ff6a1e66ff6454bfff62e4adff52a933ff50277aff2ac6cffefe5872fef3ac5afedcdfa5fec63715fe8fa7a3fe831cb5fe7bc719fe61e3bffe1e2575fddc814dfd62a7cafd608819fd509338fd2d05d8fd2728d7fd12efebfcc3deddfcb6ead3fcb051d4fcb000dafc9c8652fc5195a1fc241c6dfc053cf4fc04d0eafbb14d15fb6a78c4fb61b852fb4df628fb286996fb13f08ffb109118fb084f67fae71e9cfad5ab8afab2f9ebfa86c3defa6cd75afa611602fa06ad52f9ca3354f99f9c25f9905733f98a6ecaf970856af942d13bf922e5dbf8f7fbfcf8ee081cf8affd55f886237cf87f5dadf873fbe8f843b32ef7fcb3ccf7fc24c3f7e544e5f7c5e1e8f7b98837f7b1f380f74b4c38f748d470f73bceaef738378ff716ac2bf70b9af9f6f62446f6b20fbdf6a2822ef65dc878f6219487f6202d86f613eddbf60553a1f5e002e3f5db3b93f5bffe54f5bd2f6af5a07f97f5814fb6f561e63af55a836ff53b9b9bf5355852f5253536f50f40ddf4fd2ca0f4c09f07f498b7d7f4436593f41295d4f3da8807f3c9ba22f3b2ffe7f39a3ab3f38cd759f3833a5bf37a5bfbf361a7b9f33aa4d5f3338073f30c1d65f281fd1ef2709528f2690fe7f23d9546f237b42df2279cbbf2139cdff2071c7af1f688e8f1f20cdbf1d38d10f1bbccecf1b2955ef1a848e9f167618cf0ff0f32f086d6b6f047b5b9f0413b36f03a86aef025fee3f0187740efce4d3cefca05d2efc7ecd7efa99c0fef990275ef8c34deef828b7aef7daee2ef680c4bef5e2c7cef4469b1ef30d698ef150182ef0aeb00eefd9078eebc2d33ee5d3887ee3fddd8ee290cb5edfbfbc2edbee238edb071dfed8fb172ed8d2601ed7c683aed34a5eeed248eefed04bcb2ecdf6e6eec973c67ec8aee50ec71d3baec596471ec58e90aec54eecbec545080ec4b76d3ec1c1e00ec03da89ebd0baa3ebca63c4ebb5c6b5eb82ef0beb817277eb779ef9eacf8431eabb36acea5539a3ea50fbe4ea4c10b8ea357986ea1838ddea0df6b2e9f3a45de9dcc496e9c078c2e97518fde94a0eefe8f5fb10e8c54d76e8bfcbe8e8932a3ce86f82cee862f425e83793bbe826bb0ce8106da6e7f8a106e7ecc0e9e7e0c0d4e7d34e36e7cbab5de7b2fdf2e7aa4096e781db81e751c835e7504675e6abcd27e6aa78fde65ca102e64115f0e635fa05e5fca056e5ec150ae5d7b4f7e5a57537e587c87fe58151e4e55ea159e55a254ce55945c9e54050c2e523e55de5214451e51aadcfe4e9dd59e4e079f6e4b84e98e49e10a8e488761ee44883e0e3e06180e35c044ee34ca53be33665ade317ec5be3070221e2f687e2e294688fe23d64a5e238e898e2340705e202a8a9e1f9711be16dac12e161e9f3e14eec57e14cac63e11c1553e10d34e6e0e3d772e0b3a3ade0adcf60e08eb42be084f922e0340c16e00454bbdfd8ac0edfcc4291dfc8b8b6dfc184fbdf739ef1dee448ecded16446deb0788ddeaaf7aede86d37ede81e201de7f50a0de5f0f43de4450c7de0cf87adde752b7ddb91455dd9c58f1dd82d17add593b80dd2d0dd9dd1e2a27dcc87f62dc8fda1cdc80e717dc7037a8dc6b8278dc397a28dc1494f9dc0c2682dc0c2034dbef0f58dbde8419dbde1b65db9cf275db999d27db9488cedb87a6b8db7b3d3fdb43eb82db2c5593db256115db1a1be7db195830db0e6fdfdae09aa9dad51839dac80962dabe85dcda97d7a1da7891ecda4dbe69da4a7032da1e841cd9fa099fd9f1eac3d9d82954d9ad2fecd9ab9b6cd99e01c9d99b314ed998d86cd9968425d915a27dd90d4724d8aa8082d85a06a8d842d5edd81b1bd8d809d91ad802f33ed7e52c89d7d7f1c3d7793bd2d72c0910d72bdf39d6f4fd78d6eb771fd6bbfec4d659f748d634e2c6d5e90ca8d586f564d57a5b31d55f7d9dd54932bfd53937e2d50e76c3d4eef6fed4d3b6fed4bea6d6d498d575d492eb14d45eb051d45aca18d4355d04d43239f9d414bb55d3f41ff3d3e00a9ad3da2c48d38b449cd3854b35d36e6139d33175f9d32d2a8fd320f713d318af94d30a218dd2f78233d2f2d92ad2d5d0aed2c1ac44d29c5e00d250fc67d246c55cd23dd773d23d764ad2354585d227e7bcd203691bd1e3fafcd1cda3a1d19cd263d15f0ff7d15cd517d112a2cdd0dc1b57d08ad2e0d03097d3d02b3019cff65ed7cfe93089cfe62ab6cfc4af6fcfb36e44cfb348b0cfb22e17cfa376c8cf32088fcf06abb2ceeb5254cedbfc0dcec2d305ceb5b1fdce9dabebce7c8b0ece296ef2ce269e4dce0f2f66cdf50cfacdb9a0accda3e021cda11b5ccd96b03ecd850023cd622210cd4921a2cd1743a7cd0f5b1fccf4cf57cc520b28cc472f8bcc036d73cbf948c3cbc82b94cbabe029cb4bbd06cb49d979cb33a3e1cb183d12cb181d9dcb0283f6cad2f882cacece50cabe5115ca993612ca814cb8ca4c1381c9d1c97fc9cc873fc994a4efc98bb339c954a927c941ff03c92007e2c8a84294c88a1f16c86badc9c84739f6c83fc752c813c58ac807c003c7fd7791c7fa5437c7f5d82ac7eb0847c7df4f61c7bf983bc7b660adc78e4d47c7771275c7669832c739c386c72f11c0c72a9ba4c6a62e68c69c5eabc691a6bfc674397ec66b25b7c66abef2c6660b6fc648d647c643fd01c63ca8b8c5e3ef2cc5e3b423c5d4c2e8c5d2188bc5c9d10cc5c5b95dc5c003f9c57b32dec576f615c57589f5c53152b3c50a744fc4f718cbc4ec8f22c4b6d7d3c4a6da89c47f4171c469a77bc4418654c42b7b97c405fc9ec3fb4147c3e7085bc3c58182c3c2ad87c3a5deb6c3345257c2f8251bc29c5431c29bbe3bc26a2ed9c2523b5bc23984a6c1ff0047c1ef9314c1e38b71c1c00fa1c19bcd42c17f2322c1522db2c1365eb3c0b6b7d3c09d8a3bc098635fc054c733c05354c9bfd16e15bfc71f84bfb9cc65bf5364eebed2920fbecd3939be8e4552be6e8d9abe614309be495d07be1e514ebe0aab55bdedc19abdec821fbdd04f69bdcca483bdc6c8acbdb78234bdaaf77abd8fa11bbd471fbcbd3d66c6bd368038bd31e0e8bd2e134dbcf9eb6dbcf68685bce8cecbbc9d2737bc8a593bbc5e8891bc563d8dbc52b10fbc4b599bbc42842abb9d6ed6bb9c5868bb7d7259bb7c569abb6ddc36bb521b7fbb1fcd4bbb19ea8fbb16c747baf3501ebad83115bac12b58ba9b3725ba7e2c9eba77325aba40c303ba17b9aab9d772afb9c02937b9bb3432b98a8193b985eecfb964fb65b9344b17b8eb3f34b8ea1a21b8cae5cbb8a884f3b896e7c2b87e4ec7b85e839cb8341c5ab827c1ecb80f9e29b7c6a3ddb79108d4b785eaa2b754fc6cb7519157b745ffd4b7301641b7032a6cb6e4faaeb6def183b6b5e89cb67e5a66b645da53b62dd84fb60d60c6b6095498b5f31517b5c630f7b5c0c8ceb5a503ceb57b24fbb57875e6b5595314b558fc4fb554e75fb54ad3cab53a2499b521a83eb5051d14b4fd741ab4ebe64db4a17333b48f13dbb43601f4b42e913fb3e8efe2b3d783e7b360cfb3b3523f27b341efb5b2cc4ab1b2a132d6b29fb20cb27b6369b24e85efb24d935cb2344cdeb22754a6b21a233bb218f9d9b206d111b1be734fb171110ab16dd603b1671f64b14342b1b104c6bab0fc0eb0b0fbf6eab0d70a9bb0d64522b0d52ca4b0c2512bb0bd72a5b0b6df0ab08fe814b058da65b049316db0234694b00bfb4baffdd4eeafeff7ddafe646bfafbdc472af898320af6d9531af5727b5af1f8f6aaf1be44baf116addae9a1322ae83f129ae6e0796ae42dea8adf33909ade7d111addd884eaddbee57adb8421dada51edead2973a4acac8c91ac924bebac8e0957ac81ef7eac3ea852ac252b6babe0c891abbbc943abb1c6a2aba0debeab47343daaf163c3aae89157aa85e1abaa7aea3aaa2931fda9e790b8a9aa3356a98b8614a959bd81a958af97a94dd449a94d9584a9429a15a91fa98ea91d517fa9113f7ea8b7c96ea89beef9a88ba31ca87ae6e8a8772d86a85f1a84a7fe43a7a7b4c2e7a76deb84a75bd440a74ae6b5a72762b8a6d89345a6237fc7a610445ba5e8572fa5b8422ba5b7d7e3a597ab2ea591082ca58b5b02a55f6d2da5416c19a528b9d9a4f97f1fa46e64f6a44b706ba44a80eea41ef77ba3ed160da3de5d9ba3c09abfa3aab12ca39a4937a3908a1ea387669aa3730c23a354ff87a33ffe2ca31d8175a318cf41a2fb4ce2a2e4d0b4a248bfc7a246c305a2467fc1a2447663a22b68d5a224b4d7a21e4445a20fdd69a208492da1713a0ea1702e87a141bbe0a10dd934a0fdbac7a0c97769a0677712a0668060a013b1f09ff5d6479fdfafbe9fbb42779fb321d69f9905989f838f4d9f7c9fd19f7823c49f56e8c99f41e3d59f38ac479eec47169eba3f959e5f40e69e5b0ed29e4aa0b69e3db00b9e3a6db29de4b17e9dc948769da2cf6f9d8c06189d83936f9d5d09359d5464259d4851dc9d419f6d9d3ffeae9d244dbf9ce9f8cb9cbe35e89caa5f749c647db19c4cfb559c4c53a39c43008b9c0d9ea49c050f169bf3bb8d9bea11e49ba0e0969b49ec799b44f9219b14ae1a9b03ed2f9afeb2cd9ae319fe9a83a3e09a5cc50a9a252bc89a13c31f9a10f2dc9a0c43249a0a8d1a99f731a099cbdfcd99a557a4995106e3990d7fe599018ca598fee5a298f4991198deb06c98b939a6981ace5f980d75f297e9fa2297e95cbf97d712cd97c5b7c397be3e079787992b97825bf297773489976a35349734210c9714dd5497142fbf9705c2c596a829209640860e963007db9629116d960620ff960379f395dccff295a01c8b9534a590953488f6952ab92e94c97bef94beb0c794aad0c594a1ef94948e8197948db91c94734788946e7bef945d5df594135c9e93e6406e93898bca93686e389361f372935f38e4935bcb699345e1d693302fbc9318fd1b930b037d92d8de5a928dde6f92697c2392607481924b553091f50d8691ee5a4a91c75957918dae789155d10d9122f57691193c4290da6c1490d5169090c521a690a8171f90934cba8fe4cccd8fb46c148fb2450b8f691b358f25330d8f1d8cb58f19622a8f159f298f0d894a8eebc4ab8ec9426f8ea61ca38e9f75178e905dd18e72e3d08e6c8c868e5dd3d28e20c6578e0fd6e08d9394998d829a328d6e86db8d47774a8d09b5f88cf252128ced70a08cdcbf948cb7a8bd8cab98cd8c9a69198c932f608c8a4d1f8c874bec8c803ee18c57c2d08c536d2f8c4d58248c1731888c1176908bb7434e8ba26d638b82e6d08b716d2f8b4e70288b0596128a7694f78a7483428a620c638a4e964b8a28560189c2c69a899db1bb894d79b0894d741f8912f72e890398f388e01ca088d80d2d88d10deb88aa293f88747e12884f7bdf88449cc5880165f587f82cdc87ea8be987d21dbc87c8f1cd87c5bfab878e7a6487802088877a275d876ecd898740b54f872788b786d0470386c398dc86baaa5986b8cdc886b22743869559e48692615e86903aef86834b2a8682b0c086731bee866ecc71866a93b8863fc02a863abaad8608752685e5090885b92e0a85b82ef185b36da185b2c5d985a9170b85a151a985458e76852a7e0a8502ad4b84c2d19f8449ee25843b2574840e3a3283c1437d83b292c6838b4979838638088330194a831b275482e23be982d5840082b6f0f982a990a282836d5e8273f8b0826d492f8265a3058263e56c8214c92a821289de81f3e5bb81cee09681be0d79819a0ac7818d095a8187a6eb817ebca7811efa918116f89580f9526980cfda1a80b943a580b740ab80afb30c806054fe800b18177fb570957f9d81177f04d29b7ef0326b7e8f6e6b7e8b5ecd7e88b7f87e86e2017e78399d7e5a3e427e4882d27e389b847ddead687dd79c697d89180a7d402c3b7d3ca2547cc0dea67caaa0cb7c93d49e7c853bfc7c836fa57c75946e7c71bfd07c1241b07bd12d577bcef2f37bbaf2ad7b9a20487b8e1b907b7163e97b5fb6267b52a45a7b38a69d7ae6aec37abd70b47a7c225b7a476bae797eea08795ecb5b79467b5c79210a0978c7f30f78c7497178a7387678962a80787739ee78567edb783dc85d77e40fd677b9c17477818430776d57227763c1a4775e1d1e775afc0d774f217477452b717725beea7720bc7276f361ea76e013bb76d148b076c4f90f7690d625766d03737655b51f763d9c71760fa4c3760a2d2775eb4b0875de96b875da1aab75c1750f75b22aad758963847580d34a7571711f756a99997526407575098fd47501101f74f9feaa74dfc68874a74c70749144ee748bd22374630c3573dd13bc73d2253673c5178473b65b0c738b9e337360d4847343c9fd7323499a731c5fbd73043f1073002369729a9f3b7282ae1f726ceb0c725758ab72501ef272501c3172340a11721dc56871f55f1071e7de4a71bdba6471aecc59719d239a717ff912710b5fba70e97e9270cebc9070b916d270b4105c707cb53470376e4270241d9f7018b07d7009c03a700962b96fe02fe26fd526ad6fd0f5fd6fcf42256fa88af56f99e0f96f93516c6f8d1dc86f85ad1b6f7af1646f54ba226f4bae586f4b2fa66f4a7c006f421b346f4086e06ef790936ed1b2d86ecf030a6e3909b46e2212ab6e1e99ae6e1b1f746e0dd7566e0bcccb6e0b7d806d15512c6ceac12c6c549d5e6c300b806c2ca61b6bef80d46bc56b036bb538d96bb22cb46ba37f046b5a2f566af98e446ae89b486acdbb3d6acbda156ac066736ab7a39d6a54b59969cf4efa699f158d698a5e61697a9fd86955930f694ab3da69309e81690ececc68d00a5d68c91f1668c2cb4c68b8fadd68b6ee5b68afb835689ffafa68634c25686323b9684f207f6845527e6836cadb6822929767b9bda667b690ab67aa9d6167974eb26788053d677482c4675cae19675c92b667535b2866f82f2f66e8c92d66a94c8566921303665ebfbf665d5131664ea8c066101ad66609807665bbf0e365b4e96665b005b2658384a965834fdc656f13066544f38365366bf2652df45a6500a65264fe067464f8587d64f456bf64f4493a64c45b9264b29d8f64959567648bf366648be4e2647cf9ea6450cee3641a6f8563fb7c9f63cec48463c898f063904ff8637b15b56344ee6563166ec562f61d6162b1e5de6299bb246267866c625be8b562512373622dc7e762023bc761d276eb61ca176d61bb6c5761acfd246166c81f614e2db9612906cd61262258611f77ec60f8641660dc85c360d2bb44608c66c1608c481f6083b6b2607edc53607a60466045360d604420576041a7226040cb2e602eef845fe4f24e5f88488e5f2d83745ec635125ebdaec85eb2ec545eadf48e5ead97c95e9f57855e4b5e225e3cf5f35dee57385dee46645de2176f5de123c15dd453d45dca8b925dbba1365d9296795d5b7acc5d47c87e5cfd29dd5cf8c0ca5ce2b8495cba25705cb11e345c98b6f25c93cee75c4dc35f5c44ce4f5c325fa75c1ea8e55c1bbf255c0ef3895be510805bcb3c2a5b59b9a55b57fc905ade63665acb644f5aa29bff5a4d494c5a45a8725a3c39485a336c625a1fef2e59ed158b59ec39ba59e7037759c17b9559b4b425598f14c859777a3e59451bca59221257591302845906f41c59023dfb58d94f4f58b7cbf158a9ff7658a5e005582e3f3e57e5a9dc57bbecaf56e32e2656d5aa1856ccb44456b8166b56aceb4b56ab443756aa4d2b567249b6564b50c8564942d3563313a55619bb1d5611ba0556083ef4560189c655f5d7ca55f58bd755b6aa76559a51795596cdf2556d56e75547c7e355452ca8550d19f755089dea54fe4cab54d5e30b54d25dfb54c9266d54c70c4654be243f5484e8bf545ae657543670e753c1f17253908ea05360fd895358a67853404309531bb39a530aa20552e4de4b52dda46952d58a9c52b31192529c41c6525726cf524eefd8523c3bd452396a0651e5527651cd6b1251bc0c4b517d83985171d107516f1c46514b0263510350d950d66a4e4fe618954fdc382a4f91ecbe4f6096024f5946e24f4d585a4f3a5c024f3a01024f166f6e4f0bda544ee52dfc4ecbbe5e4ec2c8a54ec015014eb535954eb10f354e94ad124e66bc834e6587bf4e56a5844e0dfa574dd5776b4db04ffb4d88079f4d8238834d6bc7324d68f9574d678cf34d4d38fe4d25fb4f4d1361fb4d09fe3c4caf65064c8348584c7f69af4c722fa44c60733d4be885484be557cf4bbf330c4ba7faa94b9ed84d4b50d2cd4b251a444b04db6e4b00875a4ae497534ae3201e4ad98e6c4ac615974aa91c094a5b50314a2a36204a05e42e49fb948b49d26a8c496a87d349697558494e9fc849365d0e4914703048d33e1948cdb98948b79ba64861c19d485c2260484dfde948499d084845079e481caae347af8621478239ac477d8ec2477cd343473b72a9473152de472a7f6a4728d26b4712a0f3470ffe3e46f8a71146e4201c46c668be46bd4eaf469d05b846535ae6463ce783462e492e4606c07545fdd03f45b7084945a0e548457dc5e54564670d455bf1d9451f1d3b44f2456544b71d9d44a643b044994a6a448b3b7144487a57440ae4d44370ee59435609b0433dab7943186a5e4313d1b4427e87df427cfbba426140be42196b55420381c241ed5c9141cfa9c041c9365241a543a8417372004141da62413dfe0f412d5d2b4116a93740f0202640ea50f440e9b20c40cab9d940bb116940b31e5840a2f5d140911a66407007c640391b2740099a8e3fdf10713fd603dd3fd16c193f7f7d903f7e6b273f62f38d3f3469d03f0186de3f00ae693efc325c3ec5f26d3ea4e8983e94cc773e886fd93e6f3cff3e66ef083e60b55c3e40faca3e2666933dee38853db1efbe3db05aaf3da2add43d7873cd3d5bf72d3d491ca63d3fb6473d0dbf2b3c873bb23c504bc13c4249343c2f39483bf18fbe3b6ceef03b6886b63b4adf323b44d3013b2383bc3b11163e3ac89aba3a8cd1493a7ab9643a4100b23a2567203a17d5e939d36f0d39c7a40c3997823e39973b783991641d39835d11397ee104396ed8e6396e2733393f6987392bddf038baff0c3870352738525d54384ec1953844a1403808176937fcabe037e0550237c6464237a3e46d376589b4375b216537597cb0374015cd372ec0993717db6b36f1a1a736f0e27d36bb3bc036b90bf93683ff38367e0057363487c8363040283612e89c36081b8b35dbf5e735d74b4535b4730c35a7783935a4371735a31b7a3570a2d2354ac4a035414bb234f3e25b34edd3e434c0da1c34ac99d9345ef1953440901e343e0c3d340d1ea9340b0e4233db443533d7136133d262ad33aca681339d3910339bceb03371b2ff336d465d3341d37b3327145e33230a1b3322ab4b33157de232f2479632c7186532b1a0d03277ade03261c44d324aff0d322693153211406231ea933b31e4e2fd31616e5b315d2ed4315bc7df31116062310114ae30ca9f0a30bd76ec30641f24305b9ae93023ba7d3017000c2fe725b22fdd91272fb16d2d2f865c292f76ca742f6d739a2f4fd1862f1b0eed2edd3f392eb6bf982eb299a42e8aa91b2e71d7a52e6652be2e62e14e2e239e322e0aed7b2dbfc8c32d654d762d13a2ad2cd642fc2ca40d592c8e285f2c8ae9842c880d372c7f97e72c6404162c464cef2c2db3682c287c272c06e4202bf664822bf28fa72bd2874f2ba62abd2ba0c2842b8f8b992b8325bd2b5f4de22b42c5b22b21569f2b0469632af148552aee043f2ac1ef8e2aa362772a96592f2a9372b62a90e83b2a5751ad2a50f1ef29f324ee29e5a6c229ba01e529a5f22c29a071f6299459ef29734b3e29429fb3292c6acc291ca939291a5c9728fa9b0b28f1aed028d0f7262872cfef2855a4462852bb272808878427f26d2a27d9c2ac27bc2853279a27452785ef1327516ccb2713165827042f202703cd3c26cde22e26c71eec266fb052266a2e0f26616f36264e09f8262a841c25da144c25af7c03259dbb4f252d751825241868252391ee251a3abd2514543624fe53b324eadc4324ea061324e9d88d24bd342024af2ea1247eabb3246e1a34241377e62413109e24116f3b239c9c3c238c8be9238603d2232332832318e6bf22e7bd1d22de140122caaebd22a8b63e2253a8fe224da02e2218f0ee220e74a821d3502f21d23a4721d201cc21cfa0d021c7550421bafc9f216421bc214f04c52114c23e20e0734e20d0bc4720c96d672085ee112047948420267fbb201dc93d2009290d1fad92b41fa7d8321f9750091f7c41e31f6477e61f3f32751f3a5e2c1f2b058f1f0485461ef8df411ef7a40a1ea313441e6606f71e394b961e374df51e3612fa1e3545fb1e2b4afb1e1ae5601df313ef1dca99661dc3976d1d9fcfa61d5b3d5f1d217c801d166c421d0e0a9d1cf856001cf4e6031ce83f011cd9470a1cd4cafd1cc119fe1cb196fd1cacb4ca1c9e8b0e1c9553801c87ebe31c4f09601c3dcb4b1c2864e91c243e041c0ac0241c0a8bc41bec59ee1bb1e2f51b6467cb1b49d03f1b3d77101b3262fe1b0244e71ae6fa821ab10b5e1ab038e91a9205371a77c1fd1a3bc2691a3a00ab1a26e15719fcfc6019ac5a4f19624a62194b81ec194b7db4191fb216191767e818e375d718d2b81618b0e20d188b2b3f1817471217994d35178f520417537bbe1751462917512d19172f6d7e1720c3a51713f6871700b6c116f4a45a16f32fda16f3114d16b6b56a16adad4016a6c120168287f91674cc45166d51eb16603f70160d65dd15f2d65215e93aa215c2c73c15a4c8c51550378b1533ba0615157b8f15142bb51510ce98150c440114f60a5e14e51a78146ae54b1452d3e613fe614613da902913cd701913bd2eb913b395dd139152071390e890138f8253138f57d11385e1ae1355dab61327fbdf1321347c130e33fc12fdceff12cdc5e312b2b2ea12993029127761271274abee124878d01234e3c311cb03781170ba3f11622843114c7b2b11012c9e10fbfdb410cf658710a85a351098fdc810836c6a1081cb4b0fb7b2480f93cdda0f36db740f34b6dd0f303ad00f0c9c490ef9fae10ef0c3530ed74c290ec818c90ebeca5b0e60fa3f0e1b139f0da9a12b0d7db5480d615a610d0de9360d0c7b310ce908e40cdfb6bb0cd802cf0cb19cec0cb046d70c53bcdf0c351d4e0be93f490be55ca00bcd05fb0bb6aefd0ba2342b0b9395f40b7d40520b36269c0ae503d30adbe0c70ad4a70e0aafc1430aa8ee850a9530200a88dc160a6d13e50a645b770a599bec09fedf67099e49b0098fe7d6097f76d60929818608ff3da608de137908b096df08868e11083fb8fa07bf8d1207ab3d8407a6061707a1b4f8078f29d9077f06300777b661076d9cfe07679f62075d798107425af007129f6506fa504006cc731406c297d306bf63f706b2da130684fdfa068442ae067a5ddf0659411c0635a2110632578b0630f02605e7578e05dab8cf05c6189f05c220b5050ed6140507b8ea04b4939c04940c57048a9e670457f39a042085b6038136c6038086ff037bd4cb036eb968033a5fc202ab53b7027793810267794202443b280218eb7101de98a9019356e8017b363b0116a58900f9a54a00e98bad00e6c96400d3a89b00d195cf00a71ab3009ea803008ed59c00739a440034b18f00327aee0000a808
  | 7 => 0xfff82816fff6f038ffae464fffa9bd76ff866769ff4a4efbff02bf8efe8fa7a3fe51a94bfe43c179fe3d091bfdb1ae31fd963f1afd53b83dfd2b8418fd1a46acfd0eeed7fcec2b84fcb000dafca8d60dfc91dd34fc75da5bfc4e67d8fbf7777bfbbf3674fb9ab69dfb8129c8fb61b852fb48e0f4fb26de18faf888acfac7c957fab2f9ebfa8fdbedfa838476fa1663e7f9905733f98c8126f970856af942d13bf8aba20bf7e55672f7a0dce4f797c7d6f754298bf738378ff7069824f647460ef6219487f5fb60cef5d6bf86f59f11c1f52fecc1f526f15bf524b6adf50d853cf4c91e19f49f24fdf48fa3e0f3fe4b98f3f9a5a6f3d8dae8f3d8a8d3f27dd50df253e2d7f25397e9f1f20cdbf1e775ebf1b9c1bcf1a98b45f17c6353f100947bf0c722eaf0a075ebf062cfa9f00472edefd18721efaf2810efa9d587efa5597aef6832a0ef43d356ef007be7eee42f22eebc2d33eeabcd49ee83673eee74a595ee68b8d4ee35ae8fee1e87a4ee0542fded34a5eeed248eefed069d09ecb7fc92ec71d3baec156312eb3944edeaf15ef2ea68fd5cea50fbe4ea16f8c6e9fc0ff6e9f2d842e9d3234ee94c6603e93e136be936581be92d62a1e9037f95e8f57fbae8d85275e8ac3b7ce8498e82e830762ae8044883e7bea6b4e78e642de7504675e7331db4e7248dece6930c28e654cb0ae608d63de5da1216e5ab966fe55a254ce5214451e50d4632e4ea508ae4e8c43be4dabd7ce4c47dc2e44d5229e446602ee4080e6be3e56974e3b7d479e3a2b361e387e910e35c044ee32d472ce32292bde2c7ec65e28e0a1be270185fe265bb2fe258a987e238e898e1fdf3dbe1b99c4fe1626e9ee0df5b10e0d01568e0c5d7efe064d8d0dfc736f6df0c086cde9823a6de810884dddebc4adddaa3a7ddd115cdddc495bfddba5abcddb91455ddafa36ddd9834d2dd82d17add0e68bfdcc442aadcb5ce03dc8c9baadbf84442dbf26a87dbde8419dbd2f4cfdbd174c9dbb44e9cdb9cf275db3b406bdacf9a08da97d7a1da6be69dd9fa099fd9a28f31d9818b19d919e9f9d9114f80d8dc4f8cd842d5edd83ac49fd7eb8922d7d983e5d7ad563ed74f8f9fd705b886d6c4c0c9d6bbfec4d6a8c1fcd6656d00d63004d6d5d830d0d5b77421d5927b3ed586f564d544b6b2d5219939d51569f9d50448edd4b4195ad49d3856d455749ad4517fe0d413e2f6d403146ad3db7736d3c7a845d38f09bed3884450d38324cad379c315d378bf5bd2c048a3d2b6f41cd270fa20d227e7bcd1f745cfd1e920f5d1cfc1e7d1a58b93d18b9888d1469ff4d122732dd10b7c59d0b9c66ed0587806cfc68020cf881b9ecf33a5cacf32ef45cf32088fcec7e441ce013679cdfde5e5cdf5d4a7cddba80ccda3a5bbcd96b03ecd622210cce6f269cccd6522ccb4cb3acc900f75cb866023cb5a327cca40e55cca228596c9f1f7b8c9e65ffcc9dbe9d0c9c91778c9aaff72c8b0b06ec87d826ac7fa5437c7f5d82ac7bf983bc7b660adc7a8f910c7424838c6feee9ac682c781c6723556c61dd65ec60da0bfc5eb046ec5e464cdc5d91291c5d2188bc5c2c236c55c45b6c50a45f8c4b85897c4ac8c15c3e7085bc3d122fdc3bfdf0bc3a76cadc391e778c36e8bdfc3373a18c2c39ef8c2aba63ac29bbe3bc29b2ddec250e6c1c23ad8d9c1d3b25bc1c5f58cc14c2b6bc09d8a3bc06cc8abc054c733bfad3bfabf7a8187bf40f24ebeec7ff9bed2920fbeb0c33abe7be8bebdedc19abde1cff6bdc6c8acbdb5a24fbd9419b6bd4f46b7bd4e786dbd4cb376bd435518bcf5d787bce8cecbbce62310bc5df8dcbc3f494dbbb00fb6bb5f7e6ebb5a9e15bb3b0b6cbb12aebcbb0e18c4bade88cbba60648aba2d3bb9ba17b9aaba012c10b985eecfb977e254b96a940cb94c7d3eb9147abcb8d22ab3b8cbb7b4b8c57df0b87ff21ab8794631b873e3aeb870d643b83c0ebbb801aa97b7ade132b775eb6ab7498290b713c86ab6f9ffe9b69a1f44b664b21bb63db92db62b408ab59b1469b5821ab3b55fbf4cb53dc7a3b533c585b484d3d3b3d8c335b3cd9200b3be260bb360cfb3b35ed112b30c0dd3b2cc4ab1b28eaa2bb271baccb231a7a7b222575ab1fcdf50b1f9f47cb1946f67b188c45bb0f98fb4b0c2512bb0bcb2dcb0aae244b08fe814b058824eb051842db049316daffdd4eeafbd1039af07f7ccae875e24ae0bceedacd2ac7dac6cd182abf39b74abe15ea2abd7c034ab193548aade03dbaac8174baa992a6fa9f7bc3ca9b16fc9a9ae77fea9370ea4a906d895a8ea3324a8c021eea874c56fa7f80d44a7c5e344a7bcc727a6fd3e39a6a8da6ba6540f69a610445ba5c8f670a5a6d0baa5a03372a590c2d2a559aa34a5377119a52f8653a4ba10fba461a86aa45c270aa3c09abfa3aab12ca37e443ca354ff87a3270654a208492da1c81471a1bd3e12a1a7f9c9a14bc04da11c6e00a0b2707fa0a65e33a0a3a206a09f5e0ba081d918a077745f9fea2b4b9fd4e9f39fa772ec9f7823c49f65e1489e8734dc9e85f9e09e3cb5a29e39ab6b9dafede99d83936f9d1c11de9cc7cf759cbd3de39cb3ad3f9c6dedb19c378b409c21a1ad9be8301c9bcbf0089bb9a08e9b6e231f9b4622cf9b3b18419b24dc929ac895419aa4cbb39a7f39ae9a10f2dc99e1b2b299d59a7a9995b2c799484e9f98edc5a498564c1b98308b579802408d97ef144597d712cd975712f496efb62896989a7496565215960620ff95fa83f094b4acb7945a262d940bba77940988e193df8cd093def58f93d964da930b037d92d569af92d0140f9287e35d92697c239260d4659260227691225c0c911fa40790ea7dc390be501c909cd814904e034e8ffc60c38ff62f488fef57278fbf7b598f6e5f5b8f3309578f159f298ea330b28e7d11808e11bcc68d8444358d7c03488d79b6b98d5c869a8d3db2eb8d0e72c18c992d298c071f6d8bf8ad668bde4cf38bbec6fd8b85e6028b81f3fe8b7f4f808b4071a58b2de9f08b20bf788b1699c68ae06ca48a9d4df18a8b6e248a5409b38a1c76378a10f5c58a10198789b9f23e899b075e894d79b0880165f5878c8faa8785040387802088875ba12f8724749386ed40f086baaa59867cf04d86731bee865c4d9d864c514d8641a82f8616d197860ebf0185b2c5d98588a003855fa2b084f81c3284767eb1841db60683ca1e368386380883244e0c831c00f282fc3cfa82f838c282b2f8bc829b80e282709cd1826da6268249a260820b492381c46a3181b6941a8142276a80d962e98089242f8078567680432ed0802b20bd7ff711097f81ddca7f0990057ef9f5c67eea0c6f7eba6f3d7ea951827ea7779e7e8f6e6b7e3c93747e29b65a7dbe91b97d23c6e47d0397707cbe98f97cb9bcb37caca5ba7c52c87e7c13b4d47c1341a77bfd28897be6bab47b7b7e947b7b445a7b4a5d687b3c81957b141d797acc952f7ac4129d7abf351d7aa928d07a85ad007a82380c7a6826887a616aa179f1b68d79ee846d79935759797eea0879467b5c78d8602078c7f30f7873280d7852498777df38f0776c76e5773f7c6d77197a8b770efa6676e013bb76a76d55767b3fae765dad5475fae3bd75f77e4775f4fc1675ddae3474d16c7474a129ed747d429b7472a3dd74630c3573f20f7973e2417873c6c3c173a94c7173a3ed47736a7bb67360d4847343c9fd72e2abc972a54ab5728ec5ab7286a217727cc3b1726574ee725c0677725758ab72501ef2723dc5d17236ac7b71f5da8971f2466271ee9e5971bd6bdd71b59cf8713ee3907130fbbe7117fe61710b5fba70bf4cbb70a90982704bf5da6fd965c96fd825026f57043c6ef375ae6e9b85d26e92ea856e330e096e2c2b0e6e1e99ae6e18d9f86dbc7fd06d679f746d31822c6cfdc9116c49f4406c36f8516c300b806b0aee5a6af4e0726ace492c6a9df96e6a75a2ea6a57b5496a1162dd69dac61869a4e5496982503b696de64d690ececc69005fec68ba4b1a684f207f684e062b682a95b86822929767e060ab6792d2a567739fff6700b38266f0aaf566d4802d665226f3662253026608e2b56606d61965ff5d1a65a321a56561d7ca654d8a5f6542dbf264fc025364a6fc01649aa746649858e3641bb19863525a2c631cf2136308319c625123736243c68c62023bc7619b541d6185bf4d61248ac761147bb260e8c08560dbd40b60c4f6ac60998318608984c1607a60465ff1c1ae5fea90805fd059fe5fc6d0545eadf48e5e56a58b5e227f285dee57385dde99375d9aa6fd5cf7bada5cf290c55ca020de5c924d175c5cb4985c1a9ce65b9a32305aa975fe5a792c485a5f6ae959f2e86b59d2975c59cf0fd2598f14c85951faa25947af8e58d94f4f58ad96c6588bf65758645288584bb53d581c86285810de2957c88dd656ff366a56f1e6da56a0644a565fa70b5548305b55089dea54b65006545ae657542ef1545421ce4e53d17126536feb85536310e752fb221952f078fb52a9687c526af5035216a442516f1c465166cc095164de7050f86bca50c7ddec50c096d750b1d004508632b3507deefb5032927c4f9acf694f932cc84f7626eb4f0bc6504f024aa14ecbbe5e4e29b8ef4e1f33574dfd8b484d85af4b4d844e264d77bc2e4d678cf34d095bef4cd1d6d84c42ae274be58af74be10ded4bd166dd4bbc9ca64ba539364b6dc03d4affa29c4ae3813f4a253c704a23fda949e60cc749c3cd79498be5ef495aa63d48f0bd4948c12f2a48825d0a47f14e8b47a3a02e475bb163475a709c4742aedf46cfaf9b46b2868345da88ba45ad3ed64586a96e4487a87c443bad60440c1da34408139343df6eba43bcfb5f439dbd644358cac14347aba743186a5e4273dec141c9365241979993414ffab9413e8cb04116a93740fc944240d0ebcb40911a664075948d3fdb98743fda67573fba92da3f7e6b273f71b19c3f55d84e3f52a20d3f3469d03f1735e83ece12853eaaa6673e6f3cff3e66ef083e2a59743dbbf9353d6b480e3d61a2da3d24811c3d109aae3c9d99873c90e1e23c2f39483c29479b3be19e513b8f5adf3b852a973b6f68d63b43202e3b34ff6e3b2624983a17d5e939b0d2db39a0f61c398d99b8397ee104396cdb3439080ae7386eb3673852fbfb382bfb08381e7dca372ec09936e62d803694020d363ade8d3631bd9535a31b7a357420ef35148a0834db187734a629c9346cb838340e1c003408a29c33a6fffb339ce880333fc10b32d53445328ec66a32889b22325e7027324a36d9321a3ae331a2798c319dfd7f315e8602315bc7df313f473430d3607f30bd76ec30b5050830a9ad353023ba7d30127b6930012af82ff8fa532fe725b22fa5b11a2f0b59d62ef9095a2ed781472e9d49fb2e8e3d092e8aa91b2e2f33c02e1a0bfb2de9b75e2dc5363f2db223cb2daeeda42d42dffa2d19b7722d16b1342cfcf10b2ce83fdc2ce5cfb92cd7bd9f2cc27cc22c6791a52c1c784d2c0e945b2c0c0c5f2be4ab592bb644932b6d00552b21569f2ae4e4dc2a65723e2a4e86ca2a2ed79e2a16d77029fcec882999d606299459ef2979eaf12934676d2927eebf28faf5dc28fa9b0b287ddffd285e16332852bb27284a29862837a25227f2e7772706da8f2701999c26a8788726a7d97c26789952266c9f14266663ee264e09f8260ddcad25fe3ed525dac9aa25472ee5251a3abd250f919f24b51e332486ae2024620b43245f822f245b9bda24434f192420d24b2411e218240a6e1e23da3f8e2398472023869cc8238603d22363809c232ccd2d2318e6bf221b306e220d974c21ea27ee21c622322186ddc821718b8c21685861210aefdd20fc683a20f1ef0020e0734e20bdf1e520979e45204de82a204da29c1fe38bb91f8490be1f7dcb101f7527451f4f35f81f30f7ce1f22ee901ee7f5741ee0d5b91ec4fa791ec42bf91e618aea1e51fb351dcd8aaf1d2cab761d166c421d021ce71cd4cafd1cc119fe1ca23e221c81251b1c7920631c63540a1c109f601c0a8bc41b8fd7401b6467cb1b63852c1b3110811af524ed1aac4dfb1a8c7c791a4687d119ea787e19a5fa43195763cf1914451c18fcb09d18de052d1898abc21864ed8a183875b5182dc1081722df4716c079f316a6c12016183a29160d65dd15be5e2915b6ea6815b4b8dd159f8e1515783d11154bbb7e153579a31533ba0615312dd6151360be151249ed14f03ca0146b42d013db584c13959212136f135d1310bf9112bfcc9812ae2e4712a576da1294ad3111c515e311badb6a118065ec11733425114c7b2b112feb831129efe710c0998b0feb13140fd4a9910fbd7b9e0f8362910f6f22240f303ad00f2bf5710effc7ca0ee35bb60edf966e0ed74c290ec3ce7f0e360a530e32365f0daaaa870d7138f60d52d6810c64c90e0c4b4bdd0c36b2580c3588e40bff6b9c0bcd05fb0b1ebba10b00ecf00af086930ab5a9d00a368ca409c36bac09bf6b7a099250a00963c6a609438c5a0920491908abc947089d18de0898792c0890bd1a0883de0d085dede507fafa8e07a72b5107a71780078f29d9074e3caa06e9546006e8586306c69f1f06a3d08a066987ae05eacde805dab8cf05c9c70205c6189f05a340c50522f3db04dcc7c104b4939c04afffd3045cf2f20444c85c0443f67c03ff9faa03eab7a303ba3315038e056e038086ff02fd58a302e99b080285e10102834a960273953a0236f9550220439c0218eb710201b72701dab727019356e8016c5b92011c41e000f7683500693d8d0034b18f001aa2bf00061a5a
  | 8 => 0xef007be7ee68b8d4e7bea6b4e7504675dbde8419d83ac49fc7f5d82ac054c733bade88cbb873e3aeb484d3d3b3be260baffdd4eeab193548a5377119a3aab12c9fea2b4b9c21a1ad9be8301c9995b2c7960620ff8f6e5f5b8e7d11808d79b6b98b85e602865c4d9d82709cd17caca5ba78c7f30f76a76d55767b3fae713ee3906fd965c96c300b80690ececc64a6fc015c1a9ce650c7ddec4ecbbe5e4742aedf319dfd7f264e09f8250f919f1ec4fa79136f135d1294ad31117334251129efe70c3588e409438c5a02e99b080220439c00693d8d
  | 9 => 0x4ecbbe5e
  | _ => 0
def PT_U : ℕ → ℕ
  | 3 => 0x3b21302833005232002221301830302720203a21000823400520303221201431305322104232003d22302431301d332042330
  | 4 => 0x17d6030683240786041af3241402211e5f0213221403e3321f73300e620204630202d3130b320415420315d3052452051e57302312030093341463500053140cf2040e92410bb2130652240112042013150652132293401ed3031ea3341ea20403a22400b60319521302823416c2241a431419530200a32013d21517f31317a32408c31218e3500b060314f3132102241e5e012253301413241ac20300520200a3400652101173241e510022a21419f3120e73402293301ce3050f33140e73321e5e020d93141dd2131e51031e02021813041e550316922318130306e3040b73141ed2140ab3130a5334133214087a020656130953140433201e5f010843140a22211e031418e34007e324
  | 5 => 0x18c3504a73026ae3151ea60462e34034033024b3501c63153fe3502473501583304721005893505c560317c3504d83502742036363300392031de70447330319f3041f430512b3503cc23644b1033fe30418d3045ca2516c02034361046a53502432216353126987026cd6541733046e122423e20307a2156f860463835001b3056cf203436f433443510b720350321411260358021428f20413530518272417fe1244b1007a220367020300a21063fe122bb60432a2603353056c62107882051c72154876503cc2303ec30459f32059b3505703403742131853603662065ad34153a3015983034692511142215d67510b1340472e0363f1000d43057bd3050d230432d2054c93414a32214721042272040b0f203933051613404963617143500b03136f86050043030c3f0344b1040b3321436f233432041232214803502753024725045be2034281044d62043ff2615ad20363fe134a430228e31236620570424044b5045c365415b2402b92256ae3140603052c620640110108125078f3207962151182034285044a32053c72614e834081730368835017fa1345065279b2511da6043063033f32032ea32022030202630529020344d604272204436e0301c3358033045842251ab35163f7405782253d82037247135aa2214a73307f13400486033b7223166210472e022432050b7a0328e35023920518035043610017fe0280a3056e53207526046c43302c62053a821247721044c30565830470f2055566045fd3402d36024364030c310067210023c30420422651a2355c36503843407b73051263507af3031a23314e76547e124033e2137ae24072435179831532a2030b06404eb2352f82102323050f93506fb2216953400c310211e61454b21343a2205042324413154ca23519522421d3041dc3041952134a922504a702672e307cf36066920560120239a30120422537f20327420277124065023255e3407303153762036843023142031dc3030c31036452151ba34014120430065235a20439333029e21357f35038d33045065425925162620572e35047860319d3033096046ef3144812321142052362510b0f12472f031613500aa3510f721504060480530303a6035f72610db2040243613883130b22054e43500f72046af3044197240d23011911004c63405eb2500882303f42025a520624b34024734065c210436e4317fe032ee3302ea3304a43505d67540b0b131053030c3e0322570463e3044073016452142742057032031c622368a6041c42131a12043007512e13016213042332152e73253b522137271444131417f10468e35018d2151ab36168236135921447274031420523321446624017220514b20212320420c2035cc31440335076271461f60430065435c23218535076521080b2050333501352130a021004a30359f3161583505223404e77503dc35021d35038d30244b7207ef2150b0e307bd3305be24060e3505ad2402e36057bb2250c3f236c02602db6036fd3602312035952053853500d42146ad3011f03316d96043656500b01041596036d06043a424070130354d3216632057782147772241803400821014dd30514b2034153301d22057ef2145893604281000b050404926267210425422532b34074620453c7045033034d12054e830212634006021344b7437b92100482034e7b0377b32120523569435101960481e2612e82050f93400b01006f023570f2044162034ea72442b2101ff61341535078d34017ff027a921055d6044583406502300c340334235011c21078d35047330249f70507d3013e220480a21448f2050a42107fc2037b32513742154c93517e22035002036353505b63013a82044af3510c3e434193240b33055993037b72141737046d13017fab5042e2047cf35079822360021336a20414e60457035056c36104a3403ba3404573302dd34062620368430376521254e2103b73057e32044286407e12036802023f36035853613d67047302230c31047833511953502902055cb33071f2040de6130a02146ed2211833400c3e011a8b0309522550020270522317934005a2042d3b500b071358a2355a520400c20577120333e30433c30472d6521fa3015b335074d6043726148033252e635008422122720336b3127f42036af21512434038436030075049f7140b0f3018c3031ed2035993057bb2046cd65243610263f10437f20234120468e3402a632568235129e30449c2102d370464420463e21255c3056686043302037063031956136ed2047fb2256fd3505d665035a2036c020444b10219521517930127332508a30123020553c3040553014ba2054361030b13017c422449935021d30221b35044530150633010f35060e3404f530417f6404f330241835144b6400b0e201ff3241fe3046843501f431217f10061c20372d6530f72065d6652
  | 6 => 0x335040c2601dd624237331334b4043a10527b370330205106a4043910521e1020daa4112c30621fb4002c2503612503b622114f60530ca1014b2053d66044ac32021310325f7353302211407252a2604246b043c77503c7e533eb1001416601ce2602392600c27642733603a6b6021d3311253311872031506030c126008d3014356052cd7252ad3030b47643042611d510444422103822136e2210df24041f22447e36020e33136d6032951032af260409653242350002b503132600b4734213715339b51308f433c131349b10041310539bb504101043ea350213e032f32311732032861033346610b06041a6310347a503592021102303552714091043662041946050feb5040510530e2053b23042f26101013063f2a401f01022602604546021ed1031be3601af26039b30314465021422508f7613085001d51000a072530e22111a250214226242304103b40202361343360049240012a511b1f324776054935002263303502031481001b11030de3602fd2243ae75411d6340e83263ac7541c0604486100381b4011d3304006031e210022862126d3042641021e33613eb10222221530f60419c270368b1018832049c6041096502e11034783203702214b122147131025b270056221339b503852600747652f2b5022d2044997400727611a11030772601b936020f20428c610007650368b500f22502d1f42222204103e1237e2032bf3103fd2323d52250d43400747153d2216479250248210090a40074660454605345b011ec21538975412536004fb503a1100302260194105308b4131d1003c71051f122133c3104371003e22213572043bd36049e5003a03600b020642210019e60537a30430162126475012e2032502030be10044e3202463041851031993603eb6050552600aa20515e260072b5117e10336a50026d3601083603c96052cb2243ae65343560627b3600a03262a62212a426122810404aa0116c2702e074026d35038e36006aa402b3102156602297261347a403bb6041c32312131042be2133ae10439960408b3153ac1044896500b66051037400f226019b6213c22323f336003eb6014d6100da7602116133b560423160433871045cf4021b30537a360228f4334a26039c20638c6642a02602f2b404a83602a06034502212641003fd61514875038965301f6033122213002042fd203213f433457543a17043c7e432da3603a66131ed704115614122b500e2f031e260418510119536144275028e1052016241da60428422130ab044552211676042972231717043adf0438b10222b30310a62333b726389104400606154102368a6008975033476513e2701f01033c62101ed1044b865001bb503084034b626038410519736138620349a27136d6642c4b5034b2161481034192022632214b87514b676437710527123113f10230cb3025e2310653601c62050033604101001fa3202802063273030503051a46144b671437e60523b20207026006e25036a1051edf4328a370183360245f042063501d51034292210d43502641054a750022426028022130a7600612211236141417144853500cb22030726018cb400aa22107261348cb601783612ebb5012910320b2034b810008f60405b2023aff402c362425810149f2043456531243600e2100308e533cc35014136123d2061221043c960446a2032b72602383102063600143502e034026f221207a31103a13492b5033b62533966530a3043c7f3034810515f3712d14024246503346641adb4035d2033451040f52062a2205341215228f032342210d43603233501942032906042077602a92601b110201936033810542222103e70444b36045c7501ed50023ba60228f2321e75036ab5007027022f1050d5a201031041b1a150ff1054991002281052716623aa360327664239203185100103f023d036000b30534c221171303213f531146042c535021e1052d22603376043a66161a110222422132262541e220194a0314271334b210459a0340265042ca4049934023922130a3603327052a220445d1003d91004792031c6204079203072a500533600af30316722522840434722012210246822110910004c3602d1e521d620317020401b7043d72214213600613503126623633603612602262131633602ad34042ca301711004597250581004a620510d21022850500b36007725018510231810528a3504502602252020492030c710426a2611edf2344c3401f510300a6211573103016251f310533a2211406213942052dd2060e2e043ad7501b1a123942042e33604a82212366621f01050ff10331a60423a36013234018630235a20312d710092f033081050bb3600b11042a22061d5e120fd34009a350495b4038d22108fa0409d27046d35043d3601b14002286510fc6041cd27243ab500c760243020324a2032f910540b2611dc1020a610437f1002762211aa2600c23501162214263501ed1002f42054927043356100973602f21050303301e32233afe303ac7202df6651d51054b2b5002961010375024eb502a831403c3602d8100021100110232207b5133230323c6231f05050b92211cb1011c91052076621052211083313913501e820241075311023610230608e36010d21541b715122a40136b502281004097524463502772602dd2033ce370413b5048d604012f04449206264e411ac2712d61052cf635054b402ce66548d2032cc66406e2702ca63520a3400dab0343f26033760630ab032172603491002d321528e7540c7100090b102d11052de60423ba51185e1013f1031f63610c2b403d52611b0221308e1319536024a66014f221376b602c06641b11052362312f62601c62061f0e121edb501ae1051be3503fab602c410549e70423ba302052210c43313b921020736021c350493b502512602c12362284032cb6253ea3404aa3400cc2141a110522ab5019b2210e72252c860244b2210943022a86653457500cc2150673601221032134030973610cbb50106b5030810008c61404f10436022104a10421e10031a60603a2061f42214613600fc6054a336041b6041d23031c366243f604338a2007b6054a162444736015010043a70404237028e65322326020c22128b66418510548e26029610530a3032876642d1e322b5e303a460503e7023f73601091023bfb6029560417e10529510527f50047710009a3604a32212d1b304387240ff1040636142ca60428e1043952614252102892060291042861051f04020a67101ed4034703402793201822053ae7521a96623ff3043ac753213e130b326022f7540ad36001f10527166537135018c22027f1051753202292031ff10006336118222105a2210b020522776517620403360322d2210fb30328860507327021e75404f102368a5027922126465404a1022636211fa2700aa2044526043a035039c2704853604541001f0f2043836037f70525c66508f20429e2601c1b403fe22130aa6100aa60493e2115822104220237c30345ce40002102207763368a4024d62523e22105936139271533e71405f306392b602cc660072b403fa70438e350136a200dd22115410506020402e6133c77301856501ede533ec22125523206020504d260156a013ee705478a501027050b1103090b5004cb4023c66406371514810514410549e1052c860508c6150686234b8e0323666313f10519c2043c774003436103736037a3503896500df22102e3614931041252611242610161003ce221195b504aa3703d470548227022865201d62434860446510021e6530223313662020f52051dd2030c275024360240c2211a42321bd36022f10403d2143aff3041b26012a1031291050a33032e070203d2154b02210b020410e2602b0350400a0206ab503ba3103fd2613ce203381a5021e10414450503d21019935020c6253bf70500f3611031001ec216027604106a202076653a13042131011e72161c97544b666023122101536128e6500132603823500982213f260220771438036015e2503612400352101c476549e10316c20533b7243ae75018a3401c176520b2210f87102332212276603347632aa2023b070546510414236045c1000a83401b930300a22133e3612886062282211466624931033363401ff105201226183221140221109105459a6030a75045d1042693031f065419022145c10413f6511b15000f42211031051fb2263c73503e06030ad3501f92211312021b175444426020a2600da30323bb411ae7542861001d73603fd6141f02140392601ed10519733136a10022527032c3030a83501a961240620239270539326114f6040652214ad2143a161227235004f10338d725228e4304a1034ad2151d56540803601a17544873601b93503d6a60087605236260323360213e4349a2353012210bb26124236013e20437822149a2363ab3602f96040c2b5015f2214b66122052704a233101d6254056024651021c36640021004b2b3048237135a3133d462435b36038b1001c910439d31044c3601b966409626024360524735018575439336030db6030a35036871532330336570642cb3029510042f605148b0217e75435722134510001f1043c26141553400f42601b16532d150040b6231bc2262b83401633120ff10008e2613913042e0b023567050bd21446a260122a014976040d2b401a96641ede4301f1004202602d66041f420427f10009721233230515a2212f42604091031ce2211b11040a83600bd2320d5b4034c25044460323ca411ae1041582600c23600242602ed2601a165330ca402af22134771507a221012b500921051b860300210441b71416b20321a3502d1b5008910542a6342b5e4016e2600df2503972031bd22106aa202e335004ae2148e22141260445920319666527fb503186042c36053e66244b661319566517f2041a11041822304a8203148740136b402e0b403312210fd27044526013f6502eab4027b3504323613f73033eb10519823649e1040c26621856533132213576054233613f86041941020e26033c7b4049310218066216c20417e653459604438b4023bb403297041f836048bb5014875400ab5014131418722618510449975049d3604282701d83032f2a2022f75022875045d60313f7540c122132c7040a866234c2601bf3603c710217e104073204478a4049ef4315c26030630519d2214183703fab020d12030a6b503ea3601ab62344b204366203499b402ad32002c2031e53503af650493f230732210ba20619561530534048361225336027ff042f13601cd2211a522129260508fb510726123d471423bb3041f2250b660442a735106b3030b2214b6b5112975441f2260fc2033d720330d7052b0360264e030613600402210f123121622138b6034b8e0417561309a3400232701156061d23600a4230141351391360109f0316d3034a62061c536002623104d2033ae1034651032e23050d2b02140a602e030241b7354ae2701546522fb70545d1020ba2054446044212040c234001a22111432434c6032b55003f627039bb601541001d31002706150dab4015610507266204c34035f6041486531466640952210112612892704596213c7103142663486303207b5000d27216c22113f6521501011097540533502352214642704372211f52313bb6141bb6043cc36104c35025d6043dc3311481041616022dd2211452154b62612e23603bb3603673602e07063891031f0a1413f1042c530310cb5027626037710012965308c7153fe20511a204096221308e034a922100710510d2163c92022d52602db31026475233d6242226043cf30333960414060405a3602703203771021622213463400132043ae10106e2044b81052b63053ac1021c975022d2063ea3301f36500a03301291043a36141d5f022222063bfb023be2703866040132213ec2061a560524aa0336a1041202040d276547e20346f26023bb6149ef534b6a6115f27012210520f360423360308a4022a615090b30493f4349910540d2602983264931002973053703710c27614101030746041850003776034832611a936024736014b26037a370246b603ce205368b400d57102b63601036540b47653a1f033bb7134091024803101ae7501813600fe62530535010f23611e6043bd330235360255230348104015b4121310010910434510341f6241472044891050c82602287540cc216386624422604228a210ff1024841010143603963611f07502006250c27602c922133810448d2040f810547b10106133003026045f2600c92042c41003ac650092100322b50048260228f0427db401683603486032ef30309275421a3600da6654b66624761013a371521126045a2211f061445f2213743610ba2210d26642077614073600e21051ad2200153603053603ff330345f302693050b466015475006336009265049e100381a1032a3603d66030c266537d2101687050c066545c1050fc2211d930323a35011db300c0b503d5623109e014a77051ffb503d261439262425430500a6043c71040e06040747630c71050e2e031496260727650cc21309e3031f07530b066136d2213393600c12054492053a1a1246a2213a1b0414336031810449d2211fff032b73300a866523b6023f62034b6a500a26622573603481001973500b110549621023bb5019fb4009b63500270440e32044210535d2212a12060bd6154a62043c7f430a61051c06051cd27030810442026137820508f6650342601d5753254360338b5039722022e3164452043ae102356226308b503ac10310460322d2052467040a96043ad1000d5a503847102f91041941002a12213a17504183044452210921043942062d1100424105338a400602062022601d2370151360228e0436e20638662546d360136b103a230313f10043a70219f1002df6234616611c17641963304976051946030c27401a23101ba2603572053302702a92214282060746610df2601083502093051c1a4143221311735007266401f6050332034383403181032b460521422049e4032222321202053fb27241010519420522b3602872600ce22142822119e6064a43601b93401b17524934030637144091054702702d610420f2214383502ea3601b1e401033403d131040210508c23203d21630810320a2210f52040796032d110444636001822141b23131a7163e0260365302194a0500d3154a710008910027e3601a17524662212852212052063ac1003f4a300c03603c7100060203228e033312051e33052d660230736133d6254b43032ae3601ff70445ce031aa6042c4104170206122b3049210049d35030e27025d20212a2314b87520a23602f91004b67650ff6052ea62304f10549ee233f620404a60404a1052431001d830631e7343992601ba2502af60305b60545d6041b1a13150e04058603432212493e530492503f62213193601b1a140632324a520202726036e2051857522c36040e2f043afe403c7f232b5100449204497314334a503df2210636154b8f033807052f63614592214997543c7b500c82501b110033bb503c32420742604957653126032912702d110206370539bb0312db4002e22518036020760406aa101487301441000291052961041d83704ad2160257123193050156643181000592601b1f2030b2042951040b4b402a87142d236101f10248233533bb403c322117e65008f76028e1031eb360499e12270b5049a23701b1050d2a513be2053cb32028610438d1003ade041ac3063f737042a33021fb5001210516d7053992610e52212dd2044b66612a8361123232264a013af1053ae1052ea72438030333a6043ad1053ac1053ab1011683033be2210216033bd22127f1022dd2053e1a3024510030cb5029260309e10004fb3037f7030876023a1105246702144f030021053c73404b810200d27028a3603eb60342cb501547511d57500b7360132271079606381a2032930449c66538226131810221360545cf030192213a12120392212de2252641042bd3614956641783504a71024a522643a10025cb501b336043910042cb4032b221334b301f010013f7533ab34049e1023af5053891053ad5052951022b5b403ac5054991043d2232368a3027061349a2343e710044c30318d36049310530810113f72328e1003222214921051a57153a150513fe011bd35019d2604482033ab35021171211b3204853400121000ab2213e82031d0206194a0444275429e36143226011460511db6023326025d60546221042e30423d20516160537e20410b26141310016d30610a26110b36023d204170205217a30308f132236043bc36024630238d60437e2210ad340374360483260092b0231b360228f242773613c920422810246166435122144c35012965011560423f60304926040510021e10325f6340ef271499e1345c6541b1f301633132ac20328027049b3032131054513603af10046510510975249ee431ada401b820319d27034510527236127d1002d110341075445d10522a61329b21406360418a3701be3044792041766043c7403493e2346b6141973603f060409122102160521c371074a3113821021c36040975425c3601762034332102e123132a2612513613a1e1349e60542ca602457050c760403e3022e160448cb401517052d72210613400aa2062d1f322cd3034421043d32600da7640e12602961001202061f01043ade031ed1024546032266142281033122603e1b6029a624
  | 7 => 0x2710600035002b660028b4002e40101f62301d102025a10030f54030f50019b60010f03021a03028506027a61028e5102df53030f4201626001db5000a764000a6002ef2000960502a66102ee3101ff4300a26000a10000070401e623021e2103222101ef4301076002610602c60301df2301d260030653026a6001b103032e0402df20014725028661023a2000b40003010402371002ee41011626033a40016a60010b40010f4202410601010400366001f10001a10400f60500aa60003a61022f5302050402e75401da60030e5300c76002ee50025400022106028e4101070302b40202ee32028e61016a0302ef43005605028f5000e404031f20005221028f3102ce4102110600ee20019104012f3001af40010360014204022404028f64020f4202a40301560500876302ef5402d75400b40400270300ca4002ef3000f105022506027610008a3102ef42006761021704005724006a50006a4102df4300ef32028f2000e103005a2102040300070302be52031e3001ff23010b6002e65301c221013e02020f4001ef5302c76501776001f10601fb5001aa6001df43004764028e4200666001e102006a2002266102df5402cf5402b76502ae5301d10602e104017b50020f30006b5102160402166100b50501c102031405022b5001d40202a765028e52008b6102ee5300861002972602d65301770401ca2102622101ab5001f506033b40031f1001d621028a6000e10101e502033b5002850003175001b10601d50602d10400962102876500be5402bf5302a650028e40026e2102c66400ee54000761028e43028f5401a106023b2002ee40025b3001f66100170402de5302b66402040002af5400036002ee2102c10502776502ca6001d661002b60030405006b60031f5002f100003b40031f3001a404025e3000f60400be0402240301e72502b105028f65023b5000a62102a662006b4000a66001910602ee10029625028f5302ce64014a2101a506025e20026765023b4001f26002a105029106000b60022f3002a660010102020402028664026f52016100012e3001da5001710601610602810500c10402ef5102476500ca01022e23020e42033a6002766101620300e10000130502a22101fa60027a2001f40300b40502ce4001510201e403033762022762028e6401622102be3202710501d403014106033f51020e52016506000b5002ae0302176501da21021621032b5002a500026662010a5000f10400661002ae43013f02006a3000136002e40500e102025e4002610503276102ab5000b10400c102032a21012105020e43021206020f5400a10501fe53024664028e3200f621022f24017360023a6001ee63021605030e3000371001de53022f40026e62032f0400ef2101ab4002410500b60201be4001110202a60401f765022665001b60031e2002d405006b2002ef1001e72600e400021b42027a60027a50032b5101d765009105020f5302166401ff3001250502160602210200410001c726017b6002cb50016e0400ef3002110501da4000ee51030752013500033503021203009603003a4003340400a103011502028f62000750018e02010106029100020f50019b4000b10001b76501ae5102010500ee1000962602262501df5201bf5401f66201a76500810401e625030f5200e50301d66402e40003362300610401f105005105022e4300910001c62101e106028406004603004a6001d105030e20019762019e5003336001c10600f102029b60023610012f2000ef31019a60004105011703019f2501b66400e10501af54020e3200c103020b30031504033e5402ee20026a2100c701008b4000510001776501b10503040001676200e40201a66203040302e752027760033b6003050200510300cb5101eb50013100008a5002c50001fe4301a10502de3001be6400e50500ee4001ee43018e0500210502b500018400008a6001de23027a5101eb4001966500462101476200ef10008b5100010500cb50000f0301e72302ef5200636100cf4101910200a10403050400e65001110000960400a603017662010b03016661002704030f20003361032b6000ce21019e6502d65002c762014a6000af43021a2101710501610202ca21006b61030e5202b763008b50010e4100ee30030e4301860201172600ee50028b50016604030e4200ef2000a60401466500472402e50102a764012f1001075002e40300ef53003b6102aa2102972401db40018f02003b3002de5002e50200460500cb6101410200be02008a20001f0401662100922102e750015603031404028763033f4200076003310401030300c10601310500e401028e50028f51010765006b3000f221025f2002ef4100810301ab6002d403010f5403226000cb30020e5002d400028e3000510400b50400ee3102e50402df40013400009a21016605014621022b3000b50002ef50032102010a60028f63008f3101f73001fa5201110600ce51023a4002c40401035001c10000fa21004104008b20022760029b5002676400ee41033f4002ee52030404032a60027b5003310300af5302ee43017a50001b0502d50400f726026b60023a3000210002810001a100026724026e0300a10602ee4201066401860500c66100e75401aa5000ca60028a40024760028f3002170502c62102050000ee3200ef4301010500560601fb3001d10002bf52030f32028502020f20006a61030103001760018f0402840402de4300910202276402a25003260301fa51028503012f4000170301476000a506028f61025a4001d22101c606022e30010e64006a5102af53015606003b2000ef54008b60021763020b50031e5400cb4000cf3100ef4200960601e50000f100021b3101410002ce5400f625022b40022e40019f03028f52028f6001fb4000a66100be0300e65300f106003610023a5000ae0302850500bf0402be53008f4101775001eb60018f0500e104026402025f5000a22100810602e40402a260021a0400ca3100710601de0301f764021a0500610602ae54005102016a2101e72402ce03004e03030e5400ce4201d76200ee5300f60301f724028e63028e5402ee3000972500422102f703015221028e5301240500ab6000410602ef32028f4000850602aa6002d40402e103033102007506026b50031e10032604033b3000310602a60301b76300ca50010a4002a10000a403029b4000010000ee2100c765020502015a2102ca4001a76402de40020404021221022f23006b4102d103020503026e52005621003b5000ca2002be30002102001106013f50026660027b3000010602e10102de10012650019764033f4102cf42020f5202c104019e0300ae23004604010a5102ca5001436002bf4302ee5402b10400ef51031e5000c601031e40020505028405028e3101fb6000150600a76200c66400e00001776102610000bf54022e24027a4002af2403010202a102012e50029105025e1000c10503262101c603032b5201850001b50001df5301b40401e624014b6002de54022100020e54028f43009726028104008b31020e5301476100be0500e40502cb60032a5002df5003376002b102019f50017100032502027b20034106012f5003140002df3003310602736000a66501735002a103008e51013e04013b50013f04008a6100b10501940501970301af51018e0302c221016b6000cb2000a10200a20501de52026a50010740013f0301f330026f2402610200876501c605028e60028102032106007765031105009625022a60027b60033e51006765027b40012e4000572600326001be54027710011b6002e102028e6500910602410401460503050301d660020100011f04021706020405004762033661012e10032506022f5403150502210501ae5402ef2101976001076200376102de20003a60021f4300ae43008b4102110401660300e50002a62101034002660400866403010502c100023b30014221013e50019e2500766002236001e100033e41020f43006664008a40005625020104008710033e61021703030f3000810500cb4101eb3002f10201de2103040202ee5100272600710501db6002c102001762014e03029703025f10006105005106013704006a4000076202df10030e40018f0302b103004665022623003b6003050500ca2102210301810000ca30022b6001d60300f724030e5001f102025f4001e10502110201350500410201df4200110000e75202a10401d104005604029104028a5000ef4001460402bf3201c604016660023f2002e503032f03025f30027b61017a60011705012400026603033100020e2002010202cb40033e43012e20028a3002810301510000bf05011704033a50003a50006260008e3102af43002625027a30010404001661023f5001e62601bf4302ae0400560301fa5001b10400ef52010b5002ef3100bf03000665002106021204030f4002e10502272402d50301f103032660001102028f3202120501e103025b5001af24003a2001a10200010201d10300cb01008a3002be20006a6002e402034760001705030f5303376502f70501a703030e10026104019b50033f54028b30015604028f41029500019f5400aa0502e505018e0402d10501910502662100ca51028e62031f40023b6002aa5000e50102110000cb21001a6000671000e403025e5003276502ef4000e50203175402840000ef50006b50020e3001f66002c106008a41010e5400c261017102027b51020e4002bf4200c360010100019100014a0402d50502210402b106013405028504032e0300ef41028b6003366402110301460302af2302ab60030f10031f54008a5102b40302a10600e50400c76303310502910200ca41021a0600aa21014105022f4300ca61003a3002010300cb60017703002b50008b3000cb31028f4200f60603075402b50601936002a40403266202810602726102ef5303210000bf02033e6402f704021603030e32030f4300b60400a60500ee52004a2102f706010f4001562100ee43020f3203210502a506031104013e0302840301f10400ee42026260004b6001e104
  | 8 => 0x404000e20000f32000103000101000e54000100000102000f21000400000f30000e51000e10000503000f31000105000402000505000e40000f10000650000e30000e50000f20000f53000401000e31000e41000754000e32000f43000f54000f42000653000104000e53000e21000f51000000000405000500000752000f40000f52000501000403000502000f50000f41000504000e52000e43000e42
  | _ => 0
def Z_U (s : ℕ) := bar 56 (Sgen 56 9 xs_U PT_U) NN_U (idxGen NN_U HT_U) id pool_U s
theorem z_U_0 : span (Z_U 0) 0 0 = true := rfl
theorem z_U_1 : span (Z_U 1) 0 0 = true := rfl
theorem z_U_2 : span (Z_U 2) 0 0 = true := rfl
theorem h_U_3_0 : span (Z_U 3) 12 0 = true := by decide +kernel
theorem h_U_3_12 : span (Z_U 3) 5 12 = true := by decide +kernel
theorem z_U_3 : span (Z_U 3) 17 0 = true := (@span_join (Z_U 3) 12 0 5 h_U_3_0 h_U_3_12)
theorem h_U_4_0 : span (Z_U 4) 12 0 = true := by decide +kernel
theorem h_U_4_12 : span (Z_U 4) 12 12 = true := by decide +kernel
theorem h_U_4_24 : span (Z_U 4) 12 24 = true := by decide +kernel
theorem h_U_4_36 : span (Z_U 4) 12 36 = true := by decide +kernel
theorem h_U_4_48 : span (Z_U 4) 12 48 = true := by decide +kernel
theorem h_U_4_60 : span (Z_U 4) 12 60 = true := by decide +kernel
theorem h_U_4_72 : span (Z_U 4) 12 72 = true := by decide +kernel
theorem h_U_4_84 : span (Z_U 4) 5 84 = true := by decide +kernel
theorem z_U_4 : span (Z_U 4) 89 0 = true := (@span_join (Z_U 4) 84 0 5 (@span_join (Z_U 4) 72 0 12 (@span_join (Z_U 4) 60 0 12 (@span_join (Z_U 4) 48 0 12 (@span_join (Z_U 4) 36 0 12 (@span_join (Z_U 4) 24 0 12 (@span_join (Z_U 4) 12 0 12 h_U_4_0 h_U_4_12) h_U_4_24) h_U_4_36) h_U_4_48) h_U_4_60) h_U_4_72) h_U_4_84)
theorem h_U_5_0 : span (Z_U 5) 12 0 = true := by decide +kernel
theorem h_U_5_12 : span (Z_U 5) 12 12 = true := by decide +kernel
theorem h_U_5_24 : span (Z_U 5) 12 24 = true := by decide +kernel
theorem h_U_5_36 : span (Z_U 5) 12 36 = true := by decide +kernel
theorem h_U_5_48 : span (Z_U 5) 12 48 = true := by decide +kernel
theorem h_U_5_60 : span (Z_U 5) 12 60 = true := by decide +kernel
theorem h_U_5_72 : span (Z_U 5) 12 72 = true := by decide +kernel
theorem h_U_5_84 : span (Z_U 5) 12 84 = true := by decide +kernel
theorem h_U_5_96 : span (Z_U 5) 12 96 = true := by decide +kernel
theorem h_U_5_108 : span (Z_U 5) 12 108 = true := by decide +kernel
theorem h_U_5_120 : span (Z_U 5) 12 120 = true := by decide +kernel
theorem h_U_5_132 : span (Z_U 5) 12 132 = true := by decide +kernel
theorem h_U_5_144 : span (Z_U 5) 12 144 = true := by decide +kernel
theorem h_U_5_156 : span (Z_U 5) 12 156 = true := by decide +kernel
theorem h_U_5_168 : span (Z_U 5) 12 168 = true := by decide +kernel
theorem h_U_5_180 : span (Z_U 5) 12 180 = true := by decide +kernel
theorem h_U_5_192 : span (Z_U 5) 12 192 = true := by decide +kernel
theorem h_U_5_204 : span (Z_U 5) 12 204 = true := by decide +kernel
theorem h_U_5_216 : span (Z_U 5) 12 216 = true := by decide +kernel
theorem h_U_5_228 : span (Z_U 5) 12 228 = true := by decide +kernel
theorem h_U_5_240 : span (Z_U 5) 12 240 = true := by decide +kernel
theorem h_U_5_252 : span (Z_U 5) 12 252 = true := by decide +kernel
theorem h_U_5_264 : span (Z_U 5) 12 264 = true := by decide +kernel
theorem h_U_5_276 : span (Z_U 5) 12 276 = true := by decide +kernel
theorem h_U_5_288 : span (Z_U 5) 12 288 = true := by decide +kernel
theorem h_U_5_300 : span (Z_U 5) 12 300 = true := by decide +kernel
theorem h_U_5_312 : span (Z_U 5) 12 312 = true := by decide +kernel
theorem h_U_5_324 : span (Z_U 5) 12 324 = true := by decide +kernel
theorem h_U_5_336 : span (Z_U 5) 12 336 = true := by decide +kernel
theorem h_U_5_348 : span (Z_U 5) 12 348 = true := by decide +kernel
theorem h_U_5_360 : span (Z_U 5) 12 360 = true := by decide +kernel
theorem h_U_5_372 : span (Z_U 5) 12 372 = true := by decide +kernel
theorem h_U_5_384 : span (Z_U 5) 12 384 = true := by decide +kernel
theorem h_U_5_396 : span (Z_U 5) 12 396 = true := by decide +kernel
theorem h_U_5_408 : span (Z_U 5) 12 408 = true := by decide +kernel
theorem h_U_5_420 : span (Z_U 5) 12 420 = true := by decide +kernel
theorem h_U_5_432 : span (Z_U 5) 12 432 = true := by decide +kernel
theorem h_U_5_444 : span (Z_U 5) 12 444 = true := by decide +kernel
theorem h_U_5_456 : span (Z_U 5) 12 456 = true := by decide +kernel
theorem h_U_5_468 : span (Z_U 5) 12 468 = true := by decide +kernel
theorem h_U_5_480 : span (Z_U 5) 12 480 = true := by decide +kernel
theorem h_U_5_492 : span (Z_U 5) 12 492 = true := by decide +kernel
theorem h_U_5_504 : span (Z_U 5) 12 504 = true := by decide +kernel
theorem h_U_5_516 : span (Z_U 5) 12 516 = true := by decide +kernel
theorem h_U_5_528 : span (Z_U 5) 12 528 = true := by decide +kernel
theorem h_U_5_540 : span (Z_U 5) 12 540 = true := by decide +kernel
theorem h_U_5_552 : span (Z_U 5) 12 552 = true := by decide +kernel
theorem h_U_5_564 : span (Z_U 5) 12 564 = true := by decide +kernel
theorem h_U_5_576 : span (Z_U 5) 6 576 = true := by decide +kernel
theorem z_U_5 : span (Z_U 5) 582 0 = true := (@span_join (Z_U 5) 576 0 6 (@span_join (Z_U 5) 564 0 12 (@span_join (Z_U 5) 552 0 12 (@span_join (Z_U 5) 540 0 12 (@span_join (Z_U 5) 528 0 12 (@span_join (Z_U 5) 516 0 12 (@span_join (Z_U 5) 504 0 12 (@span_join (Z_U 5) 492 0 12 (@span_join (Z_U 5) 480 0 12 (@span_join (Z_U 5) 468 0 12 (@span_join (Z_U 5) 456 0 12 (@span_join (Z_U 5) 444 0 12 (@span_join (Z_U 5) 432 0 12 (@span_join (Z_U 5) 420 0 12 (@span_join (Z_U 5) 408 0 12 (@span_join (Z_U 5) 396 0 12 (@span_join (Z_U 5) 384 0 12 (@span_join (Z_U 5) 372 0 12 (@span_join (Z_U 5) 360 0 12 (@span_join (Z_U 5) 348 0 12 (@span_join (Z_U 5) 336 0 12 (@span_join (Z_U 5) 324 0 12 (@span_join (Z_U 5) 312 0 12 (@span_join (Z_U 5) 300 0 12 (@span_join (Z_U 5) 288 0 12 (@span_join (Z_U 5) 276 0 12 (@span_join (Z_U 5) 264 0 12 (@span_join (Z_U 5) 252 0 12 (@span_join (Z_U 5) 240 0 12 (@span_join (Z_U 5) 228 0 12 (@span_join (Z_U 5) 216 0 12 (@span_join (Z_U 5) 204 0 12 (@span_join (Z_U 5) 192 0 12 (@span_join (Z_U 5) 180 0 12 (@span_join (Z_U 5) 168 0 12 (@span_join (Z_U 5) 156 0 12 (@span_join (Z_U 5) 144 0 12 (@span_join (Z_U 5) 132 0 12 (@span_join (Z_U 5) 120 0 12 (@span_join (Z_U 5) 108 0 12 (@span_join (Z_U 5) 96 0 12 (@span_join (Z_U 5) 84 0 12 (@span_join (Z_U 5) 72 0 12 (@span_join (Z_U 5) 60 0 12 (@span_join (Z_U 5) 48 0 12 (@span_join (Z_U 5) 36 0 12 (@span_join (Z_U 5) 24 0 12 (@span_join (Z_U 5) 12 0 12 h_U_5_0 h_U_5_12) h_U_5_24) h_U_5_36) h_U_5_48) h_U_5_60) h_U_5_72) h_U_5_84) h_U_5_96) h_U_5_108) h_U_5_120) h_U_5_132) h_U_5_144) h_U_5_156) h_U_5_168) h_U_5_180) h_U_5_192) h_U_5_204) h_U_5_216) h_U_5_228) h_U_5_240) h_U_5_252) h_U_5_264) h_U_5_276) h_U_5_288) h_U_5_300) h_U_5_312) h_U_5_324) h_U_5_336) h_U_5_348) h_U_5_360) h_U_5_372) h_U_5_384) h_U_5_396) h_U_5_408) h_U_5_420) h_U_5_432) h_U_5_444) h_U_5_456) h_U_5_468) h_U_5_480) h_U_5_492) h_U_5_504) h_U_5_516) h_U_5_528) h_U_5_540) h_U_5_552) h_U_5_564) h_U_5_576)
theorem h_U_6_0 : span (Z_U 6) 12 0 = true := by decide +kernel
theorem h_U_6_12 : span (Z_U 6) 12 12 = true := by decide +kernel
theorem h_U_6_24 : span (Z_U 6) 12 24 = true := by decide +kernel
theorem h_U_6_36 : span (Z_U 6) 12 36 = true := by decide +kernel
theorem h_U_6_48 : span (Z_U 6) 12 48 = true := by decide +kernel
theorem h_U_6_60 : span (Z_U 6) 12 60 = true := by decide +kernel
theorem h_U_6_72 : span (Z_U 6) 12 72 = true := by decide +kernel
theorem h_U_6_84 : span (Z_U 6) 12 84 = true := by decide +kernel
theorem h_U_6_96 : span (Z_U 6) 12 96 = true := by decide +kernel
theorem h_U_6_108 : span (Z_U 6) 12 108 = true := by decide +kernel
theorem h_U_6_120 : span (Z_U 6) 12 120 = true := by decide +kernel
theorem h_U_6_132 : span (Z_U 6) 12 132 = true := by decide +kernel
theorem h_U_6_144 : span (Z_U 6) 12 144 = true := by decide +kernel
theorem h_U_6_156 : span (Z_U 6) 12 156 = true := by decide +kernel
theorem h_U_6_168 : span (Z_U 6) 12 168 = true := by decide +kernel
theorem h_U_6_180 : span (Z_U 6) 12 180 = true := by decide +kernel
theorem h_U_6_192 : span (Z_U 6) 12 192 = true := by decide +kernel
theorem h_U_6_204 : span (Z_U 6) 12 204 = true := by decide +kernel
theorem h_U_6_216 : span (Z_U 6) 12 216 = true := by decide +kernel
theorem h_U_6_228 : span (Z_U 6) 12 228 = true := by decide +kernel
theorem h_U_6_240 : span (Z_U 6) 12 240 = true := by decide +kernel
theorem h_U_6_252 : span (Z_U 6) 12 252 = true := by decide +kernel
theorem h_U_6_264 : span (Z_U 6) 12 264 = true := by decide +kernel
theorem h_U_6_276 : span (Z_U 6) 12 276 = true := by decide +kernel
theorem h_U_6_288 : span (Z_U 6) 12 288 = true := by decide +kernel
theorem h_U_6_300 : span (Z_U 6) 12 300 = true := by decide +kernel
theorem h_U_6_312 : span (Z_U 6) 12 312 = true := by decide +kernel
theorem h_U_6_324 : span (Z_U 6) 12 324 = true := by decide +kernel
theorem h_U_6_336 : span (Z_U 6) 12 336 = true := by decide +kernel
theorem h_U_6_348 : span (Z_U 6) 12 348 = true := by decide +kernel
theorem h_U_6_360 : span (Z_U 6) 12 360 = true := by decide +kernel
theorem h_U_6_372 : span (Z_U 6) 12 372 = true := by decide +kernel
theorem h_U_6_384 : span (Z_U 6) 12 384 = true := by decide +kernel
theorem h_U_6_396 : span (Z_U 6) 12 396 = true := by decide +kernel
theorem h_U_6_408 : span (Z_U 6) 12 408 = true := by decide +kernel
theorem h_U_6_420 : span (Z_U 6) 12 420 = true := by decide +kernel
theorem h_U_6_432 : span (Z_U 6) 12 432 = true := by decide +kernel
theorem h_U_6_444 : span (Z_U 6) 12 444 = true := by decide +kernel
theorem h_U_6_456 : span (Z_U 6) 12 456 = true := by decide +kernel
theorem h_U_6_468 : span (Z_U 6) 12 468 = true := by decide +kernel
theorem h_U_6_480 : span (Z_U 6) 12 480 = true := by decide +kernel
theorem h_U_6_492 : span (Z_U 6) 12 492 = true := by decide +kernel
theorem h_U_6_504 : span (Z_U 6) 12 504 = true := by decide +kernel
theorem h_U_6_516 : span (Z_U 6) 12 516 = true := by decide +kernel
theorem h_U_6_528 : span (Z_U 6) 12 528 = true := by decide +kernel
theorem h_U_6_540 : span (Z_U 6) 12 540 = true := by decide +kernel
theorem h_U_6_552 : span (Z_U 6) 12 552 = true := by decide +kernel
theorem h_U_6_564 : span (Z_U 6) 12 564 = true := by decide +kernel
theorem h_U_6_576 : span (Z_U 6) 12 576 = true := by decide +kernel
theorem h_U_6_588 : span (Z_U 6) 12 588 = true := by decide +kernel
theorem h_U_6_600 : span (Z_U 6) 12 600 = true := by decide +kernel
theorem h_U_6_612 : span (Z_U 6) 12 612 = true := by decide +kernel
theorem h_U_6_624 : span (Z_U 6) 12 624 = true := by decide +kernel
theorem h_U_6_636 : span (Z_U 6) 12 636 = true := by decide +kernel
theorem h_U_6_648 : span (Z_U 6) 12 648 = true := by decide +kernel
theorem h_U_6_660 : span (Z_U 6) 12 660 = true := by decide +kernel
theorem h_U_6_672 : span (Z_U 6) 12 672 = true := by decide +kernel
theorem h_U_6_684 : span (Z_U 6) 12 684 = true := by decide +kernel
theorem h_U_6_696 : span (Z_U 6) 12 696 = true := by decide +kernel
theorem h_U_6_708 : span (Z_U 6) 12 708 = true := by decide +kernel
theorem h_U_6_720 : span (Z_U 6) 12 720 = true := by decide +kernel
theorem h_U_6_732 : span (Z_U 6) 12 732 = true := by decide +kernel
theorem h_U_6_744 : span (Z_U 6) 12 744 = true := by decide +kernel
theorem h_U_6_756 : span (Z_U 6) 12 756 = true := by decide +kernel
theorem h_U_6_768 : span (Z_U 6) 12 768 = true := by decide +kernel
theorem h_U_6_780 : span (Z_U 6) 12 780 = true := by decide +kernel
theorem h_U_6_792 : span (Z_U 6) 12 792 = true := by decide +kernel
theorem h_U_6_804 : span (Z_U 6) 12 804 = true := by decide +kernel
theorem h_U_6_816 : span (Z_U 6) 12 816 = true := by decide +kernel
theorem h_U_6_828 : span (Z_U 6) 12 828 = true := by decide +kernel
theorem h_U_6_840 : span (Z_U 6) 12 840 = true := by decide +kernel
theorem h_U_6_852 : span (Z_U 6) 12 852 = true := by decide +kernel
theorem h_U_6_864 : span (Z_U 6) 12 864 = true := by decide +kernel
theorem h_U_6_876 : span (Z_U 6) 12 876 = true := by decide +kernel
theorem h_U_6_888 : span (Z_U 6) 12 888 = true := by decide +kernel
theorem h_U_6_900 : span (Z_U 6) 12 900 = true := by decide +kernel
theorem h_U_6_912 : span (Z_U 6) 12 912 = true := by decide +kernel
theorem h_U_6_924 : span (Z_U 6) 12 924 = true := by decide +kernel
theorem h_U_6_936 : span (Z_U 6) 12 936 = true := by decide +kernel
theorem h_U_6_948 : span (Z_U 6) 12 948 = true := by decide +kernel
theorem h_U_6_960 : span (Z_U 6) 12 960 = true := by decide +kernel
theorem h_U_6_972 : span (Z_U 6) 12 972 = true := by decide +kernel
theorem h_U_6_984 : span (Z_U 6) 12 984 = true := by decide +kernel
theorem h_U_6_996 : span (Z_U 6) 12 996 = true := by decide +kernel
theorem h_U_6_1008 : span (Z_U 6) 12 1008 = true := by decide +kernel
theorem h_U_6_1020 : span (Z_U 6) 12 1020 = true := by decide +kernel
theorem h_U_6_1032 : span (Z_U 6) 12 1032 = true := by decide +kernel
theorem h_U_6_1044 : span (Z_U 6) 12 1044 = true := by decide +kernel
theorem h_U_6_1056 : span (Z_U 6) 12 1056 = true := by decide +kernel
theorem h_U_6_1068 : span (Z_U 6) 12 1068 = true := by decide +kernel
theorem h_U_6_1080 : span (Z_U 6) 12 1080 = true := by decide +kernel
theorem h_U_6_1092 : span (Z_U 6) 12 1092 = true := by decide +kernel
theorem h_U_6_1104 : span (Z_U 6) 12 1104 = true := by decide +kernel
theorem h_U_6_1116 : span (Z_U 6) 12 1116 = true := by decide +kernel
theorem h_U_6_1128 : span (Z_U 6) 12 1128 = true := by decide +kernel
theorem h_U_6_1140 : span (Z_U 6) 12 1140 = true := by decide +kernel
theorem h_U_6_1152 : span (Z_U 6) 12 1152 = true := by decide +kernel
theorem h_U_6_1164 : span (Z_U 6) 12 1164 = true := by decide +kernel
theorem h_U_6_1176 : span (Z_U 6) 12 1176 = true := by decide +kernel
theorem h_U_6_1188 : span (Z_U 6) 12 1188 = true := by decide +kernel
theorem h_U_6_1200 : span (Z_U 6) 12 1200 = true := by decide +kernel
theorem h_U_6_1212 : span (Z_U 6) 12 1212 = true := by decide +kernel
theorem h_U_6_1224 : span (Z_U 6) 12 1224 = true := by decide +kernel
theorem h_U_6_1236 : span (Z_U 6) 12 1236 = true := by decide +kernel
theorem h_U_6_1248 : span (Z_U 6) 12 1248 = true := by decide +kernel
theorem h_U_6_1260 : span (Z_U 6) 12 1260 = true := by decide +kernel
theorem h_U_6_1272 : span (Z_U 6) 12 1272 = true := by decide +kernel
theorem h_U_6_1284 : span (Z_U 6) 12 1284 = true := by decide +kernel
theorem h_U_6_1296 : span (Z_U 6) 12 1296 = true := by decide +kernel
theorem h_U_6_1308 : span (Z_U 6) 12 1308 = true := by decide +kernel
theorem h_U_6_1320 : span (Z_U 6) 12 1320 = true := by decide +kernel
theorem h_U_6_1332 : span (Z_U 6) 12 1332 = true := by decide +kernel
theorem h_U_6_1344 : span (Z_U 6) 12 1344 = true := by decide +kernel
theorem h_U_6_1356 : span (Z_U 6) 12 1356 = true := by decide +kernel
theorem h_U_6_1368 : span (Z_U 6) 12 1368 = true := by decide +kernel
theorem h_U_6_1380 : span (Z_U 6) 12 1380 = true := by decide +kernel
theorem h_U_6_1392 : span (Z_U 6) 12 1392 = true := by decide +kernel
theorem h_U_6_1404 : span (Z_U 6) 12 1404 = true := by decide +kernel
theorem h_U_6_1416 : span (Z_U 6) 12 1416 = true := by decide +kernel
theorem h_U_6_1428 : span (Z_U 6) 12 1428 = true := by decide +kernel
theorem h_U_6_1440 : span (Z_U 6) 12 1440 = true := by decide +kernel
theorem h_U_6_1452 : span (Z_U 6) 12 1452 = true := by decide +kernel
theorem h_U_6_1464 : span (Z_U 6) 12 1464 = true := by decide +kernel
theorem h_U_6_1476 : span (Z_U 6) 12 1476 = true := by decide +kernel
theorem h_U_6_1488 : span (Z_U 6) 12 1488 = true := by decide +kernel
theorem h_U_6_1500 : span (Z_U 6) 12 1500 = true := by decide +kernel
theorem h_U_6_1512 : span (Z_U 6) 12 1512 = true := by decide +kernel
theorem h_U_6_1524 : span (Z_U 6) 12 1524 = true := by decide +kernel
theorem h_U_6_1536 : span (Z_U 6) 12 1536 = true := by decide +kernel
theorem h_U_6_1548 : span (Z_U 6) 12 1548 = true := by decide +kernel
theorem h_U_6_1560 : span (Z_U 6) 12 1560 = true := by decide +kernel
theorem h_U_6_1572 : span (Z_U 6) 12 1572 = true := by decide +kernel
theorem h_U_6_1584 : span (Z_U 6) 12 1584 = true := by decide +kernel
theorem h_U_6_1596 : span (Z_U 6) 12 1596 = true := by decide +kernel
theorem h_U_6_1608 : span (Z_U 6) 12 1608 = true := by decide +kernel
theorem h_U_6_1620 : span (Z_U 6) 12 1620 = true := by decide +kernel
theorem h_U_6_1632 : span (Z_U 6) 12 1632 = true := by decide +kernel
theorem h_U_6_1644 : span (Z_U 6) 12 1644 = true := by decide +kernel
theorem h_U_6_1656 : span (Z_U 6) 12 1656 = true := by decide +kernel
theorem h_U_6_1668 : span (Z_U 6) 12 1668 = true := by decide +kernel
theorem h_U_6_1680 : span (Z_U 6) 12 1680 = true := by decide +kernel
theorem h_U_6_1692 : span (Z_U 6) 12 1692 = true := by decide +kernel
theorem h_U_6_1704 : span (Z_U 6) 12 1704 = true := by decide +kernel
theorem h_U_6_1716 : span (Z_U 6) 12 1716 = true := by decide +kernel
theorem h_U_6_1728 : span (Z_U 6) 12 1728 = true := by decide +kernel
theorem h_U_6_1740 : span (Z_U 6) 12 1740 = true := by decide +kernel
theorem h_U_6_1752 : span (Z_U 6) 12 1752 = true := by decide +kernel
theorem h_U_6_1764 : span (Z_U 6) 12 1764 = true := by decide +kernel
theorem h_U_6_1776 : span (Z_U 6) 12 1776 = true := by decide +kernel
theorem h_U_6_1788 : span (Z_U 6) 12 1788 = true := by decide +kernel
theorem h_U_6_1800 : span (Z_U 6) 12 1800 = true := by decide +kernel
theorem h_U_6_1812 : span (Z_U 6) 12 1812 = true := by decide +kernel
theorem h_U_6_1824 : span (Z_U 6) 12 1824 = true := by decide +kernel
theorem h_U_6_1836 : span (Z_U 6) 12 1836 = true := by decide +kernel
theorem h_U_6_1848 : span (Z_U 6) 12 1848 = true := by decide +kernel
theorem h_U_6_1860 : span (Z_U 6) 12 1860 = true := by decide +kernel
theorem h_U_6_1872 : span (Z_U 6) 12 1872 = true := by decide +kernel
theorem h_U_6_1884 : span (Z_U 6) 12 1884 = true := by decide +kernel
theorem h_U_6_1896 : span (Z_U 6) 12 1896 = true := by decide +kernel
theorem h_U_6_1908 : span (Z_U 6) 12 1908 = true := by decide +kernel
theorem h_U_6_1920 : span (Z_U 6) 12 1920 = true := by decide +kernel
theorem h_U_6_1932 : span (Z_U 6) 12 1932 = true := by decide +kernel
theorem h_U_6_1944 : span (Z_U 6) 12 1944 = true := by decide +kernel
theorem h_U_6_1956 : span (Z_U 6) 12 1956 = true := by decide +kernel
theorem h_U_6_1968 : span (Z_U 6) 12 1968 = true := by decide +kernel
theorem h_U_6_1980 : span (Z_U 6) 12 1980 = true := by decide +kernel
theorem h_U_6_1992 : span (Z_U 6) 12 1992 = true := by decide +kernel
theorem h_U_6_2004 : span (Z_U 6) 12 2004 = true := by decide +kernel
theorem h_U_6_2016 : span (Z_U 6) 12 2016 = true := by decide +kernel
theorem h_U_6_2028 : span (Z_U 6) 12 2028 = true := by decide +kernel
theorem h_U_6_2040 : span (Z_U 6) 12 2040 = true := by decide +kernel
theorem h_U_6_2052 : span (Z_U 6) 12 2052 = true := by decide +kernel
theorem h_U_6_2064 : span (Z_U 6) 12 2064 = true := by decide +kernel
theorem h_U_6_2076 : span (Z_U 6) 7 2076 = true := by decide +kernel
theorem z_U_6 : span (Z_U 6) 2083 0 = true := (@span_join (Z_U 6) 2076 0 7 (@span_join (Z_U 6) 2064 0 12 (@span_join (Z_U 6) 2052 0 12 (@span_join (Z_U 6) 2040 0 12 (@span_join (Z_U 6) 2028 0 12 (@span_join (Z_U 6) 2016 0 12 (@span_join (Z_U 6) 2004 0 12 (@span_join (Z_U 6) 1992 0 12 (@span_join (Z_U 6) 1980 0 12 (@span_join (Z_U 6) 1968 0 12 (@span_join (Z_U 6) 1956 0 12 (@span_join (Z_U 6) 1944 0 12 (@span_join (Z_U 6) 1932 0 12 (@span_join (Z_U 6) 1920 0 12 (@span_join (Z_U 6) 1908 0 12 (@span_join (Z_U 6) 1896 0 12 (@span_join (Z_U 6) 1884 0 12 (@span_join (Z_U 6) 1872 0 12 (@span_join (Z_U 6) 1860 0 12 (@span_join (Z_U 6) 1848 0 12 (@span_join (Z_U 6) 1836 0 12 (@span_join (Z_U 6) 1824 0 12 (@span_join (Z_U 6) 1812 0 12 (@span_join (Z_U 6) 1800 0 12 (@span_join (Z_U 6) 1788 0 12 (@span_join (Z_U 6) 1776 0 12 (@span_join (Z_U 6) 1764 0 12 (@span_join (Z_U 6) 1752 0 12 (@span_join (Z_U 6) 1740 0 12 (@span_join (Z_U 6) 1728 0 12 (@span_join (Z_U 6) 1716 0 12 (@span_join (Z_U 6) 1704 0 12 (@span_join (Z_U 6) 1692 0 12 (@span_join (Z_U 6) 1680 0 12 (@span_join (Z_U 6) 1668 0 12 (@span_join (Z_U 6) 1656 0 12 (@span_join (Z_U 6) 1644 0 12 (@span_join (Z_U 6) 1632 0 12 (@span_join (Z_U 6) 1620 0 12 (@span_join (Z_U 6) 1608 0 12 (@span_join (Z_U 6) 1596 0 12 (@span_join (Z_U 6) 1584 0 12 (@span_join (Z_U 6) 1572 0 12 (@span_join (Z_U 6) 1560 0 12 (@span_join (Z_U 6) 1548 0 12 (@span_join (Z_U 6) 1536 0 12 (@span_join (Z_U 6) 1524 0 12 (@span_join (Z_U 6) 1512 0 12 (@span_join (Z_U 6) 1500 0 12 (@span_join (Z_U 6) 1488 0 12 (@span_join (Z_U 6) 1476 0 12 (@span_join (Z_U 6) 1464 0 12 (@span_join (Z_U 6) 1452 0 12 (@span_join (Z_U 6) 1440 0 12 (@span_join (Z_U 6) 1428 0 12 (@span_join (Z_U 6) 1416 0 12 (@span_join (Z_U 6) 1404 0 12 (@span_join (Z_U 6) 1392 0 12 (@span_join (Z_U 6) 1380 0 12 (@span_join (Z_U 6) 1368 0 12 (@span_join (Z_U 6) 1356 0 12 (@span_join (Z_U 6) 1344 0 12 (@span_join (Z_U 6) 1332 0 12 (@span_join (Z_U 6) 1320 0 12 (@span_join (Z_U 6) 1308 0 12 (@span_join (Z_U 6) 1296 0 12 (@span_join (Z_U 6) 1284 0 12 (@span_join (Z_U 6) 1272 0 12 (@span_join (Z_U 6) 1260 0 12 (@span_join (Z_U 6) 1248 0 12 (@span_join (Z_U 6) 1236 0 12 (@span_join (Z_U 6) 1224 0 12 (@span_join (Z_U 6) 1212 0 12 (@span_join (Z_U 6) 1200 0 12 (@span_join (Z_U 6) 1188 0 12 (@span_join (Z_U 6) 1176 0 12 (@span_join (Z_U 6) 1164 0 12 (@span_join (Z_U 6) 1152 0 12 (@span_join (Z_U 6) 1140 0 12 (@span_join (Z_U 6) 1128 0 12 (@span_join (Z_U 6) 1116 0 12 (@span_join (Z_U 6) 1104 0 12 (@span_join (Z_U 6) 1092 0 12 (@span_join (Z_U 6) 1080 0 12 (@span_join (Z_U 6) 1068 0 12 (@span_join (Z_U 6) 1056 0 12 (@span_join (Z_U 6) 1044 0 12 (@span_join (Z_U 6) 1032 0 12 (@span_join (Z_U 6) 1020 0 12 (@span_join (Z_U 6) 1008 0 12 (@span_join (Z_U 6) 996 0 12 (@span_join (Z_U 6) 984 0 12 (@span_join (Z_U 6) 972 0 12 (@span_join (Z_U 6) 960 0 12 (@span_join (Z_U 6) 948 0 12 (@span_join (Z_U 6) 936 0 12 (@span_join (Z_U 6) 924 0 12 (@span_join (Z_U 6) 912 0 12 (@span_join (Z_U 6) 900 0 12 (@span_join (Z_U 6) 888 0 12 (@span_join (Z_U 6) 876 0 12 (@span_join (Z_U 6) 864 0 12 (@span_join (Z_U 6) 852 0 12 (@span_join (Z_U 6) 840 0 12 (@span_join (Z_U 6) 828 0 12 (@span_join (Z_U 6) 816 0 12 (@span_join (Z_U 6) 804 0 12 (@span_join (Z_U 6) 792 0 12 (@span_join (Z_U 6) 780 0 12 (@span_join (Z_U 6) 768 0 12 (@span_join (Z_U 6) 756 0 12 (@span_join (Z_U 6) 744 0 12 (@span_join (Z_U 6) 732 0 12 (@span_join (Z_U 6) 720 0 12 (@span_join (Z_U 6) 708 0 12 (@span_join (Z_U 6) 696 0 12 (@span_join (Z_U 6) 684 0 12 (@span_join (Z_U 6) 672 0 12 (@span_join (Z_U 6) 660 0 12 (@span_join (Z_U 6) 648 0 12 (@span_join (Z_U 6) 636 0 12 (@span_join (Z_U 6) 624 0 12 (@span_join (Z_U 6) 612 0 12 (@span_join (Z_U 6) 600 0 12 (@span_join (Z_U 6) 588 0 12 (@span_join (Z_U 6) 576 0 12 (@span_join (Z_U 6) 564 0 12 (@span_join (Z_U 6) 552 0 12 (@span_join (Z_U 6) 540 0 12 (@span_join (Z_U 6) 528 0 12 (@span_join (Z_U 6) 516 0 12 (@span_join (Z_U 6) 504 0 12 (@span_join (Z_U 6) 492 0 12 (@span_join (Z_U 6) 480 0 12 (@span_join (Z_U 6) 468 0 12 (@span_join (Z_U 6) 456 0 12 (@span_join (Z_U 6) 444 0 12 (@span_join (Z_U 6) 432 0 12 (@span_join (Z_U 6) 420 0 12 (@span_join (Z_U 6) 408 0 12 (@span_join (Z_U 6) 396 0 12 (@span_join (Z_U 6) 384 0 12 (@span_join (Z_U 6) 372 0 12 (@span_join (Z_U 6) 360 0 12 (@span_join (Z_U 6) 348 0 12 (@span_join (Z_U 6) 336 0 12 (@span_join (Z_U 6) 324 0 12 (@span_join (Z_U 6) 312 0 12 (@span_join (Z_U 6) 300 0 12 (@span_join (Z_U 6) 288 0 12 (@span_join (Z_U 6) 276 0 12 (@span_join (Z_U 6) 264 0 12 (@span_join (Z_U 6) 252 0 12 (@span_join (Z_U 6) 240 0 12 (@span_join (Z_U 6) 228 0 12 (@span_join (Z_U 6) 216 0 12 (@span_join (Z_U 6) 204 0 12 (@span_join (Z_U 6) 192 0 12 (@span_join (Z_U 6) 180 0 12 (@span_join (Z_U 6) 168 0 12 (@span_join (Z_U 6) 156 0 12 (@span_join (Z_U 6) 144 0 12 (@span_join (Z_U 6) 132 0 12 (@span_join (Z_U 6) 120 0 12 (@span_join (Z_U 6) 108 0 12 (@span_join (Z_U 6) 96 0 12 (@span_join (Z_U 6) 84 0 12 (@span_join (Z_U 6) 72 0 12 (@span_join (Z_U 6) 60 0 12 (@span_join (Z_U 6) 48 0 12 (@span_join (Z_U 6) 36 0 12 (@span_join (Z_U 6) 24 0 12 (@span_join (Z_U 6) 12 0 12 h_U_6_0 h_U_6_12) h_U_6_24) h_U_6_36) h_U_6_48) h_U_6_60) h_U_6_72) h_U_6_84) h_U_6_96) h_U_6_108) h_U_6_120) h_U_6_132) h_U_6_144) h_U_6_156) h_U_6_168) h_U_6_180) h_U_6_192) h_U_6_204) h_U_6_216) h_U_6_228) h_U_6_240) h_U_6_252) h_U_6_264) h_U_6_276) h_U_6_288) h_U_6_300) h_U_6_312) h_U_6_324) h_U_6_336) h_U_6_348) h_U_6_360) h_U_6_372) h_U_6_384) h_U_6_396) h_U_6_408) h_U_6_420) h_U_6_432) h_U_6_444) h_U_6_456) h_U_6_468) h_U_6_480) h_U_6_492) h_U_6_504) h_U_6_516) h_U_6_528) h_U_6_540) h_U_6_552) h_U_6_564) h_U_6_576) h_U_6_588) h_U_6_600) h_U_6_612) h_U_6_624) h_U_6_636) h_U_6_648) h_U_6_660) h_U_6_672) h_U_6_684) h_U_6_696) h_U_6_708) h_U_6_720) h_U_6_732) h_U_6_744) h_U_6_756) h_U_6_768) h_U_6_780) h_U_6_792) h_U_6_804) h_U_6_816) h_U_6_828) h_U_6_840) h_U_6_852) h_U_6_864) h_U_6_876) h_U_6_888) h_U_6_900) h_U_6_912) h_U_6_924) h_U_6_936) h_U_6_948) h_U_6_960) h_U_6_972) h_U_6_984) h_U_6_996) h_U_6_1008) h_U_6_1020) h_U_6_1032) h_U_6_1044) h_U_6_1056) h_U_6_1068) h_U_6_1080) h_U_6_1092) h_U_6_1104) h_U_6_1116) h_U_6_1128) h_U_6_1140) h_U_6_1152) h_U_6_1164) h_U_6_1176) h_U_6_1188) h_U_6_1200) h_U_6_1212) h_U_6_1224) h_U_6_1236) h_U_6_1248) h_U_6_1260) h_U_6_1272) h_U_6_1284) h_U_6_1296) h_U_6_1308) h_U_6_1320) h_U_6_1332) h_U_6_1344) h_U_6_1356) h_U_6_1368) h_U_6_1380) h_U_6_1392) h_U_6_1404) h_U_6_1416) h_U_6_1428) h_U_6_1440) h_U_6_1452) h_U_6_1464) h_U_6_1476) h_U_6_1488) h_U_6_1500) h_U_6_1512) h_U_6_1524) h_U_6_1536) h_U_6_1548) h_U_6_1560) h_U_6_1572) h_U_6_1584) h_U_6_1596) h_U_6_1608) h_U_6_1620) h_U_6_1632) h_U_6_1644) h_U_6_1656) h_U_6_1668) h_U_6_1680) h_U_6_1692) h_U_6_1704) h_U_6_1716) h_U_6_1728) h_U_6_1740) h_U_6_1752) h_U_6_1764) h_U_6_1776) h_U_6_1788) h_U_6_1800) h_U_6_1812) h_U_6_1824) h_U_6_1836) h_U_6_1848) h_U_6_1860) h_U_6_1872) h_U_6_1884) h_U_6_1896) h_U_6_1908) h_U_6_1920) h_U_6_1932) h_U_6_1944) h_U_6_1956) h_U_6_1968) h_U_6_1980) h_U_6_1992) h_U_6_2004) h_U_6_2016) h_U_6_2028) h_U_6_2040) h_U_6_2052) h_U_6_2064) h_U_6_2076)
theorem h_U_7_0 : span (Z_U 7) 12 0 = true := by decide +kernel
theorem h_U_7_12 : span (Z_U 7) 12 12 = true := by decide +kernel
theorem h_U_7_24 : span (Z_U 7) 12 24 = true := by decide +kernel
theorem h_U_7_36 : span (Z_U 7) 12 36 = true := by decide +kernel
theorem h_U_7_48 : span (Z_U 7) 12 48 = true := by decide +kernel
theorem h_U_7_60 : span (Z_U 7) 12 60 = true := by decide +kernel
theorem h_U_7_72 : span (Z_U 7) 12 72 = true := by decide +kernel
theorem h_U_7_84 : span (Z_U 7) 12 84 = true := by decide +kernel
theorem h_U_7_96 : span (Z_U 7) 12 96 = true := by decide +kernel
theorem h_U_7_108 : span (Z_U 7) 12 108 = true := by decide +kernel
theorem h_U_7_120 : span (Z_U 7) 12 120 = true := by decide +kernel
theorem h_U_7_132 : span (Z_U 7) 12 132 = true := by decide +kernel
theorem h_U_7_144 : span (Z_U 7) 12 144 = true := by decide +kernel
theorem h_U_7_156 : span (Z_U 7) 12 156 = true := by decide +kernel
theorem h_U_7_168 : span (Z_U 7) 12 168 = true := by decide +kernel
theorem h_U_7_180 : span (Z_U 7) 12 180 = true := by decide +kernel
theorem h_U_7_192 : span (Z_U 7) 12 192 = true := by decide +kernel
theorem h_U_7_204 : span (Z_U 7) 12 204 = true := by decide +kernel
theorem h_U_7_216 : span (Z_U 7) 12 216 = true := by decide +kernel
theorem h_U_7_228 : span (Z_U 7) 12 228 = true := by decide +kernel
theorem h_U_7_240 : span (Z_U 7) 12 240 = true := by decide +kernel
theorem h_U_7_252 : span (Z_U 7) 12 252 = true := by decide +kernel
theorem h_U_7_264 : span (Z_U 7) 12 264 = true := by decide +kernel
theorem h_U_7_276 : span (Z_U 7) 12 276 = true := by decide +kernel
theorem h_U_7_288 : span (Z_U 7) 12 288 = true := by decide +kernel
theorem h_U_7_300 : span (Z_U 7) 12 300 = true := by decide +kernel
theorem h_U_7_312 : span (Z_U 7) 12 312 = true := by decide +kernel
theorem h_U_7_324 : span (Z_U 7) 12 324 = true := by decide +kernel
theorem h_U_7_336 : span (Z_U 7) 12 336 = true := by decide +kernel
theorem h_U_7_348 : span (Z_U 7) 12 348 = true := by decide +kernel
theorem h_U_7_360 : span (Z_U 7) 12 360 = true := by decide +kernel
theorem h_U_7_372 : span (Z_U 7) 12 372 = true := by decide +kernel
theorem h_U_7_384 : span (Z_U 7) 12 384 = true := by decide +kernel
theorem h_U_7_396 : span (Z_U 7) 12 396 = true := by decide +kernel
theorem h_U_7_408 : span (Z_U 7) 12 408 = true := by decide +kernel
theorem h_U_7_420 : span (Z_U 7) 12 420 = true := by decide +kernel
theorem h_U_7_432 : span (Z_U 7) 12 432 = true := by decide +kernel
theorem h_U_7_444 : span (Z_U 7) 12 444 = true := by decide +kernel
theorem h_U_7_456 : span (Z_U 7) 12 456 = true := by decide +kernel
theorem h_U_7_468 : span (Z_U 7) 12 468 = true := by decide +kernel
theorem h_U_7_480 : span (Z_U 7) 12 480 = true := by decide +kernel
theorem h_U_7_492 : span (Z_U 7) 12 492 = true := by decide +kernel
theorem h_U_7_504 : span (Z_U 7) 12 504 = true := by decide +kernel
theorem h_U_7_516 : span (Z_U 7) 12 516 = true := by decide +kernel
theorem h_U_7_528 : span (Z_U 7) 12 528 = true := by decide +kernel
theorem h_U_7_540 : span (Z_U 7) 12 540 = true := by decide +kernel
theorem h_U_7_552 : span (Z_U 7) 12 552 = true := by decide +kernel
theorem h_U_7_564 : span (Z_U 7) 12 564 = true := by decide +kernel
theorem h_U_7_576 : span (Z_U 7) 12 576 = true := by decide +kernel
theorem h_U_7_588 : span (Z_U 7) 12 588 = true := by decide +kernel
theorem h_U_7_600 : span (Z_U 7) 12 600 = true := by decide +kernel
theorem h_U_7_612 : span (Z_U 7) 12 612 = true := by decide +kernel
theorem h_U_7_624 : span (Z_U 7) 12 624 = true := by decide +kernel
theorem h_U_7_636 : span (Z_U 7) 12 636 = true := by decide +kernel
theorem h_U_7_648 : span (Z_U 7) 12 648 = true := by decide +kernel
theorem h_U_7_660 : span (Z_U 7) 12 660 = true := by decide +kernel
theorem h_U_7_672 : span (Z_U 7) 12 672 = true := by decide +kernel
theorem h_U_7_684 : span (Z_U 7) 12 684 = true := by decide +kernel
theorem h_U_7_696 : span (Z_U 7) 12 696 = true := by decide +kernel
theorem h_U_7_708 : span (Z_U 7) 12 708 = true := by decide +kernel
theorem h_U_7_720 : span (Z_U 7) 12 720 = true := by decide +kernel
theorem h_U_7_732 : span (Z_U 7) 12 732 = true := by decide +kernel
theorem h_U_7_744 : span (Z_U 7) 12 744 = true := by decide +kernel
theorem h_U_7_756 : span (Z_U 7) 12 756 = true := by decide +kernel
theorem h_U_7_768 : span (Z_U 7) 12 768 = true := by decide +kernel
theorem h_U_7_780 : span (Z_U 7) 12 780 = true := by decide +kernel
theorem h_U_7_792 : span (Z_U 7) 12 792 = true := by decide +kernel
theorem h_U_7_804 : span (Z_U 7) 12 804 = true := by decide +kernel
theorem h_U_7_816 : span (Z_U 7) 12 816 = true := by decide +kernel
theorem h_U_7_828 : span (Z_U 7) 12 828 = true := by decide +kernel
theorem h_U_7_840 : span (Z_U 7) 12 840 = true := by decide +kernel
theorem h_U_7_852 : span (Z_U 7) 12 852 = true := by decide +kernel
theorem h_U_7_864 : span (Z_U 7) 12 864 = true := by decide +kernel
theorem h_U_7_876 : span (Z_U 7) 12 876 = true := by decide +kernel
theorem h_U_7_888 : span (Z_U 7) 12 888 = true := by decide +kernel
theorem h_U_7_900 : span (Z_U 7) 12 900 = true := by decide +kernel
theorem h_U_7_912 : span (Z_U 7) 12 912 = true := by decide +kernel
theorem h_U_7_924 : span (Z_U 7) 12 924 = true := by decide +kernel
theorem h_U_7_936 : span (Z_U 7) 12 936 = true := by decide +kernel
theorem h_U_7_948 : span (Z_U 7) 12 948 = true := by decide +kernel
theorem h_U_7_960 : span (Z_U 7) 12 960 = true := by decide +kernel
theorem h_U_7_972 : span (Z_U 7) 12 972 = true := by decide +kernel
theorem h_U_7_984 : span (Z_U 7) 12 984 = true := by decide +kernel
theorem h_U_7_996 : span (Z_U 7) 12 996 = true := by decide +kernel
theorem h_U_7_1008 : span (Z_U 7) 12 1008 = true := by decide +kernel
theorem h_U_7_1020 : span (Z_U 7) 12 1020 = true := by decide +kernel
theorem h_U_7_1032 : span (Z_U 7) 12 1032 = true := by decide +kernel
theorem h_U_7_1044 : span (Z_U 7) 12 1044 = true := by decide +kernel
theorem h_U_7_1056 : span (Z_U 7) 12 1056 = true := by decide +kernel
theorem h_U_7_1068 : span (Z_U 7) 12 1068 = true := by decide +kernel
theorem h_U_7_1080 : span (Z_U 7) 12 1080 = true := by decide +kernel
theorem h_U_7_1092 : span (Z_U 7) 12 1092 = true := by decide +kernel
theorem h_U_7_1104 : span (Z_U 7) 12 1104 = true := by decide +kernel
theorem h_U_7_1116 : span (Z_U 7) 12 1116 = true := by decide +kernel
theorem h_U_7_1128 : span (Z_U 7) 12 1128 = true := by decide +kernel
theorem h_U_7_1140 : span (Z_U 7) 12 1140 = true := by decide +kernel
theorem h_U_7_1152 : span (Z_U 7) 12 1152 = true := by decide +kernel
theorem h_U_7_1164 : span (Z_U 7) 12 1164 = true := by decide +kernel
theorem h_U_7_1176 : span (Z_U 7) 12 1176 = true := by decide +kernel
theorem h_U_7_1188 : span (Z_U 7) 12 1188 = true := by decide +kernel
theorem h_U_7_1200 : span (Z_U 7) 10 1200 = true := by decide +kernel
theorem z_U_7 : span (Z_U 7) 1210 0 = true := (@span_join (Z_U 7) 1200 0 10 (@span_join (Z_U 7) 1188 0 12 (@span_join (Z_U 7) 1176 0 12 (@span_join (Z_U 7) 1164 0 12 (@span_join (Z_U 7) 1152 0 12 (@span_join (Z_U 7) 1140 0 12 (@span_join (Z_U 7) 1128 0 12 (@span_join (Z_U 7) 1116 0 12 (@span_join (Z_U 7) 1104 0 12 (@span_join (Z_U 7) 1092 0 12 (@span_join (Z_U 7) 1080 0 12 (@span_join (Z_U 7) 1068 0 12 (@span_join (Z_U 7) 1056 0 12 (@span_join (Z_U 7) 1044 0 12 (@span_join (Z_U 7) 1032 0 12 (@span_join (Z_U 7) 1020 0 12 (@span_join (Z_U 7) 1008 0 12 (@span_join (Z_U 7) 996 0 12 (@span_join (Z_U 7) 984 0 12 (@span_join (Z_U 7) 972 0 12 (@span_join (Z_U 7) 960 0 12 (@span_join (Z_U 7) 948 0 12 (@span_join (Z_U 7) 936 0 12 (@span_join (Z_U 7) 924 0 12 (@span_join (Z_U 7) 912 0 12 (@span_join (Z_U 7) 900 0 12 (@span_join (Z_U 7) 888 0 12 (@span_join (Z_U 7) 876 0 12 (@span_join (Z_U 7) 864 0 12 (@span_join (Z_U 7) 852 0 12 (@span_join (Z_U 7) 840 0 12 (@span_join (Z_U 7) 828 0 12 (@span_join (Z_U 7) 816 0 12 (@span_join (Z_U 7) 804 0 12 (@span_join (Z_U 7) 792 0 12 (@span_join (Z_U 7) 780 0 12 (@span_join (Z_U 7) 768 0 12 (@span_join (Z_U 7) 756 0 12 (@span_join (Z_U 7) 744 0 12 (@span_join (Z_U 7) 732 0 12 (@span_join (Z_U 7) 720 0 12 (@span_join (Z_U 7) 708 0 12 (@span_join (Z_U 7) 696 0 12 (@span_join (Z_U 7) 684 0 12 (@span_join (Z_U 7) 672 0 12 (@span_join (Z_U 7) 660 0 12 (@span_join (Z_U 7) 648 0 12 (@span_join (Z_U 7) 636 0 12 (@span_join (Z_U 7) 624 0 12 (@span_join (Z_U 7) 612 0 12 (@span_join (Z_U 7) 600 0 12 (@span_join (Z_U 7) 588 0 12 (@span_join (Z_U 7) 576 0 12 (@span_join (Z_U 7) 564 0 12 (@span_join (Z_U 7) 552 0 12 (@span_join (Z_U 7) 540 0 12 (@span_join (Z_U 7) 528 0 12 (@span_join (Z_U 7) 516 0 12 (@span_join (Z_U 7) 504 0 12 (@span_join (Z_U 7) 492 0 12 (@span_join (Z_U 7) 480 0 12 (@span_join (Z_U 7) 468 0 12 (@span_join (Z_U 7) 456 0 12 (@span_join (Z_U 7) 444 0 12 (@span_join (Z_U 7) 432 0 12 (@span_join (Z_U 7) 420 0 12 (@span_join (Z_U 7) 408 0 12 (@span_join (Z_U 7) 396 0 12 (@span_join (Z_U 7) 384 0 12 (@span_join (Z_U 7) 372 0 12 (@span_join (Z_U 7) 360 0 12 (@span_join (Z_U 7) 348 0 12 (@span_join (Z_U 7) 336 0 12 (@span_join (Z_U 7) 324 0 12 (@span_join (Z_U 7) 312 0 12 (@span_join (Z_U 7) 300 0 12 (@span_join (Z_U 7) 288 0 12 (@span_join (Z_U 7) 276 0 12 (@span_join (Z_U 7) 264 0 12 (@span_join (Z_U 7) 252 0 12 (@span_join (Z_U 7) 240 0 12 (@span_join (Z_U 7) 228 0 12 (@span_join (Z_U 7) 216 0 12 (@span_join (Z_U 7) 204 0 12 (@span_join (Z_U 7) 192 0 12 (@span_join (Z_U 7) 180 0 12 (@span_join (Z_U 7) 168 0 12 (@span_join (Z_U 7) 156 0 12 (@span_join (Z_U 7) 144 0 12 (@span_join (Z_U 7) 132 0 12 (@span_join (Z_U 7) 120 0 12 (@span_join (Z_U 7) 108 0 12 (@span_join (Z_U 7) 96 0 12 (@span_join (Z_U 7) 84 0 12 (@span_join (Z_U 7) 72 0 12 (@span_join (Z_U 7) 60 0 12 (@span_join (Z_U 7) 48 0 12 (@span_join (Z_U 7) 36 0 12 (@span_join (Z_U 7) 24 0 12 (@span_join (Z_U 7) 12 0 12 h_U_7_0 h_U_7_12) h_U_7_24) h_U_7_36) h_U_7_48) h_U_7_60) h_U_7_72) h_U_7_84) h_U_7_96) h_U_7_108) h_U_7_120) h_U_7_132) h_U_7_144) h_U_7_156) h_U_7_168) h_U_7_180) h_U_7_192) h_U_7_204) h_U_7_216) h_U_7_228) h_U_7_240) h_U_7_252) h_U_7_264) h_U_7_276) h_U_7_288) h_U_7_300) h_U_7_312) h_U_7_324) h_U_7_336) h_U_7_348) h_U_7_360) h_U_7_372) h_U_7_384) h_U_7_396) h_U_7_408) h_U_7_420) h_U_7_432) h_U_7_444) h_U_7_456) h_U_7_468) h_U_7_480) h_U_7_492) h_U_7_504) h_U_7_516) h_U_7_528) h_U_7_540) h_U_7_552) h_U_7_564) h_U_7_576) h_U_7_588) h_U_7_600) h_U_7_612) h_U_7_624) h_U_7_636) h_U_7_648) h_U_7_660) h_U_7_672) h_U_7_684) h_U_7_696) h_U_7_708) h_U_7_720) h_U_7_732) h_U_7_744) h_U_7_756) h_U_7_768) h_U_7_780) h_U_7_792) h_U_7_804) h_U_7_816) h_U_7_828) h_U_7_840) h_U_7_852) h_U_7_864) h_U_7_876) h_U_7_888) h_U_7_900) h_U_7_912) h_U_7_924) h_U_7_936) h_U_7_948) h_U_7_960) h_U_7_972) h_U_7_984) h_U_7_996) h_U_7_1008) h_U_7_1020) h_U_7_1032) h_U_7_1044) h_U_7_1056) h_U_7_1068) h_U_7_1080) h_U_7_1092) h_U_7_1104) h_U_7_1116) h_U_7_1128) h_U_7_1140) h_U_7_1152) h_U_7_1164) h_U_7_1176) h_U_7_1188) h_U_7_1200)
theorem h_U_8_0 : span (Z_U 8) 12 0 = true := by decide +kernel
theorem h_U_8_12 : span (Z_U 8) 12 12 = true := by decide +kernel
theorem h_U_8_24 : span (Z_U 8) 12 24 = true := by decide +kernel
theorem h_U_8_36 : span (Z_U 8) 12 36 = true := by decide +kernel
theorem h_U_8_48 : span (Z_U 8) 5 48 = true := by decide +kernel
theorem z_U_8 : span (Z_U 8) 53 0 = true := (@span_join (Z_U 8) 48 0 5 (@span_join (Z_U 8) 36 0 12 (@span_join (Z_U 8) 24 0 12 (@span_join (Z_U 8) 12 0 12 h_U_8_0 h_U_8_12) h_U_8_24) h_U_8_36) h_U_8_48)
theorem h_U_9_0 : span (Z_U 9) 1 0 = true := by decide +kernel
theorem z_U_9 : span (Z_U 9) 1 0 = true := h_U_9_0
theorem base_U : ∀ s : ℕ, HasCircuitSize 6 f_U s → 10 ≤ s := by
  refine prove_base 6 56 9 f_U rows_U xs_U pool_U NN_U HT_U PT_U
    ⟨pt 6 0, pt 6 6, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_U_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_9 i (Nat.zero_le i) hi
    )

end Leaf927

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩], 15⟩

end PEqualNP.Outside.V_meta_77736__k10

theorem PEqualNP.Outside.V_meta_77736__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689986580672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689986580672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_77736__k10.C, by simp [PEqualNP.Outside.V_meta_77736__k10.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_77736__k10.Leaf927.base_U⟩
