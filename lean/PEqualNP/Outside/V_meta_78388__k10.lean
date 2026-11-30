import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78388__k10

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
    let e := fld (PT s) 28 j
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

def f_U : BFn 6 := fun x : Fin 6 → Bool => (17215835175424944352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows_U : List ℕ := [1, 2, 3, 3, 4, 4, 9, 9, 9, 9, 10, 10, 10, 10, 12, 12, 17, 17, 17, 18, 18, 19, 19, 19, 20, 20, 24, 24, 28, 28, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 40, 40, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60, 5, 6, 7, 11, 5, 6, 11, 13, 25, 41, 11, 14, 26, 42, 13, 14, 21, 25, 49, 22, 26, 23, 27, 51, 21, 22, 25, 26, 29, 30, 37, 41, 49, 38, 42, 39, 43, 51, 37, 38, 41, 42, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def xs_U : List ℕ := [0x54d5e7579d1f7400039c0e703cd, 0xabaaf8abe2f1b80e03e00f83c0e, 0xcd3329cca722df30cc03300c030, 0xf23c52f14bff23c0f003c00ffc0, 0xffc084fffc4403ff0003fff0000, 0xffffff02108803fffffc0000000]
def pool_U : List ℕ := [0xb40c0583918c43, 0x8c2a0b83712036, 0x200a068420f840, 0xd0350d43717837]
def NN_U : ℕ → ℕ
  | 3 => 0xb
  | 4 => 0x5b
  | 5 => 0x27e
  | 6 => 0x711
  | 7 => 0x455
  | 8 => 0x34
  | 9 => 0x1
  | _ => 0
def HT_U : ℕ → ℕ
  | 3 => 0xe76c234ad8a7c277ce506886c6d3c28280d2eca47cf0de467b26e6964d687da42dcc006627a7de2520d1d4c6
  | 4 => 0xfce314d2fb228544f9010674f5f75fdff5a13b9df2514681efc6978fee099347ea24de1de6bc142be5865d12dfc31c40dfa1529acfa6082ccea11476c978a5d2c7ccd6a7c7c5eb04c3aad130c2b74b36bd9803bfb6735d8ab5dc3138b1da0171aac732fdaa19bf62a7719b56a6bdedeea5cfa8d0a3b80653a372cb23a14513a79ce542429a4b948b9856aa7c977c00a7974f8b0a9553d1519436c0ff9245bbae91ec7a2090fb584b873066a1855aaaaa8113e4a078395b9f762c040e749e4e6972b49abd70b9993f6f62a4c26d50cf4d6bbc8b64675ef6d466360dbc5c835f1f5bf6a0e7523d7d10523493a54faac3d64a6090b944ead57e442cbee142e3eab53fd8abbb3be860bf3975dc0537f0a9de3723201133655efa2fd780ef2e0656782c6463f22a07864528e0ee3b219496db20e04fad1fd0b37c1f0a1ac01eeb659e1e75e5ea1dc20e7d10e7458a103b4c630ebf16340dc521c30cf6853e0b5ced290a669d2e05c791cc0395a5fb
  | 5 => 0xfff784b0ff6358c4ff08668dfee4b0c8fddc6783fdd78117fdbc1913fc87e2f0fc7426cffc1ebad3fb0997ecfa667d26fa4ed7a8f9b27711f988c802f956b5eff88327e0f8029aa4f7bb91b5f7b156eef77725def6e1f158f6aa377cf6a21e87f5cb3f66f5b36007f59aff15f50844f6f4de26a1f4ab0e23f41f7ed4f40a5cbaf3b286bbf2e4bf68f22110bef1fc3218f1e6c681f1e15398f1acd0aaf17e3b6df160a062f10d335bf0c77849f0b4ce4af0ae7697f06d8f8cf040f5fef01e4dd3efd752e6ef96d2e3ef6eabc3ef52ce47ef1e2138ee9335bdee715af6ee1a1203ede41815edd5e5e3ed750142ed478d3eebc77defea8b5023e9e00e03e98430b1e960f77be9071696e8c2cfede893403fe87e393ce7ccb392e772f56fe719c6eee6f938a3e6bc142be5cf2463e525a32ee50140f2e4a54716e4a2e4fbe4903097e4767c97e405f5bfe4057485e3d6083fe34bf89ae2e0bdc9e2417353e209b74be1f04ab4e1d8064de1b3c54ee13b13e3e11d1e2be11242dee0c87e4ddfafc5cddf8da29adf76d8aadee7d653ded722e9de6fb938de33e094dda1efb6dd91888fdc3527a5dbc05e18dae96999da1e6b92d962e3d4d9473c25d927bab9d917b9fed87e4f5ed8500656d8220b0ed813b35ad806c915d7e32aded7c18de5d778063cd70ad815d6f313c4d6f25a72d67c038ad6413858d5e87dced5afbba7d59e0886d56866cfd4504a0dd30a7e32d2fcb8a0d153a038d11eca91cfe2ab07cfab7750cf6150edcf5702c5cefbf47ece9a574dce6b72d0ce2d8fd3ce266efccd347366cce29affcca56d3ecc8480fccc7bc74bcc4f391bcc4f0b46cc029747cbfdc00acbbaec04cb7d8e78cb5d9439cb3ee2fecb3c42cccb24c100cad4a849ca26ec38c978d8c1c97358c4c9188541c88583c1c81dc470c814056fc7ea171bc76391e3c70b893cc6f0b5a9c412fcdac410a22cc403b097c37f8af7c2400dc1c20a568cc1abf6dac156815ac0e82b62c055e8c1c03ce70fbf0cbe7fbea3bb34be18b5e6bdf55403bdca8c60bd9a2db8bd908ae5bd579e89bc884f9ebc40cba2bc2e1837bc1fc7cfbbfc46fcbbe8d3e9bb7f2963bb71fe62bb2080d2ba5bba28b988250db97a8dd9b91f85acb863e8bfb8211feab675c954b6341707b5c94fa9b5a74919b4a8cc5fb48cf315b34e29ebb2b15de7b2ad4f0db2a4ff75b1a9a465b1a4d2dab14bd2f5b076570cb0414ee5aff88a90afbe9ce1afafee83aeef5b74aed73ed4aeac4678ae9ad5bfae7646cbadf754a6ada86931ad9ef423ad279766acb681daaca95d02ac7a2a9faa86a8c6aa5b338daa33d51ca97ca9d7a958c48da8dd3ccfa8ab993aa8aac74ca8a48248a72e4f44a7152d0da6c25844a61fed8ba60a7402a5414910a52b6e50a4daeaada476fc56a3b16784a37f23dda37b4a3da3122904a3049f1ea218c465a00b4e269fea7f6e9fe8b6aa9fac61b29f05fd3a9eed203a9e1bfb6a9ddcd3ae9cffb5ae9c797fc29be5d4339bbeef8b9b79bfaa9ab331789a62144499d77fe399d46ba599ab90d1991001f598de50f798b104c697e7d59097e78d62973e304f96cbf744966c6961963e95189627ace395cf2739952c089b946bd92e933fdb1892b120239227ecf99157e9b890e4f1d2909f31159097f2cd9057348f901867538f2fd91e8e60247b8def6b568dc23c708dab72a28d923a3f8d1efb5d8bf232bc8bbd23818b27e65a8b166a008a9817718a69f3fb894a35bc89045dff88e2e07d88adf624879421db878e196386b7961e86a44121868179da8676c55c85d1c12985862aaf85243626846c3c3983dd32fc83a06ae9838211f58308e1f182d2e0f482aeb020828bace6824d1110823bbf8582125f848173a4c581683296813bb23680fe46e080e392ca807a5ca08077167980173c877f6a17027eee65ac7e7dcbec7e5d44fa7e4612107d36d9a97cfdf3b97cbb6d6f7ba6374e7af1f9e37ade789b7ac3a7167a5636dc7a4741dd793aa24b78b5cbe077ee760c7732ad7776f7e77276f6b2bc76d5b120757ff2a97527f0df74dc26b973f1af5173b4863a72c1fad271200b45710e0c4b70c245f9707152db706eeda4702331a570157c5f70106f146f9bd1b86f094fa26f0643f86eb5a1826e616eb46df47dae6d5a813c6d50cf4d6c59f0476b77a0d36b71e2d36ae980506ada5f0a6a916ffe6a32bd2c6a19bb7a69422c8068d9f0a6689e726d686cc16f679c146f6794af99678556e6675d396f66ce650666074d1865a512d864612d3b645f81c9642643b163e2cdb063da13c16333f0c162fbde6262cc3c5e625244c9619131105f9fe9f55efb58785e98cafd5e77e6005dfb757a5d9babd25d87cee65d39e31a5cd5f37a5cc2ecaf5c4c02ac5bf5f29a5b6502995b5b8f975aa658c659f6bc4559e6cf0f599f3954588dc74c579f25775698060556460696554789d35537d1c554f0b67254d755fa54bff6e754a2d733546e55cf53c9f524529752695282fee1525872ae520b024f517ef83d50c8bc6050bba75a50854cc5506cc21b506aee864f53c2b14ed3abb24e4ce1934e1375274de7db994d77cb284d051f824bbaa8664b34efe34a9541144a14461949a604df493302e648e4c64848673961477d8322477ce68447217a31467b89f64608c39745b77def458f93934559e8e74536084c450992af44994cb9449005e3441c7907430dd8f642d586c44291021e4270a02141f0c8a4410e9b0c40f0754a40ced6c640a9f8203fffc3533fb0e5f43f3c13c03eb55ff03e8c04043e7b0c773d87c4843b3d87813a7527ae3a021b6839fd32ac39c12da439a82bf239894528397d645e3953b1773908a8ff38bf2fca384a4c9c37bc67a0375f666a36fbcfc836f27b8a3639215435f39481358b0cb23483ed40343fefcf334b3cfc330b08cc328aca8f30b56e59302ef3063013ecfc301285f3300fd8b62fed7faf2fe10e372f1fec972f128dfc2edad3ad2ed9eec52df628452dd1d1df2da4f9812d1b243c2bc3fbd52bb7be482b2ef8662ac229f92ab717d82a31e5a22a1cc7422980a71c285cb001284ef45628061aa22803431727433dc22713ae1426e014252692dc49262cb72b262919ce260c8ea225f3634425e56f8224a1227e24718ed024155a562258560e2216de1d21fb1ecf21efcafa217ec2e8206c3b051f97704e1e73a0e41d64a3031c36220b1c1825641c158cf51b2d2f801b0ad6f21aa691aa1a1844101917a69518cc72471879d9911787404d1718428b162d1ed315f787c3158bfd6d158528e4152e14d31504649a14a90abc141e765b13f0156113ea8ccd133fb088125ed2b611dadd3610a97532101c3e010f7987940f3a6c1c0e0588170d962c660d1634fc0d0b807e0cc010ba0b82c7200b607bd90b4cd2610b2819e90a3d66c40a031d6209c8877e09a60972098ba32408c6878708bfafab089b1e01087c8cc40793020207124646070bd19b06f75fee06efb92a06e8eaac068a4040058320ce05286864048c41c8048a8da10449bf830436a3ce03f97d3203d538de039ff30502d347c502bb951d02193b07018991cf
  | 6 => 0xfff140a9ffecb618ffd8cae5ff90ce5fff6fff28ff15e22aff15d545fef797a8feee2c32feca1fe0feb2dc02fe9eb942fe82c400fe75aefafe51b860fe366afcfe31e06bfe2c492cfe202b61fe0f665ffdc79b83fd99be4bfd87034bfd808d4afd2e888dfd290526fced56d3fce50c72fcb89ef1fc7426cffc5949c2fc2c7b8cfc06aadffc039040fbf3134afbbc4f60fb8693e0fb547591fb4ad36cfb2bcc8cfb1adf1afa856a9dfa79eea5fa6ace80fa5003d0fa0d5642f97e8b11f95bbdfff8c36294f84f48b4f846aebcf83df7cff7dd956ef7cebb61f7ce4db9f755cb1bf754e8a5f6f03814f6cdbbabf69bd73bf64a6e2df64a64c6f6432690f6089495f5c9a461f5b3d642f587fe13f5752fd6f559e2e1f552ef7af536ee24f521e72df51a218ff4b31493f467dcd9f4481513f4306b50f41c4477f3fa965cf3c61e94f3c2cb37f3a5d609f38de113f3499b33f332a92df316ccccf313f087f2e3e36cf2bbabc5f29b49e1f2587ffdf2495c31f2479010f2470183f2427bc1f2290dc1f218985ef1f09b7ef1e66d5cf199f5f5f17bc14af159baeaf142ee11f10db8a1f1005c74f0c77849f08f8e64f04b09bef02d2d76f01d2c9aefb3f670ef73e0f9ef07b5f9ef0659a5eee0b040eecfcd0aeeaa7ceaeea9ea07ee997b2eee547bbfee1e8bfeedffef03edef7ba2ede7c0e9ede77ac4edd40189ed96decaed81bef4ed7adf1bed75b2e2ece0a177eca4e28cec99a548ec954478ec915757ec8e8179ec8508beec71accdec70f12cec6e6714ec5a6371ec460ba4ec3ee9c6ec378d89ec1d60e0ebfeba63ebfca9b6ebe5598feb6603e4eb41cc24eb39ee07eb3101b3eb114591eaf2ed10eabffea3ea94c3c6ea18126be9911534e97df614e962c9d6e91df69fe9101c09e8f78f21e8d0d057e8a736f3e89b6edce8743c1be838631fe82f2f4ee818bb83e802559fe7dc4c41e7c20fe0e7bc1dc7e7b73a4ce7b4b00fe7b0ed30e79cecade7539a25e743dcabe7280fdce71bc12ee70db917e70020a9e6fc11cfe6c2b09fe6b50396e692b5d7e65b1420e600ce89e5db96b9e5bf6ad1e505c3fce504329be4ac832ae49011a7e4618aafe41fe003e415c089e3aeb7f6e39f79c3e364b786e32b4921e31261d1e3080ee8e2fb093ae2a67cafe2a1eab9e27481e5e23df4e0e220dfe8e2195390e205afdce1f2567ae1f04ab4e18fd331e1312a04e129c01ee1210097e1183833e105449ce0f61500e044e207dffc8f7adfd0fcd4dfa6521edf3db2bddf0c6547dee7d653dee4d8c6ded56b88dea164d9de68e42ede546eb0de4d50cdddd1f5d7ddcdf49cddcc8d93dda7874fdda05abedd805cb1dd5fc4eedd2f0d95dcf96c05dcd26d6fdcc2575fdca5ace1dc9e4d97dc93f665dc6633c3dbc5762adbc2dd13dbc2aafbdb938a17db7d1206db74e5c8db583319db4d0eaadb27c969db111b06db0ecb8fdb0983bfdadfbc59dad2f517dacefac3dac21e2ddaa6c87fda735239da13f8dad9cb09ced9732fd8d9292f18d91c56d4d9039ac6d8ee7f77d8c5bf18d8b49d83d8a85745d87bc650d839ed45d7de6053d7a61021d76a0006d6dae19fd6cee76cd6ce4969d696d33fd67c038ad6444d11d616b7a1d5ce1b94d5c8ff13d5bd4ab7d5af6182d5892494d563f1bed5150983d4b902d0d4778f38d436fdf8d3d6cc72d3cd8d68d3c69642d3c18629d39af354d3991b99d35ab62fd34ba072d345c477d2c41f66d2b14df9d2a2aeb7d29857b0d28ce3b2d22f8428d22d471cd22b9670d1fdc33bd1b6a7f4d197af7ed18dc157d18bde99d1721e9fd162c92cd148885bd1424a3bd12aa5d6d1201a4ad0fa0892d0d7f4c9d0cacae0d08621a8d03c23b2d03496f5d02da8dccfc8826ccfa9d29acf9d9666cf7b2690cf4c34aecf2e2144cf285a47cf1559c4ced52a61cea760e0cea0c3bbce59b7bcce38a8e7ce34f248ce2642a5cdfd8f33cdd264cdcdc72002cdc3b352cdb77daccd9cf64acd8f27b2cd5177eecceb440ccc757de3cc672f5acc6231e5cc2dd871cc2bb8b8cbcca8bfcb781a9bcb40f282cb24c100cabd1c0bcab0ac6fcaac48d9ca9e9c69ca952967ca6c107eca490f6bca37a052c9f2b4b5c9909b6ec98e1f1dc9774533c939b618c9236d12c8dbe981c8564d78c841dbb4c83c6b80c827e778c81b203bc7e017aec7b515b0c786b337c76fd062c733bd6cc7205a2dc6f41e4fc6b0a340c6a31bf1c650a70fc649e945c63c2f0bc6283a2fc606e3bbc5cf96c3c5ca8ec3c5a6ac7ac50d53d9c486aa05c43a287bc410efcac3f77095c3db3ecbc3bb1bedc3aed214c36267f2c3503c3dc32ebfcdc2e00701c2b23915c27367bac2381112c1fe89bcc1fa96f8c1fa3564c1b0827ec156815ac0d15e89c0b8920dc0aad2fac01f960fc0035db8c0025630bff5412abff298b6bfd744ebbf2e704dbf11bae4beff5227be9d702cbe93e0e6be62db1bbe36e55fbe0d4582be073e01bdd645a1bd908ae5bd8a6e0ebd72a57abd5c5d60bd53d904bd4fe510bd485885bd45c8ccbce9e3e6bccd3fb1bcb164f8bc8016bebc3eb952bc293eb6bbed544abb9bbc6ebb61bd68bb5daa57bb1dbd87bad03c9cbac5881ebab83c33baa694ebba657335ba5faf54ba309f69ba221c76ba2083ebba1f4c59b9f4b62cb9b11464b9a86c95b93aec80b91f85acb91a8fe0b91a8379b90902d1b846eafdb83a94c3b82e4899b82bf5beb82658e7b811bbbeb7d0d709b7a0d331b76b306ab745aac4b7051984b7010f83b6fb964eb6fa031bb6e854e4b6b71cf2b6a58c56b6990784b68a8247b680700fb679b74bb647a1abb64708b0b616015cb59e0ddbb56996bab54e062fb54d09a2b5425d67b51bcdc1b5055a1cb503b71ab4f117bfb4c92d63b4c5d93bb4b86e39b4afc7b8b465ff49b45f0a3ab44c45ceb4488e9db3d2e689b3c99fb3b3643c05b33d286eb2d5cc7cb2d0c1e7b2c128e5b2b4a8c2b2ad4f0db26f279db2105fcdb204d884b1f5c156b1f22c43b1d60377b1b2d3ccb1799be7b1752c36b1566463b14b1067b10fa6e4b0e98bfcb0cebdc7b0bb107cb0b7614eb08d4f65b0874829b0759c19b070949bb05ab32bb0087096aff4fa10afe391f0afb2dc52af675319af43996faf15331baf0c7297aed93d48aecc2335ae8870f2ae886e47ae75ad90adc71bb1adc59dd4adb4a647adadc552ad996507ad5950c7ad3411a0ad177e91acef16c0aca9d6c8aca874f7ac9eb86dac8fc2b9ac85887dac704234ac50c7d7ab6f5049ab439b1faad44d0faa8a694aaa244bbcaa0f9b09aa0cf4aea9ca8e4da9aec17ea982c371a967cdd3a95fe23ba93bb538a936cc7ca92ae97ba9270f02a9069ea1a88d4b47a87bae24a874da9da84533a3a836c7bda80eb986a7ca94f3a7c415cfa783e66ca780701ba74740a8a710bd94a701bfdba6f60170a661e73ca6356998a5da31f9a5b8227aa57c0afba575995aa572bb24a5361013a52e46c9a522dbe9a5110668a510fb9fa4c4c268a48e8b3ba472a26aa471f467a4643f21a457b43ca4528805a44ff607a3cb2561a385470ba3730588a358eb01a35506baa3338a5aa31c20caa2c24c9ba2982e46a2959875a284d6cca26515c8a25a549fa244a29ca23ee4e2a205964ca1d7eba8a1c4645fa19f2c22a17ff030a17f8d76a171a31ea14a6dcfa0fbfb0aa0eee662a096afefa0656eeea0646af6a037a1079fc0a7609f9bf2149f9b5b3d9f77d3809f688cd69f66d84f9f4fdb1b9f4d86cc9f4c1fc39f3843129f27197f9f1aa8079ef8a5509ee032c09ed3f8f19ed2fe3c9e9924879e8c5ed79e817fee9e6ed5ef9e687e3c9e5986679e5788b09e4c27cc9e382d669e363e9d9e2797319df1ff9d9de77e759dd66b369dd3c04c9d8eac319d7d04e99d58181f9d28b3689d14ff3a9cf3de319ca62ca09c92e7e69c1a80669be5d4339be3725b9bd419a89b71bfa29b5b0fd89b461df09b2f08e79b1104c19ab331789a66612a9a5e2ea39a44868d9a40b5199a25f61999eda8d9997bfc54996b7f7298de50f798cf339298ba40ec984c114e97db3cc5978637b6973e3856973cdce7971aff2096e683d0969f37cc96947b01967cd7929664c576964d47e4962b5b5395dff3d295cc761995b9fec995a4b8809588a311950eef7894f6892c94d3ce9394a67850949489e3947f9bc59474af7f945ecd0d945415a99415df079413363393fd22cb93b5008f9398ed2c936d33ea9369af43933dcbe693312f9b92bb489792b12023928fa3ba926953ff925f4ebb924a383c9230843c9204f2a291d8b3c49188a5dc9180c8bd912ced04912a9381912964ca90f88c1b90b85cb8909ac56e908c7836907f1a0690702aec906780938fb3c55b8faa52598f46b2328f2e9cc18f1596cd8ef51b888ed10a1e8ec840a38ebc9f7e8e8aee808e6d05028e45643c8e3d37888de3de9d8dbd98cd8dbcedaf8db23c858dab72a28d92f8328d7b66808d76f7798d6788448d2424d98cc506958cc3938c8c8113418c5562898c3e3dd18c29c0dd8c27b6698bede8398bd678da8b7d43198b444f598b2f7fe68b2b65f68b2367618b22c26f8aa6196a8a9a4a6d8a66c9508a3d9fb18a2965928a06b5a68a00fac18a00e93c89869487894eefa6894a942488f9c9ca88514065884a7bb1883eb41e882d1b9c8818b7e68816c3b688146b0587f5930887ca0931877eac9d876ae9d0876ab4e98736ca7a86d250ca86d1c1a386b1bcbe868a06c68685fbcb8681713a867860f58671c5ed8661f06d865ae73086497586861cc9d885eb6d1485daa2ec85cdbaff85a5bfa585a4f8ba85720c518566b8a384ceebb784c3a8d884bec2b484922790848cb4f28480e70683d26b0883c5971b83a285738369c34c8358102b83226e74832009738308e1f182cfdcb0828a0f5a82794a58826237e98232c070822fa8fb820c614781c366b581986c868173293780cca32080c201ad80bf1d11809c68447fe736587fe5610c7fc552397fc41f627f6a17027f55d7d17f3b950c7f0d01a57ea321727ea31bf37e87f5717e868a007e7405ec7e5463a37e37651e7deb04ac7da46f297d657ef57d2d468d7d1f67fd7d1c8aea7d110a6a7cd56c977cb5fc237c9d4fb77c6e13c37c4891647be076a17bd3ed1f7bbf5fbc7b2e39637b276b667b257ca37aee19f17abc60f07a9a15a97a866c317a61b3b97a36948d7a229c357a1806b679de565579d47e7779c7e3cb798c7612798247f0794ad8f17937961d79179bde7902214e78f64a7178dec8a578ba4c1178b9631278b57f7a788eafee7889aec2787c39db787b287e7867e7147843f94177ee760c77e77ea977bb51c177433ba5773eb6c8772fca27771a27d4770c33617700c0a776f6b2bc76f5dbd576e6e97176d9d46b76bbd82c769bfe90769b35af76805e31765f530a763d683c7630f9be762bc0f4762952fa76016f6375476e5c752dcab2751d9988751b91f9751a4a6d74b8fed3747c7c0b746437af745738bb742a5c0d73ffa8b673d8f3ad73c1906c73bfc0cc7383595373703d9e736fcd5a7345de59730667ef72fb122f72f9ab2672e5c408728ab5dc7286f5b472469eec7245051e722ab85f716e31307149f24e71352e5d71297ee8711792036fcc5c476f9b76936f8df5776f8859d96ee9bd5c6edfb73f6ecc54216ec527c46ec3ea706eb72f4e6eae550b6eace8d86e9710c16e50de2a6e0ff0666e09ff476df824956df6eeb46dcc27206d9b13956d111aec6d0a52176ce189cd6ccd12c46c9dee106c4f299a6bd2bd8b6badc0a46b7186566b4a928a6b11a62e6af39d016a6da2296a65d06f6a4331c16a4257436a32bd2c6a19b80169f480be69d9cf7469b9b3fc698a76ee6988717d69820b6c696adb9268e5495c68cdaced68c261d768b59b0a68af2f2f68ae0eb2689e4c85688ed31a684af15b67cf319767cd7edc67b6c4ca67751342676bdb6a67422cb266f52b8a66f361d366e5abfc66d98d516661e038665abe43662adfd265fc9c3a6588a5c36504d93b64ecf9dc64a6c957645e31f3642fd0f96417c07663e6ed9063e4a7f86392790563738ec063615abe636150be635712816354d5756350ad726347873963435e7f62fc5a1762e8e93e62e254aa62ce532d627b60ec626e8a3b617aed68615aaa936135cbed612a1549611aed6d611807a5610831906102add9609f5bcc60590ff160337393601b5fbd601970f46003b68b5fd0ec625fabdc955fa729615f990a795f71de885f6037405f57e7a85f1f133c5f10ecbb5f05da9a5efc050e5ef831915e8c681c5e7c7bf95e6acce55e57bb0d5dcccf925db341085d69f6285d658ef55d009a215cf437185cf1df465cac73355c9602b85c9146795c8127135c62ea3a5c54dd645c358b5d5bf14ab85bdb58d85bd837c35bb913235bb428ba5b7eef685b66f3255b6270d65b5f2eab5b5b8f975b4320a85b0117c45ae19f0b5abd71f05aabcaa85a7ddb085a66668c5a5c3fda5a4c084f5a3432445a063a255a03a96759f6bc4559e307c15988d2db59783e1b59696a0d5919a7d8589882a25877aa2a5840b06b582b6a2257906c2f57856a5b5758c70757541e565742846d5736b17c56b68331569744745665a0df565fc94856346e5c5631ce5b561c4e57560bacc055ec23b855d4837b55c2dc6655a23004558d7542556125da5524237254d1a761549b1293548af8e5545f65665418b45253e1377753cd1ffc53b0166c539432e353754077533f0e5a52fb50b552d781d552ceb6085294f252529473fb52646575523103fb5203e38351da688e5151d72d5129e4895110021150de10c350ddca8d50cc30a950bb8d8650830e25504bdcb3500218224fddc8444fd543b74fa0cb244f4970e44f2f42f64f1aa6654ed3b9df4e9a7c204e740a284e6c146a4e2b7ff14e2170284e10bcbe4e048b844ddf99ef4dc3a8324da2be4f4d954d704d88d9714d6669574d3fcd024d2ccb0c4d12b23d4d0e984d4d08f2594d05f4c64cc21efa4cb437924c894bc14c60e6ec4c4039d04c360da64bf708ed4bd6030f4b21ecd74b1c44854adfa08e4a8fbbe14a6a3b8e4a4d6cac4a2dae084a2580564a23036e4a1aa4d649f8ae5949f1668b49d3eba649be18ce49aa33d849796599496a57d9494de7404918ec63490822dc48d02728489c7da94880d5fa486d391d4861548e482ca7dd4826ff27482607bf47fcc7cc47d4df2947bc11fa478e734a4780c8f1477fa461475ba4e3474d4d2f46e5a7ef46ca099a46c5a07446ad95784698589c468a68164669263646478eed464471ea462b457345b59d5f45a1dd35459fa45b45399cc345289c084512126c45073a8c44f837f444a200a4449005e34459a04c44364bde4422f5de441bf15243eb64c3439bf4204392fa3e4389e3e243892ede428a3a5b4283b3d542365275421e362341fb61464186651e416db62141630da640d9642a406b27c8405864664028fb9240113c8d3fae2a223f7992293f522efa3f4ed5da3f221e253f1c44dc3f0d08a13ee511253ed99bdd3e909c9a3e51e0243e3f08213e358e533e2d96773df4e6213dc7431a3dc3d3243dbec3dd3d81e5dd3d7d10063d70ca743d6729a83d6340ca3d6008d13d32afd83d31a0423ce9e0c33ccfa9b03c701dce3c6f70833c4eae193c08db2e3bd4359d3bce01e03b9a153e3b9587233b88d2f03b657a473b3759df3b2202733b01da203ade23273ad903023aa433b63aa2b6ed3a972e0e3a75dca13a5e5ad53a4b2e853a0e421e39fd32ac39f1097339ac3a6139772b263960860d3955df7f394289ce38d071a538c3a0f838b2729638acf29938856690385a98a03853fb7b38521f163823fba0381add57380e57093808b50f37ce1ffe37ca8a2f378dd17037575e453714dd2c37054fbd370419f436fbcfc836ef6e4d36936c5a369277813667fdc936627617363a6b12362c4b1135de4b1335d638f035a9ee3d345a0e5a34242cea341825b43415c3dc33e6720f33c4974e3391fd843381e2f83334620d332d24a53329ad8f32f41ee332e582f932d9abd932b4f63032b3b07732a457f83292068e3291d76a328aca8f3284a95c322643de321818a431f887fa317ea8ea3179a7963143f061313c199a311479443110a278311082be30d6a5b730d2a71030c2e99630aa7c3130901b2f308d569c3065292d305f496f302383e0300783122fa9d0352f988ef82f79f61a2f73613f2f5fbbbf2f125ac02f0d6be72ef5b9db2eeea7b82edbcf642ed9eec52ed3909f2ed2b0862ecb0a622e9d9a6f2e8c22272e20a6e72e1d80402e0fe1e52dea2c902ddd55092dd1442c2dcbd1cf2d2b8f4d2d29feac2cf453cb2cf26c6c2cec9ab82cd1eaa72cca24ba2cb648dc2c4053ee2c3b59ac2c2c6dc82c0237142c0019b52bf2786f2bf0cf372bb97c5c2b701d672b254e562b1321802af0e14e2af022722ae371a42ab7fb5e2aa329822a9d5fed2a8bd60e2a67ec942a5e8d0e2a4c96c82a1977642a025a5229f28d0c29d7163729d3600529c8457c297f069729603ef3294a390d2909650e29049cdf28f174d628cb153228c1bee228b51bd728591f8128428dc72818d984280e1229280149822783a184275380e527453a842711aee1269131db2672d350266fd385260c8ea225f6fdb025ddc42325db871725d407fa25af632925a87db1258f6d66257ba402252013572518df7d250fa2f724e0e2ee24d1d144248fb8c524725a9024687b6e23c110c22374bcf722e1f88422d3b459228387c3220c009021faadd821efcafa21e6e8e221de994a21c3c409218f0eec217ec2e8217d7e212166ad36214efc83214d416b2127c50220da93d620b9c0e220b356a320b2858b208acc7f20856cca2055876820499baf20469529202da8fc1fc1fda81fa72d191fa0b5801f918e671f7ae8ba1f74e3051f51024d1f311ce31ee988581eda12ea1ec035d11e8e20cc1e5740761e28f5491e10d8a91de5e04d1dafacbe1d85cf281d7e6ec21d55d95d1d37453e1d26b00a1d25058d1ce203061cc357471c73878b1c61313b1c1b76591c17bc391bfd624a1bf01baf1be96c7c1bb4a8791b3b33721b38f6661b0ad6f21aba27451a58189419d287081962daf6195003b9193bf95e1935f67119031b0c18f7187318c53f5e18bb1ffe18a7b279189466af188e842f18547cc31854374c183e431f1816d6a417ff80ae17f7a3ba17f1a37317c6746e179c688317871fe21755ff79174458311703342d16fc342516e1c63216ce67b216ccb93a16cca3ad16c524f316bff26016b83fd116b195a8168f1aeb1667e91916587a121626c91415fbf21915eadf9b15e16be315a25e04158cd8d915536c7f152ffb0b15174114150c2c6b1501c02414d8580914878cc6147ae2e5147899bf1477854c144797cc141e765b1414848213eae94213e1840f13c24cd013b0962b135f1a7d13434f9c12d4e5bd125c981c124995da121c6b45121b34e011e6d58d11e319b6119cd5551162922511558417114d8afe114681a8113df707110d94341095a45e109518e61077d2af1020c78d0ffe3b190fcdcbaf0f7f24910f71bc340f29043d0f22507f0f0ffd630e8c60630e5164a30e501ae30e4419430de625290de5501a0dc401f60d767d800d59f19a0d56bd7d0d041cbb0cf6ab8f0ce10d360cd878cd0c9ec91d0c952e1a0c926b2d0c5576950c52d2a20c40b98f0c31eda50c2fe9ac0be806500bd498e20b7037850b41d68b0af889600af3eabf0ab3597f0aae5dad0a8ffb1f0a75ac6e09eccb4d0965ccd0095cd42209337862091f0a3e091eca7c090e057a08feeadf08e52aa608b3ddf308b1f71508474b030817eacc080e77ca07b495f607a0d6b4075940f90730203407216f65067a1c2e065a0d5b06458622063009070605911905d0c6fa05d0502e05bfc260059b8382054637a60540af7f0508c10e04ff0a1004e91ec504e887fc049f8b4204927075047d2a2c046d6cb204520daa0423b169040afc4803d747f803ac2b30035a0b320350db21033d61b102f1d96a02acfb07028cb40902650ead01db0474019b5c6d016b47d001557344014b10fc013208310128e52200693999005c9eed0054dec000515a0e00213134001c154b001703120010c8ce
  | 7 => 0xfffdf9fefff218f7ffecb618ff9cba76ff15e22aff0bdecdfee3ec29fe97d22dfe683691fe40f2bcfe3b643cfe31e06bfdac39c2fda69ed2fd1d786dfd194bb1fd02b88dfcf11145fce50c72fbfc6ed2fbcd8e93fbbe9324fb98afaafb8726f1fb8693e0fb51eedffb4d644efb283fa6fb250ffcfa31ca5ef962ff62f95300c8f8d618a4f84db139f7d4d505f7c81977f7a82ea4f79288bcf7776496f732a92ef718e1faf6c22a7cf63fed5cf5e106c7f5c9a461f5bf959bf5bb0b0af5b01a51f59b8a3df5752fd6f51a218ff4df5975f4c0ad51f46af2abf4449c0df4345bf0f3de4204f3586c09f339203ef328ffb7f3040e21f2e2a3a8f27ae7bcf2427bc1f1e66d5cf1cc3e52f1b218abf1971b47f17f8143f17bc14af15a6fddf142ee11f0ffd2a1f0f2d55af0ddaf6ef0ced980efef9ef5ef9bf890eefeec09ee752edcee3dd7ddee394d4cedd40189ed8dfd73ed45ac23ed3399c9ece0a177ecdb591fecba6920ec8e8179eb3717a6eb1d486aeaf8f98ceac0f685eabc6bf4eaade9bcea8fa124ea2e65dbea1a25c6e9c2e2cee9541cdee9319fe9e9017d9be8bc5216e8bbe1c0e8a9cb32e8186275e7d97532e7d4eaa1e7d25b03e7b73a4ce7714bd7e7607bd7e743dcabe7280fdce70a6635e6fc11cfe6b50396e6b3d995e640ef05e5d46945e5c85ea9e5513d23e51940c8e506e3a9e4f20017e4bf575de4bb9d3de4b9f068e467c4cce45c5b58e430f76de3d29e2be3b615dbe3aeb7f6e363f5dde301941fe2fb2a3ce2eb6cc2e24001bfe1fac4b8e18038bce17e9eeee14cb0b5e107213ee09f8a99e0493c21dfa6521edf3db2bddecaaa18dea98bd0de5eeceade380538de19510fddfec194ddccfe12dd9f181add7e0f18dd439917dcc2575fdcae49a2dc93f665dc5565f2dc2970c6dc25e3badbd787e0dbc5762adbbcb501db4d0eaada1f3ac0d9a73bf9d98fb60ad9641243d941ef73d92705a1d8df55f6d8cfef2ad8b776c5d8a85745d89d7944d84b0e25d8230595d808a2a0d7ef34dad7e7a882d7824d1cd7461cb1d74162a9d68f73e7d5dbef75d5ce1b94d5c807bcd56309aed560af00d5400b50d53da924d536360ad5272f01d509ccacd4f56be5d459e156d4109150d3c69642d397cbc3d35c30e3d345c477d3448105d290ac51d28a4742d273aebed2425549d235f3e7d222830ed221d180d1e9a178d1b88641d1387c8fd134f72fd090b3f6d056eaafd03496f5d016f6decfd58b79cfc08264cfa9d29acf691640cf2e7ba6cefb69e0ceeea967ce38a8e7cdc70193cd656db9cd04f5c1ccf095c4cc85a58bcc49cd44cc0ac3facbe5eafacb6f252dcb5f7621cb24c100caf917becaf7de89caedc28acaeac59acaca9aadcaa0caa6ca952967ca93a559ca7cba78ca6cad98ca5bccf4c970b5d6c94023d7c8f6bd7ec8f53b12c89e1201c841c4fec7df97b9c7b143fac798cc44c7936336c7920d3bc78c8ea8c7173fcac68d26c4c61a8b4ac606e3bbc56e082cc5412782c5000466c4f12b4dc4aa8be8c3db3ecbc398ff36c36fb290c36b27ffc2bbc7c4c2381112c232a15fc1fa3564c1e78a88c0d15e89c04063a5c02dada1c017645dc00dd346c0035db8bff298b6bfb311cebf9f00acbf11bae4befc7e08bee19ac2bebee434be4fabfebe0602a1be03bbb7bdf969d6bddacf2dbdd415f0bdc7e6f6bd3e2554bd0eb349bcfe9ffabc8016bebc7a403cbc556178bbf2dd43bbed544abbbf17bfbbafde16bb61bd68bab0b32fbaa694ebba912b57ba729264ba6cf2dbba66470cba5b86a7b9f48f1cb9a3d9bbb98b60fbb978b2a2b972e1c5b841bcacb8231fb3b7d03af5b79d42d5b790e934b6fb964eb6e669b2b62b4135b619a16db5d1f26cb518c547b4d93e2bb4d82cd1b46235d8b44d0b8fb44b0c10b43423ceb41414fbb40f0629b3c99fb3b38a57ceb37c4eccb36fe5aeb3558b22b33dbb04b2e2f135b2bffba0b2a32665b2752d34b23f863eb2105fcdb1a786c7b19b702ab16e4adab16632d0b1578e49b1349711b126549bb0e98bfcb0d1e010b0cb4364b0bffeeeb08091eab0660852aff01eb4afb8f5f6af5b8587aec925c0ae234139ae16a68dae0dfd43addb38d4add10ab2ad431d96ad0c3947acd87184acb6a9d6aca428dcac9f9e4bac6b3a12ab6f0e94ab2cd038ab0d20a8aad3af0eaacf20f3aa9f1417aa8a694aaa5b9c43a9f85edca9a03f06a96f3877a963a234a96396c2a93d365fa936cc7ca9270f02a8e82c40a8b40ffaa8b2fa71a8a3a921a8a25c5da7be901ca78d954ba747f0d9a7424edfa701bfdba6c4c79fa67c156fa64e76fca61d6e3da59f51cfa50fd2c0a4c84a98a4ac558aa3f73731a39819ffa35455b6a351f150a319fc3ea313ea86a1ed4a47a1b80ac0a1802639a13221caa0ecb0d2a040c9469ffc83669fefdebe9fd50ff89ef098409e817fee9e6eddae9e46cc409e382d669e0ca31d9da35ec29d7d04e99d1b70419cfbc87e9ced8ea59c9fbe2e9c4951c39c44c62a9c2ded9b9b68f9b19b50ac139b461df09b3711c49b0302589ac6eee69a9aa91c9a9583969a4b5efc9a0bc66999dfbd7d99d7688599863098992495009901df4c98b948f498acf4b5982d5d12981f079997f2c29397eeb5a7974b1cd996ca23ae96bd3b5496bbbe0e96b894d896664ae095dd247b95b9fec995ac31d495a4b88095533da5954299f195238c6b950da1ca94e8d10a94e217819498152894860707947b20aa9452794d94459f5b943986e39433e0b793b3c29092aabb4491d9e2f3918552499161d0c5912acbce912964ca90f88c1b90b85cb8901028858ff93deb8ff35ab28fec1f5b8fbaf9848faa52598f6059918f3da9fc8ed3c81b8ecc3bc38e5b364b8e0340368dc781528d7b66808d399e378d242c418cc66cec8bd15cef8bbe9c3e8aee42498abbc8528aa6196a8a50819e8a1f5b83899a608f8995592189753f92890c20d8887024e3882d1b9c882947ea87fb48cb87f4b9ce87be98178777dcef876e1f6d876ab4e98734daea86e336bd8669b8ba864da98186497586862ac5b48606530a85f1d9a185e66ee185dcafaa85daa2ec85cf3f0785498eaa853d8e8c85021f4584b6f80e8458f854843b59f48431064183b2338f83b11f1c83696927834344618253b86e821252cd81f1059d81c129a98187f61481832faa817b8dce816393f580cccd9780801b7880526618804ddb877fe98bcd7f70af997f2e63507eb96d7c7e87b3f17e40294d7e0d81c27dcc8b747d9536817d45d5f37d1ee9ea7d0801047cd54c3e7c30455f7c12129d7bc6e02d7ba2e6af7b0e593f7aa9d1557a9c43427a66c6cb79d86d54793fd204793cbade78dec8a578b394797883cc03787b287e786ab41478328bc977fa36a977dcc6f877d5be4177c9bd9e76fbf79e76e6e97176e09ef976d9d46b76be6da276bbd82c762bc0f475e197f775d527e07593a72b7569a2d775476e5c754714a87509e9fe74f80dce749733ee745738bb7422b8957403040473f59a0073f256d97347db877322531172c75b7e7243a8e3724319ec71ce6f5b71bae059716f81ec7131a64971149e4470daa8c670627ef2701be038700740a46fb49e9d6fb43d096f9638bd6f509ce26f2ada7e6f264fed6e6270fb6df5e2186dd853176d6d10076cd2d23c6caf6aaf6c5777d16c26f0a86bcf3a996badc0a46b6615616b4a928a6b46c9196b2cad1f6af59ff56a9508156a5478ef6a0b4ae869729c7e693baf3a6924197f68a802df6866e87667dc241b67b616d26780b60667804891676bdb6a6723c99566de24f766d98d5166b1fc4166ad46b1666d8ec7663c775065f21e3464ecd4bf64aa3115649799a764937cb6648849cd6483bf3c646d58496451fdcc639b3d17635712816354d575634b246063376abe626c43026262faa66201716361f9682e61bcceef61b8424f614648e6609354bf60919c52607b308a6070f0086057f2ef601b5fbd600781ab5fbee0295fa74b2c5f9cca725f98339b5f71de885f6037405eec22af5ed981bf5e414fce5e2c841a5db941bf5d54b1eb5d4c2c085d237cce5d215abe5d19d7f45d11bef85cf437185c757f8a5c56967b5c0d904c5bcaf12c5bab46a25b93fd465b5f2eab5b536cac5b02e5a75aee19455a2c86e55994dda059696a0d5931f7d658caaf095856dd375835af39576da3ec56f0d42156bc3dcd5635aba456321a0d5630b30455f0c40e5501484d53ab436f53940ee953754077531b32b55300571e52dce38e52d8e66c527eca0d51eb76e951c0cce251625084515a79bd5129e4895108b5f150cc5216506ac3d95062de33503d9c1a5022c36a4feafd1e4fe6728d4f7ce4224f2de7cf4ed348e84e6f5d674e45ff1c4e3b044b4e2170284e1e729b4e0bf58c4dcc0ff34da27e034da1ce954d81fd7c4cdcd1c84cd3bf114cc5def34c8d05e14c894bc14c57e7364c553c554c46667c4c1537304bfbf13449e0625449c155f9497faafc494de74048aa2108486d391d4855f0a9482ca7dd481df1e0480df80b480877034792c25546dfa9f646b7e90c46a53edd4698589c462b457345ee4a0c45b59d5f4595446a4504574644f0588044b58795449005e343e7f83643b90bb84389cbd6435ec025434760064343c4204327c4df42d48d2942ba06f342adfa3a4216da2141dc488c41d2d58a4159608341273b8f40fa432c40f041c9406b27c840353d9a4001faed3ff0b4193fbefa473f446a883ef506553ee36c6f3ddc29403d51c56a3d4655b23d00b9d73ce713543c85043f3c3ddf653c1527323be2260f3bd24b033b86a7373b82b6e83b7e47d83b657a473b1fed353a96c6d03a95b25d3a5e5ad53a03342939ea46443982a94039374abe3935585938da3fef3895bff1382ac90c38164c70377605553754ba1036e5ee2436b3d16f36a96a37363a6b1235f1a2b335667f8b355d0d6f34400370343b78df34164cda33f74c5133cce7ff33c99cf93381e2f8335f005f332d24a53314d8a0330e747c327db07d325d32693258a7d8324399ab31d6f69c31ad018f317ea8ea3154cd0e3145cd653133cf3930c2e99630901b2f306d8cb1301c5ff72fd9b5292fb3e8f52f9c4ef12f7d6e5a2f787c8f2f5fbbbf2eeba72e2ee0188f2e24cecc2dd70a012dd4efb42dcd7abb2da98a802d19c7372d17a7492c98493f2c783a6c2c62a8882c561afa2c06d9862bee7d3f2be3b0012b074bd62a7b6eb92a57575c2a41db1829994929297b0e21296e99a728bda79728abcb692863d2a7280e122927dca3da27cc033b27a8aa2a270a70de26fb915f26d3c02d26a4ff3c267acbfe2667552f264068e2263f5e45263530232621eeb92601125d25e8dd2625e7285625a87db1257ba4022506c14f24f8be6d24b2be24243ef3f123c5acaa232aea0a22d86aeb22a45f6e2265c43f224aa8a2223683b021f38a7f21e6e8e2218f0eec2137b6de20f6009b20ec6da120c06f9420b335bc208ffe382081fc4d2079615b205f6d1d203788fd1ff0726f1f9d066a1f21f4531f0d5def1efc77e21ef7ed511edd9e8d1e7e6af81df7ce891dd9becb1dd78c931dc2081c1c9e34a41c5118661bf88e0c1bf61c111be96c7c1bbc35471bb0e3301b7f5e081b7c9a881b780ff71afc53b71afc33341ace8ec21ac93b391ac1720b1abce77a1a42dbb8199c6340199493df1950d643193bf95e17ff80ae17445831170294b116c6a42f16c45b12168bbca216825b051680da7d166fa2af166816571610a50b1519631e14d1beab144797cc13697d6312e593c712b431ce12af846d126d242f1189f67811111a2610e5d71a1064f223103afe2810288037101e36a20faf424a0fa5e3a80f33c0ef0f2e491f0f0ffd630eee29ad0ebcb57e0ea05ebe0e8974f00e8418b40e4419430e0c98110e0659500daa44100d79bfdd0d474f5a0ce514c90ca5a1850c29ec4c0bfec3ab0b8f64600b823b670b7ce4060a94a9ad0a8d535f09f48970097e206209731ac80963671f0957367708b7f24b085056c7084b0afc083927030817eacc080e77ca07fd06ac07ea868c07e5fbfb07ca937e07b54bd3079a6339075d89f30741de2f06d0e5bb06a62b4a0694c27c0585ef86056fa165052a925d0504d70504e91ec504871144046d6cb20430a980037ce40b03539256030df8fb02a6cdbf027765bb0220f19802001ed7013e8c7701124d9900b63f77003e85a2
  | 8 => 0xf7d4d505f142ee11f0ced980ee394d4ce8186275e4bb9d3dcd656db9c4f12b4dbefc7e08b98b60fbb8231fb3b3c99fb3aca428dcac9f9e4ba9270f029e0ca31d9a9aa91c992495008ed3c81b89753f9278dec8a576fbf79e7422b8956f264fed6b46c919639b3d1761b8424f601b5fbd5f6037405e2c841a4fe6728d4da1ce954c894bc1480df80b3ff0b4193b1fed353a96c6d03a5e5ad53314d8a02f5fbbbf2c783a6c2bee7d3f2b074bd6267acbfe263530231b780ff71950d64312af846d11111a260faf424a080e77ca052a925d
  | 9 => 0xf142ee11
  | _ => 0
def PT_U : ℕ → ℕ
  | 3 => 0x423240028340001f30200263030022303001c20300573400055303005733000462040028330
  | 4 => 0x209304017b30301c920401c922100213030098214013e350000b30300bf224007c22401ae2300040320006c214021d235016030400ff303014a3250153350002d224008b3500234b02022931400e2620012f2030221612011d3500208a1301e62050201a030085205025d21400403500160350024022501ec352019c30401e42300153304022d225002335000c8315022221401ba351004034001f92240050351017d314014b3030099230020e224008522101c222401bc215018133001b121400f3220025920400e83040184302017a21401e5302002334000fcb020238303015421400f9303023f603013e34000b62350019305012722500dba1300d6a03011922501813500184303010b2140104214001534000756200100214022130400593040272302001530501ba3410181340021535000d0214007aa1301d4305
  | 5 => 0x7530404a471305153300466330005a226016d351013532501633310161351030010001eeb3005fa22602fa351007322104756050120a130397205054330504a7351013636204b6613017a330049c3510045730033e3500606350010aa1200853030068232048d3610435325010862506ab62005c8226006e21306f622100bab0203a7104047635200f2a14010536100eda13046934104683310533704066f23100e4a1302b436102b233104283030459362019035005393030687a4006cb3010680350051536004b530100ef3510293100062c10000d436206f1340066f23000b7a14030c324043636100c6361012132000a9a15046575402b830306a7100018d224035210403ca3150025350041735103d62100088a0300b03610083a3400aa35106f023502e4350000371406b122505be73004053410077a13006032401c6a13046022101b63500687b40005c306005a33506006030576350023d341047430304b06200398304014422506e1a02004ca03062b3500042a03037b340043e2100059351002d62105aa6230300104063a10003b93510313205004c351011221504462600126350004736104b436001f010006cf302002ca140554b50010822503a935103c5303024421404ed303062ce1203dc35006002210387351025530103833510332a4000d4215046a2300628221037d3610081f20062ce13063462000cd21406f6a34014035006e730406f3a13035b72006f1a34048eb410162320048430501ab36103653410361351055a603029310401eea30019933100b0225019133102861040352740043e614028674003ad2040286a1406b330405ae30506da352029db50034c204010fb0305a110006aba04006b224044bf0303293040475221043e61504f3705030865005e730405a1e1201ba351002d60406a636106b3301068aa1300a9a130684a0402d423005153050330360069c35102e9361050130305a1e13017a360049d30201c6a12026e210064131402d4351001f2210308743065f35105dd34001f010400a9b040655723038835002f2213006a304064d3510628603025530402a835101c0a0100cf361055a205062da14062ca130628a31068aa12057e215029034106343510476302044b100014832401b320604dd2100016340063d215041f60502743410600a3105f5305006e21506d8225009136100e533105f1a13046a2320417212025935105fd35103132210374b31010d35005cc30302e436006b622506a521506f1a310111250043e215000b3400343306002d20405d43520215301017a3500549340027221205c135105a1a13015e301059aa15020834101a53020533b5001ff351010aa0201d823101f3620063aa12037b35003632100235301044be2001b7704057330505a6213004cb51068e34003a221004503510568a130048202024030100ed1040684a0205e663006f31000638350015a304056a35106252030554a24002c225055462400d762301f56050199351002d221005431306f1b500645340044b40003962200121305045e30401bf3400081e030521a14053932301c526005e9204016d341052c35101c321001673610161341067922400f9301037a2040286100008110404263500394b02002133405613500514351014b361058f3500081f4003f5e2305c020405bc225054134002d13510136352041273002f221505fc34103f5e2400762030684b53039d204061a340011236203a7100043e214010436100c230304a431500b430404b0a0301bf3600332a3004c2320008322105126320493a03024f6200098305046f304067b36000d0351049d352049c36106f660306bc32402da3030478a120083603046ca040286f02029b30205542240452302014d30603ac235044fa1400ad35106f31040469351016f70405fa3610493620044bf400442a130460603039622502e03500332b3003521000519224007b352014f63404d2204050a225002d20504cf301010d3600655323041da1405cf331051135006a710405b4331004e361004c34103fca130593350004735103f5a24037e30202ac301036c71300d7305040636104053510521a1303d1304003133105eb214038870303e836201d82300394b03014d32103d8351030864000af22100fe24005fc35100b9210033d34003a7a130397621049021504952100566341063a10401f56040398350039030406542050396a1403a93610378313045310004612150475614062c1040697305011d22604a034006da342044bf200449234012e3400687a50002a340035ba150672340010c21003f5f030414202036f35106ba351029e304036923005f11040365351033034001bf30506a6351046ca0302a920404152250074360069c341006e61306f66210541360033a33106de3500401214068336100ed100062da1203e6221066836101ec35005a110403d92240081f0302e4314061430302f4350019d3300193301060634004ad331016023201f0e12037eb02002c220039760402e1a1303b321403c8303048e341048022001f0e1305083340568104056b2320623351007533002f22140521a1201eea4002d436105c93040618351069e2100240340029b3060650261029da310424214039035002b2351063d21401f5202021e21004d4313002e3030361204027fa1405ec351043635102e1a1206c321002903510629210052a21005e235104657140081100025b32505d4342054135001a43030274351024332405c03510576340024fa0403f510003c6224070c33005c8231054d350065422105f7704030722401107400672301006e214012e303016023603972040605305014070301b320501d7304021b35101f7a02012230104c930101f0a1302db21400ede120208351020035101da3040293a12055535100ede13051170301b03130119210044be0301c6a1401c0a030442a0305313510374331063d210009e2200453104030435000c4260044b10402f7304041a1000081e4003b0203051434103a920305e6730034833103463410645301018da24026c225018d624017f302067235000f2a03019c351006c212039722103c830404ed323025c2140081400041a104
  | 6 => 0x1cd35101feb510204202025f105014fa4303122210260105014f221014b20403aea25042525001c93310259105041760400552150070231040333000b632603351020334102025910401c210002ae703001836003311030152360011ef0200f375101de60400cb35102a22070364e02013820501b074001be35201efa5103307030266303013731001eb226000e10003b82210352350017a2500302606041b232024910500aa3600249104015a35003e062001c1b600431220016136002a173002b4361000ee2302be360040622004083200387a140241105023a10503b5a01005d3600406225023a104030e260036450403bc2210096a0502351050286a30022f105019ee0400bb26002f6340038710001cb21602a936200f7f0302cd74200a636100cb75102a735100ca7510387f32000ee2402ca76300582030452e230241a1501c6221039322102c4742007e3050118213009c312009b3610413360018eb300193351040d0000454260027710302a134103aeb40013ca0301bc21602ba76400e936000c8340018434102e910401e9100023826003803400265350044c20502e722103bb260008c2320048206008a3610452e24013bb300384361032a6040037100025a32601e3221022f100039610303c1730028b351025630501d3304011e50402df3600098340017535101a67350260104039c2060007203025f1020425260029f305005f305024ea0202ca61200b861203d22040283352012aa4000a77530175b63027e35100e6221001a2210335e030337b5100ef22100e122102cd1020404703041510001c330301937510346221006f361023736000c3a40039336001fe10501f523203c430302a174101fb10502c4102029d76400d43300053360001835001fe1040291b4004093600354330033af03030c3300450f020140221043c65001ee10500d8f03017b74203c9a3001e91050088b200047603020d34001e9104022522101bb2210349b02041720600b86040175b6101e410500d520403b5a520052363036023100e235002593410235104029a203036a330022f104040c205016e743040a2270158b610064604042c304029d6210047604024e35103433500391203019a32402601000364f03023a64100c32210304b5101d123201647140052205007936001f5614035c2210001361023136001a12600047361022fe410249a10012cb4003fb10000b7a4203562310043221004e703012220601b3206013424000b7203041b236015f76500d850401bc210032a213015233103f3605043c25000a62210450615026075301c2105005ab300238352011ef03033e1020213714025974103ac730005d340025873500043040205350011ee03025520403142210335103040622603c9b30011e10001b0105032c70500f5360004e100031b360022436101b010402d4b41014c2160093205000ea24012e7100169313015a3600330b4001fb104013cb61022560502c9310023222100b7221025022101502060126b51033a100016e100019e105019d105032d34003f322102153510423f53027030601d6360019d104044a31303022210188100004c221001222102586120071250009136002113520089a6104093500186310012e741012c72401e41040452a24016435003b5e13017b100026010301d735003f925000d136000c320301871050184330044da0502b8205022a7640101341042c35003b8207013a704018810200f7100007e36000a03500423100023a65103a722103d2205017b1050269221023565101fe34103b5e14033ca510078304001f761001e7520241b04044d36103ab2160095b0201573010188a0200dc22102403100423e5101182160035221016e10502ac23002df35001ec361022970402e9103016e102043f36103ed35002f110001c2104020e75403a2e0103c162302c72210174100005f360014126003aea24032a205037536101dd33103da32000b8204023e221022f10200472210363704010820302b822101ae3200423e2303aa70401b0103011e40001f42210037e0301d137101fe741003b36003641000047204044972302516600423f0100f53400155105030260502c410101ef7540046a61036d22102f1b02019e102028131301e97430307a41043c764030c36000e47410364e12037170401be36200a620301132050387a1200e47100364e01039610000cbb41003961401cc2210146105038c221019570300b9b63013b10501f920302dc3030130e0303faa0403f2360013b104025e22100ad35201dd36001b436102dc360020e703025e2600178350017d25003e53070364e13002b22000cf74303351000011350017b10403d8331033c1000132105005c10000cbb510176a5001321040130105012e1050150204009b34101d822103fa36101ea340034b20600ff26001301040059360010c10000e93500343e1202b633003eb3500055614033ae4002591000442f0301f526102812130125105000320204157510130f4000aab60016e104033ce2302a8310035473001251040123105040d75201e9103000a225034625000da6250191323023d210011e1040335e0100b7206018c361029325003237500343e130096b6103db3610367b3000813510258206006e221030e2500007624015d305017360301913600184351004662503d6371003db200219604033ce2401c4621002d36003cf361010c1050156304043e22102ae303033a400010c102034310001b136001efb5101a6765025f100037b36002f932001d22600228b51006f34103de350019ef0301a66040422b40031322100c8303015510403b5a1402b3604038e303018922100f533003ed3600026310031420703bb361019376100f71050146102005bb3002f836000f310503e0b20040d1000437235039d3600357260029830403b336103a2a01027322101062030260102013535003a2e030054351039ba0302d670301d635001d56120389624038b305000cb3002fd712007373401eb22000b8205024175000be230037e324015020500b4221002436101283050052221013823000e410503b9340019360300ca710008a360012e10400cf100038aa020049351025520603657040329232017d260016e7230063735037a315004323002e871200d810500fb221038962500da10503a72040301260012510300d8104012310403b5b5200da7500329230027c20302112510277f5000cf10500cb105038a36100ca10501222210364f40028562601647540374a04039c20503b3761022122100cb104032a204003635102c1360013836101fe100003b35001ad70402f9a40016436003ae76400c21050125630027d2320450705026072003746040380361036b36000c210400ad206039b620012564003ff204022f10303aea260055216032334002fe2250288360032374003743610286a2003a2752017b1020364a1300b022102232240343b5000723140089b41040430302c72060302203012635103ed304006f30303a21000122363016e103027d2300146751034da0400a710501b636002b820703c1b40025a303038a76100a710403f03600387752005d30300f310403db203033b324008d3060056705035536103acb0203d6206035f604019ee03009510502a22210387a1503e535003547240095104000eb510343a13034d36103d220302f835003fe340043e2600132741020eb40033fa03037476101083510452100033ca2400e41040095740015c360012c754029d22100d735002dc704037b340044a340009460300871050126751001e7320101351044c352041c36103faa0304421000324305033af500354b02033f3610211261017a203033d36101b3205016a6140416360033c351012b2310286b2002b36030265340020c26100cf10401b63400428100041a22101d736001657050448310016262000ca1040364f13038eb60029326002932400174f03012565000c210303ae224012970400113400083230006c10200b8206032d36203cf35001e120601b010000e6351021920500dc240035236001bf22102c135003a7235005c10501d5212009835000d1350005c75000c2630020ea410422b3002ff621010f221030aa0300e0361036440400aa30501b1350031b361009836000c2640005a10503f320300f53500449743044db6100d9362034a3600294704010722100d5361033e753030c3500175b51033c751029ea1001f173602fea0401c0b600389225043c734004e10500cb34102a3303033575203347520378100033110002e430602ee36000c4361033175303aeb600277e30009510301e1205038b3700301231011ef1202fe36103acb01037420400e47510452615028c210019623102e9e2303a335003222100091704011e40401b01020012260011ee010428742003d105000131400371020423724031ab400083a5002d0304004eb0201eb225041e754038a60403552210423f510387504044a3500321632001fa0300cf7530387b200349705042c36000a6351000f31000cb741003d62002de36102dc32302db361041c341016ef4303e6b2003aa360040e765040d732006522100a71000355204040b7130342320044c260009b35102d73610356a410096361041634001b3221024a2060093361006c105017836001f820603de360005c304022d221001e10501bf603030e6210205340019ef0400bc20302b922102b536001c9350001e104038035002463400183221023f270012260402ae30501342030238250043f22100a322100c2650019130302be3500180250000e10500c83500261a0302e975402be331000c105000e10101c66050089a40006b340000c10401b6350013271003fab61022120600b222101bc21401c620300a774302653600450e1200cf103023d21502b070403df10003bb34103b820304521010096761029830603b5100029ba10006f35101fa360032d214045210503773600130f03005c704032920602cd7520449102015c3500335f5102a73610449105012260502c4752020e30301fee0203f136103203030281203037236102f9b3002ff60402a1351044110103d2206028ba030059350032436002ba73401f623102ec203015f60401d22500039605029a21303d6204005232303b3b5100bb250027233102f1f0100b027000a22100376310019f22103c175400737540434101029322101fee0300b9a61013425000a7103028b361020820303cf360013536001d9221028336203faa0203e262604281050063765042310503e133502b820403ae7140047351001e103034374003a5313041b221027e3610380341020b221037b330027d3710416330022b361021920401c422100593400415105003f20602a1751003b331023b310006421303ac740040d10501012400414105038ab5102351000337625036fb400256360040d104015f705039236002e97040052204010b260010125002b736000ff221030c22102d03300176a4002e9f51039674201b822102cd100005d35002e4370040210503c1625038d765035d1000063612024ea040364e030402104010622100da10003fe1050374b51020d30203fb105028ba0201bf20602593510343b40014610003877320444316044331501132040255213004f2210205360013010003a336000e4f20024130403de340019e1000449104034533001c134003c5221024e36103af324044210502b03600349100024c22102cdf5101f735002ed3500097221010f60600cb100016ee51000eb5001cb21503e31050255205009510003e0105019ee13019320303df10203e310403c822101dc3600024351021b313011e50002e8714032a20602707040261761022fe430345b62025f75101382320241f0202192210363713023836201bc21502597510237221003f205019ee14001e742042810400ce330033735102417040423102021331602cf3600176b4002ae36002e122100ad20500ce35003f92600224371037e360034db61019734000022210188e0300d736003803600364400043c66000202210391260010360304151040122205001922104141040180260018024002771000101260031cb40009c313040d10302a33600423e21003f20401b075002ff2040215361008626003b510500e634002cde3001fc305042524003ac1050145360033e10001182140211362033e743014f20301a7204029837003ac104009b24001b2221033cb51020c36203f8350017470501fea03022f752009b25003fe1040251a3003b062403f23050073b40033473203a210500daf030155100044975300e230301adb6003a210403317430330724027d206042931002463600287360001e10202fc10003ff23203043510104204019eb52026a20303543240259a02043c75401fe351000135103645000015270042b2210396105043c2600038221045070403f070403e3103034a3040156330038710503df10502e635100223030387104006a221028d35004363600113206008f22103b93500054b510423e5303e3630041c351012f2210378102042875200a71020423754037810503b936003c9a4003e364001dc33103ac100017a240041635003fb75003fa35100d8f01014222103fe100041e764043022102d43410130e4000dc25000a533002a1710044910303fe74002822210407b30019ea520417203029436001fe75103e272002feb6101ce361044a36001c0a24006c100041b20402c5b20040e735040d7420420221040b7530364104016570402fe22601c062400bc604013e23001ef764041760503b3604035d10502f9a3002e972401eeb30011ee04042370402ff22103ac75003db35103b510201e97530352221034c30401c936003e66200036b510050207011ee120275b2003ac10302a2205013040001f5632009b26001b0730041e61202b4351019ea01024635003491020323b400138236042810202d7b6104231040195305033ae0300b7204022420500ea350019ea14035822102ed3600343105022ff51004e500011f304011ee13009c36002cd73202232350343104014d2210366b60014260502ca753039610403bf361033e10501dc350033c10502c4732041b27000f310003da23202ab31003bb35100ab23601a1221033a10501e4100034c35001d3350040d1020263340010620501f1b50033a104033510503b335103eb340015f606033410502ba75403871030335104019a36103341040331105003922100f7e2304542500051221033af4003b5a0203eb360034626002ff205017062400ff205032123203e36500191363021830402fe620007e623023a10003a8210018c37103a531201182150130f200206a4103feb4000522060071260032310502a1b410361204033e720019ea0200dc2600095750018436100eb2210349621039b361031a10500f7e2402586320019a30001136003a5360032310003c17640364e400170625002b32003f4221030e2210096620029a31301643400175361017360402c022102411000122204038a3510423f030170361035d104030a10503b3751029d75402a1b51004a22102b7350030a10401fc36003ae75400c13600162a0302512600380351007c221044ba300083a4002d322102c23100321614014a313037435102fc105023cb0403a27420187b30034334003a022101e531001b820302c326001bbb3002b0304034375001b07200162361012d220039c2040121340024d3500080202028c21602e9105030c340040b7120337203017b75201d120403b020300ce3040396752044d62002b035002bb23002783100164b40038d73500bc20603aea21037c221033e10402a73240055214031760301d3303038a751006670500b9b510387742013ca0501c5214039c221016e753028d3600259b410355351033410301c022404501000331104034d35102cd10500f136001412210126604036e221036b3030374751011ef0402cd104026074301342600436350031b350013c361000760502c410501383710397221032310401b420503fe750012836002c4104024f36002587650423f43016a612032d32003c070403a210201962600259b510090221038d61202192060130f500126a03015f71504491000379221029221001d1230011b3050387a130083b400411b300228351037b350005cb0401eb625033d3510364f0200b7205011ea130363753039610204234030218350015575100a7f30008f20600aa30301086030126361015f71603b36340174e03038c24002ff20603871020357270020a330012232300ab2370089b60032d3520438604007e2260329371008b340011c260018c20503ad31002ee305027c26002fc104037e37000c135000ea3040195360040c221020c3520241e12022f74202a1105023d2160080240031b3510095730045271502a110400c8360009d210029b105022a754042310302fe22002e91020019a400132751010836101efb40034821300f7a24012e751017120400d870301237100170225017a26003682700049203012676103357420334742009c70402f17030319220010136101f3b300330754040d10102e9e2101dd350022420400e230700546250364f1202fe3510054203011ee0203f836002cd103000ea5100fc230030f22102e9100038b30302d070503e134001feb41011ef13019db300277105027510502c410303ff230024c26000d81000277104024b22102b5305004522101e1204010c75100d1304034c36000e636101d63310079370022b31402cde31016e50203bb24002fb304027562002de351033e10300cba0302dc36303aa33102db35103bb250
  | 7 => 0x191000033a41001fb51002ce62002a2210003e040001402001e7540007b500010100002ca60003033000211060010764000f762002b10400217600021102000e751001ea21001a404001ff410017f100001503002b7030011e62001140600307300030726000be420022a400024105002da21002010600325000015506000cf5400201050033b600014b600005a60001ff510029104002310500053600027764000e4050007b20000d76100292600022a30001ef64000bf6500135040000b600008e41000f730000bf410013f1000336010025e410003b620033a31002574200073610023a60000ba210007a6000337010018b300010b600032000001ef65001aa40001be030032e5200125050022a50000b763001c62600306230032e500013b300028405000ba06002df54001d2210015a210011f600021305001a74200231000025e320027104000c4050029a500022f30000bb52002ea5100237500003a62002b50600087630005a500007761000fa400032402000be62000b4060011505001f105001ee65000ff61002510200247640005e41001f10400313600000a300031760001e1060016724001e500001e102001c6060021704002cf5400325030029e0300057030033b210008b510025e54001d621000360300217050010502001d1060025404001d1020018f400007a40001af620013f3000196260003a040033b5000246210003604002bf240006b30002550100161000025502001c1020025e20001af64002d621001c106000336100246060012b400033b3000241040014b620005762000ba42002c103000b203001b102001c6050029f43001b106000bf61000a7040003a50002ea500007a5100053400023b500018f500011404000a703001d625000ef0400157540023b60000c50400294030025f10000f3600008a41001ba06001b1000033a500003b520004762002ea60002c623002cb60000b505001ae64002bb4000037610025505000b2210024503000e404000d750001a106001e1050002763000b6030006a30002ce60001a1050001f500025e2100191020001f540031350000da50001910600317500012724001d105000f750002a604002910300171050012f510032f410016106000ce43002ea2000161050000f410022a60000ee03000b604001f3410004a400027b500012f540012b30000a706002eb3000017520025f21000db50001c1050030f630017f30002bf03000fb300025f320005a4100245020029100000076300217030025401000c4030011743002ba50002eb610024e430014260001db600023760000cf300032e40000b404000322100285000008a6100014050010754001e221000f742001f741002ce6100032040029a210023703001e724000ce40000f3400025101002bb50000fb50002d2210032e31001a1040015102001f500002d60500151060003b600024f540011f630005b03000e4000033a21002ea61001c221001410600296600030e53001970300141020000b500013105000362100131040004505002aa210008b60001ae4100337630011f6400241000032f5400146030016102000ef510032f30002d603000b1000002505000734100121060012105001a621002b404001e1040010b400024103000ef54002cb500016a50001ff02000b743001aa600032752001fe54001ea60000e500001c621002eb60001c603002eb50001f404002b5020007b51000b206001ee620004b4000146210001e420033b40001b6040005b6000292500029a600017f2000307240010a600011e64000150400254000025f5000111060013e3000087430011105001fe5000077410007b6100005050006b40001a7520032e5100324050000b300017f5000151050033a01000ee54001b605002f760000f330000bf630010106001ab60000f1060033b01000cf530010102000e1050032100002eb51000f1050025e52002cf60000be0600156040028e050016754002850400277030001f40000bf640018e300033a610001e430030b400022b500000a500019b05002ba60001210200306250015603001f505000d106001a102002bf40000d1050005742000140300254020012b50000ce53001af40001f1000006a60001ae65000c1050032f500015606000c1040003b510022e30000be6400255030016104001ee050028e04000cf20000b1060022a2000111040024e21000a1020032e42000b10500047420022a610009106002a605000ee04003250400157640012100001f4000025f400003b61002eb20000ee500002743001ef54001d7250011e400005b500010105000f10400053030018e40000e10400081060004100001b6060007106002a6060024404000810500237040006a2000071050029f530025f200016a600016621002ce530001e200024505000fe41000fb6000127540024221000d3500018f100008b50000d760002d7640021a620001732001eb600013e200032e430003b50000d1020015104001e1030022b20002cf620025e4000007430029e51000cf430001f420029b60000c10300184000021b050012a600017505003240300117530000a60001b2210005106002cf500028f05000b104002c7640005105000c6300013e540007b4000141000013404000c6400012104002eb400001f52000da600029e23000f3500004b600025f41000d70400057500024603001c60400107240033a40000f752000ef02001af42000be41001d6040001f530007a5000081040004106002b76400071040014a6000041050028f04002ce63002c406000310600337430003105001976000021060007640001110300021050012623001250300076500001f100033a51000d751001c7260014604001a6030008a3000297640011e65001a1030027b600004a5000101040032732000f1020001e530007351001fe51001b7260016b60001ca21002cb3000296500032f4000011050025e31001b60300135050029621000110400317030030754000b7530028e020016221002d502001da620008b410005104000c6500032f420000106000b705001ee6100001050006b50001e604002460400125060001e10002cf610025f540007a4100166040005b40000a7050012e430033b410015f54002f7400008753000775100277240032f52000ba0400041040029604000b606002c502000bb6200031020028f02000f6230025752000ee02001fe020032f5300076600002104000b103001d100000ce540006b600025f30000c404000fa600031b500012f24000cf5000151000017e30001a221000be65002b505001fe030008b61003310600245000008b2000331050029f61002bb600008103000e5050025e5100254050001f43000c4000032f2000033510001103001ae400017e2000057520027f030006610002a6030030b500032e5300226100024724001ae61001fe4000001040006710003210500107030011f4300311020022710001e1000021360003210400311060012103001aa210032f310017e4000166030007b30002c4050023761003110000301020005350000f10000301060003a2100047520028505002cb40001b2060022b400008a200010f540003751000c505002c330003170400027530033a20000fb400005102002f1060011102002f10500156050000a400033b61002d7540033a60002e106002cb6200331040014a21002ea40002e1050025e420008a51001aa50000f1030028e54000174200255040004102001d6050019704000b703000bb3100156210032f51000ba050007b41001da60002e6100000753000ce20000d3600014605000b6050002103000ef030032f430018f200030f23002c100002e710002c7540032103002da600024a21000bf43003110500284040001e32000510000301050007240000ce10001fa030028f03000725000105000032e300019b60000a1000028e030025e430001e40002b724000110200245060028100001ff500012e610001e50001ee53001f35100046210029b50001ba21002f1040000103000b1020022e20002cf640001e540022b30000b704002bf5400014040025403001ff540018e20003375300233500016b50001340000324000029724001ef62002cf6500124040029f510022b60000140000015020011e60000cf40002d1060025e3000301000001f300012502002d1020001e30001f7510032e410032e20001ab5000327420017e50000ee51001e764001ff03001ee60002a621002b100002d1000030e630006a4000307640000b400003100001d76100072600033103002ce650022f200027754001f4050013e40002ea30000cf10002c10600193050012f40000b2040032e32002c1020004f42001ee63001e40600015050005a4000284000015221001ae430007610002f7500025732000e1000013e500008a310008a50000ce5000077100002f43000bb3200321020007a610033b510008a60000e504002b106001c7250021100002b105002c730001ab400032f100019f0300301040025f420032e54001af650032404001af410019705002ae030007b600008b31000be61002c625002d105002a10200292210001f320013e100022b610025f5200291060006a50001da210032501001ae6000291050003a600032502001a76200001000033a300013f20002475400042210008b400000f430008a40001c625001ef610025f53000c5030021a600014660001d603001fe41000b62100281050017b300006b20001e6030024f64001f50400167640027b40002c5000031b60001b621002c105001a100000ce30000f7600024e04001ae63001a406001e50200271000033b2000296030005760000d1000030b300004a21001af60000010200233600012e510018f300033b310027102003250500246050001f200021b600012b6000271060017405002b1020025e530030f300032e210014221002510500251040012a500029f630030b60001e605000ba03002d7240003a52001ff400025f31001ef600013f54000b20500291020017f40000af030032f210015724002db600032f32001e621001af610025e100028f540007a3000324010030f43000b706001e40500281040029e21002d6040033102000ef500013f500019360002c7240013f400011e420016a210018e500024102003040300241060010b500025e50002d104001a50500127640007a200008610000db6000231060017e10000f7400023102000fe4300087100011f65002b75400321010022106002710500134050025f51002a1000001e52000d70300174000011f400004a60000be040025f43000fa500032e100030103001fb410004b5000251030008b300003e030018e10002c104001db6200117630000e610029e530029754001c10000057400004603
  | 8 => 0x50000000000000e520000e50000040200005030000f410000e400000e310000f540000f3000007520000e51000040500001000000f500000e4200005040000e43000040300007320000f400000f420000f520000f530000f200000e53000010500001040000f310000f510000f4300001030000e3000004000000e410000e2000007420000e3200001020000f100000e5400004040000501000050200005050000e210000f210000f32000040100001010000e10
  | _ => 0
def Z_U (s : ℕ) := bar 54 (Sgen 54 9 xs_U PT_U) NN_U (idxGen NN_U HT_U) id pool_U s
theorem z_U_0 : span (Z_U 0) 0 0 = true := rfl
theorem z_U_1 : span (Z_U 1) 0 0 = true := rfl
theorem z_U_2 : span (Z_U 2) 0 0 = true := rfl
theorem h_U_3_0 : span (Z_U 3) 11 0 = true := by decide +kernel
theorem z_U_3 : span (Z_U 3) 11 0 = true := h_U_3_0
theorem h_U_4_0 : span (Z_U 4) 12 0 = true := by decide +kernel
theorem h_U_4_12 : span (Z_U 4) 12 12 = true := by decide +kernel
theorem h_U_4_24 : span (Z_U 4) 12 24 = true := by decide +kernel
theorem h_U_4_36 : span (Z_U 4) 12 36 = true := by decide +kernel
theorem h_U_4_48 : span (Z_U 4) 12 48 = true := by decide +kernel
theorem h_U_4_60 : span (Z_U 4) 12 60 = true := by decide +kernel
theorem h_U_4_72 : span (Z_U 4) 12 72 = true := by decide +kernel
theorem h_U_4_84 : span (Z_U 4) 7 84 = true := by decide +kernel
theorem z_U_4 : span (Z_U 4) 91 0 = true := (@span_join (Z_U 4) 84 0 7 (@span_join (Z_U 4) 72 0 12 (@span_join (Z_U 4) 60 0 12 (@span_join (Z_U 4) 48 0 12 (@span_join (Z_U 4) 36 0 12 (@span_join (Z_U 4) 24 0 12 (@span_join (Z_U 4) 12 0 12 h_U_4_0 h_U_4_12) h_U_4_24) h_U_4_36) h_U_4_48) h_U_4_60) h_U_4_72) h_U_4_84)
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
theorem h_U_5_576 : span (Z_U 5) 12 576 = true := by decide +kernel
theorem h_U_5_588 : span (Z_U 5) 12 588 = true := by decide +kernel
theorem h_U_5_600 : span (Z_U 5) 12 600 = true := by decide +kernel
theorem h_U_5_612 : span (Z_U 5) 12 612 = true := by decide +kernel
theorem h_U_5_624 : span (Z_U 5) 12 624 = true := by decide +kernel
theorem h_U_5_636 : span (Z_U 5) 2 636 = true := by decide +kernel
theorem z_U_5 : span (Z_U 5) 638 0 = true := (@span_join (Z_U 5) 636 0 2 (@span_join (Z_U 5) 624 0 12 (@span_join (Z_U 5) 612 0 12 (@span_join (Z_U 5) 600 0 12 (@span_join (Z_U 5) 588 0 12 (@span_join (Z_U 5) 576 0 12 (@span_join (Z_U 5) 564 0 12 (@span_join (Z_U 5) 552 0 12 (@span_join (Z_U 5) 540 0 12 (@span_join (Z_U 5) 528 0 12 (@span_join (Z_U 5) 516 0 12 (@span_join (Z_U 5) 504 0 12 (@span_join (Z_U 5) 492 0 12 (@span_join (Z_U 5) 480 0 12 (@span_join (Z_U 5) 468 0 12 (@span_join (Z_U 5) 456 0 12 (@span_join (Z_U 5) 444 0 12 (@span_join (Z_U 5) 432 0 12 (@span_join (Z_U 5) 420 0 12 (@span_join (Z_U 5) 408 0 12 (@span_join (Z_U 5) 396 0 12 (@span_join (Z_U 5) 384 0 12 (@span_join (Z_U 5) 372 0 12 (@span_join (Z_U 5) 360 0 12 (@span_join (Z_U 5) 348 0 12 (@span_join (Z_U 5) 336 0 12 (@span_join (Z_U 5) 324 0 12 (@span_join (Z_U 5) 312 0 12 (@span_join (Z_U 5) 300 0 12 (@span_join (Z_U 5) 288 0 12 (@span_join (Z_U 5) 276 0 12 (@span_join (Z_U 5) 264 0 12 (@span_join (Z_U 5) 252 0 12 (@span_join (Z_U 5) 240 0 12 (@span_join (Z_U 5) 228 0 12 (@span_join (Z_U 5) 216 0 12 (@span_join (Z_U 5) 204 0 12 (@span_join (Z_U 5) 192 0 12 (@span_join (Z_U 5) 180 0 12 (@span_join (Z_U 5) 168 0 12 (@span_join (Z_U 5) 156 0 12 (@span_join (Z_U 5) 144 0 12 (@span_join (Z_U 5) 132 0 12 (@span_join (Z_U 5) 120 0 12 (@span_join (Z_U 5) 108 0 12 (@span_join (Z_U 5) 96 0 12 (@span_join (Z_U 5) 84 0 12 (@span_join (Z_U 5) 72 0 12 (@span_join (Z_U 5) 60 0 12 (@span_join (Z_U 5) 48 0 12 (@span_join (Z_U 5) 36 0 12 (@span_join (Z_U 5) 24 0 12 (@span_join (Z_U 5) 12 0 12 h_U_5_0 h_U_5_12) h_U_5_24) h_U_5_36) h_U_5_48) h_U_5_60) h_U_5_72) h_U_5_84) h_U_5_96) h_U_5_108) h_U_5_120) h_U_5_132) h_U_5_144) h_U_5_156) h_U_5_168) h_U_5_180) h_U_5_192) h_U_5_204) h_U_5_216) h_U_5_228) h_U_5_240) h_U_5_252) h_U_5_264) h_U_5_276) h_U_5_288) h_U_5_300) h_U_5_312) h_U_5_324) h_U_5_336) h_U_5_348) h_U_5_360) h_U_5_372) h_U_5_384) h_U_5_396) h_U_5_408) h_U_5_420) h_U_5_432) h_U_5_444) h_U_5_456) h_U_5_468) h_U_5_480) h_U_5_492) h_U_5_504) h_U_5_516) h_U_5_528) h_U_5_540) h_U_5_552) h_U_5_564) h_U_5_576) h_U_5_588) h_U_5_600) h_U_5_612) h_U_5_624) h_U_5_636)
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
theorem h_U_6_1800 : span (Z_U 6) 9 1800 = true := by decide +kernel
theorem z_U_6 : span (Z_U 6) 1809 0 = true := (@span_join (Z_U 6) 1800 0 9 (@span_join (Z_U 6) 1788 0 12 (@span_join (Z_U 6) 1776 0 12 (@span_join (Z_U 6) 1764 0 12 (@span_join (Z_U 6) 1752 0 12 (@span_join (Z_U 6) 1740 0 12 (@span_join (Z_U 6) 1728 0 12 (@span_join (Z_U 6) 1716 0 12 (@span_join (Z_U 6) 1704 0 12 (@span_join (Z_U 6) 1692 0 12 (@span_join (Z_U 6) 1680 0 12 (@span_join (Z_U 6) 1668 0 12 (@span_join (Z_U 6) 1656 0 12 (@span_join (Z_U 6) 1644 0 12 (@span_join (Z_U 6) 1632 0 12 (@span_join (Z_U 6) 1620 0 12 (@span_join (Z_U 6) 1608 0 12 (@span_join (Z_U 6) 1596 0 12 (@span_join (Z_U 6) 1584 0 12 (@span_join (Z_U 6) 1572 0 12 (@span_join (Z_U 6) 1560 0 12 (@span_join (Z_U 6) 1548 0 12 (@span_join (Z_U 6) 1536 0 12 (@span_join (Z_U 6) 1524 0 12 (@span_join (Z_U 6) 1512 0 12 (@span_join (Z_U 6) 1500 0 12 (@span_join (Z_U 6) 1488 0 12 (@span_join (Z_U 6) 1476 0 12 (@span_join (Z_U 6) 1464 0 12 (@span_join (Z_U 6) 1452 0 12 (@span_join (Z_U 6) 1440 0 12 (@span_join (Z_U 6) 1428 0 12 (@span_join (Z_U 6) 1416 0 12 (@span_join (Z_U 6) 1404 0 12 (@span_join (Z_U 6) 1392 0 12 (@span_join (Z_U 6) 1380 0 12 (@span_join (Z_U 6) 1368 0 12 (@span_join (Z_U 6) 1356 0 12 (@span_join (Z_U 6) 1344 0 12 (@span_join (Z_U 6) 1332 0 12 (@span_join (Z_U 6) 1320 0 12 (@span_join (Z_U 6) 1308 0 12 (@span_join (Z_U 6) 1296 0 12 (@span_join (Z_U 6) 1284 0 12 (@span_join (Z_U 6) 1272 0 12 (@span_join (Z_U 6) 1260 0 12 (@span_join (Z_U 6) 1248 0 12 (@span_join (Z_U 6) 1236 0 12 (@span_join (Z_U 6) 1224 0 12 (@span_join (Z_U 6) 1212 0 12 (@span_join (Z_U 6) 1200 0 12 (@span_join (Z_U 6) 1188 0 12 (@span_join (Z_U 6) 1176 0 12 (@span_join (Z_U 6) 1164 0 12 (@span_join (Z_U 6) 1152 0 12 (@span_join (Z_U 6) 1140 0 12 (@span_join (Z_U 6) 1128 0 12 (@span_join (Z_U 6) 1116 0 12 (@span_join (Z_U 6) 1104 0 12 (@span_join (Z_U 6) 1092 0 12 (@span_join (Z_U 6) 1080 0 12 (@span_join (Z_U 6) 1068 0 12 (@span_join (Z_U 6) 1056 0 12 (@span_join (Z_U 6) 1044 0 12 (@span_join (Z_U 6) 1032 0 12 (@span_join (Z_U 6) 1020 0 12 (@span_join (Z_U 6) 1008 0 12 (@span_join (Z_U 6) 996 0 12 (@span_join (Z_U 6) 984 0 12 (@span_join (Z_U 6) 972 0 12 (@span_join (Z_U 6) 960 0 12 (@span_join (Z_U 6) 948 0 12 (@span_join (Z_U 6) 936 0 12 (@span_join (Z_U 6) 924 0 12 (@span_join (Z_U 6) 912 0 12 (@span_join (Z_U 6) 900 0 12 (@span_join (Z_U 6) 888 0 12 (@span_join (Z_U 6) 876 0 12 (@span_join (Z_U 6) 864 0 12 (@span_join (Z_U 6) 852 0 12 (@span_join (Z_U 6) 840 0 12 (@span_join (Z_U 6) 828 0 12 (@span_join (Z_U 6) 816 0 12 (@span_join (Z_U 6) 804 0 12 (@span_join (Z_U 6) 792 0 12 (@span_join (Z_U 6) 780 0 12 (@span_join (Z_U 6) 768 0 12 (@span_join (Z_U 6) 756 0 12 (@span_join (Z_U 6) 744 0 12 (@span_join (Z_U 6) 732 0 12 (@span_join (Z_U 6) 720 0 12 (@span_join (Z_U 6) 708 0 12 (@span_join (Z_U 6) 696 0 12 (@span_join (Z_U 6) 684 0 12 (@span_join (Z_U 6) 672 0 12 (@span_join (Z_U 6) 660 0 12 (@span_join (Z_U 6) 648 0 12 (@span_join (Z_U 6) 636 0 12 (@span_join (Z_U 6) 624 0 12 (@span_join (Z_U 6) 612 0 12 (@span_join (Z_U 6) 600 0 12 (@span_join (Z_U 6) 588 0 12 (@span_join (Z_U 6) 576 0 12 (@span_join (Z_U 6) 564 0 12 (@span_join (Z_U 6) 552 0 12 (@span_join (Z_U 6) 540 0 12 (@span_join (Z_U 6) 528 0 12 (@span_join (Z_U 6) 516 0 12 (@span_join (Z_U 6) 504 0 12 (@span_join (Z_U 6) 492 0 12 (@span_join (Z_U 6) 480 0 12 (@span_join (Z_U 6) 468 0 12 (@span_join (Z_U 6) 456 0 12 (@span_join (Z_U 6) 444 0 12 (@span_join (Z_U 6) 432 0 12 (@span_join (Z_U 6) 420 0 12 (@span_join (Z_U 6) 408 0 12 (@span_join (Z_U 6) 396 0 12 (@span_join (Z_U 6) 384 0 12 (@span_join (Z_U 6) 372 0 12 (@span_join (Z_U 6) 360 0 12 (@span_join (Z_U 6) 348 0 12 (@span_join (Z_U 6) 336 0 12 (@span_join (Z_U 6) 324 0 12 (@span_join (Z_U 6) 312 0 12 (@span_join (Z_U 6) 300 0 12 (@span_join (Z_U 6) 288 0 12 (@span_join (Z_U 6) 276 0 12 (@span_join (Z_U 6) 264 0 12 (@span_join (Z_U 6) 252 0 12 (@span_join (Z_U 6) 240 0 12 (@span_join (Z_U 6) 228 0 12 (@span_join (Z_U 6) 216 0 12 (@span_join (Z_U 6) 204 0 12 (@span_join (Z_U 6) 192 0 12 (@span_join (Z_U 6) 180 0 12 (@span_join (Z_U 6) 168 0 12 (@span_join (Z_U 6) 156 0 12 (@span_join (Z_U 6) 144 0 12 (@span_join (Z_U 6) 132 0 12 (@span_join (Z_U 6) 120 0 12 (@span_join (Z_U 6) 108 0 12 (@span_join (Z_U 6) 96 0 12 (@span_join (Z_U 6) 84 0 12 (@span_join (Z_U 6) 72 0 12 (@span_join (Z_U 6) 60 0 12 (@span_join (Z_U 6) 48 0 12 (@span_join (Z_U 6) 36 0 12 (@span_join (Z_U 6) 24 0 12 (@span_join (Z_U 6) 12 0 12 h_U_6_0 h_U_6_12) h_U_6_24) h_U_6_36) h_U_6_48) h_U_6_60) h_U_6_72) h_U_6_84) h_U_6_96) h_U_6_108) h_U_6_120) h_U_6_132) h_U_6_144) h_U_6_156) h_U_6_168) h_U_6_180) h_U_6_192) h_U_6_204) h_U_6_216) h_U_6_228) h_U_6_240) h_U_6_252) h_U_6_264) h_U_6_276) h_U_6_288) h_U_6_300) h_U_6_312) h_U_6_324) h_U_6_336) h_U_6_348) h_U_6_360) h_U_6_372) h_U_6_384) h_U_6_396) h_U_6_408) h_U_6_420) h_U_6_432) h_U_6_444) h_U_6_456) h_U_6_468) h_U_6_480) h_U_6_492) h_U_6_504) h_U_6_516) h_U_6_528) h_U_6_540) h_U_6_552) h_U_6_564) h_U_6_576) h_U_6_588) h_U_6_600) h_U_6_612) h_U_6_624) h_U_6_636) h_U_6_648) h_U_6_660) h_U_6_672) h_U_6_684) h_U_6_696) h_U_6_708) h_U_6_720) h_U_6_732) h_U_6_744) h_U_6_756) h_U_6_768) h_U_6_780) h_U_6_792) h_U_6_804) h_U_6_816) h_U_6_828) h_U_6_840) h_U_6_852) h_U_6_864) h_U_6_876) h_U_6_888) h_U_6_900) h_U_6_912) h_U_6_924) h_U_6_936) h_U_6_948) h_U_6_960) h_U_6_972) h_U_6_984) h_U_6_996) h_U_6_1008) h_U_6_1020) h_U_6_1032) h_U_6_1044) h_U_6_1056) h_U_6_1068) h_U_6_1080) h_U_6_1092) h_U_6_1104) h_U_6_1116) h_U_6_1128) h_U_6_1140) h_U_6_1152) h_U_6_1164) h_U_6_1176) h_U_6_1188) h_U_6_1200) h_U_6_1212) h_U_6_1224) h_U_6_1236) h_U_6_1248) h_U_6_1260) h_U_6_1272) h_U_6_1284) h_U_6_1296) h_U_6_1308) h_U_6_1320) h_U_6_1332) h_U_6_1344) h_U_6_1356) h_U_6_1368) h_U_6_1380) h_U_6_1392) h_U_6_1404) h_U_6_1416) h_U_6_1428) h_U_6_1440) h_U_6_1452) h_U_6_1464) h_U_6_1476) h_U_6_1488) h_U_6_1500) h_U_6_1512) h_U_6_1524) h_U_6_1536) h_U_6_1548) h_U_6_1560) h_U_6_1572) h_U_6_1584) h_U_6_1596) h_U_6_1608) h_U_6_1620) h_U_6_1632) h_U_6_1644) h_U_6_1656) h_U_6_1668) h_U_6_1680) h_U_6_1692) h_U_6_1704) h_U_6_1716) h_U_6_1728) h_U_6_1740) h_U_6_1752) h_U_6_1764) h_U_6_1776) h_U_6_1788) h_U_6_1800)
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
theorem h_U_7_1104 : span (Z_U 7) 5 1104 = true := by decide +kernel
theorem z_U_7 : span (Z_U 7) 1109 0 = true := (@span_join (Z_U 7) 1104 0 5 (@span_join (Z_U 7) 1092 0 12 (@span_join (Z_U 7) 1080 0 12 (@span_join (Z_U 7) 1068 0 12 (@span_join (Z_U 7) 1056 0 12 (@span_join (Z_U 7) 1044 0 12 (@span_join (Z_U 7) 1032 0 12 (@span_join (Z_U 7) 1020 0 12 (@span_join (Z_U 7) 1008 0 12 (@span_join (Z_U 7) 996 0 12 (@span_join (Z_U 7) 984 0 12 (@span_join (Z_U 7) 972 0 12 (@span_join (Z_U 7) 960 0 12 (@span_join (Z_U 7) 948 0 12 (@span_join (Z_U 7) 936 0 12 (@span_join (Z_U 7) 924 0 12 (@span_join (Z_U 7) 912 0 12 (@span_join (Z_U 7) 900 0 12 (@span_join (Z_U 7) 888 0 12 (@span_join (Z_U 7) 876 0 12 (@span_join (Z_U 7) 864 0 12 (@span_join (Z_U 7) 852 0 12 (@span_join (Z_U 7) 840 0 12 (@span_join (Z_U 7) 828 0 12 (@span_join (Z_U 7) 816 0 12 (@span_join (Z_U 7) 804 0 12 (@span_join (Z_U 7) 792 0 12 (@span_join (Z_U 7) 780 0 12 (@span_join (Z_U 7) 768 0 12 (@span_join (Z_U 7) 756 0 12 (@span_join (Z_U 7) 744 0 12 (@span_join (Z_U 7) 732 0 12 (@span_join (Z_U 7) 720 0 12 (@span_join (Z_U 7) 708 0 12 (@span_join (Z_U 7) 696 0 12 (@span_join (Z_U 7) 684 0 12 (@span_join (Z_U 7) 672 0 12 (@span_join (Z_U 7) 660 0 12 (@span_join (Z_U 7) 648 0 12 (@span_join (Z_U 7) 636 0 12 (@span_join (Z_U 7) 624 0 12 (@span_join (Z_U 7) 612 0 12 (@span_join (Z_U 7) 600 0 12 (@span_join (Z_U 7) 588 0 12 (@span_join (Z_U 7) 576 0 12 (@span_join (Z_U 7) 564 0 12 (@span_join (Z_U 7) 552 0 12 (@span_join (Z_U 7) 540 0 12 (@span_join (Z_U 7) 528 0 12 (@span_join (Z_U 7) 516 0 12 (@span_join (Z_U 7) 504 0 12 (@span_join (Z_U 7) 492 0 12 (@span_join (Z_U 7) 480 0 12 (@span_join (Z_U 7) 468 0 12 (@span_join (Z_U 7) 456 0 12 (@span_join (Z_U 7) 444 0 12 (@span_join (Z_U 7) 432 0 12 (@span_join (Z_U 7) 420 0 12 (@span_join (Z_U 7) 408 0 12 (@span_join (Z_U 7) 396 0 12 (@span_join (Z_U 7) 384 0 12 (@span_join (Z_U 7) 372 0 12 (@span_join (Z_U 7) 360 0 12 (@span_join (Z_U 7) 348 0 12 (@span_join (Z_U 7) 336 0 12 (@span_join (Z_U 7) 324 0 12 (@span_join (Z_U 7) 312 0 12 (@span_join (Z_U 7) 300 0 12 (@span_join (Z_U 7) 288 0 12 (@span_join (Z_U 7) 276 0 12 (@span_join (Z_U 7) 264 0 12 (@span_join (Z_U 7) 252 0 12 (@span_join (Z_U 7) 240 0 12 (@span_join (Z_U 7) 228 0 12 (@span_join (Z_U 7) 216 0 12 (@span_join (Z_U 7) 204 0 12 (@span_join (Z_U 7) 192 0 12 (@span_join (Z_U 7) 180 0 12 (@span_join (Z_U 7) 168 0 12 (@span_join (Z_U 7) 156 0 12 (@span_join (Z_U 7) 144 0 12 (@span_join (Z_U 7) 132 0 12 (@span_join (Z_U 7) 120 0 12 (@span_join (Z_U 7) 108 0 12 (@span_join (Z_U 7) 96 0 12 (@span_join (Z_U 7) 84 0 12 (@span_join (Z_U 7) 72 0 12 (@span_join (Z_U 7) 60 0 12 (@span_join (Z_U 7) 48 0 12 (@span_join (Z_U 7) 36 0 12 (@span_join (Z_U 7) 24 0 12 (@span_join (Z_U 7) 12 0 12 h_U_7_0 h_U_7_12) h_U_7_24) h_U_7_36) h_U_7_48) h_U_7_60) h_U_7_72) h_U_7_84) h_U_7_96) h_U_7_108) h_U_7_120) h_U_7_132) h_U_7_144) h_U_7_156) h_U_7_168) h_U_7_180) h_U_7_192) h_U_7_204) h_U_7_216) h_U_7_228) h_U_7_240) h_U_7_252) h_U_7_264) h_U_7_276) h_U_7_288) h_U_7_300) h_U_7_312) h_U_7_324) h_U_7_336) h_U_7_348) h_U_7_360) h_U_7_372) h_U_7_384) h_U_7_396) h_U_7_408) h_U_7_420) h_U_7_432) h_U_7_444) h_U_7_456) h_U_7_468) h_U_7_480) h_U_7_492) h_U_7_504) h_U_7_516) h_U_7_528) h_U_7_540) h_U_7_552) h_U_7_564) h_U_7_576) h_U_7_588) h_U_7_600) h_U_7_612) h_U_7_624) h_U_7_636) h_U_7_648) h_U_7_660) h_U_7_672) h_U_7_684) h_U_7_696) h_U_7_708) h_U_7_720) h_U_7_732) h_U_7_744) h_U_7_756) h_U_7_768) h_U_7_780) h_U_7_792) h_U_7_804) h_U_7_816) h_U_7_828) h_U_7_840) h_U_7_852) h_U_7_864) h_U_7_876) h_U_7_888) h_U_7_900) h_U_7_912) h_U_7_924) h_U_7_936) h_U_7_948) h_U_7_960) h_U_7_972) h_U_7_984) h_U_7_996) h_U_7_1008) h_U_7_1020) h_U_7_1032) h_U_7_1044) h_U_7_1056) h_U_7_1068) h_U_7_1080) h_U_7_1092) h_U_7_1104)
theorem h_U_8_0 : span (Z_U 8) 12 0 = true := by decide +kernel
theorem h_U_8_12 : span (Z_U 8) 12 12 = true := by decide +kernel
theorem h_U_8_24 : span (Z_U 8) 12 24 = true := by decide +kernel
theorem h_U_8_36 : span (Z_U 8) 12 36 = true := by decide +kernel
theorem h_U_8_48 : span (Z_U 8) 4 48 = true := by decide +kernel
theorem z_U_8 : span (Z_U 8) 52 0 = true := (@span_join (Z_U 8) 48 0 4 (@span_join (Z_U 8) 36 0 12 (@span_join (Z_U 8) 24 0 12 (@span_join (Z_U 8) 12 0 12 h_U_8_0 h_U_8_12) h_U_8_24) h_U_8_36) h_U_8_48)
theorem h_U_9_0 : span (Z_U 9) 1 0 = true := by decide +kernel
theorem z_U_9 : span (Z_U 9) 1 0 = true := h_U_9_0
theorem base_U : ∀ s : ℕ, HasCircuitSize 6 f_U s → 10 ≤ s := by
  refine prove_base 6 54 9 f_U rows_U xs_U pool_U NN_U HT_U PT_U
    ⟨pt 6 0, pt 6 5, by decide +kernel⟩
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

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 14]⟩], 15⟩

end PEqualNP.Outside.V_meta_78388__k10

theorem PEqualNP.Outside.V_meta_78388__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835175424944352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835175424944352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_78388__k10.C, by simp [PEqualNP.Outside.V_meta_78388__k10.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_78388__k10.Leaf927.base_U⟩
