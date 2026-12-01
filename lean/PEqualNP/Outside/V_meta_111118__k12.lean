import PEqualNP.Defs

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.V_meta_111118__k12_aux

namespace Leaf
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
    (ori : List Nat → List Nat) (pool : Nat → List Nat → Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scoreCheck k s zs (pool s zs)) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scoreCheck k s zs (pool s zs)) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scoreCheck_no hz (pool s zs), Bool.not_false, Bool.true_and, found]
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

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := PT s j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  HT s (hk zs)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs : List ℕ) (pool : Nat → List Nat → Nat)
    (NN : Nat → Nat) (HT PT : Nat → Nat → Nat)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen HT) id pool s i = true) :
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

namespace ZeroZero
def target : BFn 5 := fun x => (4276920320 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows : List Nat := [2, 3, 5, 5, 6, 7, 7, 9, 9, 10, 11, 11, 12, 12, 14, 14, 16, 17, 17, 17, 20, 20, 20, 24, 24, 24, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 14, 14, 14, 14, 14, 17, 17, 17, 20, 20, 20, 24, 24, 24, 18, 19, 13, 21, 22, 15, 23, 13, 25, 26, 15, 27, 13, 28, 15, 30, 18, 19, 21, 25, 21, 22, 28, 25, 26, 28, 13, 18, 21, 25, 28, 13, 18, 21, 25, 28, 13, 18, 21, 25, 28, 13, 18, 28, 13, 18, 25, 13, 18, 21]
def roots : List Nat := [0xb4b5ad27977b80e0ffc0e0dee, 0x49084248f39cc01fffc00ce73, 0xa6d6b59d3d3f071f07c70f07c, 0x36e739f23fe9381ff8380ff80, 0xdb7bdeffead6ffe0003ff0000]

def count : Nat → Nat
  | 7 => 1
  | 6 => 37
  | 5 => 61
  | 4 => 7
  | _ => 0

def parents_6 (i : Nat) : Nat := fld 0x103e42e40503504e01f02000101e02500e41e23f03403e03f23102f43f01404f40402f42100a41f41f13e13104e43400502e21f21401501 12 i

def parents_5 (i : Nat) : Nat := fld 0x60354cc1ca40628c9d1037040d42211c40d22042c400f6042dc80b1021dc8172046cc8593401c404b1014880c121070000d2034c40cf2056cc0d42033c80d930556904c1032c41130004c408f2211c412033034815220518c84b73034811933078810c00030404b0003c810d2216e94553211c000710262948bb045589006021a8c4c1022c40d8340 18 i

def parents_4 (i : Nat) : Nat := fld 0x63311484ca20344884634150cc62221 18 i

def parents : Nat → Nat → Nat
  | 6 => parents_6
  | 5 => parents_5
  | 4 => parents_4
  | _ => fun _ => 0

def displacements_7 (i : Nat) : Nat := fld 0x0 1 i

def displacements_6 (i : Nat) : Nat := fld 0x1d0000106001840 5 i

def displacements_5 (i : Nat) : Nat := fld 0x13722a345050126000022 4 i

def displacements_4 (i : Nat) : Nat := fld 0x55 3 i

def displacements : Nat → Nat → Nat
  | 7 => displacements_7
  | 6 => displacements_6
  | 5 => displacements_5
  | 4 => displacements_4
  | _ => fun _ => 0

def slots_7 (i : Nat) : Nat := fld 0x0 1 i

def slots_6 (i : Nat) : Nat := fld 0x1078015c4407404e10005170623080cd39910000a4828095986cf9231807c01da00000b015 6 i

def slots_5 (i : Nat) : Nat := fld 0x11b9dcd77c048c008e00ac0a61949ec17ad9a7d8088001a52a0fc0006c0b300284c057ad5800092036f8f1187c8f40228b396100705640d37000e40 6 i

def slots_4 (i : Nat) : Nat := fld 0xb028c22 3 i

def slots : Nat → Nat → Nat
  | 7 => slots_7
  | 6 => slots_6
  | 5 => slots_5
  | 4 => slots_4
  | _ => fun _ => 0

def lookup (s hash : Nat) : Nat :=
  let (b, m) : Nat × Nat := match s with
    | 7 => (1, 2)
    | 6 => (13, 49)
    | 5 => (21, 80)
    | 4 => (3, 10)
    | _ => (1, 1)
  let q := hash / b
  slots s ((q + displacements s (hash % b) * (1 + q / m % 13)) % m)

def gradeDisp_5 (i : Nat) : Nat := fld 0x44c60bd2b48a8762488480010006348184182605049d1580028320181802e98301944888a2284602180800060304010a42318400 5 i

def gradeDisp_4 (i : Nat) : Nat := fld 0x103201010e288143681a00802003861200052002778e08 5 i

def gradeDisp_3 (i : Nat) : Nat := fld 0xd881 3 i

def gradeDisp : Nat → Nat → Nat
  | 5 => gradeDisp_5
  | 4 => gradeDisp_4
  | 3 => gradeDisp_3
  | _ => fun _ => 0

def gradeCodes_5_block : Nat → Nat
  | 0 => 0x3103101120030002000100131300303102310001303310503316311310023003330010301333003320403000235100000303033003300000003303003000311003004033310041003030006030333002
  | 1 => 0x330233332033301330340431000302003000210303022310331322030311300032200031083011150203003200002130331301023072300030130010003233110303010313010000103333320053311
  | 2 => 0x30
  | _ => 0
def gradeCodes_5 (i : Nat) : Nat := fld (gradeCodes_5_block (i / 160)) 4 (i % 160)

def gradeCodes_4 (i : Nat) : Nat := fld 0x8924804000800200200ba010c02002000400090400820002022c804800008022104200200000b010202000200608402503200400 3 i

def gradeCodes_3 (i : Nat) : Nat := fld 0x516001516116 2 i

def gradeCodes : Nat → Nat → Nat
  | 5 => gradeCodes_5
  | 4 => gradeCodes_4
  | 3 => gradeCodes_3
  | _ => fun _ => 0

def valueCode : Nat → Nat
  | 0 => 0x44050283a0d035
  | 1 => 0x5c0a0383f0d03a
  | 2 => 0x500e014350d03f
  | 3 => 0x501105c3f0e835
  | 4 => 0x28050443a0d434
  | 5 => 0x38050503f0d434
  | 6 => 0x5c0c0283b0d03f
  | 7 => 0x5005038360d035
  | 8 => 0x500c014360d03f
  | _ => 0

def selectedHint (s : Nat) (ws : List Nat) : Nat :=
  let (b, m) : Nat × Nat := match s with
    | 5 => (83, 323)
    | 4 => (37, 145)
    | 3 => (6, 25)
    | _ => (1, 1)
  let h := hk ws
  let q := h / b
  valueCode (gradeCodes s ((q + gradeDisp s (h % b) * (1 + q / m % 13)) % m))

def hint (s : Nat) (ws : List Nat) : Nat := if ws.length = s + 1 then selectedHint s ws else 0

def checks (s : Nat) := bar 50 (Sgen 50 7 roots parents) count (idxGen lookup) id hint s
lemma entire0 : span (checks 0) 0 0 = true := rfl

lemma entire1 : span (checks 1) 0 0 = true := rfl

lemma entire2 : span (checks 2) 0 0 = true := rfl

lemma entire3 : span (checks 3) 0 0 = true := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block4_0 : span (checks 4) 7 0 = true := by decide +kernel

lemma entire4 : span (checks 4) 7 0 = true := block4_0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_0 : span (checks 5) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_12 : span (checks 5) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_24 : span (checks 5) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_36 : span (checks 5) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_48 : span (checks 5) 12 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_60 : span (checks 5) 1 60 = true := by decide +kernel

lemma entire5 : span (checks 5) 61 0 = true := (@span_join (checks 5) 36 0 25 (@span_join (checks 5) 12 0 24 block5_0 (@span_join (checks 5) 12 12 12 block5_12 block5_24)) (@span_join (checks 5) 12 36 13 block5_36 (@span_join (checks 5) 12 48 1 block5_48 block5_60)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_0 : span (checks 6) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_12 : span (checks 6) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_24 : span (checks 6) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_36 : span (checks 6) 1 36 = true := by decide +kernel

lemma entire6 : span (checks 6) 37 0 = true := (@span_join (checks 6) 24 0 13 (@span_join (checks 6) 12 0 12 block6_0 block6_12) (@span_join (checks 6) 12 24 1 block6_24 block6_36))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_0 : span (checks 7) 1 0 = true := by decide +kernel

lemma entire7 : span (checks 7) 1 0 = true := block7_0

set_option maxRecDepth 80000 in
set_option maxHeartbeats 2000000 in
theorem lower : ∀ s : Nat, HasCircuitSize 5 target s → 8 ≤ s := by
  refine prove_base 5 50 7 target rows roots hint count lookup parents
    ⟨pt 5 0, pt 5 13, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok entire0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire7 i (Nat.zero_le i) hi)

end ZeroZero

namespace ZeroOne
def target : BFn 5 := fun x => (4276936704 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows : List Nat := [2, 3, 5, 5, 6, 6, 7, 7, 9, 9, 10, 10, 11, 11, 12, 12, 12, 16, 17, 17, 17, 20, 20, 20, 24, 24, 24, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 12, 12, 12, 17, 17, 17, 17, 20, 20, 20, 20, 24, 24, 24, 24, 18, 19, 13, 21, 14, 22, 15, 23, 13, 25, 14, 26, 15, 27, 13, 14, 28, 18, 19, 21, 25, 21, 22, 28, 25, 26, 28, 13, 14, 18, 21, 25, 28, 13, 14, 18, 21, 25, 28, 18, 21, 25, 13, 14, 18, 28, 13, 14, 18, 25, 13, 14, 18, 21]
def roots : List Nat := [0x991ccb24f1cf3803c7ff81c33ce, 0x666230c91af3cc0007ff8003cf3, 0xb3b55d73a757f03c381f8e1c0fc, 0x3bb99e7e47fd53c03fe0701ff00, 0xcccfe79ffcaaafffc0007fe0000]

def count : Nat → Nat
  | 7 => 1
  | 6 => 37
  | 5 => 52
  | 4 => 4
  | 3 => 1
  | _ => 0

def parents_6 (i : Nat) : Nat := fld 0xf20f13f40103101100403500404000e42400e23e20501e01e13f21402e40e03504401104e43e21f23f03102701f01f42f41503f43502e41 12 i

def parents_5 (i : Nat) : Nat := fld 0x8811b1036c404810462948710450cc1b10000c40920444c8403313441077133440822031c408d10108884960434001f7012ccc10a412880e42042040c81025cc0c71001c40c710100d00ca511ec84810114810a221148860a0120000630214816010358809f1031480d033000c15f10100cc02205 18 i

def parents_4 (i : Nat) : Nat := fld 0xd9818ccc5c4253331 17 i

def parents_3 (i : Nat) : Nat := fld 0x1302 13 i

def parents : Nat → Nat → Nat
  | 6 => parents_6
  | 5 => parents_5
  | 4 => parents_4
  | 3 => parents_3
  | _ => fun _ => 0

def displacements_7 (i : Nat) : Nat := fld 0x0 1 i

def displacements_6 (i : Nat) : Nat := fld 0x1c07130e30119 4 i

def displacements_5 (i : Nat) : Nat := fld 0xb3034a5004610844048402 5 i

def displacements_4 (i : Nat) : Nat := fld 0x0 1 i

def displacements_3 (i : Nat) : Nat := fld 0x0 1 i

def displacements : Nat → Nat → Nat
  | 7 => displacements_7
  | 6 => displacements_6
  | 5 => displacements_5
  | 4 => displacements_4
  | 3 => displacements_3
  | _ => fun _ => 0

def slots_7 (i : Nat) : Nat := fld 0x0 1 i

def slots_6 (i : Nat) : Nat := fld 0x400b0113d24c06ca6405801a120050701c01f00331738160d4207a274009502324015a900 6 i

def slots_5 (i : Nat) : Nat := fld 0x10572500029a27cf199a00544226000c02db065a22cf38001f0045caadd2304cd0258e404086a0120000006ee01e64062f007703 6 i

def slots_4 (i : Nat) : Nat := fld 0xe4 2 i

def slots_3 (i : Nat) : Nat := fld 0x0 1 i

def slots : Nat → Nat → Nat
  | 7 => slots_7
  | 6 => slots_6
  | 5 => slots_5
  | 4 => slots_4
  | 3 => slots_3
  | _ => fun _ => 0

def lookup (s hash : Nat) : Nat :=
  let (b, m) : Nat × Nat := match s with
    | 7 => (1, 2)
    | 6 => (13, 49)
    | 5 => (18, 69)
    | 4 => (2, 7)
    | 3 => (1, 2)
    | _ => (1, 1)
  let q := hash / b
  slots s ((q + displacements s (hash % b) * (1 + q / m % 13)) % m)

def gradeDisp_5 (i : Nat) : Nat := fld 0x18274419000139100d04e0423c60454002010462020002c640050131488110104a2872830c20032940020c71010800da0411800410c51800cd080205140 6 i

def gradeDisp_4 (i : Nat) : Nat := fld 0x6048842f840060200185001c60102280011a3c0000004481 7 i

def gradeDisp_3 (i : Nat) : Nat := fld 0x20 3 i

def gradeDisp_2 (i : Nat) : Nat := fld 0x0 1 i

def gradeDisp : Nat → Nat → Nat
  | 5 => gradeDisp_5
  | 4 => gradeDisp_4
  | 3 => gradeDisp_3
  | 2 => gradeDisp_2
  | _ => fun _ => 0

def gradeCodes_5_block : Nat → Nat
  | 0 => 0x12040000000052000c001800300100828b0400880194090c940001220228920808000300002800000800800868000220120862800409000040008b
  | 1 => 0x4000002400800004040800c00b0400800400c00880010000500480050000010082082000480006080180006c00400d920860024008280024800000a
  | _ => 0
def gradeCodes_5 (i : Nat) : Nat := fld (gradeCodes_5_block (i / 160)) 3 (i % 160)

def gradeCodes_4 (i : Nat) : Nat := fld 0x2c800b4492080002402000c82402080200002080482092490042030090492492480014092c8000000 3 i

def gradeCodes_3 (i : Nat) : Nat := fld 0x200 1 i

def gradeCodes_2 (i : Nat) : Nat := fld 0x0 1 i

def gradeCodes : Nat → Nat → Nat
  | 5 => gradeCodes_5
  | 4 => gradeCodes_4
  | 3 => gradeCodes_3
  | 2 => gradeCodes_2
  | _ => fun _ => 0

def valueCode : Nat → Nat
  | 0 => 0x540e018390e046
  | 1 => 0x380c060460d83a
  | 2 => 0x4806030360e039
  | 3 => 0x6012054460e43f
  | 4 => 0x5406038460e039
  | 5 => 0x30060483f0e438
  | _ => 0

def selectedHint (s : Nat) (ws : List Nat) : Nat :=
  let (b, m) : Nat × Nat := match s with
    | 5 => (82, 319)
    | 4 => (28, 108)
    | 3 => (3, 13)
    | 2 => (1, 2)
    | _ => (1, 1)
  let h := hk ws
  let q := h / b
  valueCode (gradeCodes s ((q + gradeDisp s (h % b) * (1 + q / m % 13)) % m))

def hint (s : Nat) (ws : List Nat) : Nat := if ws.length = s + 1 then selectedHint s ws else 0

def checks (s : Nat) := bar 54 (Sgen 54 7 roots parents) count (idxGen lookup) id hint s
lemma entire0 : span (checks 0) 0 0 = true := rfl

lemma entire1 : span (checks 1) 0 0 = true := rfl

lemma entire2 : span (checks 2) 0 0 = true := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block3_0 : span (checks 3) 1 0 = true := by decide +kernel

lemma entire3 : span (checks 3) 1 0 = true := block3_0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block4_0 : span (checks 4) 4 0 = true := by decide +kernel

lemma entire4 : span (checks 4) 4 0 = true := block4_0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_0 : span (checks 5) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_12 : span (checks 5) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_24 : span (checks 5) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_36 : span (checks 5) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_48 : span (checks 5) 4 48 = true := by decide +kernel

lemma entire5 : span (checks 5) 52 0 = true := (@span_join (checks 5) 24 0 28 (@span_join (checks 5) 12 0 12 block5_0 block5_12) (@span_join (checks 5) 12 24 16 block5_24 (@span_join (checks 5) 12 36 4 block5_36 block5_48)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_0 : span (checks 6) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_12 : span (checks 6) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_24 : span (checks 6) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_36 : span (checks 6) 1 36 = true := by decide +kernel

lemma entire6 : span (checks 6) 37 0 = true := (@span_join (checks 6) 24 0 13 (@span_join (checks 6) 12 0 12 block6_0 block6_12) (@span_join (checks 6) 12 24 1 block6_24 block6_36))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_0 : span (checks 7) 1 0 = true := by decide +kernel

lemma entire7 : span (checks 7) 1 0 = true := block7_0

set_option maxRecDepth 80000 in
set_option maxHeartbeats 2000000 in
theorem lower : ∀ s : Nat, HasCircuitSize 5 target s → 8 ≤ s := by
  refine prove_base 5 54 7 target rows roots hint count lookup parents
    ⟨pt 5 0, pt 5 13, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok entire0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire7 i (Nat.zero_le i) hi)

end ZeroOne

namespace One
def target : BFn 6 := fun x => (18446459235437903872 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows : List Nat := [4, 5, 6, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 28, 28, 28, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 48, 48, 48, 48, 15, 15, 15, 15, 15, 15, 15, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 28, 28, 28, 28, 28, 28, 35, 35, 35, 35, 35, 35, 35, 41, 41, 41, 41, 41, 41, 41, 48, 48, 48, 48, 36, 37, 38, 39, 26, 42, 27, 43, 44, 29, 45, 30, 46, 31, 47, 49, 26, 50, 27, 51, 52, 29, 53, 30, 54, 31, 55, 26, 56, 27, 29, 57, 29, 30, 60, 36, 37, 49, 38, 42, 50, 39, 43, 51, 42, 44, 56, 43, 45, 57, 49, 50, 52, 56, 26, 29, 36, 42, 49, 50, 56, 26, 29, 36, 42, 49, 50, 56, 26, 36, 42, 49, 50, 56, 26, 36, 42, 49, 50, 56, 26, 29, 36, 42, 49, 50, 56, 26, 29, 36, 42, 49, 50, 56, 26, 29, 36, 42]
def roots : List Nat := [0x224488209121e38c799b39b283fff03ffffc38e30e66ce6ca, 0x952a55554a9227f08be3de3f0007f000fffc00fc0078f78fc, 0x60c1820830644897d1fc1fc3c0000fc0fffc0000707f07f0f, 0xb972e5965cb8fd21fea95ffc03f80fff01fc3f007f8007ff0, 0x3e7cf9e79f3f9249ffffea943c000ffffe03c0007ffff8000, 0xcf9f3efbe7cfffff2556b56bfffff0000003ffff800000000]

def count : Nat → Nat
  | 9 => 1
  | 8 => 51
  | 7 => 872
  | 6 => 820
  | 5 => 41
  | 4 => 1
  | _ => 0

def parents_8 (i : Nat) : Nat := fld 0xe24f32f31403e12f10102101400e31b10f54e50e32502e54f34e30f51e34000504501405e14f20e52e40500f40402105f12505a40401100503f50f30f53f52e10f24104e20404f14103e51e53 12 i

def parents_7_block : Nat → Nat
  | 0 => 0x71c164b4176d44e40135c0824010585896210ec8ebe2414402cf302000187509d8199100c18105b303584c5721a3c12bf32169882b2159c19ab4062d004b401b9069704369482f540b946cf3206c4dfb50358500b433bc04d10262c193e30b100d3f30058186f5222d806e021c400c1023bc12cf01bacc1da510940cba210b9506b01a38924a3131c1a8e5072d05da01469407a501bc0a3b60ad00e2a040389a060518000b106a3cc8500035c56cf0281819c7029d8115a601ed09c6134f880640039810360168cc2cf21b6902910005c849703298106502438c0ef027180d6604a28c45a6101c1a4605afc0a1b5056940d612404006e03a3cc6be30284086405029011b602440a8f0268405c712a100c7a211bcc42f521b94ccb411bd417102358543000618588106a3848ca61b3940650169cc0c10154408d61036d8222040dc0c2e5008001f7032a81871062e946bf50cad0016033b81316062c404100000000250414c868400
  | 1 => 0x2ecc4e50159c088b30069442500410147102318150f504388646032040926043901567055ed04ee144394c2e23410016b318ec84a704c580cee524fc056a511b80471042a8155a2149c10e4004841aeb60544050b202ad0c9b4344405aa401840dc2021440a72040bc842f2061d002e04818110f4022c846f0392900132110412e7302881167032a80d040372980610216940510339009ca022dc129b212d812bf011ed0c6e50a1812ce040b8c16b0131c0d01053c4180b211bc047b500c814e1051040c360468d011a4046d010f20b84006401a4c10c603af808c0000c4103a6006c84720386d82060343cc09a211b90a1b30b580dfa6129c550f231ac8566056acc05b310840cb000bad40d10641414ef121690306050c409db6160d406e041b9446e43394169713328841104004151a307ec85710054400060369d004b32569028e3016d00362139c0421021940dda6196c842e2091854110100411830622d00a0003e9489000
  | 2 => 0xc4054a6076d8046023940036036ad4047023440c21043bc0c2e314390817033ec093e413b8c516020e8841106004190f51258197a614390e4705090117b503bd5117135a984ee327ed823b404f916ce3016c81da414a98622034140d0e519c814db10ae80516103940a4b603b950db321bd0d3000304005a306181a5b309c80d0f4196d81aa500bc917b304d416be503bcd0ee02718082f503041117021ed8215003b81535025ed001b5035c165b503dc0d9a41288186f42a040183030441401015e94510002c41003034f89464043040d6a417d8913f3145852d6057ed027a0443d493e5148401d7051b88c2e3443904ef514d406110031884b1034fd44ee341e980b60335c528f50108096a0106c413e012841491011d80ce0000c80e5a40a6c12eb407e9406f210bcc18b0365816760541404cb310b80413038cc84e5042040df721328109a0372d0134039ad00533016d40a1044140a8e02244111710c4402bf0435c4d8340
  | 3 => 0x43d09910360412970366980c204439425b405c40cef31410104b6075815b602529013f40a1401db3258408e403b3c10a1005440c3a057c4029b034388c06162880dcb120440141003b8484a6092c046f541bd4dbb328a982cf501e945ab234c40c3100cad804b5025c159b31018152b6262d0d66030bd45410361c197b318ed41f7251b885660671c416b212e9815b312dc15a1004c408b10221c853f201c4053e504840476217b8c2260301c851104804012605af8048a402981581003ed8134017580cb7034980d4b321294276034840a510074c090e4031811110386984da10284053e420bd4dd7034ec8451059e814da6020401262522d40031076c0817040bc0501033c40f160445c5916120d8153e430dc14e1020b8867a03b4400410061c0e6b3016d04070301c150e20a4c0e6b604d40d010245858f1000bcd12b238a80ce1010dc11ab6046cc9d60402c817b60344104a30918093f4598402ce02a3812bf3051c098b50
  | 4 => 0x900c97043d80dca4135c423100c8401c31290404a70308416310516c8671044040464029840c3b6091c0daa52944105a5171c0c6101669001102004085101729022105568c0f70236cc0a7069040c4a0235816310494c84aa04104093e350bc1057300bc8e2100a38c52a214981825058dc84ee038841065044fd0ca6033690096049ed0e9b60844126b3196d0dcb601e9000b0346d400b409c8183a1392982010416d80310392cc83a037c4163b435e942260475809c6058440c2a410900a4a0186d013f4208405e10272d862b430698d34040298df104c040011030040dd1043b805d7044f88dc6102480c5a6006c0c8a50c180c7a03438c47b614a909e101cad4123237040cee2409000da3046cc297059c4001706469821b31769818a5143d0f160575c09d10395c85b1043bcc9a104b38060b134fc862605a3cc06f516440b2b3016c41810170405fb435c4116704a5c84a2055840db10354411a1023e9006f413cc08bb61
  | 5 => 0x414016602af81016041dc0c6403094084a4055885db01b69813e40ac408c606018182405184142e2414418aa632698ee33052d002f312840c2e532440c2e41258164b4049884b100244004106094048a5136d023b309e81aa1030bd059a303580a6b5020404b6211bc8f0a601e84cef05a441065054fd4096033ed0281022d814010049c0d7a601c40ea10202c4127234ad0671059841247022981a4a411bc103106
  | _ => 0
def parents_7 (i : Nat) : Nat := fld (parents_7_block (i / 160)) 18 (i % 160)

def parents_6_block : Nat → Nat
  | 0 => 0x9ead04887133044001b32143cc50632063c2cc4773017e8d003f3405f08540110211080d1510500694114105190cc1121025f0852c1320306d05b63210bc8521b2155a88114ab21d64d0153102b1088500105d90d409f20352a90561100348c484c33003ec84733405284052d3503d44164b205d28811263403ac414d33122b5812932057bc8164e221292d0764340828c12e734039c41505b0311dc8c39205508884e110586c84c0d215d1ccc3353015284004a3026d44000c214aacc8d9732133c4163f20432c4141521236acc20c102304408da100c2480d12a13454408eb10067c8c2f520344840e7d3015a88143f321d348400722005cc056d312422948ad1052b041505a53354c1153a03080c0a51205690d81f6102292805bf2040044050810241440dd52031bcc0cf330509c80d8931240040a702210cc000a410269481108b121d0885d33033ae84e78314248c5205204554c848b20539e84c8a2213ac40e68214224c0ce1a4339c40edb105008c0e3e203594840e1103718810f12045a881812000bf88188810525080c0f0001dcc534933032e909b8100cf4cc1ec350b6c4124f36032c408c1a539a8d82282053e088401000
  | 1 => 0x950d418d710ad0d00ff34025c8940b2200b4c11ec3032904050321439ec8c05212a94d401e2032b4404e1b130b080c4b340010c0c323214a4c04be321631815b810529041054330bac840d03236d4408d2b546cc4150d3043068045d22122040e02215214c04093143b488560340306d0c9420469c408392044144000732130881abd30150880cf5b310e8d08881013b08102d30519840e472043f8c04f572300884d8c1000f8884a4b4325c8802f216634416c33205fcc0dd6102ce0c135210015c40cad10061840a2930313c841081001984085c205d38cc1bf20596c8100432112440c4121011c40e8a2038b080c5710233dc4c5c2047b0d01b5a130848843b103bf88103720311e841b51030cc40cf0000a988101e205494884ea0001244084710252084112b0358441553a04154d044d20250c8873320368c80c823015504090c22111081153a028b0818331029708194a1059ac81084203adecc012104114c494010215ec8497203c8c8519920503c40c12b04c24c8d5f3149e841679340214c10993304608818f103018c0f0332304ac0dae3120ce80716206690d40f33038648124131297081079302aa0cc033702d90d800f102
  | 2 => 0x54c4102f213034858453020ec410e921344ccc59b2100cc405ef2064648996210130c84d4010194c8104f304c58810f3340632805c9204298c4d53103b98c115831246ad44ce212198411992060348517c21663c40030321048404c4214a2294c0f1040a8886881033b8818222210c8d401210046840d463312b884c1a22545040a793601ccd80011044eccc0491040588511210411c410a4a0354eccb593502e0d01373124c8c485d303238c491a1010ec406ef3042e8cc9a13030d8809051044d8815263300cc41100103c38818d1226074c818d7124504062c204214c5186605468400583040edc0e5c2031ccd4177340030848f5103469848c53403c0412e020469c0007a302374854ea1037e44013b3123d8c0f122100484082d3064a4818f51027e4414f0103d0c80c4130430c854da10278084b1e205554cc0ea102034840e71004f88802222039c408cf1032508870e205cb0d000330300440c4f3143844044d3148b8d01531002b8894c110148485447a42ad8d00ec205a204008934236840c3b10010cc4c41314c98840e1614300c0c40313144850ad1022b040d28204bf8815d61059448192d3036a4d82983013044112c340
  | 3 => 0x28805cf3307e440c3b102644c8df61033d440516340888c840a2213c0408017219e4d41f01023ac4071e2063a84143b61469c402b63600a4d04d53055e4c8df9101040c860a312818c8514a40324810da10105cd04a2205468411bf2062f0c91d52214fc884cb10445040c00210300c84802050498866a33008cd8215216224c093430371880c3bb03cb0d813b324d2881609206090885a43404b8cc1051014a081a0221618c814ad104464880ac10418c810a22037a8815b8104221810f0105364814bb224635811b31024f4c48952035004022c20570c80cea10469ecc13431339c411ac103af8c066533054084d323349a8d01a7104234c11492120dc8858fa036e040ee02035504025120464c80db5104424c0c2b213368410f7202700c84881046b04091aa41474cd00a20469c40c80203b9cc156521663440adf340630406b635012cc84887122e4c51ca2062c0c85f96042b440ca8330004401c32067e5c4ea53605208598d1011244018c1030bc855b5b432904143b62454e814a531453480ce11003bcc4c033103d0c84e7a421b88510721398480c06304588408dd2140ecc0d53101718814491010a4cc64f3502e8c5359360
  | 4 => 0x502c0f2c350248d446b301420404c22038f88127a73029040f0e2046a4d42dbb43514852a4206c78810491052e0cc04710538c80cf1205a84c0c52221cb880db8b30385892a53400ec414773510cc414cf10008cc11a9340d3c84128205118c05861052a0c8455204790c0e6b203224c49b3a40044814a4100168850942059248114821514c80ed62019ccc0c802062b28090e3210a0c0663b3059485012105654849546053c481a7a10003c41583214ac0819ab3409a8d40202210c8c0c8020411c400f5100a94cc057101584405e43133d69471620500441548214adc40154105b94880a930156c80dbc30352841119225064c859920463c404881006304123d10308cd424f3406184061f340ae4d015622402880d4ab3140c854d62230e8c4839202126c82c4220950c0c4b3306f8c5263a50bc8d006c2216e4cd03a3307bc8134a20304a84e211034484011a10203e9047922104840cf5a4185c40c0f10110080c703031dcd8561104bc8c0c193103088125f33055041067321b40c162110264881352a408e0c866b2050a0884ec2061c8886d03044144154a103b9cc0cd12210e8c818610078880e63100cac805963130c8d0140104
  | 5 => 0x30440c8d303a908104d212860c0caca421984149d203b6c40164213308814ac102402808f3321604c0eae10208ccc2373234b4c1057105
  | _ => 0
def parents_6 (i : Nat) : Nat := fld (parents_6_block (i / 160)) 22 (i % 160)

def parents_5 (i : Nat) : Nat := fld 0x10834079c4014e340ac48083e214344809f6231600814272315cccc0313037988408b314418c4e013011b4c50643242f08931b2109dc804d221533cc05e710279d84c37201110814483312b4c5021330070cc07f33020cc11e7623b2ccc0f431076cc51cc340570c42292131c08859f313 22 i

def parents_4 (i : Nat) : Nat := fld 0x8231 16 i

def parents : Nat → Nat → Nat
  | 8 => parents_8
  | 7 => parents_7
  | 6 => parents_6
  | 5 => parents_5
  | 4 => parents_4
  | _ => fun _ => 0

def displacements_9 (i : Nat) : Nat := fld 0x0 1 i

def displacements_8 (i : Nat) : Nat := fld 0xfc6078002f9304140 4 i

def displacements_7_block : Nat → Nat
  | 0 => 0x400081060020002001000a0088008000890a1030026006051c08680020c30600084040238c81020000202281011a0828500001821604004003020006080010e0c181021c38900081001410480280040222385180400080000008a0000103041400210040800400582024c20000040850404000083c100000008500000020638104202ca080000000200408d
  | 1 => 0x504002e043ac3a0c2170038781080880d0628406080004140141a802b010000207831000489042098330040000000382080008b0200203000000100041070c04a0006002940014b811c000050c00004007c02e0000200021c0030604c81000c000080028002081802c0021802080020214003
  | _ => 0
def displacements_7 (i : Nat) : Nat := fld (displacements_7_block (i / 160)) 7 (i % 160)

def displacements_6_block : Nat → Nat
  | 0 => 0x28000d00183a03c082020024780021ca8014300001010004080c008006808000401030010300000c0821a1010408256030801482001c088103400808346000600394000c085080c10000000830204680000400a00041820030588042c00c08184830018304120810b000000006000020200082000840100103850200180065000000080810008880062000f
  | 1 => 0x1c800a0128400000090f7c4100c08a034470113001819d0800694040040f2e080920c048000e00480001c5810068600041c080020c0802024782160828b140828100250820604b120a0c00500008016e240010400002260c28000000800204600000c582
  | _ => 0
def displacements_6 (i : Nat) : Nat := fld (displacements_6_block (i / 160)) 7 (i % 160)

def displacements_5 (i : Nat) : Nat := fld 0x51c40062c432a414 5 i

def displacements_4 (i : Nat) : Nat := fld 0x0 1 i

def displacements : Nat → Nat → Nat
  | 9 => displacements_9
  | 8 => displacements_8
  | 7 => displacements_7
  | 6 => displacements_6
  | 5 => displacements_5
  | 4 => displacements_4
  | _ => fun _ => 0

def slots_9 (i : Nat) : Nat := fld 0x0 1 i

def slots_8 (i : Nat) : Nat := fld 0x388000048000e8c600078c02d5c0a53acd54f03100861677009102c01b2aa69050b967907840ca802099f04970502e12f640 6 i

def slots_7_block : Nat → Nat
  | 0 => 0xd1e081c3b145476e91d000003fd99002387f2889100002201002145789d00171364ba000c54f9b800000069b5000fb02f0300327040f8aa6f84a17352af62986fd24002667a0007793250c6800000670148f00000b3400c534a6f654002b5b5972b8dbfcf9ef814f20000000000405ce0001d89a3465680be860cf000259f305ae70034fd8b0684cd4a4c00d0452787548754629cb4b5400000620002c00275000001035f6ec007b80063c974c189002b7634000012ccdddfb966f0012593a3bab00068000305a1
  | 1 => 0x8f60b0013500d27b480024058139f4bbcbeaf800c7ec801e58394e96d00052400002daa3486d38b706232ac40057438d140056c0032882a6da687a980000000229071360019c2b40061aca8c00068dab44800b64cdb759bae0001f709284f082000d18f42e48a22c002e01e9764334800000507312129646a12aa4f4001289210f0d5a20627235000bc31dd7000bd67ea261de77a00000000b42e95496dc16a88d97064c04000000457ace00094e9786c0d60e64000ea0002b97aaf0000000000904652ec00
  | 2 => 0x63821b4ec10000062c00bc19a35961001c734000b0310000466f1d92cb4b001d10a2123b17d000876a4000323a85e2d37360a92520006c47000a6400bfc008560e0000049045551584f000bd4067685cbb6ab1f9566b4009ededa4abd215767a8bf6b21f3180000000bfb345d400a5000bc9a50000070000a547a14d672c0618b9d2988481040000957bd000566ebb0c009540000000c4f020011e62000000005bc6b6c0de04b48a70000028211e200f1aa7565672d10d7b5087107002ad00014d0c001a96e001c2
  | 3 => 0x53c22380267daee420ee000755e3259097b47c4c000cf7e8da6310d9c63c645514dcc99fc00001c97e65b5ad330011b86844001810b5740033d0ca047ff424569028000bf2a30017f36e8b7f5420000076c000000054c006e45f9ddc8a2a3715d5c41809a80007c0001564bb08491342f0026e55500ae6689f27600225802ec8fe9fcd97c0c56464322d703900076000154a40026c2e426870000000020b7c000d9a827998bdc00514420001fac0004fec44aed158c007e0f670472acebc33b56cbc003f02a8a8b3
  | 4 => 0x25000090c028eae710000003e000e46032a9b33b198000025f152450009a1a105d4ae2354270032d3c669776c50009199f31a6a86d4cc8000231e1ec98624674005a62c24f08003110014e2c5b3d34002b34000000d4400598000001b2d8009ca79001c57dc893462f44d840035bb63615dcfec3800a958ac04000000027f63c2e48c3df22d40a00000002e11cd4caeced0003a003210031588f57384c48252016e5900000b2c000007f4c400b7139c6e6d00339c1d6293d180010c83c0018ce2d55dca3000c660c
  | 5 => 0x9ac4f292630025106456580000f50e7291a45ad7000f59c071b6f5a535b778c00b2464d30fd00367d98007946eba1482b9e2791d300435001920012d0023e00059001bea07241b4a9bcc7b7a48800000a85a20033a00025a3f1850c005fb0c0008e57d8500140900000009832d3bcb07c70ece001b1858370025a84000996bf0012333219001d65043020400c00000010a52e334e22b569a449a8999aa7a15d069eb47c522a584bd640000000d916a0027805ec6d1f657600f1748c7d60d37e4942d11000c22af1e
  | 6 => 0xfc00cc8794b8fabc400b78709d1e6888808632e0027ed62d4be5af9ce4d54000ae85e92a60b3328000f995d8204cd865ceb89c000016c0020221194000003ce83001d49a80000335002e0c48e3001deb3cef35d194528ea992f844697342916ab640ae6000dd0032b00333c5b178c400410004c9eb30c33c9883ba88d6ba21678000029e71ae428996cc2fd59579c2800ca4003a12ac74aa7f9b2ac8a8d120a001fb000e6003230031c4d095000005100000000c827d8e474a760391dcf3df044e800b1f5d038af
  | 7 => 0x39d178a00000000971b6becd340f3f43e91
  | _ => 0
def slots_7 (i : Nat) : Nat := fld (slots_7_block (i / 160)) 10 (i % 160)

def slots_6_block : Nat → Nat
  | 0 => 0x4c0072fc4300000469ed028d6000fd000e3512270001f3f1620009b571e44e0005ac68378ad00315942d243d1dc4c0095545b901d9d67fb1290654f14d199690002b8000dc635dc0067400c06bb0011e2ca13895c2001d056118c700017c5d7f0006ece20000557c5361400030e97a24663d32ac137524f95b49c00000688003f9d4c510d05964002adc800f9b259c7c99c8ced000d7002310025313000c2d360020bb6400001f500270ad108180a8a74a3000b8982105031a31e822f1b20019110983a9a391ec39
  | 1 => 0x8044ec28e754aaa3b0954d717bf4c90031e820180000005611480004b63e1b812b6c00ca0d241a479148c001dc0f4bb000100b64bb7692000f63aa0eaac0073400900000016500067979fea94006d12b6a0791d425000005ca3bcb4d376a0c001f850a7459d219617616e38be72400038002361780029800ae9f6a026960a9585a780b2f38763f5301b7045473de988400bbd7300000018b60001376c41002d5c9d31a386da0533bb0e6aa4000087d4e58a85de10033387caa6f40071ad3a359267971bb8001aa1c
  | 2 => 0xb6ae73d6073157e1f900bea9864285b7c00134003230d98c00002fe2348f7c4000002e6e13b1e8000240000000a5000201032c66446c408ac000014193cc30019a228dd51e61002043021500203bca8497ed19cc000394d4bc008c86532c0000000b38003d28c2ce52002d81bc50890cf6a9a04a4a2098fb4971100000000c229c00b3e7ec1c008b5099dd16002146a400685f9ad82f000000027daf67a77c00364866cc0041d9c169efa28b5002e3145a65bed6002e603492a240047efc3ca34285be7396ac0db9
  | 3 => 0x810029f81400a900b54598b50086e99b0d9749bc004f400431d892b060027cbac000000057832a6c002a400af000c397c98800002a1a1c789259f1163a7ddac77800000da2d28baf86b74da5000e822400001b1002b1002b53dc0095091912c27c000a78000025b000d1ab9d2000011993f002990009d976af002f83ea5723b08002c3002201c2887ad78b324399e2e6fcba6ba4d328cc9d820001fa355d10a9ee0031dc98f0b5d7524ea7b849a75d24b797d5ec00000720020645c00384b93e28f000006acdb
  | 4 => 0x7b16371c0099400834008a18619000002c55591c8616ec49f42ade70a1e30020a621579a9f300000002ca00000b88001d989294ac59ab87f4008f0000454a60623b9400bc2bf09c000000052eaca4400000e4a8000000cd6da22439050017f37c9006400bdd02000009701ac3c00002830d2c88de5a2f9c03ac9e49c0086c3a720005a64c000000ff3077596155bc00000ca9d6acc00a70000029a87800b0194cbc002f63533aa32dc00342c113c47a5c0064f0480affc0087000002900053c5c1102b72ee06c01c
  | 5 => 0xc61b54522fcc6515a2866022c164008cdff50ec91853c9ec00092561dd79cadad65c001a72e70c004132942c00352d078000128008a58d57400000005530952159c8400b730263000318002bd5b3cdc427d2800ce0002422c0000ec00bb66b00000a5848003320000093800b188200123adc000c0004b32c72800715b7518004b800bee261fc73214003fe1230400612e899a1a00101639d9754009caf453912ba90a61f1bbc400001fb00110000520858b000000897aba4239b9139c400ae40083c004980015e41
  | 6 => 0x2f60026d22e3dc5953922096bc00259e50022a0a498c883307871394005c00000230c14ef3b80068ea81d00069c6cb2c58c42190f911554040515022000c3056000007a800a4d150016c25c490c53a584009a13eac84b7c9c9799222832531084a8a7920d2a36035c6446464003715a002cd001e20f000252001f2f51896005c00002c773000
  | _ => 0
def slots_6 (i : Nat) : Nat := fld (slots_6_block (i / 160)) 10 (i % 160)

def slots_5 (i : Nat) : Nat := fld 0x493e61e23424086d930029d1575000005680e411c0123802c601f01384080002361e59a9409d1000 6 i

def slots_4 (i : Nat) : Nat := fld 0x0 1 i

def slots : Nat → Nat → Nat
  | 9 => slots_9
  | 8 => slots_8
  | 7 => slots_7
  | 6 => slots_6
  | 5 => slots_5
  | 4 => slots_4
  | _ => fun _ => 0

def lookup (s hash : Nat) : Nat :=
  let (b, m) : Nat × Nat := match s with
    | 9 => (1, 2)
    | 8 => (17, 67)
    | 7 => (291, 1134)
    | 6 => (274, 1067)
    | 5 => (14, 54)
    | 4 => (1, 2)
    | _ => (1, 1)
  let q := hash / b
  slots s ((q + displacements s (hash % b) * (1 + q / m % 13)) % m)

def gradeDisp_7_block : Nat → Nat
  | 0 => 0x2005880810007061c001021c0044844109041028406340060c08d82000c3820000e010e085822a140841e100000804203040038b04082810034201045828102106030004080020c10500000000200101160c00204380811e000000a2810402043800a00007022808404001800204081060440a0024002040000000082000a18281022c01800000011800104
  | 1 => 0xa6c6940000188022c40d001890c000800800145001c086aa120070b26140830c00083160410102044831a08481042c48e0018083000c00c0408100020848c06002840c0018f260008e061430622100010c0000104002860e0808118002010a003000028400061c4800228317103110604301060000018160401502081011034302062840914041030200280
  | 2 => 0x34c850c08588040c301040408302043032c100001c182d512489061a0418b228c7811e2049900141841c640860c002ab2028f80020010e014d086000008b184c9820238280083178f00044810c00586041d902
  | _ => 0
def gradeDisp_7 (i : Nat) : Nat := fld (gradeDisp_7_block (i / 160)) 7 (i % 160)

def gradeDisp_6_block : Nat → Nat
  | 0 => 0x1018e00201860038004100400206043840c0428924005010204d820800084021418a060c60100000030e00003020c1820008100060c1000028100000c09800081041c08082000000524547000000101020c00000080000e006010c14000000c680000008400000000a00080001c11c0000180061801300180000200004000c1820600180083410a0a10202
  | 1 => 0x20020100040002a044040a0810c10200810210280001c004020c10612280040c1038c0400002120c608000c00a0c180001620195020088100001860000000000c40310240810018881000430000002010800c8700143800c0040204002800000083063c00700340050408080021c00800084000200000000c9080000180000410100040800808d000200006
  | 2 => 0x8200ab12100820810382000c389040c58404042830210200020c602100c10b0404703080c0001c040000034081000008708082890c0c00004496000000d0012203010000000040008000045011e00281160008000000830604303060840304240800404a000e00300080810002080020200000060068100040002a1828108140011814308021c2000200007
  | 3 => 0x43c100100028b081428018042021808383000420e000430508802870a0438030441031c3040626080041c00003281400702082810c1c0800a241810c04002000010000142830400000000008404182000a083000a04284000c7080204000181000a0000407042c000180000114100010a2880426002000214000181c0000000200000c480220c104043000c
  | 4 => 0x41038400480910a002910a30003040000006041000a0840026002100218516085018116041800c3050016041820018304040c0000a000810000c82100009f020c4800e0410e003830402003800a0408b0c043860010501101c11404240030a1018006104000c14084002c28a2844002020000d06084830e08280021431302000810e0498a02003020410001
  | 5 => 0x1a042040400101062c88106100831a2c980020428e02001810a58700080c9892c18084101000306180831e00309040808506080921000700001c081060c407080800802005080004d0100209020c14002023c1021c000810200181020030b1a20005100c28c000028704000040c280031214008042c001000008f0000c800008505040418202045050078482
  | 6 => 0xe001810810000001098c000000406041082600000060ca021020006080008100000980600001320821502480920e1440a0e0012100183930c00800301458500143880e3c0851c001020a003871e1411c00000000804102160828a00183000800806000808f0a004900650084101880e00001820c006802814100001c30a0214101002c105064c181223c588
  | 7 => 0x2a1c18b08000860800381001438510240920e1c1040c1470716440011a0430934004852c040020a0c0860a242070004485260010d2c0400e000800006011810004606003002e0200a0106241805220183000008e260c4081400080004c00100304801404302021c5150024681024820604340000e08080000c2800008280022808204245000000113164c001
  | 8 => 0x1c10003000c1950600088100018100080030610182040c0871628003003461f042030702084012004100000c01400081070e00002242400c62581871604008001c5022c4c100002c40b1e081830014307101010f0018018002002c0674001020c50004842000c0408e1c101010448100100059a0224102020c004101010100202810220003026848b0200180
  | 9 => 0x4604880e545882808a800e24201021c308041038b3a1c80008506821c7468204804810e00280084410024100801a543853c08006360c5810ce430002001001c7c2020a08101000c0000004307081058000004000a28002000ca021000004007c03d0100001262400a00000000210101000870106e800308040001c0020e1800008080020110082001a8c18f
  | 10 => 0x80c10e103428100141801600181080050004005030000002bc5000618280060020007000cc03001c007009010000c0587284031003881001c28812000060000041810c00e03002000f00080990400d8708601050004203004c4892e145801624004048c12f00340021010e82021000d02000042e74c80120c0830238100341c188121559a1608100000813a
  | 11 => 0x220800b101c180201801e005c00016180000010105024400106f01051c1418312081071408981
  | _ => 0
def gradeDisp_6 (i : Nat) : Nat := fld (gradeDisp_6_block (i / 160)) 7 (i % 160)

def gradeDisp_5_block : Nat → Nat
  | 0 => 0x1c40850cc0460070060000030840480041400000430033830401430000480430c30421430c858c04310401348000300204a0410810420003021400401000800050810022c20c00401000052410421842000060021401c70880000010022800c00001020020c00c00021c900608409404a0400820c104c081
  | 1 => 0x3002c51820d21801403c00d13890520871c63051420c31000041c20c00c40400023da4031811c608a0cc5c02570c70c300f0000440580801c108400004300d1c924304f0c00c01030100152400461810041c001700430000908804004301564e2c20c32810c30c50120030010c30031493010cd30020014b
  | 2 => 0x4284744c801c900d0831c244828e28000308e00a00246f0000001c558011200210900601b0cb0d218108a1831406a67c93070064485cab882970130400011cc1c76410062072403c00800105cd4860d40550cf34a0d02cb1460021400420c7
  | _ => 0
def gradeDisp_5 (i : Nat) : Nat := fld (gradeDisp_5_block (i / 160)) 6 (i % 160)

def gradeDisp_4 (i : Nat) : Nat := fld 0x38810000812426841029040430c0085 6 i

def gradeDisp_3 (i : Nat) : Nat := fld 0x0 1 i

def gradeDisp : Nat → Nat → Nat
  | 7 => gradeDisp_7
  | 6 => gradeDisp_6
  | 5 => gradeDisp_5
  | 4 => gradeDisp_4
  | 3 => gradeDisp_3
  | _ => fun _ => 0

def gradeCodes_7_block : Nat → Nat
  | 0 => 0x1101013100111001211401100140047110000011010000000111110012001002201020100111104011100001201013130101012100110010111011010010113201110001001241211200101021111010
  | 1 => 0x620010102134010010001160120012011113010100114111104120010d3120323030120031220110004111023031012121110100000001111211110020050c1141002021101211101100b10011210230
  | 2 => 0x212110460111e0021000100001022002011010011115212060001011103111341211113030110c111013308110001d00010101010010010010111312221011201201110140000102e0101101013000
  | 3 => 0x2010110310020203241300103100020000100021000000126013099a100d1101101004110000251220002150100110111303322550132171100810110002031012100310450101100200100150022100
  | 4 => 0x1526067120020313122203031332000200220010001330000200000011301101955141034003114100000212021013001110100132300011102c006014026020121301101110302d028124006010001e
  | 5 => 0x1105121101012003010001121136081010001110114112100100010311011100111002110150111211420211111051601001110000111100300000113101101205111103111101030711010011010102
  | 6 => 0x510b111c101110212101152102019000101111113111221010310110010000000101300119012211d111200141202131500011310116312a11051131101810000601550000c211001106210071011110
  | 7 => 0x1110111110013140100111603211101501013011001011206101200401010101011322010101311111200111013111100101111101181002112112011131104111261310011160011013111511011011
  | 8 => 0x1001110101111001223111100110123331020221010003001001301020101111200310001120000112111001193010310341021118000010015011101213311012041100130020110101101110111311
  | 9 => 0x11001310013011011013111010011300111611020031a1141101112121103110111001111318103311121141010311011000111121160181101111010421001300111042115511001101100111011011
  | 10 => 0x11101111031010
  | _ => 0
def gradeCodes_7 (i : Nat) : Nat := fld (gradeCodes_7_block (i / 160)) 4 (i % 160)

def gradeCodes_6_block : Nat → Nat
  | 0 => 0x6000004020000000300010000020000002010103000001010000000000004001200100060000030000000000300000001100001001000000011010021000000000041010000310010010030001113100
  | 1 => 0x1010211000220000100000003000200020001000100221000000020011000500100020000221020020000120000a00021143000201010001000801011001000000000020000010011000000102013001
  | 2 => 0x10000000000002012001000400000000d00112050101000060200001000030430102100001314001000000000060000001010020000000000010001340010101012220001100c0001001243120031000
  | 3 => 0x50010100001001000000000102000000500004001012002100001010200000c20100202020003200100003000000000401011700002210000000000201020000000100000321100000101402001010
  | 4 => 0x10100000e10050202000200101090000010000010000022010000001010010281000000000012020002003100030001001050020012500213012201100000140010100000300010110003000150020
  | 5 => 0x1102000000000300000100000000000000001000000020000100010002000071000042400003011000200232110035000000032001000005020c1301010000100002032000100000012000111011100
  | 6 => 0x200001000010110000002001000000101002100010132001030000100000003000001005500c000000000000000000000000020001000000100000040b0100010000001018000000100520010010001
  | 7 => 0x702030202101010000100210000001010000100300100121000000000000010002001002071000010100101000000000100300031012125600100111000500010000000000000000000010000301
  | 8 => 0x500103000021010003000040000012200416d200000110011701101000001041010300201140100007000020015000001500100021010000700300000000100002001100000020111000021100111001
  | 9 => 0xc010000000000105000000200001020010010001300112030000000400120000200000100000114605000c000202101301110000000000000000001010000000103020010003000000001013000c0
  | 10 => 0x101003112014120200003000011100001000001020000000000a3000004000000010100000000001010001020061010000205000000100000001110000100003021100001002001070210030210
  | 11 => 0x5500010000200000101002020c10011100001010001000001203410000300001000210110100001100020310300100101010000000110210020013030210030004003101112000201050110100004
  | 12 => 0x10010000102010030000000200011441000301010000020000702010001001203001005001000020010000100201000000001215030101000000000000400020000310002511010030000000000130
  | 13 => 0x20001002020000011000010000210001000000010100003000000100010103111100301020100001010052105301006001001001000001000002210000000110100100001000000001000000020110
  | 14 => 0x100000002010001200000000001010010100102080005000000100000500004000000000000001131000002001000001000010000011000300011002030000000110201010101130000200010003
  | 15 => 0x1001001000701440000061000001002001000501000110010000013112004030001001012000140100100000120000012000136000002002300500000000030000050001007300014000000000000000
  | 16 => 0x31000010001000010002100100001000004010100000100231000000200000000101001000000000000100000500000012200211120000000107000030100000000133100101010021100000c0140021
  | 17 => 0x20300011000000020000000203000000000e0100000026000002407300200000000000100002003020000001000000701010001001001001000000010300000081100101000010100100001001001030
  | 18 => 0x100211010101100001200110000000000000000020000001000d00020121100100000201000020001201000000501013000000110020000004011106010001000103000000020115000001
  | 19 => 0x2020002110101200000000210102001000000000001121010308000052210102201010001212040137001010611040111800000100000041081103100000000001000100001110000000000100
  | 20 => 0x2000000001101110101000111010010001110002012020302100000200110000100001000110000011041001010003000010500000000200000000110011051000020000000000040000000000042
  | 21 => 0x1000001000005000005101000015005220000000000010000000010000000001100002000100110000110000100010000000000100000001010000000000000000000020040001101010001201200
  | 22 => 0x100104202000000200100120000010010000300001110000000020201500030010004000000012110030200010100010014410000061000000000010000010033110001200001200100000
  | 23 => 0x2010100001001000000000020000102010000010000000000000010011000002101000203100420001402000101000100013200000100000610140000100081210010000010014000010110122001030
  | 24 => 0x124000070000030000001111100200022001000000000001402000000103010301001030001430070100000010101210010001101012001400010021000000020100100000003020002000000100000
  | 25 => 0x11000001110200023001004200010010101012041000100310014000100000031000000000001100020b1000000000000110100000000000020000110001000000300000300201004100040012200031
  | 26 => 0x2000020004000100010040000530000000000102000061001010000100000100211100020101152003000100000011000100044101101101000310000100000000112100020100103510010001130
  | 27 => 0x1010000000000000010d0000002000000010000011000000000031000001310001002000005000000000100000300000000011101200000011000106002000111001060011010010100100000020001
  | 28 => 0x11032020022000330013001040120100200101001010001010100000112000000c0020300007000000100300000010101020000000000000030004001300100000300100020200000010040110101200
  | 29 => 0x3011020a1101001010010020000030211001000021224010010000000003100211100404010200000000010110150000001200000300100100000000210020003010000200111015001000001450
  | 30 => 0x1004002215100100000100110000003013000100000100000001100010006030001000000e00020020000001001010010100103100020033700000100020101100100100004200010010000000010
  | 31 => 0x141000200108000000011100300000001000000103000000111100000000030020103000000002000001170010000010001002121000000001000003000110010040000040000000103002003000010
  | 32 => 0x5010021000050000002023110000101201012000000210100100010002100000000011000111000001112101010000000010130001100001000150007800011101000020011810001010005002100
  | 33 => 0x1000001012031100000011000000010000100010010011333000a00200510000000000070010010023100000000350003015002000000110200500c00000003200000700020000000000011200000403
  | 34 => 0x10002000000000000001000200012001020010000011100011000000101010000101000000000101351000000000001022000400000000330220011000100010000101001a0000010000002211000000
  | 35 => 0x1000000100000001101000011011000002000200000000001500050201000001000000000210000010000000200000000000000000221100000020101000031000000000001310000000034101001
  | 36 => 0x104000110000200000001e0002007110002000001101101005055010110041210010020000000301100006010000004230040010110100001000300000032003200000401022030111000002200000
  | 37 => 0x2000300010101001020010101103000501003000000020210200001001000020000000000000000100310100000000001000000001100000100010003000100020100000002000021100010000100000
  | 38 => 0x2000011010010000100100201110100000020110101111120000101050001010100000000030101220000000000000100001100000050001011011010000000000000213000002020100
  | 39 => 0x5000100070000110200100013600000000430000001101007010110010100011001001200000001010010010000001000000030703200100000100010130000000200000000000600000220006000
  | 40 => 0x9000202001100020500002020000109000000320201010010020000011000200101030000200013000003100b410100000010010003000020000000000000002110101032301000011031013010108
  | 41 => 0x11000000006300002230200101000012000001101000000302000002040221000500040001000000100500010030011000000001103200000001100002101020110001002001000002000000140
  | 42 => 0xd000000200011031200051000000010020300000000010252000011203010000000001000000012200020201100000000001000000011004000100000100000001030000010000020007000012
  | 43 => 0x100010000025010110000030000001200010000000000100322001000003001000101000010000101000000010000010100300004000000000000003000000040000000000120000000050211
  | _ => 0
def gradeCodes_6 (i : Nat) : Nat := fld (gradeCodes_6_block (i / 160)) 4 (i % 160)

def gradeCodes_5_block : Nat → Nat
  | 0 => 0x10000400300001040000000101000000030100100030710100010100001000000000000000000010000000003101000011010000220000002010510000022200000000000000000100000
  | 1 => 0x2010000110100000001101000100001000000110000020100020000001010001000105000000007003000000100000100002007000016000000400000002001010000000001001001010200001200
  | 2 => 0x101000010103010000100201005000000000007000000000000010500001000011200007000000401000031101000010000000010002010500010001100000001001800000100000000100001005000
  | 3 => 0x1010000001110210050000003100000070000000000100101041310000013100004000000110000001000000001000003000010000001010000010000000100000000020100000100010000000020100
  | 4 => 0x1000000001000200200021040000001000100000000000100010000010000011004001403010000001200001003000103001010060000040000000500001030104110001000000150000000000100
  | 5 => 0x500000012012010101010001100000001010000011100551010011000001000000100000040000000100000000100000100110000000010110004000010000000000000210002000000000003010111
  | 6 => 0x102400010001070001001070010001100001200400060002001000001000010000000004001000150100000110005000041011001110001000100010100000000000000005000000010002000101010
  | 7 => 0x3001100000100011000100000000010000000010000101000100030041000000000000000000000010100400000040015010000000101000000030500000050000000000
  | 8 => 0x1004000010420000021000001000001700050100021001001200150101000031110000000000010000000000000300010000010200000000001000000000010120014101001050030001000000000000
  | 9 => 0x10010000000030000100203000010000001100050010000000000021000000001100000000000010000000041000001130000000001101100000510010000000001000011000000200001000030100
  | 10 => 0x1001500100000000000000000200200000000110100001010001010001010000000000050000100101000000100100001000110110101011000000a000000200000
  | _ => 0
def gradeCodes_5 (i : Nat) : Nat := fld (gradeCodes_5_block (i / 160)) 4 (i % 160)

def gradeCodes_4 (i : Nat) : Nat := fld 0x144002924100100100204000900120a544000101028041041009001241000 3 i

def gradeCodes_3 (i : Nat) : Nat := fld 0x3 1 i

def gradeCodes : Nat → Nat → Nat
  | 7 => gradeCodes_7
  | 6 => gradeCodes_6
  | 5 => gradeCodes_5
  | 4 => gradeCodes_4
  | 3 => gradeCodes_3
  | _ => fun _ => 0

def valueCode : Nat → Nat
  | 0 => 0xbc1d034671987e
  | 1 => 0xc820074711ac62
  | 2 => 0x640d0a47119c6b
  | 3 => 0x74190c87e1cc66
  | 4 => 0xc81d0807e1ac71
  | 5 => 0x74190c87e1886b
  | 6 => 0xa419034621ac73
  | 7 => 0xa40d064621ac67
  | 8 => 0x800d0bc7e19c66
  | 9 => 0xc8190747e19873
  | 10 => 0x740d0bc711886b
  | 11 => 0x640d0a47319c66
  | 12 => 0xc8290bc7119c73
  | 13 => 0xbc0d0806219867
  | 14 => 0xc820064711ac7e
  | _ => 0

def selectedHint (s : Nat) (ws : List Nat) : Nat :=
  let (b, m) : Nat × Nat := match s with
    | 7 => (415, 1616)
    | 6 => (1804, 7033)
    | 5 => (447, 1742)
    | 4 => (21, 82)
    | 3 => (1, 2)
    | _ => (1, 1)
  let h := hk ws
  let q := h / b
  valueCode (gradeCodes s ((q + gradeDisp s (h % b) * (1 + q / m % 13)) % m))

def hint (s : Nat) (ws : List Nat) : Nat := if ws.length = s + 1 then selectedHint s ws else 0

def checks (s : Nat) := bar 98 (Sgen 98 9 roots parents) count (idxGen lookup) id hint s
lemma entire0 : span (checks 0) 0 0 = true := rfl

lemma entire1 : span (checks 1) 0 0 = true := rfl

lemma entire2 : span (checks 2) 0 0 = true := rfl

lemma entire3 : span (checks 3) 0 0 = true := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block4_0 : span (checks 4) 1 0 = true := by decide +kernel

lemma entire4 : span (checks 4) 1 0 = true := block4_0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_0 : span (checks 5) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_12 : span (checks 5) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_24 : span (checks 5) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block5_36 : span (checks 5) 5 36 = true := by decide +kernel

lemma entire5 : span (checks 5) 41 0 = true := (@span_join (checks 5) 24 0 17 (@span_join (checks 5) 12 0 12 block5_0 block5_12) (@span_join (checks 5) 12 24 5 block5_24 block5_36))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_0 : span (checks 6) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_12 : span (checks 6) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_24 : span (checks 6) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_36 : span (checks 6) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_48 : span (checks 6) 12 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_60 : span (checks 6) 12 60 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_72 : span (checks 6) 12 72 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_84 : span (checks 6) 12 84 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_96 : span (checks 6) 12 96 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_108 : span (checks 6) 12 108 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_120 : span (checks 6) 12 120 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_132 : span (checks 6) 12 132 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_144 : span (checks 6) 12 144 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_156 : span (checks 6) 12 156 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_168 : span (checks 6) 12 168 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_180 : span (checks 6) 12 180 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_192 : span (checks 6) 12 192 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_204 : span (checks 6) 12 204 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_216 : span (checks 6) 12 216 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_228 : span (checks 6) 12 228 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_240 : span (checks 6) 12 240 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_252 : span (checks 6) 12 252 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_264 : span (checks 6) 12 264 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_276 : span (checks 6) 12 276 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_288 : span (checks 6) 12 288 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_300 : span (checks 6) 12 300 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_312 : span (checks 6) 12 312 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_324 : span (checks 6) 12 324 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_336 : span (checks 6) 12 336 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_348 : span (checks 6) 12 348 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_360 : span (checks 6) 12 360 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_372 : span (checks 6) 12 372 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_384 : span (checks 6) 12 384 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_396 : span (checks 6) 12 396 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_408 : span (checks 6) 12 408 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_420 : span (checks 6) 12 420 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_432 : span (checks 6) 12 432 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_444 : span (checks 6) 12 444 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_456 : span (checks 6) 12 456 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_468 : span (checks 6) 12 468 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_480 : span (checks 6) 12 480 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_492 : span (checks 6) 12 492 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_504 : span (checks 6) 12 504 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_516 : span (checks 6) 12 516 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_528 : span (checks 6) 12 528 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_540 : span (checks 6) 12 540 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_552 : span (checks 6) 12 552 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_564 : span (checks 6) 12 564 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_576 : span (checks 6) 12 576 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_588 : span (checks 6) 12 588 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_600 : span (checks 6) 12 600 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_612 : span (checks 6) 12 612 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_624 : span (checks 6) 12 624 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_636 : span (checks 6) 12 636 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_648 : span (checks 6) 12 648 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_660 : span (checks 6) 12 660 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_672 : span (checks 6) 12 672 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_684 : span (checks 6) 12 684 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_696 : span (checks 6) 12 696 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_708 : span (checks 6) 12 708 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_720 : span (checks 6) 12 720 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_732 : span (checks 6) 12 732 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_744 : span (checks 6) 12 744 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_756 : span (checks 6) 12 756 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_768 : span (checks 6) 12 768 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_780 : span (checks 6) 12 780 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_792 : span (checks 6) 12 792 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_804 : span (checks 6) 12 804 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block6_816 : span (checks 6) 4 816 = true := by decide +kernel

lemma entire6 : span (checks 6) 820 0 = true := (@span_join (checks 6) 408 0 412 (@span_join (checks 6) 204 0 204 (@span_join (checks 6) 96 0 108 (@span_join (checks 6) 48 0 48 (@span_join (checks 6) 24 0 24 (@span_join (checks 6) 12 0 12 block6_0 block6_12) (@span_join (checks 6) 12 24 12 block6_24 block6_36)) (@span_join (checks 6) 24 48 24 (@span_join (checks 6) 12 48 12 block6_48 block6_60) (@span_join (checks 6) 12 72 12 block6_72 block6_84))) (@span_join (checks 6) 48 96 60 (@span_join (checks 6) 24 96 24 (@span_join (checks 6) 12 96 12 block6_96 block6_108) (@span_join (checks 6) 12 120 12 block6_120 block6_132)) (@span_join (checks 6) 24 144 36 (@span_join (checks 6) 12 144 12 block6_144 block6_156) (@span_join (checks 6) 12 168 24 block6_168 (@span_join (checks 6) 12 180 12 block6_180 block6_192))))) (@span_join (checks 6) 96 204 108 (@span_join (checks 6) 48 204 48 (@span_join (checks 6) 24 204 24 (@span_join (checks 6) 12 204 12 block6_204 block6_216) (@span_join (checks 6) 12 228 12 block6_228 block6_240)) (@span_join (checks 6) 24 252 24 (@span_join (checks 6) 12 252 12 block6_252 block6_264) (@span_join (checks 6) 12 276 12 block6_276 block6_288))) (@span_join (checks 6) 48 300 60 (@span_join (checks 6) 24 300 24 (@span_join (checks 6) 12 300 12 block6_300 block6_312) (@span_join (checks 6) 12 324 12 block6_324 block6_336)) (@span_join (checks 6) 24 348 36 (@span_join (checks 6) 12 348 12 block6_348 block6_360) (@span_join (checks 6) 12 372 24 block6_372 (@span_join (checks 6) 12 384 12 block6_384 block6_396)))))) (@span_join (checks 6) 204 408 208 (@span_join (checks 6) 96 408 108 (@span_join (checks 6) 48 408 48 (@span_join (checks 6) 24 408 24 (@span_join (checks 6) 12 408 12 block6_408 block6_420) (@span_join (checks 6) 12 432 12 block6_432 block6_444)) (@span_join (checks 6) 24 456 24 (@span_join (checks 6) 12 456 12 block6_456 block6_468) (@span_join (checks 6) 12 480 12 block6_480 block6_492))) (@span_join (checks 6) 48 504 60 (@span_join (checks 6) 24 504 24 (@span_join (checks 6) 12 504 12 block6_504 block6_516) (@span_join (checks 6) 12 528 12 block6_528 block6_540)) (@span_join (checks 6) 24 552 36 (@span_join (checks 6) 12 552 12 block6_552 block6_564) (@span_join (checks 6) 12 576 24 block6_576 (@span_join (checks 6) 12 588 12 block6_588 block6_600))))) (@span_join (checks 6) 108 612 100 (@span_join (checks 6) 48 612 60 (@span_join (checks 6) 24 612 24 (@span_join (checks 6) 12 612 12 block6_612 block6_624) (@span_join (checks 6) 12 636 12 block6_636 block6_648)) (@span_join (checks 6) 24 660 36 (@span_join (checks 6) 12 660 12 block6_660 block6_672) (@span_join (checks 6) 12 684 24 block6_684 (@span_join (checks 6) 12 696 12 block6_696 block6_708)))) (@span_join (checks 6) 48 720 52 (@span_join (checks 6) 24 720 24 (@span_join (checks 6) 12 720 12 block6_720 block6_732) (@span_join (checks 6) 12 744 12 block6_744 block6_756)) (@span_join (checks 6) 24 768 28 (@span_join (checks 6) 12 768 12 block6_768 block6_780) (@span_join (checks 6) 12 792 16 block6_792 (@span_join (checks 6) 12 804 4 block6_804 block6_816)))))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_0 : span (checks 7) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_12 : span (checks 7) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_24 : span (checks 7) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_36 : span (checks 7) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_48 : span (checks 7) 12 48 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_60 : span (checks 7) 12 60 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_72 : span (checks 7) 12 72 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_84 : span (checks 7) 12 84 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_96 : span (checks 7) 12 96 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_108 : span (checks 7) 12 108 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_120 : span (checks 7) 12 120 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_132 : span (checks 7) 12 132 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_144 : span (checks 7) 12 144 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_156 : span (checks 7) 12 156 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_168 : span (checks 7) 12 168 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_180 : span (checks 7) 12 180 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_192 : span (checks 7) 12 192 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_204 : span (checks 7) 12 204 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_216 : span (checks 7) 12 216 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_228 : span (checks 7) 12 228 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_240 : span (checks 7) 12 240 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_252 : span (checks 7) 12 252 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_264 : span (checks 7) 12 264 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_276 : span (checks 7) 12 276 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_288 : span (checks 7) 12 288 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_300 : span (checks 7) 12 300 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_312 : span (checks 7) 12 312 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_324 : span (checks 7) 12 324 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_336 : span (checks 7) 12 336 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_348 : span (checks 7) 12 348 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_360 : span (checks 7) 12 360 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_372 : span (checks 7) 12 372 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_384 : span (checks 7) 12 384 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_396 : span (checks 7) 12 396 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_408 : span (checks 7) 12 408 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_420 : span (checks 7) 12 420 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_432 : span (checks 7) 12 432 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_444 : span (checks 7) 12 444 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_456 : span (checks 7) 12 456 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_468 : span (checks 7) 12 468 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_480 : span (checks 7) 12 480 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_492 : span (checks 7) 12 492 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_504 : span (checks 7) 12 504 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_516 : span (checks 7) 12 516 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_528 : span (checks 7) 12 528 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_540 : span (checks 7) 12 540 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_552 : span (checks 7) 12 552 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_564 : span (checks 7) 12 564 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_576 : span (checks 7) 12 576 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_588 : span (checks 7) 12 588 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_600 : span (checks 7) 12 600 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_612 : span (checks 7) 12 612 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_624 : span (checks 7) 12 624 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_636 : span (checks 7) 12 636 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_648 : span (checks 7) 12 648 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_660 : span (checks 7) 12 660 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_672 : span (checks 7) 12 672 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_684 : span (checks 7) 12 684 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_696 : span (checks 7) 12 696 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_708 : span (checks 7) 12 708 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_720 : span (checks 7) 12 720 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_732 : span (checks 7) 12 732 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_744 : span (checks 7) 12 744 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_756 : span (checks 7) 12 756 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_768 : span (checks 7) 12 768 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_780 : span (checks 7) 12 780 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_792 : span (checks 7) 12 792 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_804 : span (checks 7) 12 804 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_816 : span (checks 7) 12 816 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_828 : span (checks 7) 12 828 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_840 : span (checks 7) 12 840 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_852 : span (checks 7) 12 852 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block7_864 : span (checks 7) 8 864 = true := by decide +kernel

lemma entire7 : span (checks 7) 872 0 = true := (@span_join (checks 7) 432 0 440 (@span_join (checks 7) 216 0 216 (@span_join (checks 7) 108 0 108 (@span_join (checks 7) 48 0 60 (@span_join (checks 7) 24 0 24 (@span_join (checks 7) 12 0 12 block7_0 block7_12) (@span_join (checks 7) 12 24 12 block7_24 block7_36)) (@span_join (checks 7) 24 48 36 (@span_join (checks 7) 12 48 12 block7_48 block7_60) (@span_join (checks 7) 12 72 24 block7_72 (@span_join (checks 7) 12 84 12 block7_84 block7_96)))) (@span_join (checks 7) 48 108 60 (@span_join (checks 7) 24 108 24 (@span_join (checks 7) 12 108 12 block7_108 block7_120) (@span_join (checks 7) 12 132 12 block7_132 block7_144)) (@span_join (checks 7) 24 156 36 (@span_join (checks 7) 12 156 12 block7_156 block7_168) (@span_join (checks 7) 12 180 24 block7_180 (@span_join (checks 7) 12 192 12 block7_192 block7_204))))) (@span_join (checks 7) 108 216 108 (@span_join (checks 7) 48 216 60 (@span_join (checks 7) 24 216 24 (@span_join (checks 7) 12 216 12 block7_216 block7_228) (@span_join (checks 7) 12 240 12 block7_240 block7_252)) (@span_join (checks 7) 24 264 36 (@span_join (checks 7) 12 264 12 block7_264 block7_276) (@span_join (checks 7) 12 288 24 block7_288 (@span_join (checks 7) 12 300 12 block7_300 block7_312)))) (@span_join (checks 7) 48 324 60 (@span_join (checks 7) 24 324 24 (@span_join (checks 7) 12 324 12 block7_324 block7_336) (@span_join (checks 7) 12 348 12 block7_348 block7_360)) (@span_join (checks 7) 24 372 36 (@span_join (checks 7) 12 372 12 block7_372 block7_384) (@span_join (checks 7) 12 396 24 block7_396 (@span_join (checks 7) 12 408 12 block7_408 block7_420)))))) (@span_join (checks 7) 216 432 224 (@span_join (checks 7) 108 432 108 (@span_join (checks 7) 48 432 60 (@span_join (checks 7) 24 432 24 (@span_join (checks 7) 12 432 12 block7_432 block7_444) (@span_join (checks 7) 12 456 12 block7_456 block7_468)) (@span_join (checks 7) 24 480 36 (@span_join (checks 7) 12 480 12 block7_480 block7_492) (@span_join (checks 7) 12 504 24 block7_504 (@span_join (checks 7) 12 516 12 block7_516 block7_528)))) (@span_join (checks 7) 48 540 60 (@span_join (checks 7) 24 540 24 (@span_join (checks 7) 12 540 12 block7_540 block7_552) (@span_join (checks 7) 12 564 12 block7_564 block7_576)) (@span_join (checks 7) 24 588 36 (@span_join (checks 7) 12 588 12 block7_588 block7_600) (@span_join (checks 7) 12 612 24 block7_612 (@span_join (checks 7) 12 624 12 block7_624 block7_636))))) (@span_join (checks 7) 108 648 116 (@span_join (checks 7) 48 648 60 (@span_join (checks 7) 24 648 24 (@span_join (checks 7) 12 648 12 block7_648 block7_660) (@span_join (checks 7) 12 672 12 block7_672 block7_684)) (@span_join (checks 7) 24 696 36 (@span_join (checks 7) 12 696 12 block7_696 block7_708) (@span_join (checks 7) 12 720 24 block7_720 (@span_join (checks 7) 12 732 12 block7_732 block7_744)))) (@span_join (checks 7) 60 756 56 (@span_join (checks 7) 24 756 36 (@span_join (checks 7) 12 756 12 block7_756 block7_768) (@span_join (checks 7) 12 780 24 block7_780 (@span_join (checks 7) 12 792 12 block7_792 block7_804))) (@span_join (checks 7) 24 816 32 (@span_join (checks 7) 12 816 12 block7_816 block7_828) (@span_join (checks 7) 12 840 20 block7_840 (@span_join (checks 7) 12 852 8 block7_852 block7_864)))))))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_0 : span (checks 8) 12 0 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_12 : span (checks 8) 12 12 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_24 : span (checks 8) 12 24 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_36 : span (checks 8) 12 36 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block8_48 : span (checks 8) 3 48 = true := by decide +kernel

lemma entire8 : span (checks 8) 51 0 = true := (@span_join (checks 8) 24 0 27 (@span_join (checks 8) 12 0 12 block8_0 block8_12) (@span_join (checks 8) 12 24 15 block8_24 (@span_join (checks 8) 12 36 3 block8_36 block8_48)))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma block9_0 : span (checks 9) 1 0 = true := by decide +kernel

lemma entire9 : span (checks 9) 1 0 = true := block9_0

set_option maxRecDepth 80000 in
set_option maxHeartbeats 2000000 in
theorem lower : ∀ s : Nat, HasCircuitSize 6 target s → 10 ≤ s := by
  refine prove_base 6 98 9 target rows roots hint count lookup parents
    ⟨pt 6 0, pt 6 26, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok entire0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok entire9 i (Nat.zero_le i) hi)

end One

end Leaf
end PEqualNP.Outside.V_meta_111118__k12_aux

namespace PEqualNP.Outside.V_meta_111118__k12_aux.Helpers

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

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end PEqualNP.Outside.V_meta_111118__k12_aux.Helpers

namespace PEqualNP.Outside.V_meta_111118__k12_aux.Helpers

open PEqualNP.CircuitLowerBounds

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

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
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

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end PEqualNP.Outside.V_meta_111118__k12_aux.Helpers

namespace PEqualNP.Outside.V_meta_111118__k12_aux.Helpers

open PEqualNP.CircuitLowerBounds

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

abbrev Stat := Sum Bool Nat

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
  List.ofFn (fun i : Fin n => (Sum.inr (i : Nat) : Stat)) ++ [(Sum.inl b : Stat)]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : Nat) : Stat))).length = n := by simp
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

end PEqualNP.Outside.V_meta_111118__k12_aux.Helpers

namespace PEqualNP.Outside.V_meta_111118__k12_aux.Helpers

open PEqualNP.CircuitLowerBounds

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

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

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
      ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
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

def par (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

theorem par_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    par (n + 1) (Fin.snoc y b) = xor (par n y) b := by
  unfold par
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  generalize (∑ i : Fin n, if y i = true then 1 else 0) = S
  have h := Nat.mod_two_eq_zero_or_one S
  cases b <;> rcases h with h | h <;> simp [Nat.add_mod, h]

theorem par_lower : ∀ (n : ℕ) (c : Bool) (s : ℕ),
    HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) c) s →
      2 * n ≤ s := by
  intro n
  induction n with
  | zero => intro c s _; omega
  | succ n ih =>
    intro c s h
    have hdep : ∃ x : Fin (n + 1 + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c)
          (Function.update x (Fin.last (n + 1)) (!x (Fin.last (n + 1))))
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) x := by
      refine ⟨Fin.snoc (fun _ => false) false, ?_⟩
      simp only [Fin.snoc_last, Fin.update_snoc_last, par_snoc]
      simp
    have hnc : ∀ b : Bool, ∃ y y' : Fin (n + 1) → Bool,
        (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b)
        ≠ (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y' b) := by
      intro b
      refine ⟨Fin.snoc (fun _ => false) false, Fin.snoc (fun _ => false) true, ?_⟩
      simp only [par_snoc]
      simp
    obtain ⟨b, s', hs, h'⟩ := gate_elim_two (n + 1) _ s hdep hnc h
    have e : (fun y : Fin (n + 1) → Bool =>
          (fun x : Fin (n + 1 + 1) → Bool => xor (par (n + 1 + 1) x) c) (Fin.snoc y b))
        = fun y : Fin (n + 1) → Bool => xor (par (n + 1) y) (xor b c) := by
      funext y
      show xor (par (n + 1 + 1) (Fin.snoc y b)) c = _
      rw [par_snoc]
      cases par (n + 1) y <;> cases b <;> cases c <;> rfl
    rw [e] at h'
    have := ih _ _ h'
    omega

theorem parity_lower : ∀ (n s : ℕ),
    HasCircuitSize n (fun x : Fin n → Bool =>
      decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)) s →
    2 * (n - 1) ≤ s := by
  intro n s h
  cases n with
  | zero => omega
  | succ n =>
    have e : (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false)
        = fun x : Fin (n + 1) → Bool =>
          decide ((Finset.univ.filter fun i : Fin (n + 1) => x i = true).card % 2 = 1) := by
      funext x
      simp [par]
    have h' : HasCircuitSize (n + 1)
        (fun x : Fin (n + 1) → Bool => xor (par (n + 1) x) false) s := by
      rw [e]; exact h
    have := par_lower n false s h'
    omega

end PEqualNP.Outside.V_meta_111118__k12_aux.Helpers

namespace PEqualNP.Outside.V_meta_111118__k12_aux.Helpers.PermInputs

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

theorem gate_elim_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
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
  have hnc' : ∀ b : Bool, ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    intro b
    obtain ⟨x, y, hxy⟩ := hnc b
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨b, s', hs, h'⟩ := gate_elim_two n _ s hdep' hnc' hg
  refine ⟨b, s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''

theorem fix_many {N : ℕ} (T : Finset (Fin N)) (hT : T.Nonempty) :
    ∀ (L : List (Fin N)) (f : (Fin N → Bool) → Bool), L.Nodup → (∀ p ∈ L, p ∉ T) →
    (∀ (a : Fin N → Bool) (pre post : List (Fin N)) (p : Fin N), L = pre ++ p :: post →
      ∃ x : Fin N → Bool, (∀ q ∈ pre, x q = a q) ∧ f (Function.update x p (!x p)) ≠ f x) →
    (∀ (a : Fin N → Bool), ∀ i ∈ T, ∃ x : Fin N → Bool, (∀ q ∈ L, x q = a q) ∧
      f (Function.update x i (!x i)) ≠ f x) →
    ∀ s : ℕ, HasCircuitSize N f s → T.card + 2 * L.length ≤ s + 1 := by
  obtain ⟨i0, hi0⟩ := hT
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i0.2; omega⟩
  intro L
  induction L with
  | nil =>
    intro f _ _ _ hC s h
    have := dep_lower_set (n + 1) f T (fun i hi => by
      obtain ⟨x, _, hx⟩ := hC (fun _ => false) i hi
      exact ⟨x, hx⟩) s h
    simpa using this
  | cons p L ih =>
    intro f hnd hdis hA hC s h
    have hpL : p ∉ L := (List.nodup_cons.1 hnd).1
    have hpT : p ∉ T := hdis p List.mem_cons_self
    have hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x := by
      obtain ⟨x, _, hx⟩ := hA (fun _ => false) [] L p rfl
      exact ⟨x, hx⟩
    have hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
        f (Function.update x p b) ≠ f (Function.update y p b) := by
      intro b
      obtain ⟨x, hxa, hx⟩ := hC (fun _ => b) i0 hi0
      have hxp : x p = b := hxa p List.mem_cons_self
      have hi0p : i0 ≠ p := fun e => hpT (e ▸ hi0)
      refine ⟨Function.update x i0 (!x i0), x, ?_⟩
      have e1 : Function.update (Function.update x i0 (!x i0)) p b
          = Function.update x i0 (!x i0) :=
        Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hi0p), hxp])
      have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
      rw [e1, e2]
      exact hx
    obtain ⟨b, s', hs, h'⟩ := gate_elim_at n f p s hdep hnc h
    have := ih (fun x => f (Function.update x p b)) (List.nodup_cons.1 hnd).2
      (fun q hq => hdis q (List.mem_cons_of_mem _ hq)) ?_ ?_ s' h'
    · simp only [List.length_cons]; omega
    · intro a pre post p' hL
      obtain ⟨x, hxa, hx⟩ := hA (Function.update a p b) (p :: pre) post p' (by rw [hL]; rfl)
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hp' : p' ≠ p := by
        intro e; apply hpL; rw [← e, hL]; simp
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := by
          intro e; apply hpL; rw [← e, hL]; simp [hq]
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x p' (!x p')) p b
            = Function.update x p' (!x p') :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hp'), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx
    · intro a i hi
      obtain ⟨x, hxa, hx⟩ := hC (Function.update a p b) i hi
      have hxp : x p = b := by
        rw [hxa p List.mem_cons_self, Function.update_self]
      have hip : i ≠ p := fun e => hpT (e ▸ hi)
      refine ⟨x, fun q hq => ?_, ?_⟩
      · have hqp : q ≠ p := fun e => hpL (e ▸ hq)
        rw [hxa q (List.mem_cons_of_mem _ hq), Function.update_of_ne hqp]
      · have e1 : Function.update (Function.update x i (!x i)) p b
            = Function.update x i (!x i) :=
          Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (Ne.symm hip), hxp])
        have e2 : Function.update x p b = x := Function.update_eq_self_iff.2 hxp.symm
        show f _ ≠ f _
        rw [e1, e2]
        exact hx

end PEqualNP.Outside.V_meta_111118__k12_aux.Helpers.PermInputs

namespace PEqualNP.Outside.V_meta_111118__k12_aux.Helpers.Forest

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_111118__k12_aux.Helpers.PermInputs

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
  have h' := PEqualNP.Outside.V_meta_111118__k12_aux.Helpers.gate_elim n _ b s hdep' hnc' hg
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

end PEqualNP.Outside.V_meta_111118__k12_aux.Helpers.Forest
namespace PEqualNP.Outside.V_meta_111118__k12_aux

def bits {n : Nat} (r : Nat) (i : Fin n) : Bool := r.testBit i
def tab {n : Nat} (t : Nat) (x : Fin n → Bool) : Bool := t.testBit (tableIndex x)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
lemma zero_lower (s : Nat) (hs : HasCircuitSize 6 (tab 18445896285484482560) s) : 10 ≤ s := by
  obtain ⟨b, m, le, co⟩ := Helpers.PermInputs.gate_elim_at 5 (tab 18445896285484482560) 0 s
    ⟨bits 28, by decide +kernel⟩ (by
      intro b
      cases b
      · exact ⟨bits 26, bits 0, by decide +kernel⟩
      · exact ⟨bits 27, bits 1, by decide +kernel⟩) hs
  cases b
  · let π : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
    have q := Helpers.PermInputs.relabel_size π _ m co
    have eqv : (fun x : Fin 5 → Bool => tab 18445896285484482560 (Function.update (x ∘ π) (0 : Fin 6) false)) = Leaf.ZeroZero.target := by
      have h : ∀ x : Fin 5 → Bool, tab 18445896285484482560 (Function.update (x ∘ π) (0 : Fin 6) false) = Leaf.ZeroZero.target x := by decide +kernel
      exact funext h
    rw [eqv] at q
    have lb := Leaf.ZeroZero.lower m q
    omega
  · let π : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
    have q := Helpers.PermInputs.relabel_size π _ m co
    have eqv : (fun x : Fin 5 → Bool => tab 18445896285484482560 (Function.update (x ∘ π) (0 : Fin 6) true)) = Leaf.ZeroOne.target := by
      have h : ∀ x : Fin 5 → Bool, tab 18445896285484482560 (Function.update (x ∘ π) (0 : Fin 6) true) = Leaf.ZeroOne.target x := by decide +kernel
      exact funext h
    rw [eqv] at q
    have lb := Leaf.ZeroOne.lower m q
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
lemma circuit_lower (s : Nat) (hs : HasCircuitSize 7 (tab (18446744043643797248 * 18446744073709551616 + 18226067691968397312)) s) : 12 ≤ s := by
  obtain ⟨b, m, le, co⟩ := Helpers.PermInputs.gate_elim_at 6 (tab (18446744043643797248 * 18446744073709551616 + 18226067691968397312)) 0 s
    ⟨bits 98, by decide +kernel⟩ (by
      intro b
      cases b
      · exact ⟨bits 52, bits 0, by decide +kernel⟩
      · exact ⟨bits 53, bits 1, by decide +kernel⟩) hs
  cases b
  · let π : Fin 7 → Fin 6 := ![0, 0, 1, 2, 3, 4, 5]
    have q := Helpers.PermInputs.relabel_size π _ m co
    have eqv : (fun x : Fin 6 → Bool => tab (18446744043643797248 * 18446744073709551616 + 18226067691968397312) (Function.update (x ∘ π) (0 : Fin 7) false)) = tab 18445896285484482560 := by
      have h : ∀ x : Fin 6 → Bool, tab (18446744043643797248 * 18446744073709551616 + 18226067691968397312) (Function.update (x ∘ π) (0 : Fin 7) false) = tab 18445896285484482560 x := by decide +kernel
      exact funext h
    rw [eqv] at q
    have lb := zero_lower m q
    omega
  · let π : Fin 7 → Fin 6 := ![0, 0, 1, 2, 3, 4, 5]
    have q := Helpers.PermInputs.relabel_size π _ m co
    have eqv : (fun x : Fin 6 → Bool => tab (18446744043643797248 * 18446744073709551616 + 18226067691968397312) (Function.update (x ∘ π) (0 : Fin 7) true)) = Leaf.One.target := by
      have h : ∀ x : Fin 6 → Bool, tab (18446744043643797248 * 18446744073709551616 + 18226067691968397312) (Function.update (x ∘ π) (0 : Fin 7) true) = Leaf.One.target x := by decide +kernel
      exact funext h
    rw [eqv] at q
    have lb := Leaf.One.lower m q
    omega

def exampleCircuit : Circuit :=
  ⟨[⟨.or, [4, 6]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [4, 13]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [15, 6]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [7, 17]⟩], 18⟩

set_option maxRecDepth 130000 in
set_option maxHeartbeats 2000000 in
lemma circuit_upper : HasCircuitSize 7 (tab (18446744043643797248 * 18446744073709551616 + 18226067691968397312)) 12 := by
  refine ⟨exampleCircuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [exampleCircuit, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

end PEqualNP.Outside.V_meta_111118__k12_aux

theorem PEqualNP.Outside.V_meta_111118__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366323187272089609661663150080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366323187272089609661663150080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨PEqualNP.Outside.V_meta_111118__k12_aux.circuit_upper, PEqualNP.Outside.V_meta_111118__k12_aux.circuit_lower⟩
