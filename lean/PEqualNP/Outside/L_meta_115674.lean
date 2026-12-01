import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115674.P17187
namespace Transfer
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

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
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
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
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
theorem two_gates_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (s : ℕ)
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
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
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

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)

def pick (b t f : Bool) : Bool := Bool.rec (motive := fun _ => Bool) f t b

theorem pick_eq (b t f : Bool) : pick b t f = if b then t else f := by cases b <;> rfl

def bitN (s c : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s c) 1) 1

theorem bitN_eq (s c : ℕ) : bitN s c = s.testBit c := by
  have h1 : Nat.land (Nat.shiftRight s c) 1 = (s >>> c) % 2 := Nat.and_one_is_mod _
  have h2 : s.testBit c = decide ((s >>> c) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rw [h2]
  unfold bitN
  rw [h1]
  by_cases h : (s >>> c) % 2 = 1
  · rw [h]; rfl
  · rw [decide_eq_false h]
    exact Bool.eq_false_iff.2 fun hh => h (Nat.eq_of_beq_eq_true hh)

def ext1 (c s : ℕ) (L : List ℕ) (k : List ℕ → ℕ → Bool) : Bool :=
  pick (bitN s c) (k L s) (st (Nat.lor s (Nat.pow 2 c)) fun s' => k (c :: L) s')

def grow (z : ℕ) (ws : List ℕ) : ℕ → List ℕ → (List ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → ℕ → Bool) → Bool) (fun s L k => k L s)
    (fun b _ ih s L k => st (Nat.land z b) fun p => ext1 p s L fun L s =>
      st (Nat.lor z b) fun q => ext1 q s L fun L s => ih s L k) ws

def anyb (goal z : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun b _ ih => pick (Nat.beq (Nat.land z b) goal) true
      (pick (Nat.beq (Nat.lor z b) goal) true ih)) ws

def chk (M goal : ℕ) (ws L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z _ ih => pick (Nat.beq z goal) true (pick (Nat.beq (Nat.xor z M) goal) true
      (pick (anyb goal z ws) true ih))) L

def loop (goal : ℕ) (f : ℕ → List ℕ → Bool) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z post ih => pick (Nat.beq z goal) true (pick (f z post) true ih)) L

def srch (M goal : ℕ) (j : ℕ) : List ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → ℕ → List ℕ → Bool) (fun ws _ L => chk M goal ws L)
    (fun _ ih ws s L => loop goal (fun z post => st (Nat.xor z M) fun q => ext1 q s post fun L s =>
      grow z ws s L fun L s => ih (z :: ws) s L) L) j

theorem ext1_spec (c s : ℕ) (L : List ℕ) : ∃ L' s', (∀ k, ext1 c s L k = k L' s') ∧
    (∀ d ∈ L, d ∈ L') ∧ (c ∈ L' ∨ s.testBit c = true) ∧
    (∀ d, s'.testBit d = true → s.testBit d = true ∨ d ∈ L') := by
  by_cases h : s.testBit c = true
  · refine ⟨L, s, fun k => ?_, fun d hd => hd, .inr h, fun d hd => .inl hd⟩
    unfold ext1
    rw [bitN_eq, h]; rfl
  · refine ⟨c :: L, s ||| 2 ^ c, fun k => ?_, fun d hd => List.mem_cons_of_mem _ hd,
      .inl List.mem_cons_self, fun d hd => ?_⟩
    · unfold ext1
      rw [bitN_eq, Bool.eq_false_iff.2 h]; rfl
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hd
      rcases hd with hd | hd
      · exact .inl hd
      · have : c = d := of_decide_eq_true hd
        exact .inr (this ▸ List.mem_cons_self)

theorem grow_spec (z : ℕ) : ∀ (ws : List ℕ) (s : ℕ) (L : List ℕ), ∃ L' s',
    (∀ k, grow z ws s L k = k L' s') ∧ (∀ d ∈ L, d ∈ L') ∧
    (∀ b ∈ ws, (z &&& b ∈ L' ∨ s.testBit (z &&& b) = true) ∧
      (z ||| b ∈ L' ∨ s.testBit (z ||| b) = true)) ∧
    (∀ d, s'.testBit d = true → s.testBit d = true ∨ d ∈ L') := by
  intro ws
  induction ws with
  | nil => intro s L; exact ⟨L, s, fun k => rfl, fun d hd => hd, by simp, fun d hd => .inl hd⟩
  | cons b ws ih =>
    intro s L
    obtain ⟨L1, s1, e1, m1, c1, t1⟩ := ext1_spec (z &&& b) s L
    obtain ⟨L2, s2, e2, m2, c2, t2⟩ := ext1_spec (z ||| b) s1 L1
    obtain ⟨L3, s3, e3, m3, c3, t3⟩ := ih s2 L2
    have back1 : ∀ d, s1.testBit d = true → d ∈ L3 ∨ s.testBit d = true := fun d hd =>
      (t1 d hd).elim .inr fun h => .inl (m3 d (m2 d h))
    have back2 : ∀ d, s2.testBit d = true → d ∈ L3 ∨ s.testBit d = true := fun d hd =>
      (t2 d hd).elim (back1 d) fun h => .inl (m3 d h)
    refine ⟨L3, s3, fun k => ?_, fun d hd => m3 d (m2 d (m1 d hd)), ?_, ?_⟩
    · change ext1 (z &&& b) s L (fun L s => ext1 (z ||| b) s L fun L s => grow z ws s L k) = _
      rw [e1, e2, e3]
    · intro b' hb'
      rcases List.mem_cons.1 hb' with rfl | hb'
      · refine ⟨c1.imp (fun h => m3 _ (m2 _ h)) id, ?_⟩
        rcases c2 with h | h
        · exact .inl (m3 _ h)
        · exact back1 _ h
      · obtain ⟨p, q⟩ := c3 b' hb'
        exact ⟨p.elim .inl (back2 _), q.elim .inl (back2 _)⟩
    · intro d hd
      rcases t3 d hd with h | h
      · exact (back2 d h).symm
      · exact .inr h

def Ob (M : ℕ) (ws : List ℕ) (d : ℕ) : Prop :=
  d = M ∨ (∃ a ∈ ws, d = a ^^^ M) ∨ ∃ a ∈ ws, ∃ b ∈ ws, d = a &&& b ∨ d = a ||| b

def Der (M : ℕ) : List ℕ → List ℕ → Prop
  | _, [] => True
  | ws, d :: D => (d ∈ 0 :: ws ∨ Ob M ws d) ∧ Der M (d :: ws) D

theorem Ob_mono {M : ℕ} {ws ws' : List ℕ} (h : ∀ x ∈ 0 :: ws, x ∈ 0 :: ws') {d : ℕ}
    (hd : d ∈ 0 :: ws ∨ Ob M ws d) : d ∈ 0 :: ws' ∨ Ob M ws' d := by
  have hz : ∀ x ∈ ws, x = 0 ∨ x ∈ ws' := fun x hx => List.mem_cons.1 (h x (List.mem_cons_of_mem _ hx))
  have m0 : (0 : ℕ) ∈ 0 :: ws' := List.mem_cons_self
  rcases hd with hd | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact .inl (h d hd)
  · exact .inr (.inl rfl)
  · rcases hz a ha with rfl | ha
    · exact .inr (.inl (by simp))
    · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
  · rcases hz a ha with rfl | ha
    · exact .inl (by simp)
    · rcases hz b hb with rfl | hb
      · exact .inl (by simp)
      · exact .inr (.inr (.inr ⟨a, ha, b, hb, .inl rfl⟩))
  · rcases hz a ha with rfl | ha
    · exact .inl (by simpa using h b (List.mem_cons_of_mem _ hb))
    · rcases hz b hb with rfl | hb
      · exact .inl (by simpa using Or.inr ha)
      · exact .inr (.inr (.inr ⟨a, ha, b, hb, .inr rfl⟩))

theorem Der_mono (M : ℕ) : ∀ (D ws ws' : List ℕ), (∀ x ∈ 0 :: ws, x ∈ 0 :: ws') →
    Der M ws D → Der M ws' D := by
  intro D
  induction D with
  | nil => intro ws ws' _ _; trivial
  | cons d D ih =>
    intro ws ws' h hD
    refine ⟨Ob_mono h hD.1, ih _ _ ?_ hD.2⟩
    intro x hx
    simp only [List.mem_cons] at hx h ⊢
    rcases hx with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · rcases h x (.inr hx) with h | h
      · exact .inl h
      · exact .inr (.inr h)

theorem Der_filter (M z : ℕ) : ∀ (D ws ws' : List ℕ), (∀ x ∈ 0 :: ws, x ∈ 0 :: ws') → z ∈ ws' →
    Der M ws D → Der M ws' (D.filter fun x => decide (x ≠ z)) := by
  intro D
  induction D with
  | nil => intro ws ws' _ _ _; trivial
  | cons d D ih =>
    intro ws ws' h hz hD
    have hsub : ∀ ws'' : List ℕ, (∀ x ∈ 0 :: ws', x ∈ 0 :: ws'') → d ∈ 0 :: ws'' →
        ∀ x ∈ 0 :: d :: ws, x ∈ 0 :: ws'' := by
      intro ws'' h2 hd x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hd
        · exact h2 x (h x (List.mem_cons_of_mem _ hx))
    by_cases hdz : d = z
    · subst hdz
      rw [List.filter_cons_of_neg (by simp)]
      exact ih _ _ (hsub ws' (fun x hx => hx) (List.mem_cons_of_mem _ hz)) hz hD.2
    · rw [List.filter_cons_of_pos (by simpa using hdz)]
      refine ⟨Ob_mono h hD.1, ih _ _ (hsub (d :: ws') ?_ (by simp)) (List.mem_cons_of_mem _ hz) hD.2⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)

theorem Der_first (M goal : ℕ) (ws : List ℕ) (hg : goal ∉ 0 :: ws) : ∀ D : List ℕ, Der M ws D →
    goal ∈ D → ∃ d ∈ D, d ∉ 0 :: ws ∧ Ob M ws d := by
  intro D
  induction D with
  | nil => intro _ h; simp at h
  | cons d D ih =>
    intro hD hgD
    by_cases hd : d ∈ 0 :: ws
    · have hne : goal ≠ d := fun e => hg (e ▸ hd)
      have hD' : Der M ws D := Der_mono M D (d :: ws) ws (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hd
          · exact List.mem_cons_of_mem _ hx) hD.2
      obtain ⟨e, he, h⟩ := ih hD' ((List.mem_cons.1 hgD).resolve_left hne)
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩
    · exact ⟨d, List.mem_cons_self, hd, hD.1.resolve_left hd⟩

theorem Ob_cons {M z d : ℕ} {ws : List ℕ} (h : Ob M (z :: ws) d) :
    Ob M ws d ∨ d = z ^^^ M ∨ (∃ b ∈ ws, d = z &&& b ∨ d = z ||| b) ∨ d ∈ 0 :: z :: ws := by
  rcases h with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hd⟩
  · exact .inl (.inl rfl)
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr (.inl rfl)
    · exact .inl (.inr (.inl ⟨a, ha, rfl⟩))
  · rcases List.mem_cons.1 ha with ea | ha'
    · rcases List.mem_cons.1 hb with eb | hb'
      · refine .inr (.inr (.inr ?_))
        subst ea; subst eb
        rcases hd with rfl | rfl <;> simp
      · subst ea
        exact .inr (.inr (.inl ⟨b, hb', hd⟩))
    · rcases List.mem_cons.1 hb with eb | hb'
      · refine .inr (.inr (.inl ⟨a, ha', ?_⟩))
        subst eb
        rcases hd with rfl | rfl
        · exact .inl (Nat.and_comm _ _)
        · exact .inr (Nat.or_comm _ _)
      · exact .inl (.inr (.inr ⟨a, ha', b, hb', hd⟩))

theorem pick_true {b t f : Bool} (h : b = true ∧ t = true ∨ b = false ∧ f = true) :
    pick b t f = true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem pick_or {b f : Bool} (h : b = true ∨ f = true) : pick b true f = true := by
  cases b
  · exact (h.resolve_left (by simp))
  · rfl

theorem beq_self (a : ℕ) : Nat.beq a a = true := Nat.beq_refl a

theorem anyb_true (goal z : ℕ) (ws : List ℕ) (h : ∃ b ∈ ws, goal = z &&& b ∨ goal = z ||| b) :
    anyb goal z ws = true := by
  induction ws with
  | nil => simp at h
  | cons c ws ih =>
    change pick (Nat.beq (z &&& c) goal) true (pick (Nat.beq (z ||| c) goal) true (anyb goal z ws)) = true
    obtain ⟨b, hb, hd⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · rcases hd with rfl | rfl
      · exact pick_or (.inl (beq_self _))
      · exact pick_or (.inr (pick_or (.inl (beq_self _))))
    · exact pick_or (.inr (pick_or (.inr (ih ⟨b, hb, hd⟩))))

theorem chk_true (M goal : ℕ) (ws L : List ℕ)
    (h : ∃ z ∈ L, z = goal ∨ goal = z ^^^ M ∨ ∃ b ∈ ws, goal = z &&& b ∨ goal = z ||| b) :
    chk M goal ws L = true := by
  induction L with
  | nil => simp at h
  | cons c L ih =>
    change pick (Nat.beq c goal) true (pick (Nat.beq (c ^^^ M) goal) true
      (pick (anyb goal c ws) true (chk M goal ws L))) = true
    obtain ⟨z, hz, hd⟩ := h
    rcases List.mem_cons.1 hz with rfl | hz
    · rcases hd with rfl | rfl | hd
      · exact pick_or (.inl (beq_self _))
      · exact pick_or (.inr (pick_or (.inl (beq_self _))))
      · exact pick_or (.inr (pick_or (.inr (pick_or (.inl (anyb_true _ _ _ hd))))))
    · exact pick_or (.inr (pick_or (.inr (pick_or (.inr (ih ⟨z, hz, hd⟩))))))

theorem srch_sound (M goal : ℕ) : ∀ (j : ℕ) (ws : List ℕ) (s : ℕ) (L D : List ℕ),
    Der M ws D → D.length ≤ j + 2 → goal ∈ D → goal ∉ 0 :: ws →
    (∀ d ∈ D, d ∉ 0 :: ws → Ob M ws d → d ∈ L) →
    (∀ d ∈ D, d ∉ 0 :: ws → s.testBit d = true → d ∈ L) → srch M goal j ws s L = true := by
  intro j
  induction j with
  | zero =>
    intro ws s L D hD hlen hgD hg h1 _
    change chk M goal ws L = true
    obtain ⟨z, hz, hz0, hzo⟩ := Der_first M goal ws hg D hD hgD
    have hzL := h1 z hz hz0 hzo
    by_cases hgo : Ob M ws goal
    · exact chk_true _ _ _ _ ⟨goal, h1 goal hgD hg hgo, .inl rfl⟩
    · have hzg : z ≠ goal := fun e => hgo (e ▸ hzo)
      match D, hD, hlen, hgD, hz with
      | [], _, _, hgD, _ => simp at hgD
      | [a], _, _, hgD, hz =>
        exact (hzg ((List.mem_singleton.1 hz).trans (List.mem_singleton.1 hgD).symm)).elim
      | [a, b], hD, _, hgD, hz =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hgD hz
        rcases hgD with rfl | rfl
        · exact (hgo (hD.1.resolve_left hg)).elim
        · rcases hz with rfl | rfl
          · have hb := hD.2.1
            have hgz : goal ∉ 0 :: z :: ws := by
              intro hm
              simp only [List.mem_cons] at hm hg
              rcases hm with h | h | h
              · exact hg (.inl h)
              · exact hzg h.symm
              · exact hg (.inr h)
            rcases Ob_cons (hb.resolve_left hgz) with h | h | h | h
            · exact (hgo h).elim
            · exact chk_true _ _ _ _ ⟨z, hzL, .inr (.inl h)⟩
            · exact chk_true _ _ _ _ ⟨z, hzL, .inr (.inr h)⟩
            · exact (hgz h).elim
          · exact (hzg rfl).elim
      | _ :: _ :: _ :: _, _, hlen, _, _ => simp at hlen
  | succ j ih =>
    intro ws s L D hD hlen hgD hg h1 h2
    set f : ℕ → List ℕ → Bool := fun z post => st (Nat.xor z M) fun q => ext1 q s post fun L s =>
      grow z ws s L fun L s => srch M goal j (z :: ws) s L with hf
    change loop goal f L = true
    induction L with
    | nil =>
      obtain ⟨z, hz, hz0, hzo⟩ := Der_first M goal ws hg D hD hgD
      exact absurd (h1 z hz hz0 hzo) (by simp)
    | cons z post ihL =>
      change pick (Nat.beq z goal) true (pick (f z post) true (loop goal f post)) = true
      by_cases hzD : z ∈ D ∧ z ∉ 0 :: ws
      · obtain ⟨hzD, hz0⟩ := hzD
        by_cases hzg : z = goal
        · subst hzg; exact pick_or (.inl (beq_self _))
        · refine pick_or (.inr (pick_or (.inl ?_)))
          obtain ⟨L1, s1, e1, m1, c1, t1⟩ := ext1_spec (z ^^^ M) s post
          obtain ⟨L2, s2, e2, m2, c2, t2⟩ := grow_spec z ws s1 L1
          have hfz : f z post = srch M goal j (z :: ws) s2 L2 := by
            change ext1 (z ^^^ M) s post (fun L s => grow z ws s L fun L s => srch M goal j (z :: ws) s L) = _
            rw [e1, e2]
          rw [hfz]
          have hback : ∀ d ∈ D, d ∉ 0 :: z :: ws → d ∈ z :: post → d ∈ L2 := by
            intro d _ hd hm
            rcases List.mem_cons.1 hm with rfl | hm
            · exact (hd (by simp)).elim
            · exact m2 d (m1 d hm)
          have hd0 : ∀ d, d ∉ 0 :: z :: ws → d ∉ 0 :: ws := by
            intro d hd hm
            simp only [List.mem_cons] at hd hm
            exact hd (hm.elim .inl fun h => .inr (.inr h))
          have hs1 : ∀ d ∈ D, d ∉ 0 :: z :: ws → s1.testBit d = true → d ∈ L2 := by
            intro d hdD hd hb
            rcases t1 d hb with h | h
            · exact hback d hdD hd (h2 d hdD (hd0 d hd) h)
            · exact m2 d h
          have hmem : ∀ d ∈ D.filter (fun x => decide (x ≠ z)), d ∈ D := fun d hd =>
            (List.mem_filter.1 hd).1
          refine ih (z :: ws) s2 L2 (D.filter fun x => decide (x ≠ z)) ?_ ?_ ?_ ?_ ?_ ?_
          · exact Der_filter M z D ws (z :: ws) (fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) List.mem_cons_self hD
          · have : (D.filter fun x => decide (x ≠ z)).length < D.length :=
              List.length_filter_lt_length_iff_exists.2 ⟨z, hzD, by simp⟩
            omega
          · exact List.mem_filter.2 ⟨hgD, by simpa using fun e => hzg e.symm⟩
          · intro hm
            simp only [List.mem_cons] at hm hg
            rcases hm with h | h | h
            · exact hg (.inl h)
            · exact hzg h.symm
            · exact hg (.inr h)
          · intro d hd hd1 hdo
            have hdD := hmem d hd
            rcases Ob_cons hdo with h | h | ⟨b, hb, h⟩ | h
            · exact hback d hdD hd1 (h1 d hdD (hd0 d hd1) h)
            · subst h
              rcases c1 with h | h
              · exact m2 _ h
              · exact hback _ hdD hd1 (h2 _ hdD (hd0 _ hd1) h)
            · rcases h with rfl | rfl
              · exact (c2 b hb).1.elim id (hs1 _ hdD hd1)
              · exact (c2 b hb).2.elim id (hs1 _ hdD hd1)
            · exact (hd1 h).elim
          · intro d hd hd1 hb
            have hdD := hmem d hd
            rcases t2 d hb with h | h
            · exact hs1 d hdD hd1 h
            · exact h
      · refine pick_or (.inr (pick_or (.inr (ihL ?_ ?_))))
        · intro d hd hd0 ho
          rcases List.mem_cons.1 (h1 d hd hd0 ho) with rfl | h
          · exact (hzD ⟨hd, hd0⟩).elim
          · exact h
        · intro d hd hd0 hb
          rcases List.mem_cons.1 (h2 d hd hd0 hb) with rfl | h
          · exact (hzD ⟨hd, hd0⟩).elim
          · exact h

def Cov (R : ℕ) (ws : List ℕ) (w : ℕ → List Bool) : Prop :=
  ∀ i, ∃ t ∈ 0 :: ws, ∀ r < R, (w r).getD i false = t.testBit r

theorem gate_cov (R M : ℕ) (hM : ∀ r < R, M.testBit r = true) (ws : List ℕ) (w : ℕ → List Bool)
    (hw : Cov R ws w) (g : Gate) (hg : Ok g) :
    ∃ z, (z ∈ 0 :: ws ∨ Ob M ws z) ∧ ∀ r < R,
      g.op.eval (g.inputs.map fun i => (w r).getD i false) = z.testBit r := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have notv : ∀ (a r : ℕ), r < R → (a ^^^ M).testBit r = !(a.testBit r) := by
    intro a r hr
    rw [Nat.testBit_xor, hM r hr]
    cases a.testBit r <;> rfl
  have z0 : (0 : ℕ) ∈ 0 :: ws := List.mem_cons_self
  have mNot : ∀ a ∈ 0 :: ws, a ^^^ M ∈ 0 :: ws ∨ Ob M ws (a ^^^ M) := by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr (.inl (by simp))
    · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
  have mAnd : ∀ a ∈ 0 :: ws, ∀ b ∈ 0 :: ws, a &&& b ∈ 0 :: ws ∨ Ob M ws (a &&& b) := by
    intro a ha b hb
    rcases List.mem_cons.1 ha with rfl | ha
    · simp
    · rcases List.mem_cons.1 hb with rfl | hb
      · simp
      · exact .inr (.inr (.inr ⟨a, ha, b, hb, .inl rfl⟩))
  have mOr : ∀ a ∈ 0 :: ws, ∀ b ∈ 0 :: ws, a ||| b ∈ 0 :: ws ∨ Ob M ws (a ||| b) := by
    intro a ha b hb
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inl (by simpa using hb)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact .inl (by simpa using Or.inr ha)
      · exact .inr (.inr (.inr ⟨a, ha, b, hb, .inr rfl⟩))
  match ins, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · exact ⟨0 ^^^ M, mNot 0 z0, fun r hr => by rw [notv 0 r hr]; simp [GateOp.eval]⟩
    · exact ⟨0, .inl z0, fun r hr => by simp [GateOp.eval]⟩
    · exact ⟨0 ^^^ M, mNot 0 z0, fun r hr => by rw [notv 0 r hr]; simp [GateOp.eval]⟩
  | [i], _ =>
    obtain ⟨a, ha, hav⟩ := hw i
    rcases hop with rfl | rfl | rfl
    · exact ⟨a, .inl ha, fun r hr => by
        simp only [List.map_cons, List.map_nil, hav r hr]; simp [GateOp.eval]⟩
    · exact ⟨a, .inl ha, fun r hr => by
        simp only [List.map_cons, List.map_nil, hav r hr]; simp [GateOp.eval]⟩
    · exact ⟨a ^^^ M, mNot a ha, fun r hr => by
        rw [notv a r hr]; simp only [List.map_cons, List.map_nil, hav r hr]; simp [GateOp.eval]⟩
  | [i, j], _ =>
    obtain ⟨a, ha, hav⟩ := hw i
    obtain ⟨b, hb, hbv⟩ := hw j
    rcases hop with rfl | rfl | rfl
    · exact ⟨a &&& b, mAnd a ha b hb, fun r hr => by
        rw [Nat.testBit_and]; simp only [List.map_cons, List.map_nil, hav r hr, hbv r hr]; simp [GateOp.eval]⟩
    · exact ⟨a ||| b, mOr a ha b hb, fun r hr => by
        rw [Nat.testBit_or]; simp only [List.map_cons, List.map_nil, hav r hr, hbv r hr]; simp [GateOp.eval]⟩
    · exact ⟨a ^^^ M, mNot a ha, fun r hr => by
        rw [notv a r hr]; simp only [List.map_cons, List.map_nil, hav r hr]; simp [GateOp.eval]⟩
  | _ :: _ :: _ :: _, hlen => simp at hlen

theorem to_der (R M : ℕ) (hM : ∀ r < R, M.testBit r = true) (o : ℕ) : ∀ (gs : List Gate) (ws : List ℕ)
    (w : ℕ → List Bool) (m : ℕ), (∀ g ∈ gs, Ok g) → (∀ r < R, (w r).length = m) → Cov R ws w →
    ∃ D, Der M ws D ∧ D.length = gs.length ∧
      ∃ t, (t ∈ 0 :: ws ∨ t ∈ D) ∧ ∀ r < R, (wiresFrom gs (w r)).getD o false = t.testBit r := by
  intro gs
  induction gs with
  | nil =>
    intro ws w m _ _ hw
    obtain ⟨t, ht, htv⟩ := hw o
    exact ⟨[], trivial, rfl, t, .inl ht, htv⟩
  | cons g gs ih =>
    intro ws w m hok hlen hw
    obtain ⟨z, hz, hzv⟩ := gate_cov R M hM ws w hw g (hok g List.mem_cons_self)
    obtain ⟨D, hD, hDl, t, ht, htv⟩ := ih (z :: ws)
      (fun r => w r ++ [g.op.eval (g.inputs.map fun i => (w r).getD i false)]) (m + 1)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) (fun r hr => by simp [hlen r hr]) (by
        intro i
        by_cases hi : i = m
        · subst hi
          refine ⟨z, by simp, fun r hr => ?_⟩
          rw [← hzv r hr]
          exact getD_snoc_len _ _ _ _ (hlen r hr)
        · obtain ⟨t, ht, htv⟩ := hw i
          refine ⟨t, ?_, fun r hr => ?_⟩
          · rcases List.mem_cons.1 ht with rfl | ht
            · simp
            · simp [ht]
          · rw [getD_snoc_ne _ _ _ _ (by rw [hlen r hr]; exact hi)]
            exact htv r hr)
    refine ⟨z :: D, ⟨hz, hD⟩, by simp [hDl], t, ?_, htv⟩
    rcases ht with ht | ht
    · rcases List.mem_cons.1 ht with rfl | ht
      · simp
      · rcases List.mem_cons.1 ht with rfl | ht
        · simp
        · exact .inl (List.mem_cons_of_mem _ ht)
    · exact .inr (List.mem_cons_of_mem _ ht)

def W0 : List ℕ := [7, 56, 448, 73, 146, 292]

def L0 : List ℕ := [511, 63, 455, 504, 1, 79, 8, 121, 64, 457, 2, 151, 16, 186, 128, 466, 219, 4,
  295, 32, 316, 256, 484, 365, 438]

def raw (M : ℕ) (ws : List ℕ) : List ℕ :=
  M :: (ws.map fun a => a ^^^ M) ++ ws.flatMap fun a => ws.flatMap fun b => [a &&& b, a ||| b]

theorem raw_mem {M : ℕ} {ws : List ℕ} {d : ℕ} (h : Ob M ws d) : d ∈ raw M ws := by
  unfold raw
  rcases h with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, h⟩
  · simp
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, ?_⟩⟩)
    rcases h with rfl | rfl <;> simp

theorem raw_L0 : ∀ d ∈ raw 511 W0, d ∈ 0 :: W0 ∨ d ∈ L0 := by decide +kernel

def maskOf (l : List ℕ) : ℕ := l.foldr (fun c m => m ||| 2 ^ c) 0

theorem maskOf_bit (l : List ℕ) (d : ℕ) (h : (maskOf l).testBit d = true) : d ∈ l := by
  induction l with
  | nil => simp [maskOf] at h
  | cons c l ih =>
    change (maskOf l ||| 2 ^ c).testBit d = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · have : c = d := of_decide_eq_true h
      exact this ▸ List.mem_cons_self

def seen0 : ℕ := 6756278264645804627077973060856148259526718073466519407968896533989437490412491062901373979313941092812702659559342377725348607425508021385093378222391703

theorem seen0_eq : seen0 = maskOf (0 :: W0 ++ L0) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem srch_false : srch 511 238 3 W0 seen0 L0 = false := by decide +kernel

def ind {m : ℕ} (p q : Fin m) : Fin m → Bool := fun i => decide (i = p ∨ i = q)

theorem ind_update {m : ℕ} (p q c : Fin m) (hp : c ≠ p) (hq : c ≠ q) :
    Function.update (ind p q) c false = ind p q := by
  funext i
  by_cases h : i = c
  · subst h
    rw [Function.update_self]
    simp [ind, hp, hq]
  · rw [Function.update_of_ne h]

structure Rep {m : ℕ} (N : ℕ) (F : (Fin m → Bool) → Bool) (a b : Fin N → Fin m) : Prop where
  val : ∀ u v, F (ind (a u) (b v)) = decide (u ≠ v)
  dis : ∀ u v, a u ≠ b v

theorem Rep.injA {m N : ℕ} {F : (Fin m → Bool) → Bool} {a b : Fin N → Fin m} (h : Rep N F a b)
    {u v : Fin N} (hne : u ≠ v) : a u ≠ a v := by
  intro e
  have h1 := h.val u u
  have h2 := h.val v u
  rw [e, h2] at h1
  simp [hne.symm] at h1

theorem Rep.injB {m N : ℕ} {F : (Fin m → Bool) → Bool} {a b : Fin N → Fin m} (h : Rep N F a b)
    {u v : Fin N} (hne : u ≠ v) : b u ≠ b v := by
  intro e
  have h1 := h.val u u
  have h2 := h.val u v
  rw [← e, h1] at h2
  simp [hne] at h2

theorem Rep.sub {m N : ℕ} {F G : (Fin m → Bool) → Bool} {a b : Fin (N + 1) → Fin m} (h : Rep (N + 1) F a b)
    (u : Fin (N + 1))
    (hG : ∀ v w, v ≠ u → w ≠ u → G (ind (a v) (b w)) = F (ind (a v) (b w))) :
    Rep N G (fun i => a (u.succAbove i)) (fun i => b (u.succAbove i)) := by
  refine ⟨fun v w => ?_, fun v w => h.dis _ _⟩
  rw [hG _ _ (Fin.succAbove_ne u v) (Fin.succAbove_ne u w), h.val]
  by_cases e : v = w
  · simp [e]
  · simp [e, (Fin.succAbove_right_injective (p := u)).eq_iff]

theorem base {m : ℕ} (F : (Fin m → Bool) → Bool) (a b : Fin 3 → Fin m) (h : Rep 3 F a b) (s : ℕ)
    (hs : HasCircuitSize m F s) : 6 ≤ s := by
  by_contra hlt
  obtain ⟨C, ok, hsz, hev⟩ := hs
  have hsz' : C.gates.length ≤ s := hsz
  let au : ℕ → Fin 3 := fun r => Fin.ofNat 3 (r / 3)
  let bv : ℕ → Fin 3 := fun r => Fin.ofNat 3 (r % 3)
  let w : ℕ → List Bool := fun r => List.ofFn (ind (a (au r)) (b (bv r)))
  have hA : ∀ u : Fin 3, ∃ t ∈ W0, ∀ r < 9, t.testBit r = decide (u = au r) := by decide +kernel
  have hB : ∀ u : Fin 3, ∃ t ∈ W0, ∀ r < 9, t.testBit r = decide (u = bv r) := by decide +kernel
  have hcov : Cov 9 W0 w := by
    intro i
    by_cases hi : i < m
    · have hg : ∀ r, (w r).getD i false = decide (⟨i, hi⟩ = a (au r) ∨ ⟨i, hi⟩ = b (bv r)) := by
        intro r
        rw [List.getD_eq_getElem _ _ (by simpa [w] using hi), List.getElem_ofFn]
        rfl
      by_cases h1 : ∃ u, a u = ⟨i, hi⟩
      · obtain ⟨u, hu⟩ := h1
        obtain ⟨t, ht, htv⟩ := hA u
        refine ⟨t, List.mem_cons_of_mem _ ht, fun r hr => ?_⟩
        rw [hg r, htv r hr, ← hu]
        apply decide_eq_decide.2
        constructor
        · rintro (e | e)
          · by_contra hne
            exact h.injA hne e
          · exact (h.dis _ _ e).elim
        · intro e
          exact .inl (by rw [e])
      · by_cases h2 : ∃ u, b u = ⟨i, hi⟩
        · obtain ⟨u, hu⟩ := h2
          obtain ⟨t, ht, htv⟩ := hB u
          refine ⟨t, List.mem_cons_of_mem _ ht, fun r hr => ?_⟩
          rw [hg r, htv r hr, ← hu]
          apply decide_eq_decide.2
          constructor
          · rintro (e | e)
            · exact (h.dis _ _ e.symm).elim
            · by_contra hne
              exact h.injB hne e
          · intro e
            exact .inr (by rw [e])
        · refine ⟨0, List.mem_cons_self, fun r hr => ?_⟩
          rw [hg r, Nat.zero_testBit]
          apply decide_eq_false
          rintro (e | e)
          · exact h1 ⟨_, e.symm⟩
          · exact h2 ⟨_, e.symm⟩
    · refine ⟨0, List.mem_cons_self, fun r hr => ?_⟩
      rw [List.getD_eq_default _ _ (by simpa [w] using hi)]
      simp
  have hM : ∀ r < 9, (511 : ℕ).testBit r = true := by decide +kernel
  obtain ⟨D, hD, hDl, t, ht, htv⟩ := to_der 9 511 hM C.output C.gates W0 w m ok
    (fun r _ => by simp [w]) hcov
  have hgb : ∀ r < 9, decide (au r ≠ bv r) = (238 : ℕ).testBit r := by decide +kernel
  have htg : ∀ r < 9, t.testBit r = (238 : ℕ).testBit r := by
    intro r hr
    rw [← htv r hr, ← hgb r hr, ← h.val (au r) (bv r)]
    exact hev _
  have bound : ∀ (D ws : List ℕ), (∀ x ∈ ws, x < 512) → Der 511 ws D → ∀ x ∈ D, x < 512 := by
    intro D
    induction D with
    | nil => intro ws _ _ x hx; simp at hx
    | cons d D ih =>
      intro ws hws hD x hx
      have hd : d < 512 := by
        rcases hD.1 with hd | rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
        · rcases List.mem_cons.1 hd with rfl | hd
          · norm_num
          · exact hws d hd
        · norm_num
        · exact Nat.xor_lt_two_pow (n := 9) (hws a ha) (by norm_num)
        · exact Nat.and_lt_two_pow (n := 9) a (hws b hb)
        · exact Nat.or_lt_two_pow (n := 9) (hws a ha) (hws b hb)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hd
      · exact ih (d :: ws) (fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hd
          · exact hws y hy) hD.2 x hx
  have hW : ∀ x ∈ 0 :: W0, x < 512 := by decide
  have ht512 : t < 2 ^ 9 := by
    rcases ht with ht | ht
    · exact hW t ht
    · exact bound D W0 (fun x hx => hW x (List.mem_cons_of_mem _ hx)) hD t ht
  have hteq : t = 238 := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 9
    · exact htg r hr
    · have hp : 2 ^ 9 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ht512 hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) hp)]
  subst hteq
  have hg0 : (238 : ℕ) ∉ 0 :: W0 := by decide
  have := srch_sound 511 238 3 W0 seen0 L0 D hD (by omega) (ht.resolve_left hg0) hg0
    (fun d _ hd ho => (raw_L0 d (raw_mem ho)).resolve_left hd)
    (fun d _ hd hb => by
      rw [seen0_eq] at hb
      rcases List.mem_append.1 (maskOf_bit _ _ hb) with h | h
      · exact (hd h).elim
      · exact h)
  rw [srch_false] at this
  exact Bool.noConfusion this

theorem indep {m : ℕ} {F : (Fin m → Bool) → Bool} {p : Fin m}
    (h : ¬ ∃ x : Fin m → Bool, F (Function.update x p (!x p)) ≠ F x) (x : Fin m → Bool) (c : Bool) :
    F (Function.update x p c) = F x := by
  by_contra hne
  apply h
  refine ⟨x, ?_⟩
  by_cases hc : c = x p
  · rw [hc, Function.update_eq_self] at hne
    exact (hne rfl).elim
  · have : c = !x p := by
      cases c <;> cases hx : x p <;> simp_all
    rw [← this]
    exact hne

theorem three {p0 p1 p2 q0 q1 q2 : Prop} (A1 : p0 ∨ p1) (A2 : p0 ∨ p2) (A3 : p1 ∨ p2)
    (B1 : q0 ∨ q1) (B2 : q0 ∨ q2) (B3 : q1 ∨ q2) : (p0 ∧ q0) ∨ (p1 ∧ q1) ∨ (p2 ∧ q2) := by
  by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases k0 : q0 <;>
    by_cases k1 : q1 <;> by_cases k2 : q2 <;> simp_all

set_option maxHeartbeats 1000000 in
theorem main_step (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (F : (Fin (m + 1) → Bool) → Bool)
    (a b : Fin (N + 1) → Fin (m + 1)) (h : Rep (N + 1) F a b) (s : ℕ)
    (hs : HasCircuitSize (m + 1) F s) :
    ∃ (G : (Fin (m + 1) → Bool) → Bool) (a' b' : Fin N → Fin (m + 1)) (s' : ℕ),
      Rep N G a' b' ∧ s' + 2 ≤ s ∧ HasCircuitSize (m + 1) G s' := by
  have single : ∀ p q : Fin (m + 1), p ≠ q →
      Function.update (ind p q) p false = Function.update (fun _ => false) q true := by
    intro p q hpq
    funext i
    by_cases hi : i = p
    · subst hi
      rw [Function.update_self, Function.update_of_ne hpq]
    · rw [Function.update_of_ne hi]
      by_cases hq : i = q
      · subst hq; simp [ind]
      · rw [Function.update_of_ne hq]; simp [ind, hi, hq]
  have single' : ∀ p q : Fin (m + 1), p ≠ q →
      Function.update (ind p q) q false = Function.update (fun _ => false) p true := by
    intro p q hpq
    have e : ind p q = ind q p := by funext i; simp [ind, or_comm]
    rw [e]
    exact single q p hpq.symm
  have badA : ∀ u v : Fin (N + 1), u ≠ v →
      (∃ x, F (Function.update x (a u) (!x (a u))) ≠ F x) ∨
      (∃ x, F (Function.update x (a v) (!x (a v))) ≠ F x) := by
    intro u v huv
    by_contra hc
    rw [not_or] at hc
    have h1 := indep hc.1 (ind (a u) (b u)) false
    have h2 := indep hc.2 (ind (a v) (b u)) false
    rw [single _ _ (h.dis _ _), h.val] at h1
    rw [single _ _ (h.dis _ _), h.val] at h2
    rw [h1] at h2
    simp [huv.symm] at h2
  have badB : ∀ u v : Fin (N + 1), u ≠ v →
      (∃ x, F (Function.update x (b u) (!x (b u))) ≠ F x) ∨
      (∃ x, F (Function.update x (b v) (!x (b v))) ≠ F x) := by
    intro u v huv
    by_contra hc
    rw [not_or] at hc
    have h1 := indep hc.1 (ind (a u) (b u)) false
    have h2 := indep hc.2 (ind (a u) (b v)) false
    rw [single' _ _ (h.dis _ _), h.val] at h1
    rw [single' _ _ (h.dis _ _), h.val] at h2
    rw [h1] at h2
    simp [huv] at h2
  obtain ⟨u, hdA, hdB⟩ : ∃ u, (∃ x, F (Function.update x (a u) (!x (a u))) ≠ F x) ∧
      (∃ x, F (Function.update x (b u) (!x (b u))) ≠ F x) := by
    let i0 : Fin (N + 1) := ⟨0, by omega⟩
    let i1 : Fin (N + 1) := ⟨1, by omega⟩
    let i2 : Fin (N + 1) := ⟨2, by omega⟩
    have n01 : i0 ≠ i1 := by simp [i0, i1]
    have n02 : i0 ≠ i2 := by simp [i0, i2]
    have n12 : i1 ≠ i2 := by simp [i1, i2]
    have A1 := badA i0 i1 n01
    have A2 := badA i0 i2 n02
    have A3 := badA i1 i2 n12
    have B1 := badB i0 i1 n01
    have B2 := badB i0 i2 n02
    have B3 := badB i1 i2 n12
    rcases three A1 A2 A3 B1 B2 B3 with h | h | h
    · exact ⟨i0, h⟩
    · exact ⟨i1, h⟩
    · exact ⟨i2, h⟩
  obtain ⟨v, w, hvu, hwu, hvw⟩ : ∃ v w : Fin (N + 1), v ≠ u ∧ w ≠ u ∧ v ≠ w := by
    let k0 : Fin N := ⟨0, by omega⟩
    let k1 : Fin N := ⟨1, by omega⟩
    refine ⟨u.succAbove k0, u.succAbove k1, Fin.succAbove_ne _ _, Fin.succAbove_ne _ _, ?_⟩
    intro e
    have := Fin.succAbove_right_injective e
    simp [k0, k1] at this
  have keepA : ∀ p q : Fin (N + 1), p ≠ u →
      Function.update (ind (a p) (b q)) (a u) false = ind (a p) (b q) := fun p q hp =>
    ind_update _ _ _ (h.injA hp.symm) (h.dis _ _)
  have keepB : ∀ p q : Fin (N + 1), q ≠ u →
      Function.update (ind (a p) (b q)) (b u) false = ind (a p) (b q) := fun p q hq =>
    ind_update _ _ _ (h.dis _ _).symm (h.injB hq.symm)
  have valne : F (ind (a v) (b v)) ≠ F (ind (a v) (b w)) := by
    rw [h.val, h.val]; simp [hvw]
  have ncA : ∃ x y : Fin (m + 1) → Bool, F (Function.update x (a u) false) ≠ F (Function.update y (a u) false) :=
    ⟨ind (a v) (b v), ind (a v) (b w), by rw [keepA _ _ hvu, keepA _ _ hvu]; exact valne⟩
  have ncB : ∃ x y : Fin (m + 1) → Bool, F (Function.update x (b u) false) ≠ F (Function.update y (b u) false) :=
    ⟨ind (a v) (b v), ind (a v) (b w), by rw [keepB _ _ hvu, keepB _ _ hwu]; exact valne⟩
  by_cases c1 : ∃ x : Fin (m + 1) → Bool,
      (fun x => F (Function.update x (a u) false)) (Function.update x (b u) (!x (b u)))
        ≠ (fun x => F (Function.update x (a u) false)) x
  · obtain ⟨s1, e1, h1⟩ := one_gate_at m F (a u) false s hdA ncA hs
    obtain ⟨s2, e2, h2⟩ := one_gate_at m _ (b u) false s1 c1
      ⟨ind (a v) (b v), ind (a v) (b w), by
        try dsimp only
        rw [keepB _ _ hvu, keepB _ _ hwu, keepA _ _ hvu, keepA _ _ hvu]; exact valne⟩ h1
    refine ⟨_, _, _, s2, h.sub u (fun p q hp hq => ?_), by omega, h2⟩
    try dsimp only
    rw [keepB _ _ hq, keepA _ _ hp]
  by_cases c2 : ∃ x : Fin (m + 1) → Bool,
      (fun x => F (Function.update x (b u) false)) (Function.update x (a u) (!x (a u)))
        ≠ (fun x => F (Function.update x (b u) false)) x
  · obtain ⟨s1, e1, h1⟩ := one_gate_at m F (b u) false s hdB ncB hs
    obtain ⟨s2, e2, h2⟩ := one_gate_at m _ (a u) false s1 c2
      ⟨ind (a v) (b v), ind (a v) (b w), by
        try dsimp only
        rw [keepA _ _ hvu, keepA _ _ hvu, keepB _ _ hvu, keepB _ _ hwu]; exact valne⟩ h1
    refine ⟨_, _, _, s2, h.sub u (fun p q hp hq => ?_), by omega, h2⟩
    try dsimp only
    rw [keepA _ _ hp, keepB _ _ hq]
  have I1 : ∀ x c, F (Function.update (Function.update x (b u) c) (a u) false)
      = F (Function.update x (a u) false) := fun x c => indep (F := fun x => F (Function.update x (a u) false)) c1 x c
  have I2 : ∀ x c, F (Function.update (Function.update x (a u) c) (b u) false)
      = F (Function.update x (b u) false) := fun x c => indep (F := fun x => F (Function.update x (b u) false)) c2 x c
  have hab : a u ≠ b u := h.dis u u
  obtain ⟨bb, s1, e1, h1⟩ := two_gates_at m F (a u) s hdA (fun c => by
    cases c with
    | false => exact ncA
    | true =>
      refine ⟨Function.update (fun _ => false) (b u) true, Function.update (fun _ => false) (b v) true, ?_⟩
      have e : ∀ q : Fin (N + 1), Function.update (Function.update (fun _ => false) (b q) true) (a u) true
          = ind (a u) (b q) := by
        intro q
        funext i
        by_cases hi : i = a u
        · subst hi; simp [ind]
        · rw [Function.update_of_ne hi]
          by_cases hq : i = b q
          · subst hq; simp [ind]
          · rw [Function.update_of_ne hq]; simp [ind, hi, hq]
      rw [e, e, h.val, h.val]
      simp [hvu.symm]) hs
  cases bb with
  | false =>
    refine ⟨_, _, _, s1, h.sub u (fun p q hp hq => ?_), by omega, h1⟩
    try dsimp only
    rw [keepA _ _ hp]
  | true =>
    have J : ∀ x, F (Function.update (Function.update x (b u) false) (a u) true)
        = F (Function.update (Function.update x (b u) false) (a u) false) := by
      intro x
      have k1 := I2 x true
      have k2 := I2 x false
      rw [Function.update_comm hab] at k1 k2
      rw [k1, k2]
    have dep : ∃ x : Fin (m + 1) → Bool,
        (fun x => F (Function.update x (a u) true)) (Function.update x (b u) (!x (b u)))
          ≠ (fun x => F (Function.update x (a u) true)) x := by
      by_contra hc
      have I3 : ∀ x c, F (Function.update (Function.update x (b u) c) (a u) true)
          = F (Function.update x (a u) true) := fun x c => indep (F := fun x => F (Function.update x (a u) true)) hc x c
      obtain ⟨x, hx⟩ := hdA
      have k : F (Function.update x (a u) true) = F (Function.update x (a u) false) := by
        rw [← I3 x false, J, I1]
      apply hx
      cases hxa : x (a u) with
      | false =>
        have e0 : Function.update x (a u) false = x := by rw [← hxa, Function.update_eq_self]
        rw [Bool.not_false, k, e0]
      | true =>
        have e0 : Function.update x (a u) true = x := by rw [← hxa, Function.update_eq_self]
        rw [Bool.not_true, ← k, e0]
    obtain ⟨s2, e2, h2⟩ := one_gate_at m _ (b u) false s1 dep
      ⟨ind (a v) (b v), ind (a v) (b w), by
        try dsimp only
        rw [J, J, keepB _ _ hvu, keepB _ _ hwu, keepA _ _ hvu, keepA _ _ hvu]; exact valne⟩ h1
    refine ⟨_, _, _, s2, h.sub u (fun p q hp hq => ?_), by omega, h2⟩
    try dsimp only
    rw [J, keepB _ _ hq, keepA _ _ hp]

theorem bound_all (m : ℕ) : ∀ (N : ℕ), 3 ≤ N → ∀ (F : (Fin (m + 1) → Bool) → Bool)
    (a b : Fin N → Fin (m + 1)), Rep N F a b → ∀ s, HasCircuitSize (m + 1) F s → 2 * N ≤ s := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => intro F a b h s hs; exact base F a b h s hs
  | succ N hN ih =>
    intro F a b h s hs
    obtain ⟨G, a', b', s', hG, hs', hGs⟩ := main_step N (by omega) m F a b h s hs
    have := ih G a' b' hG s' hGs
    omega

end Transfer
end PEqualNP.Outside.L_meta_115674.P17187

namespace PEqualNP.Outside.L_meta_115674

theorem P17187.final : (∀ (N : ℕ), 3 ≤ N → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents (fun u v : Fin N => decide (u ≠ v)) C → 2 * N ≤ C.size) := by
  intro N hN C hC hR
  obtain ⟨m, hm⟩ : ∃ m, N + N = m + 1 := ⟨N + N - 1, by omega⟩
  have key : ∀ (k : ℕ) (hk : N + N = k), PEqualNP.MetaComplexity.HasCircuitSize k (fun x => C.eval (List.ofFn x)) C.size :=
    fun k _ => ⟨C, hC, le_rfl, fun x => rfl⟩
  have one : ∀ u v : Fin N, List.ofFn (PEqualNP.Outside.L_meta_115674.P17187.Transfer.ind (Fin.castAdd N u) (Fin.natAdd N v))
      = PEqualNP.Represents.oneEach u v := by
    intro u v
    unfold PEqualNP.Represents.oneEach
    rw [List.ofFn_add]
    congr 1
    · congr 1
      funext i
      simp [PEqualNP.Outside.L_meta_115674.P17187.Transfer.ind, Fin.ext_iff]
      intro h
      have := i.isLt
      omega
    · congr 1
      funext i
      simp [PEqualNP.Outside.L_meta_115674.P17187.Transfer.ind, Fin.ext_iff]
      intro h
      have := u.isLt
      omega
  have gen : ∀ (k : ℕ) (hk : N + N = k), ∃ a b : Fin N → Fin k,
      PEqualNP.Outside.L_meta_115674.P17187.Transfer.Rep N (fun x : Fin k → Bool => C.eval (List.ofFn x)) a b := by
    intro k hk
    subst hk
    refine ⟨Fin.castAdd N, Fin.natAdd N, fun u v => ?_, fun u v h => ?_⟩
    · try dsimp only
      rw [one]
      exact hR u v
    · have h1 : (Fin.castAdd N u : ℕ) = (Fin.natAdd N v : ℕ) := congrArg Fin.val h
      rw [Fin.val_castAdd, Fin.val_natAdd] at h1
      have := u.isLt
      omega
  obtain ⟨a, b, hab⟩ := gen (m + 1) hm
  exact PEqualNP.Outside.L_meta_115674.P17187.Transfer.bound_all m N hN _ a b hab C.size (key (m + 1) hm)

end PEqualNP.Outside.L_meta_115674

namespace PEqualNP.Outside.L_meta_115674.P23955

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_W (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem eval_W (C : Circuit) (x : List Bool) : C.eval x = (W C.gates x).getD C.output false := rfl

theorem circuitFun_W (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = (W C.gates (List.ofFn x)).getD C.output false := rfl

theorem W_nil (w : List Bool) : W [] w = w := rfl

theorem W_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    W (g :: gs) w = W gs (step w g) := rfl

theorem W_single (g : Gate) (w : List Bool) : W [g] w = step w g := rfl

theorem W_append (a b : List Gate) (w : List Bool) : W (a ++ b) w = W b (W a w) := by
  simp [W, List.foldl_append]

theorem W_snoc (gs : List Gate) (g : Gate) (w : List Bool) : W (gs ++ [g]) w = step (W gs w) g := by
  rw [W_append]; rfl

theorem W_split (gs : List Gate) (w : List Bool) (j : ℕ) :
    W gs w = W (gs.drop j) (W (gs.take j) w) := by
  rw [← W_append, List.take_append_drop]

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem W_length (gs : List Gate) :
    ∀ w : List Bool, (W gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [W]
  | cons g gs ih =>
    intro w
    rw [W_cons, ih, step_len, List.length_cons]
    omega

theorem getD_app_lt (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_app_len (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD]

theorem getD_ge (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem step_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := getD_app_lt w _ i h

theorem step_last (w : List Bool) (g : Gate) (k : ℕ) (hk : k = w.length) :
    (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hk; exact getD_app_len w _

theorem W_prefix (gs : List Gate) :
    ∀ (w : List Bool) (i : ℕ), i < w.length → (W gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [W_cons, ih (step w g) i (by rw [step_len]; omega)]
    exact getD_app_lt w _ i hi

theorem W_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (W gs w).getD i false = false := getD_ge _ _ (by rw [W_length]; exact h)

theorem W_snoc_getD (gs : List Gate) (g : Gate) (w : List Bool) (t : ℕ) :
    (W (gs ++ [g]) w).getD t false =
      if t = w.length + gs.length then g.op.eval (g.inputs.map fun i => (W gs w).getD i false)
      else (W gs w).getD t false := by
  rw [W_snoc]
  by_cases ht : t = w.length + gs.length
  · rw [if_pos ht, step_last _ _ _ (by rw [W_length]; exact ht)]
  · rw [if_neg ht]
    by_cases hlt : t < w.length + gs.length
    · exact step_lt _ _ _ (by rw [W_length]; exact hlt)
    · rw [getD_ge _ _ (by rw [step_len, W_length]; omega), getD_ge _ _ (by rw [W_length]; omega)]

theorem W_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (W gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (W gs w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [W_cons]
    cases j with
    | zero =>
      have h1 : w.length < (step w g).length := by simp [step]
      rw [Nat.add_zero, W_prefix gs (step w g) w.length h1]
      simp only [List.getElem_cons_zero]
      rw [step_last w g w.length rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, W_prefix gs (step w g) i (by simp [step]; omega)]
        exact (step_lt w g i hi).symm
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (step w g) j hj'
      have hl : (step w g).length = w.length + 1 := step_len w g
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem W_gate_pre (gs pre post : List Gate) (g : Gate) (w : List Bool)
    (h : gs = pre ++ g :: post) :
    (W gs w).getD (w.length + pre.length) false =
      g.op.eval (g.inputs.map fun i => (W pre w).getD i false) := by
  subst h
  rw [W_append, W_cons, W_prefix _ _ _ (by rw [step_len, W_length]; omega)]
  exact step_last _ _ _ (by rw [W_length])

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem ofFn_getD_ge {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : n ≤ u) :
    (List.ofFn x).getD u false = false := getD_ge _ _ (by simpa using hu)

theorem split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate), gs = pre ++ gs[j] :: post ∧ pre.length = j := by
  refine ⟨gs.take j, gs.drop (j + 1), ?_, by simp; omega⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

theorem split2 (gs : List Gate) : ∀ (j : ℕ) (g : Gate), gs[j]? = some g →
    ∃ pre post, pre.length = j ∧ gs = pre ++ g :: post ∧ ∀ g2, gs.set j g2 = pre ++ g2 :: post := by
  induction gs with
  | nil => intro j g h; simp at h
  | cons a gs ih =>
    intro j g h
    cases j with
    | zero =>
      have ha : a = g := by simpa using h
      subst ha
      exact ⟨[], gs, rfl, rfl, fun g2 => rfl⟩
    | succ j =>
      have h2 : gs[j]? = some g := by simpa using h
      obtain ⟨pre, post, hl, e1, e2⟩ := ih j g h2
      refine ⟨a :: pre, post, by rw [List.length_cons, hl], ?_, fun g2 => ?_⟩
      · exact congrArg (List.cons a) e1
      · exact congrArg (List.cons a) (e2 g2)

theorem step_congr (P : List Bool) (g1 g2 : Gate)
    (h : g1.op.eval (g1.inputs.map fun i => P.getD i false)
      = g2.op.eval (g2.inputs.map fun i => P.getD i false)) :
    step P g1 = step P g2 := by
  show P ++ [_] = P ++ [_]
  rw [h]

theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

theorem gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

theorem gateAt_ge {C : Circuit} {j : ℕ} (hj : C.gates.length ≤ j) :
    gateAt C j = ⟨GateOp.or, []⟩ := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

theorem getElem?_gateAt {C : Circuit} {j : ℕ} {g : Gate} (h : C.gates[j]? = some g) :
    gateAt C j = g ∧ j < C.gates.length := by
  have hj : j < C.gates.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  refine ⟨?_, hj⟩
  rw [gateAt_eq hj]
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem eval_and_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.and.eval (l.map f) = true ↔ ∀ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_or_iff (l : List ℕ) (f : ℕ → Bool) :
    GateOp.or.eval (l.map f) = true ↔ ∃ i ∈ l, f i = true := by
  simp [GateOp.eval]

theorem eval_and2 (a b : Bool) : GateOp.and.eval [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

theorem eval_or2 (a b : Bool) : GateOp.or.eval [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and1 (a : Bool) : GateOp.and.eval [a] = a := by cases a <;> rfl

theorem eval_or1 (a : Bool) : GateOp.or.eval [a] = a := by cases a <;> rfl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

theorem eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

theorem circuitFun_val (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    circuitFun n C x = val C (List.ofFn x) C.output := rfl

theorem val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := W_prefix _ _ _ (by omega)

theorem val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := W_ge _ _ _ (by omega)

theorem val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact W_gate C.gates x j hj

theorem val_gate_rb {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) (hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => val C x i) := by
  rw [val_gate hx hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (hrb i hi)]

theorem val_ofFn {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : Fin n) :
    val C (List.ofFn x) u.val = x u := by
  rw [val_input (n := n) (by simp) u.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem val_ofFn_lt {n : ℕ} (C : Circuit) (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    val C (List.ofFn x) u = x ⟨u, hu⟩ := val_ofFn C x ⟨u, hu⟩

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

theorem opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

theorem opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

theorem val_or {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.or) :
    val C x (n + r) = true ↔ ∃ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h; exact ⟨i, hi, hlt, h⟩
    · rw [if_neg hlt] at h; cases h
  · rintro ⟨i, hi, hlt, h⟩
    exact ⟨i, hi, by rw [if_pos hlt]; exact h⟩

theorem val_and {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {r : ℕ}
    (hr : r < C.gates.length) (hop : (gateAt C r).op = GateOp.and) :
    val C x (n + r) = true ↔ ∀ i ∈ (gateAt C r).inputs, i < n + r ∧ val C x i = true := by
  rw [val_gate hx hr, hop]
  simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
  constructor
  · intro h i hi
    have h' := h i hi
    by_cases hlt : i < n + r
    · rw [if_pos hlt] at h'; exact ⟨hlt, h'⟩
    · rw [if_neg hlt] at h'; cases h'
  · intro h i hi
    rw [if_pos (h i hi).1]; exact (h i hi).2

theorem andOrOnly_of_monotone2 {C : Circuit} (h : Monotone2 C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := by
  intro g hg
  have h1 := (h g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  exact h1

theorem andOrOnly_of_isAO2 {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) :
    PEqualNP.EdgeOwnership.AndOrOnly C := h.1

theorem monotone2_len {C : Circuit} (h : Monotone2 C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length ≤ 2 := (h g hg).2

theorem isAO2_len {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {g : Gate} (hg : g ∈ C.gates) :
    g.inputs.length = 2 := h.2.2 g hg

theorem isAO2_rb {n : ℕ} {C : Circuit} (h : PEqualNP.TopForm.IsAO2 n C) {j : ℕ}
    (hj : j < C.gates.length) {i : ℕ} (hi : i ∈ (gateAt C j).inputs) : i < n + j :=
  h.2.1 j hj i hi

theorem mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true) :
    ∀ w : ℕ, val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv
    by_cases hw : w < n
    · have e1 : val C (List.ofFn x) w = x ⟨w, hw⟩ := val_ofFn C x ⟨w, hw⟩
      have e2 : val C (List.ofFn y) w = y ⟨w, hw⟩ := val_ofFn C y ⟨w, hw⟩
      rw [e2]
      rw [e1] at hv
      exact hxy _ hv
    · by_cases hlen : n + C.gates.length ≤ w
      · rw [val_ge (n := n) (by simp) hlen] at hv
        cases hv
      · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
        have hk : k < C.gates.length := by omega
        rw [val_gate (n := n) (by simp) hk] at hv ⊢
        have h : ∀ i ∈ (gateAt C k).inputs,
            ((if i < n + k then val C (List.ofFn x) i else false) = true →
              (if i < n + k then val C (List.ofFn y) i else false) = true) := by
          intro i _
          by_cases hi : i < n + k
          · rw [if_pos hi, if_pos hi]
            exact ih i hi
          · rw [if_neg hi, if_neg hi]
            exact id
        exact opMono_imp (gateAt C k).op (hAO _ (gateAt_mem hk)) (gateAt C k).inputs
          (fun i => if i < n + k then val C (List.ofFn x) i else false)
          (fun i => if i < n + k then val C (List.ofFn y) i else false) h hv

theorem circuitFun_mono (n : ℕ) (C : Circuit) (hAO : PEqualNP.EdgeOwnership.AndOrOnly C)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true)
    (h : circuitFun n C x = true) : circuitFun n C y = true :=
  mono n C hAO x y hxy C.output h

theorem and_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.and) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) &&
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

theorem or_val (n : ℕ) (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) :
    val C x (n + j) = (val C x ((gateAt C j).inputs.getD 0 0) ||
      val C x ((gateAt C j).inputs.getD 1 0)) := by
  obtain ⟨_, hRB, h2⟩ := hC
  have hlen : (gateAt C j).inputs.length = 2 := h2 _ (gateAt_mem hj)
  have hrb : ∀ i ∈ (gateAt C j).inputs, i < n + j := hRB j hj
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  rw [val_gate hx hj, hop]
  rw [hab] at hrb ⊢
  have ha : a < n + j := hrb a (by simp)
  have hb : b < n + j := hrb b (by simp)
  simp [GateOp.eval, ha, hb]

def tr {n : ℕ} (y : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => y i = true)

theorem tr_lt {n : ℕ} (z y : Fin n → Bool) (hzy : ∀ i, z i = true → y i = true) (hne : z ≠ y) :
    (tr z).card < (tr y).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hzy i hi
  · intro heq
    apply hne
    funext i
    have h : i ∈ tr z ↔ i ∈ tr y := by rw [heq]
    simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Bool.eq_iff_iff.mpr h

theorem exists_min {n : ℕ} (F : (Fin n → Bool) → Bool) (x : Fin n → Bool) (hx : F x = true) :
    ∃ y : Fin n → Bool, (∀ i, y i = true → x i = true) ∧ F y = true ∧
      ∀ z : Fin n → Bool, (∀ i, z i = true → y i = true) → z ≠ y → F z = false := by
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun y => F y = true ∧ ∀ i, y i = true → x i = true)
  have hS : S.Nonempty := ⟨x, by simp [S, hx]⟩
  obtain ⟨y, hyS, hmin⟩ := Finset.exists_min_image S (fun y => (tr y).card) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
  refine ⟨y, hyS.2, hyS.1, ?_⟩
  intro z hzy hne
  cases hz : F z
  · rfl
  · exfalso
    have hzS : z ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz, fun i hi => hyS.2 i (hzy i hi)⟩
    have h1 := hmin z hzS
    have h2 := tr_lt z y hzy hne
    omega

def pt (n m a b : ℕ) : Fin (n + m) → Bool := fun k => decide (k.val = a) || decide (k.val = b)

theorem oneEach_pt (n m : ℕ) (u : Fin n) (v : Fin m) :
    PEqualNP.Represents.oneEach u v = List.ofFn (pt n m u.val (n + v.val)) := by
  rw [List.ofFn_add]
  unfold PEqualNP.Represents.oneEach
  have hu := u.isLt
  have hv := v.isLt
  congr 1
  · congr 1
    funext k
    have hk := k.isLt
    rw [Bool.eq_iff_iff]
    simp only [pt, decide_eq_true_eq, Bool.or_eq_true, Fin.ext_iff, Fin.val_castAdd, Fin.coe_castLE]
    omega
  · congr 1
    funext k
    have hk := k.isLt
    rw [Bool.eq_iff_iff]
    simp only [pt, decide_eq_true_eq, Bool.or_eq_true, Fin.ext_iff, Fin.coe_natAdd]
    omega

theorem oe_getD (n m : ℕ) (u : Fin n) (v : Fin m) (k : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD k false = true ↔ (k = u.val ∨ k = n + v.val) := by
  rw [oneEach_pt]
  have hu := u.isLt
  have hv := v.isLt
  by_cases hk : k < n + m
  · rw [ofFn_getD _ k hk]
    simp [pt]
  · rw [ofFn_getD_ge _ k (by omega)]
    simp only [Bool.false_eq_true, false_iff]
    omega

theorem oe_len (n m : ℕ) (u : Fin n) (v : Fin m) :
    (PEqualNP.Represents.oneEach u v).length = n + m := by
  rw [oneEach_pt, List.length_ofFn]

def fr {k n : ℕ} (f : Fin k → Fin n) (w : ℕ) : Option (Fin k) :=
  (List.finRange k).find? (fun a => (f a).val == w)

theorem fr_some {k n : ℕ} (f : Fin k → Fin n) (w : ℕ) (a : Fin k) (h : fr f w = some a) :
    (f a).val = w := by
  have := List.find?_some h
  simpa using this

theorem fr_none {k n : ℕ} (f : Fin k → Fin n) (w : ℕ) (h : fr f w = none) (a : Fin k) :
    (f a).val ≠ w := by
  have := List.find?_eq_none.1 h a (List.mem_finRange a)
  simpa using this

def sgm (n m n' m' D : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (w : ℕ) : ℕ :=
  if w < n then (fr f w).elim D (fun a => a.val)
  else if w < n + m then (fr g (w - n)).elim D (fun b => n' + b.val)
  else w - (n + m) + (n' + m')

def Cs (n m n' m' : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (fun t => ⟨t.op, t.inputs.map (sgm n m n' m' (n' + m' + C.gates.length) f g)⟩),
    sgm n m n' m' (n' + m' + C.gates.length) f g C.output⟩

theorem Cs_len (n m n' m' : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : Circuit) :
    (Cs n m n' m' f g C).gates.length = C.gates.length := by
  simp [Cs]

theorem Cs_gateAt (n m n' m' : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : Circuit) (j : ℕ) :
    gateAt (Cs n m n' m' f g C) j = ⟨(gateAt C j).op,
      (gateAt C j).inputs.map (sgm n m n' m' (n' + m' + C.gates.length) f g)⟩ := by
  unfold gateAt Cs
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases C.gates[j]? <;> rfl

theorem sgm_in (n m n' m' D : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (w : ℕ) (hw : w < n + m) :
    sgm n m n' m' D f g w < n' + m' ∨ sgm n m n' m' D f g w = D := by
  unfold sgm
  split_ifs with h1 h2
  · cases fr f w with
    | none => exact Or.inr rfl
    | some a => left; have := a.isLt; simp only [Option.elim]; omega
  · cases fr g (w - n) with
    | none => exact Or.inr rfl
    | some b => left; have := b.isLt; simp only [Option.elim]; omega

theorem sgm_ge (n m n' m' D : ℕ) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (w : ℕ) (hw : n + m ≤ w) :
    sgm n m n' m' D f g w = w - (n + m) + (n' + m') := by
  unfold sgm
  rw [if_neg (by omega), if_neg (by omega)]

theorem main_aux : ∀ (n m n' m' : ℕ) (A : Fin n → Fin m → Bool) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : PEqualNP.CircuitLowerBounds.Circuit), Function.Injective f → Function.Injective g → PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧ C'.size ≤ C.size ∧ PEqualNP.Represents.Represents (fun (u : Fin n') (v : Fin m') => A (f u) (g v)) C' := by
  intro n m n' m' A f g C hf hg hF hrep
  refine ⟨Cs n m n' m' f g C, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Cs, List.mem_map] at ht
    obtain ⟨t0, ht0, rfl⟩ := ht
    exact ⟨(hF t0 ht0).1, by simp only [List.length_map]; exact (hF t0 ht0).2⟩
  · show (Cs n m n' m' f g C).gates.length ≤ C.gates.length
    rw [Cs_len]
  · intro u v
    have hu := u.isLt
    have hv := v.isLt
    have hfu := (f u).isLt
    have hgv := (g v).isLt
    have hx' := oe_len n' m' u v
    have hx := oe_len n m (f u) (g v)
    have hdead : val (Cs n m n' m' f g C) (PEqualNP.Represents.oneEach u v) (n' + m' + C.gates.length) = false :=
      val_ge hx' (by rw [Cs_len])
    have hin : ∀ w, w < n + m →
        val (Cs n m n' m' f g C) (PEqualNP.Represents.oneEach u v)
          (sgm n m n' m' (n' + m' + C.gates.length) f g w) =
        (PEqualNP.Represents.oneEach (f u) (g v)).getD w false := by
      intro w hw
      unfold sgm
      by_cases h1 : w < n
      · rw [if_pos h1]
        cases hr : fr f w with
        | none =>
          simp only [Option.elim]
          rw [hdead]
          symm
          rw [← Bool.not_eq_true, oe_getD]
          have := fr_none f w hr u
          omega
        | some a =>
          simp only [Option.elim]
          have ha := fr_some f w a hr
          have hal := a.isLt
          rw [val_input hx' (by omega), Bool.eq_iff_iff, oe_getD, oe_getD]
          constructor
          · rintro (h | h)
            · left
              rw [← ha, show a = u from Fin.ext h]
            · omega
          · rintro (h | h)
            · left
              have e : f a = f u := Fin.ext (by omega)
              rw [hf e]
            · omega
      · rw [if_neg h1, if_pos hw]
        cases hr : fr g (w - n) with
        | none =>
          simp only [Option.elim]
          rw [hdead]
          symm
          rw [← Bool.not_eq_true, oe_getD]
          have := fr_none g (w - n) hr v
          omega
        | some b =>
          simp only [Option.elim]
          have hb := fr_some g (w - n) b hr
          have hbl := b.isLt
          rw [val_input hx' (by omega), Bool.eq_iff_iff, oe_getD, oe_getD]
          constructor
          · rintro (h | h)
            · omega
            · right
              have e : b = v := Fin.ext (by omega)
              rw [e] at hb
              omega
          · rintro (h | h)
            · omega
            · right
              have e : g b = g v := Fin.ext (by omega)
              rw [hg e]
    have key : ∀ w, val (Cs n m n' m' f g C) (PEqualNP.Represents.oneEach u v)
        (sgm n m n' m' (n' + m' + C.gates.length) f g w) =
        val C (PEqualNP.Represents.oneEach (f u) (g v)) w := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        by_cases hw : w < n + m
        · rw [hin w hw, val_input hx hw]
        · obtain ⟨j, rfl⟩ : ∃ j, w = n + m + j := ⟨w - (n + m), by omega⟩
          rw [sgm_ge _ _ _ _ _ f g _ (by omega), show n + m + j - (n + m) + (n' + m') = n' + m' + j by omega]
          by_cases hj : j < C.gates.length
          · rw [val_gate hx' (by rw [Cs_len]; exact hj), val_gate hx hj, Cs_gateAt]
            simp only [List.map_map]
            congr 1
            apply List.map_congr_left
            intro w hw
            simp only [Function.comp_apply]
            by_cases hw2 : w < n + m + j
            · rw [if_pos hw2, ← ih w hw2]
              by_cases hs : sgm n m n' m' (n' + m' + C.gates.length) f g w < n' + m' + j
              · rw [if_pos hs]
              · rw [if_neg hs]
                have hwN : w < n + m := by
                  by_contra hc
                  rw [sgm_ge _ _ _ _ _ f g _ (by omega)] at hs
                  omega
                rcases sgm_in n m n' m' (n' + m' + C.gates.length) f g w hwN with h | h
                · omega
                · rw [h, hdead]
            · rw [if_neg hw2, if_neg (by rw [sgm_ge _ _ _ _ _ f g _ (by omega)]; omega)]
          · rw [val_ge hx' (by rw [Cs_len]; omega), val_ge hx (by omega)]
    show val (Cs n m n' m' f g C) (PEqualNP.Represents.oneEach u v)
      (sgm n m n' m' (n' + m' + C.gates.length) f g C.output) = _
    rw [key]
    exact hrep (f u) (g v)

end PEqualNP.Outside.L_meta_115674.P23955

namespace PEqualNP.Outside.L_meta_115674

theorem P23955.final : ∀ (n m n' m' : ℕ) (A : Fin n → Fin m → Bool) (f : Fin n' → Fin n) (g : Fin m' → Fin m) (C : PEqualNP.CircuitLowerBounds.Circuit), Function.Injective f → Function.Injective g → PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.Represents.Represents A C → ∃ C' : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C' ∧ C'.size ≤ C.size ∧ PEqualNP.Represents.Represents (fun (u : Fin n') (v : Fin m') => A (f u) (g v)) C' :=
  PEqualNP.Outside.L_meta_115674.P23955.main_aux

end PEqualNP.Outside.L_meta_115674

namespace PEqualNP.Outside.L_meta_115674

namespace F2Elim
open PEqualNP.CircuitLowerBounds
open Classical

inductive T (ι : Type) : Type
  | leaf : ι → T ι
  | const : Bool → T ι
  | not : T ι → T ι
  | bin : Bool → T ι → T ι → T ι

namespace T
variable {ι : Type}

def eval (e : ι → Bool) : T ι → Bool
  | leaf i => e i
  | const b => b
  | not a => !(eval e a)
  | bin o a b => if o then (eval e a && eval e b) else (eval e a || eval e b)

noncomputable def gates : T ι → Finset (T ι)
  | leaf _ => ∅
  | const _ => ∅
  | not a => insert (not a) (gates a)
  | bin o a b => insert (bin o a b) (gates a ∪ gates b)

noncomputable def size (t : T ι) : ℕ := (gates t).card

def leaves [DecidableEq ι] : T ι → Finset ι
  | leaf i => {i}
  | const _ => ∅
  | not a => leaves a
  | bin _ a b => leaves a ∪ leaves b

def mkNot : T ι → T ι
  | const b => const (!b)
  | a => not a

noncomputable def mkBin (o : Bool) (a b : T ι) : T ι :=
  if a = const (!o) ∨ b = const (!o) then const (!o)
  else if a = const o then b
  else if b = const o then a
  else if a = b then a
  else bin o a b

noncomputable def simp : T ι → T ι
  | leaf i => leaf i
  | const b => const b
  | not a => mkNot (simp a)
  | bin o a b => mkBin o (simp a) (simp b)

def restrict [DecidableEq ι] (i : ι) : T ι → T ι
  | leaf j => if j = i then const false else leaf j
  | const b => const b
  | not a => not (restrict i a)
  | bin o a b => bin o (restrict i a) (restrict i b)

theorem eval_mkNot (e : ι → Bool) (a : T ι) : (mkNot a).eval e = !(a.eval e) := by
  cases a <;> simp [mkNot, eval]

theorem eval_mkBin (e : ι → Bool) (o : Bool) (a b : T ι) :
    (mkBin o a b).eval e = (bin o a b).eval e := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · rcases h1 with h | h <;> subst h <;> cases o <;> simp [eval]
  · subst h2; cases o <;> simp [eval]
  · subst h3; cases o <;> simp [eval]
  · subst h4; cases o <;> simp [eval]
  · rfl

theorem eval_simp (e : ι → Bool) (t : T ι) : (simp t).eval e = t.eval e := by
  induction t with
  | leaf i => rfl
  | const b => rfl
  | not a ih => simp [simp, eval_mkNot, eval, ih]
  | bin o a b iha ihb => simp [simp, eval_mkBin, eval, iha, ihb]

theorem gates_mkNot (a : T ι) : gates (mkNot a) ⊆ insert (mkNot a) (gates a) := by
  cases a <;> simp [mkNot, gates]

theorem gates_mkBin (o : Bool) (a b : T ι) :
    gates (mkBin o a b) ⊆ insert (mkBin o a b) (gates a ∪ gates b) := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · simp [gates]
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · exact fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · simp [gates]

theorem gates_simp (t : T ι) : ∀ g ∈ gates (simp t), ∃ h ∈ gates t, simp h = g := by
  induction t with
  | leaf i => simp [simp, gates]
  | const b => simp [simp, gates]
  | not a ih =>
    intro g hg
    rcases Finset.mem_insert.mp (gates_mkNot _ hg) with h | h
    · exact ⟨not a, by simp [gates], by simp [simp, h]⟩
    · obtain ⟨k, hk, hk'⟩ := ih g h
      exact ⟨k, by simp [gates, hk], hk'⟩
  | bin o a b iha ihb =>
    intro g hg
    rcases Finset.mem_insert.mp (gates_mkBin _ _ _ hg) with h | h
    · exact ⟨bin o a b, by simp [gates], by simp [simp, h]⟩
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨k, hk, hk'⟩ := iha g h
        exact ⟨k, by simp [gates, hk], hk'⟩
      · obtain ⟨k, hk, hk'⟩ := ihb g h
        exact ⟨k, by simp [gates, hk], hk'⟩

theorem size_simp (t : T ι) : (simp t).size ≤ t.size := by
  unfold size
  calc (gates (simp t)).card ≤ ((gates t).image simp).card := by
        apply Finset.card_le_card
        intro g hg
        obtain ⟨h, hh, rfl⟩ := gates_simp t g hg
        exact Finset.mem_image_of_mem _ hh
    _ ≤ (gates t).card := Finset.card_image_le

def children : T ι → List (T ι)
  | not a => [a]
  | bin _ a b => [a, b]
  | _ => []

theorem self_mem_gates_not (a : T ι) : not a ∈ gates (not a) := by simp [gates]

theorem self_mem_gates_bin (o : Bool) (a b : T ι) : bin o a b ∈ gates (bin o a b) := by simp [gates]

theorem gates_eq_empty (t : T ι) (h : gates t = ∅) : (∃ i, t = leaf i) ∨ ∃ b, t = const b := by
  cases t with
  | leaf i => exact Or.inl ⟨i, rfl⟩
  | const b => exact Or.inr ⟨b, rfl⟩
  | not a => exact absurd h (Finset.ne_empty_of_mem (self_mem_gates_not a))
  | bin o a b => exact absurd h (Finset.ne_empty_of_mem (self_mem_gates_bin o a b))

theorem leaf_not_mem_gates (t : T ι) (i : ι) : leaf i ∉ gates t := by
  induction t with
  | leaf j => simp [gates]
  | const b => simp [gates]
  | not a ih => simp [gates, ih]
  | bin o a b iha ihb => simp [gates, iha, ihb]

theorem const_not_mem_gates (t : T ι) (c : Bool) : const c ∉ gates t := by
  induction t with
  | leaf j => simp [gates]
  | const b => simp [gates]
  | not a ih => simp [gates, ih]
  | bin o a b iha ihb => simp [gates, iha, ihb]

theorem self_mem_gates (t : T ι) (h : t ∈ gates t ∨ gates t ≠ ∅) : t ∈ gates t := by
  cases t with
  | leaf i => rcases h with h | h <;> simp [gates] at h
  | const b => rcases h with h | h <;> simp [gates] at h
  | not a => exact self_mem_gates_not a
  | bin o a b => exact self_mem_gates_bin o a b

theorem gates_child {c g : T ι} (h : c ∈ children g) : gates c ⊆ gates g := by
  cases g with
  | leaf i => simp [children] at h
  | const b => simp [children] at h
  | not a =>
    simp only [children, List.mem_singleton] at h
    subst h
    exact Finset.subset_insert _ _
  | bin o a b =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> subst h
    · exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    · exact Finset.subset_union_right.trans (Finset.subset_insert _ _)

theorem gates_trans {g : T ι} : ∀ {t : T ι}, g ∈ gates t → gates g ⊆ gates t := by
  intro t
  induction t with
  | leaf i => intro h; simp [gates] at h
  | const b => intro h; simp [gates] at h
  | not a ih =>
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]
    · exact (ih h).trans (Finset.subset_insert _ _)
  | bin o a b iha ihb =>
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]
    · rcases Finset.mem_union.mp h with h | h
      · exact (iha h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ihb h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

theorem child_ne {c g : T ι} (h : c ∈ children g) : c ≠ g := by
  intro e
  subst e
  cases c with
  | leaf i => simp [children] at h
  | const b => simp [children] at h
  | not a =>
    simp only [children, List.mem_singleton] at h
    have := congrArg sizeOf h
    simp at this
  | bin o a b =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · have := congrArg sizeOf h
      simp at this
      omega
    · have := congrArg sizeOf h
      simp at this

theorem exists_parent {g : T ι} : ∀ {t : T ι}, g ∈ gates t → g ≠ t →
    ∃ p ∈ gates t, g ∈ children p := by
  intro t
  induction t with
  | leaf i => intro h; simp [gates] at h
  | const b => intro h; simp [gates] at h
  | not a ih =>
    intro h hne
    rcases Finset.mem_insert.mp h with h | h
    · exact absurd h hne
    · by_cases ha : g = a
      · exact ⟨not a, self_mem_gates_not a, by simp [children, ha]⟩
      · obtain ⟨p, hp, hc⟩ := ih h ha
        exact ⟨p, Finset.mem_insert_of_mem hp, hc⟩
  | bin o a b iha ihb =>
    intro h hne
    rcases Finset.mem_insert.mp h with h | h
    · exact absurd h hne
    · rcases Finset.mem_union.mp h with h | h
      · by_cases ha : g = a
        · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha]⟩
        · obtain ⟨p, hp, hc⟩ := iha h ha
          exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hc⟩
      · by_cases hb : g = b
        · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, hb]⟩
        · obtain ⟨p, hp, hc⟩ := ihb h hb
          exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hc⟩

theorem mkNot_cases (a : T ι) :
    (∃ c, a = const c ∧ mkNot a = const (!c)) ∨ (mkNot a = not a ∧ ∀ c, a ≠ const c) := by
  cases a <;> simp [mkNot]

theorem mkBin_cases (o : Bool) (a b : T ι) :
    mkBin o a b = const (!o) ∨ mkBin o a b = a ∨ mkBin o a b = b ∨
      (mkBin o a b = bin o a b ∧ a ≠ b ∧ (∀ c, a ≠ const c) ∧ ∀ c, b ≠ const c) := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, h4, ?_, ?_⟩))
    · intro c hc
      subst hc
      by_cases hco : c = o
      · exact h2 (by rw [hco])
      · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))
    · intro c hc
      subst hc
      by_cases hco : c = o
      · exact h3 (by rw [hco])
      · exact h1 (Or.inr (by cases c <;> cases o <;> simp_all))

theorem mkBin_const_left (o c : Bool) (b : T ι) :
    mkBin o (const c) b = const (!o) ∨ mkBin o (const c) b = b := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    by_cases hco : c = o
    · exact h2 (by rw [hco])
    · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))
  · exact Or.inr h4
  · exfalso
    by_cases hco : c = o
    · exact h2 (by rw [hco])
    · exact h1 (Or.inl (by cases c <;> cases o <;> simp_all))

theorem mkBin_const_right (o c : Bool) (a : T ι) :
    mkBin o a (const c) = const (!o) ∨ mkBin o a (const c) = a := by
  unfold mkBin
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · by_cases hco : c = o
    · exact Or.inr (by rw [h2, hco])
    · exact absurd (Or.inr (by cases c <;> cases o <;> simp_all)) h1
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exfalso
    by_cases hco : c = o
    · exact h3 (by rw [hco])
    · exact h1 (Or.inr (by cases c <;> cases o <;> simp_all))

theorem gates_hom (F : T ι → T ι) (hn : ∀ a, F (not a) = mkNot (F a))
    (hb : ∀ o a b, F (bin o a b) = mkBin o (F a) (F b))
    (hl : ∀ i, gates (F (leaf i)) = ∅) (hc : ∀ c, gates (F (const c)) = ∅)
    (Z : Finset (T ι)) (hZ : ∀ g ∈ Z, ∃ c ∈ children g, ∃ b, F c = const b) :
    ∀ t : T ι, gates (F t) ⊆ (gates t \ Z).image F := by
  intro t
  induction t with
  | leaf i => rw [hl]; exact Finset.empty_subset _
  | const c => rw [hc]; exact Finset.empty_subset _
  | not a ih =>
    have mono : (gates a \ Z).image F ⊆ (gates (not a) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (le_refl _))
    intro x hx
    rw [hn] at hx
    rcases Finset.mem_insert.mp (gates_mkNot _ hx) with h | h
    · by_cases hz : not a ∈ Z
      · obtain ⟨c, hcm, b, hcb⟩ := hZ _ hz
        simp only [children, List.mem_singleton] at hcm
        subst hcm
        rw [hcb] at hx
        simp [mkNot, gates] at hx
      · exact Finset.mem_image.mpr ⟨not a, Finset.mem_sdiff.mpr ⟨self_mem_gates_not a, hz⟩,
          by rw [hn, h]⟩
    · exact mono (ih h)
  | bin o a b iha ihb =>
    have monoa : (gates a \ Z).image F ⊆ (gates (bin o a b) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff
        (Finset.subset_union_left.trans (Finset.subset_insert _ _)) (le_refl _))
    have monob : (gates b \ Z).image F ⊆ (gates (bin o a b) \ Z).image F :=
      Finset.image_subset_image (Finset.sdiff_subset_sdiff
        (Finset.subset_union_right.trans (Finset.subset_insert _ _)) (le_refl _))
    intro x hx
    rw [hb] at hx
    by_cases hz : bin o a b ∈ Z
    · obtain ⟨c, hcm, c', hcb⟩ := hZ _ hz
      simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with hcm | hcm <;> subst hcm
      · rw [hcb] at hx
        rcases mkBin_const_left o c' (F b) with h | h <;> rw [h] at hx
        · simp [gates] at hx
        · exact monob (ihb hx)
      · rw [hcb] at hx
        rcases mkBin_const_right o c' (F a) with h | h <;> rw [h] at hx
        · simp [gates] at hx
        · exact monoa (iha hx)
    · rcases Finset.mem_insert.mp (gates_mkBin _ _ _ hx) with h | h
      · exact Finset.mem_image.mpr ⟨bin o a b, Finset.mem_sdiff.mpr ⟨self_mem_gates_bin o a b, hz⟩,
          by rw [hb, h]⟩
      · rcases Finset.mem_union.mp h with h | h
        · exact monoa (iha h)
        · exact monob (ihb h)

theorem size_hom (F : T ι → T ι) (hn : ∀ a, F (not a) = mkNot (F a))
    (hb : ∀ o a b, F (bin o a b) = mkBin o (F a) (F b))
    (hl : ∀ i, gates (F (leaf i)) = ∅) (hc : ∀ c, gates (F (const c)) = ∅)
    (t : T ι) (Z : Finset (T ι))
    (hZ : ∀ g ∈ Z, g ∈ gates t ∧ ∃ c ∈ children g, ∃ b, F c = const b) :
    (F t).size + Z.card ≤ t.size := by
  have h1 := Finset.card_le_card (gates_hom F hn hb hl hc Z (fun g hg => (hZ g hg).2) t)
  have h2 : ((gates t \ Z).image F).card ≤ (gates t \ Z).card := Finset.card_image_le
  have h3 : (gates t \ Z).card = (gates t).card - Z.card :=
    Finset.card_sdiff_of_subset (fun g hg => (hZ g hg).1)
  have h4 : Z.card ≤ (gates t).card := Finset.card_le_card (fun g hg => (hZ g hg).1)
  unfold size
  omega

def Norm (t : T ι) : Prop :=
  ∀ g ∈ gates t, (∀ c ∈ children g, ∀ b, c ≠ const b) ∧ ∀ o a, g ≠ bin o a a

theorem norm_simp (t : T ι) : Norm (simp t) := by
  induction t with
  | leaf i => intro g hg; simp [simp, gates] at hg
  | const b => intro g hg; simp [simp, gates] at hg
  | not a ih =>
    intro g hg
    simp only [simp] at hg
    rcases mkNot_cases (simp a) with ⟨c, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hg; simp [gates] at hg
    · rw [h1] at hg
      rcases Finset.mem_insert.mp hg with h | h
      · subst h
        refine ⟨?_, by intro o a' h; cases h⟩
        intro c hc b
        simp only [children, List.mem_singleton] at hc
        subst hc
        exact h2 b
      · exact ih g h
  | bin o a b iha ihb =>
    intro g hg
    simp only [simp] at hg
    rcases mkBin_cases o (simp a) (simp b) with h | h | h | ⟨h, hne, hca, hcb⟩
    · rw [h] at hg; simp [gates] at hg
    · rw [h] at hg; exact iha g hg
    · rw [h] at hg; exact ihb g hg
    · rw [h] at hg
      rcases Finset.mem_insert.mp hg with h' | h'
      · subst h'
        refine ⟨?_, ?_⟩
        · intro c hc b'
          simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with hc | hc <;> subst hc
          · exact hca b'
          · exact hcb b'
        · intro o' a' h''
          injection h'' with _ e1 e2
          exact hne (e1.trans e2.symm)
      · rcases Finset.mem_union.mp h' with h' | h'
        · exact iha g h'
        · exact ihb g h'

theorem exists_low (t : T ι) (h : gates t ≠ ∅) :
    ∃ g ∈ gates t, ∀ c ∈ children g, gates c = ∅ := by
  induction t with
  | leaf i => simp [gates] at h
  | const b => simp [gates] at h
  | not a ih =>
    by_cases ha : gates a = ∅
    · exact ⟨not a, self_mem_gates_not a, by simpa [children] using ha⟩
    · obtain ⟨g, hg, hc⟩ := ih ha
      exact ⟨g, Finset.mem_insert_of_mem hg, hc⟩
  | bin o a b iha ihb =>
    by_cases ha : gates a = ∅
    · by_cases hb : gates b = ∅
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha, hb]⟩
      · obtain ⟨g, hg, hc⟩ := ihb hb
        exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_union_right _ hg), hc⟩
    · obtain ⟨g, hg, hc⟩ := iha ha
      exact ⟨g, Finset.mem_insert_of_mem (Finset.mem_union_left _ hg), hc⟩

theorem exists_bottom (t : T ι) (hn : Norm t) (hs : 0 < t.size) :
    ∃ g ∈ gates t, (∃ i, g = not (leaf i)) ∨ ∃ o i j, i ≠ j ∧ g = bin o (leaf i) (leaf j) := by
  have hne : gates t ≠ ∅ := by
    intro h
    simp [size, h] at hs
  obtain ⟨g, hg, hc⟩ := exists_low t hne
  have hN := hn g hg
  have key : ∀ c ∈ children g, ∃ i, c = leaf i := by
    intro c hcm
    rcases gates_eq_empty c (hc c hcm) with h | ⟨b, h⟩
    · exact h
    · exact absurd h (hN.1 c hcm b)
  refine ⟨g, hg, ?_⟩
  cases g with
  | leaf i => exact absurd hg (leaf_not_mem_gates t i)
  | const b => exact absurd hg (const_not_mem_gates t b)
  | not a =>
    obtain ⟨i, hi⟩ := key a (by simp [children])
    exact Or.inl ⟨i, by rw [hi]⟩
  | bin o a b =>
    obtain ⟨i, hi⟩ := key a (by simp [children])
    obtain ⟨j, hj⟩ := key b (by simp [children])
    subst hi
    subst hj
    refine Or.inr ⟨o, i, j, ?_, rfl⟩
    intro hij
    subst hij
    exact hN.2 o (leaf i) rfl

section dec
variable [DecidableEq ι]

theorem eval_congr (t : T ι) (e e' : ι → Bool) (h : ∀ i ∈ leaves t, e i = e' i) :
    t.eval e = t.eval e' := by
  induction t with
  | leaf i => exact h i (by simp [leaves])
  | const b => rfl
  | not a ih => simp only [eval]; rw [ih h]
  | bin o a b iha ihb =>
    simp only [eval]
    rw [iha (fun i hi => h i (by simp [leaves, hi])), ihb (fun i hi => h i (by simp [leaves, hi]))]

theorem leaves_mkNot (a : T ι) : leaves (mkNot a) = leaves a := by
  cases a <;> simp [mkNot, leaves]

theorem leaves_mkBin (o : Bool) (a b : T ι) : leaves (mkBin o a b) ⊆ leaves a ∪ leaves b := by
  rcases mkBin_cases o a b with h | h | h | ⟨h, -⟩ <;> rw [h]
  · simp [leaves]
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right
  · simp [leaves]

theorem leaves_simp (t : T ι) : leaves (simp t) ⊆ leaves t := by
  induction t with
  | leaf i => simp [simp]
  | const b => simp [simp]
  | not a ih => simpa [simp, leaves_mkNot, leaves] using ih
  | bin o a b iha ihb =>
    simp only [simp, leaves]
    exact (leaves_mkBin o _ _).trans (Finset.union_subset_union iha ihb)

theorem eval_restrict (i : ι) (e : ι → Bool) (hi : e i = false) (t : T ι) :
    (restrict i t).eval e = t.eval e := by
  induction t with
  | leaf j =>
    simp only [restrict]
    split_ifs with h
    · subst h; simp [eval, hi]
    · rfl
  | const b => rfl
  | not a ih => simp [restrict, eval, ih]
  | bin o a b iha ihb => simp [restrict, eval, iha, ihb]

theorem leaves_restrict (i : ι) (t : T ι) : leaves (restrict i t) ⊆ (leaves t).erase i := by
  induction t with
  | leaf j =>
    simp only [restrict]
    split_ifs with h
    · simp [leaves]
    · simp [leaves, h]
  | const b => simp [restrict, leaves]
  | not a ih => simpa [restrict, leaves] using ih
  | bin o a b iha ihb =>
    simp only [restrict, leaves]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have := Finset.mem_erase.mp (iha hx)
      exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_left _ this.2⟩
    · have := Finset.mem_erase.mp (ihb hx)
      exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_right _ this.2⟩

noncomputable def kill (i : ι) (t : T ι) : T ι := simp (restrict i t)

theorem kill_spec (t : T ι) (i : ι) : Norm (kill i t) ∧ leaves (kill i t) ⊆ (leaves t).erase i ∧
    ∀ e : ι → Bool, e i = false → (kill i t).eval e = t.eval e :=
  ⟨norm_simp _, (leaves_simp _).trans (leaves_restrict i t),
    fun e he => (eval_simp e _).trans (eval_restrict i e he t)⟩

theorem kill_count (t : T ι) (i : ι) (Z : Finset (T ι))
    (hZ : ∀ g ∈ Z, g ∈ gates t ∧ ∃ c ∈ children g, ∃ b, kill i c = const b) :
    (kill i t).size + Z.card ≤ t.size := by
  apply size_hom (kill i) (fun a => rfl) (fun o a b => rfl) _ (fun c => by simp [kill, restrict, simp, gates]) t Z hZ
  intro j
  simp only [kill, restrict]
  split_ifs <;> simp [simp, gates]

theorem kill_leaf (i : ι) : kill i (leaf i : T ι) = const false := by
  simp [kill, restrict, simp]

noncomputable def readers (t : T ι) (i : ι) : Finset (T ι) :=
  (gates t).filter (fun g => leaf i ∈ children g)

theorem kill_readers (t : T ι) (i : ι) : (kill i t).size + (readers t i).card ≤ t.size := by
  apply kill_count
  intro g hg
  have := Finset.mem_filter.mp hg
  exact ⟨this.1, leaf i, this.2, false, kill_leaf i⟩

theorem kill_and_not (t : T ι) (i : ι) (g : T ι) (hg : g ∈ gates t) (hne : g ≠ t)
    (hgi : g = not (leaf i) ∨ ∃ c, g = bin true (leaf i) c ∨ g = bin true c (leaf i)) :
    (kill i t).size + 2 ≤ t.size := by
  obtain ⟨p, hp, hc⟩ := exists_parent hg hne
  have hgp : g ≠ p := child_ne hc
  have hkg : ∃ b, kill i g = const b := by
    rcases hgi with h | ⟨c, h | h⟩ <;> subst h
    · exact ⟨true, by simp [kill, restrict, simp, mkNot]⟩
    · exact ⟨false, by simp [kill, restrict, simp, mkBin]⟩
    · exact ⟨false, by simp [kill, restrict, simp, mkBin]⟩
  have hgc : leaf i ∈ children g := by
    rcases hgi with h | ⟨c, h | h⟩ <;> subst h <;> simp [children]
  have := kill_count t i {g, p} (by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst h; exact ⟨hg, leaf i, hgc, false, kill_leaf i⟩
    · rw [Finset.mem_singleton.mp h]
      obtain ⟨b, hb⟩ := hkg
      exact ⟨hp, g, hc, b, hb⟩)
  rw [Finset.card_pair hgp] at this
  exact this

end dec

noncomputable def repl (g z : T ι) : T ι → T ι
  | leaf i => if leaf i = g then z else leaf i
  | const b => if const b = g then z else const b
  | not a => if not a = g then z else not (repl g z a)
  | bin o a b => if bin o a b = g then z else bin o (repl g z a) (repl g z b)

theorem gates_repl (g z : T ι) (hz : gates z = ∅) :
    ∀ t : T ι, gates (repl g z t) ⊆ (gates t \ {g}).image (repl g z) := by
  intro t
  induction t with
  | leaf i => simp only [repl]; split_ifs <;> simp [hz, gates]
  | const b => simp only [repl]; split_ifs <;> simp [hz, gates]
  | not a ih =>
    by_cases h : not a = g
    · simp [repl, h, hz]
    · have mono : (gates a \ {g}).image (repl g z) ⊆ (gates (not a) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (le_refl _))
      have e : repl g z (not a) = not (repl g z a) := by simp [repl, h]
      rw [e]
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact Finset.mem_image.mpr ⟨not a, Finset.mem_sdiff.mpr ⟨self_mem_gates_not a,
          by simpa using h⟩, by rw [e, hx]⟩
      · exact mono (ih hx)
  | bin o a b iha ihb =>
    by_cases h : bin o a b = g
    · simp [repl, h, hz]
    · have monoa : (gates a \ {g}).image (repl g z) ⊆ (gates (bin o a b) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)) (le_refl _))
      have monob : (gates b \ {g}).image (repl g z) ⊆ (gates (bin o a b) \ {g}).image (repl g z) :=
        Finset.image_subset_image (Finset.sdiff_subset_sdiff
          (Finset.subset_union_right.trans (Finset.subset_insert _ _)) (le_refl _))
      have e : repl g z (bin o a b) = bin o (repl g z a) (repl g z b) := by simp [repl, h]
      rw [e]
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact Finset.mem_image.mpr ⟨bin o a b, Finset.mem_sdiff.mpr ⟨self_mem_gates_bin o a b,
          by simpa using h⟩, by rw [e, hx]⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact monoa (iha hx)
        · exact monob (ihb hx)

theorem size_repl (t g z : T ι) (hg : g ∈ gates t) (hz : gates z = ∅) :
    (repl g z t).size + 1 ≤ t.size := by
  have h1 := Finset.card_le_card (gates_repl g z hz t)
  have h2 : ((gates t \ {g}).image (repl g z)).card ≤ (gates t \ {g}).card := Finset.card_image_le
  have h3 : (gates t \ {g}).card = (gates t).card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hg), Finset.card_singleton]
  have h4 : 0 < (gates t).card := Finset.card_pos.mpr ⟨g, hg⟩
  unfold size
  omega

theorem eval_repl (g z : T ι) (e : ι → Bool) (h : z.eval e = g.eval e) (t : T ι) :
    (repl g z t).eval e = t.eval e := by
  induction t with
  | leaf i =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · rfl
  | const b =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · rfl
  | not a ih =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · simp [eval, ih]
  | bin o a b iha ihb =>
    simp only [repl]
    split_ifs with h'
    · rw [h, ← h']
    · simp [eval, iha, ihb]

theorem children_length (g : T ι) : (children g).length ≤ 2 := by
  cases g <;> simp [children]

section dec2
variable [DecidableEq ι]

theorem leaves_repl (g z : T ι) (t : T ι) : ∀ i ∈ leaves (repl g z t),
    i ∈ leaves z ∨ t = leaf i ∨ ∃ p ∈ gates t, p ≠ g ∧ leaf i ∈ children p := by
  induction t with
  | leaf j =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves, Finset.mem_singleton] at hi
      exact Or.inr (Or.inl (by rw [hi]))
  | const b =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp [leaves] at hi
  | not a ih =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves] at hi
      rcases ih i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨not a, self_mem_gates_not a, h, by simp [children, h1]⟩)
      · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem hp, hpg, hc⟩)
  | bin o a b iha ihb =>
    intro i hi
    simp only [repl] at hi
    split_ifs at hi with h
    · exact Or.inl hi
    · simp only [leaves, Finset.mem_union] at hi
      rcases hi with hi | hi
      · rcases iha i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨bin o a b, self_mem_gates_bin o a b, h, by simp [children, h1]⟩)
        · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hpg, hc⟩)
      · rcases ihb i hi with h1 | h1 | ⟨p, hp, hpg, hc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨bin o a b, self_mem_gates_bin o a b, h, by simp [children, h1]⟩)
        · exact Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hpg, hc⟩)

theorem or_only (t : T ι) (a b : ι) (hg : bin false (leaf a) (leaf b) ∈ gates t)
    (ha : ∀ p ∈ gates t, leaf a ∈ children p → p = bin false (leaf a) (leaf b))
    (hb : ∀ p ∈ gates t, leaf b ∈ children p → p = bin false (leaf a) (leaf b))
    (e e' : ι → Bool) (h : ∀ k, k ≠ a → k ≠ b → e k = e' k) (hab : (e a || e b) = (e' a || e' b)) :
    t.eval e = t.eval e' := by
  have key : ∀ s : T ι, (s ∈ gates t ∨ gates s = ∅) →
      s = leaf a ∨ s = leaf b ∨ s.eval e = s.eval e' := by
    intro s
    induction s with
    | leaf k =>
      intro _
      by_cases h1 : k = a
      · exact Or.inl (by rw [h1])
      · by_cases h2 : k = b
        · exact Or.inr (Or.inl (by rw [h2]))
        · exact Or.inr (Or.inr (h k h1 h2))
    | const c => intro _; exact Or.inr (Or.inr rfl)
    | not c ih =>
      intro hs
      have hs' : not c ∈ gates t := by
        rcases hs with hs | hs
        · exact hs
        · exact absurd hs (Finset.ne_empty_of_mem (self_mem_gates_not c))
      have hc : c ∈ gates t ∨ gates c = ∅ := by
        by_cases hce : gates c = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem (self_mem_gates c (Or.inr hce))))
      refine Or.inr (Or.inr ?_)
      rcases ih hc with h1 | h1 | h1
      · have := ha _ hs' (by simp [children, h1]); cases this
      · have := hb _ hs' (by simp [children, h1]); cases this
      · simp [eval, h1]
    | bin o c1 c2 ih1 ih2 =>
      intro hs
      have hs' : bin o c1 c2 ∈ gates t := by
        rcases hs with hs | hs
        · exact hs
        · exact absurd hs (Finset.ne_empty_of_mem (self_mem_gates_bin o c1 c2))
      have hc1 : c1 ∈ gates t ∨ gates c1 = ∅ := by
        by_cases hce : gates c1 = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (self_mem_gates c1 (Or.inr hce)))))
      have hc2 : c2 ∈ gates t ∨ gates c2 = ∅ := by
        by_cases hce : gates c2 = ∅
        · exact Or.inr hce
        · exact Or.inl (gates_trans hs' (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (self_mem_gates c2 (Or.inr hce)))))
      refine Or.inr (Or.inr ?_)
      by_cases hsg : bin o c1 c2 = bin false (leaf a) (leaf b)
      · rw [hsg]; simpa [eval] using hab
      · rcases ih1 hc1 with h1 | h1 | h1
        · exact absurd (ha _ hs' (by simp [children, h1])) hsg
        · exact absurd (hb _ hs' (by simp [children, h1])) hsg
        · rcases ih2 hc2 with h2 | h2 | h2
          · exact absurd (ha _ hs' (by simp [children, h2])) hsg
          · exact absurd (hb _ hs' (by simp [children, h2])) hsg
          · simp [eval, h1, h2]
  have ht : t ∈ gates t := self_mem_gates t (Or.inr (Finset.ne_empty_of_mem hg))
  rcases key t (Or.inl ht) with h1 | h1 | h1
  · rw [h1] at ht; exact absurd ht (leaf_not_mem_gates _ _)
  · rw [h1] at ht; exact absurd ht (leaf_not_mem_gates _ _)
  · exact h1

theorem leaf_parent (i : ι) : ∀ t : T ι, i ∈ leaves t → t ≠ leaf i →
    ∃ p ∈ gates t, leaf i ∈ children p := by
  intro t
  induction t with
  | leaf j =>
    intro hi hne
    simp only [leaves, Finset.mem_singleton] at hi
    exact absurd (by rw [hi]) hne
  | const b => intro hi; simp [leaves] at hi
  | not a ih =>
    intro hi _
    simp only [leaves] at hi
    by_cases ha : a = leaf i
    · exact ⟨not a, self_mem_gates_not a, by simp [children, ha]⟩
    · obtain ⟨p, hp, hc⟩ := ih hi ha
      exact ⟨p, Finset.mem_insert_of_mem hp, hc⟩
  | bin o a b iha ihb =>
    intro hi _
    simp only [leaves, Finset.mem_union] at hi
    rcases hi with hi | hi
    · by_cases ha : a = leaf i
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, ha]⟩
      · obtain ⟨p, hp, hc⟩ := iha hi ha
        exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_left _ hp), hc⟩
    · by_cases hb : b = leaf i
      · exact ⟨bin o a b, self_mem_gates_bin o a b, by simp [children, hb]⟩
      · obtain ⟨p, hp, hc⟩ := ihb hi hb
        exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_union_right _ hp), hc⟩

theorem leaves_le (t : T ι) : (leaves t).card ≤ t.size + 1 := by
  let U : Finset (T ι) := gates t ∪ (leaves t).image leaf
  let S : Finset (T ι) := (gates t).biUnion (fun p => (children p).toFinset)
  have hdisj : Disjoint (gates t) ((leaves t).image leaf) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    exact leaf_not_mem_gates t i hx
  have hU : U.card = (gates t).card + (leaves t).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun i j h => by injection h)]
  have hsub : U.erase t ⊆ S := by
    intro x hx
    obtain ⟨hne, hxU⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_union.mp hxU with h | h
    · obtain ⟨p, hp, hc⟩ := exists_parent h hne
      exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hc⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p, hp, hc⟩ := leaf_parent i t hi (fun h' => hne h'.symm)
      exact Finset.mem_biUnion.mpr ⟨p, hp, List.mem_toFinset.mpr hc⟩
  have hS : S.card ≤ (gates t).card * 2 := by
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => ?_)
    exact (List.toFinset_card_le _).trans (children_length p)
  have h1 := Finset.card_le_card hsub
  have h2 : U.card - 1 ≤ (U.erase t).card := Finset.pred_card_le_card_erase
  unfold size
  omega

end dec2

end T

def gateT (w : List (T ℕ)) (g : Gate) : T ℕ :=
  match g.op, g.inputs with
  | GateOp.not, [] => T.const true
  | GateOp.not, a :: _ => T.not (w.getD a (T.const false))
  | GateOp.and, [] => T.const true
  | GateOp.and, [a] => w.getD a (T.const false)
  | GateOp.and, [a, b] => T.bin true (w.getD a (T.const false)) (w.getD b (T.const false))
  | GateOp.or, [] => T.const false
  | GateOp.or, [a] => w.getD a (T.const false)
  | GateOp.or, [a, b] => T.bin false (w.getD a (T.const false)) (w.getD b (T.const false))
  | _, _ => T.const false

def wiresT (gs : List Gate) (w : List (T ℕ)) : List (T ℕ) :=
  gs.foldl (fun w g => w ++ [gateT w g]) w

def toT (m : ℕ) (C : Circuit) : T ℕ :=
  (wiresT C.gates ((List.range m).map T.leaf)).getD C.output (T.const false)

theorem getD_map_eval (e : ℕ → Bool) (W : List (T ℕ)) (i : ℕ) :
    (W.map (T.eval e)).getD i false = (W.getD i (T.const false)).eval e := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp [T.eval]

theorem gateT_eval (e : ℕ → Bool) (W : List (T ℕ)) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    (gateT W g).eval e = g.op.eval (g.inputs.map fun i => (W.map (T.eval e)).getD i false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only [getD_map_eval]
  rcases hop with h | h | h <;> subst h
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | [a], _ => simp [gateT, T.eval, GateOp.eval]
    | [a, b], _ => simp [gateT, T.eval, GateOp.eval]
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | [a], _ => simp [gateT, T.eval, GateOp.eval]
    | [a, b], _ => simp [gateT, T.eval, GateOp.eval]
  · match ins, hlen with
    | [], _ => simp [gateT, T.eval, GateOp.eval]
    | a :: l, _ => simp [gateT, T.eval, GateOp.eval]

theorem wiresT_eval (e : ℕ → Bool) (gs : List Gate)
    (hF : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ W : List (T ℕ), (wiresT gs W).map (T.eval e) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W.map (T.eval e)) := by
  induction gs with
  | nil => intro W; rfl
  | cons g gs ih =>
    intro W
    have h1 := hF g (by simp)
    have := ih (fun g' hg' => hF g' (by simp [hg'])) (W ++ [gateT W g])
    simp only [wiresT, List.foldl_cons] at this ⊢
    rw [this]
    simp [gateT_eval e W g h1.1 h1.2]

def Cov (S : Finset (T ℕ)) (W : List (T ℕ)) : Prop := ∀ t ∈ W, T.gates t ⊆ S

theorem cov_getD {S : Finset (T ℕ)} {W : List (T ℕ)} (h : Cov S W) (a : ℕ) :
    T.gates (W.getD a (T.const false)) ⊆ S := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [T.gates]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateT_gates {S : Finset (T ℕ)} {W : List (T ℕ)} (h : Cov S W) (g : Gate) :
    T.gates (gateT W g) ⊆ insert (gateT W g) S := by
  obtain ⟨op, ins⟩ := g
  have h0 := cov_getD h
  have ins_sub : ∀ {A B : Finset (T ℕ)} (x : T ℕ), A ⊆ B → A ⊆ insert x B :=
    fun x hAB => hAB.trans (Finset.subset_insert _ _)
  unfold gateT
  split
  all_goals first
    | (simp [T.gates]; done)
    | exact ins_sub _ (h0 _)
    | (simp only [T.gates]
       apply Finset.insert_subset_insert
       first
         | exact h0 _
         | exact Finset.union_subset (h0 _) (h0 _))

theorem wiresT_cov (gs : List Gate) : ∀ (W : List (T ℕ)) (S : Finset (T ℕ)), Cov S W →
    ∃ S' : Finset (T ℕ), S'.card ≤ S.card + gs.length ∧ Cov S' (wiresT gs W) := by
  induction gs with
  | nil => intro W S h; exact ⟨S, by simp, h⟩
  | cons g gs ih =>
    intro W S h
    have hc : Cov (insert (gateT W g) S) (W ++ [gateT W g]) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact (h t ht).trans (Finset.subset_insert _ _)
      · rw [List.mem_singleton.mp ht]; exact gateT_gates h g
    obtain ⟨S', hS', hcov⟩ := ih (W ++ [gateT W g]) _ hc
    refine ⟨S', ?_, hcov⟩
    have := Finset.card_insert_le (gateT W g) S
    simp only [List.length_cons]
    omega

def Low (m : ℕ) (W : List (T ℕ)) : Prop := ∀ t ∈ W, ∀ i ∈ T.leaves t, i < m

theorem low_getD {m : ℕ} {W : List (T ℕ)} (h : Low m W) (a : ℕ) :
    ∀ i ∈ T.leaves (W.getD a (T.const false)), i < m := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [T.leaves]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateT_low {m : ℕ} {W : List (T ℕ)} (h : Low m W) (g : Gate) :
    ∀ i ∈ T.leaves (gateT W g), i < m := by
  obtain ⟨op, ins⟩ := g
  have h0 := low_getD h
  unfold gateT
  split
  all_goals first
    | (simp [T.leaves]; done)
    | exact h0 _
    | (simp only [T.leaves]
       first
         | exact h0 _
         | (intro i hi
            rcases Finset.mem_union.mp hi with hi | hi
            · exact h0 _ i hi
            · exact h0 _ i hi))

theorem wiresT_low {m : ℕ} (gs : List Gate) : ∀ W : List (T ℕ), Low m W → Low m (wiresT gs W) := by
  induction gs with
  | nil => intro W h; exact h
  | cons g gs ih =>
    intro W h
    apply ih
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h t ht
    · rw [List.mem_singleton.mp ht]; exact gateT_low h g

theorem conv (m : ℕ) (C : Circuit) (hF : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ t : T ℕ, t.size ≤ C.size ∧ (∀ i ∈ t.leaves, i < m) ∧
      ∀ x : List Bool, x.length = m → t.eval (fun i => x.getD i false) = C.eval x := by
  refine ⟨toT m C, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, hcov⟩ := wiresT_cov C.gates ((List.range m).map T.leaf) ∅ (by
      intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      simp [T.gates])
    have := Finset.card_le_card (cov_getD hcov C.output)
    simp only [Finset.card_empty, zero_add] at hS
    exact this.trans hS
  · have hl : Low m (wiresT C.gates ((List.range m).map T.leaf)) := by
      apply wiresT_low
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      simpa [T.leaves] using hi
    exact low_getD hl C.output
  · intro x hx
    have h0 : ((List.range m).map T.leaf).map (T.eval fun i => x.getD i false) = x := by
      apply List.ext_getElem
      · simp [hx]
      · intro i h1 h2
        simp [T.eval, h2]
    have := wiresT_eval (fun i => x.getD i false) C.gates hF ((List.range m).map T.leaf)
    rw [h0] at this
    unfold toT Circuit.eval Circuit.wires
    rw [← this, getD_map_eval]

def toFin (m : ℕ) : T ℕ → T (Fin m)
  | T.leaf i => if h : i < m then T.leaf ⟨i, h⟩ else T.const false
  | T.const b => T.const b
  | T.not a => T.not (toFin m a)
  | T.bin o a b => T.bin o (toFin m a) (toFin m b)

theorem toFin_gates (m : ℕ) (t : T ℕ) : T.gates (toFin m t) ⊆ (T.gates t).image (toFin m) := by
  induction t with
  | leaf i => simp only [toFin]; split_ifs <;> simp [T.gates]
  | const b => simp [toFin, T.gates]
  | not a ih =>
    simp only [toFin, T.gates, Finset.image_insert]
    exact Finset.insert_subset_insert _ ih
  | bin o a b iha ihb =>
    simp only [toFin, T.gates, Finset.image_insert, Finset.image_union]
    exact Finset.insert_subset_insert _ (Finset.union_subset_union iha ihb)

theorem toFin_size (m : ℕ) (t : T ℕ) : (toFin m t).size ≤ t.size :=
  (Finset.card_le_card (toFin_gates m t)).trans Finset.card_image_le

theorem toFin_eval (m : ℕ) (x : Fin m → Bool) (t : T ℕ) :
    (toFin m t).eval x = t.eval (fun i => (List.ofFn x).getD i false) := by
  induction t with
  | leaf i =>
    simp only [toFin]
    split_ifs with h
    · simp [T.eval, h]
    · simp [T.eval, h]
  | const b => rfl
  | not a ih => simp [toFin, T.eval, ih]
  | bin o a b iha ihb => simp [toFin, T.eval, iha, ihb]

def Sz {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ t : T (Fin m), t.size ≤ s ∧ ∀ x, t.eval x = f x

theorem K1 : ∀ (m : ℕ) (C : Circuit), PEqualNP.MetaComplexity.FanInTwo C →
    Sz (fun x : Fin m → Bool => C.eval (List.ofFn x)) C.size := by
  intro m C hF
  obtain ⟨t, hs, -, he⟩ := conv m C hF
  refine ⟨toFin m t, (toFin_size m t).trans hs, ?_⟩
  intro x
  rw [toFin_eval]
  exact he (List.ofFn x) (by simp)

theorem K2 : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ), Sz f s →
    ∃ D : Finset (Fin m), D.card ≤ s + 1 ∧
      ∀ x y : Fin m → Bool, (∀ i ∈ D, x i = y i) → f x = f y := by
  rintro m f s ⟨t, hs, he⟩
  refine ⟨T.leaves t, ?_, ?_⟩
  · have := T.leaves_le t
    omega
  · intro x y h
    rw [← he x, ← he y]
    exact T.eval_congr t x y h

theorem K3 : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ), Sz f s →
    (∃ c : Bool, ∀ x, f x = c) ∨
    (∃ a : Fin m, ∀ x, f x = x a) ∨
    (1 ≤ s ∧ ∃ (a : Fin m) (c : Bool), ∀ x, x a = false → f x = c) ∨
    (2 ≤ s ∧ ∃ (a : Fin m) (f' : (Fin m → Bool) → Bool), Sz f' (s - 2) ∧
      ∀ x, x a = false → f' x = f x) ∨
    (1 ≤ s ∧ ∃ (a b : Fin m) (f' : (Fin m → Bool) → Bool), a ≠ b ∧ Sz f' (s - 1) ∧
      ∀ x, f x = f' (Function.update (Function.update x a (x a || x b)) b false)) := by
  rintro m f s ⟨t0, hs0, he0⟩

  obtain ⟨t, hn, hs, he⟩ : ∃ t : T (Fin m), T.Norm t ∧ t.size ≤ s ∧ ∀ x, t.eval x = f x :=
    ⟨T.simp t0, T.norm_simp t0, (T.size_simp t0).trans hs0, fun x => (T.eval_simp x t0).trans (he0 x)⟩

  have stepC : ∀ a : Fin m, (T.kill a t).size + 2 ≤ t.size →
      2 ≤ s ∧ ∃ (a : Fin m) (f' : (Fin m → Bool) → Bool), Sz f' (s - 2) ∧
        ∀ x, x a = false → f' x = f x := by
    intro a h
    refine ⟨by omega, a, fun x => (T.kill a t).eval x, ⟨T.kill a t, by omega, fun x => rfl⟩, ?_⟩
    intro x hx
    rw [← he x]
    exact (T.kill_spec t a).2.2 x hx
  by_cases h0 : T.gates t = ∅
  · rcases T.gates_eq_empty t h0 with ⟨a, ha⟩ | ⟨c, hc⟩
    · exact Or.inr (Or.inl ⟨a, fun x => by rw [← he x, ha]; rfl⟩)
    · exact Or.inl ⟨c, fun x => by rw [← he x, hc]; rfl⟩
  have hpos : 0 < t.size := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  obtain ⟨g, hg, hshape⟩ := T.exists_bottom t hn hpos
  by_cases hroot : g = t
  ·
    rcases hshape with ⟨a, hga⟩ | ⟨o, i, j, hij, hgb⟩
    · refine Or.inr (Or.inr (Or.inl ⟨by omega, a, true, ?_⟩))
      intro x hx
      rw [← he x, ← hroot, hga]
      simp [T.eval, hx]
    · cases o with
      | true =>
        refine Or.inr (Or.inr (Or.inl ⟨by omega, i, false, ?_⟩))
        intro x hx
        rw [← he x, ← hroot, hgb]
        simp [T.eval, hx]
      | false =>
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, i, j, fun x => x i, hij,
          ⟨T.leaf i, by simp [T.size, T.gates], fun x => rfl⟩, ?_⟩)))
        intro x
        rw [← he x, ← hroot, hgb]
        simp [T.eval, Function.update_of_ne hij]
  · rcases hshape with ⟨a, hga⟩ | ⟨o, i, j, hij, hgb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (stepC a (T.kill_and_not t a g hg hroot (Or.inl hga))))))
    · cases o with
      | true =>
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (stepC i (T.kill_and_not t i g hg hroot (Or.inr ⟨T.leaf j, Or.inl hgb⟩))))))
      | false =>

        have two : ∀ (a : Fin m) (p : T (Fin m)), p ∈ T.gates t → p ≠ g → T.leaf a ∈ T.children p →
            T.leaf a ∈ T.children g → (T.kill a t).size + 2 ≤ t.size := by
          intro a p hp hpg hcp hcg
          have h1 := T.kill_readers t a
          have h2 : ({g, p} : Finset (T (Fin m))) ⊆ T.readers t a := by
            intro x hx
            rcases Finset.mem_insert.mp hx with h | h
            · rw [h]; exact Finset.mem_filter.mpr ⟨hg, hcg⟩
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hp, hcp⟩
          have h3 := Finset.card_le_card h2
          rw [Finset.card_pair (fun h => hpg h.symm)] at h3
          omega
        by_cases hi : ∃ p ∈ T.gates t, p ≠ g ∧ T.leaf i ∈ T.children p
        · obtain ⟨p, hp, hpg, hcp⟩ := hi
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (stepC i (two i p hp hpg hcp (by rw [hgb]; simp [T.children]))))))
        by_cases hj : ∃ p ∈ T.gates t, p ≠ g ∧ T.leaf j ∈ T.children p
        · obtain ⟨p, hp, hpg, hcp⟩ := hj
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (stepC j (two j p hp hpg hcp (by rw [hgb]; simp [T.children]))))))

        have hsz := T.size_repl t g (T.leaf i) hg (by simp [T.gates])
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, i, j,
          fun x => (T.repl g (T.leaf i) t).eval x, hij,
          ⟨T.repl g (T.leaf i) t, by omega, fun x => rfl⟩, ?_⟩)))
        intro x
        have hyi : Function.update (Function.update x i (x i || x j)) j false i = (x i || x j) := by
          rw [Function.update_of_ne hij, Function.update_self]
        have hyj : Function.update (Function.update x i (x i || x j)) j false j = false :=
          Function.update_self _ _ _
        have hrep : (T.repl g (T.leaf i) t).eval
            (Function.update (Function.update x i (x i || x j)) j false) =
            t.eval (Function.update (Function.update x i (x i || x j)) j false) :=
          T.eval_repl g (T.leaf i) _ (by rw [hgb]; simp [T.eval, hyi]) t
        show f x = (T.repl g (T.leaf i) t).eval
          (Function.update (Function.update x i (x i || x j)) j false)
        rw [hrep, ← he x]
        subst hgb
        apply T.or_only t i j hg
        · intro p hp hc
          by_contra hne
          exact hi ⟨p, hp, hne, hc⟩
        · intro p hp hc
          by_contra hne
          exact hj ⟨p, hp, hne, hc⟩
        · intro k hki hkj
          rw [Function.update_of_ne hkj, Function.update_of_ne hki]
        · rw [hyi, hyj]; simp
end F2Elim

namespace Bk
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical
open F2Elim

def tsz {ι : Type} : T ι → ℕ
  | T.leaf _ => 0
  | T.const _ => 0
  | T.not a => tsz a + 1
  | T.bin _ a b => tsz a + tsz b + 1

noncomputable def ref {m : ℕ} (l : List (T (Fin m))) : T (Fin m) → ℕ
  | T.leaf i => i.val
  | t => m + l.idxOf t

noncomputable def gateOf {m : ℕ} (l : List (T (Fin m))) : T (Fin m) → Gate
  | T.not a => ⟨GateOp.not, [ref l a]⟩
  | T.bin o a b => ⟨if o then GateOp.and else GateOp.or, [ref l a, ref l b]⟩
  | _ => ⟨GateOp.or, []⟩

def IsGate {ι : Type} : T ι → Prop
  | T.not _ => True
  | T.bin _ _ _ => True
  | _ => False

def Good {m : ℕ} (l : List (T (Fin m))) : Prop :=
  l.Nodup ∧ (∀ g ∈ l, IsGate g) ∧
    ∀ l1 l2 g, l = l1 ++ g :: l2 → ∀ c ∈ T.children g, (∃ i, c = T.leaf i) ∨ c ∈ l1

theorem ref_gate {m : ℕ} (l : List (T (Fin m))) (c : T (Fin m)) (h : IsGate c) :
    ref l c = m + l.idxOf c := by
  cases c <;> simp [IsGate] at h <;> rfl

theorem getD_ref {m : ℕ} (x : Fin m → Bool) (l l1 l2 : List (T (Fin m))) (hl : l = l1 ++ l2)
    (hg : ∀ g ∈ l, IsGate g) (c : T (Fin m)) (hc : (∃ i, c = T.leaf i) ∨ c ∈ l1) :
    (List.ofFn x ++ l1.map (T.eval x)).getD (ref l c) false = c.eval x := by
  rcases hc with ⟨i, rfl⟩ | hc
  · have h1 : (ref l (T.leaf i)) < (List.ofFn x).length := by simp [ref]
    rw [List.getD_append _ _ _ _ h1, List.getD_eq_getElem _ _ h1]
    simp [ref, T.eval]
  · have hcl : c ∈ l := by rw [hl]; exact List.mem_append_left _ hc
    rw [ref_gate l c (hg c hcl), List.getD_append_right _ _ _ _ (by simp)]
    have h2 : l.idxOf c = l1.idxOf c := by rw [hl]; exact List.idxOf_append_of_mem hc
    have h3 : l1.idxOf c < l1.length := List.idxOf_lt_length_of_mem hc
    have h4 : l1.idxOf c < (l1.map (T.eval x)).length := by simpa using h3
    simp only [List.length_ofFn, Nat.add_sub_cancel_left, h2]
    rw [List.getD_eq_getElem _ _ h4, List.getElem_map, List.getElem_idxOf h3]

theorem wires_good {m : ℕ} (x : Fin m → Bool) (l : List (T (Fin m))) (hG : Good l) :
    ∀ l1 l2, l = l1 ++ l2 →
      (l1.map (gateOf l)).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn x) = List.ofFn x ++ l1.map (T.eval x) := by
  intro l1
  induction l1 using List.reverseRecOn with
  | nil => intro l2 _; simp
  | append_singleton l1 g ih =>
    intro l2 hl
    have hl' : l = l1 ++ g :: l2 := by rw [hl]; simp
    rw [List.map_append, List.foldl_append, ih (g :: l2) hl']
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.append_assoc]
    congr 2
    have hch := hG.2.2 l1 l2 g hl'
    have hgd := fun c hc => getD_ref x l l1 (g :: l2) hl' hG.2.1 c (hch c hc)
    have hg : IsGate g := hG.2.1 g (by rw [hl']; simp)
    cases g with
    | leaf i => simp [IsGate] at hg
    | const b => simp [IsGate] at hg
    | not a =>
      have := hgd a (by simp [T.children])
      rw [List.getD_eq_getElem?_getD] at this
      simp [gateOf, GateOp.eval, T.eval, this]
    | bin o a b =>
      have ha := hgd a (by simp [T.children])
      have hb := hgd b (by simp [T.children])
      rw [List.getD_eq_getElem?_getD] at ha hb
      cases o <;> simp [gateOf, GateOp.eval, T.eval, ha, hb]

theorem isGate_of_mem {ι : Type} {t g : T ι} (h : g ∈ T.gates t) : IsGate g := by
  cases g with
  | leaf i => exact absurd h (T.leaf_not_mem_gates t i)
  | const b => exact absurd h (T.const_not_mem_gates t b)
  | not a => trivial
  | bin o a b => trivial

theorem tsz_child {ι : Type} {c g : T ι} (h : c ∈ T.children g) : tsz c < tsz g := by
  cases g with
  | leaf i => simp [T.children] at h
  | const b => simp [T.children] at h
  | not a => simp [T.children] at h; subst h; simp [tsz]
  | bin o a b =>
    simp [T.children] at h
    rcases h with rfl | rfl <;> simp [tsz] <;> omega

theorem exists_good {m : ℕ} (t : T (Fin m)) (hN : T.Norm t) :
    ∃ l : List (T (Fin m)), Good l ∧ l.length = t.size ∧ ∀ g, g ∈ l ↔ g ∈ T.gates t := by
  let r : T (Fin m) → T (Fin m) → Prop := fun a b => tsz a ≤ tsz b
  let l := (T.gates t).toList.insertionSort r
  have hperm : l.Perm (T.gates t).toList := List.perm_insertionSort r _
  have hmem : ∀ g, g ∈ l ↔ g ∈ T.gates t := fun g => by rw [hperm.mem_iff, Finset.mem_toList]
  have hpw : l.Pairwise r :=
    @List.pairwise_insertionSort _ r _ ⟨fun a b => Nat.le_total _ _⟩ ⟨fun a b c => Nat.le_trans⟩ _
  refine ⟨l, ⟨hperm.nodup_iff.mpr (Finset.nodup_toList _), fun g hg => isGate_of_mem ((hmem g).mp hg), ?_⟩,
    by rw [hperm.length_eq, Finset.length_toList]; rfl, hmem⟩
  intro l1 l2 g hl c hc
  have hg : g ∈ T.gates t := (hmem g).mp (by rw [hl]; simp)
  cases c with
  | leaf i => exact Or.inl ⟨i, rfl⟩
  | const b => exact absurd rfl ((hN g hg).1 _ hc b)
  | not a =>
    right
    have hcg : T.not a ∈ T.gates t :=
      T.gates_trans hg (T.gates_child hc (T.self_mem_gates_not a))
    have hcl : T.not a ∈ l := (hmem _).mpr hcg
    rw [hl] at hcl hpw
    rcases List.mem_append.mp hcl with h | h
    · exact h
    · exfalso
      have hlt := tsz_child hc
      rcases List.mem_cons.mp h with h | h
      · rw [h] at hlt; omega
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 _ h
        have h' : tsz g ≤ tsz (T.not a) := this
        omega
  | bin o a b =>
    right
    have hcg : T.bin o a b ∈ T.gates t :=
      T.gates_trans hg (T.gates_child hc (T.self_mem_gates_bin o a b))
    have hcl : T.bin o a b ∈ l := (hmem _).mpr hcg
    rw [hl] at hcl hpw
    rcases List.mem_append.mp hcl with h | h
    · exact h
    · exfalso
      have hlt := tsz_child hc
      rcases List.mem_cons.mp h with h | h
      · rw [h] at hlt; omega
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 _ h
        have h' : tsz g ≤ tsz (T.bin o a b) := this
        omega

theorem back {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) (h : Sz f s) :
    (∃ c : Bool, ∀ x, f x = c) ∨
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin m → Bool, C.eval (List.ofFn x) = f x := by
  obtain ⟨t0, hs, hev⟩ := h
  have hN := T.norm_simp t0
  have hsz := T.size_simp t0
  have hev' : ∀ x, (T.simp t0).eval x = f x := fun x => by rw [T.eval_simp, hev]
  generalize T.simp t0 = t at hN hsz hev'
  by_cases hc : ∃ b, t = T.const b
  · obtain ⟨b, rfl⟩ := hc
    exact Or.inl ⟨b, fun x => (hev' x).symm⟩
  right
  obtain ⟨l, hG, hlen, hmem⟩ := exists_good t hN
  refine ⟨⟨l.map (gateOf l), ref l t⟩, ?_, by simp [Circuit.size, hlen]; omega, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    cases u with
    | leaf i => simp [gateOf]
    | const b => simp [gateOf]
    | not a => simp [gateOf]
    | bin o a b => cases o <;> simp [gateOf]
  · intro x
    rw [← hev' x]
    unfold Circuit.eval Circuit.wires
    simp only
    rw [wires_good x l hG l [] (by simp)]
    refine getD_ref x l l [] (by simp) hG.2.1 t ?_
    cases t with
    | leaf i => exact Or.inl ⟨i, rfl⟩
    | const b => exact absurd ⟨b, rfl⟩ hc
    | not a => exact Or.inr ((hmem _).mpr (T.self_mem_gates_not a))
    | bin o a b => exact Or.inr ((hmem _).mpr (T.self_mem_gates_bin o a b))
end Bk

namespace Bd
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open F2Elim F2Elim.T
open Classical

variable {ι : Type}

def orR (f : ℕ → T ι) : ℕ → T ι
  | 0 => f 0
  | n + 1 => bin false (orR f n) (f (n + 1))

theorem eval_orR (e : ι → Bool) (f : ℕ → T ι) (n : ℕ) :
    (orR f n).eval e = true ↔ ∃ i, i ≤ n ∧ (f i).eval e = true := by
  induction n with
  | zero => simp [orR]
  | succ n ih =>
    simp only [orR, T.eval, Bool.false_eq_true, ite_false, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n + 1, le_refl _, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hin : i ≤ n
      · exact Or.inl ⟨i, hin, h⟩
      · have : i = n + 1 := by omega
        subst this; exact Or.inr h

theorem g_bin (o : Bool) (a b : T ι) (X : Finset (T ι)) (ha : gates a ⊆ X) (hb : gates b ⊆ X) :
    gates (bin o a b) ⊆ insert (bin o a b) X := by
  simp only [gates]
  exact Finset.insert_subset_insert _ (Finset.union_subset ha hb)

theorem g_not (a : T ι) (X : Finset (T ι)) (ha : gates a ⊆ X) :
    gates (T.not a) ⊆ insert (T.not a) X := by
  simp only [gates]
  exact Finset.insert_subset_insert _ ha

theorem orR_fits (f : ℕ → T ι) (X : Finset (T ι)) :
    ∀ n : ℕ, (∀ i, i ≤ n → gates (f i) ⊆ X) →
      ∃ S : Finset (T ι), S.card ≤ n ∧ gates (orR f n) ⊆ X ∪ S := by
  intro n
  induction n with
  | zero => intro h; exact ⟨∅, by simp, by simpa [orR] using h 0 (le_refl _)⟩
  | succ n ih =>
    intro h
    obtain ⟨S, hS, hg⟩ := ih (fun i hi => h i (by omega))
    refine ⟨insert (orR f (n + 1)) S, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    have := g_bin false (orR f n) (f (n + 1)) (X ∪ S) hg
      ((h (n + 1) (le_refl _)).trans Finset.subset_union_left)
    intro g hgm
    have h' := this (by simpa [orR] using hgm)
    simp only [Finset.mem_insert, Finset.mem_union] at h' ⊢
    rcases h' with h' | h' | h'
    · exact Or.inr (Or.inl (by simpa [orR] using h'))
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

def lf (n m w : ℕ) : T (Fin (n + m)) := if h : w < n + m then leaf ⟨w, h⟩ else const false

def env (n m u v : ℕ) : Fin (n + m) → Bool := fun i => decide (i.val = u) || decide (i.val = n + v)

theorem gates_lf (n m w : ℕ) : gates (lf n m w) = ∅ := by
  unfold lf; split <;> simp [gates]

theorem eval_lf_x (n m w u v : ℕ) (hw : w < n) : (lf n m w).eval (env n m u v) = decide (w = u) := by
  have h1 : w < n + m := by omega
  have h2 : w ≠ n + v := by omega
  simp [lf, h1, T.eval, env, h2]

theorem eval_lf_y (n m w u v : ℕ) (hw : w < m) (hu : u < n) :
    (lf n m (n + w)).eval (env n m u v) = decide (w = v) := by
  have h1 : n + w < n + m := by omega
  have h2 : n + w ≠ u := by omega
  simp [lf, h1, T.eval, env, h2]

theorem env_oneEach {n m : ℕ} (u : Fin n) (v : Fin m) : List.ofFn (env n m u.val v.val) = oneEach u v := by
  unfold oneEach
  rw [← List.ofFn_fin_append]
  congr 1
  funext w
  refine Fin.addCases (fun i => ?_) (fun i => ?_) w
  · have h : ¬ (i.val = n + v.val) := by omega
    simp [env, Fin.append_left, Fin.ext_iff, h]
  · rw [Fin.append_right]
    show env n m u.val v.val (Fin.natAdd n i) = decide (i = v)
    rw [Bool.eq_iff_iff]
    simp only [env, Fin.val_natAdd, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    omega

def pr (n m i : ℕ) : T (Fin (n + m)) := bin true (lf n m i) (lf n m (n + i))

def diag (n m j : ℕ) : T (Fin (n + m)) := orR (pr n m) j

theorem gates_pr (n m i : ℕ) : gates (pr n m i) = {pr n m i} := by
  simp [pr, gates, gates_lf]

theorem eval_diag (n m j u v : ℕ) (hjn : j < n) (hjm : j < m) (hu : u < n) :
    (diag n m j).eval (env n m u v) = decide (u = v ∧ u ≤ j) := by
  rw [Bool.eq_iff_iff, diag, eval_orR]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [pr, T.eval, ite_true, eval_lf_x n m i u v (by omega), eval_lf_y n m i u v (by omega) hu,
      Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨u, h2, ?_⟩
    simp only [pr, T.eval, ite_true, eval_lf_x n m u u v (by omega), eval_lf_y n m u u v (by omega) hu,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨trivial, h1⟩

theorem diag_fits (n m j : ℕ) :
    ∃ S : Finset (T (Fin (n + m))), S.card ≤ 2 * j + 1 ∧ gates (diag n m j) ⊆ S := by
  obtain ⟨S, hS, hg⟩ := orR_fits (pr n m) ((Finset.range (j + 1)).image (pr n m)) j (by
    intro i hi
    rw [gates_pr, Finset.singleton_subset_iff]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  refine ⟨(Finset.range (j + 1)).image (pr n m) ∪ S, ?_, hg⟩
  have h1 := Finset.card_union_le ((Finset.range (j + 1)).image (pr n m)) S
  have h2 : ((Finset.range (j + 1)).image (pr n m)).card ≤ j + 1 := by
    refine Finset.card_image_le.trans ?_
    simp
  omega

theorem diag_size (n m j : ℕ) : (diag n m j).size ≤ 2 * j + 1 := by
  obtain ⟨S, hS, hg⟩ := diag_fits n m j
  exact (Finset.card_le_card hg).trans hS

theorem not_diag_size (n m j : ℕ) : (T.not (diag n m j)).size ≤ 2 * j + 2 := by
  obtain ⟨S, hS, hg⟩ := diag_fits n m j
  have h := g_not (diag n m j) S hg
  have h2 := Finset.card_insert_le (T.not (diag n m j)) S
  have h3 := Finset.card_le_card h
  unfold T.size
  omega

theorem wrap (n m s : ℕ) (A : Fin n → Fin m → Bool) (t : T (Fin (n + m))) (hs : t.size ≤ s)
    (hev : ∀ (u : Fin n) (v : Fin m), t.eval (env n m u.val v.val) = A u v)
    (hnc : ∃ u v u' v', A u v ≠ A u' v') :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ Represents A C := by
  rcases Bk.back (fun x => t.eval x) s ⟨t, hs, fun _ => rfl⟩ with ⟨c, hc⟩ | ⟨C, hF, hsz, hC⟩
  · exfalso
    obtain ⟨u, v, u', v', hne⟩ := hnc
    have a0 : t.eval (env n m u.val v.val) = c := hc _
    have a1 : t.eval (env n m u'.val v'.val) = c := hc _
    rw [hev] at a0 a1
    exact hne (a0.trans a1.symm)
  · refine ⟨C, hF, hsz, fun u v => ?_⟩
    rw [← env_oneEach, hC, hev u v]

def NoNot {ι : Type} : T ι → Prop
  | leaf _ => True
  | const _ => True
  | T.not _ => False
  | bin _ a b => NoNot a ∧ NoNot b

theorem noNot_mkBin {ι : Type} (o : Bool) (a b : T ι) (ha : NoNot a) (hb : NoNot b) : NoNot (mkBin o a b) := by
  unfold mkBin
  split_ifs
  · trivial
  · exact hb
  · exact ha
  · exact ha
  · exact ⟨ha, hb⟩

theorem noNot_simp {ι : Type} (t : T ι) (h : NoNot t) : NoNot (T.simp t) := by
  induction t with
  | leaf i => trivial
  | const b => trivial
  | not a _ => exact absurd h (by simp [NoNot])
  | bin o a b iha ihb => exact noNot_mkBin o _ _ (iha h.1) (ihb h.2)

theorem noNot_gates {ι : Type} (t : T ι) (h : NoNot t) : ∀ g ∈ gates t, ∃ o a b, g = bin o a b := by
  induction t with
  | leaf i => intro g hg; simp [gates] at hg
  | const b => intro g hg; simp [gates] at hg
  | not a _ => exact absurd h (by simp [NoNot])
  | bin o a b iha ihb =>
    intro g hg
    simp only [gates, Finset.mem_insert, Finset.mem_union] at hg
    rcases hg with rfl | hg | hg
    · exact ⟨o, a, b, rfl⟩
    · exact iha h.1 g hg
    · exact ihb h.2 g hg

theorem backMono {m : ℕ} (t0 : T (Fin m)) (h0 : NoNot t0) :
    (∃ c : Bool, ∀ x, t0.eval x = c) ∨
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ t0.size ∧ ∀ x : Fin m → Bool, C.eval (List.ofFn x) = t0.eval x := by
  have hN := T.norm_simp t0
  have hsz := T.size_simp t0
  have hnn := noNot_simp t0 h0
  have hev' : ∀ x, (T.simp t0).eval x = t0.eval x := fun x => by rw [T.eval_simp]
  generalize T.simp t0 = t at hN hsz hev' hnn
  by_cases hc : ∃ b, t = T.const b
  · obtain ⟨b, rfl⟩ := hc
    exact Or.inl ⟨b, fun x => (hev' x).symm⟩
  right
  obtain ⟨l, hG, hlen, hmem⟩ := Bk.exists_good t hN
  refine ⟨⟨l.map (Bk.gateOf l), Bk.ref l t⟩, ?_, by simp [Circuit.size, hlen]; omega, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
    obtain ⟨o, a, b, rfl⟩ := noNot_gates t hnn u ((hmem u).mp hu)
    cases o <;> simp [Bk.gateOf]
  · intro x
    rw [← hev' x]
    unfold Circuit.eval Circuit.wires
    simp only
    rw [Bk.wires_good x l hG l [] (by simp)]
    refine Bk.getD_ref x l l [] (by simp) hG.2.1 t ?_
    cases t with
    | leaf i => exact Or.inl ⟨i, rfl⟩
    | const b => exact absurd ⟨b, rfl⟩ hc
    | not a => exact Or.inr ((hmem _).mpr (T.self_mem_gates_not a))
    | bin o a b => exact Or.inr ((hmem _).mpr (T.self_mem_gates_bin o a b))

theorem noNot_lf (n m w : ℕ) : NoNot (lf n m w) := by
  unfold lf; split <;> trivial

theorem noNot_diag (n m : ℕ) : ∀ j, NoNot (diag n m j) := by
  intro j
  induction j with
  | zero => exact ⟨noNot_lf n m _, noNot_lf n m _⟩
  | succ j ih => exact ⟨ih, noNot_lf n m _, noNot_lf n m _⟩

theorem mono_fanInTwo (C : Circuit) (h : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨h1, h2⟩ := h g hg
  refine ⟨?_, h2⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
end Bd

namespace Bd
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open F2Elim F2Elim.T
open Classical

theorem diag_upper_mono (j n m : ℕ) (hj : 2 ≤ j) (hn : j ≤ n) (hm : j ≤ m) :
    RepSizeAtMost (fun (u : Fin n) (v : Fin m) => !(!(decide (u.val = v.val) && decide (u.val < j))))
      (2 * j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hev : ∀ (u : Fin n) (v : Fin m), (diag n m i).eval (env n m u.val v.val) =
      !(!(decide (u.val = v.val) && decide (u.val < i + 1))) := by
    intro u v
    rw [eval_diag n m i u.val v.val (by omega) (by omega) u.isLt, Bool.eq_iff_iff]
    simp only [Bool.not_not, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  rcases backMono (diag n m i) (noNot_diag n m i) with ⟨c, hc⟩ | ⟨C, hM, hsz, hC⟩
  · exfalso
    have a0 := hc (env n m (⟨0, by omega⟩ : Fin n).val (⟨0, by omega⟩ : Fin m).val)
    have a1 := hc (env n m (⟨0, by omega⟩ : Fin n).val (⟨1, by omega⟩ : Fin m).val)
    rw [hev] at a0 a1
    rw [← a1] at a0
    simp at a0
  · refine ⟨C, hM, hsz.trans ((diag_size n m i).trans (by omega)), fun u v => ?_⟩
    rw [← env_oneEach, hC, hev u v]

theorem holes_upper (j n m : ℕ) (hj : 2 ≤ j) (hn : j ≤ n) (hm : j ≤ m) :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 2 * j ∧
      Represents (fun (u : Fin n) (v : Fin m) => !(decide (u.val = v.val) && decide (u.val < j))) C := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine wrap n m (2 * (i + 1)) _ (T.not (diag n m i)) ((not_diag_size n m i).trans (by omega)) ?_ ?_
  · intro u v
    simp only [T.eval, eval_diag n m i u.val v.val (by omega) (by omega) u.isLt]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_false_iff, not_and]
    constructor
    · intro h
      by_cases h1 : u.val = v.val
      · right; have := h h1; omega
      · left; exact h1
    · rintro (h | h) h1
      · exact absurd h1 h
      · omega
  · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

theorem diag_upper (j n m : ℕ) (hj : 2 ≤ j) (hn : j ≤ n) (hm : j ≤ m) :
    ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 2 * j - 1 ∧
      Represents (fun (u : Fin n) (v : Fin m) => !(!(decide (u.val = v.val) && decide (u.val < j)))) C := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine wrap n m (2 * (i + 1) - 1) _ (diag n m i) ((diag_size n m i).trans (by omega)) ?_ ?_
  · intro u v
    rw [eval_diag n m i u.val v.val (by omega) (by omega) u.isLt, Bool.eq_iff_iff]
    simp only [Bool.not_not, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

theorem holes_lower (j n m : ℕ) (hj : 3 ≤ j) (hn : j ≤ n) (hm : j ≤ m) (C : Circuit) (hF : FanInTwo C)
    (hR : Represents (fun (u : Fin n) (v : Fin m) => !(decide (u.val = v.val) && decide (u.val < j))) C) :
    2 * j ≤ C.size := by
  obtain ⟨C', hF', hsz, hR'⟩ := PEqualNP.Outside.L_meta_115674.P23955.final n m j j _ (Fin.castLE hn) (Fin.castLE hm) C
    (Fin.castLE_injective hn) (Fin.castLE_injective hm) hF hR
  have hEq : (fun (u v : Fin j) => !(decide ((Fin.castLE hn u).val = (Fin.castLE hm v).val) &&
      decide ((Fin.castLE hn u).val < j))) = (fun u v : Fin j => decide (u ≠ v)) := by
    funext u v
    rw [Bool.eq_iff_iff]
    simp [Fin.ext_iff]
  rw [hEq] at hR'
  exact (PEqualNP.Outside.L_meta_115674.P17187.final j hj C' hF' hR').trans hsz



end Bd

end PEqualNP.Outside.L_meta_115674


theorem PEqualNP.Outside.L_meta_115674 : ∀ n m j : ℕ, 3 ≤ j → j ≤ n → j ≤ m →
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2 * j ∧
    PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => !(decide (u.val = v.val) && decide (u.val < j))) C) ∧
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2 * j - 1 ∧
    PEqualNP.Represents.Represents (fun (u : Fin n) (v : Fin m) => !(decide (u.val = v.val) && decide (u.val < j))) C) := by
  intro n m j hj hn hm
  refine ⟨PEqualNP.Outside.L_meta_115674.Bd.holes_upper j n m (by omega) hn hm, ?_⟩
  rintro ⟨C, hF, hs, hR⟩
  have h := PEqualNP.Outside.L_meta_115674.Bd.holes_lower j n m hj hn hm C hF hR
  omega
