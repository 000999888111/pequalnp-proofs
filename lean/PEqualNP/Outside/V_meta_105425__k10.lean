import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105425__k10_aux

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

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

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

theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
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

theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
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

theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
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

theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def eraseN : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, a => bif Nat.beq x a then xs else x :: eraseN xs a

theorem eraseN_eq : ∀ (l : List Nat) (a : Nat), eraseN l a = l.erase a
  | [], _ => rfl
  | x :: xs, a => by
      rw [eraseN, List.erase_cons, eraseN_eq xs a]
      by_cases h : x = a
      · subst h; simp
      · have h1 : Nat.beq x a = false := by
          cases hb : Nat.beq x a
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h
        simp [h1, h]

def nextF (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := eraseN ws a
    (Nat.ble 1 slack &&
      ((f (tagU ws a false false) (a :: ra) || (Nat.ble 2 slack && f (tagU ws a false true) (a :: a :: ra))) ||
       (let w := Nat.xor a m
        f (tagU ws a true false) (w :: ra) || (Nat.ble 2 slack && f (tagU ws a true true) (w :: a :: ra))))) ||
    ra.any fun b =>
      Nat.ble a b && (let r := eraseN ra b
        (let w := Nat.lor a b
         f (tagB ws a b false false false) (w :: r) || (Nat.ble 1 slack && (f (tagB ws a b false true false) (w :: a :: r) || f (tagB ws a b false false true) (w :: b :: r))) ||
           (Nat.ble 2 slack && f (tagB ws a b false true true) (w :: a :: b :: r))) ||
        (let w := Nat.land a b
         f (tagB ws a b true false false) (w :: r) || (Nat.ble 1 slack && (f (tagB ws a b true true false) (w :: a :: r) || f (tagB ws a b true false true) (w :: b :: r))) ||
           (Nat.ble 2 slack && f (tagB ws a b true true true) (w :: a :: b :: r))))

theorem ble_eq_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
    simp [this]
  · simp [Nat.le_of_ble_eq_true h]

theorem nextF_eq (m slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) :
    nextF m slack ws f = next m slack ws f := by
  simp only [nextF, next, eraseN_eq, ble_eq_dec, List.any_cons, List.any_nil, Bool.or_false,
    Bool.false_eq_true, ite_false, ite_true, ge_iff_le]
  rfl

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

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl

def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

inductive BT where
  | lf : BT
  | nd : BT → ℕ → List ℕ → List (ℕ × ℕ) → BT → BT

def keyL (x : List ℕ) : ℕ := x.foldl (fun a e => Nat.lor (Nat.shiftLeft a 64) e) 1

def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false

theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]

def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)

def BT.memK : BT → ℕ → List ℕ → Bool
  | .lf, _, _ => false
  | .nd l c k _ r, e, x => (Nat.beq e c && leqL x k) || (if Nat.blt e c then l.memK e x else r.memK e x)

def BT.mem (T : BT) (x : List ℕ) : Bool := T.memK (keyL x) x

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l _ k _ r => l.toList ++ k :: r.toList

theorem BT.memK_toList : ∀ (T : BT) (e : ℕ) (x : List ℕ), T.memK e x = true → x ∈ T.toList
  | .lf, _, x, h => by simp [BT.memK] at h
  | .nd l c k _ r, e, x, hm => by
      simp only [BT.memK, Bool.or_eq_true, Bool.and_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he.2))
      · split at hm
        · exact Or.inl (BT.memK_toList l e x hm)
        · exact Or.inr (Or.inr (BT.memK_toList r e x hm))

theorem BT.mem_toList (T : BT) (x : List ℕ) (h : T.mem x = true) : x ∈ T.toList :=
  BT.memK_toList T _ x h

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩

def BT.allB (p : List ℕ → List (ℕ × ℕ) → Bool) : BT → Bool
  | .lf => true
  | .nd l _ k h r => l.allB p && p k h && r.allB p

theorem BT.allB_memK (p : List ℕ → List (ℕ × ℕ) → Bool) : ∀ (T : BT) (e : ℕ) (x : List ℕ),
    T.allB p = true → T.memK e x = true → ∃ h, p x h = true
  | .lf, _, _, _, hm => by simp [BT.memK] at hm
  | .nd l c k h r, e, x, ha, hm => by
      simp only [BT.allB, Bool.and_eq_true] at ha
      simp only [BT.memK, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with he | hm
      · exact ⟨h, by rw [leqL_eq x k he.2]; exact ha.1.2⟩
      · split at hm
        · exact BT.allB_memK p l e x ha.1.1 hm
        · exact BT.allB_memK p r e x ha.2 hm

theorem allB_nd {p : List ℕ → List (ℕ × ℕ) → Bool} {l r : BT} {c : ℕ} {k : List ℕ} {h : List (ℕ × ℕ)}
    (hl : l.allB p = true) (hk : p k h = true) (hr : r.allB p = true) : (BT.nd l c k h r).allB p = true := by
  simp only [BT.allB, hl, hk, hr, Bool.and_self]

theorem cover_allB {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (hT : T.allB p = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true :=
  fun x hx => BT.allB_memK p T _ x hT hx

def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)

def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]

theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he

theorem blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by simpa [Nat.blt_eq] using h

def spr (n v : ℕ) : List ℕ → ℕ
  | [] => 0
  | g :: gs => (v + spr n v gs * 2 ^ n) * 2 ^ g

def sbit (n : ℕ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | g :: gs, p => if p < g then none else if p - g < n then some (p - g) else sbit n gs (p - g - n)

theorem spr_mul (n v : ℕ) : ∀ gs : List ℕ, spr n v gs = v * spr n 1 gs
  | [] => by simp [spr]
  | g :: gs => by
      simp only [spr, spr_mul n v gs]
      rw [← Nat.mul_assoc v, Nat.mul_add, Nat.mul_one, Nat.mul_assoc v]

theorem testBit_lt_false {v n q : ℕ} (hv : v < 2 ^ n) (hq : n ≤ q) : v.testBit q = false :=
  Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hq))

theorem spr_bit {n v : ℕ} (hv : v < 2 ^ n) : ∀ (gs : List ℕ) (p : ℕ),
    (spr n v gs).testBit p = (match sbit n gs p with | some i => v.testBit i | none => false)
  | [], p => by simp [spr, sbit]
  | g :: gs, p => by
      have e1 : (v + spr n v gs * 2 ^ n) * 2 ^ g = (spr n v gs <<< n ||| v) <<< g := by
        rw [Nat.shiftLeft_eq _ g, ← Nat.shiftLeft_add_eq_or_of_lt hv, Nat.shiftLeft_eq, Nat.add_comm]
      simp only [spr, sbit, e1, Nat.testBit_shiftLeft, Nat.testBit_or]
      by_cases h1 : p < g
      · simp [h1]
      · by_cases h2 : p - g < n
        · have : ¬ (p - g ≥ n) := by omega
          simp [h1, h2, this]; intro _; omega
        · have h3 : p - g ≥ n := by omega
          rw [spr_bit hv gs (p - g - n)]
          simp [h1, h2, h3, testBit_lt_false hv h3]; intro _; omega

def xw (A B M w : ℕ) : ℕ := Nat.xor (Nat.mul (Nat.land w M) A) (Nat.mul (Nat.land w M) B)

def accP (A B M : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (xw A B M w) (accP A B M t)

theorem accP_of (A B M p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → (xw A B M w).testBit p = true →
    (accP A B M ws).testBit p = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hx => by
      have e : accP A B M (u :: t) = xw A B M u ||| accP A B M t := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; exact hx
      · right; exact accP_of A B M p t w hw' hx

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  match pD with
  | (A, B) :: (R, M) :: _ :: _ => Nat.beq (Nat.land R (accP A B M ws)) R
  | _ => true

def pairOK (n y : ℕ) : Option ℕ → Option ℕ → Bool
  | some i, some j => Nat.blt i n && Nat.blt j n && (y.testBit i != y.testBit j)
  | _, _ => false

def prsD (m y : ℕ) (pD : List (ℕ × ℕ)) : Bool :=
  match pD with
  | (A, B) :: (R, M) :: (n, K) :: G =>
    Nat.beq M m && Nat.beq m (2 ^ n - 1) && Nat.beq A (spr n 1 (G.map Prod.fst)) &&
      Nat.beq B (spr n 1 (G.map Prod.snd)) && Nat.blt R (2 ^ K) &&
      (List.range K).all (fun p => !R.testBit p || pairOK n y (sbit n (G.map Prod.fst) p) (sbit n (G.map Prod.snd) p))
  | _ => true

theorem dist_sound {m y : ℕ} {pD : List (ℕ × ℕ)} (hp : prsD m y pD = true) {ws : List ℕ}
    (hrb : ∀ i j, m.testBit i = m.testBit j → (∀ w ∈ ws, w.testBit i = w.testBit j) →
      y.testBit i = y.testBit j) : distOK pD ws = true := by
  match pD, hp with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | (A, B) :: (R, M) :: (n, K) :: G, hp =>
    simp only [prsD, Bool.and_eq_true, List.all_eq_true] at hp
    obtain ⟨⟨⟨⟨⟨hM, hm⟩, hA⟩, hB⟩, hRK⟩, hall⟩ := hp
    have hM' : M = m := Nat.eq_of_beq_eq_true hM
    have hm' : m = 2 ^ n - 1 := Nat.eq_of_beq_eq_true hm
    have hA' : A = spr n 1 (G.map Prod.fst) := Nat.eq_of_beq_eq_true hA
    have hB' : B = spr n 1 (G.map Prod.snd) := Nat.eq_of_beq_eq_true hB
    have hRK' : R < 2 ^ K := blt_lt hRK
    show Nat.beq (Nat.land R (accP A B M ws)) R = true
    apply land_of
    intro p hpR
    have hpK : p < K := by
      by_contra hc
      rw [testBit_lt_false hRK' (by omega)] at hpR
      exact absurd hpR (by decide)
    have hq := hall p (List.mem_range.2 hpK)
    rw [hpR] at hq
    simp only [Bool.not_true, Bool.false_or] at hq
    revert hq
    cases hsa : sbit n (G.map Prod.fst) p with
    | none => simp [pairOK]
    | some i =>
      cases hsb : sbit n (G.map Prod.snd) p with
      | none => simp [pairOK]
      | some j =>
        intro hq
        simp only [pairOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
        obtain ⟨⟨hi, hj⟩, hy⟩ := hq
        have hi' : i < n := blt_lt hi
        have hj' : j < n := blt_lt hj
        have hmi : m.testBit i = true := by rw [hm', Nat.testBit_two_pow_sub_one]; simp [hi']
        have hmj : m.testBit j = true := by rw [hm', Nat.testBit_two_pow_sub_one]; simp [hj']
        by_contra hc
        apply hy
        apply hrb i j (by rw [hmi, hmj])
        intro w hw
        by_contra hne
        apply hc
        apply accP_of A B M p ws w hw
        have hv : w &&& M < 2 ^ n := by
          rw [hM', hm']; exact Nat.and_lt_two_pow w (by have := Nat.two_pow_pos n; omega)
        have e1 : (w &&& M) * A = spr n (w &&& M) (G.map Prod.fst) := by rw [hA', spr_mul n (w &&& M)]
        have e2 : (w &&& M) * B = spr n (w &&& M) (G.map Prod.snd) := by rw [hB', spr_mul n (w &&& M)]
        have bi : (w &&& M).testBit i = w.testBit i := by rw [Nat.testBit_and, hM', hmi, Bool.and_true]
        have bj : (w &&& M).testBit j = w.testBit j := by rw [Nat.testBit_and, hM', hmj, Bool.and_true]
        show (Nat.xor (Nat.mul (Nat.land w M) A) (Nat.mul (Nat.land w M) B)).testBit p = true
        have x1 : Nat.mul (Nat.land w M) A = (w &&& M) * A := rfl
        have x2 : Nat.mul (Nat.land w M) B = (w &&& M) * B := rfl
        have x3 : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
        rw [x3, x1, x2, Nat.testBit_xor, e1, e2, spr_bit hv, spr_bit hv, hsa, hsb]
        simp only [bi, bj]
        cases h1 : w.testBit i <;> cases h2 : w.testBit j <;> simp_all

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)

def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  prsD m y pD &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · exact dist_sound hp.1 (fun i j hm hw => run_bits h i j hm hw)
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen

def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl

def accN (y q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then Nat.lor (Nat.xor y (Nat.land y w)) (accN y q t) else accN y q t

def badM (y q : ℕ) (ws : List ℕ) : ℕ := Nat.xor y (Nat.land y (accM q ws))

def pbM (y : ℕ) (ws : List ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | qp :: t => Nat.lor (badM y qp.1 ws) (pbM y ws t)

def mono1OK (m y : ℕ) (pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  ws.length != t || !(Nat.beq (Nat.land y m) y && pM.all (fun qp => Nat.testBit m qp.1)) ||
  pM.all fun qp => Nat.beq (badM y qp.1 ws) 0 ||
    Nat.beq (Nat.land (pbM y ws pM) (accN y qp.1 ws)) (pbM y ws pM)

def Bad (ws : List ℕ) (q p : ℕ) : Prop := ∀ w ∈ ws, w.testBit p = true → w.testBit q = true

theorem tight_nobad {m y s : ℕ} {ws : List ℕ} (h : NatRun m y s ws) (hl : ws.length = s + 1)
    {q p : ℕ} (hq : y.testBit q = false) (hp : y.testBit p = true) (hb : Bad ws q p) : False := by
  have := bits_le h hl p q (fun a ha => by
    cases h1 : a.testBit p
    · exact Bool.false_le _
    · rw [hb a ha h1])
  rw [hp, hq] at this
  exact absurd this (by decide)

theorem bad_succ {a b c q p : ℕ} {r : List ℕ} {conj ka kb : Bool}
    (hc : c = if conj then a &&& b else a ||| b) (hb : Bad (a :: b :: r) q p) :
    Bad (c :: kept ka a (kept kb b r)) q p := by
  intro w hw hwp
  have ha := hb a (by simp)
  have hb' := hb b (by simp)
  rcases List.mem_cons.1 hw with rfl | hw
  · subst hc
    cases conj <;> simp only [Bool.false_eq_true, ite_false, ite_true, ↓reduceIte, Nat.testBit_and,
      Nat.testBit_or, Bool.or_eq_true, Bool.and_eq_true] at hwp ⊢
    · rcases hwp with h1 | h1
      · exact Or.inl (ha h1)
      · exact Or.inr (hb' h1)
    · exact ⟨ha hwp.1, hb' hwp.2⟩
  · rcases (mem_kept _ _ _ _).1 hw with ⟨_, rfl⟩ | hw
    · exact ha hwp
    rcases (mem_kept _ _ _ _).1 hw with ⟨_, rfl⟩ | hw
    · exact hb' hwp
    · exact hb w (by simp [hw]) hwp

theorem slack1 {m y : ℕ} {qs : List ℕ} (hm : ∀ i, y.testBit i = true → m.testBit i = true)
    (hmq : ∀ q ∈ qs, m.testBit q = true) (hyq : ∀ q ∈ qs, y.testBit q = false) {s : ℕ}
    {ws : List ℕ} (h : NatRun m y s ws) (hl : ws.length = s) {q p q' p' : ℕ} (hq : q ∈ qs)
    (hp : y.testBit p = true) (hb : Bad ws q p) (hq' : q' ∈ qs) (hp' : y.testBit p' = true)
    (hb' : Bad ws q' p') : ∃ w ∈ ws, w.testBit q' = true ∧ w.testBit p = false := by
  induction h using Run.fold with
  | done => simp at hl
  | perm hpm _ ih =>
    obtain ⟨w, hw, h1⟩ := ih (hpm.length_eq.trans hl) (fun w hw => hb w (hpm.mem_iff.1 hw))
      (fun w hw => hb' w (hpm.mem_iff.1 hw))
    exact ⟨w, hpm.mem_iff.1 hw, h1⟩
  | @one s a r neg save h ih =>
    have hh := run_len h
    cases save
    · simp only [kept, Bool.false_eq_true, ite_false, ↓reduceIte] at h hh
      simp only [List.length_cons] at hl hh
      have ht : ((if neg = true then a ^^^ m else a) :: r).length = s + 1 := by simp; omega
      cases neg
      · simp only [Bool.false_eq_true, ite_false, ↓reduceIte] at h ht
        exact (tight_nobad h ht (hyq q hq) hp hb).elim
      · simp only [ite_true, ↓reduceIte] at h ht
        have key : ∀ q0 p0, q0 ∈ qs → y.testBit p0 = true → Bad (a :: r) q0 p0 →
            a.testBit q0 = true ∧ a.testBit p0 = false := by
          intro q0 p0 hq0 hp0 hb0
          by_contra hne
          apply tight_nobad h ht (hyq q0 hq0) hp0
          intro w hw hwp
          rcases List.mem_cons.1 hw with rfl | hw
          · rw [Nat.testBit_xor, hm p0 hp0] at hwp
            rw [Nat.testBit_xor, hmq q0 hq0]
            cases h1 : a.testBit q0 <;> cases h2 : a.testBit p0 <;> simp_all
          · exact hb0 w (by simp [hw]) hwp
        exact ⟨a, by simp, (key q' p' hq' hp' hb').1, (key q p hq hp hb).2⟩
    · simp [kept] at hh hl; omega
  | @two s a b r conj ka kb h ih =>
    have hh := run_len h
    have hbs := bad_succ (ka := ka) (kb := kb) (conj := conj) rfl hb
    have hbs' := bad_succ (ka := ka) (kb := kb) (conj := conj) rfl hb'
    cases ka <;> cases kb
    · simp only [kept, Bool.false_eq_true, ite_false, ↓reduceIte] at h hh hbs hbs' ih
      simp only [List.length_cons] at hl hh
      obtain ⟨w, hw, h1, h2⟩ := ih (by simp; omega) hbs hbs'
      rcases List.mem_cons.1 hw with rfl | hw
      · cases conj <;> simp only [Bool.false_eq_true, ite_false, ite_true, ↓reduceIte,
          Nat.testBit_and, Nat.testBit_or, Bool.or_eq_true, Bool.and_eq_true,
          Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h1 h2
        · rcases h1 with h1 | h1
          · exact ⟨a, by simp, h1, h2.1⟩
          · exact ⟨b, by simp, h1, h2.2⟩
        · rcases h2 with h2 | h2
          · exact ⟨a, by simp, h1.1, h2⟩
          · exact ⟨b, by simp, h1.2, h2⟩
      · exact ⟨w, by simp [hw], h1, h2⟩
    · simp only [kept, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte] at h hh hbs
      simp only [List.length_cons] at hl hh
      exact (tight_nobad h (by simp; omega) (hyq q hq) hp hbs).elim
    · simp only [kept, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte] at h hh hbs
      simp only [List.length_cons] at hl hh
      exact (tight_nobad h (by simp; omega) (hyq q hq) hp hbs).elim
    · simp [kept] at hh hl; omega

theorem accN_of (y q i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit q = true →
    y.testBit i = true → w.testBit i = false → (accN y q ws).testBit i = true
  | [], w, hw, _, _, _ => by simp at hw
  | u :: t, w, hw, hq, hy, hi => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accN y q (w :: t) = (y ^^^ (y &&& w)) ||| accN y q t := by simp [accN, hq]
        rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hy, hi]; rfl
      · have ih := accN_of y q i t w hw' hq hy hi
        cases hu : Nat.testBit u q
        · have e : accN y q (u :: t) = accN y q t := by simp [accN, hu]
          rw [e, ih]
        · have e : accN y q (u :: t) = (y ^^^ (y &&& u)) ||| accN y q t := by simp [accN, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]

theorem bad_of_badM {y q i : ℕ} {ws : List ℕ} (h : (badM y q ws).testBit i = true) :
    y.testBit i = true ∧ Bad ws q i := by
  have e : badM y q ws = y ^^^ (y &&& accM q ws) := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_and] at h
  cases hy : y.testBit i <;> simp only [hy] at h
  · simp at h
  refine ⟨rfl, fun w hw hwi => ?_⟩
  by_contra hq
  simp only [Bool.not_eq_true] at hq
  have := accM_of q i ws w hw hwi hq
  simp [this] at h

theorem pbM_of {y i : ℕ} {ws : List ℕ} : ∀ (pM : List (ℕ × ℕ)), (pbM y ws pM).testBit i = true →
    ∃ qp ∈ pM, (badM y qp.1 ws).testBit i = true
  | [], h => by simp [pbM] at h
  | qp :: t, h => by
      have e : pbM y ws (qp :: t) = badM y qp.1 ws ||| pbM y ws t := rfl
      rw [e, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨qp, by simp, h⟩
      · obtain ⟨x, hx, h2⟩ := pbM_of t h
        exact ⟨x, by simp [hx], h2⟩

theorem mono1OK_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : mono1OK m y pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hyq : ∀ q ∈ pM.map Prod.fst, y.testBit q = false := by
    intro q hq
    obtain ⟨qp, hqp, rfl⟩ := List.mem_map.1 hq
    have := hp.2 qp hqp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2
  unfold mono1OK
  rw [Bool.or_eq_true, Bool.or_eq_true]
  by_cases hl : ws.length = t
  swap
  · left; left; simpa using hl
  cases hgb : (Nat.beq (Nat.land y m) y && pM.all (fun qp => Nat.testBit m qp.1))
  · left; right; rfl
  have hg := hgb
  simp only [Bool.and_eq_true, List.all_eq_true] at hg
  have hm : ∀ i, y.testBit i = true → m.testBit i = true := fun i hi => land_sub hg.1 hi
  have hmq : ∀ q ∈ pM.map Prod.fst, m.testBit q = true := by
    intro q hq
    obtain ⟨qp, hqp, rfl⟩ := List.mem_map.1 hq
    exact hg.2 qp hqp
  have hall : (pM.all fun qp => Nat.beq (badM y qp.1 ws) 0 ||
      Nat.beq (Nat.land (pbM y ws pM) (accN y qp.1 ws)) (pbM y ws pM)) = true := by
    rw [List.all_eq_true]
    intro qp hqp
    have hqm : qp.1 ∈ pM.map Prod.fst := List.mem_map.2 ⟨qp, hqp, rfl⟩
    by_cases hz : badM y qp.1 ws = 0
    · simp [hz]
    have hex : ∃ p', (badM y qp.1 ws).testBit p' = true := by
      by_contra hne
      push Not at hne
      exact hz (Nat.eq_of_testBit_eq (fun i => by simpa using hne i))
    obtain ⟨p', hp'⟩ := hex
    obtain ⟨hyp', hb'⟩ := bad_of_badM hp'
    rw [Bool.or_eq_true]; right
    apply land_of
    intro i hi
    obtain ⟨qp0, hqp0, hbi⟩ := pbM_of pM hi
    obtain ⟨hyi, hbi'⟩ := bad_of_badM hbi
    obtain ⟨w, hw, h1, h2⟩ := slack1 hm hmq hyq h hl (List.mem_map.2 ⟨qp0, hqp0, rfl⟩) hyi hbi'
      hqm hyp' hb'
    exact accN_of y qp.1 i ws w hw h1 hyi h2
  right; exact hall

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(nextF m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && mono1OK m y pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => via y pD pM t ys && mono1OK m y pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, mono1OK_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [nextF_eq, hn] at hs; cases hs

def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := via_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem

theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr

noncomputable def L_ : List ℕ := [23,29,30,31,47,49,50,57,60,63,70,71,77,78,79,85,89,91,92,93,100,102,114,123]
noncomputable def M_ : ℕ := 16777215
noncomputable def Y_ : ℕ := 16313228
noncomputable def XS_ : List ℕ := [9165499,14839389,3997471,9401246,13599727,15729648,16776192]
noncomputable def PD_ : List (ℕ × ℕ) := [(0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000,0x2000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000),(0x100000000000300000000000300000000000300000000001300000000003200000000007000000000007400000000007d00000000006f00000000044b0000000004020000000014910000000015b60000000017f9000000001367000000011a5b000000030822000000072cd000000007653400000007f6fd00000006d16f000000049e4a000000,0xffffff),(0x18,0x450),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17),(0x18,0x17)]
noncomputable def PM_ : List (ℕ × ℕ) := [(0,16313228),(1,16313228),(4,16313228),(5,16313228),(6,16313228),(10,16313228),(12,16313228),(16,16313228),(17,16313228),(18,16313228)]

noncomputable def G_ : List (List ℕ) := []

noncomputable def D_ : ℕ := 0xfffffffffffefffffdfffffbfffff0ffffefffffe0ffffdfffffbfffff9fffff9effff90ffff8effff80ffff5fffff1fffff1effff10ffff0fffff00fffefffffebbfffeb0fffeabfffea0fffe9afffe5dfffe50fffe4dfffe1dfffe1cfffe1bfffe19fffe10fffe0cfffda2fffda0fffd44fffd04fffd00fffce0fffca0fffc80fffc61fffc20fffc10fffc0ffffc04fffc00fffbfffffb9efff800fff3fffff39effefffffefefffec00ffdbffffb5e6ffafefffa7efff8fefff87efff83ffff83f0ff83efff8000ff7fffff77deff73feff73f0ff73deff739eff7000ff03fefefffffeff5ffeff1ffefe5dfefc00fd93f2fcfffffcfffefcfffdfcfff0fcffeffcffdffcffbffcff9ffcff9efcff5ffcff1ffcfe5dfcfc00fcfbfffceffffc93f2fc9102fc83fffc83f0fc830ffc73fefc73f0fc731efbfffffbfc00fbfbfffbf800fbdefbfbdbfffbdbfbfbdbfafbdbf9fbdbf0fbdbebfbdbbbfbdb9afbdb1bfbdafbfbdabbfbda59fbd800fbcbfbfb83fbfb53fafadbfbfadb5bfad800f8fffff8fbfff8dbfbf8dbf9f8dbf0f8da5bf8da1bf8d800f883fbf853faf76ffdf725e4f66f5df427f4f3eefdf38ce1f37cf0f36ffdf303f0f2effdf2ee7df2ee5df27e5df26ffdf26ffcf26ff0f26fedf26fddf26f9cf26f5df26f1df26efdf26e7df26e5df26c00f26bfdf263fcf24bf9f203fdf103f0f08ff1f08bf1f083f1f083f0f07ff0f06ffdf06e1df06bfdf063fcf04bf9f04a19f043f8f003fff003fdf003f4f003f1f003f0f003e0f003d0f003b0f00390f00380f00350f00310f002b0f00250f00210f001e0f001a0f00000efffffeffe5fefefffefefefefee5defec00efa7efef8fefef83ffef83efef7fdfef7f9eef7e5def7c00ef73deef739eef6fdfeeef5feeec00ee7f5fecefffecefefebfeffebfebbebfe5debfc00ebfaffebeeffebee5debdbfbebdaffebdafbebdabbebda50ebd800ebcbfbeb7edfeafe5feafc00e8feffe8da5be36efde36edde36e5de2ee7de2ee5de26fffe26ffde26fdde26f5de26efde26edde26e7de26e5de26e5ce26e50e26e4de26e1de26e1ce26e19e26e0de26e0ce26c0de26c00e26a5de2625ce24a59e2025de06ffde06e5de06e1de04a59e04a19e003f0e003d0e002f0e00250e00000df93efdf91e2df83efcfffefcffcefcffbffcffb9ecff3ffcff3efcff39ecff000cfefefcfe3ffcfe3efcfdbffcfdbefcfdabbcfd800cfd3ffcfcbffcfcbefcfa7efcfa3efcf8fefcf8befcf83ffcf83efcf83eecf83edcf83e0cf83cfcf83afcf838fcf838ecf830fcf82abcf824dcf820dcf820bcf8209cf8000cf73fecf73dfcf73decf739ecf03eecf03cfce83efce834fce830fce824dcc83efcbfaffcbdbffcbdbfbcbdbe0cbdaffcbdafbcbdabbcbda4dcbd8e0cbd800cb83efcb83ebcb82efcada5fcad800ca824fc8dbfbc303ffc300e0c30000c26e4dc26c4dc26a5dc2625dc24a5dc203edc2024dc20040c20000c003f0c003e0c00240c000e0c00000bfffbfbfff9fbfff9ebfff1fbffebbbffc00bf7f9ebf739ebeff1fbcffbfbcff9fbcff1fbbfebbbbdbbbbbdb9bbbdb10bbdabbbbd800b26fbdb26f9db003b0b00390af7f9faf739eabfebfabdabba26e1da26e1ca06f9da06ebda06e1d9ff3be9ff39e9fdbbb9f739e9bdbbb9bdabb8fff9f8ffebf8ffbbf8ffb9f8ffb9e8ffabb8ff8008ff3bf8ff39f8ff39e8fdbbf8f83af8f83ae8f838f8f838e8f7b9f8f7b9e8f73ff8f73de8f73be8f739e8f739c8f73908f738e8f731e8f729e8f729a8f721c8f708e8f70008f639e8f638e8f539e8f238e8f039e8f038e8f00008e830f8e739e8e731e8cfbbf8cfb9e8c83af8c838f8c739e8bfbbf8bfb9c8bfabf8bfabb8bfa9e8bfa1c8bf8008bdbff8bdbfb8bdbbf8bdbbb8bdb908bdaff8bdafb8bdabf8bdabb8bdaba8bdab98bdab08bdaab8bdaa08bda9b8bda9a8bda908bda8a8bda1b8bda1a8bda198bda188bda108bda0b8bda098bd8ab8bd8a28bd8a08bd8218bd8108bd80b8bd8008bd2bb8bcabb8bcaab8bca198bc8008b8aab8b83ef8b82bb8b82ab8b80008b739e8b729e8b629e8b5a9b8b539a8b52ba8b529a8b50008b028a8afa1f8adabb8ada1b8ada198ad8008aca1b8a820b88fabf88db9b88dabb88dab088da9b88da1b88d80083629c8300a0830080826e1d826bbd826b9c826a1d826a1c82639e82639c82629c82621c826000824ab9824a1982480082421882020c82020980639c804a198003b08003908003808002b08002a08002908002108000007ffd4f7ffc6f7ffc007db5e67d9de37cffff7cff7f7cff5f7cff1f7cfc007525e474ad65747d547427ff74254474240070fc7170ee7d708fff708c61708c00700440700140700060626c4d606e5d602444600c414401444080614000604000403fff1f3ffc1f3dffbf3dfdb23cffff3cffbf3cff9f3cff7f3cff5f3cff3f3cff1f3cff1e3cff1d3cff103cff0f3cff0e3cfe1f3cfe1d3cfe1c3cfe1b3cfe0d3cfd0f3cfc1f3cfc0f3cfc003cfb1f3cef1f3cb5063c9d033c93123c831f3c731e38ff1f38fb1f38db1b38db1038da1b38d800342504317cb030ee1d308c01307fff307c10307c00306f1d306e1d302400300c003003103000103000002cff1f2cfe1f2cef1f2cef0f2cee1d2c7f1f28fe1f28fe1d28fa1f28ee1f28ee1d28da1b226e1d226c1d206f1d206e5d206e1d206e1c206e0d206c10206c00204a192002101ffdaf1d93ff1d91a21d90001cfd0f1c91a21c91021401001080201010001001a00fffff0ffc0f0ffc000f83ef0f800f0f739e0f718e0f700e0d90020d83ef0d83af0d81a20d739e0d11820cff1f0cff0f0cfe1f0cfc0f0cfb1f0cfb1e0cf31f0cdb1f0c90020c83ef0c830f0c80000c739e0c731e0c70000c11020c030e0bdabb0bda1b0bd8ab0bd82b0bd81b0bd80b0bd80009dabb09d8b20998a30990a208fb1f08fa1f08fa1c08dbff08db1f08db1b08dabb08da3b08da1f08da1b08da1a08da1908da1008da0b08d80b08d80008ca1b08980308900208820b085a1b08521a04240404239e042104030000026e5d026c0d0103ff0100a0008c01008821007c0000739e007010006c0d006a1d00621c005810004a190042180003ff0003f00003ef00039e00031f0003100003000002bb00025d00021000020d0001a20001440000e000006100001000000f000009000008000007000006000005000004000000
noncomputable def dget (i : ℕ) : ℕ := Nat.land (Nat.shiftRight D_ (Nat.mul 24 i)) 16777215
noncomputable def ad : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | r + 1, s, a => ad r (Nat.shiftRight s 10) (Nat.lor (Nat.shiftLeft a 64) (dget (Nat.land s 1023)))
noncomputable def dk : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | c + 1, s, p, l =>
    let kk := Nat.land s 15
    let nn := Nat.land (Nat.shiftRight s 4) 15
    let q := ad nn (Nat.shiftRight s 8) (Nat.shiftRight p (Nat.mul 64 (Nat.sub l kk)))
    q :: dk c (Nat.shiftRight s (Nat.add 8 (Nat.mul 10 nn))) q (Nat.add kk nn)
noncomputable def unP : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | f + 1, c, a => bif Nat.ble c 1 then a else unP f (Nat.shiftRight c 64) (Nat.land c 18446744073709551615 :: a)
noncomputable def up (c : ℕ) : List ℕ := unP 20 c []
noncomputable def sk (s : ℕ) : ℕ := (dk 1 s 1 0).headD 0
noncomputable def ns (l : BT) (s : ℕ) (h : List (ℕ × ℕ)) (r : BT) : BT := BT.nd l (sk s) (up (sk s)) h r
noncomputable def bld0 : ℕ → ℕ → List ℕ → BT × List ℕ
  | 0, _, l => (BT.lf, l)
  | _ + 1, 0, l => (BT.lf, l)
  | d + 1, n + 1, l => match bld0 d (Nat.div n 2) l with
    | (L, c :: r) => match bld0 d (Nat.sub n (Nat.div n 2)) r with
      | (R, r2) => (BT.nd L c (up c) [] R, r2)
    | (L, []) => (L, [])
noncomputable def bq (n s : ℕ) : BT := (bld0 12 n (dk n s 1 0)).1
noncomputable def U_0 : BT := (ns (ns (bq 32 0x2d19edd357819519fe6a74d5e05c0260b46809a8cea4a4c92d19fc92d19f492d19ec92d19ea5474d0aa4a4e6a33b4693951ba57946a4a4c92d19fe6a74d4651b46809a9d33d146d19fe5474cea5197e4974d442d94688951d35790ab9951d34d8a851b465474d5e42b465474cea27946d1951d35789d51b465474d5e27146d1951d35789b51b467d74d5e42b467f74cf424d46d1925d35b90ad1925de5788251b4649819cc42b465274d5e0fd46d1ae65474d0ad1951d36410ad1b025433b465274d5e0dc0160) 0xb465074d5e0ac0260 [] (bq 32 0x2d19fe6a74d0ad19fdd3578f451b467d24b467b74d5e3c946d19edd3578ef51b467f9a8ced19f60674ccd51b465424b465074d5e27946d19fe6a33b467d8195e25546d19f492d19ec927a92492d184dd35790ad1a755e4d87c51b467d24b467b24b461374d5e1cd4688925d35786f51b467f74d5e18946889255e1f05251a22498194f42b465153d3613d46d194492d194092d193c92d1939d35790ad1a720633b46505794f0dd46d1925d35782f51b467f74d5e0b80260)) 0xb46c08195e3fc0260 [] (ns (bq 32 0xb467b980ced19fe5d33b467f970ced19fe5433b467f24b4676940ce889261233b467f830ced19fe0b33b467e24b4456889f492d19f092d19ec92829260633b467b7cdd342b467f819c742a2249819bd429261274db0429260674dab42b467f819aa57946d19fe6a33b467d24b467b8195e53d46d1a81d35790ad1a726a33b469b24b469a8194f4d946d19f6065791651b465d24b465c24b465074d5e4080260) 0xb467a9a9d35780260 [] (bq 6 0xb467d819d35b946d1b027b8190ad19fe7733b467f24b467d24b467b9a9d35780260)))
noncomputable def U_1 : BT := (ns (ns (bq 32 0xb464974d5e1e94ad19260674c5e52b4649819d31414ad19160674d0ed1926067310ed1926065944f0dd86d1925d35787c52b464974d5e1ec3661b464974d5e1f03561b464974d5e1f03461b464974d5e1f14ad1925d35787a0cd86d1925d35787c0c986d19524934b46497d9d35794ad19260674d4652b464974d5e24d4ad1925d35b90ed1925d35787c0c586d1925d35787c0c186d19260674c3752b4649819d30c42961a224974d5e2d82561b4649819d30dc1f61b464974d5e0dd4ad1925d35783207586d1925d35783f52b464974d5e0dc1c009c2d19fe6a33b467d24b467b24b4613819d35780360) 0x2d1925d35787b0dc0270 [] (ns (bq 32 0x2d1925d33d09352b464974d5e2494ad1951d35788f52b464974d5e1f94ad1925d35787d52b46b9924d2d1925e474d0ed1925d36410ed1925d36010ed1925d35b90ed1b1496d1b1096d1b024934b46498e0d2d194496d194096d193096d116ac85aa492496d192096d191496d18f9d334b4649730d2d1925ba34b464959cd2d1925655790ed1925d356d0ed1925d35510ed1925d35190ed1925d33d10ed1925d33a87c0dc0270) 0x2d1925d3578930dc0270 [] (bq 32 0xb4649819d31403a61b464974d5e31d4ad1925d35787c0e586d1925d35787c0e186d1a726a34b46c225b46bc25b469325b467f950d2d195096d194e4934b46548f0d2d19460634b46497dcd2d116a92497d8d2d1925f574d0ea49260634b46497d9ba43b464974d7b43b464974d7a43b464974d795794ad19aa4934b445aa49260634b46497d9d343b4649819ba5194ad19524934b4649819d33a94ad1925d3578cf52b464974d5e31d4ad1925d3578980dc0270))) 0x2d1925d35787c0e80270 [] (ns (bq 32 0x2d1926067310ed1949d35793652b46498194f4585861b4649819644d94ad19260674d2f52b46498196447c5761b4649579361f54ad19255e4d87c14d86d1a4e5474d5e52b4648578d2d19255b4d90ed19255e4c87c14986d19fe6a74d5e52b4649819d340d4ad19260674d00529160674cd249819cc4d8a813d86d19aa4934b4649819d35794ad19aa4934b4649819d33d04061bded19260674d4ad19aa4934b4649819d35794ad19260674d4f52b464974d5e3dd4ad1925d35787c0fd86d19260674d5e0f986d1925d35787c0f586d1925d35787c0f186d1925d35787c0ed86d1925d35787d0e80270) 0x2889260674d5e1640270 [] (ns (bq 32 0xb464974da95794aa4925d334b445aa4925ba5790ed19255e5210ed19255e51d0ea4925d334b46496e9464d94aa4925d334b46496e95e47d4ad1925d35790352b445aa4925d334b46496e95e43b464974d464094ad1925d35790152b464974d5e4014ad1925d3578ff52b445aa4925d3578fe52925d35793635d4a88925d35790eb99249649791d334915d325925cc579362a14ad195096d1925d35789e52b464974d5e2754ad1925d35789c52b464974d5e26d4ad1925d3578811f00270) 0x2d1a4e496e95e1f00270 [] (bq 19 0x2d1925d34d8f452b464953d363c88a61b4649819534d94ad1926065791c22586d19260674d6e52b464974d5e3dc8661b4649819d35b88561b4649819d35788461b464974d5e4d94ad1925d35791f20986d19fe7634b467f9a8d2d19fe5434a929325b467f25b467d25b467b25b467a924d2d19261374d5e1f00270))))
noncomputable def U_2 : BT := (ns (ns (bq 32 0x2d19256447cf652b467f9a9d343b46ca25b46c4924d2d19263834b264974d364397e4974d1f43b464974d1d3d14ad19254f474f252b4693951d33a8b661a2249819d3578b261b4693951d35794a5392496548f096497d5d3579362a186d1925d34d8f429986d1951d35793628986d19260674d5e27d86d1ac26a34b4693950d2d19524934b4654818d2d1925f674d5e52b4649819d35194ad1951d35793652b465474d5e2d89e61b467f9a8d2d19fe4974d5e52a924974cd2d1925ba5793652b464974d5e4094ad1925d35789e24c0270) 0x2d1925d34bcf62d80270 [] (bq 32 0xb464987dd35b94ac5a224934a22498e20643b464987dde43a2249819d843b467f25b467d9a8d2d1a4c96d1a4096d1a2896d1a2096d19fe5434a5a49818d2889260374d0ed1a4e6a6e90ed1951d36295e52a2249819d356d4ad19aa4934b4649819d35114ad1926067314352b4649819d35054ad1ae65474d0ed1951d36410ed1b025434b465274d5e4d94ad19260656d1d52b4649819534714ad1925d34d90ed1925d347cf852b46497313643b464953d163dd4ad1925644d8f62d80270)) 0x24974d5e4d8d731c0270 [] (ns (bq 32 0x2a4925f674d0ea49260634b46497d9ba5193661a92497d9d343a9249818d2d1925f66e95e52b4649819d35254aa49260674d4647d86d19260674d5e41186d19524934b445aa4925f674d0ea49260634b46497d9ba43b464974d795794ad19aa4934b445aa49260634b46497d9d343b4649819ba5190261b464974d795794ad19260674d4640186d1925f634b46497d5d3578ff61b445aa4925f674d0ea4926066e95e52b445aa49260674d463f986d1ac2939a9d33d186d19f60674d5e34d86d19fe6a74d5e3480270) 0x2a49260674d464d80270 [] (ns (bq 32 0x2d19fe7434b467f950d2d1a02498190ea4a4c96d19fe497d9d352b46b0a4e6a43a92939260643b4693925f66e94ad1ac26a74d8a57986d1ac2939a90ea4a4c96d19fe49819d351986d1ae6b09a9d352b46b09a9d36414ad1b02b09a90ed1926268190ed1a8e6a34b46b0978d2d1a7c96d19fe5434a9254924d2a4925f634a92497d5d343a926a25b4654924d2a49260634b445aa4925f66e95e52b4649819d35254ad1925795794852b46495e55e51d4aa49aa4974d464d80270) 0x2d19fe54925d35780270 [] (bq 23 0xb464974d5e0dc18619fe49819d35794a49849d357936529260674d5e4254a49819d357902529260674d5e2794a49819d35783d529260674d5e0f14a49819d35783a529aa49259245a3c819d35790e498195e4590e4974d5e1f037529260674d5e0c417619260674d5e0dc1500dc2d1ac096b0a929334b46b0a40d2d1ac28a34b46b0a20d2d1ac27f9a90ed1ac293951d35780270))))
noncomputable def U_3 : BT := (ns (bq 32 0x2d1925d3578f252b4649819d33354ad1926065789552b464974d5e1f14ad1925d3578730c586d19260674d5e0c186d1925d35793652b464974d5e0dc2e61b467f819d35794ad19fe065793652b467f8195e2d94ad19255e4d87c52b46495787c0dc2d61b4649819d35782c61b467f819d35794ad1925d3578ef0ad86d174d5e2d84652b464974d5e0dc25619260674d5e4d82461b46498195e0dc1e61b4649579361494ad19254f4d84f52b4649579361314ad1925d35783706d86d19fc96d19da4974d5e52b4649579361494ad19fc96d194096d192496d18f1d35790ed19255e53c370640370) 0x2d192606579160c40370 [] (bq 25 0xb464925b463c25b45ef74d5e43b46495794f43b46495791643b464974ccd1cd4ad1925d35786f52b45d35787c1a54ad1925d35786252b464974d5e1754ad19255e1f05252b46498194f13d4ad1925d3578410dd86d19260674d5e0d986d19260674d5e0d586d19260674d5e0d186d19260674d5e0cd86d19260674d5e0c986d19260674d6e52b466a924d2d19f496d19260634926067f1d3439260674dc55794ad1926065794f0c40370))
noncomputable def U_4 : BT := (ns (bq 32 0x2d192496d18f1d35790ed19255e53cef52b464974d5e3b54ad1925d3578dd52b464974d5e3714ad192606578d452b46498195e3414ad1b12498190ed19b496d19aa4934b4649819d343b46498194f43b46498191643b464974cf23354ad1941d3578b6529260674d5e2594ad19aa4934b4649818d249819c55790ed19255e3c89552b464974d5e24d4ad19fc96e416b464925b463c25b45ef74cd24974dc55790ed19255e53d0ed19255e4590ed1925d33350ed19255e2547c0dc0370) 0x2d19fdd3578ef0dc0370 [] (bq 25 0x2d19260674d5b528f20674d5e5554ad19260674d5452b46bc9260643b466a924d2d19fc96d192496d18f2065790ed1926065554f52b4649819d35194ad1941d35793652b466a924d2d19fc96d1926065791652b46498195e4314ad1925d3578f752b466a924d2d19260674d0ed1925d3578f452b467f25b464925b463c74d5e43b46495794f43b4649579163c94ad1925d3578f00dc0370))
noncomputable def U_5 : BT := (ns (bq 32 0xb4649808d2d19260134b4649800d2d1925fa34b46497e4d2d1925f634b467f25b46497d0d2d1925ec349260678cd249819dc74d0ed1926067410ed1926067310ed19260672d0ed1926067290ed1926067250ed19260671d0e6a92496498dc9649819d37150ed1926067010ed1926066fd0ed1926066f50ed1926066b90ed1926066b50ed1926066a90ed1925d36890ed1925d36850ed1819d360d0ed1819d36090ed1925d35f50ed19260659d5e0dc0370) 0x2d19260374d5e0dc0370 [] (bq 25 0x2d193496f616bc05aeb16b845ae016b505ad116afc5ab816ac85a8892496d192096d191496d190c96d190896d190496d190096d18fc96d18f896d18f096498d896498b8964988896498560674d5e0dc0370))
noncomputable def U_6 : BT := (ns (bq 32 0xb46c425b46c0924d2d1b023c8190ed19fe6a34b46c725b46b125b467725b467525b466d25b466a25b466425b466025b465d25b465c25b465425b4650924d2d19a896d19823c34b46498dcd2d19261234b4649830d2d19260b34b4649824d2d1ac496d1a7c96d1a7096d19fc96d19f496d19ec96d19e896d19e496d19e20674d5e0dc0370) 0x2d19260674d6e0dc0370 [] (bq 25 0x2d1925d3438ef52b4649819363414ad19254f4d87c52b464953d361cc4f61b46498194f4d84e61b464974d5e4d84d61b469c8195e4d94ad19255e4d87c13186d1819d35785911986d1925d3578b610986d19260674d5e52b464974d5e3c83f61b4649819d35783d61b4649819d35783c61b4649819d35783b61b4649819d35783a61b4649819d35794ad19260674ccd0e586d19260674d5e0e186d1ae64934b46b98f0d2d19262d8190ed192606791d35292606791d37154ad19260674d900dc0370))
noncomputable def U_7 : BT := (ns (bq 32 0x2d1925d35793615186889260674d5e52b469c25b467f25afc5aa49260634b46497d8d2d1925ec5793652a22498195e2d94ad19255e4d89352b46939255e43b469f25b905ad192496d18f096d17bd5e4d90ed19255e47d0ed19255e3490ed1925363347c52b455e4d87c1a45261a2249819d35794ad1a4e498194f52b4649819bf43b465174d5e43b466a924d2d1a7096d192496d18f20653d3652b46498194f47d4ad19260674d1152b4649819364314ad19254f4d8f213c0370) 0x2d192606579161540370 [] (bq 25 0x925c8579362d94ad1925d35789e1f186d1925d35789e1dd86d19fe4974d5e52aca4974cd2d1925bd5793652b464974d5e4254ad1925d35790252a224974d5e2d94ad1925d35789e1cd86d1925d3579361c186d1a4e4974d5e52b464974d7743b46a125b464925b463c25b45ef74d5e43b46495794f4d94ad1925d35791f52b4649579364594ad1925d34d8cd1bd86d19fe0674d5e52a220674d5e2d94ad1819d35789e1a586d192606579161600370))
noncomputable def U_8 : BT := (ns (bq 32 0x2d1926066b90ed1819d366d5e52b46498195e53d4ad1926065791652b464974d5e3c94ad1925d3578ef52b460674d5e39d4ad19260674ccd27986d19260674d5e27586d192496d18f20674d5e27186d116a2249819d35789b61b46498195e4d89961b467f25b4676926065794ad19261234aca498195e4d94ad1926065790952b46498195e4094a8892606578b652b46498195e2789561b46498195e4d88961b464974cd24974dc55793622186d19260674d5e20586d19fc96d19da4974d5e52b4671924d2a4925d334b46496e95e4d94ad1925d3579021f00370) 0x249819d37155e2780370 [] (bq 25 0x249805d33492606730d249819cb34926067295e47d4ad1926065791c52b46498195e4654ad1926065b90ed19fc96889260634926067715e4594ad19255e458f752a224974d5e3c94a88819d3578e752a2249819d343b464981919334b661b467d25a2249819d3578a861b464974d5e4d8a561b464974d5e4d8a461b464974d5e4d8a361b46498194f4d8a161b466a924d2d116a2249818d2d1925f974d5e2780370))
noncomputable def U_9 : BT := (ns (bq 32 0x2b29260674d0ed1926066f55e34986d19fc96d19da49819d352b4649848d2b29260674d0ed1926066f53652b4649819d34254ad19260674d023358649819d35791f2f186cfa2249819d352b467f9a8d2d1a4e5434a226a924d2d19f496d19ec9688169ea49259261925b4613819d3439260674db043a2249819ae5794a88926065794f52b469d818d2d194496d1941d33492606720d249819c65790ed1a720653d365292606791d3439145a42819d35791f2d80370) 0x2d19261274d5e3480370 [] (bq 25 0xb46498195e4d94ad1926065790941586d19260674d5e40d86d19aa4934b4649818d2d1925f674d0e49819d37155e52b46498195e53d4ad19260674d4652b46498195e4590261b4649819d35790161b4649819d35790061b464925b463c819d3578ff61b4649819d3578fe61b4649848d2d19260674d363f586d19fe4974d5e52b464974d5e408f261b467f25b4676925d35794ad1925d3579023bd86d1925d3579023a586d19fe0674d5e39d86d19260674d5e3580370))
noncomputable def U_10 : BT := (ns (bq 32 0x2d1926066f10ed1926066ed0ea49260634b46497d8d249819c56e90ed1926066a95e52b469c9260653d4ad1926065794d52a9249819d343b46498194f5193661b4649848d2d19f496b416ac85aa616a9249819d343b4649819bd439260674da65791f61b467f926065794ad19261234aca498195e4d91661b4649819d35790b61b466a924d2d19260674d5e42986d19aa4934b445ab29260674d0ed1926066f55e52b46498195e4590961b4649819d35790861b445ab29260674d5e41c0370) 0x2b2926066f55e4d80370 [] (bq 25 0xb467f9a8d2d1ac25d34b46b0970d2d1a8496d19dc96d19cc96d19c096b29aa4934b4649848d2d19261134b4649840d2d1a7896d1a7496d1a6c96d1a6896d19f496d19ec96d196896b292496498a496498560634a92497d9d343b466a924d2d1926066f90ed1926066f55e4d80370))
noncomputable def U_11 : BT := (ns (bq 32 0xb46b0a40d2d1a9a8a34bf45ae2b467f34b467f9d8d2d19fe6a34aca9325ad45ab0a2096d1a1096d1a0c96d19fc96d19f496d19ec96d19ea4934b467b8f0d2d1a9e1c34b467f858d2d1926138190ed19fe497d1d3529fe49819d37154ad1a4e49819bd52b4649849d36d14ad19260674dac52b4649819d36a54a889260674d0e49819d36c1a752b467f819d366d5e61b467f926065794f61b46b9a9a0674d4ad1b02a68190ed1a7e6a74d5e4d80370) 0x2d1ab693819d35780370 [] (bq 18 0xb463c818d2d1819ef74d0e49819d37155e52b46498195e53d4ad1926065791652b464974d5e3c94ad1925d3578ef52b4649819d33354ad1926065789552b464974d5e1f14ad1925d35787352b460674d5e1a43761b4649819d35783161b464974d5e0dc19619260674d5e0dc17011c2d1ac2939a90ed19fe6a9250ed1a4e49849d35780370))
noncomputable def U_12 : BT := (ns (ns (bq 32 0xb464974d5e4d94ed1925d35791f2d98ad1925d3579361658ad1925d3578b61198ad1925d3578b60dc2571b4649819d34d8b607dc6d1925d3579362d98ad1925d3579361641d71b464974d5e4d8b662b464974d5e4d858071c6d19260674d5e53b464974d5e1f03706dc6d1925d35787c0dc1971a9249819d35793662b464974d5e1f03705dc6d1925d35787c0dc0e71b464974d5e1f0370340380b4649819d357837015c2d19fc96d19da49819d357986d19261234aca49819d343b4649819bd5793661b4649819d35790961b4649819d35790261a2249819d3578b661b4649819d35789e61b464974d5e4d86f61b4649579361f05261b46498194f4d84f61b466a924d2d19fe0674d5e0dc0470) 0xb46497895e4d8b60940380 [] (bq 32 0x2d19260674d5e2bc3571b4649819d3578b60d1c6d19260674d5e2d98ad19260674d5e2c83371b4649819d3578b662b4649819d3578590c9c6d1ac249819d35798ad19260674d5e34d8ad19260674d6e53b466a924d6d19260674d5e2d98ad19260674d5e53b464974d5e4d94ed1925d35791f53b464974d5e2d94ed1925d3578a81f18ad19260674d5e13d8ad1925d35787c0dc3171b4649819d3578b662b4649819d35788a0c1c6d1925d3579361f18ad1925d35787c0dc2d71b464974d5e1f0370adc6889260674d5e2d98ad19260674d5e2798ad19260674d5e0dc2a71b4649819d34d94ed19260674d1f2d82971b4649819d3578370a1c6d1925d3579362d82671b46b0925d35793662b4693925d3578b60940380)) 0xb4649819d3578b60d40380 [] (ns (bq 32 0xb464974d5e3c94ed1925d3578ef53b464974d5e39d4ed1925d3578e553b464974d5e3494ed1925d3578cd53b464974d5e2d94ed1925d3578a853b464974d5e2554ed1925d35788f53b464974d5e2194ed1925d35787c1f18ad1925d35787c1e18ad1925d35787c1d98ad1925d35787c1cd8ad1925d35787c1a58ad19260674d5e1658ad19260674d5e1618ad19260674d5e1598ad1925d35787c1498af7b4649819d353b4649819d36594ed19260674d6f53b466a924d6d19260674d5e53b4649819d353d4ed19260674d0e53b4649819d339d4ed1925d35787c13d8ad1925d35787c0dc3771b4649819d3578b662b4649819d3578b50d80380) 0xb464974d5e4387c0dc0380 [] (bq 4 0x2d1925d35794f53b464974d5e4d94ed1925d35791f53b464974d5e4587c0dc0380)))
noncomputable def U_13 : BT := (ns (ns (bq 32 0xb46bc26b46b526b46b026b469326b467f26b467626b466a26b465426b4649924d6d19263c35b46498e4d6d19263135b4649894d6d19261635b4649818d6d1925fc35b46497bcd6d1925ec35b4649798d6d1925df35b464974dd344b464974dc544b464974da744b464974d9f44b464974d9b44b464974d9744b464974d9644b464974d8144b464974d7f44b464974d7044b464974d6f44b464974d5e5787c0dc0380) 0xb46c2925d35787c0dc0380 [] (bq 32 0x2d19260659d12d1926065955e53b4649819d356d4ed19260674d5453b4649819d35194ed19260674d1353b464974d5e3dd4ed19aa4935b4649819d33d0b662b4649819d3578b562b4649819d3578b262b4649819d3578af62b4649819d3578a162b4649819d35789a62b4649819d35789662b466a924d6d19260674d5e53b464974d5e4d94ed1925d3578b624d8ad19260674d5e2298ad19260674d5e21d8ad19260674d5e2198b0117bf45efc17bdc5ef217bb05ee717b905ee217b46d1925d35787c0dc0380)) 0xb464974d7d578b60dc0380 [] (ns (bq 32 0xb4649819d3578bc62b46b99260644b4649819e474d4ed19260674d9053b4649819d35b94ed1b149ad1b109ad1b024935b46498e20644b467f9a8d6d19b49ad19a89ad19909ad19809ad19524935b4649848d6d19260c35b464982cd6d19260935b465026b445eb217a924926b464826b464526b463e818d6d19260335b4649808d6d19260135b46497d9d344b4649819cc44b4649819ba578b60dc0380) 0xb4649819d3578be0dc0380 [] (ns (bq 32 0x2d19260674d5e3698ad19260674d5e2d83971b4649819d3578b60e1c6d1ac26a92512d1ac09ad1a9c9ad1a989ab0a909ad1a709ad19d09ad19524981912d1ac24935b4649819f674d4ed1ac249819ba53b4649819d36394ed19260674d8d5798ad1ac249819d353b4649819d35794662b4654924d6d1925f674d5e53b4649819d35193662b4649819d3578dd62b4649819d3578da62b4649819d3578d962b4649819d3578d562b4649819d3578d462b4649819d3578d362b46c59260644b466a924d6d19260674d5e53b46498195e458d262b4649819d3578c60dc0380) 0xb4649819d3578b60e80380 [] (bq 7 0xb4649819d35793662b4649819d3578f262b4649819d3578b60fdc6d19260674d5e2d83d71b4649819d3578b60f1c6d19260674d5e2d83b71b4649819d3578bc0e80380))))
noncomputable def U_14 : BT := (ns (ns (bq 32 0xb4649579364587c62b4649579361f073149c6d1925d3579361f05171b4649819d34d8bc62b4649819d34d8b6141c6d19fe49819d35798ad19260674d8d53a9249819d35793662b4649819d35790262b46498194f4d8cd62b464982cd6d19160674d12d19260673112d1926065953653b4649819d34c14ed19260674d2f2d98af79260674d362a18ad19260674d5e2784f71b4649819d3578b612dc6d19260674d5e2d84a71b4649819d3578b6125c6d19260674d5e2d84871b4649819d3578b611dc6d1ac249819d35798ad19aa4935b4649819d3578b662b464974d5e2d87c62b4649819d357859119c6d19260674d5e2d84571b4649819d3578b6111c6d19260674d5e2d84371b4649819d3578b61080380) 0xb464974d5e47c7c1480380 [] (bq 32 0xb46498960674d5e62bded19260674d4ed19aa4935b4649819d344b4649819675794ed19260674d4f4d98ad19260674d5e47d8ad19260674d5e4598ad1925d3579363dd8ad1925d3579361f05871b4649819d35b94ed19260674d5e4d98ad19260674d6e53b4649819d35791f15dc6d1925d3579361f05671b464974d5e4d87c155c6d192606579362f18ad192606579362d85371b4654924d6a49260635b46497d9d35793662b46488195e44b46498195b4d94ed192606579322d98ad1925d35793624d8ad1a4e4974d5e53bf2d1924d6d1925ec35b464974cd6d1925a735b464966d5e44b46495794f4d87c1480380)) 0xb46939260674d5e1600380 [] (ns (bq 32 0x2498f09a497f1d335925d37155e4d94ed1925d35791f2a18ad1925d3579362898ad1a4e4935b4649819d35794ed1925d35793653b464974d5e2d89e62b464974d5e4d88a62b464974d5e4d8861f1c6d1925d3579362d98ad1925d3579362d47b71b464974d5e4d8b662b464974d5e4d8b21e9c6d19260674d5e4d87171b464974d5e4d87c1bdc6889260674d5e2d86971b46498195e4d8b619dc6d19260674d362d86571b4649819d34d8b6191c6d192606579362d86171b46498195e4d8b6181c6d19260674d362d85e71b4649819d357936171c6d19260674d5e4d85b71b4649819d357936169c6d1a4e49819d35798ad19aa4935b4649819d35793662b4649819d35791f62b464974d5e4d87c1640380) 0xb464974d5e4d8a81f00380 [] (ns (bq 32 0xb464826b464574cd6d1925cc35b46496e8d6d19256735b46495955e44b464974d5b44b464974d5444b464974d464d94ed1925d35793353b464974d5e4c94ed1925d35793053b464974d5e4bd4ed1925d35792c53b464974d5e4a94ed1925d35b912d1925d35791f53b464974d5e4754ed1925d34d91353b464974d5e4254ed1925d35790253b464974d363d14ed1925d34d8ea2d98ad1925d3579362d58ad1925d3579362cd8ad1925d3579362c98ad1925d3579362bd8ad1925d3579362b58ad1a4e4974d5e53bdc5ef217b924974d5e4d8a81f00380) 0xa924974d5e4d8b61f00380 [] (bq 7 0x2d1b024935b46498e0d6d19449ad19409ad19309ad117aca4974d5e4d8b61f00380))))
noncomputable def U_15 : BT := (ns (ns (bq 32 0xb464974d8d5794ed1ac24974d464d98ad1ac24974d5e47d8ad1ac24935b4649819d35794ed1925d3579364098ad1925d3579363698ad1925d3579363658ad1925d3579362f18ad1a4e5435b469326b469026b468a26b468826b467f924d6d19261c74d12d1925d36dd12d1925d36d512d1925d36d112d1925d362912d1925d35f95e53b464974d5e50d4ed1925d35793e53b464974d5e4ed4ed1925d35793753b46b9924d6d19262d35b4649791d344b464974d9044b464974d8044b464974d6e44b46c59255e4d8b61f00380) 0xb464974d8e579361f00380 [] (bq 32 0xb4649819d357936225c6d19260674d5e4d88871b46939260644b4649819df74d4ed19260674d705798ad19aa4935b4649819d35793662b4649819d35791f62b4649819d3578ef219c6d19260674d5e4d98ad19260674d5e47c8571b4649819d35793620dc6d19260674d5e2d88171b464974d5e4d8b6201c6d1925d3579362d87f71b464974d5e4d8b61f9c6d1925d3579362f18ad1925d3579362d87d71b46b0a4e4944b467f9260674d5e62b46b026b46ad26b46a726b46a626b445eb0a909ad1a7c9ad19fe4935a9249819d344b46b0924d6d19260635b464974dba579361f00380)) 0xb46498e206579362240380 [] (ns (bq 32 0xb46939260674d5e62b466a924d6d19260674d5e4d8a071b46b09260674d5e62b4649819d3578d262b466a924d6d19260674d5e2d89e71b4649819d3578b6275c6d19260674d5e2d89c71b4649819d3578b626dc6d1925d3579362d89871b4649819ba57936255c6d1ac24974d5e4d98ad1a4e4974d5e53b464974d5e4d94ed1925d35791f53b464974d363d0b662b464974d5e4d8a824dc6d1925d3579362d89271b46b09a9d35793662b465474d5e4d8b623dc6d19260674d5e4d88c71b4649819d35793622dc6d1a4e49819d35798afcb464981912d19aa4935b4649819d35794ed19260674d5453b46498195e53d3662b4649819d35791f62b4649819d35791d62b464974d5e4d8f22280380) 0xb4649819d3579362980380 [] (ns (bq 32 0x2d19260674d5b4d98ad19260674d5e4c98ad19260674d5e47d8ad19260657936458b271b4649819d3579362c5c6d19260674d5e4d8b071b46939260674d5e62b466a924d6d19260674d5e4d98ad19260674d5e4a98ad19260674d5e47caf71b4649819d3579362b9c6d19260674d5e4d8ac71b4649819d3579362adc6d19260674d5e4d8aa71b4649819d3579362a5c6d19524935a9a49818d6d1925f674d12d1926066e95e53b4649819d35193662a285e889260674d5e53ae649818d649819e474d12458189a498089a49805d335926067315e4d8b62a1c6d1a4e49819d35798ad19260674d5e4d8a771b466a925d3579362980380) 0xb464980dd3579362c80380 [] (bq 7 0xb4649819d35791f2d5c6d19aa4935b4649819d3579362d1c6d1a4e49819d35798ad19aa4935b464926b4648819d3579362c80380))))
noncomputable def U_16 : BT := (ns (ns (bq 32 0xb4649824d6d19260674d363cd8ad19262b35b464982cd6d19160674d12d19260673112d19260659512d1b124935b46498e15e44b46498e54f4d94ed19260674d3053b4649819d34bd4ed1925d35791d3c98ad1925d34d8f43c18ad1925d34d8f43bd8ad19524935b4649819d34d8ea629260674d5e4d8de629260674d5e4d8d762a2249819d3578d2629260674d5e47cd162b464974d5e4d8cf62b464974d363d14ed19254f4d8f23358ad1925d3579363218ad1925d35793631cb671b46939260674d5e62b466a924d6d19249ad19160635b4649805d344b4649819cc579362d40380) 0xb4649819d347cf42d80380 [] (bq 32 0x2a49260674d5e3f98ad19261235b4649819d34d8fd62b464974d5e4d8fa62b464974d5e4d8f962b4693924d6d19262574d5e53b464974d5e50d4ef7b464974d12d1925d335b464959d5e44b464974d4f4d94ed1925d35791f53b464974d5e458f762b464974d6e44b464974d5e4d94ed1925d35b912d1925d35791f3d98ad19260674d363d58ad1a4e6a92512d1a4e49819d353b466a924d6d19260674d4553b46cb26b466a26b465f924d6d19263935b4649830d6d19260b35b4649818d6d1925fc74d3653b466a925d347cf42d80380)) 0xb4649819d3578fe2d80380 [] (ns (bq 32 0x2d19260656d364598ad19260674d6e53b4649819de5791562b46939260674d4ed19aa4935b4649819d34d91462b46939260674d4ed19260674d4353b466a924d6d19260674d3653b4649819d347d1362b4649819d34d91262b4649819d35790b62b466a924d6d19260674d5e4298ad19aa4935b445eb29260674d5e4258ad19260674d5e4218ad117aca49819d35790762b4649819d35790662b4649819d35790362b466a924d6d117a9249818d6d1925f674d12d1926066e95e53b4649819d35190262b4649819d35790162b4649819d35790062b4649819d3578ff2d80380) 0xb46498197053d162d80380 [] (ns (bq 32 0x97e4926b464826b4645818d6d19260335b4649808d6d19260135b46497d9d344b4649819cc44bf249819c544b4649819ba44b464974d7d44b46498196744b46498196544b4649819645794ed19260674d5b53b4649819d35514ed19260674d4647d8afcb464981912d19aa4935b4649819d35794ed19260674d5453b46498195e53d1d62b46498e20644b4649819d35791c62b4649819d35791b62b4649819d35791a62b46c49260644b4649819d35791962b46498195e4f94ed192606579364618ad19260674d6e53b4649819de579162d80380) 0xa9249819d35791f2d80380 [] (bq 7 0xbbc5eea17b785ed317b445eb817aca49819d35791f2d80380))))
noncomputable def U_17 : BT := (ns (ns (bq 32 0x2d19260674d5e49d8ad19260674d5e4998ad19260674d5e4958ad19260674d5e4918ad19260674d5e48d8ad19260674d5e4898ad19260674d5e4858ad19260674d5e4818ad1ae64981912d192606791d353b4649819d36414ed19aa4935b4649819d35b94ed19260674d6953b46498196e5914ed19260674d6253b46c526b46c426b46c0924d6d19263881912d19260676512d19b49ad19a89ad19909ad19809a6a97c9ad19524935b464987cd6d19261235b4649830d6d19260b35b4649825d35791f2d80380) 0xb4649819d3579282d80380 [] (bq 32 0xb4649819d35793562b466a924d6d19260674d5e4d18ad19aa4935b4649819d35793362b466a924d6d19249ad19220635b464980dd35794ed19260674d5b4c98ad19260674d5e4c58ad1af249819d353b466a924d6d19260674d12d1925d35f512d1926065955e4c18ad1af249819d353b4649819d35b94ed19aa4935b464926b4645818d6d19260174d12d1926067315e4bd8ad19260674d5e4b98ad19260674d5e4b58ad19aa4935b4649818d6d19260274d5e4b18ad19260674d5e4ad8ad19aa4935b4649819d35792a62b4649819d3579292d80380)) 0xb4649819ba519362d80380 [] (ns (bq 32 0xb466a924d6d19260635b46495f56544b4649819645794ed19aa4935b4649819d35754ed1b0a4935b46498e60644b466a924d6d19249ad19220635b464980dd344b4649819c556d4ed19260674d5953b4649819d35594ed1926067315553b466a924d6d19260674d5453b46498e20644b4649819d354d4ed1b164981912d19260674d5153b4649819e144b466d9255e53d4ed19aa4935b4649819d35314ed1926065794853b46498195e51d4ed19aa4935b445ea49260635b46497d9d3519362d80380) 0xb464981966579362d80380 [] (ns (bq 32 0xb4649819d244b466a924d6d19260674512d19260673d12d19260673912d19260673512d19aa4935b464926b4645818d6d19260173112f59260671512d19aa4935b4649819be44b466a924d6d117a9249818d6d1925f66e912d19aa4935b4649819af44b464974da544b464974da444b464974da344b464974d8544b464974d8444b464974d7d44b464974d7c44b464974d7b44b464974d7a44b464974d7944b466a924d6d19260635b46495f567579362d80380) 0xb46497d5d3579362d80380 [] (bq 7 0xb46497fcd6d1925fe35b46497f4d6d1925fb35b46497dcd6d117a92497d9d3579362d80380))))
noncomputable def U_18 : BT := (ns (ns (bq 32 0xb464c26b464b26b464a26bd05eee17ba45edf17b745edb17b685ed817b5c5ed517b485ed117b385ec917ac85ea417a624926b464826b464726b464626b464526b464426b463e26b463d818d6d19260535b464926b464880cd6d19260235b4649805d3579362d80380) 0xb4650819d3579362d80380 [] (bq 32 0x2d199c9ad19989ad19949ad19909ad198c9ad19889ad19849ad19809ad19789ad19509ad194e4935b466a920d6d19a89ad199a4535b466a904d6d19523c35b464987cd6d19261235b4649844d6d19261035b464983cd6d19260e35b4649830d6d19260b35b4649828d6d19260935b4649820d6d19260735b465826b465726b465626b4651819d3579362d80380)) 0xb4669925d3579362d80380 [] (ns (bq 32 0x2d19263835bf2498d8d6d19263535b46498d0d6d19263281912d19263880d12d1926067ad12d19260678912d19260678112d19260676512d19260676112d19260675d12d19260675912d19260675512d1ac49ad1a7c9ad1a709ad19fe6a35b46c226b46bc26b4693950d6d19aa4d35b467326b467026b466e26b466d26b466c26b445ec917ac85ea417a626a925d3579362d80380) 0xb46c092206579362d80380 [] (ns (bq 32 0x2d19260674dc253b4649819d37054ed19a89ad19924935b4649819d36414ed19260674d8053b4649819d35dd4ed19260674d7553b4649819cc5c14ed19aa4935b4649819d35b94ed19aa4935b4649819d35a54ed1af2498196553b46498196e5914ed19260674d6253b4649819d35814ed1b126d35b46ca26b46c526b46c426b46c09a8d6d1b026092512d19aa498e112d1b289ad1b189ad1b149ad1b109ad1b0c9ad1b024935b46c526b46c492206579362d80380) 0xb4649819e4731362d80380 [] (bq 7 0x2d19262d35b46498b20644b4649819e744b466a924d6d192606791d353b46bc9260644b4649819e6731362d80380))))
noncomputable def U_19 : BT := (ns (ns (bq 32 0xb46939260674d5462b46939260674d4662b466a924d6d19260674d5e5158af7b4649819d353b466a924d6d19260674d5e53b4649819d353d4362b4649819d35794262b4649819d35794062b4649819d35793f62b466a924d6d19260674d5e4f98ad19260674d5e4f58ad19260674d5e4f18ad19aa4935b464982cd6d19260674d5e4ed8ad19260674d5e4e98ad19260674d5e4e58ad19260674d5e4e18ad19260674d5e4dd8ad1b02b99260653b46b99a8d6d1ae66092512d19aa498b512d1af24982d12d1b3c9ad1b309ad1ae89ad1ae64935b46bc9160674d362d80380) 0xa2249819d3579552d80380 [] (bq 32 0x2d19260674db853b466a924d6d19260c35b4649819d36dd4ed19260674db653b466a924d6d19260674db553b466a924d6d19261235b4649819d36d14ed19260674db353b4649819d36c94ed19260674db153b4649819d36c14ed1a4e49819af53b4649819d36b14ed19260674da953b46939a9d366d4ed19a89ad19924935b4649819d36294ed19260674d8953b4649819d36214ed19260674d8753b4649819d36194ed19260674d7e53b4693925d35f54ed19260674d7453b4649819d35cd4ed1a4e498196753b4693926065955e62b46939260674d5b2d80380)) 0xb466a925d36e15e2d80380 [] (ns (bq 32 0x2d1a289ad1a249afc17b468826b468726b468426b468326b467f26b467d26b467b26b467a924d6d1a4e4835b469326b468e914d6d19262135b4649878d6d19261d35b4649870d6d19261b35b4649868d6d19261935b4649860d6d19261381912d1a4e4980d12d1a4e4980912d1a4e498051288926067f112d1a4e497ed12d1a4e497d9d353b4693926067314ed1a4e49819ba53b4649819d36e55e2d80380) 0xb468b9260674d5e2d80380 [] (ns (bq 32 0x2d1a289ad1a209ad19fe6a35b4693990d6d1a4c9ad1a2a6035b46939524944b466a9261c44b46939261244b46939260c44b46939260b44b46939260944b467f9d8d6d1a4e7435b467f9a8d6d1a4e5935b4693950d6d1a5c9ad1a509ad217b445ece17ac85ea417a629326b469226b469126b469026b468f26b468e26b468d26b468c9260674d5e2d80380) 0xb46909aa4974d5e2d80380 [] (bq 7 0xb46c0a4cd6d1b028a92512d1a4e498e20653b4693926067614ed1ac2939a912d1a4e6d35b46939aa4974d5e2d80380))))
noncomputable def U_20 : BT := (ns (ns (bq 32 0xb4649819d35793662b4649819d35791f365c6d19260674d5e4d8d8719260674d5e4d8da629260674d5e4d8d935dc6d19fe49819d35798ad19260674d5e408d271b4649819d351936335c6d1925d3579363698ad1925d357936364c771b46939260674d5e62b4649819d35793e62b466a924d6d19260674d5e4d98ad19260674d5e47cbc71b4649819d3579362edc6d19260674d5e4d8ba71b4649819d3579362e5c6d19260674d5e4d8b871b4649819d3579362ddc6d1b3c9ad1ae69335b46b9a28d6d1b3e889260653b469392606791d362b46939260674d9062b4649819d36418a62b469326b4690924d6d19262535b464988e0674d6e62b46c5a4e498195e2d80380) 0xb466a925d3579363640380 [] (bq 32 0x2d1ac249819d35790a71b46b09260674d5e425c6d1ac26a92512d1ac09ab0a924981912d1ac24935b4649819f674d4ed1ac249819ba53b4649819d36395e62b46b09260674d4ed19260674d5e5198ad1925f674d5e53b4649819d351936409c6d19260674d8d5790071b46a726b46a69260674d5e3fdc6d1ac09ab0a9249819d3578fe71b46b0925d3579363ddc6d1ac26a92512d1ac249819d34d8f471b4649819d3635363c9c6d19260674d5e4d98ad19260674d5e47cdb71b46939260674d5e62b46c49260644b466d26b466a924d6d19260674d5e4d98ad19260674d5e47cda71b46939260674d5e62b46c592606579363640380)) 0xb46b09260674d5e4740380 [] (ns (bq 32 0xb46b09260674d5462b46b09260674d4c62b4649819d35794a62b46498198e5794862b46498198d5794762b46b09aa4944b46b026b445eb0a924981912d1ac2497d9d353b46b0926066e94ed19260674d8e53b4649819d36354ea49260674d5e5193671b46b09260674d5e4cdc6d1ac249819d35793271b46b09260674d5e4c1c6d1ac249819d35792f71b46b09260674d5e4b1c6d1ac249819d35792a71b46b09260674d6e62b46b09aa4944b46b026b46a726b46a626ac2a49260644b46b0925f674d4ed1ac249819ba53b4649819d36394ed19260674d8d53b4649819d36315e62b46b09260674d4647c0380) 0xb46b09260674d5b4d80380 [] (ns (bq 32 0x2d1ac24980912d1ac24980512d1ac09ad1a9c9ad117ac2a4924d6a4926067d912d1a9a497d5d353b46b0926067314ed1ac249819be53b46b09aa4944b46b026b445eb0a924981912d1ac24935b4649819f644a9249818d6d1925f674dba53b466a924d6d19260935b4649819d36394ed19aa4935b464982cd6d19260674d8d53b4649819d36314ed1ac20674d8353b46b0819d36094ed1ac24974d7d53b464974d8e44b464974d8d5e54ed1ac2498196753b46b0926065955e4d80380) 0xb46b09260374d5e4d80380 [] (bq 7 0xb46a226b4681924d6d1ac24835b46b026b46a9914d6d19262735b46498520674d5e4d80380))))
noncomputable def U_21 : BT := (ns (bq 32 0xb46a726b46a626ac2a49a8d6d1ac26435b46b026b46a6980d6d1ac25492512d1ac26a8f112d1ac24984912d1ac24984112d1ac24983112d1ac24982d12d1ac24982512d1ac26f35b46b0974d6d1ac25c35b46b096cd6d117acab026b46af26b46ae26b46ac26b46ab26b46aa26b46a926b46a826b46a726b46a626b46a526ac05ea717a9aa49260674d5e4d80380) 0xb46b09aa4974d5e4d80380 [] (ns (bq 32 0x2d1ac28835b46b09fe4944b46b026b46a79261c8194ed1ac293925f674d8ad1ac293926066e98ad1ac249819d36dd8ad1ac249819d36d58ad1ac249819d36d18ad1a4e49819d36398ad1a4e49819d36358ad1ac249819d36295e71b46b0a4e49819d3519c6d1ac249819d35794371b46b09260674d5e4f9c6d1ac249819d353b4649819d36355e4edc6d1ae6b035b46b9a9a498194ed1ac249819e474d8ad1ac249819d36418ad1af249819d36358ad1ac249819d35b98ad1b149ad1b109ad1b02b035b46c0a9a4944b46b0926388194ed1b089ad1af2b035b46b0a4e6a44b46b09b64974d5e4d80380) 0xb46a6a2a49819d35780380 [] (bq 27 0x249819d3579362f18a939260674d5e539260674d5e4f94e6a9249a4d179245e3c819d357936539260674d5e47d4e498195e4d916539260674d5e348b6629260674d5e4d8a862925d3579362d87c629260674d5e4d94e498195e4d8b61498ad19260674d5e539260674d5e4d94e49819d3578b60dc17719260674d5e4d8b6055c6d19260674d5e0dc0e01202d1ac2939aa4953b46b0a4e6a44b46b026b46a726b46a626ac2a4a4cd6d1ac29035b46b0a2a49819d35780380)))
noncomputable def U_22 : BT := (ns (bq 32 0xb46498195e4d94ed192606578b61498ad19260674d5e13d8ad19260674d5e0dc3771b4649819d35793662b4649819d35791f62b4649819d3578b662b4649819d3578a862b4649819d3578370c5c6d19260674d5e4d98ad192606579364598ad192606579362d98ad19260674d5e53b46498195e4d94ed192606578b60dc2d71b4649819d35793662b4649819d3578370adc6d19260674d5e2d82a71b4649819d35793609dc6d1925d3579362d98ad174d5e4d8b61a42571b4649819d35793608dc6d192606579362d81e71b464974d5e4d8b662b464974d5e4d84f06dc6d192606579362d81a71b464974d5e4d8b662b4649819d35794ed1925d35793653b464974d5e2d837065c6b517ac249819d35793605c0480) 0xb4649819d3578520dc0480 [] (bq 9 0x2d19260674d5e23d8ad19260674d5e53b464974d5e4d94ed1925d3578b61f18ad19260674d5e53b464974d5e4d94ed1925d3578b61cd8ad19260674d5e53b460674d5e2d8690dc0480))
noncomputable def U_23 : BT := (ns (bq 32 0x2d19fc9ad19249ad18f20674d1249819d37155e53b46498195e53d3662b4649819d35791f62b4649819d35794ed192606579364598ad19260674d5e4398ad19260674d5e53b464974d5e4d8f262b4649819d35794ed1925d3579363bd8ad19260674d5e39d8ad19260674d5e3958ad19260674d5e3498ad19260674d5e53b4649819d34d8cd62b466a924d6d19fc9ad19249ad18f20635b46067bdd3449260674dc55794ed1926065794f53b46498195e4594ed1925d3578f253b464974d5e3bd4ed19260674ccd2d98ad19260674d5e2a18ad19260674d5e53b46498195e4d8950dc0480) 0xb466a925d3579360dc0480 [] (bq 9 0xb4649819d367d4ed19260674d9b53b4649819d365d4ed19260674d9653b4649819d35c14ed19260674d6f53b4649819d35795e62b4649819d35795562b4649819d35794f0dc0480))
noncomputable def U_24 : BT := (ns (bq 32 0x2d1819d3578b61a44671b464974d5e4d8b6105c70117bf45efc17bdc5ef217bb05ee717b885ed1b449ad1b089ad1af09ad1ad49ad1ac09ad1a4c9ad19fc9ad19d89ad19a89ad19264935b46498f0d6d19263935b46498c4d6d19262535b4649858d6d19260681912d1926067f112d1926067bd12d19260679912d19260677d12d19260674dd353b4649819d37155e0dc0480) 0xb4649819d3578b61180480 [] (bq 9 0xb4649819d34d8cd62b46498194f4d8b662b464974d5e4d87c62b464974d5e4d87362b46498195e4d85213dc6d19260674d5e4d84e71b4649819d35793662b46498195e4d8b662b46498195e4d84f1300480))
noncomputable def U_25 : BT := (ns (bq 32 0x2d1a7c9ad19249ad18f20635b46067bcd649819c55793653b46498195e47d4ed19255e4d8f253b4649579363bd4ed192606578d253b464981936334b662b46498195e4d8a862b46498195e4d89562b4649818d6d1925d35793653b4649579362d87c62b464974d5e4d94ed19255e4d8b61cd8ad18195e4d8b61a45271b4649819d357936145c6d1a4e49819d35798ad192631819d353b466a924d6d1a709ad19249ad18f20674d1249819d37155e53b4649819d344b46498195e53d3662b4649819d35791f62b46498195e4d91662b4649819d34d90e62b464974d5e4d8f213c0480) 0xb466a9255e4d8b61480480 [] (bq 9 0x249819d371512d19260669d12d19260667d5e53b46498195e53d3662b4649819d35791f62b46498195e4d91662b4649819d3578d262b4649819d34d8cd62b469392606578b61480480))
noncomputable def U_26 : BT := (ns (bq 32 0xb46495794f4d94ed1925d35791f53b4649579364594ed1925d34d8cd2d98ad1925d3579362a07371b4649819d35793662b464974d5e4d8b662b464974d5e4d8731bdc6d1819d3579362d86a71b46b0819d35793662b4693819d35794ed19a89ad1819d357912d18195e53d3653b460674d5e47d4ed18195e4d9162d98ad174d5e4d8b61f06971b460674d5e4d8b61a1c6d1925d3579362d86271b464974d5e4d8b6175c6d19260674d5e4d98ad1819d3579361a45971b4649819d357936161c6d19260674d5e4d85671b4649819d357936155c6d1a4e49819d35798ad1b089ad1ac24981912d19aa4935b469f26b464926b463c819d3579361480480) 0xb45ef74d5e4d8b61cc0480 [] (bq 9 0x2d1925d3579362a18ad19255e4d8b62547c71b460674d5e4d8b61d5c6d1ad49ad1ac24974d5e4d98ad1a4e4974d5e53b46b126b464926b463c74d5e4d8b61cc0480))
noncomputable def U_27 : BT := (ns (bq 32 0x2d19260674d5e4d98ad19260674d5e2d89e71b4649819d3578b6269c649819d3579362d89671b46b526b46b09260644b4649819a75793662b4693926065794ed19aa4935b4649818d649819c55793653b46498195e47d4ed19255e4d8f253b46498195e3494ed1926064d8cd2d98ad192606579362a09571b464974d5e4d8b624dc6d19260674d5e4d88a71b4649819d35793621dc6d19260674d5e4d88671b46b0925d344b464974da75793662b4693925d35794ee417b464926b463c26b45ef74cd64974dc557912d19255e53d3653b464974d5e47d4ed19255e4d91653b464974d5e348b61f00480) 0xb46939260674d5e2780480 [] (bq 9 0x249819d37155e53b46498195e53d3662b4649819d35791f62b46498195e4d91662b464974d5e4d8f262b4649819d3578d262b4649819d34d8cd2a1c6d19260674d5e4d8a271b4649819d3579362840480))
noncomputable def U_28 : BT := (ns (bq 32 0x2d1a4e0674d5e53b46bc819d34d8e762b464974d5e4d8dd62b464974d5e4d8dc62b46498195e4d8d462b4649819d3578d362b46c59260644b466a924d6d19260674d1249819d37155e53b46498195e4594ed1925d3578ef3498ad19260674d5e3458ad192606579363418ad1a4e49819d353b46c49260644b466d26b466a924d6d19260674d12d19260653d3653b4649819d347d4ed1926064d91653b464974d363c94ed19260674cd2334b671b4649819d3579362d5c6d19260674d5e4d8b371b4649819d3579362c9c6d19260674d5e4d8af71b4649819d3579362b5c6d1a4e49819d35798ad19aa4935b4649819d3579362a00480) 0xb464974d5e4d8ed2d80480 [] (bq 9 0xb4649579364594ed1925d34d90e3c98ad1925d3579363c18ad1a4e4974d5e53b464926b463c74d5e44b46495794f4d94ed1926065791653b464974d5e438ef2d80480))
noncomputable def U_29 : BT := (ns (bq 32 0x2f717bc85eec17b4649269263c818d649819fc74d1249819d37155e53b46498195e53d1f62b4649819d35791d62b46939260644b4649819df44b4649819705794ed19aa4935b464926b463c818d6d1819ef35926067155e4d94ed1926065791f4598ad19260674d3644d8ad19260674d5e4458ad192606579364318ad19260674d5e4258ad19260674d5e4098ad1925d3579363dd8ad19aa4935b4649819d344b464974d5e4d8f462b4693925d35794ed1925d35794353b464926b463c74d5e44b46495794f4d8f22d80480) 0xb466a925d35791f2d80480 [] (bq 9 0x2d1926065554f53b4649819d35193662b4649819d35793362b4649819d35793262b4649819d35793062b4649819d35792f62b4649819d35792c62b4649819d35792a62b4649819d35b91f2d80480))
noncomputable def U_30 : BT := (ns (bq 32 0x249819e33592606771d344b4649819d044b4649819cc44b4649819cb44b4649819ca44b4649819c9449aa492692637269260674dc544b4649819c044b4649819bf44b4649819bd44b4649819ba44b4649819ae44b4649819ad44b464974da244b464974da144926067159f44b460674d8344b460674d8244b464974d7d44b46498196744b4649819655794ed19260674d5b53b4649819d35614e3c819d35795553b4649819d35514ed1af24981912d19aa4935b464926b463c8195e53d362d80480) 0xb46497b1d3579362d80480 [] (bq 9 0xb4649800d6d1925fa35b46497e4d6d1925f635b46067c8d6d1819f135b46067c0d6d1819ef35b46067b9d3579362d80480))
noncomputable def U_31 : BT := (ns (bq 32 0xb464982cd6d19260935b46b126b469f26b469c26b467f26b464d26bd85ef017bac5ee417b8c5ee117b505ed117afc5eb817ac85ea417a224926b464826b464526b464326b464226b464126b464026b463c2692636269262e2692622818d6d19260335b4649809d3579362d80480) 0xb4649831d3579362d80480 [] (bq 9 0x2d19909ad19809ad19749ad19709ad19524935b466a26b46608f0d6d19263735b4649849d3579362d80480))
noncomputable def U_32 : BT := (ns (bq 32 0xb468a8f0d6d19261c81912d1a4e497e512d1872067bdd353a4e49819d37154ed19260674db753b4649819d36d54ed19260674db453b4693926066b94ed1a4e0674d9b53b4649819d36295e62b4693926065794f62b4649819d35794362b4649819d35793e62b4649819d35793b62b46b9924d6d1ae63c35b46498b60644b462d819ef44b4649819e474d4e49819e474dc553b4649819d36414ed19260674d6e53b46c526b46c426b46c026b4671924d6d1b023c35b46498e20644b46b126b467526b466d925d3579362d80480) 0xb46749260674d5e2d80480 [] (bq 9 0xb4649819d3579362f1c6d1a4e6a92512d1a4c9ad1a409ad1a289ad117a4e8826b467f26b46769260674d5e2d80480))
noncomputable def U_33 : BT := (ns (bq 32 0x2d19261235b4649819d369d4ed19260674da653b4649819d363d4ed19260674d8e53b4649819d36355e62b46b0926065794f62b46b09260674d4ed19260674d5e5193671b46b526b46b09260674d4ed19260674da75791f71b46b526b46b09260644b4649819a757936459c6d1ad649819d35798ad19260674d5e4d90971b46b09260674d5e62b4649819d357936409c6d19260674d5e4d8fc71b4649819d3579363edc6d1ac24974d5e4d8f271b46b0925d3579363bdc6d19260674d5e4d8da71b4649819d357936365c6d1ad49ad1ac249819d353b4649819d369d5e62b4649819d3578d9349c6d1ad49ad1ac249819d353b4649819d369d363340480) 0xb466a925d369d5e4d80480 [] (bq 9 0xb464984a0644b46b0925f644b46a7819ef74d4eb09260674dc553b46b59260644b4649819d36f54ed1ac24981912d19260674dba53b4649819d36a15e4d80480))
noncomputable def U_34 : BT := (ns (bq 32 0xb4649819d35793613dc6d19260674d5e4d98ad19260674d5e2d837719260674d5e4d8b605c0580b46b526b46b0a4e49819d362b46939260674d4ed19260674db469d5e71b46b626b46b526b46b09aa4944b46b626b46b526b46b426b46b326b445eb5ac89ad1ac09ad1ab49ad1a9c9ad1a989ad117ac2a426b469f26b469c26b467f26b467626b467226b467126b466f924d6d1a9a3c35b46498aa0674d5e4d80480) 0xb46498195e4d8b61480580 [] (bq 5 0xb46498195e4d8b6255c6d1925d3579362d87c71b464974d5e4d8b61cdc6d1819d3579362d86971b4649819d3579361480580))
noncomputable def U_35 : BT := (ns (bq 32 0xb4649819d3579362d81281b4649819d3579362d81181b4649819d3579362d81081b4649819d3579362d80f81b4649819d3579362d9cad19260674d5e2d83703a06d19260674d5e4d8b672b464974d5e4d8b61f00d81b4649819d3579362d80c81b4649819d3579362d80b81b4649819d3579362d80a81b4649819d3579362d80981b4649819d3579362d80881b4649819d3579362d80781b4649819d3579362d80001242d19260674d5e4d8b601a02d1ad49ad1ac249819d353b4649819d369d5e4d9c6d1a4e49819d35798ad19aa4935b464926b463c818d6d1819ef74d1249819d37155e53b46498195e53d3662b4649819d35791f62b46498195e4d91662b464974d5e4d8f262b464974d5e4d8ef62b4649819d3578d262b4649819d34d8cd2d80580) 0x2d19260674d5e4d8b604c0490 [] (bq 30 0xb4649819d3579362d82a81b4649819d3579362d82881b46b09260674d5e4d9cad19260674d5e4d8b609e06d19260674d5e4d8b672b464974d5e4d8b61a42581b4649819d3579362d82381b4649819d3579362d82281b4649819d3579362d82181b4649819d3579362d82081b4649819d3579362d81e81b4649819d3579362d9cad1925d3579362d87c06e06d19260674d5e4d8b606a06d19260674d5e4d8b672b464974d5e4d8b61f1cad19260674d5e2d83706606d1ac249819d35793672b4649819d3579362f1cad1a4e49819d35798ed19260674d5e4f98ed19aa4936b4649819d35793663b4649819d35791f2d9cad19260674d5e4d8a872b464974d5e4d8b61f1cad19260674d5e2d83705e06d19260674d5e4d8b605a06d19260674d5e4d8b605606d19260674d5e4d8b60500490))
noncomputable def U_36 : BT := (ns (ns (bq 32 0xb466a924dad19260674d5e4d98ed19260674d5e47d8ed19260674d5e4598ed19260674d5e4398ed19260674d5e3c98ed19260674d5e3bd8ed19260674d5e39d8ed19260674d5e3958ed19260674d5e3498ed19260674d5e3358ed19260674d5e2d8b672b4649819d3578b62a1cad19260674d5e2d89572b4649819d3578b623dcad19260674d5e4d98ed19260674d5e54b464974d5e4d8b61f1cad19260674d5e2d87372b4649819d3578b61a5cad19260674d5e2d85272b4649819d35793663b4649819d3578b613dcad19260674d5e2d8370de06d19260674d5e4d98ed19260674d5e47cb672b4649819d3578b62a1cad19260674d5e2d8370c606d19260674d5e4d8b672b4649819d3578b60dc2d81b4649819d3579362d9cad19260674d5e2d8370ac0490) 0x2d19260674d5e53cb60dc0490 [] (bq 32 0x2e218b46d127b46c227b46bc27b46b527b46b027b469327b467f27b467627b466a27b4649924dad19263c36b46498e4dad19263136b4649894dad19261636b464981a0645b4649819fc45b4649819ef45b4649819e645b4649819df45b4649819d374d52d19260674dc554b4649819d369d52d19260674d9f54b4649819d366d52d19260674d9754b4649819d365952d19260674d7054b4649819d35bd52d19260674d5e5798ed19260674d5e554b60dc0490)) 0x2e7b4649819d3578b60dc0490 [] (ns (bq 32 0xb4649819d357936255cad19260674d5e4d98ed1925d3579362d87c72b46498195e4d8b61cc5281b4649819d3579362d85181b46b09260674d5e4d9cad19260674d5e4d8cd72b46939260674d5e63bded1924dad192631819d354b4649819d365952d19aa4936b4649819d357952d19260674d4f4d98ed19260674d5e47d8ed19260674d364398ed19260674d3639cb672b4649819d3579362a1cad1925d3579362d87c13e06d19260674d5e4d8b613a06d19260674d5e4d8b613206d19260674d5e4d8b672b4649819d3578b61a44681b4649819d3579362d84181b46b09260674d5e4d9cad19260674d5e4d8d272c0462fd18bf062f718bc862ecb4649819d3578b60dc0490) 0x2d19260674d5e4d8a81480490 [] (bq 6 0xb4649819d345b4649819a745b46498199b57952d1926065794f4d98ed19260674d5e47d8ed19260657936458b61480490)))
noncomputable def U_37 : BT := (ns (ns (bq 32 0x2d19260674d5e4d98ed19260674d5e47cb672b464974d5e4d8b61f07381b4649819d3579362d87281b4649819d3579362d86f81b4649819d3579362d86e81b4649819d3579362d86d81b4649819d3579362d86c81b4649819d3579362d86b81b4649819d3579362d86a81b46b09260674d5e4d9cad1a4e49819d35798ed19aa4936b4649819d35793663b4649819d35791f2d9cad1925d3579362d87c1a606d19260674d5e4d8b61a206d19260674d5e4d8b619a06d19260674d5e4d8b618e06d19aa4936b4649819d3579362d86281b4649819d3579362d85f81b4649819d3579362d85d81b4649819d3579362d9cad19260674d5e4d86916606d19260674d705793672b4649819d3579362d85881b4649819d3579362d85681b4649819d3579362d85581b46b09260674d5e4d9cad1a4e49819d35798efcb46498195e4d8b61480490) 0x2d19aa4974d5e4d8b61cc0490 [] (bq 32 0xb464974d8145b464974d7f45b464974d7045b464974d5e57952d1925d35795554b464974d5e53d52d1925d3579364d98ed19260674d5e54b464974d5e4d91f63b464974d5e4d91663b464974d5e4d90e63b464974d5e4d8f263b464974d5e4d8ef63b464974d5e4d8e763b464974d5e4d8e563b464974d5e4d8d263b464974d5e4d8cd63b464974d5e4d8b62d9cad19260674d5e4d98ed1925d3579362d8a872b464974d5e4d8b6255cad1925d3579362d88f72b464974d5e4d8b61f07c81b4649819d3579362d87981b4649819d3579362d9cad1925d3579362d87c1e206d19260674d5e4d8b672b464974d5e4d8b61f07681b4649819d3579362d87581b4649819d3579362d87481b46b09260674d5e4d9cad1a4e49819d3578b61cc0490)) 0x2d1925d36595e4d8b61f00490 [] (ns (bq 32 0x2fd18bf062f718bc862ec18b9c62e418b46d127b46c227b46bc27b46b527b46b027b469327b466a27b465427b4649924dad19263c36b46498e4dad19263136b4649894dad19260636b46497f0dad1925ef36b46497b0dad1925e636b464977cdad1925d374d16d1925d371516d1925d369d16d1925d367d16d1925d366d16d1925d365d5e4d8b61f00490) 0x301b464974d5e4d8b61f00490 [] (bq 6 0x2d19260674d5e4d8b622a06d19260674d5e4d8b621e06d192625819d35793672b4649819d3579362d88681b46b09260674d5e4d9cad1a4e49819d3578b61f00490)))
noncomputable def U_38 : BT := (ns (ns (bq 32 0x2498f20636926067f1d3459260674dc55793663b4649819d35791f2d8a881b4649819d3579362d8a281b4649819d3579362d8a181b46939260674d5e63b4649819d3579362d89e81b4649819d3579362d89a81b4649819d3579362d89781b4649819d3579362d89681b46b09260674d5e4d9cad1a4e49819d35798ed19aa4936b4649819d35793663b4649819d35791f2d89581b4649819d3579362d89481b466a924dad19260674d5e4d8b624e06d19260674d5e4d8b624606d19260674d5e4d8b624206d1ac249819d35793672b46939260674d52d19260674d8a5798ed19260674d9054b466a27b4664924dad19260674d16d1819d366d5e4d98ed19260674d5e47cb623e06d19260674d5e4d8b623a06d19260674d5e4d8b62340490) 0x2d19260674d5e4d8b62a00490 [] (bq 32 0x2d19260674d5e4d8cb72b4649819d357936329cad19260674d5e4d8c972b4649819d357936319cad19260674d5e4d8c572b4649819d357936311cad19260674d5e4d8c372b4649819d357936309cad19260674d5e4d8c172b4649819d357936301cad19260674d5e4d8bf72b4649819d3579362f9cad19260674d5e4d8bd72b4649819d3579362f1cad1a4e49819d35798ed19aa4936b4649819d35793663b4649819d35791f2d8b681bded19260674d5e4d9cad19260674d5e4d8b62d606d19260674d5e4d8b62ce06fcb4649819d35793672b4649819d3579362d8b281b9ed19260674d5e4d9cad19260674d5e4d8b62be06d19260674d5e4d8b62b606d1ac249819d35793672b46939260674d5e63b466a924daf718bc862ec9260674d5e4d8b62a00490)) 0x2d19260674d5e4d8cc2d80490 [] (ns (bq 32 0x2d19260674d5e4d8e472b4649819d35793638dcad19260674d5e4d8e272b4649819d35793663b4649819d35791f385cad19260674d5e4d8e072b4649819d35793637dcad19260674d5e4d8dd72b4649819d357936371cad19260674d5e4d8da72b4649819d357936365cad19260674d5e4d8d572b4649819d357936351cad19260674d5e4d98ed19260674d5e47cd372b46939260674d5e63b46c59260645b466a924dad19260674d5e4d98ed19260674d5e47d8ed19260657936458d272b4649819d357936345cad19260674d5e4d8d072b4649819d357936339cad1a4e49819d35798ed1b124981916d19b49ed19aa4936b4649819d357952d1926065794f4d98ed19260674d5e47d8ed1925d3579363c8cd2d80490) 0x2d19260674d5e47ce52d80490 [] (bq 6 0x2d19260674d363c8e772b4649819d357936399cad1a4e49819d35798ed19aa4936b4649824dad19260674d5e4d8e52d80490)))
noncomputable def U_39 : BT := (ns (ns (bq 32 0xb46498c60674d52d19260674d9654b466a924dad19263936b4649818dad1925fc74d5e54b4649819d353d3663b4649819d35791f63b4649819d34d90e3c9cad19260674d5e4d8f172b466a924dad19260674d5e4d8f072b4693924dad192625819d35798ed19aa4936b4649819d35793663b4649819d35791f63b4649819d35791663b464974d5e4d8f23bdcad19260674d5e4d98ed19260674d5e47cee72b4649819d3579363b5cad19260674d5e4d8ec72b4649819d3579363adcad19260674d5e4d8e872b46939260674d5e63b4649819d35793b63b46bc9260674d52d19aa4936b464982cdad19249ed18f20674d5e4d8e72d80490) 0x2f7b4649819d34d8f22d80490 [] (bq 32 0xb4649819d357952d1926065794f4d98ed19260674d5e47d1672b4649819d35793663b4649819d35791f455cad192625819d354b4649819d35793644dcad19260674d5e4d91172b46939260674d5e63b4649819d357936441cad19260674d5e4d90f72b46939260674d5e63b46bc9260674d52d19aa4936b4649819d35793663b4649819d35791f439cad19260674d5e4d98ed19260674d5e47d0d72b4649819d357936431cad1ad649819d35798ed19260674d5e4d90972b46b09260674d5e63b4649819d357936409cad19260674d5e4d8fc72b4649819d3579363edcad19260674d16d1925d35c15e4d8f772b466a9260674d52d19aa4936b4649819d3579363d1cad1a4e49819d35798ed19260674d5e50cf22d80490)) 0x2d19aa4974d5e4d9162d80490 [] (ns (bq 32 0x2d19262336b464981a0645b4649819fc45b4649819ef45b4649819e645b4649819df45b4649819de45b4649819d374d52d19260674dc554b4649819d369d52d19260674d9f54b4649819d366d52d19260674d9754b4649819d365952d19260674d9454b4649819d35c152d19260674d6e54b4649819d35795e63b4649819d35795563b4649819d35794f63b4649819d35b952d19aa4936b4649819d35793663b4649819d35791f47dcad19260674d5e4d91e72b46498e60674d5e63b4649819d357936475cad19260674d5e4d91772b46939260645b4649819df74d52d19260674d705798efcb46498195e4d9162d80490) 0x2d192625819d35791f2d80490 [] (bq 6 0xb469027b466a27b4649924dad19263c36b46498e4dad192631819d35791f2d80490)))
noncomputable def U_40 : BT := (ns (ns (bq 32 0x2d19260674d5e52d8ed1ac249819d354b4649819d35794663b4649819d35794363b4649819d35793e63b4649819d35793b63b466a924dad19260674d5e4d93672bf6d19260674d5e63b4649819d3579364cdcafcb4649819d35798ed19260674d5e4d93272b4649819d36595e63b4649819d3579364c1caf7b4649819d35798ed19260674d5e4d92f72bcad19260674d5e63b4649819d3579364b1cae7b4649819d35798ed19260674d5e4d92a72c0462fd18bf062f718bc862ec18b9c62d1b449ed1b089ed1af09ed1ad49ed1ac249819d35791f2d80490) 0x2d19260674d5e539362d80490 [] (bq 32 0xb4649819d345b46498199745b46498197059d52d19260674d16d1926066596554b4649819d358d52d19260674d6154b4649819d357d52d19aa4936b4649819d35795e63b4649819d35795c63bf2d19260674d52d19260674d5e56d8ed19260674d5e5698ed19260674d5e5618ed19260674d5e55d8ef7b4649819d354b466a924dad19260674d5e5558ed192639819d354b4649819d35795463b4649819d35795263b4649819d35795063b46bc9260645b4649819e674d52d19260674d7054b46c2924dad19263981916d19aa4936b4649819d345b4649819c557952d19260674d5553d362d80490)) 0x2d19260674d68579362d80490 [] (ns (bq 32 0xb466a924dad19260674d9654b4649819d365552d19260674d9454b4649819d364d52d19260674d9254b4649819d364552d19260674d9054b4649819d363d52d19260674d8e54b4649819d363552d19260674d8b54b4649819d362952d19260674d8354b4649819d360952d19260674d8154b4649819d35fd52d19260674d16d1925d365d16d1925d36597d54b4649819d35e152d19260674d7654b4649819d35c952d19260674d7154b466a924dad19260674d7054b4649819d35bd52d19260674d6e54b4649819d35b552d19260674d6c54b4649819d35ad52d19260674d6a579362d80490) 0x2d19260674d97579362d80490 [] (bq 6 0x2d19249ed18f20674d9b54b4649819d366952d19260674d9954b4649819d366152d19aa4974d97579362d80490)))
noncomputable def U_41 : BT := (ns (ns (bq 32 0xb4649819d372552fcb464981916d19aa4936b4649819d371552d19260674dc454b4649819d370d52d19260674dc054b4649819d36fd52d19260674dbd54b46b09260645b4649819d36e952d19260674db754b4649819d36d552d19260674db454b4649819d36b952d19260674dad54b4649819d36a152d19aa4936b4649848dad19260674da754b4649819d369952d19260674da254b4649819d368552d19aa4936b4649819d368152d19aa4936b4649818dad1925fc74d9f54b4649819d367952d19260674d9d54b4649819d367152d19aa4974d9b579362d80490) 0x2d19260674dca579362d80490 [] (bq 32 0xb4649819f645b4649819f245b4649819f145b4649819f045b466a924dad1926067bd16d1926067b916d1926067b516d1926067b116d1926067a916d1926067a516d1926067a116d19aa4936b4649819e645b4649819e545b4649819e445b4649819e345b4649819e145b466a924dad19260677d16d19260677916d19260677516d19260677116d19260676d16d19260676916d19260675116d19aa4936b4649819d374d52d19260674dd054bded19260645b4649819d373152d19260674dcb579362d80490)) 0x2d1ac2497d9d3579362d80490 [] (ns (bq 32 0x2d19262e36b46498b4dad19262b36b46498a8dad19262836b4649894dad19262436b464988cdad19262236b4649880dad19261c36b464985cdad19261636b4649848dad19260d36b4649830dad19260b36b4649824dad19260681916d19260681116fcb464936b464981a0345bcad1924dad19260680916f7b464936b464981a0145b464981a0045b466a924dad1926067f116d1926067e916d1926067e516d1926067e1d3579362d80490) 0x2d19262f819d3579362d80490 [] (bq 6 0xb46498e0dad19263736b46498d8dad19263336b46498c4dad192630819d3579362d80490)))
noncomputable def U_42 : BT := (ns (ns (bq 32 0xb467627b467527b467427b467227b467127b466f27b466d27b466b27b466a27b466827b466427b466027b465f27b465d27b465c27b465b27b465927b465527b465427b464d27b4649924dafcb449ed19264836bded127b4649914dad19264336b4649908dad19264136b4649900dad19263c36b46498ecdad19263a819d3579362d80490) 0x2d19fe49819d3579362d80490 [] (bq 32 0x2d1b009ed1afc9ed1af89ed1af49ed1af09ed1aec9ed1ae49ed1ae09ed1adc9ed1ad89ed1ad49ed1ad09ed1acc9ed118ad6b227b46b127b46b027b46ad27b46a727b46a627b4462b0a909ed1a7c9ed1a709ed1a649ed1a549ed1a4c9ed1a409ed1a289ed1a209ed1a189ed1a1649819d3579362d80490)) 0x2d1b0649819d3579362d80490 [] (ns (bq 32 0x2f518bcc62f218bc462f018bbc62ed18bb062eb18ba862e818b9c62e618b9462e418b8c62e218b8462de18b7062d918b5862d418b4c62d1b449ed1b409ed1b349ed1b2c9ed1b209ed1b149ed1b109ed1b0a49819d3579362d80490) 0x2f6b4649819d3579362d80490 [] (bq 6 0xbf062fb18be862f918be062f7b4649819d3579362d80490)))
noncomputable def U_43 : BT := (ns (ns (bq 32 0xbf2d19263981952d192638819fc54c0462ff18bf462fc18bdc62f218bb062e718b46d127b46cb27b46c227b46be27b46bc27b46b627b46b527b46b027b469927b469327b466a9a8dad19aa5f36b466a9264945b466a27b46609263c45b466a9263945b466a9263145b466a9262545c04630018bfc62feb4649819d3579362d80490) 0x2d1b02498f206579362d80490 [] (bq 32 0x2d1a4e49819fc54b4693926067e552d1a4e4936b4649872067bd52d1a4e49819e654b4693924dad192625819df54b46939260674dd363b46939260674dc563b46939260674dae63b46939260674d52d19260674db469d8ed1a4e49819d354b4649819d36d59f63b46939260674d52d19260674db766d8ed1a4e49819d365d8ed1a4e49819d36598ed1a4e4936b46498960674d7063b46939260674d5e579cad1a4e49819d35795572b46939260674d5e53dcaf7b46bc92516d1ae6498f116d1af2498c60654b46498b6067bd52f7b4649819e674d8ed192606791d37158ed1af249819d36598ef7b4649819d35c18efcb46c292606579362d80490)) 0x2d1a4e4981a0674d5e2d80490 [] (ns (bq 32 0x2d19260674d8d5793639e06d1ac249819d354b4649819d36395e4d8e581b46b09260674d5e4d9cad19260674d5e4d8d934a06d1ac249819d35793672b4649819d357936368cd81c0462fe18bf462fc18bdc62f218bb062e718b46d127b46d027b46c827b46c227b46bc27b46b527b46b027b469927b4693a4cdad1a4e8836b46939a8dad1a4e4992516d1a4c9ed1a2a498f116d1a4e498e516d1a4e498c516d1a4e498960674d5e2d80490) 0x2d1ac249819d35793639c0490 [] (bq 6 0x2d1ac249819d35793647e06d1ac249819d35793645a06d1ac249819d35793643a06d1ac249819d35793640a06d1ac249819d3579363ca06d1ac249819d3579363bc0490)))
noncomputable def U_44 : BT := (ns (bq 32 0xb46b627b46b527b46b0ac0dad1ac2a436b46b0a4cdad1ac26a36b46b09264945b46b027b46a69263c45b46b09263945b46b09263145b46b09262545b46b09260681952d1ac249819fc54b46b0926067d952d1ac09ed1a9e49819ef54b46b09260679952d1ac249819df54b46b09260674dd363b46b09260674dc563b46b09260674dba63b46b09260674da763b46b09260674d9f63b46b09260674d9b63b46b09260674d9763b46b09260674d9663b46b09260674d7063b46b09260674d5e579cad1ac249819d35795572b46b09260674d5e53dcad1ac249819d3579464d80490) 0x2d1af2b09260674d5e4d80490 [] (bq 28 0x2d19260674d5e4d91672b4649819d357936439cad19260674d5e4d8f272b4649819d3579363bdcad19260674d5e4d8e772b4649819d357936395cad19260674d5e4d8d272b4649819d357936335cad19260674d5e4d8b62da06d19260674d5e4d8b62a206d19260674d5e4d8b625606d19260674d5e4d8b623e06d19260674d5e4d8b61f206d19260674d5e4d8b61ce06d19260674d5e4d8b61a606d19260674d5e4d8b614a06d19260674d5e4d8b613e06d19260674d5e4d8b60de06d19260674d5e4d8b605c0590c0462fd18bf062f718bc862ec18b9c62d1b449ed1b0ab09260674d5e4d80490))
noncomputable def U_45 : BT := (bq 32 0x2f218bb062e718b46d127b46c227b46bc27b46b527b46b027b469327b466a27b4649924dad19263c36b46498e4dad19263136b4649894dad19260681916d1926067f116d1926067bd16d19260679916d19260677d16d19260674dd354b4649819d371552d19260674da754b4649819d367d52d19260674d9b54b4649819d365d52d19260674d9654b4649819d35c152d19260674d5e5798ed19260674d5e5558ed19260674d5e53d8ed19260674d5e4d9362d80590)
noncomputable def U_46 : BT := (bq 3 0x30118bf462fcb4649819d3579362d80590)

noncomputable def T_cert : BT := (ns (ns (ns (ns (ns U_0 0xb465074d5e0dc0360 [] U_1) 0x2d19260656d362280270 [] (ns U_2 0x2d1925d35782b0640370 [] (ns U_3 0x2d19fdd3578730dc0370 [] U_4))) 0x2d1926065955e0dc0370 [] (ns (ns U_5 0x2d19420674d5e0dc0370 [] (ns U_6 0x2d19254f4d8ef13c0370 [] U_7)) 0x288925d3578b61f00370 [] (ns U_8 0x249809d35791f2d80370 [] (ns U_9 0x2d19260674d5e4180370 [] U_10)))) 0x2d1a726a74d5e4d80370 [] (ns (ns (ns U_11 0x2d19260674d5e0dc0470 [] (ns U_12 0xb464974d5e5547c0dc0380 [] U_13)) 0xb4649819d3579430fc0380 [] (ns U_14 0xb46c49255e4d8b61f00380 [] (ns U_15 0xb4649819d35792f2d40380 [] U_16))) 0xbd649819d35791f2d80380 [] (ns (ns U_17 0xb4645805d3579362d80380 [] (ns U_18 0xb46b99160674d362d80380 [] U_19)) 0xb46c4a4e498195e2d80380 [] (ns U_20 0xb46a39260674d5e4d80380 [] (ns U_21 0x9260674da75793605c0480 [] U_22))))) 0xb46498195e2d8950dc0480 [] (ns (ns (ns (ns U_23 0xb4649819d369d5e0dc0480 [] (ns U_24 0xb464974d5e4d8ef13c0480 [] U_25)) 0xb4649819c5579361480480 [] (ns U_26 0xb464974d36334b61f00480 [] (ns U_27 0x926067f1d3579362a00480 [] U_28))) 0xb464974d5e47cf22d80480 [] (ns (ns U_29 0xb46067bd5e53d362d80480 [] (ns U_30 0xb4649805d3579362d80480 [] U_31)) 0xb466a925d3579362d80480 [] (ns U_32 0xb4649819d34d8da3340480 [] (ns U_33 0xb464985a0674d5e4d80480 [] U_34)))) 0xb4649819d3579362a00580 [] (ns (ns (ns U_35 0x2d1a4e49819d3578b60a80490 [] (ns U_36 0x2d19aa4974d5e4d8b61480490 [] U_37)) 0x2d192639819d3579362280490 [] (ns U_38 0x2d19260674d5e47ce72d80490 [] (ns U_39 0x2d1a4e49819d35791f2d80490 [] U_40))) 0x2d19260c74d9b579362d80490 [] (ns (ns U_41 0x2d192639819d3579362d80490 [] (ns U_42 0x2fdb4649819d3579362d80490 [] U_43)) 0x2d1ac249819d3579364d80490 [] (ns U_44 0x2d19260674d5e4d91f2d80590 [] (ns U_45 0x2f7b4649819d3579362d80590 [] U_46))))))
noncomputable def P_ (k : List ℕ) (h : List (ℕ × ℕ)) : Bool := stepOK M_ Y_ PD_ PM_ G_ T_cert k h
theorem c_0 : U_0.allB P_ = true := by decide +kernel
theorem c_1 : U_1.allB P_ = true := by decide +kernel
theorem c_2 : U_2.allB P_ = true := by decide +kernel
theorem c_3 : U_3.allB P_ = true := by decide +kernel
theorem c_4 : U_4.allB P_ = true := by decide +kernel
theorem c_5 : U_5.allB P_ = true := by decide +kernel
theorem c_6 : U_6.allB P_ = true := by decide +kernel
theorem c_7 : U_7.allB P_ = true := by decide +kernel
theorem c_8 : U_8.allB P_ = true := by decide +kernel
theorem c_9 : U_9.allB P_ = true := by decide +kernel
theorem c_10 : U_10.allB P_ = true := by decide +kernel
theorem c_11 : U_11.allB P_ = true := by decide +kernel
theorem c_12 : U_12.allB P_ = true := by decide +kernel
theorem c_13 : U_13.allB P_ = true := by decide +kernel
theorem c_14 : U_14.allB P_ = true := by decide +kernel
theorem c_15 : U_15.allB P_ = true := by decide +kernel
theorem c_16 : U_16.allB P_ = true := by decide +kernel
theorem c_17 : U_17.allB P_ = true := by decide +kernel
theorem c_18 : U_18.allB P_ = true := by decide +kernel
theorem c_19 : U_19.allB P_ = true := by decide +kernel
theorem c_20 : U_20.allB P_ = true := by decide +kernel
theorem c_21 : U_21.allB P_ = true := by decide +kernel
theorem c_22 : U_22.allB P_ = true := by decide +kernel
theorem c_23 : U_23.allB P_ = true := by decide +kernel
theorem c_24 : U_24.allB P_ = true := by decide +kernel
theorem c_25 : U_25.allB P_ = true := by decide +kernel
theorem c_26 : U_26.allB P_ = true := by decide +kernel
theorem c_27 : U_27.allB P_ = true := by decide +kernel
theorem c_28 : U_28.allB P_ = true := by decide +kernel
theorem c_29 : U_29.allB P_ = true := by decide +kernel
theorem c_30 : U_30.allB P_ = true := by decide +kernel
theorem c_31 : U_31.allB P_ = true := by decide +kernel
theorem c_32 : U_32.allB P_ = true := by decide +kernel
theorem c_33 : U_33.allB P_ = true := by decide +kernel
theorem c_34 : U_34.allB P_ = true := by decide +kernel
theorem c_35 : U_35.allB P_ = true := by decide +kernel
theorem c_36 : U_36.allB P_ = true := by decide +kernel
theorem c_37 : U_37.allB P_ = true := by decide +kernel
theorem c_38 : U_38.allB P_ = true := by decide +kernel
theorem c_39 : U_39.allB P_ = true := by decide +kernel
theorem c_40 : U_40.allB P_ = true := by decide +kernel
theorem c_41 : U_41.allB P_ = true := by decide +kernel
theorem c_42 : U_42.allB P_ = true := by decide +kernel
theorem c_43 : U_43.allB P_ = true := by decide +kernel
theorem c_44 : U_44.allB P_ = true := by decide +kernel
theorem c_45 : U_45.allB P_ = true := by decide +kernel
theorem c_46 : U_46.allB P_ = true := by decide +kernel
theorem s_0 : P_ (up (sk 0xb465074d5e0dc0360)) [] = true := by decide +kernel
theorem s_1 : P_ (up (sk 0x2d19260656d362280270)) [] = true := by decide +kernel
theorem s_2 : P_ (up (sk 0x2d1925d35782b0640370)) [] = true := by decide +kernel
theorem s_3 : P_ (up (sk 0x2d19fdd3578730dc0370)) [] = true := by decide +kernel
theorem s_4 : P_ (up (sk 0x2d1926065955e0dc0370)) [] = true := by decide +kernel
theorem s_5 : P_ (up (sk 0x2d19420674d5e0dc0370)) [] = true := by decide +kernel
theorem s_6 : P_ (up (sk 0x2d19254f4d8ef13c0370)) [] = true := by decide +kernel
theorem s_7 : P_ (up (sk 0x288925d3578b61f00370)) [] = true := by decide +kernel
theorem s_8 : P_ (up (sk 0x249809d35791f2d80370)) [] = true := by decide +kernel
theorem s_9 : P_ (up (sk 0x2d19260674d5e4180370)) [] = true := by decide +kernel
theorem s_10 : P_ (up (sk 0x2d1a726a74d5e4d80370)) [] = true := by decide +kernel
theorem s_11 : P_ (up (sk 0x2d19260674d5e0dc0470)) [] = true := by decide +kernel
theorem s_12 : P_ (up (sk 0xb464974d5e5547c0dc0380)) [] = true := by decide +kernel
theorem s_13 : P_ (up (sk 0xb4649819d3579430fc0380)) [] = true := by decide +kernel
theorem s_14 : P_ (up (sk 0xb46c49255e4d8b61f00380)) [] = true := by decide +kernel
theorem s_15 : P_ (up (sk 0xb4649819d35792f2d40380)) [] = true := by decide +kernel
theorem s_16 : P_ (up (sk 0xbd649819d35791f2d80380)) [] = true := by decide +kernel
theorem s_17 : P_ (up (sk 0xb4645805d3579362d80380)) [] = true := by decide +kernel
theorem s_18 : P_ (up (sk 0xb46b99160674d362d80380)) [] = true := by decide +kernel
theorem s_19 : P_ (up (sk 0xb46c4a4e498195e2d80380)) [] = true := by decide +kernel
theorem s_20 : P_ (up (sk 0xb46a39260674d5e4d80380)) [] = true := by decide +kernel
theorem s_21 : P_ (up (sk 0x9260674da75793605c0480)) [] = true := by decide +kernel
theorem s_22 : P_ (up (sk 0xb46498195e2d8950dc0480)) [] = true := by decide +kernel
theorem s_23 : P_ (up (sk 0xb4649819d369d5e0dc0480)) [] = true := by decide +kernel
theorem s_24 : P_ (up (sk 0xb464974d5e4d8ef13c0480)) [] = true := by decide +kernel
theorem s_25 : P_ (up (sk 0xb4649819c5579361480480)) [] = true := by decide +kernel
theorem s_26 : P_ (up (sk 0xb464974d36334b61f00480)) [] = true := by decide +kernel
theorem s_27 : P_ (up (sk 0x926067f1d3579362a00480)) [] = true := by decide +kernel
theorem s_28 : P_ (up (sk 0xb464974d5e47cf22d80480)) [] = true := by decide +kernel
theorem s_29 : P_ (up (sk 0xb46067bd5e53d362d80480)) [] = true := by decide +kernel
theorem s_30 : P_ (up (sk 0xb4649805d3579362d80480)) [] = true := by decide +kernel
theorem s_31 : P_ (up (sk 0xb466a925d3579362d80480)) [] = true := by decide +kernel
theorem s_32 : P_ (up (sk 0xb4649819d34d8da3340480)) [] = true := by decide +kernel
theorem s_33 : P_ (up (sk 0xb464985a0674d5e4d80480)) [] = true := by decide +kernel
theorem s_34 : P_ (up (sk 0xb4649819d3579362a00580)) [] = true := by decide +kernel
theorem s_35 : P_ (up (sk 0x2d1a4e49819d3578b60a80490)) [] = true := by decide +kernel
theorem s_36 : P_ (up (sk 0x2d19aa4974d5e4d8b61480490)) [] = true := by decide +kernel
theorem s_37 : P_ (up (sk 0x2d192639819d3579362280490)) [] = true := by decide +kernel
theorem s_38 : P_ (up (sk 0x2d19260674d5e47ce72d80490)) [] = true := by decide +kernel
theorem s_39 : P_ (up (sk 0x2d1a4e49819d35791f2d80490)) [] = true := by decide +kernel
theorem s_40 : P_ (up (sk 0x2d19260c74d9b579362d80490)) [] = true := by decide +kernel
theorem s_41 : P_ (up (sk 0x2d192639819d3579362d80490)) [] = true := by decide +kernel
theorem s_42 : P_ (up (sk 0x2fdb4649819d3579362d80490)) [] = true := by decide +kernel
theorem s_43 : P_ (up (sk 0x2d1ac249819d3579364d80490)) [] = true := by decide +kernel
theorem s_44 : P_ (up (sk 0x2d19260674d5e4d91f2d80590)) [] = true := by decide +kernel
theorem s_45 : P_ (up (sk 0x2f7b4649819d3579362d80590)) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hA_cert : T_cert.allB P_ = true := (allB_nd (allB_nd (allB_nd (allB_nd (allB_nd c_0 s_0 c_1) s_1 (allB_nd c_2 s_2 (allB_nd c_3 s_3 c_4))) s_4 (allB_nd (allB_nd c_5 s_5 (allB_nd c_6 s_6 c_7)) s_7 (allB_nd c_8 s_8 (allB_nd c_9 s_9 c_10)))) s_10 (allB_nd (allB_nd (allB_nd c_11 s_11 (allB_nd c_12 s_12 c_13)) s_13 (allB_nd c_14 s_14 (allB_nd c_15 s_15 c_16))) s_16 (allB_nd (allB_nd c_17 s_17 (allB_nd c_18 s_18 c_19)) s_19 (allB_nd c_20 s_20 (allB_nd c_21 s_21 c_22))))) s_22 (allB_nd (allB_nd (allB_nd (allB_nd c_23 s_23 (allB_nd c_24 s_24 c_25)) s_25 (allB_nd c_26 s_26 (allB_nd c_27 s_27 c_28))) s_28 (allB_nd (allB_nd c_29 s_29 (allB_nd c_30 s_30 c_31)) s_31 (allB_nd c_32 s_32 (allB_nd c_33 s_33 c_34)))) s_34 (allB_nd (allB_nd (allB_nd c_35 s_35 (allB_nd c_36 s_36 c_37)) s_37 (allB_nd c_38 s_38 (allB_nd c_39 s_39 c_40))) s_40 (allB_nd (allB_nd c_41 s_41 (allB_nd c_42 s_42 c_43)) s_43 (allB_nd c_44 s_44 (allB_nd c_45 s_45 c_46))))))
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover_allB T_cert hA_cert

set_option maxRecDepth 100000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366911229280354152544790124691456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [15, 14]⟩], 16⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366911229280354152544790124691456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_105425__k10_aux

theorem PEqualNP.Outside.V_meta_105425__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366911229280354152544790124691456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366911229280354152544790124691456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105425__k10_aux.upper, PEqualNP.Outside.V_meta_105425__k10_aux.lower⟩
