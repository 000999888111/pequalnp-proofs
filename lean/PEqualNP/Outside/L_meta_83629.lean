import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83629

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

def BT := BinaryTree (List ℕ)

def BT.lf : BT := BinaryTree.nil

def BT.nd (l : BT) (k : List ℕ) (r : BT) : BT := BinaryTree.node k l r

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

def BT.mem : BT → List ℕ → Bool
  | .nil, _ => false
  | .node k l r, x => leqL x k || (if ltL x k then BT.mem l x else BT.mem r x)

def BT.toList : BT → List (List ℕ)
  | .nil => []
  | .node k l r => BT.toList l ++ k :: BT.toList r

theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .nil, x, h => by simp [BT.mem] at h
  | .node k l r, x, hm => by
      simp only [BT.mem, Bool.or_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he))
      · split at hm
        · exact Or.inl (BT.mem_toList l x hm)
        · exact Or.inr (Or.inr (BT.mem_toList r x hm))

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

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pD.all fun dr => Nat.beq (Nat.land dr.2 (accD dr.1 ws)) dr.2

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)

def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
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
  · simp only [distOK, List.all_eq_true]
    intro dr hdr
    apply land_of
    intro i hi
    have h12 := hp.1 dr hdr
    have hy : (y ^^^ (y >>> dr.1)).testBit i = true := land_sub h12.1 hi
    have hmx : (m ^^^ (m >>> dr.1)).testBit i = false := land_zero h12.2 hi
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hy hmx
    have hmm : m.testBit i = m.testBit (dr.1 + i) := by
      cases h1 : m.testBit i <;> cases h2 : m.testBit (dr.1 + i) <;> simp_all
    by_contra hc
    have hall : ∀ w ∈ ws, w.testBit i = w.testBit (dr.1 + i) := by
      intro w hw
      by_contra hne
      exact hc (accD_of dr.1 i ws w hw hne)
    have := run_bits h i (dr.1 + i) hmm hall
    rw [this] at hy; simp at hy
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

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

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
        (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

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

def L_ : List ℕ := List.range 64
def M_ : ℕ := 2 ^ 64 - 1
def Y_ : ℕ := (3939035840 * 2 ^ 32 + 3939033088)
def XS_ : List ℕ := [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]
def PD_ : List (ℕ × ℕ) := [(1,2282374623392468992),(2,1187490634718173184),(3,1698410770856016896),(4,316488292673809920),(5,404951880253220608),(6,100145082046595968),(7,80355700284158400),(8,9607713699014880),(9,17326883947250800),(10,14171581126431288),(11,6108739280419100),(12,1766151869058190),(13,2177616011310663),(14,916869247355683),(15,351093163373969),(16,34360265416),(17,34791913723236),(18,18085309897394),(19,25950050909529),(20,4863587315372),(21,6144716105558),(22,1562451895211),(23,1191771464149),(24,180961288426),(25,230028050549),(26,250600378426),(27,127571179549),(28,61308554254),(29,33228305927),(30,13990841091),(31,5357778305),(32,2752),(33,531404128),(34,276486832),(35,395443544),(36,73690796),(37,94283606),(38,23315371),(39,18706901),(40,2238698),(41,4031605),(42,3297850),(43,1423645),(44,412814),(45,505415),(46,215843),(47,79249),(48,2760),(49,5476),(50,6834),(51,7513),(52,3756),(53,1878),(54,939),(55,469),(56,234),(57,117),(58,58),(59,29),(60,14),(61,7),(62,3),(63,1)]
def PM_ : List (ℕ × ℕ) := [(0,16918030114510921728),(1,16918030114510921728),(2,16918030114510921728),(3,16918030114510921728),(4,16918030114510921728),(5,16918030114510921728),(6,16918030114510921728),(7,16918030114510921728),(8,16918030114510921728),(9,16918030114510921728),(10,16918030114510921728),(11,16918030114510921728),(12,16918030114510921728),(16,16918030114510921728),(17,16918030114510921728),(18,16918030114510921728),(20,16918030114510921728),(21,16918030114510921728),(24,16918030114510921728),(26,16918030114510921728),(28,16918030114510921728),(32,16918030114510921728),(33,16918030114510921728),(34,16918030114510921728),(35,16918030114510921728),(36,16918030114510921728),(37,16918030114510921728),(40,16918030114510921728),(42,16918030114510921728),(44,16918030114510921728),(48,16918030114510921728),(49,16918030114510921728),(50,16918030114510921728),(52,16918030114510921728),(53,16918030114510921728),(56,16918030114510921728),(58,16918030114510921728),(60,16918030114510921728)]
def G_ : List (List ℕ) := [[0,2,1,3,8,10,9,11,4,6,5,7,12,14,13,15,16,18,17,19,24,26,25,27,20,22,21,23,28,30,29,31,32,34,33,35,40,42,41,43,36,38,37,39,44,46,45,47,48,50,49,51,56,58,57,59,52,54,53,55,60,62,61,63]]

noncomputable def T_cert : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,12249977906276641280,14757395258967641292,18085032171453214960,18374966859414961920,18446744073709486080] BT.lf) [4,12249977906276641280,14757395258967641292,18085032171453214960,18446742978492890880,18446744069414584320] BT.lf) [4,12288258503118203392,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd BT.lf [4,12288258503118203392,14757395258967641292,17361641481138401520,18432387754677305088,18446744073709486080] BT.lf)) [4,12288259087233755784,14757395258967641292,17361641481138401520,18446742978492890880,18446744073709486080] (BT.nd (BT.nd BT.lf [4,12288259087233755784,16195191379033383104,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [4,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd BT.lf [4,12297829339523361440,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] BT.lf))) [4,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446738511726837760] (BT.nd (BT.nd (BT.nd BT.lf [4,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744009284976640] BT.lf) [4,12297829382473034410,14757395258967641292,17361641481138401520,18413247456256524032,18446744073709486080] (BT.nd BT.lf [4,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744072277852160] BT.lf)) [4,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744073706143744] (BT.nd (BT.nd BT.lf [4,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744073709486080] BT.lf) [4,12297829382473034410,14757395258967641292,17361641481138401520,18432388630837264128,18446742978492825600] (BT.nd BT.lf [4,12297829382473034410,14757395258967641292,18085032171453214960,18432387754677305088,18446744069414584320] BT.lf)))) [4,12297829382473034410,16195191379033383104,17207128280282169344,18374966859414961920,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,12297829382473034410,17207390840222969548,17361641481138401520,18446742978492890880,18446744073709486080] BT.lf) [4,16918030148870662856,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,281470681743360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf)) [5,71776119077928960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd (BT.nd BT.lf [5,71776123356119040,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320] BT.lf) [5,72057589742960640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] (BT.nd BT.lf [5,1152640029898506240,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320] BT.lf))) [5,1152657617521213440,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] (BT.nd (BT.nd (BT.nd BT.lf [5,3038287259199220266,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,3675217672255110912,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,3689573990428311552,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf)) [5,9838113388281462784,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd (BT.nd BT.lf [5,12249977906276641280,12297641735351828480,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] BT.lf) [5,12249977906276641280,12297641735351828480,14757395258967641292,17361641481138401520,18446742978492890880,18446744069414584320] (BT.nd BT.lf [5,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744073441177600] BT.lf))))) [5,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446726485818470400,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880,18446744073709486080] BT.lf) [5,12249977906276641280,14468034567615334600,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12249977906276641280,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744069414584320] BT.lf)) [5,12249977906276641280,14757395258967641292,18085032171453214960,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [5,12249977907702726400,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320] BT.lf) [5,12250071364765024000,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12252792698994076170,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [5,12288258503118203392,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [5,12288258503118203392,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744069414584320] BT.lf) [5,12288259087233755784,14757395258967641292,17348130476094714048,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18432107379212156928,18446744069414584320] BT.lf)) [5,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18432388626559008768,18446462603027742720] (BT.nd (BT.nd BT.lf [5,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd BT.lf [5,12288259087233755784,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880,18446744069414584320] BT.lf)))) [5,12288259087233755784,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297266423929547432,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744072850505728] (BT.nd BT.lf [5,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073456844800] BT.lf)) [5,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd (BT.nd BT.lf [5,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744069414584320] BT.lf) [5,12297641735351828480,12297829382473034410,14757395258967641292,18085032171453214960,18374966859414961920,18446744073709486080] (BT.nd BT.lf [5,12297641736783462400,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320] BT.lf))) [5,12297818344407081120,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd (BT.nd (BT.nd BT.lf [5,12297828652328593920,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] BT.lf) [5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf)) [5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446742978492890880,18446744073709486080] (BT.nd (BT.nd BT.lf [5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320,18446744073709486080] BT.lf) [5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd BT.lf [5,12297829236444146312,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))))) [5,12297829339523361440,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000] BT.lf) [5,12297829382470806152,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473031840,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [5,12297829382473031840,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd BT.lf [5,12297829382473034240,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034240,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd BT.lf [5,12297829382473034410,12297923203170304000,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf))) [5,12297829382473034410,12321567108377804800,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,12321755117702348800,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf) [5,12297829382473034410,14757395258967641292,16195191379033383104,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,16204198715729174752,17149969068787297792,18446462603027742720,18446744069414584320] BT.lf)) [5,12297829382473034410,14757395258967641292,16204198715729174752,17216698429492559872,18374966859414961920,18446744069414584320] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,16204198715729174752,17216961131453612032,18374966859414961920,18446462603027742720] BT.lf) [5,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf)))) [5,12297829382473034410,14757395258967641292,16927342153366634496,17361641481138401520,18374966859414961920,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,16927600440168677376,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf) [5,12297829382473034410,14757395258967641292,17216698429492559872,17216961131453612032,17361641481138401520,18374966859414961920] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446744069414584320] BT.lf)) [5,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446744073423159296] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446744073709486080] BT.lf) [5,12297829382473034410,14757395258967641292,17216961131453612032,17361641481138401520,18374966859414961920,18446462603027742720] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17216961135462187008,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf))) [5,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18432107379212156928,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18432388626559008768,18446462603027742720] BT.lf) [5,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf)) [5,12297829382473034410,14757395258967641292,17357137812790505696,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361623820232876256,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641274979971264,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446742978492825600] BT.lf))))) [5,12297829382473034410,14757395258967641292,17361641477096079360,18085043209350738160,18374966859414961920,18446462603027742720] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641480868913376,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481135255744,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401280,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401280,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,17361658034195005440,18374966859414961920,18446462603027742720] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18082228412591636480,18374966859414961920,18446462603027742720] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18085043205308416000,18374966859414961920] BT.lf))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744073625272320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744073709486080] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18085032171453214960,18374966859414961920,18446744073709486080] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18085043205308416000,18374966859414961920,18446462603027742720] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519104000,18374966859414961920,18446462603027742720] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18229445395933298688,18374966859414961920,18446744073709486080] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18229710309516177648,18374966859414961920,18446744073709486080] BT.lf)))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374123533996261376,18374966859414961920,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374403896593350656,18374966859414961920,18446462603027742720] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18446462603027742720] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18446744009284976640] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633333760,18446462603027742720] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280,18446744009284976640] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18445055228143861760,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18445336673056194560,18446462603027742720] BT.lf))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462601596108800,18446744073709486080] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462602741415936,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462602943528960,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446725304702468096] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446725308997369856] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446738550381608960] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446738554676510720] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744004990074880] BT.lf))))))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744009284976640] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069415567375] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069417926707] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069431296000] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069700915473] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744070223048752] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744070273564672] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744071705198592] BT.lf))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072098979840] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072109424640] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072266711040] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072277852160] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073423159296] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073441116160] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073441177600] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456844800] BT.lf)))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456906240] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073625272320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073658957824] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073708503040] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709547520] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027808255,18446744073709486080] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462822071074867,18446744069414584320] BT.lf))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446481367739863313,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446515585744318512,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446518897164091392,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446518897164104499,18446744073709486080] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446638524888227840,18446744069414584320] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446639212082954240,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446639212082995360,18446744073709486080] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446649520004464640,18446744069414584320] BT.lf))))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446649520004508160,18446744073709486080] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818408960,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744073441177600] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744073709486080] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744073709547520] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000,18446744073456906480] BT.lf))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000,18446744073709486080] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621440,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446744072850505728] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446744073709486080] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744009284976640] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744009284976640,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744009285042160,18446744073709486080] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18376374255773679365,18446462603027742720,18446744069414584320] BT.lf)))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18379752007034601233,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18398892232440938240,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18398892597507587840,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18413247456256524032,18446462603027742720,18446744069414584320] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18429010054955990784,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18429010879577128704,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18432107379212156928,18432387754677305088,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754663935744,18446462603027742720,18446744069414584320] BT.lf))) [5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744072850505728] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744073709486080] (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446727516610621680,18446744069414584320] BT.lf)) [5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744069414584320,18446744073709486080] (BT.nd (BT.nd BT.lf [5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744073709486080] BT.lf) [5,12297829382473034410,14757395258967641292,17361641481138401520,18432388630850633676,18446742978492890880,18446744073709486080] (BT.nd BT.lf [5,12297829382473034410,14757398570387427279,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))))) [5,12297829382473034410,14829735431805717965,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,14973571339666640844,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034410,16195191379033383104,17207390840222969548,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,16204198715729174752,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320] BT.lf)) [5,12297829382473034410,17063273453090303180,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [5,12297829382473034410,17149969068787297792,17207390840222969548,17361641481138401520,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034410,17207128280282169344,17207390840222969548,17361641481138401520,18374966859414961920,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,17207353456827616460,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [5,12297829382473034410,17207390836216561664,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720] (BT.nd (BT.nd (BT.nd BT.lf [5,12297829382473034410,17207390839652535500,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [5,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [5,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf)) [5,12297829382473034410,17207390840222969548,17361641481138401520,18446462603027742720,18446742978492890880,18446744069414584320] (BT.nd (BT.nd BT.lf [5,16927600444109941482,17361641481138401520,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320] BT.lf) [6,0,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,65535,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf)))) [6,65535,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,65535,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf) [6,16711935,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,858993459,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,2863311530,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,4042322160,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,4294901760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,4294967295,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920] BT.lf))) [6,4294967295,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720] (BT.nd (BT.nd (BT.nd BT.lf [6,4294967295,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf) [6,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] (BT.nd BT.lf [6,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd BT.lf [6,1095216660735,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,56294136361779,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,187647121205930,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))))) [6,264913582878960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,281470681743360,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920] BT.lf) [6,281470681743360,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] (BT.nd BT.lf [6,281470681743360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf)) [6,281470681743360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,281470681808895,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446744069414584320] BT.lf) [6,281470681808895,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446744069414584320] (BT.nd BT.lf [6,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd (BT.nd BT.lf [6,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320] BT.lf) [6,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd BT.lf [6,281474976710655,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,4222189076152335,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,14355442858917939,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,23925738098196565,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,47851476196393130,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))) [6,57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,71776119077928960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,71777214277877760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,71777214294589695,1085102592571150095,12297829382473034410,14757395258967641292,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,71777214294589695,3689348814741910323,12297829382473034410,17361641481138401520,18446462603027742720,18446744069414584320] BT.lf) [6,71777214294589695,6148914691236517205,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd (BT.nd BT.lf [6,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320] BT.lf) [6,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744073709486080] (BT.nd BT.lf [6,71777218572845055,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,72057589759737855,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,1152657617789587455,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,1229782938247303441,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))))))) [6,3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,3689292520605548544,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,3689348813882916864,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,3689348814741910323,6148914691236517205,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,3689348814741910323,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,3689348814741910323,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf) [6,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf))) [6,3689348818177884159,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,3689573991287357439,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,3746770586177582079,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,4557430888798830399,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,8608480567731124087,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,9259542123273814144,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,9838113388281462784,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,9838263503687778304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))) [6,9838263505978427528,12249977906276641280,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd BT.lf [6,11529390970613309440,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,11574251045037015040,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,11574427651397386240,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd (BT.nd BT.lf [6,12153149036796881064,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12249790989299875840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12249977903424471040,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12249977906276641280,12297641735351828480,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12249977906276641280,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18446462603027742720,18446744069414584320] BT.lf) [6,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf))))) [6,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320,18446744073692839680] BT.lf) [6,12249977906276641280,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12249977906276641280,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12288259087233755784,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320] BT.lf) [6,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12295014589755599520,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,12297641732488560640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297641735351828480,12297829382473034410,14757170082422194176,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320] BT.lf) [6,12297641735351828480,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446744069414584320] (BT.nd BT.lf [6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072277852160] (BT.nd (BT.nd BT.lf [6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf) [6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446742978492890880,18446744069414584320] (BT.nd BT.lf [6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320,18446744073709486080] BT.lf)))) [6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297641735351828480,12297829382473034410,14757395258967641292,18085032171453214960,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297791853048793224,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297818344407081120,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12297828652328593920,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446742978492890880,18446744069414584320] BT.lf) [6,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829379609722880,12297829382473034410,14757395255531667456,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf))) [6,12297829379609722880,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073692839680] (BT.nd BT.lf [6,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf)) [6,12297829381900372104,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382304604320,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382461893120,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382472990720,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))))) [6,12297829382472990720,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd BT.lf [6,12297829382473034410,12297829383904690175,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,12297923206033637375,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,12321755120571230975,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,12659530246663417775,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,13527612320720337851,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,12297829382473034410,14757395258967641292,16204198715729174752,17216961135462248174,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,16204198715729174752,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,16927600444109941482,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17216698429492559872,17216961135462248174,17361641481138401520,18374966859414961920,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446744069414584320] BT.lf)))) [6,12297829382473034410,14757395258967641292,17216886076613765802,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17216961131453612032,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf) [6,12297829382473034410,14757395258967641292,17216961131453612032,17361641481138401520,18374966859414961920,18446462603027742720] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17216961131453612032,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17216961134316923562,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17293822573129236480,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,12297829382473034410,14757395258967641292,17294086451893370880,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720,18446744073441177600] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf)) [6,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446726485818470400,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17339123139398922400,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17348130476094714048,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320] BT.lf))))) [6,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361376563513262080,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456844800] BT.lf)) [6,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361553176610775200,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361588498421825728,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361640450346250240,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966855136706560,18374966859414961920,18446462603027742720] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456906480] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446727516610560000,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641479790960800,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641480329937088,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481122672640,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))) [6,12297829382473034410,14757395258967641292,17361641481138339840,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138339840,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,17361641481391046655,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,17361658038237331455,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,17365863670214553855,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,17578661999652631539,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,12297829382473034410,14757395258967641292,17361641481138401520,17723342345328784885,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,17940362863843014904,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18062524867779689130,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18082228416801733360,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18085043209519168250,18374966859414961920,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18084954904991541930,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))))))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18085032171453214960,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18085043205308416000,18085043209519168250,18374966859414961920,18446462603027742720] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18085043205308416000,18374966859414961920,18446462603027742720] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18085043205308416000,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18085043208171727530,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18085043209350738160,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18446462603027742720,18446744073709486080] BT.lf))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18226345803934399728,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18229445395933298688,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18229710309516177648,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18229723550950883328,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18229723554386857164,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18229723554993205488,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374403900871474942,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442240478376099840,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442505391958978800,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18442521884633399280,18446462603027742720] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18446462603027742720] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884381737200,18446462603027742720,18446744069414584320] BT.lf))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280,18446462603027742720,18446744073709486080] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18445336677350834170,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462598732840960,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462598732840960,18446462603027742720,18446744073709486080] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462601596108800,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462602775101440,18446462603027742720,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027742720,18446744069414584320] BT.lf))))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027742720,18446744073709486080] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027808255] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027808255,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446463698244403455,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446518897164104499,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446612720724707464,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446639212082995360,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446649520004508160,18446744069414584320] BT.lf))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650245854003200,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650248717314730,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148904960,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650,18446744073709486080] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446725308997431022,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446726485818470400,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727512315658240,18446744069414584320] BT.lf)))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516357980400,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516610560000,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516610621680,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516610621680,18446744073709486080] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446738554676574970,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446740762289765628,18446744069414584320] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744009285042160,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744069414649855] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744069431296255] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744070273577779] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744071705233544] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072109465760] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072266754560] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072277852160] BT.lf)))))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072277895850] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073423220462] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073441177600] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073456844800] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073456906480] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073625336570] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073659022588] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073708568560] BT.lf))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709486080] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709529770] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709547760] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709551615] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072277852160] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072277895850,18446744073709486080] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073441177600] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456844800] BT.lf)))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456906480,18446744073692839680] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456906480,18446744073709486080] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080,18446744073709486080] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080,18446744073709529770] (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080,18446744073709547760] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744069414584320] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000,18446744069414584320] BT.lf))) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446742978492890880,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446744069414584320,18446744073709486080] BT.lf) [6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446744073709486080] (BT.nd BT.lf [6,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744069414584320] BT.lf)) [6,12297829382473034410,14757395258967641292,17361641481138401520,18432388630850633676,18446462603027742720,18446742978492890880,18446744069414584320] (BT.nd (BT.nd BT.lf [6,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [6,12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320] (BT.nd BT.lf [7,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720] BT.lf))))) [7,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [7,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320] (BT.nd BT.lf [7,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [7,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [7,3689348814741910323,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [7,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [7,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf))) [7,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [7,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [7,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [7,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [7,12297829382473034410,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [7,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))) [7,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17361641481138401520,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [7,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18446462603027742720,18446744069414584320] (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)) [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280,18446462603027742720,18446744069414584320] (BT.nd (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462598732840960,18446462603027742720,18446744069414584320] BT.lf) [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027742720,18446744069414584320] (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650,18446744069414584320] BT.lf))) [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516610621680,18446744069414584320] (BT.nd (BT.nd (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf) [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744069414584320] (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072277895850] BT.lf)) [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073456906480] (BT.nd (BT.nd BT.lf [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709486080] BT.lf) [7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080] (BT.nd BT.lf [8,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320] BT.lf)))))))))

noncomputable def K_0 : List (List ℕ × List (ℕ × ℕ)) := [([4,12249977906276641280,14757395258967641292,18085032171453214960,18374966859414961920,18446744073709486080],[]),([4,12249977906276641280,14757395258967641292,18085032171453214960,18446742978492890880,18446744069414584320],[]),([4,12288258503118203392,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[]),([4,12288258503118203392,14757395258967641292,17361641481138401520,18432387754677305088,18446744073709486080],[]),([4,12288259087233755784,14757395258967641292,17361641481138401520,18446742978492890880,18446744073709486080],[]),([4,12288259087233755784,16195191379033383104,18374966859414961920,18446462603027742720,18446744069414584320],[]),([4,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[]),([4,12297829339523361440,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[]),([4,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446738511726837760],[]),([4,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744009284976640],[]),([4,12297829382473034410,14757395258967641292,17361641481138401520,18413247456256524032,18446744073709486080],[]),([4,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744072277852160],[]),([4,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744073706143744],[]),([4,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744073709486080],[]),([4,12297829382473034410,14757395258967641292,17361641481138401520,18432388630837264128,18446742978492825600],[]),([4,12297829382473034410,14757395258967641292,18085032171453214960,18432387754677305088,18446744069414584320],[]),([4,12297829382473034410,16195191379033383104,17207128280282169344,18374966859414961920,18446744069414584320],[]),([4,12297829382473034410,17207390840222969548,17361641481138401520,18446742978492890880,18446744073709486080],[]),([4,16918030148870662856,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,281470681743360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[])]
noncomputable def K_1 : List (List ℕ × List (ℕ × ℕ)) := [([5,71776119077928960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[]),([5,71776123356119040,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320],[]),([5,72057589742960640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,1152640029898506240,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320],[]),([5,1152657617521213440,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,3038287259199220266,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,3675217672255110912,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320],[]),([5,3689573990428311552,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,9838113388281462784,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[(96,0)]),([5,12249977906276641280,12297641735351828480,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[]),([5,12249977906276641280,12297641735351828480,14757395258967641292,17361641481138401520,18446742978492890880,18446744069414584320],[]),([5,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744073441177600],[]),([5,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446726485818470400,18446744069414584320],[]),([5,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446742978492890880,18446744073709486080],[]),([5,12249977906276641280,14468034567615334600,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12249977906276641280,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744069414584320],[]),([5,12249977906276641280,14757395258967641292,18085032171453214960,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12249977907702726400,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320],[]),([5,12250071364765024000,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320],[]),([5,12252792698994076170,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[])]
noncomputable def K_2 : List (List ℕ × List (ℕ × ℕ)) := [([5,12288258503118203392,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12288258503118203392,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744069414584320],[]),([5,12288259087233755784,14757395258967641292,17348130476094714048,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18432107379212156928,18446744069414584320],[]),([5,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18432388626559008768,18446462603027742720],[]),([5,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([5,12288259087233755784,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880,18446744069414584320],[]),([5,12288259087233755784,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297266423929547432,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744072850505728],[(96,0)]),([5,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073456844800],[]),([5,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[(96,0)]),([5,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744069414584320],[]),([5,12297641735351828480,12297829382473034410,14757395258967641292,18085032171453214960,18374966859414961920,18446744073709486080],[(56,0),(96,0),(168,0)]),([5,12297641736783462400,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320],[]),([5,12297818344407081120,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[(96,0)]),([5,12297828652328593920,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[]),([5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[])]
noncomputable def K_3 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446742978492890880,18446744073709486080],[]),([5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320,18446744073709486080],[]),([5,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[]),([5,12297829236444146312,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829339523361440,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000],[(96,0)]),([5,12297829382470806152,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473031840,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473031840,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([5,12297829382473034240,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034240,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([5,12297829382473034410,12297923203170304000,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,12321567108377804800,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320],[]),([5,12297829382473034410,12321755117702348800,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,16195191379033383104,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,16204198715729174752,17149969068787297792,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,16204198715729174752,17216698429492559872,18374966859414961920,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,16204198715729174752,17216961131453612032,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18446462603027742720,18446744073709486080],[])]
noncomputable def K_4 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382473034410,14757395258967641292,16927342153366634496,17361641481138401520,18374966859414961920,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,16927600440168677376,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17216698429492559872,17216961131453612032,17361641481138401520,18374966859414961920],[]),([5,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446744073423159296],[]),([5,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17216961131453612032,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17216961135462187008,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18432107379212156928,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18432388626559008768,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18446462603027742720,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17357137812790505696,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361623820232876256,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641274979971264,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446742978492825600],[]),([5,12297829382473034410,14757395258967641292,17361641477096079360,18085043209350738160,18374966859414961920,18446462603027742720],[(184,0)]),([5,12297829382473034410,14757395258967641292,17361641480868913376,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481135255744,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401280,18374966859414961920,18446462603027742720,18446744069414584320],[])]
noncomputable def K_5 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382473034410,14757395258967641292,17361641481138401280,18374966859414961920,18446462603027742720,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,17361658034195005440,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18082228412591636480,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18085043205308416000,18374966859414961920],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744073625272320],[(112,0)]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744073709486080],[(112,0)]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18085032171453214960,18374966859414961920,18446744073709486080],[(108,0),(112,0)]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18085043205308416000,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519104000,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18229445395933298688,18374966859414961920,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18229710309516177648,18374966859414961920,18446744073709486080],[(108,0)]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374123533996261376,18374966859414961920,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374403896593350656,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18446744009284976640],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633333760,18446462603027742720],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280,18446744009284976640],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18445055228143861760,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18445336673056194560,18446462603027742720],[])]
noncomputable def K_6 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462601596108800,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462602741415936,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462602943528960,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446725304702468096],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446725308997369856],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446738550381608960],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446738554676510720],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744004990074880],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744009284976640],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069415567375],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069417926707],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069431296000],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069700915473],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744070223048752],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744070273564672],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744071705198592],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072098979840],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072109424640],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072266711040],[])]
noncomputable def K_7 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072277852160],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073423159296],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073441116160],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073441177600],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456844800],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456906240],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073625272320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073658957824],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073708503040],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709547520],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027808255,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462822071074867,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446481367739863313,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446515585744318512,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446518897164091392,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446518897164104499,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446638524888227840,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446639212082954240,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446639212082995360,18446744073709486080],[])]
noncomputable def K_8 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446649520004464640,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446649520004508160,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818408960,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744073441177600],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744073709547520],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000,18446744073456906480],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621440,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446744072850505728],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446744073709486080],[(140,0)]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744009284976640],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744009284976640,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744009285042160,18446744073709486080],[(140,0)]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18376374255773679365,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18379752007034601233,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18398892232440938240,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18398892597507587840,18446462603027742720,18446744069414584320],[])]
noncomputable def K_9 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382473034410,14757395258967641292,17361641481138401520,18413247456256524032,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18429010054955990784,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18429010879577128704,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432107379212156928,18432387754677305088,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754663935744,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744072850505728],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446727516610621680,18446744069414584320],[(84,0)]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744069414584320,18446744073709486080],[]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446744073709486080],[(85,0)]),([5,12297829382473034410,14757395258967641292,17361641481138401520,18432388630850633676,18446742978492890880,18446744073709486080],[]),([5,12297829382473034410,14757398570387427279,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14829735431805717965,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,14973571339666640844,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,16195191379033383104,17207390840222969548,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,16204198715729174752,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,17063273453090303180,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,17149969068787297792,17207390840222969548,17361641481138401520,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,17207128280282169344,17207390840222969548,17361641481138401520,18374966859414961920,18446744069414584320],[])]
noncomputable def K_10 : List (List ℕ × List (ℕ × ℕ)) := [([5,12297829382473034410,17207353456827616460,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,17207390836216561664,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720],[]),([5,12297829382473034410,17207390839652535500,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([5,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([5,12297829382473034410,17207390840222969548,17361641481138401520,18446462603027742720,18446742978492890880,18446744069414584320],[]),([5,16927600444109941482,17361641481138401520,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320],[]),([6,0,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,65535,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([6,65535,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,65535,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,16711935,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,858993459,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,2863311530,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,4042322160,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,4294901760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,4294967295,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[]),([6,4294967295,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720],[]),([6,4294967295,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720],[]),([6,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[])]
noncomputable def K_11 : List (List ℕ × List (ℕ × ℕ)) := [([6,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,1095216660735,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(56,0)]),([6,56294136361779,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,187647121205930,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,264913582878960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,281470681743360,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920],[]),([6,281470681743360,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([6,281470681743360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([6,281470681743360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,281470681808895,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446744069414584320],[]),([6,281470681808895,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446744069414584320],[]),([6,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320],[]),([6,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[]),([6,281474976710655,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,4222189076152335,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,14355442858917939,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(56,0),(96,0)]),([6,23925738098196565,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[])]
noncomputable def K_12 : List (List ℕ × List (ℕ × ℕ)) := [([6,47851476196393130,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,57421771435671756,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,67555025218437360,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(56,0)]),([6,71776119077928960,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,71777214277877760,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,71777214294589695,1085102592571150095,12297829382473034410,14757395258967641292,18446462603027742720,18446744069414584320],[]),([6,71777214294589695,3689348814741910323,12297829382473034410,17361641481138401520,18446462603027742720,18446744069414584320],[]),([6,71777214294589695,6148914691236517205,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320],[]),([6,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320],[]),([6,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744073709486080],[]),([6,71777218572845055,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,72057589759737855,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,1152657617789587455,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,1229782938247303441,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)]),([6,2459565876494606882,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,3472328296227680304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,3674993371882992384,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,3689292520605548544,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)])]
noncomputable def K_13 : List (List ℕ × List (ℕ × ℕ)) := [([6,3689348813882916864,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)]),([6,3689348814741910323,6148914691236517205,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,3689348814741910323,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,3689348814741910323,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,3689348818177884159,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,3689573991287357439,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,3746770586177582079,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,4557430888798830399,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,8608480567731124087,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,9259542123273814144,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,9838113388281462784,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)]),([6,9838263503687778304,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,9838263505978427528,12249977906276641280,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,11529390970613309440,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,11574251045037015040,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,11574427651397386240,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[])]
noncomputable def K_14 : List (List ℕ × List (ℕ × ℕ)) := [([6,11574427654092267680,12297829382473034410,13889313184910721216,14757395258967641292,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12153149036796881064,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12249790989299875840,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)]),([6,12249977903424471040,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)]),([6,12249977906276641280,12297641735351828480,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12249977906276641280,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18446462603027742720,18446744069414584320],[(96,0)]),([6,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446742978492890880,18446744069414584320],[]),([6,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320,18446744073692839680],[]),([6,12249977906276641280,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12249977906276641280,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18446462603027742720,18446744069414584320],[(56,0)]),([6,12288259087233755784,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320],[]),([6,12288259087233755784,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(85,0)]),([6,12295014589755599520,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297641732488560640,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)]),([6,12297641735351828480,12297829382473034410,14757170082422194176,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320],[(128,0),(216,0)])]
noncomputable def K_15 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297641735351828480,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446744069414584320],[]),([6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)]),([6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072277852160],[(96,0)]),([6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[(96,0)]),([6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446742978492890880,18446744069414584320],[(96,0),(216,0)]),([6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320,18446744073709486080],[(96,0)]),([6,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744073709486080],[(96,0),(129,0)]),([6,12297641735351828480,12297829382473034410,14757395258967641292,18085032171453214960,18374966859414961920,18446462603027742720,18446744069414584320],[(56,0),(96,0),(168,0),(216,0)]),([6,12297791853048793224,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297818344407081120,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(96,0)]),([6,12297828652328593920,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446742978492890880,18446744069414584320],[]),([6,12297828652328593920,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829379609722880,12297829382473034410,14757395255531667456,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[]),([6,12297829379609722880,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720],[]),([6,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073692839680],[]),([6,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829381900372104,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382304604320,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[])]
noncomputable def K_16 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382461893120,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382472990720,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382472990720,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,12297829383904690175,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,12297923206033637375,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,12321755120571230975,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,12659530246663417775,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,13527612320720337851,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,16204198715729174752,17216961135462248174,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,16204198715729174752,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(72,0)]),([6,12297829382473034410,14757395258967641292,16204198715729174752,18374966859414961920,18446462603027742720,18446744069414584320],[(73,0)]),([6,12297829382473034410,14757395258967641292,16927600444109941482,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(72,0),(84,0),(148,0)]),([6,12297829382473034410,14757395258967641292,17072280789786094828,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17216698429492559872,17216961135462248174,17361641481138401520,18374966859414961920,18446744069414584320],[(196,0)]),([6,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17216698429492559872,17361641481138401520,18374966859414961920,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17216886076613765802,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17216961131453612032,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720],[(196,0)])]
noncomputable def K_17 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382473034410,14757395258967641292,17216961131453612032,17361641481138401520,18374966859414961920,18446462603027742720],[]),([6,12297829382473034410,14757395258967641292,17216961131453612032,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17216961134316923562,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(148,0)]),([6,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[(148,0)]),([6,12297829382473034410,14757395258967641292,17293822573129236480,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17294086451893370880,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720,18446744073441177600],[]),([6,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446726485818470400,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17339123139398922400,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17348130476094714048,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17348130476094714048,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361376563513262080,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456844800],[]),([6,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361553176610775200,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[])]
noncomputable def K_18 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382473034410,14757395258967641292,17361588498421825728,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361640450346250240,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966855136706560,18374966859414961920,18446462603027742720],[(232,0)]),([6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456906480],[]),([6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446727516610560000,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641479790960800,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641480329937088,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481122672640,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138339840,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138339840,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,17361641481391046655,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,17361658038237331455,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,17365863670214553855,18374966859414961920,18446462603027742720,18446744069414584320],[(108,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,17578661999652631539,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,17723342345328784885,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,17940362863843014904,18374966859414961920,18446462603027742720,18446744069414584320],[(108,0)])]
noncomputable def K_19 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382473034410,14757395258967641292,17361641481138401520,18062524867779689130,18374966859414961920,18446462603027742720,18446744069414584320],[(156,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18082228416801733360,18374966859414961920,18446462603027742720,18446744069414584320],[(156,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18085043209519168250,18374966859414961920,18446744069414584320],[(140,0),(204,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446462603027742720,18446744069414584320],[(112,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18084767257870336000,18374966859414961920,18446744069414584320],[(113,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18084954904991541930,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18085032171453214960,18374966859414961920,18446462603027742720,18446744069414584320],[(108,0),(112,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18085043205308416000,18085043209519168250,18374966859414961920,18446462603027742720],[(140,0),(204,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18085043205308416000,18374966859414961920,18446462603027742720],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18085043205308416000,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18085043208171727530,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18085043209350738160,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18446462603027742720,18446744069414584320],[(108,0),(156,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18446462603027742720,18446744073709486080],[(108,0),(156,0),(184,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18226345803934399728,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18229445395933298688,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18229670572478745804,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18229710309516177648,18374966859414961920,18446462603027742720,18446744069414584320],[(108,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18229723550950883328,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18229723554386857164,18374966859414961920,18446462603027742720,18446744069414584320],[])]
noncomputable def K_20 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382473034410,14757395258967641292,17361641481138401520,18229723554993205488,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374403900871474942,18374966859414961920,18446462603027742720,18446744069414584320],[(156,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442240478376099840,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442505391958978800,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18442521884633399280,18446462603027742720],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18446462603027742720],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521880339415040,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884381737200,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18445336677350834170,18446462603027742720,18446744069414584320],[(140,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462598732840960,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462598732840960,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462601596108800,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462602775101440,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027742720,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027808255],[])]
noncomputable def K_21 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027808255,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446463698244403455,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446518897164104499,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446612720724707464,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446639212082995360,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446649520004508160,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650245854003200,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650248717314730,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148904960,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446725308997431022,18446744069414584320],[(196,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446726485818470400,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727512315658240,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516357980400,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516610560000,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516610621680,18446744069414584320],[(180,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516610621680,18446744073709486080],[(180,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446738554676574970,18446744069414584320],[(180,0),(196,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446740762289765628,18446744069414584320],[])]
noncomputable def K_22 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744009285042160,18446744069414584320],[(180,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744069414649855],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744069431296255],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744070273577779],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744071705233544],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072109465760],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072266754560],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072277852160],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072277895850],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073423220462],[(244,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073441177600],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073456844800],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073456906480],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073625336570],[(228,0),(244,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073659022588],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073708568560],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709529770],[])]
noncomputable def K_23 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709547760],[(228,0),(244,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709551615],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072277852160],[(142,0),(154,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744072277895850,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073441177600],[(86,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456844800],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456906480,18446744073692839680],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073456906480,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[(142,0),(154,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080,18446744073709486080],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080,18446744073709529770],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080,18446744073709547760],[(228,0),(244,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446726485818470400,18446744069414584320],[(86,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610560000,18446744069414584320],[(198,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446742978492890880,18446744069414584320],[]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446744069414584320,18446744073709486080],[(140,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446727516610621680,18446744073709486080],[(74,0),(86,0),(140,0),(141,0),(142,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18432387754677305088,18446462603027742720,18446744069414584320],[(85,0)]),([6,12297829382473034410,14757395258967641292,17361641481138401520,18432388630850633676,18446462603027742720,18446742978492890880,18446744069414584320],[]),([6,12297829382473034410,17207390840222969548,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(73,0)])]
noncomputable def K_24 : List (List ℕ × List (ℕ × ℕ)) := [([6,12297829382473034410,17216961135462248174,17361641481138401520,18374966859414961920,18432388630850633676,18446462603027742720,18446744069414584320],[]),([7,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720],[(6,0),(14,0)]),([7,4294967295,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(73,0),(77,0),(129,0),(133,0)]),([7,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(73,0),(77,0),(129,0),(133,0)]),([7,281470681808895,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446744069414584320],[(6,0),(14,0)]),([7,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(73,0)]),([7,71777214294589695,12297829382473034410,14757395258967641292,17361641481138401520,18446462603027742720,18446744069414584320],[]),([7,3689348814741910323,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(129,0)]),([7,3689348814741910323,12297829382473034410,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(10,0)]),([7,9838263505978427528,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(73,0),(117,0),(129,0),(133,0)]),([7,11574427654092267680,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(129,0)]),([7,12249977906276641280,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(73,0),(77,0),(129,0),(150,0)]),([7,12297641735351828480,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(73,0),(96,0),(129,0)]),([7,12297829379609722880,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(73,0),(129,0)]),([7,12297829382473034410,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(129,0)]),([7,12297829382473034410,14757395258967641292,17216961135462248174,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(86,0),(97,0),(145,0),(148,0),(149,0),(150,0)]),([7,12297829382473034410,14757395258967641292,17294086455919964160,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(82,0),(86,0),(110,0),(145,0)]),([7,12297829382473034410,14757395258967641292,17361376567555522560,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(10,0),(86,0),(145,0)]),([7,12297829382473034410,14757395258967641292,17361641477096079360,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(10,0),(86,0),(145,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(10,0),(86,0)])]
noncomputable def K_25 : List (List ℕ × List (ℕ × ℕ)) := [([7,12297829382473034410,14757395258967641292,17361641481138401520,18085043209519168250,18374966859414961920,18446462603027742720,18446744069414584320],[(14,0),(57,0),(108,0),(109,0),(110,0),(156,0),(157,0),(158,0),(185,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18229723555195321596,18374966859414961920,18446462603027742720,18446744069414584320],[(14,0),(110,0),(153,0),(157,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18442521884633399280,18446462603027742720,18446744069414584320],[(138,0),(142,0),(158,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462598732840960,18446462603027742720,18446744069414584320],[(138,0),(142,0),(154,0),(158,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446462603027742720,18446744069414584320],[(138,0),(142,0),(154,0),(158,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446650250148948650,18446744069414584320],[(22,0),(182,0),(194,0),(198,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446727516610621680,18446744069414584320],[(22,0),(74,0),(86,0),(142,0),(180,0),(181,0),(182,0),(198,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(3,0),(5,0),(10,0),(11,0),(13,0),(87,0),(99,0),(107,0),(111,0),(139,0),(143,0),(155,0),(159,0),(179,0),(183,0),(195,0),(199,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744069414584320],[(178,0),(182,0),(194,0),(198,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744072277895850],[(26,0),(230,0),(242,0),(246,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073456906480],[(26,0),(86,0),(182,0),(230,0),(246,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,18446744073709486080],[(142,0),(154,0),(178,0),(182,0),(194,0),(198,0),(226,0),(230,0),(242,0),(246,0)]),([7,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744073709486080],[(2,0),(3,0),(5,0),(10,0),(11,0),(13,0),(87,0),(99,0),(107,0),(111,0),(139,0),(142,0),(143,0),(154,0),(155,0),(159,0),(179,0),(183,0),(195,0),(199,0)]),([8,12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320],[(2,0),(3,0),(5,0),(10,0),(11,0),(13,0),(87,0),(99,0),(107,0),(111,0),(139,0),(143,0),(155,0),(159,0),(179,0),(183,0),(195,0),(199,0)])]
set_option maxRecDepth 100000 in
theorem c_0 : K_0.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_1 : K_1.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_2 : K_2.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_3 : K_3.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_4 : K_4.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_5 : K_5.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_6 : K_6.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_7 : K_7.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_8 : K_8.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_9 : K_9.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_10 : K_10.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_11 : K_11.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_12 : K_12.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_13 : K_13.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_14 : K_14.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_15 : K_15.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_16 : K_16.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_17 : K_17.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_18 : K_18.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_19 : K_19.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_20 : K_20.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_21 : K_21.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_22 : K_22.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_23 : K_23.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_24 : K_24.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_25 : K_25.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hK_cert : T_cert.toList = ((((((((((((((((((((((((((K_0 ++ K_1) ++ K_2) ++ K_3) ++ K_4) ++ K_5) ++ K_6) ++ K_7) ++ K_8) ++ K_9) ++ K_10) ++ K_11) ++ K_12) ++ K_13) ++ K_14) ++ K_15) ++ K_16) ++ K_17) ++ K_18) ++ K_19) ++ K_20) ++ K_21) ++ K_22) ++ K_23) ++ K_24) ++ K_25)).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover (p := stepOK M_ Y_ PD_ PM_ G_ T_cert) T_cert _ hK_cert (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app c_0 c_1) c_2) c_3) c_4) c_5) c_6) c_7) c_8) c_9) c_10) c_11) c_12) c_13) c_14) c_15) c_16) c_17) c_18) c_19) c_20) c_21) c_22) c_23) c_24) c_25)

def idx6 (x : Fin 6 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) + (if x 3 then 8 else 0) +
    (if x 4 then 16 else 0) + (if x 5 then 32 else 0)

theorem sum_eq (x : Fin 6 → Bool) : (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = idx6 x := by
  rw [Fin.sum_univ_six]; rfl

def target (x : Fin 6 → Bool) : Bool := Nat.testBit (3939035840 * 2 ^ 32 + 3939033088) (idx6 x)

set_option maxRecDepth 100000 in
theorem base : ∀ s : ℕ, HasCircuitSize 6 target s → 9 ≤ s :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 8 9 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

def witness : List Gate := [⟨GateOp.and, [0, 3]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [10, 13]⟩]

set_option maxRecDepth 100000 in
theorem witnessCorrect : ∀ x : Fin 6 → Bool, (Circuit.mk witness 14).eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessMono : Monotone2 (Circuit.mk witness 14) := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem fun_eq : (fun x : Fin 6 → Bool => Nat.testBit (3939035840 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) = target := by
  funext x
  rw [sum_eq]; rfl

end PEqualNP.Outside.L_meta_83629

open PEqualNP.Outside.L_meta_83629 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_83629 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939035840 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939035840 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  rw [fun_eq] at h
  refine ⟨Circuit.mk witness 14, witnessMono, ?_, fun x => ?_⟩
  · simpa [Circuit.size, witness] using base s h
  · rw [witnessCorrect x]
    show Nat.testBit (3939035840 * 2 ^ 32 + 3939033088) (idx6 x) = Nat.testBit (3939035840 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
    rw [sum_eq]
