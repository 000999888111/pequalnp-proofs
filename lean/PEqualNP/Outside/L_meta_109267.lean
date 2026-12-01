import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_109267_aux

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

inductive BT where
  | lf : BT
  | nd : BT → List ℕ → BT → BT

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
  | .lf, _ => false
  | .nd l k r, x => leqL x k || (if ltL x k then l.mem x else r.mem x)

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l k r => l.toList ++ k :: r.toList

theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .lf, x, h => by simp [BT.mem] at h
  | .nd l k r, x, hm => by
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

def treeTest (check : List ℕ → Bool) : BT → Bool
  | .lf => true
  | .nd l k r => check k && treeTest check l && treeTest check r

theorem treeTest_node {check : List ℕ → Bool} {l r : BT} {k : List ℕ}
    (hk : check k = true) (hl : treeTest check l = true) (hr : treeTest check r = true) :
    treeTest check (.nd l k r) = true := by simp [treeTest, hk, hl, hr]

theorem treeTest_sound {check : List ℕ → Bool} (tree : BT) (ok : treeTest check tree = true)
    (k : List ℕ) (mem : k ∈ tree.toList) : check k = true := by
  induction tree with
  | lf => simp [BT.toList] at mem
  | nd l x r ihl ihr =>
    simp only [treeTest, Bool.and_eq_true] at ok
    simp only [BT.toList, List.mem_append, List.mem_cons] at mem
    rcases mem with h | h | h
    · exact ihl ok.1.2 h
    · exact h ▸ ok.1.1
    · exact ihr ok.2 h

namespace StateData

def L_ : List ℕ := [33,65,129,257,513,34,66,130,258,514,36,68,132,260,516,40,72,136,264,520,48,80,144,272,528]
def M_ : ℕ := 33554431
def Y_ : ℕ := 8655971
def XS_ : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def PD_ : List (ℕ × ℕ) := [(10,13670),(1,12983890),(2,2429307),(15,363),(3,1349359),(4,808229),(5,13504),(20,11),(8,36983),(9,22121),(12,7202),(7,72779),(13,67),(16,231),(14,1651),(11,1249),(17,33),(18,66),(6,394290),(21,7),(19,51),(22,1),(23,2),(24,1)]
def PM_ : List (ℕ × ℕ) := [(11,8655971),(3,8655971),(15,8655971),(13,8655971)]
def G_ : List (List ℕ) := []

abbrev a : ℕ := 1082401
abbrev b : ℕ := 31744
abbrev c : ℕ := 8659208
abbrev d : ℕ := 2164802
abbrev e : ℕ := 4329604
abbrev f : ℕ := 17318416
abbrev g : ℕ := 1015808
abbrev h : ℕ := 32505856
abbrev i : ℕ := 31
abbrev j : ℕ := 992
abbrev k : ℕ := 33521664
abbrev l : ℕ := 1023
abbrev m : ℕ := 8682760
abbrev n : ℕ := 17333776
abbrev o : ℕ := 2194498
abbrev q : ℕ := 5214340
abbrev r : ℕ := 32641156
abbrev s : ℕ := 33047056
abbrev t : ℕ := 17809936
abbrev u : ℕ := 33525892
abbrev v : ℕ := 33538576
abbrev w : ℕ := 5412005
abbrev x : ℕ := 10824010
abbrev y : ℕ := 3247203
abbrev z : ℕ := 9741609
abbrev w25 : ℕ := 4330468
abbrev w26 : ℕ := 4329631
abbrev w27 : ℕ := 1113121
abbrev w28 : ℕ := 19483218
abbrev w29 : ℕ := 25977624
abbrev w30 : ℕ := 18400817
abbrev w31 : ℕ := 4330495
abbrev w32 : ℕ := 21648020
abbrev w33 : ℕ := 6494406
abbrev w34 : ℕ := 12988812
abbrev w35 : ℕ := 17318431
abbrev w36 : ℕ := 17318896
abbrev w37 : ℕ := 17318911
abbrev w38 : ℕ := 32573506
abbrev w39 : ℕ := 3115074
abbrev w40 : ℕ := 32472030
abbrev w41 : ℕ := 2065441
abbrev w42 : ℕ := 32539681
abbrev w43 : ℕ := 24895223
abbrev w44 : ℕ := 31389629
abbrev w45 : ℕ := 33522687
abbrev w46 : ℕ := 1047552
abbrev w47 : ℕ := 32537600
abbrev w48 : ℕ := 8659231
abbrev w49 : ℕ := 8659944
abbrev w50 : ℕ := 31775
abbrev w51 : ℕ := 32736
abbrev w52 : ℕ := 29224827
abbrev w53 : ℕ := 33542804
abbrev w54 : ℕ := 16236015
abbrev w55 : ℕ := 33523778
abbrev w56 : ℕ := 33182356
abbrev w57 : ℕ := 22008468
abbrev w58 : ℕ := 8659967
abbrev w59 : ℕ := 9764137
abbrev w60 : ℕ := 33522721
abbrev w61 : ℕ := 33062416
abbrev w62 : ℕ := 17825296
abbrev w63 : ℕ := 1083361
abbrev w64 : ℕ := 1082431
abbrev w65 : ℕ := 32767
abbrev w66 : ℕ := 33553408
abbrev w67 : ℕ := 19496530
abbrev w68 : ℕ := 25984792
abbrev w69 : ℕ := 1048575
abbrev w70 : ℕ := 32538623
abbrev w71 : ℕ := 18415153
abbrev w72 : ℕ := 17334256
abbrev w73 : ℕ := 17333791
abbrev w74 : ℕ := 8665352
abbrev w75 : ℕ := 33553439
abbrev w76 : ℕ := 33554400
abbrev w77 : ℕ := 6263973
abbrev w78 : ℕ := 19909202
abbrev w79 : ℕ := 32674981
abbrev w80 : ℕ := 33114706
abbrev w81 : ℕ := 4330628
abbrev w82 : ℕ := 8650752
abbrev w83 : ℕ := 8661256
abbrev w84 : ℕ := 21648031
abbrev w85 : ℕ := 21648372
abbrev w86 : ℕ := 2164831
abbrev w87 : ℕ := 2165730
abbrev w88 : ℕ := 7313606
abbrev w89 : ℕ := 32708806
abbrev w90 : ℕ := 24871671
abbrev w91 : ℕ := 10845514
abbrev w92 : ℕ := 21648383
abbrev w93 : ℕ := 33553936
abbrev w94 : ℕ := 31359933
abbrev w95 : ℕ := 33523711
abbrev w96 : ℕ := 33540690
abbrev w97 : ℕ := 33526949
abbrev w98 : ℕ := 1086497
abbrev w99 : ℕ := 18859569
abbrev w100 : ℕ := 33080881
abbrev w101 : ℕ := 17334271
abbrev w102 : ℕ := 16220655

def t0 : BT := (.nd (.nd (.nd (.nd .lf [2,w74,w53] .lf) [3,6144,c,w53] .lf) [3,g,w74,w56] (.nd .lf [3,a,o,w31,w82] .lf)) [3,e,w74,v] (.nd (.nd .lf [3,q,w74,s] .lf) [3,c,w96,33553969] (.nd .lf [3,w74,f,u] .lf)))

def t1 : BT := (.nd (.nd (.nd .lf [3,w74,w32,k] .lf) [3,w74,w57,h] (.nd .lf [3,8681736,f,u] .lf)) [3,m,f,33526916] (.nd (.nd .lf [3,m,w30,w53] .lf) [3,m,w97,33528006] (.nd .lf [3,m,w97,w53] .lf)))

def t2 : BT := .nd t0 [3,w74,t,r] t1

def t3 : BT := (.nd (.nd (.nd .lf [3,f,24872695,u] .lf) [4,i,a,o,w25,w82] (.nd .lf [4,j,a,o,w26,w82] .lf)) [4,l,a,d,m,u] (.nd (.nd .lf [4,l,a,o,e,w82] .lf) [4,l,w98,o,c] (.nd .lf [4,l,w41,d,m,r] .lf)))

def t4 : BT := (.nd (.nd (.nd .lf [4,l,d,q,m,w42] .lf) [4,l,o,w,z] (.nd .lf [4,l,o,w,w34] .lf)) [4,l,o,w,w30] (.nd (.nd .lf [4,l,o,w,w32] .lf) [4,l,o,z,w34] (.nd .lf [4,l,o,w30,w32] .lf)))

def t5 : BT := .nd t3 [4,l,d,e,m,w60] t4

def t6 : BT := .nd t2 [3,w59,x,v] t5

def t7 : BT := (.nd (.nd (.nd (.nd .lf [4,l,y,w33,n] .lf) [4,l,w81,c,n] .lf) [4,l,w,w33,n] (.nd .lf [4,l,w,z,n] .lf)) [4,l,w,w34,n] (.nd (.nd .lf [4,l,z,w34,n] .lf) [4,1024,m,f,u] (.nd .lf [4,5119,a,o,c] .lf)))

def t8 : BT := (.nd (.nd (.nd .lf [4,6144,y,c,k] .lf) [4,6144,e,c,v] (.nd .lf [4,6144,q,c,s] .lf)) [4,6144,c,f,u] (.nd (.nd .lf [4,6144,c,t,r] .lf) [4,6144,c,w32,k] (.nd .lf [4,6144,c,w57,h] .lf)))

def t9 : BT := .nd t7 [4,6144,g,c,w56] t8

def t10 : BT := (.nd (.nd (.nd .lf [4,28539,a,d,m] .lf) [4,28539,a,m,f] (.nd .lf [4,30720,e,c,v] .lf)) [4,30720,q,c,s] (.nd (.nd .lf [4,30720,c,f,u] .lf) [4,30720,c,t,r] (.nd .lf [4,b,a,d,w31,w82] .lf)))

def t11 : BT := (.nd (.nd (.nd .lf [4,b,1082467,w31,c] .lf) [4,b,w41,e,w58,w38] (.nd .lf [4,b,d,e,w58,w60] .lf)) [4,b,2164835,c,w37] (.nd (.nd .lf [4,b,w39,e,w58,w42] .lf) [4,b,y,w31,z] (.nd .lf [4,b,y,w31,x] .lf)))

def t12 : BT := .nd t10 [4,b,a,e,w58,w55] t11

def t13 : BT := .nd t9 [4,15855,w27,d,c] t12

def t14 : BT := .nd t6 [4,l,y,w,n] t13

def t15 : BT := (.nd (.nd (.nd (.nd .lf [4,b,y,w31,w28] .lf) [4,b,y,w,w37] .lf) [4,b,y,w33,w37] (.nd .lf [4,b,y,z,w37] .lf)) [4,b,y,z,u] (.nd (.nd .lf [4,b,y,z,v] .lf) [4,b,y,x,w37] (.nd .lf [4,b,y,x,u] .lf)))

def t16 : BT := (.nd (.nd (.nd .lf [4,b,e,c,33540624] .lf) [4,b,e,w83,v] (.nd .lf [4,b,w31,z,x] .lf)) [4,b,w31,w30,w28] (.nd (.nd .lf [4,b,w81,c,v] .lf) [4,b,q,c,33049104] (.nd .lf [4,b,q,w83,s] .lf)))

def t17 : BT := .nd t15 [4,b,y,x,v] t16

def t18 : BT := (.nd (.nd (.nd .lf [4,b,w,w33,w37] .lf) [4,b,w,c,w53] (.nd .lf [4,b,w,z,v] .lf)) [4,b,w,w34,v] (.nd (.nd .lf [4,b,w77,c,w53] .lf) [4,b,w33,c,w53] (.nd .lf [4,b,w33,x,v] .lf)))

def t19 : BT := (.nd (.nd (.nd .lf [4,b,w88,c,w53] .lf) [4,b,c,f,33526916] (.nd .lf [4,b,c,17320464,u] .lf)) [4,b,c,t,32642180] (.nd (.nd .lf [4,b,c,17811984,r] .lf) [4,b,c,w30,w53] (.nd .lf [4,b,c,w99,w53] .lf)))

def t20 : BT := .nd t18 [4,b,w33,w34,v] t19

def t21 : BT := .nd t17 [4,b,5215364,c,s] t20

def t22 : BT := (.nd (.nd (.nd .lf [4,b,c,w78,w53] .lf) [4,b,c,w79,w53] (.nd .lf [4,b,c,w89,w53] .lf)) [4,b,c,w100,w53] (.nd (.nd .lf [4,b,c,w80,w53] .lf) [4,b,c,w97,33528006] (.nd .lf [4,b,c,w97,w53] .lf)))

def t23 : BT := (.nd (.nd (.nd .lf [4,b,c,33539633,w96] .lf) [4,b,c,33539633,w53] (.nd .lf [4,b,c,w96,w53] .lf)) [4,b,w83,f,u] (.nd (.nd .lf [4,b,w83,t,r] .lf) [4,b,z,x,w37] (.nd .lf [4,b,z,x,u] .lf)))

def t24 : BT := .nd t22 [4,b,c,33528006,w53] t23

def t25 : BT := (.nd (.nd (.nd .lf [4,b,z,w34,v] .lf) [4,b,z,w30,u] (.nd .lf [4,b,z,w29,u] .lf)) [4,b,x,w34,v] (.nd (.nd .lf [4,b,x,w28,u] .lf) [4,b,x,w29,u] (.nd .lf [4,b,w30,w29,u] .lf)))

def t26 : BT := (.nd (.nd (.nd .lf [4,31810,a,w31,c] .lf) [4,g,e,w74,s] (.nd .lf [4,g,c,33095217,w80] .lf)) [4,g,w74,f,r] (.nd (.nd .lf [4,g,w74,w32,h] .lf) [4,g,8681736,f,r] (.nd .lf [4,g,m,f,32642180] .lf)))

def t27 : BT := .nd t25 [4,b,w28,w29,u] t26

def t28 : BT := .nd t24 [4,b,z,x,v] t27

def t29 : BT := .nd t21 [4,b,c,w28,w53] t28

def t30 : BT := .nd t14 [4,b,y,w31,w30] t29

def t31 : BT := (.nd (.nd (.nd (.nd .lf [4,g,m,w79,w89] .lf) [4,g,m,w79,w56] .lf) [4,g,w59,x,s] (.nd .lf [4,g,f,24872695,r] .lf)) [4,1016832,m,f,r] (.nd (.nd .lf [4,a,d,8682496,u] .lf) [4,a,d,m,33525760] (.nd .lf [4,a,d,m,u] .lf)))

def t32 : BT := (.nd (.nd (.nd .lf [4,a,d,w101,25977855] .lf) [4,a,d,w90,u] (.nd .lf [4,a,o,w31,c] .lf)) [4,a,o,w31,c,k] (.nd (.nd .lf [4,a,o,w31,w48] .lf) [4,a,o,w31,w49] (.nd .lf [4,a,o,w31,w58] .lf)))

def t33 : BT := .nd t31 [4,a,d,w59,u] t32

def t34 : BT := (.nd (.nd (.nd .lf [4,a,o,w31,z] .lf) [4,a,o,w31,x] (.nd .lf [4,a,o,w31,w91] .lf)) [4,a,o,w31,w34] (.nd (.nd .lf [4,a,o,w31,12988831] .lf) [4,a,o,w31,12989420] (.nd .lf [4,a,o,w31,12989439] .lf)))

def t35 : BT := (.nd (.nd (.nd .lf [4,a,o,w31,f] .lf) [4,a,o,w31,w35] (.nd .lf [4,a,o,w31,w36] .lf)) [4,a,o,w31,w37] (.nd (.nd .lf [4,a,o,w31,n] .lf) [4,a,o,w31,w30] (.nd .lf [4,a,o,w31,w28] .lf)))

def t36 : BT := .nd t34 [4,a,o,w31,w54] t35

def t37 : BT := .nd t33 [4,a,o,w31,m] t36

def t38 : BT := (.nd (.nd (.nd .lf [4,a,o,w31,w32] .lf) [4,a,o,w31,w84] (.nd .lf [4,a,o,w31,w85] .lf)) [4,a,o,w31,w92] (.nd (.nd .lf [4,a,o,w31,w43] .lf) [4,a,o,c,29223936] (.nd .lf [4,a,o,m,u] .lf)))

def t39 : BT := (.nd (.nd (.nd .lf [4,a,o,f,w92] .lf) [4,a,o,f,29223936] (.nd .lf [4,a,o,w35,w85] .lf)) [4,a,o,w36,w84] (.nd (.nd .lf [4,a,o,w37,w32] .lf) [4,a,w39,m,u] (.nd .lf [4,a,y,m,u] .lf)))

def t40 : BT := .nd t38 [4,a,o,x,w37] t39

def t41 : BT := (.nd (.nd (.nd .lf [4,a,e,w101,w68] .lf) [4,a,e,w67,w93] (.nd .lf [4,a,w31,c,w94] .lf)) [4,a,w31,w34,n] (.nd (.nd .lf [4,a,w31,f,w67] .lf) [4,a,w31,f,w94] (.nd .lf [4,a,w31,n,w28] .lf)))

def t42 : BT := (.nd (.nd (.nd .lf [4,a,w33,n,u] .lf) [4,a,w88,m,u] (.nd .lf [4,a,c,w96,w93] .lf)) [4,a,w58,f,w55] (.nd (.nd .lf [4,a,m,x,u] .lf) [4,a,m,x,v] (.nd .lf [4,a,m,w91,u] .lf)))

def t43 : BT := .nd t41 [4,a,w33,m,u] t42

def t44 : BT := .nd t40 [4,a,e,w58,w55] t43

def t45 : BT := .nd t37 [4,a,o,w31,w67] t44

def t46 : BT := (.nd (.nd (.nd (.nd .lf [4,a,m,f,u] .lf) [4,a,m,f,w53] .lf) [4,a,m,n,u] (.nd .lf [4,a,m,t,w56] .lf)) [4,a,m,t,u] (.nd (.nd .lf [4,a,m,w30,u] .lf) [4,a,m,w32,u] (.nd .lf [4,a,m,w32,v] .lf)))

def t47 : BT := (.nd (.nd (.nd .lf [4,a,m,w57,u] .lf) [4,a,m,w29,u] (.nd .lf [4,a,m,w68,u] .lf)) [4,a,m,w44,u] (.nd (.nd .lf [4,a,m,w38,u] .lf) [4,a,m,w89,u] (.nd .lf [4,a,m,s,u] .lf)))

def t48 : BT := .nd t46 [4,a,m,w57,s] t47

def t49 : BT := (.nd (.nd (.nd .lf [4,a,m,w55,u] .lf) [4,a,m,u,33528006] (.nd .lf [4,a,m,u,v] .lf)) [4,a,m,u,w53] (.nd (.nd .lf [4,a,w59,f,u] .lf) [4,a,f,w90,u] (.nd .lf [4,a,f,w68,u] .lf)))

def t50 : BT := (.nd (.nd (.nd .lf [4,1083391,e,c,v] .lf) [4,w98,d,m,k] (.nd .lf [4,1088545,d,c,k] .lf)) [4,1096737,d,c,k] (.nd (.nd .lf [4,w27,d,c,33538048] .lf) [4,w27,d,c,v] (.nd .lf [4,w27,d,8675592,k] .lf)))

def t51 : BT := .nd t49 [4,a,n,w29,u] t50

def t52 : BT := .nd t48 [4,a,m,w56,u] t51

def t53 : BT := (.nd (.nd (.nd .lf [4,w27,d,w43,v] .lf) [4,w27,2181186,c,k] (.nd .lf [4,w27,w39,c,v] .lf)) [4,w27,w,c,v] (.nd (.nd .lf [4,w27,c,x,v] .lf) [4,w27,c,w28,v] (.nd .lf [4,w27,c,w78,v] .lf)))

def t54 : BT := (.nd (.nd (.nd .lf [4,w27,c,w38,v] .lf) [4,w27,c,w80,v] (.nd .lf [4,w27,c,w55,v] .lf)) [4,w27,c,v,w96] (.nd (.nd .lf [4,w27,x,w28,k] .lf) [4,w27,x,w29,k] (.nd .lf [4,w27,w28,w29,k] .lf)))

def t55 : BT := .nd t53 [4,w27,c,w44,v] t54

def t56 : BT := (.nd (.nd (.nd .lf [4,w41,w39,m,r] .lf) [4,w41,m,f,u] (.nd .lf [4,w41,m,t,r] .lf)) [4,2096161,d,c,v] (.nd (.nd .lf [4,2096161,w39,c,s] .lf) [4,d,y,m,u] (.nd .lf [4,d,w,m,u] .lf)))

def t57 : BT := (.nd (.nd (.nd .lf [4,d,w,n,u] .lf) [4,d,w,w71,k] (.nd .lf [4,d,w77,m,u] .lf)) [4,d,c,w59,v] (.nd (.nd .lf [4,d,c,w71,v] .lf) [4,d,c,18873905,v] (.nd .lf [4,d,c,32441310,v] .lf)))

def t58 : BT := .nd t56 [4,d,w,w59,k] t57

def t59 : BT := .nd t55 [4,w41,d,m,u] t58

def t60 : BT := .nd t52 [4,w27,d,x,v] t59

def t61 : BT := .nd t45 [4,a,m,w54,u] t60

def t62 : BT := .nd t30 [4,g,m,w30,w56] t61

def t63 : BT := (.nd (.nd (.nd (.nd .lf [4,d,c,32570401,v] .lf) [4,d,c,33095217,v] .lf) [4,d,c,v,33553441] (.nd .lf [4,d,c,v,33553969] .lf)) [4,d,m,w29,u] (.nd (.nd .lf [4,d,m,w40,u] .lf) [4,d,m,w42,u] (.nd .lf [4,d,m,w79,u] .lf)))

def t64 : BT := (.nd (.nd (.nd .lf [4,d,m,u,w97] .lf) [4,d,w59,w29,k] (.nd .lf [4,d,n,w29,u] .lf)) [4,d,w71,w29,k] (.nd (.nd .lf [4,o,w31,c,z] .lf) [4,o,w31,c,w40] (.nd .lf [4,o,w31,f,w30] .lf)))

def t65 : BT := .nd t63 [4,d,m,w60,u] t64

def t66 : BT := (.nd (.nd (.nd .lf [4,y,w,m,k] .lf) [4,y,w,n,k] (.nd .lf [4,y,w33,m,k] .lf)) [4,y,w33,n,k] (.nd (.nd .lf [4,e,c,16221679,k] .lf) [4,e,c,17324560,k] (.nd .lf [4,e,c,17332752,k] .lf)))

def t67 : BT := (.nd (.nd (.nd .lf [4,e,c,w96,w93] .lf) [4,e,w74,f,k] (.nd .lf [4,e,w74,t,h] .lf)) [4,e,8681736,f,k] (.nd (.nd .lf [4,e,m,x,v] .lf) [4,e,m,f,33522688] (.nd .lf [4,e,m,w30,v] .lf)))

def t68 : BT := .nd t66 [4,e,c,w95,v] t67

def t69 : BT := .nd t65 [4,o,w31,f,w40] t68

def t70 : BT := (.nd (.nd (.nd .lf [4,e,m,w60,v] .lf) [4,e,f,24872695,k] (.nd .lf [4,w81,c,n,k] .lf)) [4,w81,m,f,k] (.nd (.nd .lf [4,q,c,s,w95] .lf) [4,q,c,w61,w80] (.nd .lf [4,q,w74,f,h] .lf)))

def t71 : BT := (.nd (.nd (.nd .lf [4,q,m,x,s] .lf) [4,q,m,f,32506880] (.nd .lf [4,q,m,w30,s] .lf)) [4,q,m,w42,w38] (.nd (.nd .lf [4,q,m,w42,s] .lf) [4,q,f,24872695,h] (.nd .lf [4,5215364,m,f,h] .lf)))

def t72 : BT := .nd t70 [4,q,8681736,f,h] t71

def t73 : BT := (.nd (.nd (.nd .lf [4,w,w33,n,k] .lf) [4,w,c,n,u] (.nd .lf [4,w,c,w71,k] .lf)) [4,w,m,f,u] (.nd (.nd .lf [4,w,m,w30,k] .lf) [4,w,m,w32,k] (.nd .lf [4,w,z,n,k] .lf)))

def t74 : BT := (.nd (.nd (.nd .lf [4,w,w34,n,k] .lf) [4,w77,w88,m,h] (.nd .lf [4,w77,m,f,u] .lf)) [4,w77,m,w57,h] (.nd (.nd .lf [4,c,f,w95,u] .lf) [4,c,f,w55,33553441] (.nd .lf [4,c,n,w28,u] .lf)))

def t75 : BT := .nd t73 [4,w,w59,f,k] t74

def t76 : BT := .nd t72 [4,w,w33,m,k] t75

def t77 : BT := .nd t69 [4,e,m,w60,w55] t76

def t78 : BT := (.nd (.nd (.nd (.nd .lf [4,c,t,32570401,w38] .lf) [4,c,t,r,w95] .lf) [4,c,w62,w78,r] (.nd .lf [4,c,w71,w28,k] .lf)) [4,c,18873905,w78,h] (.nd (.nd .lf [4,m,x,f,u] .lf) [4,m,x,t,r] (.nd .lf [4,m,f,w30,u] .lf)))

def t79 : BT := (.nd (.nd (.nd .lf [4,m,f,w42,u] .lf) [4,m,f,w79,u] (.nd .lf [4,m,f,w60,u] .lf)) [4,m,f,u,w97] (.nd (.nd .lf [4,m,t,w30,r] .lf) [4,m,w30,w32,k] (.nd .lf [4,m,w30,w57,h] .lf)))

def t80 : BT := .nd t78 [4,m,f,w40,u] t79

def t81 : BT := (.nd (.nd (.nd .lf [4,w59,x,f,k] .lf) [4,w59,x,t,h] (.nd .lf [5,i,j,a,d,m,u] .lf)) [5,i,j,a,o,e,w82] (.nd (.nd .lf [5,i,j,w98,o,c] .lf) [5,i,j,w41,d,m,r] (.nd .lf [5,i,j,d,e,m,w60] .lf)))

def t82 : BT := (.nd (.nd (.nd .lf [5,i,j,o,w,z] .lf) [5,i,j,o,w,w34] (.nd .lf [5,i,j,o,w,w30] .lf)) [5,i,j,o,w,w32] (.nd (.nd .lf [5,i,j,o,z,w34] .lf) [5,i,j,o,w30,w32] (.nd .lf [5,i,j,y,w,n] .lf)))

def t83 : BT := .nd t81 [5,i,j,d,q,m,w42] t82

def t84 : BT := .nd t80 [4,z,w34,n,k] t83

def t85 : BT := (.nd (.nd (.nd .lf [5,i,j,w81,c,n] .lf) [5,i,j,w,w33,n] (.nd .lf [5,i,j,w,z,n] .lf)) [5,i,j,w,w34,n] (.nd (.nd .lf [5,i,j,z,w34,n] .lf) [5,i,5088,a,o,c] (.nd .lf [5,i,b,a,d,w25,w82] .lf)))

def t86 : BT := (.nd (.nd (.nd .lf [5,i,b,w41,e,w49,w38] .lf) [5,i,b,d,e,w49,w60] (.nd .lf [5,i,b,w39,e,w49,w42] .lf)) [5,i,b,y,w25,z] (.nd (.nd .lf [5,i,b,y,w25,x] .lf) [5,i,b,y,w25,w30] (.nd .lf [5,i,b,y,w25,w28] .lf)))

def t87 : BT := .nd t85 [5,i,b,a,e,w49,w55] t86

def t88 : BT := (.nd (.nd (.nd .lf [5,i,b,y,w33,w36] .lf) [5,i,b,y,z,w36] (.nd .lf [5,i,b,y,x,w36] .lf)) [5,i,b,w25,z,x] (.nd (.nd .lf [5,i,b,w25,w30,w28] .lf) [5,i,b,w,w33,w36] (.nd .lf [5,i,b,z,x,w36] .lf)))

def t89 : BT := (.nd (.nd (.nd .lf [5,i,a,d,w72,25977848] .lf) [5,i,a,o,w25,c] (.nd .lf [5,i,a,o,w25,c,k] .lf)) [5,i,a,o,w25,w48] (.nd (.nd .lf [5,i,a,o,w25,w49] .lf) [5,i,a,o,w25,m] (.nd .lf [5,i,a,o,w25,z] .lf)))

def t90 : BT := .nd t88 [5,i,a,d,m,u] t89

def t91 : BT := .nd t87 [5,i,b,y,w,w36] t90

def t92 : BT := .nd t84 [5,i,j,y,w33,n] t91

def t93 : BT := .nd t77 [4,c,n,w60,u] t92

def t94 : BT := (.nd (.nd (.nd (.nd .lf [5,i,a,o,w25,w91] .lf) [5,i,a,o,w25,w34] .lf) [5,i,a,o,w25,12989420] (.nd .lf [5,i,a,o,w25,w54] .lf)) [5,i,a,o,w25,f] (.nd (.nd .lf [5,i,a,o,w25,w35] .lf) [5,i,a,o,w25,w36] (.nd .lf [5,i,a,o,w25,n] .lf)))

def t95 : BT := (.nd (.nd (.nd .lf [5,i,a,o,w25,w28] .lf) [5,i,a,o,w25,w67] (.nd .lf [5,i,a,o,w25,w32] .lf)) [5,i,a,o,w25,w85] (.nd (.nd .lf [5,i,a,o,w25,w43] .lf) [5,i,a,o,w31,c] (.nd .lf [5,i,a,o,w31,f] .lf)))

def t96 : BT := .nd t94 [5,i,a,o,w25,w30] t95

def t97 : BT := (.nd (.nd (.nd .lf [5,i,a,o,x,w36] .lf) [5,i,a,o,f,w85] (.nd .lf [5,i,a,o,f,29223963] .lf)) [5,i,a,o,w36,w32] (.nd (.nd .lf [5,i,a,e,w49,w55] .lf) [5,i,a,e,w72,w68] (.nd .lf [5,i,a,w25,c,w94] .lf)))

def t98 : BT := (.nd (.nd (.nd .lf [5,i,a,w25,f,w67] .lf) [5,i,a,w25,f,w94] (.nd .lf [5,i,a,w25,n,w28] .lf)) [5,i,a,w49,f,w55] (.nd (.nd .lf [5,i,a,m,f,u] .lf) [5,i,w63,e,c,v] (.nd .lf [5,i,w27,d,c,v] .lf)))

def t99 : BT := .nd t97 [5,i,a,w25,w34,n] t98

def t100 : BT := .nd t96 [5,i,a,o,c,29223963] t99

def t101 : BT := (.nd (.nd (.nd .lf [5,i,o,w25,c,w40] .lf) [5,i,o,w25,f,w30] (.nd .lf [5,i,o,w25,f,w40] .lf)) [5,33,b,d,c,w37] (.nd (.nd .lf [5,66,b,a,w31,c] .lf) [5,495,b,a,e,c] (.nd .lf [5,891,b,d,c,f] .lf)))

def t102 : BT := (.nd (.nd (.nd .lf [5,j,b,a,d,w26,w82] .lf) [5,j,b,a,e,w48,w55] (.nd .lf [5,j,b,w41,e,w48,w38] .lf)) [5,j,b,d,e,w48,w60] (.nd (.nd .lf [5,j,b,w39,e,w48,w42] .lf) [5,j,b,y,w26,z] (.nd .lf [5,j,b,y,w26,x] .lf)))

def t103 : BT := .nd t101 [5,j,4127,a,o,c] t102

def t104 : BT := (.nd (.nd (.nd .lf [5,j,b,y,w26,w28] .lf) [5,j,b,y,w,w35] (.nd .lf [5,j,b,y,w33,w35] .lf)) [5,j,b,y,z,w35] (.nd (.nd .lf [5,j,b,y,x,w35] .lf) [5,j,b,w26,z,x] (.nd .lf [5,j,b,w26,w30,w28] .lf)))

def t105 : BT := (.nd (.nd (.nd .lf [5,j,b,z,x,w35] .lf) [5,j,a,d,m,u] (.nd .lf [5,j,a,d,w73,25977631] .lf)) [5,j,a,o,w26,c] (.nd (.nd .lf [5,j,a,o,w26,c,k] .lf) [5,j,a,o,w26,w48] (.nd .lf [5,j,a,o,w26,w49] .lf)))

def t106 : BT := .nd t104 [5,j,b,w,w33,w35] t105

def t107 : BT := .nd t103 [5,j,b,y,w26,w30] t106

def t108 : BT := .nd t100 [5,i,o,w25,c,z] t107

def t109 : BT := (.nd (.nd (.nd (.nd .lf [5,j,a,o,w26,z] .lf) [5,j,a,o,w26,x] .lf) [5,j,a,o,w26,w91] (.nd .lf [5,j,a,o,w26,w34] .lf)) [5,j,a,o,w26,12988831] (.nd (.nd .lf [5,j,a,o,w26,w54] .lf) [5,j,a,o,w26,f] (.nd .lf [5,j,a,o,w26,w35] .lf)))

def t110 : BT := (.nd (.nd (.nd .lf [5,j,a,o,w26,n] .lf) [5,j,a,o,w26,w30] (.nd .lf [5,j,a,o,w26,w28] .lf)) [5,j,a,o,w26,w67] (.nd (.nd .lf [5,j,a,o,w26,w32] .lf) [5,j,a,o,w26,w84] (.nd .lf [5,j,a,o,w26,w43] .lf)))

def t111 : BT := .nd t109 [5,j,a,o,w26,w36] t110

def t112 : BT := (.nd (.nd (.nd .lf [5,j,a,o,w31,f] .lf) [5,j,a,o,c,29224800] (.nd .lf [5,j,a,o,x,w35] .lf)) [5,j,a,o,f,w84] (.nd (.nd .lf [5,j,a,o,f,29224800] .lf) [5,j,a,o,w35,w32] (.nd .lf [5,j,a,e,w48,w55] .lf)))

def t113 : BT := (.nd (.nd (.nd .lf [5,j,a,w26,c,w94] .lf) [5,j,a,w26,w34,n] (.nd .lf [5,j,a,w26,f,w67] .lf)) [5,j,a,w26,f,w94] (.nd (.nd .lf [5,j,a,w26,n,w28] .lf) [5,j,a,w48,f,w55] (.nd .lf [5,j,a,m,f,u] .lf)))

def t114 : BT := .nd t112 [5,j,a,e,w73,w68] t113

def t115 : BT := .nd t111 [5,j,a,o,w31,c] t114

def t116 : BT := (.nd (.nd (.nd .lf [5,j,w27,d,c,v] .lf) [5,j,o,w26,c,z] (.nd .lf [5,j,o,w26,c,w40] .lf)) [5,j,o,w26,f,w30] (.nd (.nd .lf [5,j,o,w26,f,w40] .lf) [5,l,1024,e,c,n] (.nd .lf [5,l,4096,a,o,c] .lf)))

def t117 : BT := (.nd (.nd (.nd .lf [5,l,29696,e,c,f] .lf) [5,l,b,a,d,e,w82] (.nd .lf [5,l,b,a,d,c,u] .lf)) [5,l,b,a,d,8675592] (.nd (.nd .lf [5,l,b,a,2181186,c] .lf) [5,l,b,a,w39,c,r] (.nd .lf [5,l,b,a,e,c,w55] .lf)))

def t118 : BT := .nd t116 [5,l,15360,a,d,c] t117

def t119 : BT := (.nd (.nd (.nd .lf [5,l,b,a,4330132,c] .lf) [5,l,b,a,q,c,w38] (.nd .lf [5,l,b,a,w33,x] .lf)) [5,l,b,a,w33,w34] (.nd (.nd .lf [5,l,b,a,w33,w28] .lf) [5,l,b,a,w33,w32] (.nd .lf [5,l,b,a,x,w34] .lf)))

def t120 : BT := (.nd (.nd (.nd .lf [5,l,b,a,x,w29] .lf) [5,l,b,a,w34,w32] (.nd .lf [5,l,b,a,w34,w29] .lf)) [5,l,b,a,w28,w32] (.nd (.nd .lf [5,l,b,a,w28,w29] .lf) [5,l,b,a,w32,w29] (.nd .lf [5,l,b,1082467,e,c] .lf)))

def t121 : BT := .nd t119 [5,l,b,a,x,w28] t120

def t122 : BT := .nd t118 [5,l,b,a,e,8659736] t121

def t123 : BT := .nd t115 [5,j,w64,e,c,v] t122

def t124 : BT := .nd t108 [5,j,a,o,w26,m] t123

def t125 : BT := .nd t93 [5,i,a,o,w25,x] t124

def t126 : BT := .nd t62 [4,d,c,32457694,k] t125

def t127 : BT := (.nd (.nd (.nd (.nd .lf [5,l,b,w41,d,c,r] .lf) [5,l,b,w41,e,c,w38] .lf) [5,l,b,d,e,c,w60] (.nd .lf [5,l,b,d,q,c,w42] .lf)) [5,l,b,d,w,z] (.nd (.nd .lf [5,l,b,d,w,w34] .lf) [5,l,b,d,w,w30] (.nd .lf [5,l,b,d,w,w32] .lf)))

def t128 : BT := (.nd (.nd (.nd .lf [5,l,b,d,8659340,f] .lf) [5,l,b,d,z,w34] (.nd .lf [5,l,b,d,z,w30] .lf)) [5,l,b,d,z,w29] (.nd (.nd .lf [5,l,b,d,w34,w32] .lf) [5,l,b,d,w34,w29] (.nd .lf [5,l,b,d,w30,w32] .lf)))

def t129 : BT := .nd t127 [5,l,b,d,c,17318548] t128

def t130 : BT := (.nd (.nd (.nd .lf [5,l,b,d,w32,w29] .lf) [5,l,b,2164835,c,f] (.nd .lf [5,l,b,w39,e,c,w42] .lf)) [5,l,b,y,e,z] (.nd (.nd .lf [5,l,b,y,e,x] .lf) [5,l,b,y,e,w30] (.nd .lf [5,l,b,y,e,w28] .lf)))

def t131 : BT := (.nd (.nd (.nd .lf [5,l,b,y,w,f] .lf) [5,l,b,y,w33,c] (.nd .lf [5,l,b,y,w33,f] .lf)) [5,l,b,y,c,w30] (.nd (.nd .lf [5,l,b,y,c,w28] .lf) [5,l,b,y,z,f] (.nd .lf [5,l,b,y,x,f] .lf)))

def t132 : BT := .nd t130 [5,l,b,y,w,c] t131

def t133 : BT := .nd t129 [5,l,b,d,w30,w29] t132

def t134 : BT := (.nd (.nd (.nd .lf [5,l,b,e,w83,f] .lf) [5,l,b,e,z,x] (.nd .lf [5,l,b,e,z,w30] .lf)) [5,l,b,e,z,w29] (.nd (.nd .lf [5,l,b,e,x,w28] .lf) [5,l,b,e,x,w29] (.nd .lf [5,l,b,e,w30,w28] .lf)))

def t135 : BT := (.nd (.nd (.nd .lf [5,l,b,e,w28,w29] .lf) [5,l,b,w81,c,f] (.nd .lf [5,l,b,w,w33,c] .lf)) [5,l,b,w,w33,f] (.nd (.nd .lf [5,l,b,w,c,w30] .lf) [5,l,b,w,c,w32] (.nd .lf [5,l,b,w,z,f] .lf)))

def t136 : BT := .nd t134 [5,l,b,e,w30,w29] t135

def t137 : BT := (.nd (.nd (.nd .lf [5,l,b,w33,c,w28] .lf) [5,l,b,w33,c,w32] (.nd .lf [5,l,b,w33,x,f] .lf)) [5,l,b,w33,w34,f] (.nd (.nd .lf [5,l,b,c,w30,w28] .lf) [5,l,b,c,w30,w32] (.nd .lf [5,l,b,c,w28,w32] .lf)))

def t138 : BT := (.nd (.nd (.nd .lf [5,l,b,z,w34,f] .lf) [5,l,b,x,w34,f] (.nd .lf [5,l,31777,d,c,f] .lf)) [5,l,31810,a,e,c] (.nd (.nd .lf [5,l,31876,d,c,f] .lf) [5,l,32272,a,e,c] (.nd .lf [5,l,g,a,d,m,r] .lf)))

def t139 : BT := .nd t137 [5,l,b,z,x,f] t138

def t140 : BT := .nd t136 [5,l,b,w,w34,f] t139

def t141 : BT := .nd t133 [5,l,b,e,c,17320464] t140

def t142 : BT := (.nd (.nd (.nd (.nd .lf [5,l,a,d,e,m,k] .lf) [5,l,a,d,e,w102] .lf) [5,l,a,d,e,n] (.nd .lf [5,l,a,d,e,w73] .lf)) [5,l,a,d,e,w72] (.nd (.nd .lf [5,l,a,d,e,w101] .lf) [5,l,a,d,e,w67] (.nd .lf [5,l,a,d,w26,n] .lf)))

def t143 : BT := (.nd (.nd (.nd .lf [5,l,a,d,w31,n] .lf) [5,l,a,d,q,m,h] (.nd .lf [5,l,a,d,w,n] .lf)) [5,l,a,d,w33,n] (.nd (.nd .lf [5,l,a,d,c,v] .lf) [5,l,a,d,c,33539071] (.nd .lf [5,l,a,d,n,w29] .lf)))

def t144 : BT := .nd t142 [5,l,a,d,w25,n] t143

def t145 : BT := (.nd (.nd (.nd .lf [5,l,a,o,e,c] .lf) [5,l,a,o,e,c,k] (.nd .lf [5,l,a,o,e,w48] .lf)) [5,l,a,o,e,w49] (.nd (.nd .lf [5,l,a,o,e,w58] .lf) [5,l,a,o,e,m] (.nd .lf [5,l,a,o,e,z] .lf)))

def t146 : BT := (.nd (.nd (.nd .lf [5,l,a,o,e,w91] .lf) [5,l,a,o,e,w34] (.nd .lf [5,l,a,o,e,w54] .lf)) [5,l,a,o,e,f] (.nd (.nd .lf [5,l,a,o,e,w35] .lf) [5,l,a,o,e,w36] (.nd .lf [5,l,a,o,e,w37] .lf)))

def t147 : BT := .nd t145 [5,l,a,o,e,x] t146

def t148 : BT := .nd t144 [5,l,a,d,n,w52] t147

def t149 : BT := (.nd (.nd (.nd .lf [5,l,a,o,e,w30] .lf) [5,l,a,o,e,w28] (.nd .lf [5,l,a,o,e,w67] .lf)) [5,l,a,o,e,w32] (.nd (.nd .lf [5,l,a,o,e,w43] .lf) [5,l,a,o,w26,c] (.nd .lf [5,l,a,o,w26,f] .lf)))

def t150 : BT := (.nd (.nd (.nd .lf [5,l,a,o,w25,f] .lf) [5,l,a,o,w31,c] (.nd .lf [5,l,a,o,w31,f] .lf)) [5,l,a,o,w,c] (.nd (.nd .lf [5,l,a,o,w,f] .lf) [5,l,a,o,c,w34] (.nd .lf [5,l,a,o,c,w28] .lf)))

def t151 : BT := .nd t149 [5,l,a,o,w25,c] t150

def t152 : BT := (.nd (.nd (.nd .lf [5,l,a,o,x,f] .lf) [5,l,a,o,f,w32] (.nd .lf [5,l,a,o,f,w52] .lf)) [5,l,a,w39,c,s] (.nd (.nd .lf [5,l,a,y,e,n] .lf) [5,l,a,e,w33,n] (.nd .lf [5,l,a,e,c,w102] .lf)))

def t153 : BT := (.nd (.nd (.nd .lf [5,l,a,e,c,w94] .lf) [5,l,a,e,c,w55] (.nd .lf [5,l,a,e,c,v] .lf)) [5,l,a,e,m,n] (.nd (.nd .lf [5,l,a,e,z,n] .lf) [5,l,a,e,w34,n] (.nd .lf [5,l,a,e,f,w67] .lf)))

def t154 : BT := .nd t152 [5,l,a,e,c,n] t153

def t155 : BT := .nd t151 [5,l,a,o,c,w52] t154

def t156 : BT := .nd t148 [5,l,a,o,e,n] t155

def t157 : BT := .nd t141 [5,l,g,d,e,m,w42] t156

def t158 : BT := (.nd (.nd (.nd (.nd .lf [5,l,a,e,n,w28] .lf) [5,l,a,e,n,w67] .lf) [5,l,a,e,n,w43] (.nd .lf [5,l,a,e,n,w29] .lf)) [5,l,a,e,n,w68] (.nd (.nd .lf [5,l,a,e,n,w44] .lf) [5,l,a,w,c,n] (.nd .lf [5,l,a,c,w34,n] .lf)))

def t159 : BT := (.nd (.nd (.nd .lf [5,l,a,c,n,w28] .lf) [5,l,a,c,n,w52] (.nd .lf [5,l,a,c,t,w38] .lf)) [5,l,w64,e,c,n] (.nd (.nd .lf [5,l,w63,e,c,n] .lf) [5,l,1083391,e,c,n] (.nd .lf [5,l,w41,d,e,m,h] .lf)))

def t160 : BT := .nd t158 [5,l,a,c,f,w55] t159

def t161 : BT := (.nd (.nd (.nd .lf [5,l,d,e,w,n] .lf) [5,l,d,e,c,v] (.nd .lf [5,l,d,e,n,w29] .lf)) [5,l,d,e,n,w40] (.nd (.nd .lf [5,l,o,e,w,c] .lf) [5,l,o,e,w,f] (.nd .lf [5,l,o,e,c,z] .lf)))

def t162 : BT := (.nd (.nd (.nd .lf [5,l,o,e,c,w40] .lf) [5,l,o,e,x,f] (.nd .lf [5,l,o,e,f,w30] .lf)) [5,l,o,e,f,w40] (.nd (.nd .lf [5,l,w39,e,c,s] .lf) [5,l,e,w,c,n] (.nd .lf [5,l,e,c,z,n] .lf)))

def t163 : BT := .nd t161 [5,l,o,e,c,w28] t162

def t164 : BT := .nd t160 [5,l,d,y,e,n] t163

def t165 : BT := (.nd (.nd (.nd .lf [5,l,e,c,f,33524735] .lf) [5,l,e,c,n,w28] (.nd .lf [5,l,e,c,n,w40] .lf)) [5,l,e,c,t,w38] (.nd (.nd .lf [5,1024,b,e,c,v] .lf) [5,1024,b,q,c,s] (.nd .lf [5,1024,b,c,f,u] .lf)))

def t166 : BT := (.nd (.nd (.nd .lf [5,1024,g,m,f,r] .lf) [5,1024,e,c,n,k] (.nd .lf [5,1024,e,m,f,k] .lf)) [5,1024,q,m,f,h] (.nd (.nd .lf [5,2047,b,e,c,f] .lf) [5,2048,b,e,c,v] (.nd .lf [5,2048,b,q,c,s] .lf)))

def t167 : BT := .nd t165 [5,1024,b,c,t,r] t166

def t168 : BT := (.nd (.nd (.nd .lf [5,2048,b,c,t,r] .lf) [5,3071,b,e,c,f] (.nd .lf [5,4096,a,d,m,k] .lf)) [5,5119,b,a,d,c] (.nd (.nd .lf [5,6144,g,y,c,h] .lf) [5,6144,g,e,c,s] (.nd .lf [5,6144,g,c,f,r] .lf)))

def t169 : BT := (.nd (.nd (.nd .lf [5,6144,a,d,c,k] .lf) [5,6144,e,c,f,k] (.nd .lf [5,6144,e,c,t,h] .lf)) [5,6144,q,c,f,h] (.nd (.nd .lf [5,15360,a,d,c,k] .lf) [5,15855,b,a,d,c] (.nd .lf [5,15855,b,a,e,c] .lf)))

def t170 : BT := .nd t168 [5,6144,g,c,w32,h] t169

def t171 : BT := .nd t167 [5,2048,b,c,f,u] t170

def t172 : BT := .nd t164 [5,l,e,c,f,w55] t171

def t173 : BT := (.nd (.nd (.nd (.nd .lf [5,16384,w27,d,c,k] .lf) [5,17407,b,a,d,c] .lf) [5,28539,b,a,d,c] (.nd .lf [5,28539,b,a,c,f] .lf)) [5,28539,b,d,c,f] (.nd (.nd .lf [5,30720,g,e,c,s] .lf) [5,30720,g,c,f,r] (.nd .lf [5,30720,e,c,f,k] .lf)))

def t174 : BT := (.nd (.nd (.nd .lf [5,30720,q,c,f,h] .lf) [5,b,507375,a,q,c] (.nd .lf [5,b,507375,d,q,c] .lf)) [5,b,913275,a,c,t] (.nd (.nd .lf [5,b,913275,d,c,t] .lf) [5,b,g,a,e,w58,w38] (.nd .lf [5,b,g,d,e,w58,w42] .lf)))

def t175 : BT := .nd t173 [5,30720,e,c,t,h] t174

def t176 : BT := (.nd (.nd (.nd .lf [5,b,g,y,z,s] .lf) [5,b,g,y,x,r] (.nd .lf [5,b,g,y,x,s] .lf)) [5,b,g,e,c,33049104] (.nd (.nd .lf [5,b,g,e,w83,s] .lf) [5,b,g,w81,c,s] (.nd .lf [5,b,g,w,c,w56] .lf)))

def t177 : BT := (.nd (.nd (.nd .lf [5,b,g,w,w34,s] .lf) [5,b,g,w33,c,w56] (.nd .lf [5,b,g,w33,x,s] .lf)) [5,b,g,w33,w34,s] (.nd (.nd .lf [5,b,g,c,f,32642180] .lf) [5,b,g,c,17320464,r] (.nd .lf [5,b,g,c,w30,w56] .lf)))

def t178 : BT := .nd t176 [5,b,g,w,z,s] t177

def t179 : BT := .nd t175 [5,b,g,y,z,r] t178

def t180 : BT := (.nd (.nd (.nd .lf [5,b,g,c,w79,w89] .lf) [5,b,g,c,w79,w56] (.nd .lf [5,b,g,c,w89,w56] .lf)) [5,b,g,c,w100,w80] (.nd (.nd .lf [5,b,g,c,w100,w56] .lf) [5,b,g,c,w80,w56] (.nd .lf [5,b,g,w83,f,r] .lf)))

def t181 : BT := (.nd (.nd (.nd .lf [5,b,g,z,x,s] .lf) [5,b,g,z,w34,s] (.nd .lf [5,b,g,z,w30,r] .lf)) [5,b,g,z,w29,r] (.nd (.nd .lf [5,b,g,x,w34,s] .lf) [5,b,g,x,w28,r] (.nd .lf [5,b,g,x,w29,r] .lf)))

def t182 : BT := .nd t180 [5,b,g,z,x,r] t181

def t183 : BT := (.nd (.nd (.nd .lf [5,b,g,w28,w29,r] .lf) [5,b,1016832,e,c,s] (.nd .lf [5,b,1016832,c,f,r] .lf)) [5,b,1017856,e,c,s] (.nd (.nd .lf [5,b,1017856,c,f,r] .lf) [5,b,a,d,e,w58,k] (.nd .lf [5,b,a,d,e,16220160] .lf)))

def t184 : BT := (.nd (.nd (.nd .lf [5,b,a,d,e,w37] .lf) [5,b,a,d,e,w101] (.nd .lf [5,b,a,d,e,w92] .lf)) [5,b,a,d,w26,w49,k] (.nd (.nd .lf [5,b,a,d,w26,16235535] .lf) [5,b,a,d,w26,w36] (.nd .lf [5,b,a,d,w26,w37] .lf)))

def t185 : BT := .nd t183 [5,b,a,d,e,16235520] t184

def t186 : BT := .nd t182 [5,b,g,w30,w29,r] t185

def t187 : BT := .nd t179 [5,b,g,c,w28,w56] t186

def t188 : BT := .nd t172 [5,15855,b,d,e,c] t187

def t189 : BT := .nd t157 [5,l,a,e,f,w94] t188

def t190 : BT := (.nd (.nd (.nd (.nd .lf [5,b,a,d,w26,w85] .lf) [5,b,a,d,w26,w92] .lf) [5,b,a,d,w25,w48,k] (.nd .lf [5,b,a,d,w25,16236000] .lf)) [5,b,a,d,w25,w35] (.nd (.nd .lf [5,b,a,d,w25,w37] .lf) [5,b,a,d,w25,w73] (.nd .lf [5,b,a,d,w25,w84] .lf)))

def t191 : BT := (.nd (.nd (.nd .lf [5,b,a,d,w31,c] .lf) [5,b,a,d,w31,c,k] (.nd .lf [5,b,a,d,w31,w48] .lf)) [5,b,a,d,w31,w49] (.nd (.nd .lf [5,b,a,d,w31,w58] .lf) [5,b,a,d,w31,m] (.nd .lf [5,b,a,d,w31,z] .lf)))

def t192 : BT := .nd t190 [5,b,a,d,w25,w92] t191

def t193 : BT := (.nd (.nd (.nd .lf [5,b,a,d,w31,w34] .lf) [5,b,a,d,w31,12988831] (.nd .lf [5,b,a,d,w31,12989420] .lf)) [5,b,a,d,w31,12989439] (.nd (.nd .lf [5,b,a,d,w31,w54] .lf) [5,b,a,d,w31,f] (.nd .lf [5,b,a,d,w31,w35] .lf)))

def t194 : BT := (.nd (.nd (.nd .lf [5,b,a,d,w31,w37] .lf) [5,b,a,d,w31,n] (.nd .lf [5,b,a,d,w31,w30] .lf)) [5,b,a,d,w31,w28] (.nd (.nd .lf [5,b,a,d,w31,w32] .lf) [5,b,a,d,w31,w84] (.nd .lf [5,b,a,d,w31,w85] .lf)))

def t195 : BT := .nd t193 [5,b,a,d,w31,w36] t194

def t196 : BT := .nd t192 [5,b,a,d,w31,x] t195

def t197 : BT := (.nd (.nd (.nd .lf [5,b,a,d,w31,w43] .lf) [5,b,a,d,w,w37] (.nd .lf [5,b,a,d,w33,w37] .lf)) [5,b,a,d,w82,u] (.nd (.nd .lf [5,b,a,d,c,16235520] .lf) [5,b,a,d,c,w37] (.nd .lf [5,b,a,d,c,29223936] .lf)))

def t198 : BT := (.nd (.nd (.nd .lf [5,b,a,d,c,u] .lf) [5,b,a,d,c,33538048] (.nd .lf [5,b,a,d,c,v] .lf)) [5,b,a,d,w48,w37] (.nd (.nd .lf [5,b,a,d,w49,w37] .lf) [5,b,a,d,w58,w37] (.nd .lf [5,b,a,d,8675592,k] .lf)))

def t199 : BT := .nd t197 [5,b,a,d,c,33525760] t198

def t200 : BT := (.nd (.nd (.nd .lf [5,b,a,d,z,w37] .lf) [5,b,a,d,z,u] (.nd .lf [5,b,a,d,z,v] .lf)) [5,b,a,d,x,w37] (.nd (.nd .lf [5,b,a,d,x,u] .lf) [5,b,a,d,x,v] (.nd .lf [5,b,a,d,f,w92] .lf)))

def t201 : BT := (.nd (.nd (.nd .lf [5,b,a,d,w35,w85] .lf) [5,b,a,d,w35,w92] (.nd .lf [5,b,a,d,w35,29223963] .lf)) [5,b,a,d,w36,w84] (.nd (.nd .lf [5,b,a,d,w36,w92] .lf) [5,b,a,d,w36,29224800] (.nd .lf [5,b,a,d,w37,w32] .lf)))

def t202 : BT := .nd t200 [5,b,a,d,f,29223936] t201

def t203 : BT := .nd t199 [5,b,a,d,m,u] t202

def t204 : BT := .nd t196 [5,b,a,d,w31,w92] t203

def t205 : BT := (.nd (.nd (.nd (.nd .lf [5,b,a,d,w37,w85] .lf) [5,b,a,d,w37,w92] .lf) [5,b,a,d,w37,w43] (.nd .lf [5,b,a,d,w37,w29] .lf)) [5,b,a,d,w37,25977631] (.nd (.nd .lf [5,b,a,d,w37,25977848] .lf) [5,b,a,d,w37,25977855] (.nd .lf [5,b,a,d,w37,w52] .lf)))

def t206 : BT := (.nd (.nd (.nd .lf [5,b,a,d,w32,u] .lf) [5,b,a,d,w32,v] (.nd .lf [5,b,a,d,w43,u] .lf)) [5,b,a,d,w43,v] (.nd (.nd .lf [5,b,a,2181186,c,k] .lf) [5,b,a,o,e,w37] (.nd .lf [5,b,a,o,w26,w36] .lf)))

def t207 : BT := .nd t205 [5,b,a,d,21631108,k] t206

def t208 : BT := (.nd (.nd (.nd .lf [5,b,a,o,w31,c] .lf) [5,b,a,o,w31,f] (.nd .lf [5,b,a,o,c,u] .lf)) [5,b,a,w39,e,w58,h] (.nd (.nd .lf [5,b,a,w39,c,u] .lf) [5,b,a,w39,c,v] (.nd .lf [5,b,a,y,e,w37] .lf)))

def t209 : BT := (.nd (.nd (.nd .lf [5,b,a,y,w25,w35] .lf) [5,b,a,y,w31,c] (.nd .lf [5,b,a,y,w31,f] .lf)) [5,b,a,y,c,w37] (.nd (.nd .lf [5,b,a,y,c,u] .lf) [5,b,a,y,c,v] (.nd .lf [5,b,a,e,w33,w37] .lf)))

def t210 : BT := .nd t208 [5,b,a,y,w26,w36] t209

def t211 : BT := .nd t207 [5,b,a,o,w25,w35] t210

def t212 : BT := (.nd (.nd (.nd .lf [5,b,a,e,c,w53] .lf) [5,b,a,e,c,w93] (.nd .lf [5,b,a,e,m,v] .lf)) [5,b,a,e,z,v] (.nd (.nd .lf [5,b,a,e,w34,v] .lf) [5,b,a,e,w37,w29] (.nd .lf [5,b,a,e,w37,w44] .lf)))

def t213 : BT := (.nd (.nd (.nd .lf [5,b,a,e,w28,v] .lf) [5,b,a,e,w43,v] (.nd .lf [5,b,a,w26,w36,w44] .lf)) [5,b,a,w25,w35,w44] (.nd (.nd .lf [5,b,a,w31,c,x] .lf) [5,b,a,w31,c,w32] (.nd .lf [5,b,a,w31,c,w44] .lf)))

def t214 : BT := .nd t212 [5,b,a,e,19466306,k] t213

def t215 : BT := (.nd (.nd (.nd .lf [5,b,a,w31,f,w28] .lf) [5,b,a,w31,f,w44] (.nd .lf [5,b,a,q,c,s] .lf)) [5,b,a,q,c,w61] (.nd (.nd .lf [5,b,a,q,c,w56] .lf) [5,b,a,q,c,v] (.nd .lf [5,b,a,q,c,w53] .lf)))

def t216 : BT := (.nd (.nd (.nd .lf [5,b,a,q,z,s] .lf) [5,b,a,q,w43,s] (.nd .lf [5,b,a,w,c,v] .lf)) [5,b,a,w33,c,u] (.nd (.nd .lf [5,b,a,w33,x,k] .lf) [5,b,a,w33,w34,k] (.nd .lf [5,b,a,w33,f,u] .lf)))

def t217 : BT := .nd t215 [5,b,a,q,m,s] t216

def t218 : BT := .nd t214 [5,b,a,w31,w34,f] t217

def t219 : BT := .nd t211 [5,b,a,e,c,v] t218

def t220 : BT := .nd t204 [5,b,a,d,w37,w84] t219

def t221 : BT := (.nd (.nd (.nd (.nd .lf [5,b,a,w33,w32,k] .lf) [5,b,a,w88,c,u] .lf) [5,b,a,c,x,w37] (.nd .lf [5,b,a,c,x,u] .lf)) [5,b,a,c,x,v] (.nd (.nd .lf [5,b,a,c,w34,v] .lf) [5,b,a,c,15744495,r] (.nd .lf [5,b,a,c,w54,u] .lf)))

def t222 : BT := (.nd (.nd (.nd .lf [5,b,a,c,f,w53] .lf) [5,b,a,c,w37,w32] (.nd .lf [5,b,a,c,w37,w44] .lf)) [5,b,a,c,n,u] (.nd (.nd .lf [5,b,a,c,t,r] .lf) [5,b,a,c,t,w56] (.nd .lf [5,b,a,c,t,u] .lf)))

def t223 : BT := .nd t221 [5,b,a,c,f,u] t222

def t224 : BT := (.nd (.nd (.nd .lf [5,b,a,c,w62,r] .lf) [5,b,a,c,w30,u] (.nd .lf [5,b,a,c,w28,v] .lf)) [5,b,a,c,w78,v] (.nd (.nd .lf [5,b,a,c,w32,u] .lf) [5,b,a,c,w32,v] (.nd .lf [5,b,a,c,w57,r] .lf)))

def t225 : BT := (.nd (.nd (.nd .lf [5,b,a,c,w57,u] .lf) [5,b,a,c,w57,v] (.nd .lf [5,b,a,c,w29,u] .lf)) [5,b,a,c,28340091,s] (.nd (.nd .lf [5,b,a,c,w52,v] .lf) [5,b,a,c,w44,u] (.nd .lf [5,b,a,c,w44,v] .lf)))

def t226 : BT := .nd t224 [5,b,a,c,w57,s] t225

def t227 : BT := .nd t223 [5,b,a,c,t,w53] t226

def t228 : BT := (.nd (.nd (.nd .lf [5,b,a,c,w38,v] .lf) [5,b,a,c,r,v] (.nd .lf [5,b,a,c,r,w53] .lf)) [5,b,a,c,w89,u] (.nd (.nd .lf [5,b,a,c,s,u] .lf) [5,b,a,c,s,w53] (.nd .lf [5,b,a,c,w80,v] .lf)))

def t229 : BT := (.nd (.nd (.nd .lf [5,b,a,c,w56,v] .lf) [5,b,a,c,w55,u] (.nd .lf [5,b,a,c,w55,v] .lf)) [5,b,a,c,u,33528006] (.nd (.nd .lf [5,b,a,c,u,v] .lf) [5,b,a,c,u,w53] (.nd .lf [5,b,a,c,v,w96] .lf)))

def t230 : BT := .nd t228 [5,b,a,c,w56,u] t229

def t231 : BT := (.nd (.nd (.nd .lf [5,b,a,m,f,u] .lf) [5,b,a,m,t,r] (.nd .lf [5,b,a,z,f,u] .lf)) [5,b,a,z,t,r] (.nd (.nd .lf [5,b,a,x,w34,k] .lf) [5,b,a,x,w28,k] (.nd .lf [5,b,a,x,w29,k] .lf)))

def t232 : BT := (.nd (.nd (.nd .lf [5,b,a,w34,w29,k] .lf) [5,b,a,f,w43,u] (.nd .lf [5,b,a,f,w29,u] .lf)) [5,b,a,t,w43,r] (.nd (.nd .lf [5,b,a,w28,w32,k] .lf) [5,b,a,w28,w29,k] (.nd .lf [5,b,a,w32,w29,k] .lf)))

def t233 : BT := .nd t231 [5,b,a,w34,w32,k] t232

def t234 : BT := .nd t230 [5,b,a,c,v,w53] t233

def t235 : BT := .nd t227 [5,b,a,c,w38,u] t234

def t236 : BT := (.nd (.nd (.nd (.nd .lf [5,b,w64,q,c,s] .lf) [5,b,w64,c,f,u] .lf) [5,b,w64,c,t,r] (.nd .lf [5,b,w63,e,c,v] .lf)) [5,b,w63,q,c,s] (.nd (.nd .lf [5,b,w63,c,f,u] .lf) [5,b,w63,c,t,r] (.nd .lf [5,b,w98,d,c,k] .lf)))

def t237 : BT := (.nd (.nd (.nd .lf [5,b,w27,d,c,v] .lf) [5,b,w41,d,e,w58,h] (.nd .lf [5,b,w41,d,c,u] .lf)) [5,b,w41,d,c,v] (.nd (.nd .lf [5,b,w41,w39,c,r] .lf) [5,b,w41,w39,c,s] (.nd .lf [5,b,w41,e,c,v] .lf)))

def t238 : BT := .nd t236 [5,b,w27,d,c,w37] t237

def t239 : BT := (.nd (.nd (.nd .lf [5,b,w41,c,f,u] .lf) [5,b,w41,c,t,r] (.nd .lf [5,b,d,y,e,w37] .lf)) [5,b,d,y,w26,w36] (.nd (.nd .lf [5,b,d,y,w25,w35] .lf) [5,b,d,y,w31,c] (.nd .lf [5,b,d,y,w31,f] .lf)))

def t240 : BT := (.nd (.nd (.nd .lf [5,b,d,y,c,u] .lf) [5,b,d,y,c,v] (.nd .lf [5,b,d,e,w,w37] .lf)) [5,b,d,e,c,v] (.nd (.nd .lf [5,b,d,e,c,w53] .lf) [5,b,d,e,x,v] (.nd .lf [5,b,d,e,w34,v] .lf)))

def t241 : BT := .nd t239 [5,b,d,y,c,w37] t240

def t242 : BT := .nd t238 [5,b,w41,q,c,s] t241

def t243 : BT := (.nd (.nd (.nd .lf [5,b,d,e,w37,w40] .lf) [5,b,d,e,18383905,k] (.nd .lf [5,b,d,e,w30,v] .lf)) [5,b,d,e,w43,v] (.nd (.nd .lf [5,b,d,w26,w36,w40] .lf) [5,b,d,w25,w35,w40] (.nd .lf [5,b,d,w31,c,z] .lf)))

def t244 : BT := (.nd (.nd (.nd .lf [5,b,d,w31,c,w40] .lf) [5,b,d,w31,w34,f] (.nd .lf [5,b,d,w31,f,w30] .lf)) [5,b,d,w31,f,w40] (.nd (.nd .lf [5,b,d,4357252,c,v] .lf) [5,b,d,q,c,s] (.nd .lf [5,b,d,q,c,w56] .lf)))

def t245 : BT := .nd t243 [5,b,d,w31,c,w32] t244

def t246 : BT := (.nd (.nd (.nd .lf [5,b,d,q,c,w53] .lf) [5,b,d,q,x,s] (.nd .lf [5,b,d,q,w43,s] .lf)) [5,b,d,5241988,c,s] (.nd (.nd .lf [5,b,d,w,c,u] .lf) [5,b,d,w,z,k] (.nd .lf [5,b,d,w,w34,k] .lf)))

def t247 : BT := (.nd (.nd (.nd .lf [5,b,d,w,w30,k] .lf) [5,b,d,w,w32,k] (.nd .lf [5,b,d,w77,c,u] .lf)) [5,b,d,w33,c,v] (.nd (.nd .lf [5,b,d,c,z,w37] .lf) [5,b,d,c,z,u] (.nd .lf [5,b,d,c,z,v] .lf)))

def t248 : BT := .nd t246 [5,b,d,w,f,u] t247

def t249 : BT := .nd t245 [5,b,d,q,c,v] t248

def t250 : BT := .nd t242 [5,b,d,e,w37,w29] t249

def t251 : BT := .nd t235 [5,b,w64,e,c,v] t250

def t252 : BT := .nd t220 [5,b,a,w33,w28,k] t251

def t253 : BT := .nd t189 [5,b,a,d,w26,w72] t252

def t254 : BT := .nd t126 [5,l,b,w98,d,c] t253

def t255 : BT := (.nd (.nd (.nd (.nd .lf [5,b,d,c,15744495,r] .lf) [5,b,d,c,w54,u] .lf) [5,b,d,c,f,u] (.nd .lf [5,b,d,c,f,w53] .lf)) [5,b,d,c,f,33553540] (.nd (.nd .lf [5,b,d,c,w37,w32] .lf) [5,b,d,c,w37,w40] (.nd .lf [5,b,d,c,t,r] .lf)))

def t256 : BT := (.nd (.nd (.nd .lf [5,b,d,c,t,w56] .lf) [5,b,d,c,t,u] (.nd .lf [5,b,d,c,t,w53] .lf)) [5,b,d,c,w30,v] (.nd (.nd .lf [5,b,d,c,w99,v] .lf) [5,b,d,c,w28,u] (.nd .lf [5,b,d,c,w32,u] .lf)))

def t257 : BT := .nd t255 [5,b,d,c,t,32668804] t256

def t258 : BT := (.nd (.nd (.nd .lf [5,b,d,c,w57,r] .lf) [5,b,d,c,w57,s] (.nd .lf [5,b,d,c,w57,u] .lf)) [5,b,d,c,w57,v] (.nd (.nd .lf [5,b,d,c,w29,u] .lf) [5,b,d,c,28340091,s] (.nd .lf [5,b,d,c,w52,v] .lf)))

def t259 : BT := (.nd (.nd (.nd .lf [5,b,d,c,w40,v] .lf) [5,b,d,c,w42,u] (.nd .lf [5,b,d,c,w42,v] .lf)) [5,b,d,c,r,v] (.nd (.nd .lf [5,b,d,c,r,w53] .lf) [5,b,d,c,w79,u] (.nd .lf [5,b,d,c,s,u] .lf)))

def t260 : BT := .nd t258 [5,b,d,c,w40,u] t259

def t261 : BT := .nd t257 [5,b,d,c,w32,v] t260

def t262 : BT := (.nd (.nd (.nd (.nd .lf [5,b,d,c,w100,v] .lf) [5,b,d,c,w56,u] .lf) [5,b,d,c,w56,v] (.nd .lf [5,b,d,c,w60,u] .lf)) [5,b,d,c,w60,v] (.nd (.nd .lf [5,b,d,c,u,w97] .lf) [5,b,d,c,u,v] (.nd .lf [5,b,d,c,u,w53] .lf)))

def t263 : BT := (.nd (.nd (.nd .lf [5,b,d,c,v,w53] .lf) [5,b,d,z,w34,k] (.nd .lf [5,b,d,z,w30,k] .lf)) [5,b,d,z,w29,k] (.nd (.nd .lf [5,b,d,x,f,u] .lf) [5,b,d,x,t,r] (.nd .lf [5,b,d,w34,w32,k] .lf)))

def t264 : BT := .nd t262 [5,b,d,c,v,33539633] t263

def t265 : BT := (.nd (.nd (.nd .lf [5,b,d,f,w43,u] .lf) [5,b,d,f,w29,u] (.nd .lf [5,b,d,t,w43,r] .lf)) [5,b,d,w30,w32,k] (.nd (.nd .lf [5,b,d,w30,w29,k] .lf) [5,b,d,w32,w29,k] (.nd .lf [5,b,w86,e,c,v] .lf)))

def t266 : BT := (.nd (.nd (.nd .lf [5,b,w86,c,f,u] .lf) [5,b,w86,c,t,r] (.nd .lf [5,b,w87,e,c,v] .lf)) [5,b,w87,q,c,s] (.nd (.nd .lf [5,b,w87,c,f,u] .lf) [5,b,w87,c,t,r] (.nd .lf [5,b,w39,e,c,v] .lf)))

def t267 : BT := .nd t265 [5,b,w86,q,c,s] t266

def t268 : BT := .nd t264 [5,b,d,w34,w29,k] t267

def t269 : BT := .nd t261 [5,b,d,c,s,w53] t268

def t270 : BT := (.nd (.nd (.nd (.nd .lf [5,b,w39,c,f,u] .lf) [5,b,w39,c,t,r] .lf) [5,b,y,e,z,k] (.nd .lf [5,b,y,e,x,k] .lf)) [5,b,y,e,w30,k] (.nd (.nd .lf [5,b,y,e,w28,k] .lf) [5,b,y,q,z,h] (.nd .lf [5,b,y,q,x,h] .lf)))

def t271 : BT := (.nd (.nd (.nd .lf [5,b,y,w,f,k] .lf) [5,b,y,w33,c,k] (.nd .lf [5,b,y,w33,f,k] .lf)) [5,b,y,c,w30,k] (.nd (.nd .lf [5,b,y,c,w28,k] .lf) [5,b,y,z,f,k] (.nd .lf [5,b,y,z,t,h] .lf)))

def t272 : BT := .nd t270 [5,b,y,w,c,k] t271

def t273 : BT := (.nd (.nd (.nd .lf [5,b,y,x,t,h] .lf) [5,b,e,w,c,v] (.nd .lf [5,b,e,w33,c,v] .lf)) [5,b,e,c,z,v] (.nd (.nd .lf [5,b,e,c,x,v] .lf) [5,b,e,c,f,33522688] (.nd .lf [5,b,e,c,f,33523712] .lf)))

def t274 : BT := (.nd (.nd (.nd .lf [5,b,e,c,t,32506880] .lf) [5,b,e,c,t,32507904] (.nd .lf [5,b,e,c,17811984,h] .lf)) [5,b,e,c,w30,v] (.nd (.nd .lf [5,b,e,c,w99,v] .lf) [5,b,e,c,w28,v] (.nd .lf [5,b,e,c,w78,v] .lf)))

def t275 : BT := .nd t273 [5,b,e,c,17320464,k] t274

def t276 : BT := .nd t272 [5,b,y,x,f,k] t275

def t277 : BT := (.nd (.nd (.nd .lf [5,b,e,c,w40,v] .lf) [5,b,e,c,w42,v] (.nd .lf [5,b,e,c,w38,v] .lf)) [5,b,e,c,w100,v] (.nd (.nd .lf [5,b,e,c,w80,v] .lf) [5,b,e,c,w60,w55] (.nd .lf [5,b,e,c,w60,v] .lf)))

def t278 : BT := (.nd (.nd (.nd .lf [5,b,e,c,v,33539633] .lf) [5,b,e,c,v,w96] (.nd .lf [5,b,e,w83,f,k] .lf)) [5,b,e,w83,t,h] (.nd (.nd .lf [5,b,e,z,x,k] .lf) [5,b,e,z,w30,k] (.nd .lf [5,b,e,z,w29,k] .lf)))

def t279 : BT := .nd t277 [5,b,e,c,w55,v] t278

def t280 : BT := (.nd (.nd (.nd .lf [5,b,e,x,w29,k] .lf) [5,b,e,w30,w28,k] (.nd .lf [5,b,e,w30,w29,k] .lf)) [5,b,e,w28,w29,k] (.nd (.nd .lf [5,b,w81,c,f,k] .lf) [5,b,w81,c,t,h] (.nd .lf [5,b,q,w,c,s] .lf)))

def t281 : BT := (.nd (.nd (.nd .lf [5,b,q,w33,c,s] .lf) [5,b,q,w88,c,s] (.nd .lf [5,b,q,c,z,s] .lf)) [5,b,q,c,x,s] (.nd (.nd .lf [5,b,q,c,f,32506880] .lf) [5,b,q,c,f,32507904] (.nd .lf [5,b,q,c,17320464,h] .lf)))

def t282 : BT := .nd t280 [5,b,q,w77,c,s] t281

def t283 : BT := .nd t279 [5,b,e,x,w28,k] t282

def t284 : BT := .nd t276 [5,b,e,c,w44,v] t283

def t285 : BT := .nd t269 [5,b,w39,q,c,s] t284

def t286 : BT := (.nd (.nd (.nd (.nd .lf [5,b,q,c,w28,s] .lf) [5,b,q,c,w44,s] .lf) [5,b,q,c,w40,s] (.nd .lf [5,b,q,c,w42,w38] .lf)) [5,b,q,c,w42,s] (.nd (.nd .lf [5,b,q,c,w38,s] .lf) [5,b,q,c,s,w100] (.nd .lf [5,b,q,c,s,w80] .lf)))

def t287 : BT := (.nd (.nd (.nd .lf [5,b,q,z,x,h] .lf) [5,b,q,z,w30,h] (.nd .lf [5,b,q,z,w29,h] .lf)) [5,b,q,x,w28,h] (.nd (.nd .lf [5,b,q,x,w29,h] .lf) [5,b,q,w30,w29,h] (.nd .lf [5,b,q,w28,w29,h] .lf)))

def t288 : BT := .nd t286 [5,b,q,w83,f,h] t287

def t289 : BT := (.nd (.nd (.nd .lf [5,b,w,w33,c,k] .lf) [5,b,w,w33,f,k] (.nd .lf [5,b,w,c,f,u] .lf)) [5,b,w,c,t,r] (.nd (.nd .lf [5,b,w,c,w30,k] .lf) [5,b,w,c,w32,k] (.nd .lf [5,b,w,c,w57,h] .lf)))

def t290 : BT := (.nd (.nd (.nd .lf [5,b,w,z,t,h] .lf) [5,b,w,w34,f,k] (.nd .lf [5,b,w,w34,t,h] .lf)) [5,b,w77,w88,c,h] (.nd (.nd .lf [5,b,w77,c,f,u] .lf) [5,b,w77,c,w57,h] (.nd .lf [5,b,w33,c,f,u] .lf)))

def t291 : BT := .nd t289 [5,b,w,z,f,k] t290

def t292 : BT := .nd t288 [5,b,5215364,c,f,h] t291

def t293 : BT := (.nd (.nd (.nd .lf [5,b,w33,c,w28,k] .lf) [5,b,w33,c,w32,k] (.nd .lf [5,b,w33,c,w57,h] .lf)) [5,b,w33,x,f,k] (.nd (.nd .lf [5,b,w33,x,t,h] .lf) [5,b,w33,w34,f,k] (.nd .lf [5,b,w33,w34,t,h] .lf)))

def t294 : BT := (.nd (.nd (.nd .lf [5,b,w88,c,w57,h] .lf) [5,b,c,z,f,u] (.nd .lf [5,b,c,z,t,r] .lf)) [5,b,c,x,f,u] (.nd (.nd .lf [5,b,c,x,t,r] .lf) [5,b,c,f,w30,u] (.nd .lf [5,b,c,f,w28,u] .lf)))

def t295 : BT := .nd t293 [5,b,w88,c,f,u] t294

def t296 : BT := (.nd (.nd (.nd .lf [5,b,c,f,w40,u] .lf) [5,b,c,f,w42,u] (.nd .lf [5,b,c,f,w38,u] .lf)) [5,b,c,f,w79,u] (.nd (.nd .lf [5,b,c,f,w89,u] .lf) [5,b,c,f,w60,w55] (.nd .lf [5,b,c,f,w60,u] .lf)))

def t297 : BT := (.nd (.nd (.nd .lf [5,b,c,f,u,w97] .lf) [5,b,c,f,u,33528006] (.nd .lf [5,b,c,t,w30,r] .lf)) [5,b,c,t,w99,r] (.nd (.nd .lf [5,b,c,t,w28,r] .lf) [5,b,c,t,w78,r] (.nd .lf [5,b,c,t,w44,r] .lf)))

def t298 : BT := .nd t296 [5,b,c,f,w55,u] t297

def t299 : BT := .nd t295 [5,b,c,f,w44,u] t298

def t300 : BT := .nd t292 [5,b,w33,c,t,r] t299

def t301 : BT := (.nd (.nd (.nd (.nd .lf [5,b,c,t,w42,w38] .lf) [5,b,c,t,w42,r] .lf) [5,b,c,t,w38,r] (.nd .lf [5,b,c,t,r,w79] .lf)) [5,b,c,t,r,w89] (.nd (.nd .lf [5,b,c,w30,w28,k] .lf) [5,b,c,w30,w32,k] (.nd .lf [5,b,c,w30,w57,h] .lf)))

def t302 : BT := (.nd (.nd (.nd .lf [5,b,c,w99,w57,h] .lf) [5,b,c,w28,w32,k] (.nd .lf [5,b,c,w28,w57,h] .lf)) [5,b,c,w78,w57,h] (.nd (.nd .lf [5,b,z,x,f,k] .lf) [5,b,z,x,t,h] (.nd .lf [5,b,z,w34,f,k] .lf)))

def t303 : BT := .nd t301 [5,b,c,w99,w78,h] t302

def t304 : BT := (.nd (.nd (.nd .lf [5,b,x,w34,f,k] .lf) [5,b,x,w34,t,h] (.nd .lf [5,w50,a,d,e,w37] .lf)) [5,w50,a,d,e,w72] (.nd (.nd .lf [5,w50,a,d,w25,w48] .lf) [5,w50,a,d,w25,m] (.nd .lf [5,w50,a,d,w25,w35] .lf)))

def t305 : BT := (.nd (.nd (.nd .lf [5,w50,a,d,c,w37] .lf) [5,w50,a,d,w48,w36] (.nd .lf [5,w50,w27,d,c,w36] .lf)) [5,w51,a,d,e,w37] (.nd (.nd .lf [5,w51,a,d,e,w73] .lf) [5,w51,a,d,w26,w49] (.nd .lf [5,w51,a,d,w26,m] .lf)))

def t306 : BT := .nd t304 [5,w50,a,d,w25,n] t305

def t307 : BT := .nd t303 [5,b,z,w34,t,h] t306

def t308 : BT := (.nd (.nd (.nd .lf [5,w51,a,d,w26,n] .lf) [5,w51,a,d,c,w37] (.nd .lf [5,w51,a,d,w49,w35] .lf)) [5,w51,w27,d,c,w35] (.nd (.nd .lf [5,w65,a,d,e,w58] .lf) [5,w65,a,d,e,m] (.nd .lf [5,w65,a,d,e,w37] .lf)))

def t309 : BT := (.nd (.nd (.nd .lf [5,w65,a,d,c,w37] .lf) [5,w65,a,d,w58,f] (.nd .lf [5,w65,a,e,c,n] .lf)) [5,w65,a,e,m,f] (.nd (.nd .lf [5,w65,1083391,e,c,f] .lf) [5,w65,w27,d,c,f] (.nd .lf [5,507375,g,w27,d,c] .lf)))

def t310 : BT := .nd t308 [5,w65,a,d,e,n] t309

def t311 : BT := (.nd (.nd (.nd .lf [5,913275,g,a,m,f] .lf) [5,g,a,d,m,32509952] (.nd .lf [5,g,a,d,m,r] .lf)) [5,g,a,d,m,u] (.nd (.nd .lf [5,g,a,d,w59,r] .lf) [5,g,a,d,w90,r] (.nd .lf [5,g,a,o,w31,c] .lf)))

def t312 : BT := (.nd (.nd (.nd .lf [5,g,a,o,w31,f] .lf) [5,g,a,o,m,r] (.nd .lf [5,g,a,w39,m,r] .lf)) [5,g,a,y,m,r] (.nd (.nd .lf [5,g,a,e,w58,w38] .lf) [5,g,a,e,w67,w61] (.nd .lf [5,g,a,w33,m,r] .lf)))

def t313 : BT := .nd t311 [5,g,a,o,w31,c,h] t312

def t314 : BT := .nd t310 [5,913275,g,a,d,m] t313

def t315 : BT := .nd t307 [5,w51,a,d,w26,w36] t314

def t316 : BT := .nd t300 [5,b,c,t,w40,r] t315

def t317 : BT := .nd t285 [5,b,q,c,w30,s] t316

def t318 : BT := (.nd (.nd (.nd (.nd .lf [5,g,a,c,w61,w80] .lf) [5,g,a,w58,f,w38] .lf) [5,g,a,m,x,r] (.nd .lf [5,g,a,m,x,s] .lf)) [5,g,a,m,w91,r] (.nd (.nd .lf [5,g,a,m,w54,r] .lf) [5,g,a,m,f,r] (.nd .lf [5,g,a,m,f,w56] .lf)))

def t319 : BT := (.nd (.nd (.nd .lf [5,g,a,m,n,r] .lf) [5,g,a,m,t,r] (.nd .lf [5,g,a,m,w30,r] .lf)) [5,g,a,m,w32,r] (.nd (.nd .lf [5,g,a,m,w32,s] .lf) [5,g,a,m,w29,r] (.nd .lf [5,g,a,m,w68,r] .lf)))

def t320 : BT := .nd t318 [5,g,a,m,f,u] t319

def t321 : BT := (.nd (.nd (.nd .lf [5,g,a,m,w38,r] .lf) [5,g,a,m,r,w89] (.nd .lf [5,g,a,m,r,s] .lf)) [5,g,a,m,r,w56] (.nd (.nd .lf [5,g,a,w59,f,r] .lf) [5,g,a,f,w90,r] (.nd .lf [5,g,a,f,w68,r] .lf)))

def t322 : BT := (.nd (.nd (.nd .lf [5,g,1083391,e,c,s] .lf) [5,g,w98,d,m,h] (.nd .lf [5,g,1088545,d,c,h] .lf)) [5,g,1096737,d,c,h] (.nd (.nd .lf [5,g,w27,d,c,32522240] .lf) [5,g,w27,d,c,s] (.nd .lf [5,g,w27,d,c,v] .lf)))

def t323 : BT := .nd t321 [5,g,a,n,w29,r] t322

def t324 : BT := .nd t320 [5,g,a,m,w44,r] t323

def t325 : BT := (.nd (.nd (.nd .lf [5,g,w27,d,x,s] .lf) [5,g,w27,d,w43,s] (.nd .lf [5,g,w27,2181186,c,h] .lf)) [5,g,w27,w39,c,s] (.nd (.nd .lf [5,g,w27,w,c,s] .lf) [5,g,w27,c,x,s] (.nd .lf [5,g,w27,c,w28,s] .lf)))

def t326 : BT := (.nd (.nd (.nd .lf [5,g,w27,c,w38,s] .lf) [5,g,w27,c,s,w80] (.nd .lf [5,g,w27,x,w28,h] .lf)) [5,g,w27,x,w29,h] (.nd (.nd .lf [5,g,w27,w28,w29,h] .lf) [5,g,w41,d,m,r] (.nd .lf [5,g,w41,m,f,r] .lf)))

def t327 : BT := .nd t325 [5,g,w27,c,w44,s] t326

def t328 : BT := (.nd (.nd (.nd .lf [5,g,d,y,m,r] .lf) [5,g,d,w,m,r] (.nd .lf [5,g,d,w,w59,h] .lf)) [5,g,d,w,n,r] (.nd (.nd .lf [5,g,d,w,w71,h] .lf) [5,g,d,c,w59,s] (.nd .lf [5,g,d,c,w71,s] .lf)))

def t329 : BT := (.nd (.nd (.nd .lf [5,g,d,c,32457694,h] .lf) [5,g,d,c,32570401,s] (.nd .lf [5,g,d,c,s,33095217] .lf)) [5,g,d,m,w29,r] (.nd (.nd .lf [5,g,d,m,w40,r] .lf) [5,g,d,m,w42,r] (.nd .lf [5,g,d,m,r,w79] .lf)))

def t330 : BT := .nd t328 [5,g,d,c,32441310,s] t329

def t331 : BT := .nd t327 [5,g,2096161,d,c,s] t330

def t332 : BT := .nd t324 [5,g,w27,d,8675592,h] t331

def t333 : BT := (.nd (.nd (.nd (.nd .lf [5,g,d,n,w29,r] .lf) [5,g,d,w71,w29,h] .lf) [5,g,y,w,m,h] (.nd .lf [5,g,y,w,n,h] .lf)) [5,g,y,w33,m,h] (.nd (.nd .lf [5,g,y,w33,n,h] .lf) [5,g,e,c,16221679,h] (.nd .lf [5,g,e,c,17324560,h] .lf)))

def t334 : BT := (.nd (.nd (.nd .lf [5,g,e,c,s,w95] .lf) [5,g,e,c,w61,w80] (.nd .lf [5,g,e,w74,f,h] .lf)) [5,g,e,8681736,f,h] (.nd (.nd .lf [5,g,e,m,x,s] .lf) [5,g,e,m,f,32506880] (.nd .lf [5,g,e,m,w30,s] .lf)))

def t335 : BT := .nd t333 [5,g,e,c,17332752,h] t334

def t336 : BT := (.nd (.nd (.nd .lf [5,g,e,m,w42,s] .lf) [5,g,e,f,24872695,h] (.nd .lf [5,g,w81,c,n,h] .lf)) [5,g,w81,m,f,h] (.nd (.nd .lf [5,g,w,w33,m,h] .lf) [5,g,w,w33,n,h] (.nd .lf [5,g,w,c,n,r] .lf)))

def t337 : BT := (.nd (.nd (.nd .lf [5,g,w,m,f,r] .lf) [5,g,w,m,w30,h] (.nd .lf [5,g,w,m,w32,h] .lf)) [5,g,w,z,n,h] (.nd (.nd .lf [5,g,w,w59,f,h] .lf) [5,g,w,w34,n,h] (.nd .lf [5,g,c,f,32570401,w38] .lf)))

def t338 : BT := .nd t336 [5,g,w,c,w71,h] t337

def t339 : BT := .nd t335 [5,g,e,m,w42,w38] t338

def t340 : BT := (.nd (.nd (.nd .lf [5,g,c,n,w28,r] .lf) [5,g,c,n,w42,r] (.nd .lf [5,g,c,w71,w28,h] .lf)) [5,g,m,x,f,r] (.nd (.nd .lf [5,g,m,f,w30,r] .lf) [5,g,m,f,w40,r] (.nd .lf [5,g,m,f,w42,r] .lf)))

def t341 : BT := (.nd (.nd (.nd .lf [5,g,m,w30,w32,h] .lf) [5,g,z,w34,n,h] (.nd .lf [5,g,w59,x,f,h] .lf)) [5,1016832,e,m,f,h] (.nd (.nd .lf [5,1019904,a,d,m,h] .lf) [5,1032192,w27,d,c,h] (.nd .lf [5,w46,a,d,c,v] .lf)))

def t342 : BT := .nd t340 [5,g,m,f,r,w79] t341

def t343 : BT := (.nd (.nd (.nd .lf [5,w46,a,w39,c,r] .lf) [5,w46,a,w39,c,s] (.nd .lf [5,w46,a,e,c,w61] .lf)) [5,w46,a,e,c,v] (.nd (.nd .lf [5,w46,a,c,n,r] .lf) [5,w46,a,c,t,r] (.nd .lf [5,w46,d,e,c,v] .lf)))

def t344 : BT := (.nd (.nd (.nd .lf [5,w46,w39,e,c,s] .lf) [5,w46,w39,c,f,r] (.nd .lf [5,w69,a,d,q,m] .lf)) [5,w69,a,q,m,f] (.nd (.nd .lf [5,w69,w27,d,c,t] .lf) [5,a,w27,d,c,u] (.nd .lf [5,a,w27,d,c,v] .lf)))

def t345 : BT := .nd t343 [5,w46,d,c,t,r] t344

def t346 : BT := .nd t342 [5,w46,a,o,c,r] t345

def t347 : BT := .nd t339 [5,g,c,f,r,w95] t346

def t348 : BT := .nd t332 [5,g,d,w59,w29,h] t347

def t349 : BT := (.nd (.nd (.nd (.nd .lf [5,a,w27,q,c,s] .lf) [5,a,w27,c,f,u] .lf) [5,a,w27,c,t,r] (.nd .lf [5,a,d,o,e,w37] .lf)) [5,a,d,o,w26,w36] (.nd (.nd .lf [5,a,d,o,w25,w35] .lf) [5,a,d,o,w31,c] (.nd .lf [5,a,d,o,w31,f] .lf)))

def t350 : BT := (.nd (.nd (.nd .lf [5,a,d,e,w31,n] .lf) [5,a,d,e,w58,k] (.nd .lf [5,a,d,e,8682496,k] .lf)) [5,a,d,e,m,k] (.nd (.nd .lf [5,a,d,e,m,u] .lf) [5,a,d,e,w59,k] (.nd .lf [5,a,d,e,w102,k] .lf)))

def t351 : BT := .nd t349 [5,a,d,o,c,w37] t350

def t352 : BT := (.nd (.nd (.nd .lf [5,a,d,e,w37,w73] .lf) [5,a,d,e,w37,w72] (.nd .lf [5,a,d,e,w37,w101] .lf)) [5,a,d,e,w37,k] (.nd (.nd .lf [5,a,d,e,w37,w45] .lf) [5,a,d,e,17333248,k] (.nd .lf [5,a,d,e,n,w101] .lf)))

def t353 : BT := (.nd (.nd (.nd .lf [5,a,d,e,n,u] .lf) [5,a,d,e,n,v] (.nd .lf [5,a,d,e,n,w66] .lf)) [5,a,d,e,n,w93] (.nd (.nd .lf [5,a,d,e,w73,w72] .lf) [5,a,d,e,w62,w61] (.nd .lf [5,a,d,e,w71,k] .lf)))

def t354 : BT := .nd t352 [5,a,d,e,n,k] t353

def t355 : BT := .nd t351 [5,a,d,e,w37,n] t354

def t356 : BT := (.nd (.nd (.nd .lf [5,a,d,w26,w25,n] .lf) [5,a,d,w26,w36,n] (.nd .lf [5,a,d,w26,w36,w72] .lf)) [5,a,d,w26,w36,w45] (.nd (.nd .lf [5,a,d,w25,w35,n] .lf) [5,a,d,w25,w35,w73] (.nd .lf [5,a,d,w25,w35,w45] .lf)))

def t357 : BT := (.nd (.nd (.nd .lf [5,a,d,w31,f,n] .lf) [5,a,d,w31,f,w45] (.nd .lf [5,a,d,q,m,h] .lf)) [5,a,d,q,m,r] (.nd (.nd .lf [5,a,d,q,m,k] .lf) [5,a,d,q,m,u] (.nd .lf [5,a,d,q,w59,h] .lf)))

def t358 : BT := .nd t356 [5,a,d,w31,c,w45] t357

def t359 : BT := (.nd (.nd (.nd .lf [5,a,d,q,w90,h] .lf) [5,a,d,w,m,k] (.nd .lf [5,a,d,w,n,k] .lf)) [5,a,d,w33,m,k] (.nd (.nd .lf [5,a,d,w33,n,k] .lf) [5,a,d,c,m,u] (.nd .lf [5,a,d,c,m,v] .lf)))

def t360 : BT := (.nd (.nd (.nd .lf [5,a,d,c,w37,w73] .lf) [5,a,d,c,w37,w72] (.nd .lf [5,a,d,c,w37,w101] .lf)) [5,a,d,c,w37,k] (.nd (.nd .lf [5,a,d,c,w37,w45] .lf) [5,a,d,c,n,v] (.nd .lf [5,a,d,c,w62,v] .lf)))

def t361 : BT := .nd t359 [5,a,d,c,w37,n] t360

def t362 : BT := .nd t358 [5,a,d,q,n,r] t361

def t363 : BT := .nd t355 [5,a,d,e,w90,k] t362

def t364 : BT := (.nd (.nd (.nd (.nd .lf [5,a,d,c,w61,v] .lf) [5,a,d,c,k,33539071] .lf) [5,a,d,c,w45,u] (.nd .lf [5,a,d,c,w45,v] .lf)) [5,a,d,c,v,w66] (.nd (.nd .lf [5,a,d,c,v,w93] .lf) [5,a,d,w48,w36,k] (.nd .lf [5,a,d,w49,w35,k] .lf)))

def t365 : BT := (.nd (.nd (.nd .lf [5,a,d,m,f,u] .lf) [5,a,d,m,w29,k] (.nd .lf [5,a,d,m,28340091,h] .lf)) [5,a,d,m,w52,k] (.nd (.nd .lf [5,a,d,m,h,u] .lf) [5,a,d,m,w70,r] (.nd .lf [5,a,d,m,r,k] .lf)))

def t366 : BT := .nd t364 [5,a,d,w58,f,k] t365

def t367 : BT := (.nd (.nd (.nd .lf [5,a,d,m,k,u] .lf) [5,a,d,m,u] (.nd .lf [5,a,d,n,w29,k] .lf)) [5,a,d,n,w52,k] (.nd (.nd .lf [5,a,o,e,w31,c] .lf) [5,a,o,e,w31,f] (.nd .lf [5,a,o,e,c,w66] .lf)))

def t368 : BT := (.nd (.nd (.nd .lf [5,a,o,e,f,w37] .lf) [5,a,o,e,f,w66] (.nd .lf [5,a,o,e,w35,w36] .lf)) [5,a,o,e,n,k] (.nd (.nd .lf [5,a,o,w26,w25,c] .lf) [5,a,o,w26,w25,f] (.nd .lf [5,a,o,w26,w31,c] .lf)))

def t369 : BT := .nd t367 [5,a,o,e,m,k] t368

def t370 : BT := .nd t366 [5,a,d,m,r,u] t369

def t371 : BT := (.nd (.nd (.nd .lf [5,a,o,w26,c,w75] .lf) [5,a,o,w26,f,w36] (.nd .lf [5,a,o,w26,f,w75] .lf)) [5,a,o,w25,w31,c] (.nd (.nd .lf [5,a,o,w25,w31,f] .lf) [5,a,o,w25,c,w76] (.nd .lf [5,a,o,w25,f,w35] .lf)))

def t372 : BT := (.nd (.nd (.nd .lf [5,a,o,w31,c] .lf) [5,a,o,w31,c,f] (.nd .lf [5,a,o,w31,c,h] .lf)) [5,a,o,w31,f] (.nd (.nd .lf [5,a,o,w31,f,h] .lf) [5,a,o,q,c,w47] (.nd .lf [5,a,o,q,m,h] .lf)))

def t373 : BT := .nd t371 [5,a,o,w25,f,w76] t372

def t374 : BT := (.nd (.nd (.nd .lf [5,a,w39,e,m,k] .lf) [5,a,w39,q,m,h] (.nd .lf [5,a,w39,w58,f,h] .lf)) [5,a,y,e,m,k] (.nd (.nd .lf [5,a,y,e,n,k] .lf) [5,a,y,q,m,h] (.nd .lf [5,a,e,w31,c,n] .lf)))

def t375 : BT := (.nd (.nd (.nd .lf [5,a,e,w33,n,k] .lf) [5,a,e,c,m,v] (.nd .lf [5,a,e,c,w102,k] .lf)) [5,a,e,c,w37,n] (.nd (.nd .lf [5,a,e,c,n,w101] .lf) [5,a,e,c,n,k] (.nd .lf [5,a,e,c,n,u] .lf)))

def t376 : BT := .nd t374 [5,a,e,w33,m,k] t375

def t377 : BT := .nd t373 [5,a,w39,e,w58,h] t376

def t378 : BT := .nd t370 [5,a,o,w26,w31,f] t377

def t379 : BT := .nd t363 [5,a,d,c,w47,v] t378

def t380 : BT := .nd t348 [5,a,w27,e,c,v] t379

def t381 : BT := .nd t317 [5,g,a,w33,n,r] t380

def t382 : BT := (.nd (.nd (.nd (.nd .lf [5,a,e,c,n,w66] .lf) [5,a,e,c,n,w93] .lf) [5,a,e,c,w73,w72] (.nd .lf [5,a,e,c,w62,w47] .lf)) [5,a,e,c,w62,w61] (.nd (.nd .lf [5,a,e,c,w62,k] .lf) [5,a,e,c,w62,v] (.nd .lf [5,a,e,c,w71,k] .lf)))

def t383 : BT := (.nd (.nd (.nd .lf [5,a,e,c,w47,v] .lf) [5,a,e,c,w61,k] (.nd .lf [5,a,e,c,w61,v] .lf)) [5,a,e,c,k,w93] (.nd (.nd .lf [5,a,e,c,w45,v] .lf) [5,a,e,c,w55,w66] (.nd .lf [5,a,e,c,v,w66] .lf)))

def t384 : BT := .nd t382 [5,a,e,c,w68,k] t383

def t385 : BT := (.nd (.nd (.nd .lf [5,a,e,m,x,k] .lf) [5,a,e,m,w91,k] (.nd .lf [5,a,e,m,w54,k] .lf)) [5,a,e,m,f,k] (.nd (.nd .lf [5,a,e,m,f,u] .lf) [5,a,e,m,f,v] (.nd .lf [5,a,e,m,n,k] .lf)))

def t386 : BT := (.nd (.nd (.nd .lf [5,a,e,m,t,k] .lf) [5,a,e,m,w30,k] (.nd .lf [5,a,e,m,w32,k] .lf)) [5,a,e,m,w29,k] (.nd (.nd .lf [5,a,e,m,w68,k] .lf) [5,a,e,m,w44,k] (.nd .lf [5,a,e,m,w38,k] .lf)))

def t387 : BT := .nd t385 [5,a,e,m,t,s] t386

def t388 : BT := .nd t384 [5,a,e,c,v,w93] t387

def t389 : BT := (.nd (.nd (.nd .lf [5,a,e,m,k,w55] .lf) [5,a,e,m,k,v] (.nd .lf [5,a,e,z,n,k] .lf)) [5,a,e,w59,f,k] (.nd (.nd .lf [5,a,e,w34,n,k] .lf) [5,a,e,f,w90,k] (.nd .lf [5,a,e,f,w68,k] .lf)))

def t390 : BT := (.nd (.nd (.nd .lf [5,a,e,n,w67,k] .lf) [5,a,e,n,w43,k] (.nd .lf [5,a,e,n,w29,k] .lf)) [5,a,e,n,w68,k] (.nd (.nd .lf [5,a,e,n,w44,k] .lf) [5,a,e,w62,w67,h] (.nd .lf [5,a,w26,w25,c,n] .lf)))

def t391 : BT := .nd t389 [5,a,e,n,w28,k] t390

def t392 : BT := (.nd (.nd (.nd .lf [5,a,q,w33,n,h] .lf) [5,a,q,w88,m,h] (.nd .lf [5,a,q,c,m,s] .lf)) [5,a,q,c,n,w47] (.nd (.nd .lf [5,a,q,c,n,r] .lf) [5,a,q,c,n,s] (.nd .lf [5,a,q,c,n,k] .lf)))

def t393 : BT := (.nd (.nd (.nd .lf [5,a,q,c,w47,s] .lf) [5,a,q,c,s,w61] (.nd .lf [5,a,q,c,s,w45] .lf)) [5,a,q,m,x,h] (.nd (.nd .lf [5,a,q,m,w91,h] .lf) [5,a,q,m,w54,h] (.nd .lf [5,a,q,m,f,h] .lf)))

def t394 : BT := .nd t392 [5,a,q,c,w47,w38] t393

def t395 : BT := .nd t391 [5,a,q,w33,m,h] t394

def t396 : BT := .nd t388 [5,a,e,m,s,k] t395

def t397 : BT := (.nd (.nd (.nd (.nd .lf [5,a,q,m,f,s] .lf) [5,a,q,m,f,k] .lf) [5,a,q,m,f,u] (.nd .lf [5,a,q,m,n,h] .lf)) [5,a,q,m,t,h] (.nd (.nd .lf [5,a,q,m,w30,h] .lf) [5,a,q,m,w32,h] (.nd .lf [5,a,q,m,w57,h] .lf)))

def t398 : BT := (.nd (.nd (.nd .lf [5,a,q,m,w68,h] .lf) [5,a,q,m,w44,h] (.nd .lf [5,a,q,m,h,w38] .lf)) [5,a,q,m,h,s] (.nd (.nd .lf [5,a,q,w59,f,h] .lf) [5,a,q,f,w90,h] (.nd .lf [5,a,q,f,w68,h] .lf)))

def t399 : BT := .nd t397 [5,a,q,m,w29,h] t398

def t400 : BT := (.nd (.nd (.nd .lf [5,a,w,c,n,k] .lf) [5,a,w,m,f,k] (.nd .lf [5,a,c,m,f,u] .lf)) [5,a,c,m,t,r] (.nd (.nd .lf [5,a,c,w34,n,k] .lf) [5,a,c,f,n,u] (.nd .lf [5,a,c,f,w45,u] .lf)))

def t401 : BT := (.nd (.nd (.nd .lf [5,a,c,n,t,r] .lf) [5,a,c,n,w28,k] (.nd .lf [5,a,c,n,w52,k] .lf)) [5,a,c,n,r,k] (.nd (.nd .lf [5,a,c,n,k,u] .lf) [5,a,c,t,w62,r] (.nd .lf [5,a,c,t,w47,w38] .lf)))

def t402 : BT := .nd t400 [5,a,c,f,w55,w66] t401

def t403 : BT := .nd t399 [5,a,q,n,w29,h] t402

def t404 : BT := (.nd (.nd (.nd .lf [5,a,c,w62,w78,h] .lf) [5,a,m,x,f,k] (.nd .lf [5,a,m,x,t,h] .lf)) [5,a,m,f,t,r] (.nd (.nd .lf [5,a,m,f,w32,k] .lf) [5,a,m,f,w57,h] (.nd .lf [5,a,m,f,28340091,h] .lf)))

def t405 : BT := (.nd (.nd (.nd .lf [5,a,m,f,h,u] .lf) [5,a,m,f,w70,r] (.nd .lf [5,a,m,f,r,k] .lf)) [5,a,m,f,r,u] (.nd (.nd .lf [5,a,m,f,k,u] .lf) [5,a,m,f,u] (.nd .lf [5,a,m,t,w32,h] .lf)))

def t406 : BT := .nd t404 [5,a,m,f,w52,k] t405

def t407 : BT := (.nd (.nd (.nd .lf [5,1083391,e,c,t,h] .lf) [5,w27,d,e,c,v] (.nd .lf [5,w27,d,w,c,k] .lf)) [5,w27,d,w,f,k] (.nd (.nd .lf [5,w27,d,c,15744495,h] .lf) [5,w27,d,c,w54,k] (.nd .lf [5,w27,d,c,f,k] .lf)))

def t408 : BT := (.nd (.nd (.nd .lf [5,w27,d,c,t,h] .lf) [5,w27,d,c,t,s] (.nd .lf [5,w27,d,c,t,k] .lf)) [5,w27,d,c,t,v] (.nd (.nd .lf [5,w27,d,c,w28,k] .lf) [5,w27,d,c,w29,k] (.nd .lf [5,w27,d,c,h,v] .lf)))

def t409 : BT := .nd t407 [5,w27,d,c,f,v] t408

def t410 : BT := .nd t406 [5,1083391,e,c,f,k] t409

def t411 : BT := .nd t403 [5,a,c,t,r,w45] t410

def t412 : BT := .nd t396 [5,a,q,m,f,r] t411

def t413 : BT := (.nd (.nd (.nd (.nd .lf [5,w27,d,c,s,k] .lf) [5,w27,d,c,s,v] .lf) [5,w27,d,c,k,v] (.nd .lf [5,w27,d,c,v] .lf)) [5,w27,d,x,f,k] (.nd (.nd .lf [5,w27,d,x,t,h] .lf) [5,w27,d,f,w43,k] (.nd .lf [5,w27,d,f,w29,k] .lf)))

def t414 : BT := (.nd (.nd (.nd .lf [5,w27,w39,c,f,k] .lf) [5,w27,w39,c,t,h] (.nd .lf [5,w27,w,c,f,k] .lf)) [5,w27,w,c,t,h] (.nd (.nd .lf [5,w27,c,x,f,k] .lf) [5,w27,c,x,t,h] (.nd .lf [5,w27,c,f,w28,k] .lf)))

def t415 : BT := .nd t413 [5,w27,d,t,w43,h] t414

def t416 : BT := (.nd (.nd (.nd .lf [5,w27,c,f,w38,k] .lf) [5,w27,c,f,k,w55] (.nd .lf [5,w27,c,t,w28,h] .lf)) [5,w27,c,t,w78,h] (.nd (.nd .lf [5,w27,c,t,w44,h] .lf) [5,w27,c,t,h,w38] (.nd .lf [5,w41,d,e,m,k] .lf)))

def t417 : BT := (.nd (.nd (.nd .lf [5,w41,w39,e,m,h] .lf) [5,w41,e,c,n,k] (.nd .lf [5,w41,e,m,f,k] .lf)) [5,w41,e,m,t,h] (.nd (.nd .lf [5,w41,q,c,n,h] .lf) [5,w41,q,m,f,h] (.nd .lf [5,2096161,d,c,f,k] .lf)))

def t418 : BT := .nd t416 [5,w41,d,q,m,h] t417

def t419 : BT := .nd t415 [5,w27,c,f,w44,k] t418

def t420 : BT := (.nd (.nd (.nd .lf [5,2096161,w39,c,f,h] .lf) [5,d,y,e,m,k] (.nd .lf [5,d,y,e,n,k] .lf)) [5,d,y,q,m,h] (.nd (.nd .lf [5,d,e,w,m,k] .lf) [5,d,e,w,n,k] (.nd .lf [5,d,e,c,m,v] .lf)))

def t421 : BT := (.nd (.nd (.nd .lf [5,d,e,c,n,v] .lf) [5,d,e,c,w62,v] (.nd .lf [5,d,e,c,w47,v] .lf)) [5,d,e,c,w61,v] (.nd (.nd .lf [5,d,e,c,w45,v] .lf) [5,d,e,c,v,w66] (.nd .lf [5,d,e,c,v,w93] .lf)))

def t422 : BT := .nd t420 [5,d,e,c,w37,n] t421

def t423 : BT := (.nd (.nd (.nd .lf [5,d,e,m,w40,k] .lf) [5,d,e,m,w42,k] (.nd .lf [5,d,e,m,k,w60] .lf)) [5,d,e,n,w29,k] (.nd (.nd .lf [5,d,e,n,w40,k] .lf) [5,d,q,w,m,h] (.nd .lf [5,d,q,w,n,h] .lf)))

def t424 : BT := (.nd (.nd (.nd .lf [5,d,q,c,m,s] .lf) [5,d,q,c,n,s] (.nd .lf [5,d,q,c,w47,s] .lf)) [5,d,q,c,s,w61] (.nd (.nd .lf [5,d,q,c,s,w45] .lf) [5,d,q,m,w29,h] (.nd .lf [5,d,q,m,w40,h] .lf)))

def t425 : BT := .nd t423 [5,d,q,w77,m,h] t424

def t426 : BT := .nd t422 [5,d,e,m,w29,k] t425

def t427 : BT := .nd t419 [5,2096161,d,c,t,h] t426

def t428 : BT := (.nd (.nd (.nd (.nd .lf [5,d,q,n,w29,h] .lf) [5,d,c,m,f,u] .lf) [5,d,c,m,t,r] (.nd .lf [5,d,c,w59,f,k] .lf)) [5,d,c,w59,t,h] (.nd (.nd .lf [5,d,c,f,n,u] .lf) [5,d,c,f,w71,k] (.nd .lf [5,d,c,f,32441310,k] .lf)))

def t429 : BT := (.nd (.nd (.nd .lf [5,d,c,f,k,33553441] .lf) [5,d,c,f,w45,u] (.nd .lf [5,d,c,n,t,r] .lf)) [5,d,c,t,w62,r] (.nd (.nd .lf [5,d,c,t,w71,h] .lf) [5,d,c,t,18873905,h] (.nd .lf [5,d,c,t,32441310,h] .lf)))

def t430 : BT := .nd t428 [5,d,c,f,32570401,k] t429

def t431 : BT := (.nd (.nd (.nd .lf [5,d,c,t,r,w45] .lf) [5,e,w,c,n,k] (.nd .lf [5,e,w,m,f,k] .lf)) [5,e,c,z,n,k] (.nd (.nd .lf [5,e,c,f,k,w95] .lf) [5,e,c,f,w55,w66] (.nd .lf [5,e,c,n,w28,k] .lf)))

def t432 : BT := (.nd (.nd (.nd .lf [5,e,c,n,w42,k] .lf) [5,e,c,n,k,w60] (.nd .lf [5,e,c,t,h,w95] .lf)) [5,e,c,t,w47,w38] (.nd (.nd .lf [5,e,c,w62,w78,h] .lf) [5,e,m,x,f,k] (.nd .lf [5,e,m,x,t,h] .lf)))

def t433 : BT := .nd t431 [5,e,c,n,w40,k] t432

def t434 : BT := .nd t430 [5,d,c,t,h,32570401] t433

def t435 : BT := (.nd (.nd (.nd .lf [5,e,m,f,w40,k] .lf) [5,e,m,f,w42,k] (.nd .lf [5,e,m,f,k,w60] .lf)) [5,e,m,t,w30,h] (.nd (.nd .lf [5,q,w,c,n,h] .lf) [5,q,w,m,f,h] (.nd .lf [5,q,w77,m,f,h] .lf)))

def t436 : BT := (.nd (.nd (.nd .lf [5,q,c,f,w47,w38] .lf) [5,q,c,n,w28,h] (.nd .lf [5,q,m,x,f,h] .lf)) [5,q,m,f,w30,h] (.nd (.nd .lf [5,q,m,f,w40,h] .lf) [5,q,m,f,h,w42] (.nd .lf [6,i,j,1024,e,c,n] .lf)))

def t437 : BT := .nd t435 [5,q,c,f,h,w95] t436

def t438 : BT := (.nd (.nd (.nd .lf [6,i,j,15360,a,d,c] .lf) [6,i,j,29696,e,c,f] (.nd .lf [6,i,j,b,a,d,e,w82] .lf)) [6,i,j,b,a,d,c,u] (.nd (.nd .lf [6,i,j,b,a,d,8675592] .lf) [6,i,j,b,a,2181186,c] (.nd .lf [6,i,j,b,a,w39,c,r] .lf)))

def t439 : BT := (.nd (.nd (.nd .lf [6,i,j,b,a,q,c,w38] .lf) [6,i,j,b,a,w33,x] (.nd .lf [6,i,j,b,a,w33,w34] .lf)) [6,i,j,b,a,w33,w28] (.nd (.nd .lf [6,i,j,b,a,w33,w32] .lf) [6,i,j,b,a,x,w34] (.nd .lf [6,i,j,b,a,x,w28] .lf)))

def t440 : BT := .nd t438 [6,i,j,b,a,e,c,w55] t439

def t441 : BT := .nd t437 [6,i,j,4096,a,o,c] t440

def t442 : BT := .nd t434 [5,e,m,f,w30,k] t441

def t443 : BT := .nd t427 [5,d,q,m,h,w42] t442

def t444 : BT := .nd t412 [5,w27,d,c,w70,s] t443

def t445 : BT := (.nd (.nd (.nd (.nd .lf [6,i,j,b,a,w34,w32] .lf) [6,i,j,b,a,w34,w29] .lf) [6,i,j,b,a,w28,w32] (.nd .lf [6,i,j,b,a,w28,w29] .lf)) [6,i,j,b,a,w32,w29] (.nd (.nd .lf [6,i,j,b,w98,d,c] .lf) [6,i,j,b,w41,d,c,r] (.nd .lf [6,i,j,b,w41,e,c,w38] .lf)))

def t446 : BT := (.nd (.nd (.nd .lf [6,i,j,b,d,q,c,w42] .lf) [6,i,j,b,d,w,z] (.nd .lf [6,i,j,b,d,w,w34] .lf)) [6,i,j,b,d,w,w30] (.nd (.nd .lf [6,i,j,b,d,w,w32] .lf) [6,i,j,b,d,z,w34] (.nd .lf [6,i,j,b,d,z,w30] .lf)))

def t447 : BT := .nd t445 [6,i,j,b,d,e,c,w60] t446

def t448 : BT := (.nd (.nd (.nd .lf [6,i,j,b,d,w34,w32] .lf) [6,i,j,b,d,w34,w29] (.nd .lf [6,i,j,b,d,w30,w32] .lf)) [6,i,j,b,d,w30,w29] (.nd (.nd .lf [6,i,j,b,d,w32,w29] .lf) [6,i,j,b,w39,e,c,w42] (.nd .lf [6,i,j,b,y,e,z] .lf)))

def t449 : BT := (.nd (.nd (.nd .lf [6,i,j,b,y,e,w30] .lf) [6,i,j,b,y,e,w28] (.nd .lf [6,i,j,b,y,w,c] .lf)) [6,i,j,b,y,w,f] (.nd (.nd .lf [6,i,j,b,y,w33,c] .lf) [6,i,j,b,y,w33,f] (.nd .lf [6,i,j,b,y,c,w30] .lf)))

def t450 : BT := .nd t448 [6,i,j,b,y,e,x] t449

def t451 : BT := .nd t447 [6,i,j,b,d,z,w29] t450

def t452 : BT := (.nd (.nd (.nd .lf [6,i,j,b,y,z,f] .lf) [6,i,j,b,y,x,f] (.nd .lf [6,i,j,b,e,c,17320464] .lf)) [6,i,j,b,e,w83,f] (.nd (.nd .lf [6,i,j,b,e,z,x] .lf) [6,i,j,b,e,z,w30] (.nd .lf [6,i,j,b,e,z,w29] .lf)))

def t453 : BT := (.nd (.nd (.nd .lf [6,i,j,b,e,x,w29] .lf) [6,i,j,b,e,w30,w28] (.nd .lf [6,i,j,b,e,w30,w29] .lf)) [6,i,j,b,e,w28,w29] (.nd (.nd .lf [6,i,j,b,w81,c,f] .lf) [6,i,j,b,w,w33,c] (.nd .lf [6,i,j,b,w,w33,f] .lf)))

def t454 : BT := .nd t452 [6,i,j,b,e,x,w28] t453

def t455 : BT := (.nd (.nd (.nd .lf [6,i,j,b,w,c,w32] .lf) [6,i,j,b,w,z,f] (.nd .lf [6,i,j,b,w,w34,f] .lf)) [6,i,j,b,w33,c,w28] (.nd (.nd .lf [6,i,j,b,w33,c,w32] .lf) [6,i,j,b,w33,x,f] (.nd .lf [6,i,j,b,w33,w34,f] .lf)))

def t456 : BT := (.nd (.nd (.nd .lf [6,i,j,b,c,w30,w32] .lf) [6,i,j,b,c,w28,w32] (.nd .lf [6,i,j,b,z,x,f] .lf)) [6,i,j,b,z,w34,f] (.nd (.nd .lf [6,i,j,b,x,w34,f] .lf) [6,i,j,g,a,d,m,r] (.nd .lf [6,i,j,g,d,e,m,w42] .lf)))

def t457 : BT := .nd t455 [6,i,j,b,c,w30,w28] t456

def t458 : BT := .nd t454 [6,i,j,b,w,c,w30] t457

def t459 : BT := .nd t451 [6,i,j,b,y,c,w28] t458

def t460 : BT := (.nd (.nd (.nd (.nd .lf [6,i,j,a,d,e,w102] .lf) [6,i,j,a,d,e,n] .lf) [6,i,j,a,d,e,w73] (.nd .lf [6,i,j,a,d,e,w72] .lf)) [6,i,j,a,d,e,w67] (.nd (.nd .lf [6,i,j,a,d,w26,n] .lf) [6,i,j,a,d,w25,n] (.nd .lf [6,i,j,a,d,q,m,h] .lf)))

def t461 : BT := (.nd (.nd (.nd .lf [6,i,j,a,d,w33,n] .lf) [6,i,j,a,d,c,v] (.nd .lf [6,i,j,a,d,c,33539071] .lf)) [6,i,j,a,d,n,w29] (.nd (.nd .lf [6,i,j,a,d,n,w52] .lf) [6,i,j,a,o,e,c] (.nd .lf [6,i,j,a,o,e,c,k] .lf)))

def t462 : BT := .nd t460 [6,i,j,a,d,w,n] t461

def t463 : BT := (.nd (.nd (.nd .lf [6,i,j,a,o,e,w49] .lf) [6,i,j,a,o,e,m] (.nd .lf [6,i,j,a,o,e,z] .lf)) [6,i,j,a,o,e,x] (.nd (.nd .lf [6,i,j,a,o,e,w91] .lf) [6,i,j,a,o,e,w34] (.nd .lf [6,i,j,a,o,e,w54] .lf)))

def t464 : BT := (.nd (.nd (.nd .lf [6,i,j,a,o,e,w35] .lf) [6,i,j,a,o,e,w36] (.nd .lf [6,i,j,a,o,e,n] .lf)) [6,i,j,a,o,e,w30] (.nd (.nd .lf [6,i,j,a,o,e,w28] .lf) [6,i,j,a,o,e,w67] (.nd .lf [6,i,j,a,o,e,w32] .lf)))

def t465 : BT := .nd t463 [6,i,j,a,o,e,f] t464

def t466 : BT := .nd t462 [6,i,j,a,o,e,w48] t465

def t467 : BT := (.nd (.nd (.nd .lf [6,i,j,a,o,w26,c] .lf) [6,i,j,a,o,w26,f] (.nd .lf [6,i,j,a,o,w25,c] .lf)) [6,i,j,a,o,w25,f] (.nd (.nd .lf [6,i,j,a,o,w,c] .lf) [6,i,j,a,o,w,f] (.nd .lf [6,i,j,a,o,c,w34] .lf)))

def t468 : BT := (.nd (.nd (.nd .lf [6,i,j,a,o,c,w52] .lf) [6,i,j,a,o,x,f] (.nd .lf [6,i,j,a,o,f,w32] .lf)) [6,i,j,a,o,f,w52] (.nd (.nd .lf [6,i,j,a,w39,c,s] .lf) [6,i,j,a,y,e,n] (.nd .lf [6,i,j,a,e,w33,n] .lf)))

def t469 : BT := .nd t467 [6,i,j,a,o,c,w28] t468

def t470 : BT := (.nd (.nd (.nd .lf [6,i,j,a,e,c,n] .lf) [6,i,j,a,e,c,w94] (.nd .lf [6,i,j,a,e,c,w55] .lf)) [6,i,j,a,e,c,v] (.nd (.nd .lf [6,i,j,a,e,m,n] .lf) [6,i,j,a,e,z,n] (.nd .lf [6,i,j,a,e,w34,n] .lf)))

def t471 : BT := (.nd (.nd (.nd .lf [6,i,j,a,e,f,w94] .lf) [6,i,j,a,e,n,w28] (.nd .lf [6,i,j,a,e,n,w67] .lf)) [6,i,j,a,e,n,w43] (.nd (.nd .lf [6,i,j,a,e,n,w29] .lf) [6,i,j,a,e,n,w68] (.nd .lf [6,i,j,a,e,n,w44] .lf)))

def t472 : BT := .nd t470 [6,i,j,a,e,f,w67] t471

def t473 : BT := .nd t469 [6,i,j,a,e,c,w102] t472

def t474 : BT := .nd t466 [6,i,j,a,o,e,w43] t473

def t475 : BT := .nd t459 [6,i,j,a,d,e,m,k] t474

def t476 : BT := (.nd (.nd (.nd (.nd .lf [6,i,j,a,c,w34,n] .lf) [6,i,j,a,c,f,w55] .lf) [6,i,j,a,c,n,w28] (.nd .lf [6,i,j,a,c,n,w52] .lf)) [6,i,j,a,c,t,w38] (.nd (.nd .lf [6,i,j,w64,e,c,n] .lf) [6,i,j,w63,e,c,n] (.nd .lf [6,i,j,w41,d,e,m,h] .lf)))

def t477 : BT := (.nd (.nd (.nd .lf [6,i,j,d,e,w,n] .lf) [6,i,j,d,e,c,v] (.nd .lf [6,i,j,d,e,n,w29] .lf)) [6,i,j,d,e,n,w40] (.nd (.nd .lf [6,i,j,o,e,w,c] .lf) [6,i,j,o,e,w,f] (.nd .lf [6,i,j,o,e,c,z] .lf)))

def t478 : BT := .nd t476 [6,i,j,d,y,e,n] t477

def t479 : BT := (.nd (.nd (.nd .lf [6,i,j,o,e,c,w40] .lf) [6,i,j,o,e,x,f] (.nd .lf [6,i,j,o,e,f,w30] .lf)) [6,i,j,o,e,f,w40] (.nd (.nd .lf [6,i,j,w39,e,c,s] .lf) [6,i,j,e,w,c,n] (.nd .lf [6,i,j,e,c,z,n] .lf)))

def t480 : BT := (.nd (.nd (.nd .lf [6,i,j,e,c,f,33524735] .lf) [6,i,j,e,c,n,w28] (.nd .lf [6,i,j,e,c,n,w40] .lf)) [6,i,j,e,c,t,w38] (.nd (.nd .lf [6,i,l,a,d,e,n] .lf) [6,i,l,a,o,e,c] (.nd .lf [6,i,l,a,o,e,f] .lf)))

def t481 : BT := .nd t479 [6,i,j,e,c,f,w55] t480

def t482 : BT := .nd t478 [6,i,j,o,e,c,w28] t481

def t483 : BT := (.nd (.nd (.nd .lf [6,i,2016,b,e,c,f] .lf) [6,i,3040,b,e,c,f] (.nd .lf [6,i,5088,b,a,d,c] .lf)) [6,i,17376,b,a,d,c] (.nd (.nd .lf [6,i,b,g,a,e,w49,w38] .lf) [6,i,b,g,d,e,w49,w42] (.nd .lf [6,i,b,a,d,e,w49,k] .lf)))

def t484 : BT := (.nd (.nd (.nd .lf [6,i,b,a,d,e,w36] .lf) [6,i,b,a,d,e,w37] (.nd .lf [6,i,b,a,d,e,w72] .lf)) [6,i,b,a,d,e,w85] (.nd (.nd .lf [6,i,b,a,d,w26,w36] .lf) [6,i,b,a,d,w25,c] (.nd .lf [6,i,b,a,d,w25,c,k] .lf)))

def t485 : BT := .nd t483 [6,i,b,a,d,e,16235535] t484

def t486 : BT := (.nd (.nd (.nd .lf [6,i,b,a,d,w25,w49] .lf) [6,i,b,a,d,w25,m] (.nd .lf [6,i,b,a,d,w25,z] .lf)) [6,i,b,a,d,w25,x] (.nd (.nd .lf [6,i,b,a,d,w25,w34] .lf) [6,i,b,a,d,w25,12989420] (.nd .lf [6,i,b,a,d,w25,w54] .lf)))

def t487 : BT := (.nd (.nd (.nd .lf [6,i,b,a,d,w25,w35] .lf) [6,i,b,a,d,w25,w36] (.nd .lf [6,i,b,a,d,w25,n] .lf)) [6,i,b,a,d,w25,w30] (.nd (.nd .lf [6,i,b,a,d,w25,w28] .lf) [6,i,b,a,d,w25,w32] (.nd .lf [6,i,b,a,d,w25,w85] .lf)))

def t488 : BT := .nd t486 [6,i,b,a,d,w25,f] t487

def t489 : BT := .nd t485 [6,i,b,a,d,w25,w48] t488

def t490 : BT := .nd t482 [6,i,l,a,e,c,n] t489

def t491 : BT := (.nd (.nd (.nd (.nd .lf [6,i,b,a,d,w31,c] .lf) [6,i,b,a,d,w31,f] .lf) [6,i,b,a,d,w,w36] (.nd .lf [6,i,b,a,d,w33,w36] .lf)) [6,i,b,a,d,c,16235535] (.nd (.nd .lf [6,i,b,a,d,c,w36] .lf) [6,i,b,a,d,c,w37] (.nd .lf [6,i,b,a,d,c,29223963] .lf)))

def t492 : BT := (.nd (.nd (.nd .lf [6,i,b,a,d,c,v] .lf) [6,i,b,a,d,w48,w36] (.nd .lf [6,i,b,a,d,w49,w36] .lf)) [6,i,b,a,d,z,w36] (.nd (.nd .lf [6,i,b,a,d,x,w36] .lf) [6,i,b,a,d,f,w85] (.nd .lf [6,i,b,a,d,f,29223963] .lf)))

def t493 : BT := .nd t491 [6,i,b,a,d,c,u] t492

def t494 : BT := (.nd (.nd (.nd .lf [6,i,b,a,d,w36,w85] .lf) [6,i,b,a,d,w36,w43] (.nd .lf [6,i,b,a,d,w36,w29] .lf)) [6,i,b,a,d,w36,25977848] (.nd (.nd .lf [6,i,b,a,d,w36,w52] .lf) [6,i,b,a,o,e,w36] (.nd .lf [6,i,b,a,o,w25,c] .lf)))

def t495 : BT := (.nd (.nd (.nd .lf [6,i,b,a,w39,e,w49,h] .lf) [6,i,b,a,y,e,w36] (.nd .lf [6,i,b,a,y,w25,c] .lf)) [6,i,b,a,y,w25,f] (.nd (.nd .lf [6,i,b,a,y,c,w36] .lf) [6,i,b,a,e,w33,w36] (.nd .lf [6,i,b,a,e,c,v] .lf)))

def t496 : BT := .nd t494 [6,i,b,a,o,w25,f] t495

def t497 : BT := .nd t493 [6,i,b,a,d,w36,w32] t496

def t498 : BT := (.nd (.nd (.nd .lf [6,i,b,a,e,w36,w44] .lf) [6,i,b,a,w25,c,x] (.nd .lf [6,i,b,a,w25,c,w32] .lf)) [6,i,b,a,w25,c,w44] (.nd (.nd .lf [6,i,b,a,w25,w34,f] .lf) [6,i,b,a,w25,f,w28] (.nd .lf [6,i,b,a,w25,f,w44] .lf)))

def t499 : BT := (.nd (.nd (.nd .lf [6,i,b,a,c,x,w36] .lf) [6,i,b,a,c,f,u] (.nd .lf [6,i,b,a,c,w36,w32] .lf)) [6,i,b,a,c,w36,w44] (.nd (.nd .lf [6,i,b,a,c,t,r] .lf) [6,i,b,w27,d,c,w36] (.nd .lf [6,i,b,w41,d,e,w49,h] .lf)))

def t500 : BT := .nd t498 [6,i,b,a,q,c,s] t499

def t501 : BT := (.nd (.nd (.nd .lf [6,i,b,d,y,w25,c] .lf) [6,i,b,d,y,w25,f] (.nd .lf [6,i,b,d,y,c,w36] .lf)) [6,i,b,d,e,w,w36] (.nd (.nd .lf [6,i,b,d,e,c,v] .lf) [6,i,b,d,e,w36,w29] (.nd .lf [6,i,b,d,e,w36,w40] .lf)))

def t502 : BT := (.nd (.nd (.nd .lf [6,i,b,d,w25,c,w32] .lf) [6,i,b,d,w25,c,w40] (.nd .lf [6,i,b,d,w25,w34,f] .lf)) [6,i,b,d,w25,f,w30] (.nd (.nd .lf [6,i,b,d,w25,f,w40] .lf) [6,i,b,d,q,c,s] (.nd .lf [6,i,b,d,c,z,w36] .lf)))

def t503 : BT := .nd t501 [6,i,b,d,w25,c,z] t502

def t504 : BT := .nd t500 [6,i,b,d,y,e,w36] t503

def t505 : BT := .nd t497 [6,i,b,a,e,w36,w29] t504

def t506 : BT := .nd t490 [6,i,b,a,d,w25,w43] t505

def t507 : BT := .nd t475 [6,i,j,a,w,c,n] t506

def t508 : BT := .nd t444 [6,i,j,b,a,x,w29] t507

def t509 : BT := .nd t381 [5,a,e,c,n,v] t508

def t510 : BT := .nd t254 [5,b,d,c,w34,v] t509

def t511 : BT := (.nd (.nd (.nd (.nd .lf [6,i,b,d,c,w36,w32] .lf) [6,i,b,d,c,w36,w40] .lf) [6,i,b,d,c,t,r] (.nd .lf [6,i,w50,a,d,e,w36] .lf)) [6,i,w50,a,d,w25,c] (.nd (.nd .lf [6,i,w50,a,d,w25,f] .lf) [6,i,w50,a,d,c,w36] (.nd .lf [6,i,w51,a,d,e,w49] .lf)))

def t512 : BT := (.nd (.nd (.nd .lf [6,i,w51,a,d,e,w36] .lf) [6,i,w51,a,d,e,n] (.nd .lf [6,i,w51,a,d,c,w36] .lf)) [6,i,w51,a,d,w49,f] (.nd (.nd .lf [6,i,w51,a,e,c,n] .lf) [6,i,w51,a,e,m,f] (.nd .lf [6,i,w51,w63,e,c,f] .lf)))

def t513 : BT := .nd t511 [6,i,w51,a,d,e,m] t512

def t514 : BT := (.nd (.nd (.nd .lf [6,i,g,a,d,m,r] .lf) [6,i,g,a,o,w25,c] (.nd .lf [6,i,g,a,o,w25,c,h] .lf)) [6,i,g,a,o,w25,f] (.nd (.nd .lf [6,i,g,a,e,w49,w38] .lf) [6,i,g,a,w49,f,w38] (.nd .lf [6,i,g,a,m,f,r] .lf)))

def t515 : BT := (.nd (.nd (.nd .lf [6,i,g,w27,d,c,s] .lf) [6,i,a,d,o,e,w36] (.nd .lf [6,i,a,d,o,w25,c] .lf)) [6,i,a,d,o,w25,f] (.nd (.nd .lf [6,i,a,d,o,c,w36] .lf) [6,i,a,d,e,w25,n] (.nd .lf [6,i,a,d,e,w49,k] .lf)))

def t516 : BT := .nd t514 [6,i,g,w63,e,c,s] t515

def t517 : BT := .nd t513 [6,i,w51,w27,d,c,f] t516

def t518 : BT := (.nd (.nd (.nd (.nd .lf [6,i,a,d,e,w36,n] .lf) [6,i,a,d,e,w36,w72] .lf) [6,i,a,d,e,w36,k] (.nd .lf [6,i,a,d,e,w36,w45] .lf)) [6,i,a,d,e,n,w72] (.nd (.nd .lf [6,i,a,d,e,n,k] .lf) [6,i,a,d,e,n,w75] (.nd .lf [6,i,a,d,w25,c,w45] .lf)))

def t519 : BT := (.nd (.nd (.nd .lf [6,i,a,d,w25,f,w45] .lf) [6,i,a,d,q,m,h] (.nd .lf [6,i,a,d,c,w36,n] .lf)) [6,i,a,d,c,w36,w72] (.nd (.nd .lf [6,i,a,d,c,w36,k] .lf) [6,i,a,d,c,w36,w45] (.nd .lf [6,i,a,d,w49,f,k] .lf)))

def t520 : BT := .nd t518 [6,i,a,d,w25,f,n] t519

def t521 : BT := (.nd (.nd (.nd .lf [6,i,a,o,e,w25,f] .lf) [6,i,a,o,e,c,w75] (.nd .lf [6,i,a,o,e,f,w36] .lf)) [6,i,a,o,e,f,w75] (.nd (.nd .lf [6,i,a,o,w25,c] .lf) [6,i,a,o,w25,c,f] (.nd .lf [6,i,a,o,w25,c,h] .lf)))

def t522 : BT := (.nd (.nd (.nd .lf [6,i,a,o,w25,f,h] .lf) [6,i,a,w39,e,w49,h] (.nd .lf [6,i,a,w39,w49,f,h] .lf)) [6,i,a,e,w25,c,n] (.nd (.nd .lf [6,i,a,e,c,w36,n] .lf) [6,i,a,e,c,n,w72] (.nd .lf [6,i,a,e,c,n,k] .lf)))

def t523 : BT := .nd t521 [6,i,a,o,w25,f] t522

def t524 : BT := .nd t520 [6,i,a,o,e,w25,c] t523

def t525 : BT := .nd t517 [6,i,a,d,e,m,k] t524

def t526 : BT := (.nd (.nd (.nd (.nd .lf [6,i,a,e,m,f,k] .lf) [6,i,a,q,m,f,h] .lf) [6,i,w63,e,c,f,k] (.nd .lf [6,i,w63,e,c,t,h] .lf)) [6,i,w27,d,c,f,k] (.nd (.nd .lf [6,i,w27,d,c,t,h] .lf) [6,i,d,e,c,w36,n] (.nd .lf [6,33,l,b,d,c,f] .lf)))

def t527 : BT := (.nd (.nd (.nd .lf [6,132,l,b,d,c,f] .lf) [6,528,l,b,a,e,c] (.nd .lf [6,j,l,a,d,e,n] .lf)) [6,j,l,a,o,e,c] (.nd (.nd .lf [6,j,l,a,o,e,f] .lf) [6,j,l,a,e,c,n] (.nd .lf [6,j,1055,b,e,c,f] .lf)))

def t528 : BT := .nd t526 [6,66,l,b,a,e,c] t527

def t529 : BT := (.nd (.nd (.nd .lf [6,j,4127,b,a,d,c] .lf) [6,j,16415,b,a,d,c] (.nd .lf [6,j,b,g,a,e,w48,w38] .lf)) [6,j,b,g,d,e,w48,w42] (.nd (.nd .lf [6,j,b,a,d,e,w48,k] .lf) [6,j,b,a,d,e,16236000] (.nd .lf [6,j,b,a,d,e,w35] .lf)))

def t530 : BT := (.nd (.nd (.nd .lf [6,j,b,a,d,e,w73] .lf) [6,j,b,a,d,e,w84] (.nd .lf [6,j,b,a,d,w26,c] .lf)) [6,j,b,a,d,w26,c,k] (.nd (.nd .lf [6,j,b,a,d,w26,w48] .lf) [6,j,b,a,d,w26,w49] (.nd .lf [6,j,b,a,d,w26,m] .lf)))

def t531 : BT := .nd t529 [6,j,b,a,d,e,w37] t530

def t532 : BT := .nd t528 [6,j,2079,b,e,c,f] t531

def t533 : BT := (.nd (.nd (.nd .lf [6,j,b,a,d,w26,x] .lf) [6,j,b,a,d,w26,w34] (.nd .lf [6,j,b,a,d,w26,12988831] .lf)) [6,j,b,a,d,w26,w54] (.nd (.nd .lf [6,j,b,a,d,w26,f] .lf) [6,j,b,a,d,w26,w35] (.nd .lf [6,j,b,a,d,w26,w36] .lf)))

def t534 : BT := (.nd (.nd (.nd .lf [6,j,b,a,d,w26,w30] .lf) [6,j,b,a,d,w26,w28] (.nd .lf [6,j,b,a,d,w26,w32] .lf)) [6,j,b,a,d,w26,w84] (.nd (.nd .lf [6,j,b,a,d,w26,w43] .lf) [6,j,b,a,d,w25,w35] (.nd .lf [6,j,b,a,d,w31,c] .lf)))

def t535 : BT := .nd t533 [6,j,b,a,d,w26,n] t534

def t536 : BT := (.nd (.nd (.nd .lf [6,j,b,a,d,w,w35] .lf) [6,j,b,a,d,w33,w35] (.nd .lf [6,j,b,a,d,c,16236000] .lf)) [6,j,b,a,d,c,w35] (.nd (.nd .lf [6,j,b,a,d,c,w37] .lf) [6,j,b,a,d,c,29224800] (.nd .lf [6,j,b,a,d,c,u] .lf)))

def t537 : BT := (.nd (.nd (.nd .lf [6,j,b,a,d,w48,w35] .lf) [6,j,b,a,d,w49,w35] (.nd .lf [6,j,b,a,d,z,w35] .lf)) [6,j,b,a,d,x,w35] (.nd (.nd .lf [6,j,b,a,d,f,w84] .lf) [6,j,b,a,d,f,29224800] (.nd .lf [6,j,b,a,d,w35,w32] .lf)))

def t538 : BT := .nd t536 [6,j,b,a,d,c,v] t537

def t539 : BT := .nd t535 [6,j,b,a,d,w31,f] t538

def t540 : BT := .nd t532 [6,j,b,a,d,w26,z] t539

def t541 : BT := .nd t525 [6,i,a,e,c,n,w75] t540

def t542 : BT := (.nd (.nd (.nd (.nd .lf [6,j,b,a,d,w35,w43] .lf) [6,j,b,a,d,w35,w29] .lf) [6,j,b,a,d,w35,25977631] (.nd .lf [6,j,b,a,d,w35,w52] .lf)) [6,j,b,a,o,e,w35] (.nd (.nd .lf [6,j,b,a,o,w26,c] .lf) [6,j,b,a,o,w26,f] (.nd .lf [6,j,b,a,w39,e,w48,h] .lf)))

def t543 : BT := (.nd (.nd (.nd .lf [6,j,b,a,y,w26,c] .lf) [6,j,b,a,y,w26,f] (.nd .lf [6,j,b,a,y,c,w35] .lf)) [6,j,b,a,e,w33,w35] (.nd (.nd .lf [6,j,b,a,e,c,v] .lf) [6,j,b,a,e,w35,w29] (.nd .lf [6,j,b,a,e,w35,w44] .lf)))

def t544 : BT := .nd t542 [6,j,b,a,y,e,w35] t543

def t545 : BT := (.nd (.nd (.nd .lf [6,j,b,a,w26,c,w32] .lf) [6,j,b,a,w26,c,w44] (.nd .lf [6,j,b,a,w26,w34,f] .lf)) [6,j,b,a,w26,f,w28] (.nd (.nd .lf [6,j,b,a,w26,f,w44] .lf) [6,j,b,a,q,c,s] (.nd .lf [6,j,b,a,c,x,w35] .lf)))

def t546 : BT := (.nd (.nd (.nd .lf [6,j,b,a,c,w35,w32] .lf) [6,j,b,a,c,w35,w44] (.nd .lf [6,j,b,a,c,t,r] .lf)) [6,j,b,w27,d,c,w35] (.nd (.nd .lf [6,j,b,w41,d,e,w48,h] .lf) [6,j,b,d,y,e,w35] (.nd .lf [6,j,b,d,y,w26,c] .lf)))

def t547 : BT := .nd t545 [6,j,b,a,c,f,u] t546

def t548 : BT := .nd t544 [6,j,b,a,w26,c,x] t547

def t549 : BT := (.nd (.nd (.nd .lf [6,j,b,d,y,c,w35] .lf) [6,j,b,d,e,w,w35] (.nd .lf [6,j,b,d,e,c,v] .lf)) [6,j,b,d,e,w35,w29] (.nd (.nd .lf [6,j,b,d,e,w35,w40] .lf) [6,j,b,d,w26,c,z] (.nd .lf [6,j,b,d,w26,c,w32] .lf)))

def t550 : BT := (.nd (.nd (.nd .lf [6,j,b,d,w26,w34,f] .lf) [6,j,b,d,w26,f,w30] (.nd .lf [6,j,b,d,w26,f,w40] .lf)) [6,j,b,d,q,c,s] (.nd (.nd .lf [6,j,b,d,c,z,w35] .lf) [6,j,b,d,c,f,u] (.nd .lf [6,j,b,d,c,w35,w32] .lf)))

def t551 : BT := .nd t549 [6,j,b,d,w26,c,w40] t550

def t552 : BT := (.nd (.nd (.nd .lf [6,j,b,d,c,t,r] .lf) [6,j,w50,a,d,e,w48] (.nd .lf [6,j,w50,a,d,e,m] .lf)) [6,j,w50,a,d,e,w35] (.nd (.nd .lf [6,j,w50,a,d,e,n] .lf) [6,j,w50,a,d,c,w35] (.nd .lf [6,j,w50,a,d,w48,f] .lf)))

def t553 : BT := (.nd (.nd (.nd .lf [6,j,w50,a,e,m,f] .lf) [6,j,w50,w64,e,c,f] (.nd .lf [6,j,w50,w27,d,c,f] .lf)) [6,j,w51,a,d,e,w35] (.nd (.nd .lf [6,j,w51,a,d,w26,c] .lf) [6,j,w51,a,d,w26,f] (.nd .lf [6,j,w51,a,d,c,w35] .lf)))

def t554 : BT := .nd t552 [6,j,w50,a,e,c,n] t553

def t555 : BT := .nd t551 [6,j,b,d,c,w35,w40] t554

def t556 : BT := .nd t548 [6,j,b,d,y,w26,f] t555

def t557 : BT := (.nd (.nd (.nd (.nd .lf [6,j,g,a,o,w26,c] .lf) [6,j,g,a,o,w26,c,h] .lf) [6,j,g,a,o,w26,f] (.nd .lf [6,j,g,a,e,w48,w38] .lf)) [6,j,g,a,w48,f,w38] (.nd (.nd .lf [6,j,g,a,m,f,r] .lf) [6,j,g,w64,e,c,s] (.nd .lf [6,j,g,w27,d,c,s] .lf)))

def t558 : BT := (.nd (.nd (.nd .lf [6,j,a,d,o,w26,c] .lf) [6,j,a,d,o,w26,f] (.nd .lf [6,j,a,d,o,c,w35] .lf)) [6,j,a,d,e,w26,n] (.nd (.nd .lf [6,j,a,d,e,w48,k] .lf) [6,j,a,d,e,m,k] (.nd .lf [6,j,a,d,e,w35,n] .lf)))

def t559 : BT := .nd t557 [6,j,a,d,o,e,w35] t558

def t560 : BT := (.nd (.nd (.nd .lf [6,j,a,d,e,w35,k] .lf) [6,j,a,d,e,w35,w45] (.nd .lf [6,j,a,d,e,n,w73] .lf)) [6,j,a,d,e,n,k] (.nd (.nd .lf [6,j,a,d,e,n,w76] .lf) [6,j,a,d,w26,c,w45] (.nd .lf [6,j,a,d,w26,f,n] .lf)))

def t561 : BT := (.nd (.nd (.nd .lf [6,j,a,d,q,m,h] .lf) [6,j,a,d,c,w35,n] (.nd .lf [6,j,a,d,c,w35,w73] .lf)) [6,j,a,d,c,w35,k] (.nd (.nd .lf [6,j,a,d,c,w35,w45] .lf) [6,j,a,d,w48,f,k] (.nd .lf [6,j,a,o,e,w26,c] .lf)))

def t562 : BT := .nd t560 [6,j,a,d,w26,f,w45] t561

def t563 : BT := .nd t559 [6,j,a,d,e,w35,w73] t562

def t564 : BT := (.nd (.nd (.nd .lf [6,j,a,o,e,c,w76] .lf) [6,j,a,o,e,f,w35] (.nd .lf [6,j,a,o,e,f,w76] .lf)) [6,j,a,o,w26,c] (.nd (.nd .lf [6,j,a,o,w26,c,f] .lf) [6,j,a,o,w26,c,h] (.nd .lf [6,j,a,o,w26,f] .lf)))

def t565 : BT := (.nd (.nd (.nd .lf [6,j,a,w39,e,w48,h] .lf) [6,j,a,w39,w48,f,h] (.nd .lf [6,j,a,e,w26,c,n] .lf)) [6,j,a,e,c,w35,n] (.nd (.nd .lf [6,j,a,e,c,n,w73] .lf) [6,j,a,e,c,n,k] (.nd .lf [6,j,a,e,c,n,w76] .lf)))

def t566 : BT := .nd t564 [6,j,a,o,w26,f,h] t565

def t567 : BT := (.nd (.nd (.nd .lf [6,j,a,q,m,f,h] .lf) [6,j,w64,e,c,f,k] (.nd .lf [6,j,w64,e,c,t,h] .lf)) [6,j,w27,d,c,f,k] (.nd (.nd .lf [6,j,w27,d,c,t,h] .lf) [6,j,d,e,c,w35,n] (.nd .lf [6,l,1024,b,e,c,f] .lf)))

def t568 : BT := (.nd (.nd (.nd .lf [6,l,4096,b,a,d,c] .lf) [6,l,16384,b,a,d,c] (.nd .lf [6,l,b,g,a,d,c,r] .lf)) [6,l,b,g,a,e,c,w38] (.nd (.nd .lf [6,l,b,g,d,e,c,w42] .lf) [6,l,b,a,d,e,c] (.nd .lf [6,l,b,a,d,e,c,k] .lf)))

def t569 : BT := .nd t567 [6,l,2048,b,e,c,f] t568

def t570 : BT := .nd t566 [6,j,a,e,m,f,k] t569

def t571 : BT := .nd t563 [6,j,a,o,e,w26,f] t570

def t572 : BT := .nd t556 [6,j,g,a,d,m,r] t571

def t573 : BT := .nd t541 [6,j,b,a,d,w35,w84] t572

def t574 : BT := (.nd (.nd (.nd (.nd .lf [6,l,b,a,d,e,w49] .lf) [6,l,b,a,d,e,w58] .lf) [6,l,b,a,d,e,m] (.nd .lf [6,l,b,a,d,e,z] .lf)) [6,l,b,a,d,e,x] (.nd (.nd .lf [6,l,b,a,d,e,w34] .lf) [6,l,b,a,d,e,w54] (.nd .lf [6,l,b,a,d,e,f] .lf)))

def t575 : BT := (.nd (.nd (.nd .lf [6,l,b,a,d,e,w36] .lf) [6,l,b,a,d,e,w37] (.nd .lf [6,l,b,a,d,e,n] .lf)) [6,l,b,a,d,e,w30] (.nd (.nd .lf [6,l,b,a,d,e,w28] .lf) [6,l,b,a,d,e,w32] (.nd .lf [6,l,b,a,d,e,w43] .lf)))

def t576 : BT := .nd t574 [6,l,b,a,d,e,w35] t575

def t577 : BT := (.nd (.nd (.nd .lf [6,l,b,a,d,w26,f] .lf) [6,l,b,a,d,w25,c] (.nd .lf [6,l,b,a,d,w25,f] .lf)) [6,l,b,a,d,w31,c] (.nd (.nd .lf [6,l,b,a,d,w31,f] .lf) [6,l,b,a,d,q,c] (.nd .lf [6,l,b,a,d,q,c,h] .lf)))

def t578 : BT := (.nd (.nd (.nd .lf [6,l,b,a,d,w,f] .lf) [6,l,b,a,d,w33,c] (.nd .lf [6,l,b,a,d,w33,f] .lf)) [6,l,b,a,d,c,w34] (.nd (.nd .lf [6,l,b,a,d,c,w54] .lf) [6,l,b,a,d,c,f] (.nd .lf [6,l,b,a,d,c,w35] .lf)))

def t579 : BT := .nd t577 [6,l,b,a,d,w,c] t578

def t580 : BT := .nd t576 [6,l,b,a,d,w26,c] t579

def t581 : BT := (.nd (.nd (.nd .lf [6,l,b,a,d,c,w37] .lf) [6,l,b,a,d,c,t] (.nd .lf [6,l,b,a,d,c,w30] .lf)) [6,l,b,a,d,c,w28] (.nd (.nd .lf [6,l,b,a,d,c,w29] .lf) [6,l,b,a,d,c,w52] (.nd .lf [6,l,b,a,d,c,r] .lf)))

def t582 : BT := (.nd (.nd (.nd .lf [6,l,b,a,d,w48,f] .lf) [6,l,b,a,d,w49,f] (.nd .lf [6,l,b,a,d,w58,f] .lf)) [6,l,b,a,d,z,f] (.nd (.nd .lf [6,l,b,a,d,x,f] .lf) [6,l,b,a,d,f,w32] (.nd .lf [6,l,b,a,d,f,w43] .lf)))

def t583 : BT := .nd t581 [6,l,b,a,d,c,s] t582

def t584 : BT := (.nd (.nd (.nd .lf [6,l,b,a,d,f,w52] .lf) [6,l,b,a,o,e,c] (.nd .lf [6,l,b,a,o,e,f] .lf)) [6,l,b,a,w39,e,c] (.nd (.nd .lf [6,l,b,a,w39,e,c,h] .lf) [6,l,b,a,w39,c,f] (.nd .lf [6,l,b,a,y,e,c] .lf)))

def t585 : BT := (.nd (.nd (.nd .lf [6,l,b,a,y,c,f] .lf) [6,l,b,a,e,w33,c] (.nd .lf [6,l,b,a,e,w33,f] .lf)) [6,l,b,a,e,c,x] (.nd (.nd .lf [6,l,b,a,e,c,w54] .lf) [6,l,b,a,e,c,f] (.nd .lf [6,l,b,a,e,c,n] .lf)))

def t586 : BT := .nd t584 [6,l,b,a,y,e,f] t585

def t587 : BT := .nd t583 [6,l,b,a,d,f,w29] t586

def t588 : BT := .nd t580 [6,l,b,a,d,c,w36] t587

def t589 : BT := (.nd (.nd (.nd (.nd .lf [6,l,b,a,e,c,w30] .lf) [6,l,b,a,e,c,w32] .lf) [6,l,b,a,e,c,w29] (.nd .lf [6,l,b,a,e,c,w44] .lf)) [6,l,b,a,e,c,w38] (.nd (.nd .lf [6,l,b,a,e,c,s] .lf) [6,l,b,a,e,m,f] (.nd .lf [6,l,b,a,e,z,f] .lf)))

def t590 : BT := (.nd (.nd (.nd .lf [6,l,b,a,e,f,w28] .lf) [6,l,b,a,e,f,w43] (.nd .lf [6,l,b,a,e,f,w29] .lf)) [6,l,b,a,e,f,w44] (.nd (.nd .lf [6,l,b,a,q,c,f] .lf) [6,l,b,a,w,c,f] (.nd .lf [6,l,b,a,c,x,f] .lf)))

def t591 : BT := .nd t589 [6,l,b,a,e,w34,f] t590

def t592 : BT := (.nd (.nd (.nd .lf [6,l,b,a,c,f,w28] .lf) [6,l,b,a,c,f,w32] (.nd .lf [6,l,b,a,c,f,w52] .lf)) [6,l,b,a,c,f,w44] (.nd (.nd .lf [6,l,b,a,c,f,w38] .lf) [6,l,b,a,c,f,r] (.nd .lf [6,l,b,w64,e,c,f] .lf)))

def t593 : BT := (.nd (.nd (.nd .lf [6,l,b,1083391,e,c,f] .lf) [6,l,b,w27,d,c,f] (.nd .lf [6,l,b,w41,d,e,c] .lf)) [6,l,b,w41,d,e,c,h] (.nd (.nd .lf [6,l,b,w41,d,c,f] .lf) [6,l,b,w41,e,c,f] (.nd .lf [6,l,b,d,y,e,c] .lf)))

def t594 : BT := .nd t592 [6,l,b,w63,e,c,f] t593

def t595 : BT := .nd t591 [6,l,b,a,c,w34,f] t594

def t596 : BT := (.nd (.nd (.nd .lf [6,l,b,d,y,c,f] .lf) [6,l,b,d,e,w,c] (.nd .lf [6,l,b,d,e,w,f] .lf)) [6,l,b,d,e,c,z] (.nd (.nd .lf [6,l,b,d,e,c,w54] .lf) [6,l,b,d,e,c,f] (.nd .lf [6,l,b,d,e,c,t] .lf)))

def t597 : BT := (.nd (.nd (.nd .lf [6,l,b,d,e,c,w32] .lf) [6,l,b,d,e,c,w29] (.nd .lf [6,l,b,d,e,c,w40] .lf)) [6,l,b,d,e,c,w42] (.nd (.nd .lf [6,l,b,d,e,c,s] .lf) [6,l,b,d,e,x,f] (.nd .lf [6,l,b,d,e,w34,f] .lf)))

def t598 : BT := .nd t596 [6,l,b,d,e,c,w28] t597

def t599 : BT := (.nd (.nd (.nd .lf [6,l,b,d,e,f,w43] .lf) [6,l,b,d,e,f,w29] (.nd .lf [6,l,b,d,e,f,w40] .lf)) [6,l,b,d,4357252,c,f] (.nd (.nd .lf [6,l,b,d,q,c,f] .lf) [6,l,b,d,w33,c,f] (.nd .lf [6,l,b,d,c,z,f] .lf)))

def t600 : BT := (.nd (.nd (.nd .lf [6,l,b,d,c,f,w30] .lf) [6,l,b,d,c,f,w32] (.nd .lf [6,l,b,d,c,f,w52] .lf)) [6,l,b,d,c,f,w40] (.nd (.nd .lf [6,l,b,d,c,f,w42] .lf) [6,l,b,d,c,f,r] (.nd .lf [6,l,b,w86,e,c,f] .lf)))

def t601 : BT := .nd t599 [6,l,b,d,c,w34,f] t600

def t602 : BT := .nd t598 [6,l,b,d,e,f,w30] t601

def t603 : BT := .nd t595 [6,l,b,d,y,e,f] t602

def t604 : BT := .nd t588 [6,l,b,a,e,c,t] t603

def t605 : BT := (.nd (.nd (.nd (.nd .lf [6,l,b,2165759,e,c,f] .lf) [6,l,b,w39,e,c,f] .lf) [6,l,b,e,w,c,f] (.nd .lf [6,l,b,e,w33,c,f] .lf)) [6,l,b,e,c,z,f] (.nd (.nd .lf [6,l,b,e,c,x,f] .lf) [6,l,b,e,c,f,w30] (.nd .lf [6,l,b,e,c,f,w28] .lf)))

def t606 : BT := (.nd (.nd (.nd .lf [6,l,b,e,c,f,w40] .lf) [6,l,b,e,c,f,w42] (.nd .lf [6,l,b,e,c,f,w38] .lf)) [6,l,w50,a,d,e,c] (.nd (.nd .lf [6,l,w50,a,d,e,f] .lf) [6,l,w50,a,d,c,f] (.nd .lf [6,l,w50,a,e,c,f] .lf)))

def t607 : BT := .nd t605 [6,l,b,e,c,f,w44] t606

def t608 : BT := (.nd (.nd (.nd .lf [6,l,w51,a,d,e,c] .lf) [6,l,w51,a,d,e,f] (.nd .lf [6,l,w51,a,d,c,f] .lf)) [6,l,w51,a,e,c,f] (.nd (.nd .lf [6,l,w51,d,e,c,f] .lf) [6,l,w65,a,d,e,c] (.nd .lf [6,l,w65,a,d,e,f] .lf)))

def t609 : BT := (.nd (.nd (.nd .lf [6,l,w65,a,e,c,f] .lf) [6,l,w65,d,e,c,f] (.nd .lf [6,l,g,a,d,e,m,h] .lf)) [6,l,g,a,d,e,n] (.nd (.nd .lf [6,l,g,a,d,c,s] .lf) [6,l,g,a,o,e,c] (.nd .lf [6,l,g,a,o,e,c,h] .lf)))

def t610 : BT := .nd t608 [6,l,w65,a,d,c,f] t609

def t611 : BT := .nd t607 [6,l,w50,d,e,c,f] t610

def t612 : BT := (.nd (.nd (.nd .lf [6,l,g,a,e,c,n] .lf) [6,l,g,a,e,c,w38] (.nd .lf [6,l,g,a,e,c,s] .lf)) [6,l,g,a,c,f,w38] (.nd (.nd .lf [6,l,g,d,e,c,s] .lf) [6,l,g,e,c,f,w38] (.nd .lf [6,l,a,d,o,e,c] .lf)))

def t613 : BT := (.nd (.nd (.nd .lf [6,l,a,d,o,c,f] .lf) [6,l,a,d,e,c,n] (.nd .lf [6,l,a,d,e,c,k] .lf)) [6,l,a,d,e,c,w45] (.nd (.nd .lf [6,l,a,d,e,f,n] .lf) [6,l,a,d,e,f,k] (.nd .lf [6,l,a,d,e,f,w45] .lf)))

def t614 : BT := .nd t612 [6,l,a,d,o,e,f] t613

def t615 : BT := (.nd (.nd (.nd .lf [6,l,a,d,e,n,h] .lf) [6,l,a,d,c,f,n] (.nd .lf [6,l,a,d,c,f,k] .lf)) [6,l,a,d,c,f,w45] (.nd (.nd .lf [6,l,a,d,c,t,h] .lf) [6,l,a,o,e,c] (.nd .lf [6,l,a,o,e,c,f] .lf)))

def t616 : BT := (.nd (.nd (.nd .lf [6,l,a,o,e,f] .lf) [6,l,a,o,e,f,h] (.nd .lf [6,l,a,w39,e,c,h] .lf)) [6,l,a,w39,c,f,h] (.nd (.nd .lf [6,l,a,e,c,f,n] .lf) [6,l,a,e,c,f,k] (.nd .lf [6,l,a,e,c,f,w45] .lf)))

def t617 : BT := .nd t615 [6,l,a,o,e,c,h] t616

def t618 : BT := .nd t614 [6,l,a,d,e,n] t617

def t619 : BT := .nd t611 [6,l,g,a,o,e,f] t618

def t620 : BT := (.nd (.nd (.nd (.nd .lf [6,l,a,e,c,n,h] .lf) [6,l,a,e,c,t,h] .lf) [6,l,d,o,e,c,f] (.nd .lf [6,l,d,e,c,f,n] .lf)) [6,l,d,e,c,f,k] (.nd (.nd .lf [6,l,d,e,c,f,w45] .lf) [6,l,d,e,c,t,h] (.nd .lf [6,l,w39,e,c,f,h] .lf)))

def t621 : BT := (.nd (.nd (.nd .lf [6,1024,b,g,c,f,r] .lf) [6,1024,b,e,c,f,k] (.nd .lf [6,1024,b,e,c,t,h] .lf)) [6,1024,b,q,c,f,h] (.nd (.nd .lf [6,1024,g,e,c,n,h] .lf) [6,1024,g,e,m,f,h] (.nd .lf [6,2048,b,g,e,c,s] .lf)))

def t622 : BT := .nd t620 [6,1024,b,g,e,c,s] t621

def t623 : BT := (.nd (.nd (.nd .lf [6,2048,b,e,c,f,k] .lf) [6,2048,b,e,c,t,h] (.nd .lf [6,2048,b,q,c,f,h] .lf)) [6,4096,b,a,d,c,k] (.nd (.nd .lf [6,4096,g,a,d,m,h] .lf) [6,6144,g,a,d,c,h] (.nd .lf [6,6144,g,e,c,f,h] .lf)))

def t624 : BT := (.nd (.nd (.nd .lf [6,16384,b,a,d,c,k] .lf) [6,16384,g,w27,d,c,h] (.nd .lf [6,30720,g,e,c,f,h] .lf)) [6,b,w50,a,d,e,w36] (.nd (.nd .lf [6,b,w50,a,d,w25,c] .lf) [6,b,w50,a,d,w25,f] (.nd .lf [6,b,w50,a,d,c,w36] .lf)))

def t625 : BT := .nd t623 [6,15360,g,a,d,c,h] t624

def t626 : BT := .nd t622 [6,2048,b,g,c,f,r] t625

def t627 : BT := (.nd (.nd (.nd .lf [6,b,w51,a,d,w26,c] .lf) [6,b,w51,a,d,w26,f] (.nd .lf [6,b,w51,a,d,c,w35] .lf)) [6,b,w65,a,d,e,c] (.nd (.nd .lf [6,b,w65,a,d,e,f] .lf) [6,b,w65,a,d,c,f] (.nd .lf [6,b,w65,a,e,c,f] .lf)))

def t628 : BT := (.nd (.nd (.nd .lf [6,b,507375,g,a,d,c] .lf) [6,b,507375,g,a,e,c] (.nd .lf [6,b,507375,g,d,e,c] .lf)) [6,b,913275,g,a,d,c] (.nd (.nd .lf [6,b,913275,g,a,c,f] .lf) [6,b,913275,g,d,c,f] (.nd .lf [6,b,g,a,d,e,w58,h] .lf)))

def t629 : BT := .nd t627 [6,b,w65,d,e,c,f] t628

def t630 : BT := (.nd (.nd (.nd .lf [6,b,g,a,d,w26,w49,h] .lf) [6,b,g,a,d,w26,w36] (.nd .lf [6,b,g,a,d,w25,w48,h] .lf)) [6,b,g,a,d,w25,w35] (.nd (.nd .lf [6,b,g,a,d,w31,c] .lf) [6,b,g,a,d,w31,c,h] (.nd .lf [6,b,g,a,d,w31,f] .lf)))

def t631 : BT := (.nd (.nd (.nd .lf [6,b,g,a,d,c,32509952] .lf) [6,b,g,a,d,c,32522240] (.nd .lf [6,b,g,a,d,c,r] .lf)) [6,b,g,a,d,c,s] (.nd (.nd .lf [6,b,g,a,d,c,u] .lf) [6,b,g,a,d,c,v] (.nd .lf [6,b,g,a,d,8675592,h] .lf)))

def t632 : BT := .nd t630 [6,b,g,a,d,c,w37] t631

def t633 : BT := .nd t629 [6,b,g,a,d,e,w37] t632

def t634 : BT := .nd t626 [6,b,w51,a,d,e,w35] t633

def t635 : BT := .nd t619 [6,l,a,e,c,n] t634

def t636 : BT := .nd t604 [6,l,b,w87,e,c,f] t635

def t637 : BT := .nd t573 [6,l,b,a,d,e,w48] t636

def t638 : BT := (.nd (.nd (.nd (.nd .lf [6,b,g,a,d,z,r] .lf) [6,b,g,a,d,z,s] .lf) [6,b,g,a,d,x,r] (.nd .lf [6,b,g,a,d,x,s] .lf)) [6,b,g,a,d,w32,r] (.nd (.nd .lf [6,b,g,a,d,w32,s] .lf) [6,b,g,a,d,w43,r] (.nd .lf [6,b,g,a,d,w43,s] .lf)))

def t639 : BT := (.nd (.nd (.nd .lf [6,b,g,a,o,c,r] .lf) [6,b,g,a,w39,c,r] (.nd .lf [6,b,g,a,w39,c,s] .lf)) [6,b,g,a,y,c,r] (.nd (.nd .lf [6,b,g,a,y,c,s] .lf) [6,b,g,a,e,c,s] (.nd .lf [6,b,g,a,e,c,w61] .lf)))

def t640 : BT := .nd t638 [6,b,g,a,2181186,c,h] t639

def t641 : BT := (.nd (.nd (.nd .lf [6,b,g,a,e,c,v] .lf) [6,b,g,a,e,m,s] (.nd .lf [6,b,g,a,e,z,s] .lf)) [6,b,g,a,e,w34,s] (.nd (.nd .lf [6,b,g,a,e,w28,s] .lf) [6,b,g,a,e,w43,s] (.nd .lf [6,b,g,a,q,c,s] .lf)))

def t642 : BT := (.nd (.nd (.nd .lf [6,b,g,a,w33,c,r] .lf) [6,b,g,a,w33,x,h] (.nd .lf [6,b,g,a,w33,w34,h] .lf)) [6,b,g,a,w33,f,r] (.nd (.nd .lf [6,b,g,a,w33,w28,h] .lf) [6,b,g,a,w33,w32,h] (.nd .lf [6,b,g,a,c,x,r] .lf)))

def t643 : BT := .nd t641 [6,b,g,a,w,c,s] t642

def t644 : BT := .nd t640 [6,b,g,a,e,c,w56] t643

def t645 : BT := (.nd (.nd (.nd .lf [6,b,g,a,c,w34,s] .lf) [6,b,g,a,c,w54,r] (.nd .lf [6,b,g,a,c,f,r] .lf)) [6,b,g,a,c,f,w56] (.nd (.nd .lf [6,b,g,a,c,f,u] .lf) [6,b,g,a,c,n,r] (.nd .lf [6,b,g,a,c,t,r] .lf)))

def t646 : BT := (.nd (.nd (.nd .lf [6,b,g,a,c,w28,s] .lf) [6,b,g,a,c,w32,r] (.nd .lf [6,b,g,a,c,w32,s] .lf)) [6,b,g,a,c,w29,r] (.nd (.nd .lf [6,b,g,a,c,w52,s] .lf) [6,b,g,a,c,w44,r] (.nd .lf [6,b,g,a,c,w44,s] .lf)))

def t647 : BT := .nd t645 [6,b,g,a,c,w30,r] t646

def t648 : BT := (.nd (.nd (.nd .lf [6,b,g,a,c,w38,s] .lf) [6,b,g,a,c,r,w89] (.nd .lf [6,b,g,a,c,r,s] .lf)) [6,b,g,a,c,r,w56] (.nd (.nd .lf [6,b,g,a,c,s,w80] .lf) [6,b,g,a,c,s,w56] (.nd .lf [6,b,g,a,m,f,r] .lf)))

def t649 : BT := (.nd (.nd (.nd .lf [6,b,g,a,x,w34,h] .lf) [6,b,g,a,x,w28,h] (.nd .lf [6,b,g,a,x,w29,h] .lf)) [6,b,g,a,w34,w32,h] (.nd (.nd .lf [6,b,g,a,w34,w29,h] .lf) [6,b,g,a,f,w43,r] (.nd .lf [6,b,g,a,f,w29,r] .lf)))

def t650 : BT := .nd t648 [6,b,g,a,z,f,r] t649

def t651 : BT := .nd t647 [6,b,g,a,c,w38,r] t650

def t652 : BT := .nd t644 [6,b,g,a,c,x,s] t651

def t653 : BT := (.nd (.nd (.nd (.nd .lf [6,b,g,a,w28,w29,h] .lf) [6,b,g,a,w32,w29,h] .lf) [6,b,g,w64,e,c,s] (.nd .lf [6,b,g,w64,c,f,r] .lf)) [6,b,g,w63,e,c,s] (.nd (.nd .lf [6,b,g,w63,c,f,r] .lf) [6,b,g,w98,d,c,h] (.nd .lf [6,b,g,w27,d,c,s] .lf)))

def t654 : BT := (.nd (.nd (.nd .lf [6,b,g,w41,d,c,s] .lf) [6,b,g,w41,e,c,s] (.nd .lf [6,b,g,w41,c,f,r] .lf)) [6,b,g,d,y,c,r] (.nd (.nd .lf [6,b,g,d,y,c,s] .lf) [6,b,g,d,e,c,s] (.nd .lf [6,b,g,d,e,c,w56] .lf)))

def t655 : BT := .nd t653 [6,b,g,w41,d,c,r] t654

def t656 : BT := (.nd (.nd (.nd .lf [6,b,g,d,e,x,s] .lf) [6,b,g,d,e,w34,s] (.nd .lf [6,b,g,d,e,w30,s] .lf)) [6,b,g,d,e,w43,s] (.nd (.nd .lf [6,b,g,d,4357252,c,s] .lf) [6,b,g,d,q,c,s] (.nd .lf [6,b,g,d,w,c,r] .lf)))

def t657 : BT := (.nd (.nd (.nd .lf [6,b,g,d,w,w34,h] .lf) [6,b,g,d,w,f,r] (.nd .lf [6,b,g,d,w,w30,h] .lf)) [6,b,g,d,w,w32,h] (.nd (.nd .lf [6,b,g,d,w33,c,s] .lf) [6,b,g,d,c,z,r] (.nd .lf [6,b,g,d,c,z,s] .lf)))

def t658 : BT := .nd t656 [6,b,g,d,w,z,h] t657

def t659 : BT := .nd t655 [6,b,g,d,e,c,v] t658

def t660 : BT := (.nd (.nd (.nd .lf [6,b,g,d,c,w54,r] .lf) [6,b,g,d,c,f,r] (.nd .lf [6,b,g,d,c,f,32668804] .lf)) [6,b,g,d,c,f,w56] (.nd (.nd .lf [6,b,g,d,c,f,u] .lf) [6,b,g,d,c,t,r] (.nd .lf [6,b,g,d,c,w30,s] .lf)))

def t661 : BT := (.nd (.nd (.nd .lf [6,b,g,d,c,w32,r] .lf) [6,b,g,d,c,w32,s] (.nd .lf [6,b,g,d,c,w29,r] .lf)) [6,b,g,d,c,w52,s] (.nd (.nd .lf [6,b,g,d,c,w40,r] .lf) [6,b,g,d,c,w40,s] (.nd .lf [6,b,g,d,c,w42,r] .lf)))

def t662 : BT := .nd t660 [6,b,g,d,c,w28,r] t661

def t663 : BT := (.nd (.nd (.nd .lf [6,b,g,d,c,r,w79] .lf) [6,b,g,d,c,r,s] (.nd .lf [6,b,g,d,c,r,w56] .lf)) [6,b,g,d,c,s,w100] (.nd (.nd .lf [6,b,g,d,c,s,w56] .lf) [6,b,g,d,z,w34,h] (.nd .lf [6,b,g,d,z,w30,h] .lf)))

def t664 : BT := (.nd (.nd (.nd .lf [6,b,g,d,x,f,r] .lf) [6,b,g,d,w34,w32,h] (.nd .lf [6,b,g,d,w34,w29,h] .lf)) [6,b,g,d,f,w43,r] (.nd (.nd .lf [6,b,g,d,f,w29,r] .lf) [6,b,g,d,w30,w32,h] (.nd .lf [6,b,g,d,w30,w29,h] .lf)))

def t665 : BT := .nd t663 [6,b,g,d,z,w29,h] t664

def t666 : BT := .nd t662 [6,b,g,d,c,w42,s] t665

def t667 : BT := .nd t659 [6,b,g,d,c,w34,s] t666

def t668 : BT := .nd t652 [6,b,g,a,w28,w32,h] t667

def t669 : BT := (.nd (.nd (.nd (.nd .lf [6,b,g,w86,e,c,s] .lf) [6,b,g,w86,c,f,r] .lf) [6,b,g,w87,e,c,s] (.nd .lf [6,b,g,w87,c,f,r] .lf)) [6,b,g,w39,e,c,s] (.nd (.nd .lf [6,b,g,w39,c,f,r] .lf) [6,b,g,y,e,z,h] (.nd .lf [6,b,g,y,e,x,h] .lf)))

def t670 : BT := (.nd (.nd (.nd .lf [6,b,g,y,e,w28,h] .lf) [6,b,g,y,w,c,h] (.nd .lf [6,b,g,y,w,f,h] .lf)) [6,b,g,y,w33,c,h] (.nd (.nd .lf [6,b,g,y,w33,f,h] .lf) [6,b,g,y,c,w30,h] (.nd .lf [6,b,g,y,c,w28,h] .lf)))

def t671 : BT := .nd t669 [6,b,g,y,e,w30,h] t670

def t672 : BT := (.nd (.nd (.nd .lf [6,b,g,y,x,f,h] .lf) [6,b,g,e,w,c,s] (.nd .lf [6,b,g,e,w33,c,s] .lf)) [6,b,g,e,c,z,s] (.nd (.nd .lf [6,b,g,e,c,x,s] .lf) [6,b,g,e,c,f,32506880] (.nd .lf [6,b,g,e,c,f,32507904] .lf)))

def t673 : BT := (.nd (.nd (.nd .lf [6,b,g,e,c,w30,s] .lf) [6,b,g,e,c,w28,s] (.nd .lf [6,b,g,e,c,w44,s] .lf)) [6,b,g,e,c,w40,s] (.nd (.nd .lf [6,b,g,e,c,w42,w38] .lf) [6,b,g,e,c,w42,s] (.nd .lf [6,b,g,e,c,w38,s] .lf)))

def t674 : BT := .nd t672 [6,b,g,e,c,17320464,h] t673

def t675 : BT := .nd t671 [6,b,g,y,z,f,h] t674

def t676 : BT := (.nd (.nd (.nd .lf [6,b,g,e,c,s,w80] .lf) [6,b,g,e,w83,f,h] (.nd .lf [6,b,g,e,z,x,h] .lf)) [6,b,g,e,z,w30,h] (.nd (.nd .lf [6,b,g,e,z,w29,h] .lf) [6,b,g,e,x,w28,h] (.nd .lf [6,b,g,e,x,w29,h] .lf)))

def t677 : BT := (.nd (.nd (.nd .lf [6,b,g,e,w30,w29,h] .lf) [6,b,g,e,w28,w29,h] (.nd .lf [6,b,g,w81,c,f,h] .lf)) [6,b,g,w,w33,c,h] (.nd (.nd .lf [6,b,g,w,w33,f,h] .lf) [6,b,g,w,c,f,r] (.nd .lf [6,b,g,w,c,w30,h] .lf)))

def t678 : BT := .nd t676 [6,b,g,e,w30,w28,h] t677

def t679 : BT := (.nd (.nd (.nd .lf [6,b,g,w,z,f,h] .lf) [6,b,g,w,w34,f,h] (.nd .lf [6,b,g,w33,c,f,r] .lf)) [6,b,g,w33,c,w28,h] (.nd (.nd .lf [6,b,g,w33,c,w32,h] .lf) [6,b,g,w33,x,f,h] (.nd .lf [6,b,g,w33,w34,f,h] .lf)))

def t680 : BT := (.nd (.nd (.nd .lf [6,b,g,c,x,f,r] .lf) [6,b,g,c,f,w30,r] (.nd .lf [6,b,g,c,f,w28,r] .lf)) [6,b,g,c,f,w44,r] (.nd (.nd .lf [6,b,g,c,f,w40,r] .lf) [6,b,g,c,f,w42,w38] (.nd .lf [6,b,g,c,f,w42,r] .lf)))

def t681 : BT := .nd t679 [6,b,g,c,z,f,r] t680

def t682 : BT := .nd t678 [6,b,g,w,c,w32,h] t681

def t683 : BT := .nd t675 [6,b,g,e,c,s,w100] t682

def t684 : BT := (.nd (.nd (.nd (.nd .lf [6,b,g,c,f,r,w79] .lf) [6,b,g,c,f,r,w89] .lf) [6,b,g,c,w30,w28,h] (.nd .lf [6,b,g,c,w30,w32,h] .lf)) [6,b,g,c,w28,w32,h] (.nd (.nd .lf [6,b,g,z,x,f,h] .lf) [6,b,g,z,w34,f,h] (.nd .lf [6,b,g,x,w34,f,h] .lf)))

def t685 : BT := (.nd (.nd (.nd .lf [6,b,1017856,e,c,f,h] .lf) [6,b,1019904,a,d,c,h] (.nd .lf [6,b,1032192,a,d,c,h] .lf)) [6,b,w46,a,d,c,r] (.nd (.nd .lf [6,b,w46,a,d,c,s] .lf) [6,b,w46,a,e,c,s] (.nd .lf [6,b,w46,a,c,f,r] .lf)))

def t686 : BT := .nd t684 [6,b,1016832,e,c,f,h] t685

def t687 : BT := (.nd (.nd (.nd .lf [6,b,w46,d,c,f,r] .lf) [6,b,w69,a,d,q,c] (.nd .lf [6,b,w69,a,d,c,t] .lf)) [6,b,w69,a,e,c,t] (.nd (.nd .lf [6,b,w69,a,q,c,f] .lf) [6,b,w69,d,e,c,t] (.nd .lf [6,b,w69,d,q,c,f] .lf)))

def t688 : BT := (.nd (.nd (.nd .lf [6,b,a,d,e,w25,w35] .lf) [6,b,a,d,e,w31,c] (.nd .lf [6,b,a,d,e,w31,f] .lf)) [6,b,a,d,e,w82,k] (.nd (.nd .lf [6,b,a,d,e,c,w37] .lf) [6,b,a,d,e,c,k] (.nd .lf [6,b,a,d,e,c,u] .lf)))

def t689 : BT := .nd t687 [6,b,a,d,e,w26,w36] t688

def t690 : BT := .nd t686 [6,b,w46,d,e,c,s] t689

def t691 : BT := (.nd (.nd (.nd .lf [6,b,a,d,e,c,w66] .lf) [6,b,a,d,e,w48,k] (.nd .lf [6,b,a,d,e,w49,k] .lf)) [6,b,a,d,e,m,k] (.nd (.nd .lf [6,b,a,d,e,z,k] .lf) [6,b,a,d,e,x,k] (.nd .lf [6,b,a,d,e,w34,k] .lf)))

def t692 : BT := (.nd (.nd (.nd .lf [6,b,a,d,e,17301504,k] .lf) [6,b,a,d,e,f,w37] (.nd .lf [6,b,a,d,e,f,k] .lf)) [6,b,a,d,e,f,u] (.nd (.nd .lf [6,b,a,d,e,f,v] .lf) [6,b,a,d,e,f,w66] (.nd .lf [6,b,a,d,e,w35,w36] .lf)))

def t693 : BT := .nd t691 [6,b,a,d,e,w54,k] t692

def t694 : BT := (.nd (.nd (.nd .lf [6,b,a,d,e,w35,k] .lf) [6,b,a,d,e,w35,w75] (.nd .lf [6,b,a,d,e,w36,w37] .lf)) [6,b,a,d,e,w36,k] (.nd (.nd .lf [6,b,a,d,e,w36,w76] .lf) [6,b,a,d,e,w37] (.nd .lf [6,b,a,d,e,w37,h] .lf)))

def t695 : BT := (.nd (.nd (.nd .lf [6,b,a,d,e,t,s] .lf) [6,b,a,d,e,w30,k] (.nd .lf [6,b,a,d,e,w28,k] .lf)) [6,b,a,d,e,w32,k] (.nd (.nd .lf [6,b,a,d,e,w43,k] .lf) [6,b,a,d,w26,w25,c] (.nd .lf [6,b,a,d,w26,w25,f] .lf)))

def t696 : BT := .nd t694 [6,b,a,d,e,n,k] t695

def t697 : BT := .nd t693 [6,b,a,d,e,w35,w37] t696

def t698 : BT := .nd t690 [6,b,a,d,e,c,v] t697

def t699 : BT := .nd t683 [6,b,g,c,f,w38,r] t698

def t700 : BT := .nd t668 [6,b,g,d,w32,w29,h] t699

def t701 : BT := (.nd (.nd (.nd (.nd .lf [6,b,a,d,w26,w31,f] .lf) [6,b,a,d,w26,c,w36] .lf) [6,b,a,d,w26,c,k] (.nd .lf [6,b,a,d,w26,c,w75] .lf)) [6,b,a,d,w26,f,w36] (.nd (.nd .lf [6,b,a,d,w26,f,k] .lf) [6,b,a,d,w26,f,w75] (.nd .lf [6,b,a,d,w26,w36] .lf)))

def t702 : BT := (.nd (.nd (.nd .lf [6,b,a,d,w25,w31,c] .lf) [6,b,a,d,w25,w31,f] (.nd .lf [6,b,a,d,w25,c,w35] .lf)) [6,b,a,d,w25,c,k] (.nd (.nd .lf [6,b,a,d,w25,c,w76] .lf) [6,b,a,d,w25,f,w35] (.nd .lf [6,b,a,d,w25,f,k] .lf)))

def t703 : BT := .nd t701 [6,b,a,d,w26,w36,h] t702

def t704 : BT := (.nd (.nd (.nd .lf [6,b,a,d,w25,w35] .lf) [6,b,a,d,w25,w35,h] (.nd .lf [6,b,a,d,w31,c] .lf)) [6,b,a,d,w31,c,f] (.nd (.nd .lf [6,b,a,d,w31,c,h] .lf) [6,b,a,d,w31,f] (.nd .lf [6,b,a,d,w31,f,h] .lf)))

def t705 : BT := (.nd (.nd (.nd .lf [6,b,a,d,q,c,w47] .lf) [6,b,a,d,q,c,r] (.nd .lf [6,b,a,d,q,c,s] .lf)) [6,b,a,d,q,c,k] (.nd (.nd .lf [6,b,a,d,q,c,u] .lf) [6,b,a,d,q,m,h] (.nd .lf [6,b,a,d,q,z,h] .lf)))

def t706 : BT := .nd t704 [6,b,a,d,q,c,h] t705

def t707 : BT := .nd t703 [6,b,a,d,w25,f,w76] t706

def t708 : BT := (.nd (.nd (.nd .lf [6,b,a,d,q,f,r] .lf) [6,b,a,d,q,w32,h] (.nd .lf [6,b,a,d,q,w43,h] .lf)) [6,b,a,d,w,c,k] (.nd (.nd .lf [6,b,a,d,w,f,k] .lf) [6,b,a,d,w33,c,k] (.nd .lf [6,b,a,d,w33,f,k] .lf)))

def t709 : BT := (.nd (.nd (.nd .lf [6,b,a,d,c,15744495,h] .lf) [6,b,a,d,c,w54,k] (.nd .lf [6,b,a,d,c,f,w37] .lf)) [6,b,a,d,c,f,k] (.nd (.nd .lf [6,b,a,d,c,f,u] .lf) [6,b,a,d,c,f,v] (.nd .lf [6,b,a,d,c,f,w66] .lf)))

def t710 : BT := .nd t708 [6,b,a,d,c,w34,k] t709

def t711 : BT := (.nd (.nd (.nd .lf [6,b,a,d,c,w35,w37] .lf) [6,b,a,d,c,w35,k] (.nd .lf [6,b,a,d,c,w35,w75] .lf)) [6,b,a,d,c,w36,w37] (.nd (.nd .lf [6,b,a,d,c,w36,k] .lf) [6,b,a,d,c,w36,w76] (.nd .lf [6,b,a,d,c,w37] .lf)))

def t712 : BT := (.nd (.nd (.nd .lf [6,b,a,d,c,t,h] .lf) [6,b,a,d,c,t,w47] (.nd .lf [6,b,a,d,c,t,r] .lf)) [6,b,a,d,c,t,s] (.nd (.nd .lf [6,b,a,d,c,t,k] .lf) [6,b,a,d,c,t,v] (.nd .lf [6,b,a,d,c,w30,k] .lf)))

def t713 : BT := .nd t711 [6,b,a,d,c,w37,h] t712

def t714 : BT := .nd t710 [6,b,a,d,c,w35,w36] t713

def t715 : BT := .nd t707 [6,b,a,d,q,x,h] t714

def t716 : BT := (.nd (.nd (.nd (.nd .lf [6,b,a,d,c,w29,k] .lf) [6,b,a,d,c,28340091,h] .lf) [6,b,a,d,c,w52,k] (.nd .lf [6,b,a,d,c,h,u] .lf)) [6,b,a,d,c,h,v] (.nd (.nd .lf [6,b,a,d,c,w70,r] .lf) [6,b,a,d,c,w70,s] (.nd .lf [6,b,a,d,c,r,k] .lf)))

def t717 : BT := (.nd (.nd (.nd .lf [6,b,a,d,c,s,k] .lf) [6,b,a,d,c,s,v] (.nd .lf [6,b,a,d,c,k,u] .lf)) [6,b,a,d,c,k,v] (.nd (.nd .lf [6,b,a,d,c,u] .lf) [6,b,a,d,c,v] (.nd .lf [6,b,a,d,w48,f,k] .lf)))

def t718 : BT := .nd t716 [6,b,a,d,c,r,u] t717

def t719 : BT := (.nd (.nd (.nd .lf [6,b,a,d,z,f,k] .lf) [6,b,a,d,z,t,h] (.nd .lf [6,b,a,d,x,f,k] .lf)) [6,b,a,d,x,t,h] (.nd (.nd .lf [6,b,a,d,f,w32,k] .lf) [6,b,a,d,f,w43,k] (.nd .lf [6,b,a,d,f,w29,k] .lf)))

def t720 : BT := (.nd (.nd (.nd .lf [6,b,a,d,t,w32,h] .lf) [6,b,a,d,t,w43,h] (.nd .lf [6,b,a,o,e,c,k] .lf)) [6,b,a,o,e,f,k] (.nd (.nd .lf [6,b,a,o,q,c,h] .lf) [6,b,a,w39,e,c,k] (.nd .lf [6,b,a,w39,q,c,h] .lf)))

def t721 : BT := .nd t719 [6,b,a,d,f,w52,k] t720

def t722 : BT := .nd t718 [6,b,a,d,w49,f,k] t721

def t723 : BT := (.nd (.nd (.nd .lf [6,b,a,w39,c,t,h] .lf) [6,b,a,y,e,c,k] (.nd .lf [6,b,a,y,e,f,k] .lf)) [6,b,a,y,q,c,h] (.nd (.nd .lf [6,b,a,y,c,f,k] .lf) [6,b,a,y,c,t,h] (.nd .lf [6,b,a,e,w31,c,f] .lf)))

def t724 : BT := (.nd (.nd (.nd .lf [6,b,a,e,w33,c,k] .lf) [6,b,a,e,w33,f,k] (.nd .lf [6,b,a,e,c,x,k] .lf)) [6,b,a,e,c,15744495,h] (.nd (.nd .lf [6,b,a,e,c,w54,k] .lf) [6,b,a,e,c,f,w37] (.nd .lf [6,b,a,e,c,f,k] .lf)))

def t725 : BT := .nd t723 [6,b,a,e,q,c,s] t724

def t726 : BT := (.nd (.nd (.nd .lf [6,b,a,e,c,f,v] .lf) [6,b,a,e,c,f,w66] (.nd .lf [6,b,a,e,c,w35,w36] .lf)) [6,b,a,e,c,n,k] (.nd (.nd .lf [6,b,a,e,c,t,h] .lf) [6,b,a,e,c,t,w47] (.nd .lf [6,b,a,e,c,t,r] .lf)))

def t727 : BT := (.nd (.nd (.nd .lf [6,b,a,e,c,t,k] .lf) [6,b,a,e,c,t,v] (.nd .lf [6,b,a,e,c,w62,h] .lf)) [6,b,a,e,c,w30,k] (.nd (.nd .lf [6,b,a,e,c,w32,k] .lf) [6,b,a,e,c,w57,h] (.nd .lf [6,b,a,e,c,w29,k] .lf)))

def t728 : BT := .nd t726 [6,b,a,e,c,t,s] t727

def t729 : BT := .nd t725 [6,b,a,e,c,f,u] t728

def t730 : BT := .nd t722 [6,b,a,w39,c,f,k] t729

def t731 : BT := .nd t715 [6,b,a,d,c,w28,k] t730

def t732 : BT := (.nd (.nd (.nd (.nd .lf [6,b,a,e,c,h,v] .lf) [6,b,a,e,c,w70,s] .lf) [6,b,a,e,c,w38,k] (.nd .lf [6,b,a,e,c,s,k] .lf)) [6,b,a,e,c,s,v] (.nd (.nd .lf [6,b,a,e,c,k,w55] .lf) [6,b,a,e,c,k,v] (.nd .lf [6,b,a,e,c,v] .lf)))

def t733 : BT := (.nd (.nd (.nd .lf [6,b,a,e,m,t,h] .lf) [6,b,a,e,z,f,k] (.nd .lf [6,b,a,e,z,t,h] .lf)) [6,b,a,e,w34,f,k] (.nd (.nd .lf [6,b,a,e,w34,t,h] .lf) [6,b,a,e,f,w28,k] (.nd .lf [6,b,a,e,f,w43,k] .lf)))

def t734 : BT := .nd t732 [6,b,a,e,m,f,k] t733

def t735 : BT := (.nd (.nd (.nd .lf [6,b,a,e,f,w44,k] .lf) [6,b,a,e,t,w28,h] (.nd .lf [6,b,a,e,t,w43,h] .lf)) [6,b,a,w26,w25,c,f] (.nd (.nd .lf [6,b,a,q,w33,c,h] .lf) [6,b,a,q,w33,f,h] (.nd .lf [6,b,a,q,w88,c,h] .lf)))

def t736 : BT := (.nd (.nd (.nd .lf [6,b,a,q,c,w54,h] .lf) [6,b,a,q,c,f,h] (.nd .lf [6,b,a,q,c,f,w47] .lf)) [6,b,a,q,c,f,r] (.nd (.nd .lf [6,b,a,q,c,f,s] .lf) [6,b,a,q,c,f,k] (.nd .lf [6,b,a,q,c,f,u] .lf)))

def t737 : BT := .nd t735 [6,b,a,q,c,x,h] t736

def t738 : BT := .nd t734 [6,b,a,e,f,w29,k] t737

def t739 : BT := (.nd (.nd (.nd .lf [6,b,a,q,c,t,h] .lf) [6,b,a,q,c,w30,h] (.nd .lf [6,b,a,q,c,w32,h] .lf)) [6,b,a,q,c,w57,h] (.nd (.nd .lf [6,b,a,q,c,w29,h] .lf) [6,b,a,q,c,w44,h] (.nd .lf [6,b,a,q,c,h,w38] .lf)))

def t740 : BT := (.nd (.nd (.nd .lf [6,b,a,q,c,s] .lf) [6,b,a,q,m,f,h] (.nd .lf [6,b,a,q,z,f,h] .lf)) [6,b,a,q,f,w43,h] (.nd (.nd .lf [6,b,a,q,f,w29,h] .lf) [6,b,a,w,c,f,k] (.nd .lf [6,b,a,w,c,t,h] .lf)))

def t741 : BT := .nd t739 [6,b,a,q,c,h,s] t740

def t742 : BT := (.nd (.nd (.nd .lf [6,b,a,c,x,t,h] .lf) [6,b,a,c,w34,f,k] (.nd .lf [6,b,a,c,w34,t,h] .lf)) [6,b,a,c,f,t,r] (.nd (.nd .lf [6,b,a,c,f,w28,k] .lf) [6,b,a,c,f,w32,k] (.nd .lf [6,b,a,c,f,w57,h] .lf)))

def t743 : BT := (.nd (.nd (.nd .lf [6,b,a,c,f,w52,k] .lf) [6,b,a,c,f,w44,k] (.nd .lf [6,b,a,c,f,h,u] .lf)) [6,b,a,c,f,w70,r] (.nd (.nd .lf [6,b,a,c,f,w38,k] .lf) [6,b,a,c,f,r,k] (.nd .lf [6,b,a,c,f,r,u] .lf)))

def t744 : BT := .nd t742 [6,b,a,c,f,28340091,h] t743

def t745 : BT := .nd t741 [6,b,a,c,x,f,k] t744

def t746 : BT := .nd t738 [6,b,a,q,c,n,h] t745

def t747 : BT := (.nd (.nd (.nd (.nd .lf [6,b,a,c,f,k,u] .lf) [6,b,a,c,f,u] .lf) [6,b,a,c,t,w28,h] (.nd .lf [6,b,a,c,t,w78,h] .lf)) [6,b,a,c,t,w32,h] (.nd (.nd .lf [6,b,a,c,t,w57,h] .lf) [6,b,a,c,t,w52,h] (.nd .lf [6,b,a,c,t,w44,h] .lf)))

def t748 : BT := (.nd (.nd (.nd .lf [6,b,a,c,t,h,r] .lf) [6,b,a,c,t,r] (.nd .lf [6,b,w64,e,c,f,k] .lf)) [6,b,w64,e,c,t,h] (.nd (.nd .lf [6,b,w64,q,c,f,h] .lf) [6,b,w63,e,c,f,k] (.nd .lf [6,b,w63,e,c,t,h] .lf)))

def t749 : BT := .nd t747 [6,b,a,c,t,h,w38] t748

def t750 : BT := (.nd (.nd (.nd .lf [6,b,w27,d,c,f,k] .lf) [6,b,w27,d,c,t,h] (.nd .lf [6,b,w41,d,e,c,k] .lf)) [6,b,w41,d,q,c,h] (.nd (.nd .lf [6,b,w41,d,c,f,k] .lf) [6,b,w41,d,c,t,h] (.nd .lf [6,b,w41,w39,e,c,h] .lf)))

def t751 : BT := (.nd (.nd (.nd .lf [6,b,w41,e,c,f,k] .lf) [6,b,w41,e,c,t,h] (.nd .lf [6,b,w41,q,c,f,h] .lf)) [6,b,d,y,e,c,k] (.nd (.nd .lf [6,b,d,y,e,f,k] .lf) [6,b,d,y,q,c,h] (.nd .lf [6,b,d,y,c,f,k] .lf)))

def t752 : BT := .nd t750 [6,b,w41,w39,c,f,h] t751

def t753 : BT := .nd t749 [6,b,w63,q,c,f,h] t752

def t754 : BT := (.nd (.nd (.nd .lf [6,b,d,e,w31,c,f] .lf) [6,b,d,e,q,c,s] (.nd .lf [6,b,d,e,w,c,k] .lf)) [6,b,d,e,w,f,k] (.nd (.nd .lf [6,b,d,e,c,z,k] .lf) [6,b,d,e,c,15744495,h] (.nd .lf [6,b,d,e,c,w54,k] .lf)))

def t755 : BT := (.nd (.nd (.nd .lf [6,b,d,e,c,f,k] .lf) [6,b,d,e,c,f,u] (.nd .lf [6,b,d,e,c,f,v] .lf)) [6,b,d,e,c,f,w66] (.nd (.nd .lf [6,b,d,e,c,w35,w36] .lf) [6,b,d,e,c,t,h] (.nd .lf [6,b,d,e,c,t,w47] .lf)))

def t756 : BT := .nd t754 [6,b,d,e,c,f,w37] t755

def t757 : BT := (.nd (.nd (.nd .lf [6,b,d,e,c,t,s] .lf) [6,b,d,e,c,t,k] (.nd .lf [6,b,d,e,c,t,v] .lf)) [6,b,d,e,c,w28,k] (.nd (.nd .lf [6,b,d,e,c,w32,k] .lf) [6,b,d,e,c,w57,h] (.nd .lf [6,b,d,e,c,w29,k] .lf)))

def t758 : BT := (.nd (.nd (.nd .lf [6,b,d,e,c,h,v] .lf) [6,b,d,e,c,w70,s] (.nd .lf [6,b,d,e,c,w42,k] .lf)) [6,b,d,e,c,s,k] (.nd (.nd .lf [6,b,d,e,c,s,v] .lf) [6,b,d,e,c,k,w60] (.nd .lf [6,b,d,e,c,k,v] .lf)))

def t759 : BT := .nd t757 [6,b,d,e,c,w40,k] t758

def t760 : BT := .nd t756 [6,b,d,e,c,t,r] t759

def t761 : BT := .nd t753 [6,b,d,y,c,t,h] t760

def t762 : BT := .nd t746 [6,b,a,c,f,k,w55] t761

def t763 : BT := .nd t731 [6,b,a,e,c,w44,k] t762

def t764 : BT := .nd t700 [6,b,a,d,w26,w31,c] t763

def t765 : BT := .nd t637 [6,b,g,a,d,m,r] t764

def t766 : BT := (.nd (.nd (.nd (.nd .lf [6,b,d,e,x,f,k] .lf) [6,b,d,e,x,t,h] .lf) [6,b,d,e,w34,f,k] (.nd .lf [6,b,d,e,w34,t,h] .lf)) [6,b,d,e,f,w30,k] (.nd (.nd .lf [6,b,d,e,f,w43,k] .lf) [6,b,d,e,f,w29,k] (.nd .lf [6,b,d,e,f,w40,k] .lf)))

def t767 : BT := (.nd (.nd (.nd .lf [6,b,d,e,t,w43,h] .lf) [6,b,d,w26,w25,c,f] (.nd .lf [6,b,d,4357252,c,f,k] .lf)) [6,b,d,4357252,c,t,h] (.nd (.nd .lf [6,b,d,q,w,c,h] .lf) [6,b,d,q,w,f,h] (.nd .lf [6,b,d,q,w77,c,h] .lf)))

def t768 : BT := .nd t766 [6,b,d,e,t,w30,h] t767

def t769 : BT := (.nd (.nd (.nd .lf [6,b,d,q,c,w54,h] .lf) [6,b,d,q,c,f,h] (.nd .lf [6,b,d,q,c,f,w47] .lf)) [6,b,d,q,c,f,r] (.nd (.nd .lf [6,b,d,q,c,f,s] .lf) [6,b,d,q,c,f,k] (.nd .lf [6,b,d,q,c,f,u] .lf)))

def t770 : BT := (.nd (.nd (.nd .lf [6,b,d,q,c,w28,h] .lf) [6,b,d,q,c,w32,h] (.nd .lf [6,b,d,q,c,w57,h] .lf)) [6,b,d,q,c,w29,h] (.nd (.nd .lf [6,b,d,q,c,w40,h] .lf) [6,b,d,q,c,h,w42] (.nd .lf [6,b,d,q,c,h,s] .lf)))

def t771 : BT := .nd t769 [6,b,d,q,c,t,h] t770

def t772 : BT := .nd t768 [6,b,d,q,c,z,h] t771

def t773 : BT := (.nd (.nd (.nd (.nd .lf [6,b,d,q,x,f,h] .lf) [6,b,d,q,f,w43,h] .lf) [6,b,d,q,f,w29,h] (.nd .lf [6,b,d,5241988,c,f,h] .lf)) [6,b,d,w33,c,f,k] (.nd (.nd .lf [6,b,d,w33,c,t,h] .lf) [6,b,d,c,z,f,k] (.nd .lf [6,b,d,c,z,t,h] .lf)))

def t774 : BT := (.nd (.nd (.nd .lf [6,b,d,c,w34,t,h] .lf) [6,b,d,c,f,t,r] (.nd .lf [6,b,d,c,f,w30,k] .lf)) [6,b,d,c,f,w32,k] (.nd (.nd .lf [6,b,d,c,f,w57,h] .lf) [6,b,d,c,f,28340091,h] (.nd .lf [6,b,d,c,f,w52,k] .lf)))

def t775 : BT := .nd t773 [6,b,d,c,w34,f,k] t774

def t776 : BT := (.nd (.nd (.nd .lf [6,b,d,c,f,h,u] .lf) [6,b,d,c,f,w70,r] (.nd .lf [6,b,d,c,f,w42,k] .lf)) [6,b,d,c,f,r,k] (.nd (.nd .lf [6,b,d,c,f,r,u] .lf) [6,b,d,c,f,k,w60] (.nd .lf [6,b,d,c,f,k,u] .lf)))

def t777 : BT := (.nd (.nd (.nd .lf [6,b,d,c,t,w30,h] .lf) [6,b,d,c,t,w99,h] (.nd .lf [6,b,d,c,t,w32,h] .lf)) [6,b,d,c,t,w57,h] (.nd (.nd .lf [6,b,d,c,t,w52,h] .lf) [6,b,d,c,t,w40,h] (.nd .lf [6,b,d,c,t,h,w42] .lf)))

def t778 : BT := .nd t776 [6,b,d,c,f,u] t777

def t779 : BT := .nd t775 [6,b,d,c,f,w40,k] t778

def t780 : BT := .nd t772 [6,b,d,q,c,s] t779

def t781 : BT := (.nd (.nd (.nd (.nd .lf [6,b,d,c,t,r] .lf) [6,b,w86,e,c,f,k] .lf) [6,b,w86,e,c,t,h] (.nd .lf [6,b,w86,q,c,f,h] .lf)) [6,b,w87,e,c,f,k] (.nd (.nd .lf [6,b,w87,e,c,t,h] .lf) [6,b,w87,q,c,f,h] (.nd .lf [6,b,w39,e,c,f,k] .lf)))

def t782 : BT := (.nd (.nd (.nd .lf [6,b,w39,q,c,f,h] .lf) [6,b,e,w,c,f,k] (.nd .lf [6,b,e,w,c,t,h] .lf)) [6,b,e,w33,c,f,k] (.nd (.nd .lf [6,b,e,w33,c,t,h] .lf) [6,b,e,c,z,f,k] (.nd .lf [6,b,e,c,z,t,h] .lf)))

def t783 : BT := .nd t781 [6,b,w39,e,c,t,h] t782

def t784 : BT := (.nd (.nd (.nd .lf [6,b,e,c,x,t,h] .lf) [6,b,e,c,f,w30,k] (.nd .lf [6,b,e,c,f,w28,k] .lf)) [6,b,e,c,f,w44,k] (.nd (.nd .lf [6,b,e,c,f,w40,k] .lf) [6,b,e,c,f,w42,k] (.nd .lf [6,b,e,c,f,w38,k] .lf)))

def t785 : BT := (.nd (.nd (.nd .lf [6,b,e,c,f,k,w55] .lf) [6,b,e,c,t,w30,h] (.nd .lf [6,b,e,c,t,w99,h] .lf)) [6,b,e,c,t,w28,h] (.nd (.nd .lf [6,b,e,c,t,w78,h] .lf) [6,b,e,c,t,w44,h] (.nd .lf [6,b,e,c,t,w40,h] .lf)))

def t786 : BT := .nd t784 [6,b,e,c,f,k,w60] t785

def t787 : BT := .nd t783 [6,b,e,c,x,f,k] t786

def t788 : BT := (.nd (.nd (.nd .lf [6,b,e,c,t,h,w38] .lf) [6,b,q,w,c,f,h] (.nd .lf [6,b,q,w77,c,f,h] .lf)) [6,b,q,w33,c,f,h] (.nd (.nd .lf [6,b,q,w88,c,f,h] .lf) [6,b,q,c,z,f,h] (.nd .lf [6,b,q,c,x,f,h] .lf)))

def t789 : BT := (.nd (.nd (.nd .lf [6,b,q,c,f,w28,h] .lf) [6,b,q,c,f,w44,h] (.nd .lf [6,b,q,c,f,w40,h] .lf)) [6,b,q,c,f,h,w42] (.nd (.nd .lf [6,b,q,c,f,h,w38] .lf) [6,w50,w51,a,d,e,c] (.nd .lf [6,w50,w51,a,d,e,f] .lf)))

def t790 : BT := .nd t788 [6,b,q,c,f,w30,h] t789

def t791 : BT := (.nd (.nd (.nd .lf [6,w50,w51,a,e,c,f] .lf) [6,w50,w51,d,e,c,f] (.nd .lf [6,g,w46,a,d,c,r] .lf)) [6,g,w46,a,d,c,s] (.nd (.nd .lf [6,g,w46,a,e,c,s] .lf) [6,g,w46,a,c,f,r] (.nd .lf [6,g,w46,d,e,c,s] .lf)))

def t792 : BT := (.nd (.nd (.nd .lf [6,g,w69,a,d,e,m] .lf) [6,g,w69,a,d,e,n] (.nd .lf [6,g,w69,a,e,c,n] .lf)) [6,g,w69,a,e,m,f] (.nd (.nd .lf [6,g,w69,w27,d,c,f] .lf) [6,g,a,w27,d,c,r] (.nd .lf [6,g,a,w27,d,c,s] .lf)))

def t793 : BT := .nd t791 [6,g,w46,d,c,f,r] t792

def t794 : BT := .nd t790 [6,w50,w51,a,d,c,f] t793

def t795 : BT := .nd t787 [6,b,e,c,t,h,w42] t794

def t796 : BT := .nd t780 [6,b,d,c,t,h,r] t795

def t797 : BT := (.nd (.nd (.nd (.nd .lf [6,g,a,w27,c,f,r] .lf) [6,g,a,d,e,w58,h] .lf) [6,g,a,d,e,m,h] (.nd .lf [6,g,a,d,e,m,r] .lf)) [6,g,a,d,e,m,k] (.nd (.nd .lf [6,g,a,d,e,w59,h] .lf) [6,g,a,d,e,w102,h] (.nd .lf [6,g,a,d,e,w37,h] .lf)))

def t798 : BT := (.nd (.nd (.nd .lf [6,g,a,d,e,n,w47] .lf) [6,g,a,d,e,n,r] (.nd .lf [6,g,a,d,e,n,s] .lf)) [6,g,a,d,e,n,w61] (.nd (.nd .lf [6,g,a,d,e,n,k] .lf) [6,g,a,d,e,w71,h] (.nd .lf [6,g,a,d,e,w90,h] .lf)))

def t799 : BT := .nd t797 [6,g,a,d,e,n,h] t798

def t800 : BT := (.nd (.nd (.nd .lf [6,g,a,d,w,m,h] .lf) [6,g,a,d,w,n,h] (.nd .lf [6,g,a,d,w33,m,h] .lf)) [6,g,a,d,w33,n,h] (.nd (.nd .lf [6,g,a,d,c,m,r] .lf) [6,g,a,d,c,m,s] (.nd .lf [6,g,a,d,c,w37,h] .lf)))

def t801 : BT := (.nd (.nd (.nd .lf [6,g,a,d,c,h,33539071] .lf) [6,g,a,d,c,w47,s] (.nd .lf [6,g,a,d,c,r,w45] .lf)) [6,g,a,d,c,s,w61] (.nd (.nd .lf [6,g,a,d,c,s,w45] .lf) [6,g,a,d,w48,w36,h] (.nd .lf [6,g,a,d,w49,w35,h] .lf)))

def t802 : BT := .nd t800 [6,g,a,d,c,n,s] t801

def t803 : BT := .nd t799 [6,g,a,d,q,m,h] t802

def t804 : BT := (.nd (.nd (.nd .lf [6,g,a,d,m,f,r] .lf) [6,g,a,d,m,w29,h] (.nd .lf [6,g,a,d,m,w52,h] .lf)) [6,g,a,d,m,h,r] (.nd (.nd .lf [6,g,a,d,m,r] .lf) [6,g,a,d,n,w29,h] (.nd .lf [6,g,a,d,n,w52,h] .lf)))

def t805 : BT := (.nd (.nd (.nd .lf [6,g,a,o,e,m,h] .lf) [6,g,a,o,e,f,w47] (.nd .lf [6,g,a,o,e,n,h] .lf)) [6,g,a,w39,e,m,h] (.nd (.nd .lf [6,g,a,y,e,m,h] .lf) [6,g,a,y,e,n,h] (.nd .lf [6,g,a,e,w33,m,h] .lf)))

def t806 : BT := .nd t804 [6,g,a,o,e,c,w47] t805

def t807 : BT := (.nd (.nd (.nd .lf [6,g,a,e,c,m,s] .lf) [6,g,a,e,c,w102,h] (.nd .lf [6,g,a,e,c,n,h] .lf)) [6,g,a,e,c,n,w47] (.nd (.nd .lf [6,g,a,e,c,n,r] .lf) [6,g,a,e,c,n,s] (.nd .lf [6,g,a,e,c,n,w61] .lf)))

def t808 : BT := (.nd (.nd (.nd .lf [6,g,a,e,c,w62,h] .lf) [6,g,a,e,c,w71,h] (.nd .lf [6,g,a,e,c,w68,h] .lf)) [6,g,a,e,c,h,w61] (.nd (.nd .lf [6,g,a,e,c,w47,w38] .lf) [6,g,a,e,c,w47,s] (.nd .lf [6,g,a,e,c,s,w61] .lf)))

def t809 : BT := .nd t807 [6,g,a,e,c,n,k] t808

def t810 : BT := .nd t806 [6,g,a,e,w33,n,h] t809

def t811 : BT := .nd t803 [6,g,a,d,w58,f,h] t810

def t812 : BT := (.nd (.nd (.nd (.nd .lf [6,g,a,e,m,x,h] .lf) [6,g,a,e,m,w91,h] .lf) [6,g,a,e,m,w54,h] (.nd .lf [6,g,a,e,m,f,h] .lf)) [6,g,a,e,m,f,r] (.nd (.nd .lf [6,g,a,e,m,f,s] .lf) [6,g,a,e,m,f,k] (.nd .lf [6,g,a,e,m,n,h] .lf)))

def t813 : BT := (.nd (.nd (.nd .lf [6,g,a,e,m,w30,h] .lf) [6,g,a,e,m,w32,h] (.nd .lf [6,g,a,e,m,w29,h] .lf)) [6,g,a,e,m,w68,h] (.nd (.nd .lf [6,g,a,e,m,w44,h] .lf) [6,g,a,e,m,h,w38] (.nd .lf [6,g,a,e,m,h,s] .lf)))

def t814 : BT := .nd t812 [6,g,a,e,m,t,h] t813

def t815 : BT := (.nd (.nd (.nd .lf [6,g,a,e,w59,f,h] .lf) [6,g,a,e,w34,n,h] (.nd .lf [6,g,a,e,f,w90,h] .lf)) [6,g,a,e,f,w68,h] (.nd (.nd .lf [6,g,a,e,n,w28,h] .lf) [6,g,a,e,n,w67,h] (.nd .lf [6,g,a,e,n,w43,h] .lf)))

def t816 : BT := (.nd (.nd (.nd .lf [6,g,a,e,n,w68,h] .lf) [6,g,a,e,n,w44,h] (.nd .lf [6,g,a,q,c,n,h] .lf)) [6,g,a,q,m,f,h] (.nd (.nd .lf [6,g,a,w,c,n,h] .lf) [6,g,a,w,m,f,h] (.nd .lf [6,g,a,c,m,f,r] .lf)))

def t817 : BT := .nd t815 [6,g,a,e,n,w29,h] t816

def t818 : BT := .nd t814 [6,g,a,e,z,n,h] t817

def t819 : BT := (.nd (.nd (.nd .lf [6,g,a,c,f,n,r] .lf) [6,g,a,c,f,w47,w38] (.nd .lf [6,g,a,c,f,r,w45] .lf)) [6,g,a,c,n,w28,h] (.nd (.nd .lf [6,g,a,c,n,w52,h] .lf) [6,g,a,c,n,h,r] (.nd .lf [6,g,a,m,x,f,h] .lf)))

def t820 : BT := (.nd (.nd (.nd .lf [6,g,a,m,f,w52,h] .lf) [6,g,a,m,f,h,r] (.nd .lf [6,g,a,m,f,r] .lf)) [6,g,1083391,e,c,f,h] (.nd (.nd .lf [6,g,w27,d,e,c,s] .lf) [6,g,w27,d,w,c,h] (.nd .lf [6,g,w27,d,w,f,h] .lf)))

def t821 : BT := .nd t819 [6,g,a,m,f,w32,h] t820

def t822 : BT := (.nd (.nd (.nd .lf [6,g,w27,d,c,f,h] .lf) [6,g,w27,d,c,f,s] (.nd .lf [6,g,w27,d,c,f,k] .lf)) [6,g,w27,d,c,t,h] (.nd (.nd .lf [6,g,w27,d,c,w28,h] .lf) [6,g,w27,d,c,w29,h] (.nd .lf [6,g,w27,d,c,h,s] .lf)))

def t823 : BT := (.nd (.nd (.nd .lf [6,g,w27,d,x,f,h] .lf) [6,g,w27,d,f,w43,h] (.nd .lf [6,g,w27,d,f,w29,h] .lf)) [6,g,w27,w39,c,f,h] (.nd (.nd .lf [6,g,w27,w,c,f,h] .lf) [6,g,w27,c,x,f,h] (.nd .lf [6,g,w27,c,f,w28,h] .lf)))

def t824 : BT := .nd t822 [6,g,w27,d,c,s] t823

def t825 : BT := .nd t821 [6,g,w27,d,c,w54,h] t824

def t826 : BT := .nd t818 [6,g,a,c,w34,n,h] t825

def t827 : BT := .nd t811 [6,g,a,e,c,s,w45] t826

def t828 : BT := .nd t796 [6,g,a,w27,e,c,s] t827

def t829 : BT := (.nd (.nd (.nd (.nd .lf [6,g,w27,c,f,h,w38] .lf) [6,g,w41,d,e,m,h] .lf) [6,g,w41,e,c,n,h] (.nd .lf [6,g,w41,e,m,f,h] .lf)) [6,g,2096161,d,c,f,h] (.nd (.nd .lf [6,g,d,y,e,m,h] .lf) [6,g,d,y,e,n,h] (.nd .lf [6,g,d,e,w,m,h] .lf)))

def t830 : BT := (.nd (.nd (.nd .lf [6,g,d,e,c,m,s] .lf) [6,g,d,e,c,n,s] (.nd .lf [6,g,d,e,c,w47,s] .lf)) [6,g,d,e,c,s,w61] (.nd (.nd .lf [6,g,d,e,c,s,w45] .lf) [6,g,d,e,m,w29,h] (.nd .lf [6,g,d,e,m,w40,h] .lf)))

def t831 : BT := .nd t829 [6,g,d,e,w,n,h] t830

def t832 : BT := (.nd (.nd (.nd .lf [6,g,d,e,n,w29,h] .lf) [6,g,d,e,n,w40,h] (.nd .lf [6,g,d,c,m,f,r] .lf)) [6,g,d,c,w59,f,h] (.nd (.nd .lf [6,g,d,c,f,n,r] .lf) [6,g,d,c,f,w71,h] (.nd .lf [6,g,d,c,f,32441310,h] .lf)))

def t833 : BT := (.nd (.nd (.nd .lf [6,g,d,c,f,r,w45] .lf) [6,g,e,w,c,n,h] (.nd .lf [6,g,e,w,m,f,h] .lf)) [6,g,e,c,z,n,h] (.nd (.nd .lf [6,g,e,c,f,h,w95] .lf) [6,g,e,c,f,w47,w38] (.nd .lf [6,g,e,c,n,w28,h] .lf)))

def t834 : BT := .nd t832 [6,g,d,c,f,h,32570401] t833

def t835 : BT := .nd t831 [6,g,d,e,m,h,w42] t834

def t836 : BT := (.nd (.nd (.nd .lf [6,g,e,c,n,h,w42] .lf) [6,g,e,m,x,f,h] (.nd .lf [6,g,e,m,f,w30,h] .lf)) [6,g,e,m,f,w40,h] (.nd (.nd .lf [6,g,e,m,f,h,w42] .lf) [6,w46,a,d,e,c,w47] (.nd .lf [6,w46,a,d,e,c,k] .lf)))

def t837 : BT := (.nd (.nd (.nd .lf [6,w46,a,d,e,f,k] .lf) [6,w46,a,d,e,n,h] (.nd .lf [6,w46,a,d,c,f,w47] .lf)) [6,w46,a,d,c,f,k] (.nd (.nd .lf [6,w46,a,d,c,t,h] .lf) [6,w46,a,o,e,c,h] (.nd .lf [6,w46,a,o,e,f,h] .lf)))

def t838 : BT := .nd t836 [6,w46,a,d,e,f,w47] t837

def t839 : BT := (.nd (.nd (.nd .lf [6,w46,a,w39,c,f,h] .lf) [6,w46,a,e,c,f,w47] (.nd .lf [6,w46,a,e,c,f,k] .lf)) [6,w46,a,e,c,n,h] (.nd (.nd .lf [6,w46,a,e,c,t,h] .lf) [6,w46,d,e,c,f,w47] (.nd .lf [6,w46,d,e,c,f,k] .lf)))

def t840 : BT := (.nd (.nd (.nd .lf [6,w46,w39,e,c,f,h] .lf) [6,a,w27,d,e,c,k] (.nd .lf [6,a,w27,d,e,f,k] .lf)) [6,a,w27,d,q,c,h] (.nd (.nd .lf [6,a,w27,d,c,f,k] .lf) [6,a,w27,d,c,t,h] (.nd .lf [6,a,w27,e,c,f,k] .lf)))

def t841 : BT := .nd t839 [6,w46,d,e,c,t,h] t840

def t842 : BT := .nd t838 [6,w46,a,w39,e,c,h] t841

def t843 : BT := .nd t835 [6,g,e,c,n,w40,h] t842

def t844 : BT := (.nd (.nd (.nd (.nd .lf [6,a,w27,q,c,f,h] .lf) [6,a,d,e,q,m,h] .lf) [6,a,d,e,q,n,h] (.nd .lf [6,a,d,e,c,m,k] .lf)) [6,a,d,e,c,n,k] (.nd (.nd .lf [6,a,d,e,c,w47,k] .lf) [6,a,d,e,c,k,w45] (.nd .lf [6,a,d,e,c,k,w66] .lf)))

def t845 : BT := (.nd (.nd (.nd .lf [6,a,d,e,m,h,w70] .lf) [6,a,d,e,m,h,k] (.nd .lf [6,a,d,e,m,k] .lf)) [6,a,d,e,f,n,k] (.nd (.nd .lf [6,a,d,e,f,w47,k] .lf) [6,a,d,e,f,k,w45] (.nd .lf [6,a,d,e,f,k,w66] .lf)))

def t846 : BT := .nd t844 [6,a,d,e,m,f,k] t845

def t847 : BT := (.nd (.nd (.nd .lf [6,a,d,e,n,w62,h] .lf) [6,a,d,e,n,h,w70] (.nd .lf [6,a,d,e,n,h,k] .lf)) [6,a,d,e,n,k] (.nd (.nd .lf [6,a,d,q,c,m,h] .lf) [6,a,d,q,c,h,w47] (.nd .lf [6,a,d,q,c,h,w45] .lf)))

def t848 : BT := (.nd (.nd (.nd .lf [6,a,d,q,m,h] .lf) [6,a,d,c,m,f,k] (.nd .lf [6,a,d,c,m,t,h] .lf)) [6,a,d,c,f,n,k] (.nd (.nd .lf [6,a,d,c,f,w47,k] .lf) [6,a,d,c,f,k,w45] (.nd .lf [6,a,d,c,f,k,w66] .lf)))

def t849 : BT := .nd t847 [6,a,d,q,m,f,h] t848

def t850 : BT := .nd t846 [6,a,d,e,n,t,h] t849

def t851 : BT := (.nd (.nd (.nd .lf [6,a,d,c,t,w62,h] .lf) [6,a,d,c,t,h,w47] (.nd .lf [6,a,d,c,t,h,w45] .lf)) [6,a,e,q,c,n,h] (.nd (.nd .lf [6,a,e,q,m,f,h] .lf) [6,a,e,c,m,f,k] (.nd .lf [6,a,e,c,m,t,h] .lf)))

def t852 : BT := (.nd (.nd (.nd .lf [6,a,e,c,f,w47,k] .lf) [6,a,e,c,f,k,w45] (.nd .lf [6,a,e,c,f,k,w66] .lf)) [6,a,e,c,n,t,h] (.nd (.nd .lf [6,a,e,c,n,w62,h] .lf) [6,a,e,c,n,h,w70] (.nd .lf [6,a,e,c,n,h,k] .lf)))

def t853 : BT := .nd t851 [6,a,e,c,f,n,k] t852

def t854 : BT := (.nd (.nd (.nd .lf [6,a,e,c,t,w62,h] .lf) [6,a,e,c,t,h,w47] (.nd .lf [6,a,e,c,t,h,w45] .lf)) [6,a,e,m,f,t,h] (.nd (.nd .lf [6,a,e,m,f,h,w70] .lf) [6,a,e,m,f,h,k] (.nd .lf [6,a,e,m,f,k] .lf)))

def t855 : BT := (.nd (.nd (.nd .lf [6,a,q,c,f,n,h] .lf) [6,a,q,c,f,h,w47] (.nd .lf [6,a,q,c,f,h,w45] .lf)) [6,a,q,m,f,h] (.nd (.nd .lf [6,w27,d,e,c,f,k] .lf) [6,w27,d,e,c,t,h] (.nd .lf [6,w27,d,c,f,t,h] .lf)))

def t856 : BT := .nd t854 [6,a,q,c,m,f,h] t855

def t857 : BT := .nd t853 [6,a,e,c,n,k] t856

def t858 : BT := .nd t850 [6,a,d,c,n,t,h] t857

def t859 : BT := .nd t843 [6,a,w27,e,c,t,h] t858

def t860 : BT := (.nd (.nd (.nd (.nd .lf [6,w27,d,c,f,h,k] .lf) [6,w27,d,c,f,k] .lf) [6,w27,d,c,t,h] (.nd .lf [6,d,e,c,m,f,k] .lf)) [6,d,e,c,m,t,h] (.nd (.nd .lf [6,d,e,c,f,n,k] .lf) [6,d,e,c,f,w47,k] (.nd .lf [6,d,e,c,f,k,w45] .lf)))

def t861 : BT := (.nd (.nd (.nd .lf [6,d,e,c,n,t,h] .lf) [6,d,e,c,t,w62,h] (.nd .lf [6,d,e,c,t,h,w47] .lf)) [6,d,e,c,t,h,w45] (.nd (.nd .lf [6,d,q,c,m,f,h] .lf) [6,d,q,c,f,n,h] (.nd .lf [6,d,q,c,f,h,w47] .lf)))

def t862 : BT := .nd t860 [6,d,e,c,f,k,w66] t861

def t863 : BT := (.nd (.nd (.nd .lf [7,i,j,1024,b,e,c,f] .lf) [7,i,j,2048,b,e,c,f] (.nd .lf [7,i,j,4096,b,a,d,c] .lf)) [7,i,j,16384,b,a,d,c] (.nd (.nd .lf [7,i,j,b,g,a,d,c,r] .lf) [7,i,j,b,g,a,e,c,w38] (.nd .lf [7,i,j,b,g,d,e,c,w42] .lf)))

def t864 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,d,e,c,k] .lf) [7,i,j,b,a,d,e,w48] (.nd .lf [7,i,j,b,a,d,e,w49] .lf)) [7,i,j,b,a,d,e,m] (.nd (.nd .lf [7,i,j,b,a,d,e,z] .lf) [7,i,j,b,a,d,e,x] (.nd .lf [7,i,j,b,a,d,e,w34] .lf)))

def t865 : BT := .nd t863 [7,i,j,b,a,d,e,c] t864

def t866 : BT := .nd t862 [6,d,q,c,f,h,w45] t865

def t867 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,d,e,f] .lf) [7,i,j,b,a,d,e,w35] (.nd .lf [7,i,j,b,a,d,e,w36] .lf)) [7,i,j,b,a,d,e,n] (.nd (.nd .lf [7,i,j,b,a,d,e,w30] .lf) [7,i,j,b,a,d,e,w28] (.nd .lf [7,i,j,b,a,d,e,w32] .lf)))

def t868 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,d,w26,c] .lf) [7,i,j,b,a,d,w26,f] (.nd .lf [7,i,j,b,a,d,w25,c] .lf)) [7,i,j,b,a,d,w25,f] (.nd (.nd .lf [7,i,j,b,a,d,q,c] .lf) [7,i,j,b,a,d,q,c,h] (.nd .lf [7,i,j,b,a,d,w,c] .lf)))

def t869 : BT := .nd t867 [7,i,j,b,a,d,e,w43] t868

def t870 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,d,w33,c] .lf) [7,i,j,b,a,d,w33,f] (.nd .lf [7,i,j,b,a,d,c,w34] .lf)) [7,i,j,b,a,d,c,w54] (.nd (.nd .lf [7,i,j,b,a,d,c,f] .lf) [7,i,j,b,a,d,c,w35] (.nd .lf [7,i,j,b,a,d,c,w36] .lf)))

def t871 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,d,c,w30] .lf) [7,i,j,b,a,d,c,w28] (.nd .lf [7,i,j,b,a,d,c,w29] .lf)) [7,i,j,b,a,d,c,w52] (.nd (.nd .lf [7,i,j,b,a,d,c,r] .lf) [7,i,j,b,a,d,c,s] (.nd .lf [7,i,j,b,a,d,w48,f] .lf)))

def t872 : BT := .nd t870 [7,i,j,b,a,d,c,t] t871

def t873 : BT := .nd t869 [7,i,j,b,a,d,w,f] t872

def t874 : BT := .nd t866 [7,i,j,b,a,d,e,w54] t873

def t875 : BT := (.nd (.nd (.nd (.nd .lf [7,i,j,b,a,d,z,f] .lf) [7,i,j,b,a,d,x,f] .lf) [7,i,j,b,a,d,f,w32] (.nd .lf [7,i,j,b,a,d,f,w43] .lf)) [7,i,j,b,a,d,f,w29] (.nd (.nd .lf [7,i,j,b,a,d,f,w52] .lf) [7,i,j,b,a,o,e,c] (.nd .lf [7,i,j,b,a,o,e,f] .lf)))

def t876 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,w39,e,c,h] .lf) [7,i,j,b,a,w39,c,f] (.nd .lf [7,i,j,b,a,y,e,c] .lf)) [7,i,j,b,a,y,e,f] (.nd (.nd .lf [7,i,j,b,a,y,c,f] .lf) [7,i,j,b,a,e,w33,c] (.nd .lf [7,i,j,b,a,e,w33,f] .lf)))

def t877 : BT := .nd t875 [7,i,j,b,a,w39,e,c] t876

def t878 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,e,c,w54] .lf) [7,i,j,b,a,e,c,f] (.nd .lf [7,i,j,b,a,e,c,n] .lf)) [7,i,j,b,a,e,c,t] (.nd (.nd .lf [7,i,j,b,a,e,c,w30] .lf) [7,i,j,b,a,e,c,w32] (.nd .lf [7,i,j,b,a,e,c,w29] .lf)))

def t879 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,e,c,w38] .lf) [7,i,j,b,a,e,c,s] (.nd .lf [7,i,j,b,a,e,m,f] .lf)) [7,i,j,b,a,e,z,f] (.nd (.nd .lf [7,i,j,b,a,e,w34,f] .lf) [7,i,j,b,a,e,f,w28] (.nd .lf [7,i,j,b,a,e,f,w43] .lf)))

def t880 : BT := .nd t878 [7,i,j,b,a,e,c,w44] t879

def t881 : BT := .nd t877 [7,i,j,b,a,e,c,x] t880

def t882 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,e,f,w44] .lf) [7,i,j,b,a,q,c,f] (.nd .lf [7,i,j,b,a,w,c,f] .lf)) [7,i,j,b,a,c,x,f] (.nd (.nd .lf [7,i,j,b,a,c,w34,f] .lf) [7,i,j,b,a,c,f,w28] (.nd .lf [7,i,j,b,a,c,f,w32] .lf)))

def t883 : BT := (.nd (.nd (.nd .lf [7,i,j,b,a,c,f,w44] .lf) [7,i,j,b,a,c,f,w38] (.nd .lf [7,i,j,b,a,c,f,r] .lf)) [7,i,j,b,w64,e,c,f] (.nd (.nd .lf [7,i,j,b,w63,e,c,f] .lf) [7,i,j,b,w27,d,c,f] (.nd .lf [7,i,j,b,w41,d,e,c] .lf)))

def t884 : BT := .nd t882 [7,i,j,b,a,c,f,w52] t883

def t885 : BT := (.nd (.nd (.nd .lf [7,i,j,b,w41,d,c,f] .lf) [7,i,j,b,w41,e,c,f] (.nd .lf [7,i,j,b,d,y,e,c] .lf)) [7,i,j,b,d,y,e,f] (.nd (.nd .lf [7,i,j,b,d,y,c,f] .lf) [7,i,j,b,d,e,w,c] (.nd .lf [7,i,j,b,d,e,w,f] .lf)))

def t886 : BT := (.nd (.nd (.nd .lf [7,i,j,b,d,e,c,w54] .lf) [7,i,j,b,d,e,c,f] (.nd .lf [7,i,j,b,d,e,c,t] .lf)) [7,i,j,b,d,e,c,w28] (.nd (.nd .lf [7,i,j,b,d,e,c,w32] .lf) [7,i,j,b,d,e,c,w29] (.nd .lf [7,i,j,b,d,e,c,w40] .lf)))

def t887 : BT := .nd t885 [7,i,j,b,d,e,c,z] t886

def t888 : BT := .nd t884 [7,i,j,b,w41,d,e,c,h] t887

def t889 : BT := .nd t881 [7,i,j,b,a,e,f,w29] t888

def t890 : BT := .nd t874 [7,i,j,b,a,d,w49,f] t889

def t891 : BT := .nd t859 [6,w27,d,c,f,h,w70] t890

def t892 : BT := .nd t828 [6,g,w27,c,f,w44,h] t891

def t893 : BT := (.nd (.nd (.nd (.nd .lf [7,i,j,b,d,e,c,s] .lf) [7,i,j,b,d,e,x,f] .lf) [7,i,j,b,d,e,w34,f] (.nd .lf [7,i,j,b,d,e,f,w30] .lf)) [7,i,j,b,d,e,f,w43] (.nd (.nd .lf [7,i,j,b,d,e,f,w29] .lf) [7,i,j,b,d,e,f,w40] (.nd .lf [7,i,j,b,d,4357252,c,f] .lf)))

def t894 : BT := (.nd (.nd (.nd .lf [7,i,j,b,d,w33,c,f] .lf) [7,i,j,b,d,c,z,f] (.nd .lf [7,i,j,b,d,c,w34,f] .lf)) [7,i,j,b,d,c,f,w30] (.nd (.nd .lf [7,i,j,b,d,c,f,w32] .lf) [7,i,j,b,d,c,f,w52] (.nd .lf [7,i,j,b,d,c,f,w40] .lf)))

def t895 : BT := .nd t893 [7,i,j,b,d,q,c,f] t894

def t896 : BT := (.nd (.nd (.nd .lf [7,i,j,b,d,c,f,r] .lf) [7,i,j,b,w86,e,c,f] (.nd .lf [7,i,j,b,w87,e,c,f] .lf)) [7,i,j,b,w39,e,c,f] (.nd (.nd .lf [7,i,j,b,e,w,c,f] .lf) [7,i,j,b,e,w33,c,f] (.nd .lf [7,i,j,b,e,c,z,f] .lf)))

def t897 : BT := (.nd (.nd (.nd .lf [7,i,j,b,e,c,f,w30] .lf) [7,i,j,b,e,c,f,w28] (.nd .lf [7,i,j,b,e,c,f,w44] .lf)) [7,i,j,b,e,c,f,w40] (.nd (.nd .lf [7,i,j,b,e,c,f,w42] .lf) [7,i,j,b,e,c,f,w38] (.nd .lf [7,i,j,w50,a,d,e,c] .lf)))

def t898 : BT := .nd t896 [7,i,j,b,e,c,x,f] t897

def t899 : BT := .nd t895 [7,i,j,b,d,c,f,w42] t898

def t900 : BT := (.nd (.nd (.nd .lf [7,i,j,w50,a,d,c,f] .lf) [7,i,j,w50,a,e,c,f] (.nd .lf [7,i,j,w50,d,e,c,f] .lf)) [7,i,j,w51,a,d,e,c] (.nd (.nd .lf [7,i,j,w51,a,d,e,f] .lf) [7,i,j,w51,a,d,c,f] (.nd .lf [7,i,j,w51,a,e,c,f] .lf)))

def t901 : BT := (.nd (.nd (.nd .lf [7,i,j,g,a,d,e,m,h] .lf) [7,i,j,g,a,d,e,n] (.nd .lf [7,i,j,g,a,d,c,s] .lf)) [7,i,j,g,a,o,e,c] (.nd (.nd .lf [7,i,j,g,a,o,e,c,h] .lf) [7,i,j,g,a,o,e,f] (.nd .lf [7,i,j,g,a,e,c,n] .lf)))

def t902 : BT := .nd t900 [7,i,j,w51,d,e,c,f] t901

def t903 : BT := (.nd (.nd (.nd .lf [7,i,j,g,a,e,c,s] .lf) [7,i,j,g,a,c,f,w38] (.nd .lf [7,i,j,g,d,e,c,s] .lf)) [7,i,j,g,e,c,f,w38] (.nd (.nd .lf [7,i,j,a,d,o,e,c] .lf) [7,i,j,a,d,o,e,f] (.nd .lf [7,i,j,a,d,o,c,f] .lf)))

def t904 : BT := (.nd (.nd (.nd .lf [7,i,j,a,d,e,c,k] .lf) [7,i,j,a,d,e,c,w45] (.nd .lf [7,i,j,a,d,e,f,n] .lf)) [7,i,j,a,d,e,f,k] (.nd (.nd .lf [7,i,j,a,d,e,f,w45] .lf) [7,i,j,a,d,e,n] (.nd .lf [7,i,j,a,d,e,n,h] .lf)))

def t905 : BT := .nd t903 [7,i,j,a,d,e,c,n] t904

def t906 : BT := .nd t902 [7,i,j,g,a,e,c,w38] t905

def t907 : BT := .nd t899 [7,i,j,w50,a,d,e,f] t906

def t908 : BT := (.nd (.nd (.nd (.nd .lf [7,i,j,a,d,c,f,k] .lf) [7,i,j,a,d,c,f,w45] .lf) [7,i,j,a,d,c,t,h] (.nd .lf [7,i,j,a,o,e,c] .lf)) [7,i,j,a,o,e,c,f] (.nd (.nd .lf [7,i,j,a,o,e,c,h] .lf) [7,i,j,a,o,e,f] (.nd .lf [7,i,j,a,o,e,f,h] .lf)))

def t909 : BT := (.nd (.nd (.nd .lf [7,i,j,a,w39,c,f,h] .lf) [7,i,j,a,e,c,f,n] (.nd .lf [7,i,j,a,e,c,f,k] .lf)) [7,i,j,a,e,c,f,w45] (.nd (.nd .lf [7,i,j,a,e,c,n] .lf) [7,i,j,a,e,c,n,h] (.nd .lf [7,i,j,a,e,c,t,h] .lf)))

def t910 : BT := .nd t908 [7,i,j,a,w39,e,c,h] t909

def t911 : BT := (.nd (.nd (.nd .lf [7,i,j,d,e,c,f,n] .lf) [7,i,j,d,e,c,f,k] (.nd .lf [7,i,j,d,e,c,f,w45] .lf)) [7,i,j,d,e,c,t,h] (.nd (.nd .lf [7,i,j,w39,e,c,f,h] .lf) [7,i,l,b,a,d,e,c] (.nd .lf [7,i,l,b,a,d,e,f] .lf)))

def t912 : BT := (.nd (.nd (.nd .lf [7,i,l,b,a,e,c,f] .lf) [7,i,l,b,d,e,c,f] (.nd .lf [7,i,b,w51,a,d,e,c] .lf)) [7,i,b,w51,a,d,e,f] (.nd (.nd .lf [7,i,b,w51,a,d,c,f] .lf) [7,i,b,w51,a,e,c,f] (.nd .lf [7,i,b,w51,d,e,c,f] .lf)))

def t913 : BT := .nd t911 [7,i,l,b,a,d,c,f] t912

def t914 : BT := .nd t910 [7,i,j,d,o,e,c,f] t913

def t915 : BT := (.nd (.nd (.nd .lf [7,i,b,g,a,d,e,w36] .lf) [7,i,b,g,a,d,w25,c] (.nd .lf [7,i,b,g,a,d,w25,c,h] .lf)) [7,i,b,g,a,d,w25,f] (.nd (.nd .lf [7,i,b,g,a,d,c,w36] .lf) [7,i,b,g,a,d,c,r] (.nd .lf [7,i,b,g,a,d,c,s] .lf)))

def t916 : BT := (.nd (.nd (.nd .lf [7,i,b,g,a,c,f,r] .lf) [7,i,b,g,d,e,c,s] (.nd .lf [7,i,b,g,d,c,f,r] .lf)) [7,i,b,a,d,e,w25,c] (.nd (.nd .lf [7,i,b,a,d,e,w25,f] .lf) [7,i,b,a,d,e,c,w36] (.nd .lf [7,i,b,a,d,e,c,k] .lf)))

def t917 : BT := .nd t915 [7,i,b,g,a,e,c,s] t916

def t918 : BT := (.nd (.nd (.nd .lf [7,i,b,a,d,e,f,w36] .lf) [7,i,b,a,d,e,f,k] (.nd .lf [7,i,b,a,d,e,f,w75] .lf)) [7,i,b,a,d,e,w36] (.nd (.nd .lf [7,i,b,a,d,e,w36,h] .lf) [7,i,b,a,d,w25,c] (.nd .lf [7,i,b,a,d,w25,c,f] .lf)))

def t919 : BT := (.nd (.nd (.nd .lf [7,i,b,a,d,w25,f] .lf) [7,i,b,a,d,w25,f,h] (.nd .lf [7,i,b,a,d,q,c,h] .lf)) [7,i,b,a,d,c,f,w36] (.nd (.nd .lf [7,i,b,a,d,c,f,k] .lf) [7,i,b,a,d,c,f,w75] (.nd .lf [7,i,b,a,d,c,w36] .lf)))

def t920 : BT := .nd t918 [7,i,b,a,d,w25,c,h] t919

def t921 : BT := .nd t917 [7,i,b,a,d,e,c,w75] t920

def t922 : BT := .nd t914 [7,i,b,g,a,d,e,w49,h] t921

def t923 : BT := .nd t907 [7,i,j,a,d,c,f,n] t922

def t924 : BT := (.nd (.nd (.nd (.nd .lf [7,i,b,a,d,c,t,h] .lf) [7,i,b,a,e,w25,c,f] .lf) [7,i,b,a,e,c,f,w36] (.nd .lf [7,i,b,a,e,c,f,k] .lf)) [7,i,b,a,e,c,f,w75] (.nd (.nd .lf [7,i,b,a,e,c,t,h] .lf) [7,i,b,a,q,c,f,h] (.nd .lf [7,i,b,d,e,w25,c,f] .lf)))

def t925 : BT := (.nd (.nd (.nd .lf [7,i,b,d,e,c,f,k] .lf) [7,i,b,d,e,c,f,w75] (.nd .lf [7,i,b,d,e,c,t,h] .lf)) [7,i,b,d,q,c,f,h] (.nd (.nd .lf [7,i,g,a,d,e,w49,h] .lf) [7,i,g,a,d,e,m,h] (.nd .lf [7,i,g,a,d,e,w36,h] .lf)))

def t926 : BT := .nd t924 [7,i,b,d,e,c,f,w36] t925

def t927 : BT := (.nd (.nd (.nd .lf [7,i,g,a,d,c,w36,h] .lf) [7,i,g,a,d,w49,f,h] (.nd .lf [7,i,g,a,e,c,n,h] .lf)) [7,i,g,a,e,m,f,h] (.nd (.nd .lf [7,i,g,w63,e,c,f,h] .lf) [7,i,g,w27,d,c,f,h] (.nd .lf [7,j,l,b,a,d,e,c] .lf)))

def t928 : BT := (.nd (.nd (.nd .lf [7,j,l,b,a,d,c,f] .lf) [7,j,l,b,a,e,c,f] (.nd .lf [7,j,l,b,d,e,c,f] .lf)) [7,j,b,w50,a,d,e,c] (.nd (.nd .lf [7,j,b,w50,a,d,e,f] .lf) [7,j,b,w50,a,d,c,f] (.nd .lf [7,j,b,w50,a,e,c,f] .lf)))

def t929 : BT := .nd t927 [7,j,l,b,a,d,e,f] t928

def t930 : BT := .nd t926 [7,i,g,a,d,e,n,h] t929

def t931 : BT := (.nd (.nd (.nd .lf [7,j,b,g,a,d,e,w48,h] .lf) [7,j,b,g,a,d,e,w35] (.nd .lf [7,j,b,g,a,d,w26,c] .lf)) [7,j,b,g,a,d,w26,c,h] (.nd (.nd .lf [7,j,b,g,a,d,w26,f] .lf) [7,j,b,g,a,d,c,w35] (.nd .lf [7,j,b,g,a,d,c,r] .lf)))

def t932 : BT := (.nd (.nd (.nd .lf [7,j,b,g,a,e,c,s] .lf) [7,j,b,g,a,c,f,r] (.nd .lf [7,j,b,g,d,e,c,s] .lf)) [7,j,b,g,d,c,f,r] (.nd (.nd .lf [7,j,b,a,d,e,w26,c] .lf) [7,j,b,a,d,e,w26,f] (.nd .lf [7,j,b,a,d,e,c,w35] .lf)))

def t933 : BT := .nd t931 [7,j,b,g,a,d,c,s] t932

def t934 : BT := (.nd (.nd (.nd .lf [7,j,b,a,d,e,c,w76] .lf) [7,j,b,a,d,e,f,w35] (.nd .lf [7,j,b,a,d,e,f,k] .lf)) [7,j,b,a,d,e,f,w76] (.nd (.nd .lf [7,j,b,a,d,e,w35] .lf) [7,j,b,a,d,e,w35,h] (.nd .lf [7,j,b,a,d,w26,c] .lf)))

def t935 : BT := (.nd (.nd (.nd .lf [7,j,b,a,d,w26,c,h] .lf) [7,j,b,a,d,w26,f] (.nd .lf [7,j,b,a,d,w26,f,h] .lf)) [7,j,b,a,d,q,c,h] (.nd (.nd .lf [7,j,b,a,d,c,f,w35] .lf) [7,j,b,a,d,c,f,k] (.nd .lf [7,j,b,a,d,c,f,w76] .lf)))

def t936 : BT := .nd t934 [7,j,b,a,d,w26,c,f] t935

def t937 : BT := .nd t933 [7,j,b,a,d,e,c,k] t936

def t938 : BT := .nd t930 [7,j,b,w50,d,e,c,f] t937

def t939 : BT := (.nd (.nd (.nd (.nd .lf [7,j,b,a,d,c,w35,h] .lf) [7,j,b,a,d,c,t,h] .lf) [7,j,b,a,e,w26,c,f] (.nd .lf [7,j,b,a,e,c,f,w35] .lf)) [7,j,b,a,e,c,f,k] (.nd (.nd .lf [7,j,b,a,e,c,f,w76] .lf) [7,j,b,a,e,c,t,h] (.nd .lf [7,j,b,a,q,c,f,h] .lf)))

def t940 : BT := (.nd (.nd (.nd .lf [7,j,b,d,e,c,f,w35] .lf) [7,j,b,d,e,c,f,k] (.nd .lf [7,j,b,d,e,c,f,w76] .lf)) [7,j,b,d,e,c,t,h] (.nd (.nd .lf [7,j,b,d,q,c,f,h] .lf) [7,j,g,a,d,e,w48,h] (.nd .lf [7,j,g,a,d,e,m,h] .lf)))

def t941 : BT := .nd t939 [7,j,b,d,e,w26,c,f] t940

def t942 : BT := (.nd (.nd (.nd .lf [7,j,g,a,d,e,n,h] .lf) [7,j,g,a,d,c,w35,h] (.nd .lf [7,j,g,a,d,w48,f,h] .lf)) [7,j,g,a,e,c,n,h] (.nd (.nd .lf [7,j,g,a,e,m,f,h] .lf) [7,j,g,w64,e,c,f,h] (.nd .lf [7,j,g,w27,d,c,f,h] .lf)))

def t943 : BT := (.nd (.nd (.nd .lf [7,l,b,g,a,d,e,c,h] .lf) [7,l,b,g,a,d,e,f] (.nd .lf [7,l,b,g,a,d,c,f] .lf)) [7,l,b,g,a,e,c,f] (.nd (.nd .lf [7,l,b,g,d,e,c,f] .lf) [7,l,b,a,d,e,c] (.nd .lf [7,l,b,a,d,e,c,f] .lf)))

def t944 : BT := .nd t942 [7,l,b,g,a,d,e,c] t943

def t945 : BT := .nd t941 [7,j,g,a,d,e,w35,h] t944

def t946 : BT := (.nd (.nd (.nd .lf [7,l,b,a,d,e,f] .lf) [7,l,b,a,d,e,f,h] (.nd .lf [7,l,b,a,d,c,f] .lf)) [7,l,b,a,d,c,f,h] (.nd (.nd .lf [7,l,b,a,e,c,f] .lf) [7,l,b,a,e,c,f,h] (.nd .lf [7,l,b,d,e,c,f] .lf)))

def t947 : BT := (.nd (.nd (.nd .lf [7,l,g,a,d,e,c,h] .lf) [7,l,g,a,d,e,f,h] (.nd .lf [7,l,g,a,d,c,f,h] .lf)) [7,l,g,a,e,c,f,h] (.nd (.nd .lf [7,l,g,d,e,c,f,h] .lf) [7,1024,b,g,e,c,f,h] (.nd .lf [7,2048,b,g,e,c,f,h] .lf)))

def t948 : BT := .nd t946 [7,l,b,d,e,c,f,h] t947

def t949 : BT := (.nd (.nd (.nd .lf [7,16384,b,g,a,d,c,h] .lf) [7,b,g,w69,a,d,e,c] (.nd .lf [7,b,g,w69,a,d,e,f] .lf)) [7,b,g,w69,a,d,c,f] (.nd (.nd .lf [7,b,g,w69,a,e,c,f] .lf) [7,b,g,w69,d,e,c,f] (.nd .lf [7,b,g,a,d,e,c,h] .lf)))

def t950 : BT := (.nd (.nd (.nd .lf [7,b,g,a,d,e,c,r] .lf) [7,b,g,a,d,e,c,s] (.nd .lf [7,b,g,a,d,e,c,k] .lf)) [7,b,g,a,d,e,w48,h] (.nd (.nd .lf [7,b,g,a,d,e,w49,h] .lf) [7,b,g,a,d,e,m,h] (.nd .lf [7,b,g,a,d,e,z,h] .lf)))

def t951 : BT := .nd t949 [7,b,g,a,d,e,c,w47] t950

def t952 : BT := .nd t948 [7,4096,b,g,a,d,c,h] t951

def t953 : BT := .nd t945 [7,l,b,a,d,e,c,h] t952

def t954 : BT := .nd t938 [7,j,b,a,d,c,w35] t953

def t955 : BT := .nd t923 [7,i,b,a,d,c,w36,h] t954

def t956 : BT := (.nd (.nd (.nd (.nd .lf [7,b,g,a,d,e,w34,h] .lf) [7,b,g,a,d,e,w54,h] .lf) [7,b,g,a,d,e,f,h] (.nd .lf [7,b,g,a,d,e,f,w47] .lf)) [7,b,g,a,d,e,f,r] (.nd (.nd .lf [7,b,g,a,d,e,f,s] .lf) [7,b,g,a,d,e,f,k] (.nd .lf [7,b,g,a,d,e,w35,h] .lf)))

def t957 : BT := (.nd (.nd (.nd .lf [7,b,g,a,d,e,n,h] .lf) [7,b,g,a,d,e,w30,h] (.nd .lf [7,b,g,a,d,e,w28,h] .lf)) [7,b,g,a,d,e,w32,h] (.nd (.nd .lf [7,b,g,a,d,e,w43,h] .lf) [7,b,g,a,d,w26,c,h] (.nd .lf [7,b,g,a,d,w26,f,h] .lf)))

def t958 : BT := .nd t956 [7,b,g,a,d,e,w36,h] t957

def t959 : BT := (.nd (.nd (.nd .lf [7,b,g,a,d,w25,f,h] .lf) [7,b,g,a,d,q,c,h] (.nd .lf [7,b,g,a,d,w,c,h] .lf)) [7,b,g,a,d,w,f,h] (.nd (.nd .lf [7,b,g,a,d,w33,c,h] .lf) [7,b,g,a,d,w33,f,h] (.nd .lf [7,b,g,a,d,c,w34,h] .lf)))

def t960 : BT := (.nd (.nd (.nd .lf [7,b,g,a,d,c,f,h] .lf) [7,b,g,a,d,c,f,w47] (.nd .lf [7,b,g,a,d,c,f,r] .lf)) [7,b,g,a,d,c,f,s] (.nd (.nd .lf [7,b,g,a,d,c,f,k] .lf) [7,b,g,a,d,c,w35,h] (.nd .lf [7,b,g,a,d,c,w36,h] .lf)))

def t961 : BT := .nd t959 [7,b,g,a,d,c,w54,h] t960

def t962 : BT := .nd t958 [7,b,g,a,d,w25,c,h] t961

def t963 : BT := (.nd (.nd (.nd .lf [7,b,g,a,d,c,w30,h] .lf) [7,b,g,a,d,c,w28,h] (.nd .lf [7,b,g,a,d,c,w29,h] .lf)) [7,b,g,a,d,c,w52,h] (.nd (.nd .lf [7,b,g,a,d,c,h,r] .lf) [7,b,g,a,d,c,h,s] (.nd .lf [7,b,g,a,d,c,r] .lf)))

def t964 : BT := (.nd (.nd (.nd .lf [7,b,g,a,d,w48,f,h] .lf) [7,b,g,a,d,w49,f,h] (.nd .lf [7,b,g,a,d,z,f,h] .lf)) [7,b,g,a,d,x,f,h] (.nd (.nd .lf [7,b,g,a,d,f,w32,h] .lf) [7,b,g,a,d,f,w43,h] (.nd .lf [7,b,g,a,d,f,w29,h] .lf)))

def t965 : BT := .nd t963 [7,b,g,a,d,c,s] t964

def t966 : BT := (.nd (.nd (.nd .lf [7,b,g,a,o,e,c,h] .lf) [7,b,g,a,o,e,f,h] (.nd .lf [7,b,g,a,w39,e,c,h] .lf)) [7,b,g,a,w39,c,f,h] (.nd (.nd .lf [7,b,g,a,y,e,c,h] .lf) [7,b,g,a,y,e,f,h] (.nd .lf [7,b,g,a,y,c,f,h] .lf)))

def t967 : BT := (.nd (.nd (.nd .lf [7,b,g,a,e,w33,f,h] .lf) [7,b,g,a,e,c,x,h] (.nd .lf [7,b,g,a,e,c,w54,h] .lf)) [7,b,g,a,e,c,f,h] (.nd (.nd .lf [7,b,g,a,e,c,f,w47] .lf) [7,b,g,a,e,c,f,r] (.nd .lf [7,b,g,a,e,c,f,s] .lf)))

def t968 : BT := .nd t966 [7,b,g,a,e,w33,c,h] t967

def t969 : BT := .nd t965 [7,b,g,a,d,f,w52,h] t968

def t970 : BT := .nd t962 [7,b,g,a,d,c,t,h] t969

def t971 : BT := (.nd (.nd (.nd (.nd .lf [7,b,g,a,e,c,n,h] .lf) [7,b,g,a,e,c,t,h] .lf) [7,b,g,a,e,c,w30,h] (.nd .lf [7,b,g,a,e,c,w32,h] .lf)) [7,b,g,a,e,c,w29,h] (.nd (.nd .lf [7,b,g,a,e,c,w44,h] .lf) [7,b,g,a,e,c,h,w38] (.nd .lf [7,b,g,a,e,c,h,s] .lf)))

def t972 : BT := (.nd (.nd (.nd .lf [7,b,g,a,e,m,f,h] .lf) [7,b,g,a,e,z,f,h] (.nd .lf [7,b,g,a,e,w34,f,h] .lf)) [7,b,g,a,e,f,w28,h] (.nd (.nd .lf [7,b,g,a,e,f,w43,h] .lf) [7,b,g,a,e,f,w29,h] (.nd .lf [7,b,g,a,e,f,w44,h] .lf)))

def t973 : BT := .nd t971 [7,b,g,a,e,c,s] t972

def t974 : BT := (.nd (.nd (.nd .lf [7,b,g,a,w,c,f,h] .lf) [7,b,g,a,c,x,f,h] (.nd .lf [7,b,g,a,c,w34,f,h] .lf)) [7,b,g,a,c,f,w28,h] (.nd (.nd .lf [7,b,g,a,c,f,w32,h] .lf) [7,b,g,a,c,f,w52,h] (.nd .lf [7,b,g,a,c,f,w44,h] .lf)))

def t975 : BT := (.nd (.nd (.nd .lf [7,b,g,a,c,f,h,r] .lf) [7,b,g,a,c,f,r] (.nd .lf [7,b,g,w64,e,c,f,h] .lf)) [7,b,g,w63,e,c,f,h] (.nd (.nd .lf [7,b,g,w27,d,c,f,h] .lf) [7,b,g,w41,d,e,c,h] (.nd .lf [7,b,g,w41,d,c,f,h] .lf)))

def t976 : BT := .nd t974 [7,b,g,a,c,f,h,w38] t975

def t977 : BT := .nd t973 [7,b,g,a,q,c,f,h] t976

def t978 : BT := (.nd (.nd (.nd .lf [7,b,g,d,y,e,c,h] .lf) [7,b,g,d,y,e,f,h] (.nd .lf [7,b,g,d,y,c,f,h] .lf)) [7,b,g,d,e,w,c,h] (.nd (.nd .lf [7,b,g,d,e,w,f,h] .lf) [7,b,g,d,e,c,z,h] (.nd .lf [7,b,g,d,e,c,w54,h] .lf)))

def t979 : BT := (.nd (.nd (.nd .lf [7,b,g,d,e,c,f,w47] .lf) [7,b,g,d,e,c,f,r] (.nd .lf [7,b,g,d,e,c,f,s] .lf)) [7,b,g,d,e,c,f,k] (.nd (.nd .lf [7,b,g,d,e,c,t,h] .lf) [7,b,g,d,e,c,w28,h] (.nd .lf [7,b,g,d,e,c,w32,h] .lf)))

def t980 : BT := .nd t978 [7,b,g,d,e,c,f,h] t979

def t981 : BT := (.nd (.nd (.nd .lf [7,b,g,d,e,c,w40,h] .lf) [7,b,g,d,e,c,h,w42] (.nd .lf [7,b,g,d,e,c,h,s] .lf)) [7,b,g,d,e,c,s] (.nd (.nd .lf [7,b,g,d,e,x,f,h] .lf) [7,b,g,d,e,w34,f,h] (.nd .lf [7,b,g,d,e,f,w30,h] .lf)))

def t982 : BT := (.nd (.nd (.nd .lf [7,b,g,d,e,f,w29,h] .lf) [7,b,g,d,e,f,w40,h] (.nd .lf [7,b,g,d,4357252,c,f,h] .lf)) [7,b,g,d,q,c,f,h] (.nd (.nd .lf [7,b,g,d,w33,c,f,h] .lf) [7,b,g,d,c,z,f,h] (.nd .lf [7,b,g,d,c,w34,f,h] .lf)))

def t983 : BT := .nd t981 [7,b,g,d,e,f,w43,h] t982

def t984 : BT := .nd t980 [7,b,g,d,e,c,w29,h] t983

def t985 : BT := .nd t977 [7,b,g,w41,e,c,f,h] t984

def t986 : BT := .nd t970 [7,b,g,a,e,c,f,k] t985

def t987 : BT := (.nd (.nd (.nd (.nd .lf [7,b,g,d,c,f,w32,h] .lf) [7,b,g,d,c,f,w52,h] .lf) [7,b,g,d,c,f,w40,h] (.nd .lf [7,b,g,d,c,f,h,w42] .lf)) [7,b,g,d,c,f,h,r] (.nd (.nd .lf [7,b,g,d,c,f,r] .lf) [7,b,g,w86,e,c,f,h] (.nd .lf [7,b,g,w87,e,c,f,h] .lf)))

def t988 : BT := (.nd (.nd (.nd .lf [7,b,g,e,w,c,f,h] .lf) [7,b,g,e,w33,c,f,h] (.nd .lf [7,b,g,e,c,z,f,h] .lf)) [7,b,g,e,c,x,f,h] (.nd (.nd .lf [7,b,g,e,c,f,w30,h] .lf) [7,b,g,e,c,f,w28,h] (.nd .lf [7,b,g,e,c,f,w44,h] .lf)))

def t989 : BT := .nd t987 [7,b,g,w39,e,c,f,h] t988

def t990 : BT := (.nd (.nd (.nd .lf [7,b,g,e,c,f,h,w42] .lf) [7,b,g,e,c,f,h,w38] (.nd .lf [7,b,w46,a,d,e,c,h] .lf)) [7,b,w46,a,d,e,f,h] (.nd (.nd .lf [7,b,w46,a,d,c,f,h] .lf) [7,b,w46,a,e,c,f,h] (.nd .lf [7,b,w46,d,e,c,f,h] .lf)))

def t991 : BT := (.nd (.nd (.nd .lf [7,b,a,d,e,q,f,h] .lf) [7,b,a,d,e,c,f,k] (.nd .lf [7,b,a,d,e,c,t,h] .lf)) [7,b,a,d,e,c,h,w70] (.nd (.nd .lf [7,b,a,d,e,c,h,k] .lf) [7,b,a,d,e,c,k] (.nd .lf [7,b,a,d,e,f,t,h] .lf)))

def t992 : BT := .nd t990 [7,b,a,d,e,q,c,h] t991

def t993 : BT := .nd t989 [7,b,g,e,c,f,w40,h] t992

def t994 : BT := (.nd (.nd (.nd .lf [7,b,a,d,e,f,h,k] .lf) [7,b,a,d,e,f,k] (.nd .lf [7,b,a,d,q,c,f,h] .lf)) [7,b,a,d,q,c,h] (.nd (.nd .lf [7,b,a,d,c,f,t,h] .lf) [7,b,a,d,c,f,h,w70] (.nd .lf [7,b,a,d,c,f,h,k] .lf)))

def t995 : BT := (.nd (.nd (.nd .lf [7,b,a,d,c,t,h] .lf) [7,b,a,e,q,c,f,h] (.nd .lf [7,b,a,e,c,f,t,h] .lf)) [7,b,a,e,c,f,h,w70] (.nd (.nd .lf [7,b,a,e,c,f,h,k] .lf) [7,b,a,e,c,f,k] (.nd .lf [7,b,a,e,c,t,h] .lf)))

def t996 : BT := .nd t994 [7,b,a,d,c,f,k] t995

def t997 : BT := (.nd (.nd (.nd .lf [7,b,d,e,q,c,f,h] .lf) [7,b,d,e,c,f,t,h] (.nd .lf [7,b,d,e,c,f,h,w70] .lf)) [7,b,d,e,c,f,h,k] (.nd (.nd .lf [7,b,d,e,c,f,k] .lf) [7,b,d,e,c,t,h] (.nd .lf [7,b,d,q,c,f,h] .lf)))

def t998 : BT := (.nd (.nd (.nd .lf [7,g,w46,a,d,e,f,h] .lf) [7,g,w46,a,d,c,f,h] (.nd .lf [7,g,w46,a,e,c,f,h] .lf)) [7,g,w46,d,e,c,f,h] (.nd (.nd .lf [7,g,a,w27,d,e,c,h] .lf) [7,g,a,w27,d,e,f,h] (.nd .lf [7,g,a,w27,d,c,f,h] .lf)))

def t999 : BT := .nd t997 [7,g,w46,a,d,e,c,h] t998

def t1000 : BT := .nd t996 [7,b,a,q,c,f,h] t999

def t1001 : BT := .nd t993 [7,b,a,d,e,f,h,w70] t1000

def t1002 : BT := (.nd (.nd (.nd (.nd .lf [7,g,a,d,e,c,m,h] .lf) [7,g,a,d,e,c,n,h] .lf) [7,g,a,d,e,c,h,w47] (.nd .lf [7,g,a,d,e,c,h,w45] .lf)) [7,g,a,d,e,m,f,h] (.nd (.nd .lf [7,g,a,d,e,m,h] .lf) [7,g,a,d,e,f,n,h] (.nd .lf [7,g,a,d,e,f,h,w47] .lf)))

def t1003 : BT := (.nd (.nd (.nd .lf [7,g,a,d,e,n,h] .lf) [7,g,a,d,c,m,f,h] (.nd .lf [7,g,a,d,c,f,n,h] .lf)) [7,g,a,d,c,f,h,w47] (.nd (.nd .lf [7,g,a,d,c,f,h,w45] .lf) [7,g,a,e,c,m,f,h] (.nd .lf [7,g,a,e,c,f,n,h] .lf)))

def t1004 : BT := .nd t1002 [7,g,a,d,e,f,h,w45] t1003

def t1005 : BT := (.nd (.nd (.nd .lf [7,g,a,e,c,f,h,w45] .lf) [7,g,a,e,c,n,h] (.nd .lf [7,g,a,e,m,f,h] .lf)) [7,g,w27,d,e,c,f,h] (.nd (.nd .lf [7,g,w27,d,c,f,h] .lf) [7,g,d,e,c,m,f,h] (.nd .lf [7,g,d,e,c,f,n,h] .lf)))

def t1006 : BT := (.nd (.nd (.nd .lf [7,g,d,e,c,f,h,w45] .lf) [8,i,j,b,g,a,d,e,c] (.nd .lf [8,i,j,b,g,a,d,e,c,h] .lf)) [8,i,j,b,g,a,d,e,f] (.nd (.nd .lf [8,i,j,b,g,a,d,c,f] .lf) [8,i,j,b,g,a,e,c,f] (.nd .lf [8,i,j,b,g,d,e,c,f] .lf)))

def t1007 : BT := .nd t1005 [7,g,d,e,c,f,h,w47] t1006

def t1008 : BT := .nd t1004 [7,g,a,e,c,f,h,w47] t1007

def t1009 : BT := (.nd (.nd (.nd .lf [8,i,j,b,a,d,e,c,f] .lf) [8,i,j,b,a,d,e,c,h] (.nd .lf [8,i,j,b,a,d,e,f] .lf)) [8,i,j,b,a,d,e,f,h] (.nd (.nd .lf [8,i,j,b,a,d,c,f] .lf) [8,i,j,b,a,d,c,f,h] (.nd .lf [8,i,j,b,a,e,c,f] .lf)))

def t1010 : BT := (.nd (.nd (.nd .lf [8,i,j,b,d,e,c,f] .lf) [8,i,j,b,d,e,c,f,h] (.nd .lf [8,i,j,g,a,d,e,c,h] .lf)) [8,i,j,g,a,d,e,f,h] (.nd (.nd .lf [8,i,j,g,a,d,c,f,h] .lf) [8,i,j,g,a,e,c,f,h] (.nd .lf [8,i,j,g,d,e,c,f,h] .lf)))

def t1011 : BT := .nd t1009 [8,i,j,b,a,e,c,f,h] t1010

def t1012 : BT := (.nd (.nd (.nd .lf [8,i,b,g,a,d,e,f,h] .lf) [8,i,b,g,a,d,c,f,h] (.nd .lf [8,i,b,g,a,e,c,f,h] .lf)) [8,i,b,g,d,e,c,f,h] (.nd (.nd .lf [8,j,b,g,a,d,e,c,h] .lf) [8,j,b,g,a,d,e,f,h] (.nd .lf [8,j,b,g,a,d,c,f,h] .lf)))

def t1013 : BT := (.nd (.nd (.nd .lf [8,j,b,g,d,e,c,f,h] .lf) [8,b,g,a,d,e,c,f,h] (.nd .lf [8,b,g,a,d,e,c,h] .lf)) [8,b,g,a,d,e,f,h] (.nd (.nd .lf [8,b,g,a,d,c,f,h] .lf) [8,b,g,a,e,c,f,h] (.nd .lf [8,b,g,d,e,c,f,h] .lf)))

def t1014 : BT := .nd t1012 [8,j,b,g,a,e,c,f,h] t1013

def t1015 : BT := .nd t1011 [8,i,b,g,a,d,e,c,h] t1014

def t1016 : BT := .nd t1008 [8,i,j,b,a,d,e,c] t1015

def t1017 : BT := .nd t1001 [7,g,a,w27,e,c,f,h] t1016

def t1018 : BT := .nd t986 [7,b,g,d,c,f,w30,h] t1017

def t1019 : BT := .nd t955 [7,b,g,a,d,e,x,h] t1018

def t1020 : BT := .nd t892 [7,i,j,b,d,e,c,w42] t1019

def t1021 : BT := .nd t765 [6,b,d,e,c,v] t1020

def t1022 : BT := .nd t510 [6,i,b,d,c,f,u] t1021

def chk (k : List ℕ) := stepOK M_ Y_ PD_ PM_ G_ t1022 k []

set_option maxRecDepth 100000 in
theorem h0 : treeTest chk t0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : treeTest chk t1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2 : treeTest chk t2 = true := treeTest_node (by decide +kernel) h0 h1

set_option maxRecDepth 100000 in
theorem h3 : treeTest chk t3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h4 : treeTest chk t4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h5 : treeTest chk t5 = true := treeTest_node (by decide +kernel) h3 h4

set_option maxRecDepth 100000 in
theorem h6 : treeTest chk t6 = true := treeTest_node (by decide +kernel) h2 h5

set_option maxRecDepth 100000 in
theorem h7 : treeTest chk t7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h8 : treeTest chk t8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h9 : treeTest chk t9 = true := treeTest_node (by decide +kernel) h7 h8

set_option maxRecDepth 100000 in
theorem h10 : treeTest chk t10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h11 : treeTest chk t11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h12 : treeTest chk t12 = true := treeTest_node (by decide +kernel) h10 h11

set_option maxRecDepth 100000 in
theorem h13 : treeTest chk t13 = true := treeTest_node (by decide +kernel) h9 h12

set_option maxRecDepth 100000 in
theorem h14 : treeTest chk t14 = true := treeTest_node (by decide +kernel) h6 h13

set_option maxRecDepth 100000 in
theorem h15 : treeTest chk t15 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h16 : treeTest chk t16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h17 : treeTest chk t17 = true := treeTest_node (by decide +kernel) h15 h16

set_option maxRecDepth 100000 in
theorem h18 : treeTest chk t18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h19 : treeTest chk t19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h20 : treeTest chk t20 = true := treeTest_node (by decide +kernel) h18 h19

set_option maxRecDepth 100000 in
theorem h21 : treeTest chk t21 = true := treeTest_node (by decide +kernel) h17 h20

set_option maxRecDepth 100000 in
theorem h22 : treeTest chk t22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h23 : treeTest chk t23 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h24 : treeTest chk t24 = true := treeTest_node (by decide +kernel) h22 h23

set_option maxRecDepth 100000 in
theorem h25 : treeTest chk t25 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h26 : treeTest chk t26 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h27 : treeTest chk t27 = true := treeTest_node (by decide +kernel) h25 h26

set_option maxRecDepth 100000 in
theorem h28 : treeTest chk t28 = true := treeTest_node (by decide +kernel) h24 h27

set_option maxRecDepth 100000 in
theorem h29 : treeTest chk t29 = true := treeTest_node (by decide +kernel) h21 h28

set_option maxRecDepth 100000 in
theorem h30 : treeTest chk t30 = true := treeTest_node (by decide +kernel) h14 h29

set_option maxRecDepth 100000 in
theorem h31 : treeTest chk t31 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h32 : treeTest chk t32 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h33 : treeTest chk t33 = true := treeTest_node (by decide +kernel) h31 h32

set_option maxRecDepth 100000 in
theorem h34 : treeTest chk t34 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h35 : treeTest chk t35 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h36 : treeTest chk t36 = true := treeTest_node (by decide +kernel) h34 h35

set_option maxRecDepth 100000 in
theorem h37 : treeTest chk t37 = true := treeTest_node (by decide +kernel) h33 h36

set_option maxRecDepth 100000 in
theorem h38 : treeTest chk t38 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h39 : treeTest chk t39 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h40 : treeTest chk t40 = true := treeTest_node (by decide +kernel) h38 h39

set_option maxRecDepth 100000 in
theorem h41 : treeTest chk t41 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h42 : treeTest chk t42 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h43 : treeTest chk t43 = true := treeTest_node (by decide +kernel) h41 h42

set_option maxRecDepth 100000 in
theorem h44 : treeTest chk t44 = true := treeTest_node (by decide +kernel) h40 h43

set_option maxRecDepth 100000 in
theorem h45 : treeTest chk t45 = true := treeTest_node (by decide +kernel) h37 h44

set_option maxRecDepth 100000 in
theorem h46 : treeTest chk t46 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h47 : treeTest chk t47 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h48 : treeTest chk t48 = true := treeTest_node (by decide +kernel) h46 h47

set_option maxRecDepth 100000 in
theorem h49 : treeTest chk t49 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h50 : treeTest chk t50 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h51 : treeTest chk t51 = true := treeTest_node (by decide +kernel) h49 h50

set_option maxRecDepth 100000 in
theorem h52 : treeTest chk t52 = true := treeTest_node (by decide +kernel) h48 h51

set_option maxRecDepth 100000 in
theorem h53 : treeTest chk t53 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h54 : treeTest chk t54 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h55 : treeTest chk t55 = true := treeTest_node (by decide +kernel) h53 h54

set_option maxRecDepth 100000 in
theorem h56 : treeTest chk t56 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h57 : treeTest chk t57 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h58 : treeTest chk t58 = true := treeTest_node (by decide +kernel) h56 h57

set_option maxRecDepth 100000 in
theorem h59 : treeTest chk t59 = true := treeTest_node (by decide +kernel) h55 h58

set_option maxRecDepth 100000 in
theorem h60 : treeTest chk t60 = true := treeTest_node (by decide +kernel) h52 h59

set_option maxRecDepth 100000 in
theorem h61 : treeTest chk t61 = true := treeTest_node (by decide +kernel) h45 h60

set_option maxRecDepth 100000 in
theorem h62 : treeTest chk t62 = true := treeTest_node (by decide +kernel) h30 h61

set_option maxRecDepth 100000 in
theorem h63 : treeTest chk t63 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h64 : treeTest chk t64 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h65 : treeTest chk t65 = true := treeTest_node (by decide +kernel) h63 h64

set_option maxRecDepth 100000 in
theorem h66 : treeTest chk t66 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h67 : treeTest chk t67 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h68 : treeTest chk t68 = true := treeTest_node (by decide +kernel) h66 h67

set_option maxRecDepth 100000 in
theorem h69 : treeTest chk t69 = true := treeTest_node (by decide +kernel) h65 h68

set_option maxRecDepth 100000 in
theorem h70 : treeTest chk t70 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h71 : treeTest chk t71 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h72 : treeTest chk t72 = true := treeTest_node (by decide +kernel) h70 h71

set_option maxRecDepth 100000 in
theorem h73 : treeTest chk t73 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h74 : treeTest chk t74 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h75 : treeTest chk t75 = true := treeTest_node (by decide +kernel) h73 h74

set_option maxRecDepth 100000 in
theorem h76 : treeTest chk t76 = true := treeTest_node (by decide +kernel) h72 h75

set_option maxRecDepth 100000 in
theorem h77 : treeTest chk t77 = true := treeTest_node (by decide +kernel) h69 h76

set_option maxRecDepth 100000 in
theorem h78 : treeTest chk t78 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h79 : treeTest chk t79 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h80 : treeTest chk t80 = true := treeTest_node (by decide +kernel) h78 h79

set_option maxRecDepth 100000 in
theorem h81 : treeTest chk t81 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h82 : treeTest chk t82 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h83 : treeTest chk t83 = true := treeTest_node (by decide +kernel) h81 h82

set_option maxRecDepth 100000 in
theorem h84 : treeTest chk t84 = true := treeTest_node (by decide +kernel) h80 h83

set_option maxRecDepth 100000 in
theorem h85 : treeTest chk t85 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h86 : treeTest chk t86 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h87 : treeTest chk t87 = true := treeTest_node (by decide +kernel) h85 h86

set_option maxRecDepth 100000 in
theorem h88 : treeTest chk t88 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h89 : treeTest chk t89 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h90 : treeTest chk t90 = true := treeTest_node (by decide +kernel) h88 h89

set_option maxRecDepth 100000 in
theorem h91 : treeTest chk t91 = true := treeTest_node (by decide +kernel) h87 h90

set_option maxRecDepth 100000 in
theorem h92 : treeTest chk t92 = true := treeTest_node (by decide +kernel) h84 h91

set_option maxRecDepth 100000 in
theorem h93 : treeTest chk t93 = true := treeTest_node (by decide +kernel) h77 h92

set_option maxRecDepth 100000 in
theorem h94 : treeTest chk t94 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h95 : treeTest chk t95 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h96 : treeTest chk t96 = true := treeTest_node (by decide +kernel) h94 h95

set_option maxRecDepth 100000 in
theorem h97 : treeTest chk t97 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h98 : treeTest chk t98 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h99 : treeTest chk t99 = true := treeTest_node (by decide +kernel) h97 h98

set_option maxRecDepth 100000 in
theorem h100 : treeTest chk t100 = true := treeTest_node (by decide +kernel) h96 h99

set_option maxRecDepth 100000 in
theorem h101 : treeTest chk t101 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h102 : treeTest chk t102 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h103 : treeTest chk t103 = true := treeTest_node (by decide +kernel) h101 h102

set_option maxRecDepth 100000 in
theorem h104 : treeTest chk t104 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h105 : treeTest chk t105 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h106 : treeTest chk t106 = true := treeTest_node (by decide +kernel) h104 h105

set_option maxRecDepth 100000 in
theorem h107 : treeTest chk t107 = true := treeTest_node (by decide +kernel) h103 h106

set_option maxRecDepth 100000 in
theorem h108 : treeTest chk t108 = true := treeTest_node (by decide +kernel) h100 h107

set_option maxRecDepth 100000 in
theorem h109 : treeTest chk t109 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h110 : treeTest chk t110 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h111 : treeTest chk t111 = true := treeTest_node (by decide +kernel) h109 h110

set_option maxRecDepth 100000 in
theorem h112 : treeTest chk t112 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h113 : treeTest chk t113 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h114 : treeTest chk t114 = true := treeTest_node (by decide +kernel) h112 h113

set_option maxRecDepth 100000 in
theorem h115 : treeTest chk t115 = true := treeTest_node (by decide +kernel) h111 h114

set_option maxRecDepth 100000 in
theorem h116 : treeTest chk t116 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h117 : treeTest chk t117 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h118 : treeTest chk t118 = true := treeTest_node (by decide +kernel) h116 h117

set_option maxRecDepth 100000 in
theorem h119 : treeTest chk t119 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h120 : treeTest chk t120 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h121 : treeTest chk t121 = true := treeTest_node (by decide +kernel) h119 h120

set_option maxRecDepth 100000 in
theorem h122 : treeTest chk t122 = true := treeTest_node (by decide +kernel) h118 h121

set_option maxRecDepth 100000 in
theorem h123 : treeTest chk t123 = true := treeTest_node (by decide +kernel) h115 h122

set_option maxRecDepth 100000 in
theorem h124 : treeTest chk t124 = true := treeTest_node (by decide +kernel) h108 h123

set_option maxRecDepth 100000 in
theorem h125 : treeTest chk t125 = true := treeTest_node (by decide +kernel) h93 h124

set_option maxRecDepth 100000 in
theorem h126 : treeTest chk t126 = true := treeTest_node (by decide +kernel) h62 h125

set_option maxRecDepth 100000 in
theorem h127 : treeTest chk t127 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h128 : treeTest chk t128 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h129 : treeTest chk t129 = true := treeTest_node (by decide +kernel) h127 h128

set_option maxRecDepth 100000 in
theorem h130 : treeTest chk t130 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h131 : treeTest chk t131 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h132 : treeTest chk t132 = true := treeTest_node (by decide +kernel) h130 h131

set_option maxRecDepth 100000 in
theorem h133 : treeTest chk t133 = true := treeTest_node (by decide +kernel) h129 h132

set_option maxRecDepth 100000 in
theorem h134 : treeTest chk t134 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h135 : treeTest chk t135 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h136 : treeTest chk t136 = true := treeTest_node (by decide +kernel) h134 h135

set_option maxRecDepth 100000 in
theorem h137 : treeTest chk t137 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h138 : treeTest chk t138 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h139 : treeTest chk t139 = true := treeTest_node (by decide +kernel) h137 h138

set_option maxRecDepth 100000 in
theorem h140 : treeTest chk t140 = true := treeTest_node (by decide +kernel) h136 h139

set_option maxRecDepth 100000 in
theorem h141 : treeTest chk t141 = true := treeTest_node (by decide +kernel) h133 h140

set_option maxRecDepth 100000 in
theorem h142 : treeTest chk t142 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h143 : treeTest chk t143 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h144 : treeTest chk t144 = true := treeTest_node (by decide +kernel) h142 h143

set_option maxRecDepth 100000 in
theorem h145 : treeTest chk t145 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h146 : treeTest chk t146 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h147 : treeTest chk t147 = true := treeTest_node (by decide +kernel) h145 h146

set_option maxRecDepth 100000 in
theorem h148 : treeTest chk t148 = true := treeTest_node (by decide +kernel) h144 h147

set_option maxRecDepth 100000 in
theorem h149 : treeTest chk t149 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h150 : treeTest chk t150 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h151 : treeTest chk t151 = true := treeTest_node (by decide +kernel) h149 h150

set_option maxRecDepth 100000 in
theorem h152 : treeTest chk t152 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h153 : treeTest chk t153 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h154 : treeTest chk t154 = true := treeTest_node (by decide +kernel) h152 h153

set_option maxRecDepth 100000 in
theorem h155 : treeTest chk t155 = true := treeTest_node (by decide +kernel) h151 h154

set_option maxRecDepth 100000 in
theorem h156 : treeTest chk t156 = true := treeTest_node (by decide +kernel) h148 h155

set_option maxRecDepth 100000 in
theorem h157 : treeTest chk t157 = true := treeTest_node (by decide +kernel) h141 h156

set_option maxRecDepth 100000 in
theorem h158 : treeTest chk t158 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h159 : treeTest chk t159 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h160 : treeTest chk t160 = true := treeTest_node (by decide +kernel) h158 h159

set_option maxRecDepth 100000 in
theorem h161 : treeTest chk t161 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h162 : treeTest chk t162 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h163 : treeTest chk t163 = true := treeTest_node (by decide +kernel) h161 h162

set_option maxRecDepth 100000 in
theorem h164 : treeTest chk t164 = true := treeTest_node (by decide +kernel) h160 h163

set_option maxRecDepth 100000 in
theorem h165 : treeTest chk t165 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h166 : treeTest chk t166 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h167 : treeTest chk t167 = true := treeTest_node (by decide +kernel) h165 h166

set_option maxRecDepth 100000 in
theorem h168 : treeTest chk t168 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h169 : treeTest chk t169 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h170 : treeTest chk t170 = true := treeTest_node (by decide +kernel) h168 h169

set_option maxRecDepth 100000 in
theorem h171 : treeTest chk t171 = true := treeTest_node (by decide +kernel) h167 h170

set_option maxRecDepth 100000 in
theorem h172 : treeTest chk t172 = true := treeTest_node (by decide +kernel) h164 h171

set_option maxRecDepth 100000 in
theorem h173 : treeTest chk t173 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h174 : treeTest chk t174 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h175 : treeTest chk t175 = true := treeTest_node (by decide +kernel) h173 h174

set_option maxRecDepth 100000 in
theorem h176 : treeTest chk t176 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h177 : treeTest chk t177 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h178 : treeTest chk t178 = true := treeTest_node (by decide +kernel) h176 h177

set_option maxRecDepth 100000 in
theorem h179 : treeTest chk t179 = true := treeTest_node (by decide +kernel) h175 h178

set_option maxRecDepth 100000 in
theorem h180 : treeTest chk t180 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h181 : treeTest chk t181 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h182 : treeTest chk t182 = true := treeTest_node (by decide +kernel) h180 h181

set_option maxRecDepth 100000 in
theorem h183 : treeTest chk t183 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h184 : treeTest chk t184 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h185 : treeTest chk t185 = true := treeTest_node (by decide +kernel) h183 h184

set_option maxRecDepth 100000 in
theorem h186 : treeTest chk t186 = true := treeTest_node (by decide +kernel) h182 h185

set_option maxRecDepth 100000 in
theorem h187 : treeTest chk t187 = true := treeTest_node (by decide +kernel) h179 h186

set_option maxRecDepth 100000 in
theorem h188 : treeTest chk t188 = true := treeTest_node (by decide +kernel) h172 h187

set_option maxRecDepth 100000 in
theorem h189 : treeTest chk t189 = true := treeTest_node (by decide +kernel) h157 h188

set_option maxRecDepth 100000 in
theorem h190 : treeTest chk t190 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h191 : treeTest chk t191 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h192 : treeTest chk t192 = true := treeTest_node (by decide +kernel) h190 h191

set_option maxRecDepth 100000 in
theorem h193 : treeTest chk t193 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h194 : treeTest chk t194 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h195 : treeTest chk t195 = true := treeTest_node (by decide +kernel) h193 h194

set_option maxRecDepth 100000 in
theorem h196 : treeTest chk t196 = true := treeTest_node (by decide +kernel) h192 h195

set_option maxRecDepth 100000 in
theorem h197 : treeTest chk t197 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h198 : treeTest chk t198 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h199 : treeTest chk t199 = true := treeTest_node (by decide +kernel) h197 h198

set_option maxRecDepth 100000 in
theorem h200 : treeTest chk t200 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h201 : treeTest chk t201 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h202 : treeTest chk t202 = true := treeTest_node (by decide +kernel) h200 h201

set_option maxRecDepth 100000 in
theorem h203 : treeTest chk t203 = true := treeTest_node (by decide +kernel) h199 h202

set_option maxRecDepth 100000 in
theorem h204 : treeTest chk t204 = true := treeTest_node (by decide +kernel) h196 h203

set_option maxRecDepth 100000 in
theorem h205 : treeTest chk t205 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h206 : treeTest chk t206 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h207 : treeTest chk t207 = true := treeTest_node (by decide +kernel) h205 h206

set_option maxRecDepth 100000 in
theorem h208 : treeTest chk t208 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h209 : treeTest chk t209 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h210 : treeTest chk t210 = true := treeTest_node (by decide +kernel) h208 h209

set_option maxRecDepth 100000 in
theorem h211 : treeTest chk t211 = true := treeTest_node (by decide +kernel) h207 h210

set_option maxRecDepth 100000 in
theorem h212 : treeTest chk t212 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h213 : treeTest chk t213 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h214 : treeTest chk t214 = true := treeTest_node (by decide +kernel) h212 h213

set_option maxRecDepth 100000 in
theorem h215 : treeTest chk t215 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h216 : treeTest chk t216 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h217 : treeTest chk t217 = true := treeTest_node (by decide +kernel) h215 h216

set_option maxRecDepth 100000 in
theorem h218 : treeTest chk t218 = true := treeTest_node (by decide +kernel) h214 h217

set_option maxRecDepth 100000 in
theorem h219 : treeTest chk t219 = true := treeTest_node (by decide +kernel) h211 h218

set_option maxRecDepth 100000 in
theorem h220 : treeTest chk t220 = true := treeTest_node (by decide +kernel) h204 h219

set_option maxRecDepth 100000 in
theorem h221 : treeTest chk t221 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h222 : treeTest chk t222 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h223 : treeTest chk t223 = true := treeTest_node (by decide +kernel) h221 h222

set_option maxRecDepth 100000 in
theorem h224 : treeTest chk t224 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h225 : treeTest chk t225 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h226 : treeTest chk t226 = true := treeTest_node (by decide +kernel) h224 h225

set_option maxRecDepth 100000 in
theorem h227 : treeTest chk t227 = true := treeTest_node (by decide +kernel) h223 h226

set_option maxRecDepth 100000 in
theorem h228 : treeTest chk t228 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h229 : treeTest chk t229 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h230 : treeTest chk t230 = true := treeTest_node (by decide +kernel) h228 h229

set_option maxRecDepth 100000 in
theorem h231 : treeTest chk t231 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h232 : treeTest chk t232 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h233 : treeTest chk t233 = true := treeTest_node (by decide +kernel) h231 h232

set_option maxRecDepth 100000 in
theorem h234 : treeTest chk t234 = true := treeTest_node (by decide +kernel) h230 h233

set_option maxRecDepth 100000 in
theorem h235 : treeTest chk t235 = true := treeTest_node (by decide +kernel) h227 h234

set_option maxRecDepth 100000 in
theorem h236 : treeTest chk t236 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h237 : treeTest chk t237 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h238 : treeTest chk t238 = true := treeTest_node (by decide +kernel) h236 h237

set_option maxRecDepth 100000 in
theorem h239 : treeTest chk t239 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h240 : treeTest chk t240 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h241 : treeTest chk t241 = true := treeTest_node (by decide +kernel) h239 h240

set_option maxRecDepth 100000 in
theorem h242 : treeTest chk t242 = true := treeTest_node (by decide +kernel) h238 h241

set_option maxRecDepth 100000 in
theorem h243 : treeTest chk t243 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h244 : treeTest chk t244 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h245 : treeTest chk t245 = true := treeTest_node (by decide +kernel) h243 h244

set_option maxRecDepth 100000 in
theorem h246 : treeTest chk t246 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h247 : treeTest chk t247 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h248 : treeTest chk t248 = true := treeTest_node (by decide +kernel) h246 h247

set_option maxRecDepth 100000 in
theorem h249 : treeTest chk t249 = true := treeTest_node (by decide +kernel) h245 h248

set_option maxRecDepth 100000 in
theorem h250 : treeTest chk t250 = true := treeTest_node (by decide +kernel) h242 h249

set_option maxRecDepth 100000 in
theorem h251 : treeTest chk t251 = true := treeTest_node (by decide +kernel) h235 h250

set_option maxRecDepth 100000 in
theorem h252 : treeTest chk t252 = true := treeTest_node (by decide +kernel) h220 h251

set_option maxRecDepth 100000 in
theorem h253 : treeTest chk t253 = true := treeTest_node (by decide +kernel) h189 h252

set_option maxRecDepth 100000 in
theorem h254 : treeTest chk t254 = true := treeTest_node (by decide +kernel) h126 h253

set_option maxRecDepth 100000 in
theorem h255 : treeTest chk t255 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h256 : treeTest chk t256 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h257 : treeTest chk t257 = true := treeTest_node (by decide +kernel) h255 h256

set_option maxRecDepth 100000 in
theorem h258 : treeTest chk t258 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h259 : treeTest chk t259 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h260 : treeTest chk t260 = true := treeTest_node (by decide +kernel) h258 h259

set_option maxRecDepth 100000 in
theorem h261 : treeTest chk t261 = true := treeTest_node (by decide +kernel) h257 h260

set_option maxRecDepth 100000 in
theorem h262 : treeTest chk t262 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h263 : treeTest chk t263 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h264 : treeTest chk t264 = true := treeTest_node (by decide +kernel) h262 h263

set_option maxRecDepth 100000 in
theorem h265 : treeTest chk t265 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h266 : treeTest chk t266 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h267 : treeTest chk t267 = true := treeTest_node (by decide +kernel) h265 h266

set_option maxRecDepth 100000 in
theorem h268 : treeTest chk t268 = true := treeTest_node (by decide +kernel) h264 h267

set_option maxRecDepth 100000 in
theorem h269 : treeTest chk t269 = true := treeTest_node (by decide +kernel) h261 h268

set_option maxRecDepth 100000 in
theorem h270 : treeTest chk t270 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h271 : treeTest chk t271 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h272 : treeTest chk t272 = true := treeTest_node (by decide +kernel) h270 h271

set_option maxRecDepth 100000 in
theorem h273 : treeTest chk t273 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h274 : treeTest chk t274 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h275 : treeTest chk t275 = true := treeTest_node (by decide +kernel) h273 h274

set_option maxRecDepth 100000 in
theorem h276 : treeTest chk t276 = true := treeTest_node (by decide +kernel) h272 h275

set_option maxRecDepth 100000 in
theorem h277 : treeTest chk t277 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h278 : treeTest chk t278 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h279 : treeTest chk t279 = true := treeTest_node (by decide +kernel) h277 h278

set_option maxRecDepth 100000 in
theorem h280 : treeTest chk t280 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h281 : treeTest chk t281 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h282 : treeTest chk t282 = true := treeTest_node (by decide +kernel) h280 h281

set_option maxRecDepth 100000 in
theorem h283 : treeTest chk t283 = true := treeTest_node (by decide +kernel) h279 h282

set_option maxRecDepth 100000 in
theorem h284 : treeTest chk t284 = true := treeTest_node (by decide +kernel) h276 h283

set_option maxRecDepth 100000 in
theorem h285 : treeTest chk t285 = true := treeTest_node (by decide +kernel) h269 h284

set_option maxRecDepth 100000 in
theorem h286 : treeTest chk t286 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h287 : treeTest chk t287 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h288 : treeTest chk t288 = true := treeTest_node (by decide +kernel) h286 h287

set_option maxRecDepth 100000 in
theorem h289 : treeTest chk t289 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h290 : treeTest chk t290 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h291 : treeTest chk t291 = true := treeTest_node (by decide +kernel) h289 h290

set_option maxRecDepth 100000 in
theorem h292 : treeTest chk t292 = true := treeTest_node (by decide +kernel) h288 h291

set_option maxRecDepth 100000 in
theorem h293 : treeTest chk t293 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h294 : treeTest chk t294 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h295 : treeTest chk t295 = true := treeTest_node (by decide +kernel) h293 h294

set_option maxRecDepth 100000 in
theorem h296 : treeTest chk t296 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h297 : treeTest chk t297 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h298 : treeTest chk t298 = true := treeTest_node (by decide +kernel) h296 h297

set_option maxRecDepth 100000 in
theorem h299 : treeTest chk t299 = true := treeTest_node (by decide +kernel) h295 h298

set_option maxRecDepth 100000 in
theorem h300 : treeTest chk t300 = true := treeTest_node (by decide +kernel) h292 h299

set_option maxRecDepth 100000 in
theorem h301 : treeTest chk t301 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h302 : treeTest chk t302 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h303 : treeTest chk t303 = true := treeTest_node (by decide +kernel) h301 h302

set_option maxRecDepth 100000 in
theorem h304 : treeTest chk t304 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h305 : treeTest chk t305 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h306 : treeTest chk t306 = true := treeTest_node (by decide +kernel) h304 h305

set_option maxRecDepth 100000 in
theorem h307 : treeTest chk t307 = true := treeTest_node (by decide +kernel) h303 h306

set_option maxRecDepth 100000 in
theorem h308 : treeTest chk t308 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h309 : treeTest chk t309 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h310 : treeTest chk t310 = true := treeTest_node (by decide +kernel) h308 h309

set_option maxRecDepth 100000 in
theorem h311 : treeTest chk t311 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h312 : treeTest chk t312 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h313 : treeTest chk t313 = true := treeTest_node (by decide +kernel) h311 h312

set_option maxRecDepth 100000 in
theorem h314 : treeTest chk t314 = true := treeTest_node (by decide +kernel) h310 h313

set_option maxRecDepth 100000 in
theorem h315 : treeTest chk t315 = true := treeTest_node (by decide +kernel) h307 h314

set_option maxRecDepth 100000 in
theorem h316 : treeTest chk t316 = true := treeTest_node (by decide +kernel) h300 h315

set_option maxRecDepth 100000 in
theorem h317 : treeTest chk t317 = true := treeTest_node (by decide +kernel) h285 h316

set_option maxRecDepth 100000 in
theorem h318 : treeTest chk t318 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h319 : treeTest chk t319 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h320 : treeTest chk t320 = true := treeTest_node (by decide +kernel) h318 h319

set_option maxRecDepth 100000 in
theorem h321 : treeTest chk t321 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h322 : treeTest chk t322 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h323 : treeTest chk t323 = true := treeTest_node (by decide +kernel) h321 h322

set_option maxRecDepth 100000 in
theorem h324 : treeTest chk t324 = true := treeTest_node (by decide +kernel) h320 h323

set_option maxRecDepth 100000 in
theorem h325 : treeTest chk t325 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h326 : treeTest chk t326 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h327 : treeTest chk t327 = true := treeTest_node (by decide +kernel) h325 h326

set_option maxRecDepth 100000 in
theorem h328 : treeTest chk t328 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h329 : treeTest chk t329 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h330 : treeTest chk t330 = true := treeTest_node (by decide +kernel) h328 h329

set_option maxRecDepth 100000 in
theorem h331 : treeTest chk t331 = true := treeTest_node (by decide +kernel) h327 h330

set_option maxRecDepth 100000 in
theorem h332 : treeTest chk t332 = true := treeTest_node (by decide +kernel) h324 h331

set_option maxRecDepth 100000 in
theorem h333 : treeTest chk t333 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h334 : treeTest chk t334 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h335 : treeTest chk t335 = true := treeTest_node (by decide +kernel) h333 h334

set_option maxRecDepth 100000 in
theorem h336 : treeTest chk t336 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h337 : treeTest chk t337 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h338 : treeTest chk t338 = true := treeTest_node (by decide +kernel) h336 h337

set_option maxRecDepth 100000 in
theorem h339 : treeTest chk t339 = true := treeTest_node (by decide +kernel) h335 h338

set_option maxRecDepth 100000 in
theorem h340 : treeTest chk t340 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h341 : treeTest chk t341 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h342 : treeTest chk t342 = true := treeTest_node (by decide +kernel) h340 h341

set_option maxRecDepth 100000 in
theorem h343 : treeTest chk t343 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h344 : treeTest chk t344 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h345 : treeTest chk t345 = true := treeTest_node (by decide +kernel) h343 h344

set_option maxRecDepth 100000 in
theorem h346 : treeTest chk t346 = true := treeTest_node (by decide +kernel) h342 h345

set_option maxRecDepth 100000 in
theorem h347 : treeTest chk t347 = true := treeTest_node (by decide +kernel) h339 h346

set_option maxRecDepth 100000 in
theorem h348 : treeTest chk t348 = true := treeTest_node (by decide +kernel) h332 h347

set_option maxRecDepth 100000 in
theorem h349 : treeTest chk t349 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h350 : treeTest chk t350 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h351 : treeTest chk t351 = true := treeTest_node (by decide +kernel) h349 h350

set_option maxRecDepth 100000 in
theorem h352 : treeTest chk t352 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h353 : treeTest chk t353 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h354 : treeTest chk t354 = true := treeTest_node (by decide +kernel) h352 h353

set_option maxRecDepth 100000 in
theorem h355 : treeTest chk t355 = true := treeTest_node (by decide +kernel) h351 h354

set_option maxRecDepth 100000 in
theorem h356 : treeTest chk t356 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h357 : treeTest chk t357 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h358 : treeTest chk t358 = true := treeTest_node (by decide +kernel) h356 h357

set_option maxRecDepth 100000 in
theorem h359 : treeTest chk t359 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h360 : treeTest chk t360 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h361 : treeTest chk t361 = true := treeTest_node (by decide +kernel) h359 h360

set_option maxRecDepth 100000 in
theorem h362 : treeTest chk t362 = true := treeTest_node (by decide +kernel) h358 h361

set_option maxRecDepth 100000 in
theorem h363 : treeTest chk t363 = true := treeTest_node (by decide +kernel) h355 h362

set_option maxRecDepth 100000 in
theorem h364 : treeTest chk t364 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h365 : treeTest chk t365 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h366 : treeTest chk t366 = true := treeTest_node (by decide +kernel) h364 h365

set_option maxRecDepth 100000 in
theorem h367 : treeTest chk t367 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h368 : treeTest chk t368 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h369 : treeTest chk t369 = true := treeTest_node (by decide +kernel) h367 h368

set_option maxRecDepth 100000 in
theorem h370 : treeTest chk t370 = true := treeTest_node (by decide +kernel) h366 h369

set_option maxRecDepth 100000 in
theorem h371 : treeTest chk t371 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h372 : treeTest chk t372 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h373 : treeTest chk t373 = true := treeTest_node (by decide +kernel) h371 h372

set_option maxRecDepth 100000 in
theorem h374 : treeTest chk t374 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h375 : treeTest chk t375 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h376 : treeTest chk t376 = true := treeTest_node (by decide +kernel) h374 h375

set_option maxRecDepth 100000 in
theorem h377 : treeTest chk t377 = true := treeTest_node (by decide +kernel) h373 h376

set_option maxRecDepth 100000 in
theorem h378 : treeTest chk t378 = true := treeTest_node (by decide +kernel) h370 h377

set_option maxRecDepth 100000 in
theorem h379 : treeTest chk t379 = true := treeTest_node (by decide +kernel) h363 h378

set_option maxRecDepth 100000 in
theorem h380 : treeTest chk t380 = true := treeTest_node (by decide +kernel) h348 h379

set_option maxRecDepth 100000 in
theorem h381 : treeTest chk t381 = true := treeTest_node (by decide +kernel) h317 h380

set_option maxRecDepth 100000 in
theorem h382 : treeTest chk t382 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h383 : treeTest chk t383 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h384 : treeTest chk t384 = true := treeTest_node (by decide +kernel) h382 h383

set_option maxRecDepth 100000 in
theorem h385 : treeTest chk t385 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h386 : treeTest chk t386 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h387 : treeTest chk t387 = true := treeTest_node (by decide +kernel) h385 h386

set_option maxRecDepth 100000 in
theorem h388 : treeTest chk t388 = true := treeTest_node (by decide +kernel) h384 h387

set_option maxRecDepth 100000 in
theorem h389 : treeTest chk t389 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h390 : treeTest chk t390 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h391 : treeTest chk t391 = true := treeTest_node (by decide +kernel) h389 h390

set_option maxRecDepth 100000 in
theorem h392 : treeTest chk t392 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h393 : treeTest chk t393 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h394 : treeTest chk t394 = true := treeTest_node (by decide +kernel) h392 h393

set_option maxRecDepth 100000 in
theorem h395 : treeTest chk t395 = true := treeTest_node (by decide +kernel) h391 h394

set_option maxRecDepth 100000 in
theorem h396 : treeTest chk t396 = true := treeTest_node (by decide +kernel) h388 h395

set_option maxRecDepth 100000 in
theorem h397 : treeTest chk t397 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h398 : treeTest chk t398 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h399 : treeTest chk t399 = true := treeTest_node (by decide +kernel) h397 h398

set_option maxRecDepth 100000 in
theorem h400 : treeTest chk t400 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h401 : treeTest chk t401 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h402 : treeTest chk t402 = true := treeTest_node (by decide +kernel) h400 h401

set_option maxRecDepth 100000 in
theorem h403 : treeTest chk t403 = true := treeTest_node (by decide +kernel) h399 h402

set_option maxRecDepth 100000 in
theorem h404 : treeTest chk t404 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h405 : treeTest chk t405 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h406 : treeTest chk t406 = true := treeTest_node (by decide +kernel) h404 h405

set_option maxRecDepth 100000 in
theorem h407 : treeTest chk t407 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h408 : treeTest chk t408 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h409 : treeTest chk t409 = true := treeTest_node (by decide +kernel) h407 h408

set_option maxRecDepth 100000 in
theorem h410 : treeTest chk t410 = true := treeTest_node (by decide +kernel) h406 h409

set_option maxRecDepth 100000 in
theorem h411 : treeTest chk t411 = true := treeTest_node (by decide +kernel) h403 h410

set_option maxRecDepth 100000 in
theorem h412 : treeTest chk t412 = true := treeTest_node (by decide +kernel) h396 h411

set_option maxRecDepth 100000 in
theorem h413 : treeTest chk t413 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h414 : treeTest chk t414 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h415 : treeTest chk t415 = true := treeTest_node (by decide +kernel) h413 h414

set_option maxRecDepth 100000 in
theorem h416 : treeTest chk t416 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h417 : treeTest chk t417 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h418 : treeTest chk t418 = true := treeTest_node (by decide +kernel) h416 h417

set_option maxRecDepth 100000 in
theorem h419 : treeTest chk t419 = true := treeTest_node (by decide +kernel) h415 h418

set_option maxRecDepth 100000 in
theorem h420 : treeTest chk t420 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h421 : treeTest chk t421 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h422 : treeTest chk t422 = true := treeTest_node (by decide +kernel) h420 h421

set_option maxRecDepth 100000 in
theorem h423 : treeTest chk t423 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h424 : treeTest chk t424 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h425 : treeTest chk t425 = true := treeTest_node (by decide +kernel) h423 h424

set_option maxRecDepth 100000 in
theorem h426 : treeTest chk t426 = true := treeTest_node (by decide +kernel) h422 h425

set_option maxRecDepth 100000 in
theorem h427 : treeTest chk t427 = true := treeTest_node (by decide +kernel) h419 h426

set_option maxRecDepth 100000 in
theorem h428 : treeTest chk t428 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h429 : treeTest chk t429 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h430 : treeTest chk t430 = true := treeTest_node (by decide +kernel) h428 h429

set_option maxRecDepth 100000 in
theorem h431 : treeTest chk t431 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h432 : treeTest chk t432 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h433 : treeTest chk t433 = true := treeTest_node (by decide +kernel) h431 h432

set_option maxRecDepth 100000 in
theorem h434 : treeTest chk t434 = true := treeTest_node (by decide +kernel) h430 h433

set_option maxRecDepth 100000 in
theorem h435 : treeTest chk t435 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h436 : treeTest chk t436 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h437 : treeTest chk t437 = true := treeTest_node (by decide +kernel) h435 h436

set_option maxRecDepth 100000 in
theorem h438 : treeTest chk t438 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h439 : treeTest chk t439 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h440 : treeTest chk t440 = true := treeTest_node (by decide +kernel) h438 h439

set_option maxRecDepth 100000 in
theorem h441 : treeTest chk t441 = true := treeTest_node (by decide +kernel) h437 h440

set_option maxRecDepth 100000 in
theorem h442 : treeTest chk t442 = true := treeTest_node (by decide +kernel) h434 h441

set_option maxRecDepth 100000 in
theorem h443 : treeTest chk t443 = true := treeTest_node (by decide +kernel) h427 h442

set_option maxRecDepth 100000 in
theorem h444 : treeTest chk t444 = true := treeTest_node (by decide +kernel) h412 h443

set_option maxRecDepth 100000 in
theorem h445 : treeTest chk t445 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h446 : treeTest chk t446 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h447 : treeTest chk t447 = true := treeTest_node (by decide +kernel) h445 h446

set_option maxRecDepth 100000 in
theorem h448 : treeTest chk t448 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h449 : treeTest chk t449 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h450 : treeTest chk t450 = true := treeTest_node (by decide +kernel) h448 h449

set_option maxRecDepth 100000 in
theorem h451 : treeTest chk t451 = true := treeTest_node (by decide +kernel) h447 h450

set_option maxRecDepth 100000 in
theorem h452 : treeTest chk t452 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h453 : treeTest chk t453 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h454 : treeTest chk t454 = true := treeTest_node (by decide +kernel) h452 h453

set_option maxRecDepth 100000 in
theorem h455 : treeTest chk t455 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h456 : treeTest chk t456 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h457 : treeTest chk t457 = true := treeTest_node (by decide +kernel) h455 h456

set_option maxRecDepth 100000 in
theorem h458 : treeTest chk t458 = true := treeTest_node (by decide +kernel) h454 h457

set_option maxRecDepth 100000 in
theorem h459 : treeTest chk t459 = true := treeTest_node (by decide +kernel) h451 h458

set_option maxRecDepth 100000 in
theorem h460 : treeTest chk t460 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h461 : treeTest chk t461 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h462 : treeTest chk t462 = true := treeTest_node (by decide +kernel) h460 h461

set_option maxRecDepth 100000 in
theorem h463 : treeTest chk t463 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h464 : treeTest chk t464 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h465 : treeTest chk t465 = true := treeTest_node (by decide +kernel) h463 h464

set_option maxRecDepth 100000 in
theorem h466 : treeTest chk t466 = true := treeTest_node (by decide +kernel) h462 h465

set_option maxRecDepth 100000 in
theorem h467 : treeTest chk t467 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h468 : treeTest chk t468 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h469 : treeTest chk t469 = true := treeTest_node (by decide +kernel) h467 h468

set_option maxRecDepth 100000 in
theorem h470 : treeTest chk t470 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h471 : treeTest chk t471 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h472 : treeTest chk t472 = true := treeTest_node (by decide +kernel) h470 h471

set_option maxRecDepth 100000 in
theorem h473 : treeTest chk t473 = true := treeTest_node (by decide +kernel) h469 h472

set_option maxRecDepth 100000 in
theorem h474 : treeTest chk t474 = true := treeTest_node (by decide +kernel) h466 h473

set_option maxRecDepth 100000 in
theorem h475 : treeTest chk t475 = true := treeTest_node (by decide +kernel) h459 h474

set_option maxRecDepth 100000 in
theorem h476 : treeTest chk t476 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h477 : treeTest chk t477 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h478 : treeTest chk t478 = true := treeTest_node (by decide +kernel) h476 h477

set_option maxRecDepth 100000 in
theorem h479 : treeTest chk t479 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h480 : treeTest chk t480 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h481 : treeTest chk t481 = true := treeTest_node (by decide +kernel) h479 h480

set_option maxRecDepth 100000 in
theorem h482 : treeTest chk t482 = true := treeTest_node (by decide +kernel) h478 h481

set_option maxRecDepth 100000 in
theorem h483 : treeTest chk t483 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h484 : treeTest chk t484 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h485 : treeTest chk t485 = true := treeTest_node (by decide +kernel) h483 h484

set_option maxRecDepth 100000 in
theorem h486 : treeTest chk t486 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h487 : treeTest chk t487 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h488 : treeTest chk t488 = true := treeTest_node (by decide +kernel) h486 h487

set_option maxRecDepth 100000 in
theorem h489 : treeTest chk t489 = true := treeTest_node (by decide +kernel) h485 h488

set_option maxRecDepth 100000 in
theorem h490 : treeTest chk t490 = true := treeTest_node (by decide +kernel) h482 h489

set_option maxRecDepth 100000 in
theorem h491 : treeTest chk t491 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h492 : treeTest chk t492 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h493 : treeTest chk t493 = true := treeTest_node (by decide +kernel) h491 h492

set_option maxRecDepth 100000 in
theorem h494 : treeTest chk t494 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h495 : treeTest chk t495 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h496 : treeTest chk t496 = true := treeTest_node (by decide +kernel) h494 h495

set_option maxRecDepth 100000 in
theorem h497 : treeTest chk t497 = true := treeTest_node (by decide +kernel) h493 h496

set_option maxRecDepth 100000 in
theorem h498 : treeTest chk t498 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h499 : treeTest chk t499 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h500 : treeTest chk t500 = true := treeTest_node (by decide +kernel) h498 h499

set_option maxRecDepth 100000 in
theorem h501 : treeTest chk t501 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h502 : treeTest chk t502 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h503 : treeTest chk t503 = true := treeTest_node (by decide +kernel) h501 h502

set_option maxRecDepth 100000 in
theorem h504 : treeTest chk t504 = true := treeTest_node (by decide +kernel) h500 h503

set_option maxRecDepth 100000 in
theorem h505 : treeTest chk t505 = true := treeTest_node (by decide +kernel) h497 h504

set_option maxRecDepth 100000 in
theorem h506 : treeTest chk t506 = true := treeTest_node (by decide +kernel) h490 h505

set_option maxRecDepth 100000 in
theorem h507 : treeTest chk t507 = true := treeTest_node (by decide +kernel) h475 h506

set_option maxRecDepth 100000 in
theorem h508 : treeTest chk t508 = true := treeTest_node (by decide +kernel) h444 h507

set_option maxRecDepth 100000 in
theorem h509 : treeTest chk t509 = true := treeTest_node (by decide +kernel) h381 h508

set_option maxRecDepth 100000 in
theorem h510 : treeTest chk t510 = true := treeTest_node (by decide +kernel) h254 h509

set_option maxRecDepth 100000 in
theorem h511 : treeTest chk t511 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h512 : treeTest chk t512 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h513 : treeTest chk t513 = true := treeTest_node (by decide +kernel) h511 h512

set_option maxRecDepth 100000 in
theorem h514 : treeTest chk t514 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h515 : treeTest chk t515 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h516 : treeTest chk t516 = true := treeTest_node (by decide +kernel) h514 h515

set_option maxRecDepth 100000 in
theorem h517 : treeTest chk t517 = true := treeTest_node (by decide +kernel) h513 h516

set_option maxRecDepth 100000 in
theorem h518 : treeTest chk t518 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h519 : treeTest chk t519 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h520 : treeTest chk t520 = true := treeTest_node (by decide +kernel) h518 h519

set_option maxRecDepth 100000 in
theorem h521 : treeTest chk t521 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h522 : treeTest chk t522 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h523 : treeTest chk t523 = true := treeTest_node (by decide +kernel) h521 h522

set_option maxRecDepth 100000 in
theorem h524 : treeTest chk t524 = true := treeTest_node (by decide +kernel) h520 h523

set_option maxRecDepth 100000 in
theorem h525 : treeTest chk t525 = true := treeTest_node (by decide +kernel) h517 h524

set_option maxRecDepth 100000 in
theorem h526 : treeTest chk t526 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h527 : treeTest chk t527 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h528 : treeTest chk t528 = true := treeTest_node (by decide +kernel) h526 h527

set_option maxRecDepth 100000 in
theorem h529 : treeTest chk t529 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h530 : treeTest chk t530 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h531 : treeTest chk t531 = true := treeTest_node (by decide +kernel) h529 h530

set_option maxRecDepth 100000 in
theorem h532 : treeTest chk t532 = true := treeTest_node (by decide +kernel) h528 h531

set_option maxRecDepth 100000 in
theorem h533 : treeTest chk t533 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h534 : treeTest chk t534 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h535 : treeTest chk t535 = true := treeTest_node (by decide +kernel) h533 h534

set_option maxRecDepth 100000 in
theorem h536 : treeTest chk t536 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h537 : treeTest chk t537 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h538 : treeTest chk t538 = true := treeTest_node (by decide +kernel) h536 h537

set_option maxRecDepth 100000 in
theorem h539 : treeTest chk t539 = true := treeTest_node (by decide +kernel) h535 h538

set_option maxRecDepth 100000 in
theorem h540 : treeTest chk t540 = true := treeTest_node (by decide +kernel) h532 h539

set_option maxRecDepth 100000 in
theorem h541 : treeTest chk t541 = true := treeTest_node (by decide +kernel) h525 h540

set_option maxRecDepth 100000 in
theorem h542 : treeTest chk t542 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h543 : treeTest chk t543 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h544 : treeTest chk t544 = true := treeTest_node (by decide +kernel) h542 h543

set_option maxRecDepth 100000 in
theorem h545 : treeTest chk t545 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h546 : treeTest chk t546 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h547 : treeTest chk t547 = true := treeTest_node (by decide +kernel) h545 h546

set_option maxRecDepth 100000 in
theorem h548 : treeTest chk t548 = true := treeTest_node (by decide +kernel) h544 h547

set_option maxRecDepth 100000 in
theorem h549 : treeTest chk t549 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h550 : treeTest chk t550 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h551 : treeTest chk t551 = true := treeTest_node (by decide +kernel) h549 h550

set_option maxRecDepth 100000 in
theorem h552 : treeTest chk t552 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h553 : treeTest chk t553 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h554 : treeTest chk t554 = true := treeTest_node (by decide +kernel) h552 h553

set_option maxRecDepth 100000 in
theorem h555 : treeTest chk t555 = true := treeTest_node (by decide +kernel) h551 h554

set_option maxRecDepth 100000 in
theorem h556 : treeTest chk t556 = true := treeTest_node (by decide +kernel) h548 h555

set_option maxRecDepth 100000 in
theorem h557 : treeTest chk t557 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h558 : treeTest chk t558 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h559 : treeTest chk t559 = true := treeTest_node (by decide +kernel) h557 h558

set_option maxRecDepth 100000 in
theorem h560 : treeTest chk t560 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h561 : treeTest chk t561 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h562 : treeTest chk t562 = true := treeTest_node (by decide +kernel) h560 h561

set_option maxRecDepth 100000 in
theorem h563 : treeTest chk t563 = true := treeTest_node (by decide +kernel) h559 h562

set_option maxRecDepth 100000 in
theorem h564 : treeTest chk t564 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h565 : treeTest chk t565 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h566 : treeTest chk t566 = true := treeTest_node (by decide +kernel) h564 h565

set_option maxRecDepth 100000 in
theorem h567 : treeTest chk t567 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h568 : treeTest chk t568 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h569 : treeTest chk t569 = true := treeTest_node (by decide +kernel) h567 h568

set_option maxRecDepth 100000 in
theorem h570 : treeTest chk t570 = true := treeTest_node (by decide +kernel) h566 h569

set_option maxRecDepth 100000 in
theorem h571 : treeTest chk t571 = true := treeTest_node (by decide +kernel) h563 h570

set_option maxRecDepth 100000 in
theorem h572 : treeTest chk t572 = true := treeTest_node (by decide +kernel) h556 h571

set_option maxRecDepth 100000 in
theorem h573 : treeTest chk t573 = true := treeTest_node (by decide +kernel) h541 h572

set_option maxRecDepth 100000 in
theorem h574 : treeTest chk t574 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h575 : treeTest chk t575 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h576 : treeTest chk t576 = true := treeTest_node (by decide +kernel) h574 h575

set_option maxRecDepth 100000 in
theorem h577 : treeTest chk t577 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h578 : treeTest chk t578 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h579 : treeTest chk t579 = true := treeTest_node (by decide +kernel) h577 h578

set_option maxRecDepth 100000 in
theorem h580 : treeTest chk t580 = true := treeTest_node (by decide +kernel) h576 h579

set_option maxRecDepth 100000 in
theorem h581 : treeTest chk t581 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h582 : treeTest chk t582 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h583 : treeTest chk t583 = true := treeTest_node (by decide +kernel) h581 h582

set_option maxRecDepth 100000 in
theorem h584 : treeTest chk t584 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h585 : treeTest chk t585 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h586 : treeTest chk t586 = true := treeTest_node (by decide +kernel) h584 h585

set_option maxRecDepth 100000 in
theorem h587 : treeTest chk t587 = true := treeTest_node (by decide +kernel) h583 h586

set_option maxRecDepth 100000 in
theorem h588 : treeTest chk t588 = true := treeTest_node (by decide +kernel) h580 h587

set_option maxRecDepth 100000 in
theorem h589 : treeTest chk t589 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h590 : treeTest chk t590 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h591 : treeTest chk t591 = true := treeTest_node (by decide +kernel) h589 h590

set_option maxRecDepth 100000 in
theorem h592 : treeTest chk t592 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h593 : treeTest chk t593 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h594 : treeTest chk t594 = true := treeTest_node (by decide +kernel) h592 h593

set_option maxRecDepth 100000 in
theorem h595 : treeTest chk t595 = true := treeTest_node (by decide +kernel) h591 h594

set_option maxRecDepth 100000 in
theorem h596 : treeTest chk t596 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h597 : treeTest chk t597 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h598 : treeTest chk t598 = true := treeTest_node (by decide +kernel) h596 h597

set_option maxRecDepth 100000 in
theorem h599 : treeTest chk t599 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h600 : treeTest chk t600 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h601 : treeTest chk t601 = true := treeTest_node (by decide +kernel) h599 h600

set_option maxRecDepth 100000 in
theorem h602 : treeTest chk t602 = true := treeTest_node (by decide +kernel) h598 h601

set_option maxRecDepth 100000 in
theorem h603 : treeTest chk t603 = true := treeTest_node (by decide +kernel) h595 h602

set_option maxRecDepth 100000 in
theorem h604 : treeTest chk t604 = true := treeTest_node (by decide +kernel) h588 h603

set_option maxRecDepth 100000 in
theorem h605 : treeTest chk t605 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h606 : treeTest chk t606 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h607 : treeTest chk t607 = true := treeTest_node (by decide +kernel) h605 h606

set_option maxRecDepth 100000 in
theorem h608 : treeTest chk t608 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h609 : treeTest chk t609 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h610 : treeTest chk t610 = true := treeTest_node (by decide +kernel) h608 h609

set_option maxRecDepth 100000 in
theorem h611 : treeTest chk t611 = true := treeTest_node (by decide +kernel) h607 h610

set_option maxRecDepth 100000 in
theorem h612 : treeTest chk t612 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h613 : treeTest chk t613 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h614 : treeTest chk t614 = true := treeTest_node (by decide +kernel) h612 h613

set_option maxRecDepth 100000 in
theorem h615 : treeTest chk t615 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h616 : treeTest chk t616 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h617 : treeTest chk t617 = true := treeTest_node (by decide +kernel) h615 h616

set_option maxRecDepth 100000 in
theorem h618 : treeTest chk t618 = true := treeTest_node (by decide +kernel) h614 h617

set_option maxRecDepth 100000 in
theorem h619 : treeTest chk t619 = true := treeTest_node (by decide +kernel) h611 h618

set_option maxRecDepth 100000 in
theorem h620 : treeTest chk t620 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h621 : treeTest chk t621 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h622 : treeTest chk t622 = true := treeTest_node (by decide +kernel) h620 h621

set_option maxRecDepth 100000 in
theorem h623 : treeTest chk t623 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h624 : treeTest chk t624 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h625 : treeTest chk t625 = true := treeTest_node (by decide +kernel) h623 h624

set_option maxRecDepth 100000 in
theorem h626 : treeTest chk t626 = true := treeTest_node (by decide +kernel) h622 h625

set_option maxRecDepth 100000 in
theorem h627 : treeTest chk t627 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h628 : treeTest chk t628 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h629 : treeTest chk t629 = true := treeTest_node (by decide +kernel) h627 h628

set_option maxRecDepth 100000 in
theorem h630 : treeTest chk t630 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h631 : treeTest chk t631 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h632 : treeTest chk t632 = true := treeTest_node (by decide +kernel) h630 h631

set_option maxRecDepth 100000 in
theorem h633 : treeTest chk t633 = true := treeTest_node (by decide +kernel) h629 h632

set_option maxRecDepth 100000 in
theorem h634 : treeTest chk t634 = true := treeTest_node (by decide +kernel) h626 h633

set_option maxRecDepth 100000 in
theorem h635 : treeTest chk t635 = true := treeTest_node (by decide +kernel) h619 h634

set_option maxRecDepth 100000 in
theorem h636 : treeTest chk t636 = true := treeTest_node (by decide +kernel) h604 h635

set_option maxRecDepth 100000 in
theorem h637 : treeTest chk t637 = true := treeTest_node (by decide +kernel) h573 h636

set_option maxRecDepth 100000 in
theorem h638 : treeTest chk t638 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h639 : treeTest chk t639 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h640 : treeTest chk t640 = true := treeTest_node (by decide +kernel) h638 h639

set_option maxRecDepth 100000 in
theorem h641 : treeTest chk t641 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h642 : treeTest chk t642 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h643 : treeTest chk t643 = true := treeTest_node (by decide +kernel) h641 h642

set_option maxRecDepth 100000 in
theorem h644 : treeTest chk t644 = true := treeTest_node (by decide +kernel) h640 h643

set_option maxRecDepth 100000 in
theorem h645 : treeTest chk t645 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h646 : treeTest chk t646 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h647 : treeTest chk t647 = true := treeTest_node (by decide +kernel) h645 h646

set_option maxRecDepth 100000 in
theorem h648 : treeTest chk t648 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h649 : treeTest chk t649 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h650 : treeTest chk t650 = true := treeTest_node (by decide +kernel) h648 h649

set_option maxRecDepth 100000 in
theorem h651 : treeTest chk t651 = true := treeTest_node (by decide +kernel) h647 h650

set_option maxRecDepth 100000 in
theorem h652 : treeTest chk t652 = true := treeTest_node (by decide +kernel) h644 h651

set_option maxRecDepth 100000 in
theorem h653 : treeTest chk t653 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h654 : treeTest chk t654 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h655 : treeTest chk t655 = true := treeTest_node (by decide +kernel) h653 h654

set_option maxRecDepth 100000 in
theorem h656 : treeTest chk t656 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h657 : treeTest chk t657 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h658 : treeTest chk t658 = true := treeTest_node (by decide +kernel) h656 h657

set_option maxRecDepth 100000 in
theorem h659 : treeTest chk t659 = true := treeTest_node (by decide +kernel) h655 h658

set_option maxRecDepth 100000 in
theorem h660 : treeTest chk t660 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h661 : treeTest chk t661 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h662 : treeTest chk t662 = true := treeTest_node (by decide +kernel) h660 h661

set_option maxRecDepth 100000 in
theorem h663 : treeTest chk t663 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h664 : treeTest chk t664 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h665 : treeTest chk t665 = true := treeTest_node (by decide +kernel) h663 h664

set_option maxRecDepth 100000 in
theorem h666 : treeTest chk t666 = true := treeTest_node (by decide +kernel) h662 h665

set_option maxRecDepth 100000 in
theorem h667 : treeTest chk t667 = true := treeTest_node (by decide +kernel) h659 h666

set_option maxRecDepth 100000 in
theorem h668 : treeTest chk t668 = true := treeTest_node (by decide +kernel) h652 h667

set_option maxRecDepth 100000 in
theorem h669 : treeTest chk t669 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h670 : treeTest chk t670 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h671 : treeTest chk t671 = true := treeTest_node (by decide +kernel) h669 h670

set_option maxRecDepth 100000 in
theorem h672 : treeTest chk t672 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h673 : treeTest chk t673 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h674 : treeTest chk t674 = true := treeTest_node (by decide +kernel) h672 h673

set_option maxRecDepth 100000 in
theorem h675 : treeTest chk t675 = true := treeTest_node (by decide +kernel) h671 h674

set_option maxRecDepth 100000 in
theorem h676 : treeTest chk t676 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h677 : treeTest chk t677 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h678 : treeTest chk t678 = true := treeTest_node (by decide +kernel) h676 h677

set_option maxRecDepth 100000 in
theorem h679 : treeTest chk t679 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h680 : treeTest chk t680 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h681 : treeTest chk t681 = true := treeTest_node (by decide +kernel) h679 h680

set_option maxRecDepth 100000 in
theorem h682 : treeTest chk t682 = true := treeTest_node (by decide +kernel) h678 h681

set_option maxRecDepth 100000 in
theorem h683 : treeTest chk t683 = true := treeTest_node (by decide +kernel) h675 h682

set_option maxRecDepth 100000 in
theorem h684 : treeTest chk t684 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h685 : treeTest chk t685 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h686 : treeTest chk t686 = true := treeTest_node (by decide +kernel) h684 h685

set_option maxRecDepth 100000 in
theorem h687 : treeTest chk t687 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h688 : treeTest chk t688 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h689 : treeTest chk t689 = true := treeTest_node (by decide +kernel) h687 h688

set_option maxRecDepth 100000 in
theorem h690 : treeTest chk t690 = true := treeTest_node (by decide +kernel) h686 h689

set_option maxRecDepth 100000 in
theorem h691 : treeTest chk t691 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h692 : treeTest chk t692 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h693 : treeTest chk t693 = true := treeTest_node (by decide +kernel) h691 h692

set_option maxRecDepth 100000 in
theorem h694 : treeTest chk t694 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h695 : treeTest chk t695 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h696 : treeTest chk t696 = true := treeTest_node (by decide +kernel) h694 h695

set_option maxRecDepth 100000 in
theorem h697 : treeTest chk t697 = true := treeTest_node (by decide +kernel) h693 h696

set_option maxRecDepth 100000 in
theorem h698 : treeTest chk t698 = true := treeTest_node (by decide +kernel) h690 h697

set_option maxRecDepth 100000 in
theorem h699 : treeTest chk t699 = true := treeTest_node (by decide +kernel) h683 h698

set_option maxRecDepth 100000 in
theorem h700 : treeTest chk t700 = true := treeTest_node (by decide +kernel) h668 h699

set_option maxRecDepth 100000 in
theorem h701 : treeTest chk t701 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h702 : treeTest chk t702 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h703 : treeTest chk t703 = true := treeTest_node (by decide +kernel) h701 h702

set_option maxRecDepth 100000 in
theorem h704 : treeTest chk t704 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h705 : treeTest chk t705 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h706 : treeTest chk t706 = true := treeTest_node (by decide +kernel) h704 h705

set_option maxRecDepth 100000 in
theorem h707 : treeTest chk t707 = true := treeTest_node (by decide +kernel) h703 h706

set_option maxRecDepth 100000 in
theorem h708 : treeTest chk t708 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h709 : treeTest chk t709 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h710 : treeTest chk t710 = true := treeTest_node (by decide +kernel) h708 h709

set_option maxRecDepth 100000 in
theorem h711 : treeTest chk t711 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h712 : treeTest chk t712 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h713 : treeTest chk t713 = true := treeTest_node (by decide +kernel) h711 h712

set_option maxRecDepth 100000 in
theorem h714 : treeTest chk t714 = true := treeTest_node (by decide +kernel) h710 h713

set_option maxRecDepth 100000 in
theorem h715 : treeTest chk t715 = true := treeTest_node (by decide +kernel) h707 h714

set_option maxRecDepth 100000 in
theorem h716 : treeTest chk t716 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h717 : treeTest chk t717 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h718 : treeTest chk t718 = true := treeTest_node (by decide +kernel) h716 h717

set_option maxRecDepth 100000 in
theorem h719 : treeTest chk t719 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h720 : treeTest chk t720 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h721 : treeTest chk t721 = true := treeTest_node (by decide +kernel) h719 h720

set_option maxRecDepth 100000 in
theorem h722 : treeTest chk t722 = true := treeTest_node (by decide +kernel) h718 h721

set_option maxRecDepth 100000 in
theorem h723 : treeTest chk t723 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h724 : treeTest chk t724 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h725 : treeTest chk t725 = true := treeTest_node (by decide +kernel) h723 h724

set_option maxRecDepth 100000 in
theorem h726 : treeTest chk t726 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h727 : treeTest chk t727 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h728 : treeTest chk t728 = true := treeTest_node (by decide +kernel) h726 h727

set_option maxRecDepth 100000 in
theorem h729 : treeTest chk t729 = true := treeTest_node (by decide +kernel) h725 h728

set_option maxRecDepth 100000 in
theorem h730 : treeTest chk t730 = true := treeTest_node (by decide +kernel) h722 h729

set_option maxRecDepth 100000 in
theorem h731 : treeTest chk t731 = true := treeTest_node (by decide +kernel) h715 h730

set_option maxRecDepth 100000 in
theorem h732 : treeTest chk t732 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h733 : treeTest chk t733 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h734 : treeTest chk t734 = true := treeTest_node (by decide +kernel) h732 h733

set_option maxRecDepth 100000 in
theorem h735 : treeTest chk t735 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h736 : treeTest chk t736 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h737 : treeTest chk t737 = true := treeTest_node (by decide +kernel) h735 h736

set_option maxRecDepth 100000 in
theorem h738 : treeTest chk t738 = true := treeTest_node (by decide +kernel) h734 h737

set_option maxRecDepth 100000 in
theorem h739 : treeTest chk t739 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h740 : treeTest chk t740 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h741 : treeTest chk t741 = true := treeTest_node (by decide +kernel) h739 h740

set_option maxRecDepth 100000 in
theorem h742 : treeTest chk t742 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h743 : treeTest chk t743 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h744 : treeTest chk t744 = true := treeTest_node (by decide +kernel) h742 h743

set_option maxRecDepth 100000 in
theorem h745 : treeTest chk t745 = true := treeTest_node (by decide +kernel) h741 h744

set_option maxRecDepth 100000 in
theorem h746 : treeTest chk t746 = true := treeTest_node (by decide +kernel) h738 h745

set_option maxRecDepth 100000 in
theorem h747 : treeTest chk t747 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h748 : treeTest chk t748 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h749 : treeTest chk t749 = true := treeTest_node (by decide +kernel) h747 h748

set_option maxRecDepth 100000 in
theorem h750 : treeTest chk t750 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h751 : treeTest chk t751 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h752 : treeTest chk t752 = true := treeTest_node (by decide +kernel) h750 h751

set_option maxRecDepth 100000 in
theorem h753 : treeTest chk t753 = true := treeTest_node (by decide +kernel) h749 h752

set_option maxRecDepth 100000 in
theorem h754 : treeTest chk t754 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h755 : treeTest chk t755 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h756 : treeTest chk t756 = true := treeTest_node (by decide +kernel) h754 h755

set_option maxRecDepth 100000 in
theorem h757 : treeTest chk t757 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h758 : treeTest chk t758 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h759 : treeTest chk t759 = true := treeTest_node (by decide +kernel) h757 h758

set_option maxRecDepth 100000 in
theorem h760 : treeTest chk t760 = true := treeTest_node (by decide +kernel) h756 h759

set_option maxRecDepth 100000 in
theorem h761 : treeTest chk t761 = true := treeTest_node (by decide +kernel) h753 h760

set_option maxRecDepth 100000 in
theorem h762 : treeTest chk t762 = true := treeTest_node (by decide +kernel) h746 h761

set_option maxRecDepth 100000 in
theorem h763 : treeTest chk t763 = true := treeTest_node (by decide +kernel) h731 h762

set_option maxRecDepth 100000 in
theorem h764 : treeTest chk t764 = true := treeTest_node (by decide +kernel) h700 h763

set_option maxRecDepth 100000 in
theorem h765 : treeTest chk t765 = true := treeTest_node (by decide +kernel) h637 h764

set_option maxRecDepth 100000 in
theorem h766 : treeTest chk t766 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h767 : treeTest chk t767 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h768 : treeTest chk t768 = true := treeTest_node (by decide +kernel) h766 h767

set_option maxRecDepth 100000 in
theorem h769 : treeTest chk t769 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h770 : treeTest chk t770 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h771 : treeTest chk t771 = true := treeTest_node (by decide +kernel) h769 h770

set_option maxRecDepth 100000 in
theorem h772 : treeTest chk t772 = true := treeTest_node (by decide +kernel) h768 h771

set_option maxRecDepth 100000 in
theorem h773 : treeTest chk t773 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h774 : treeTest chk t774 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h775 : treeTest chk t775 = true := treeTest_node (by decide +kernel) h773 h774

set_option maxRecDepth 100000 in
theorem h776 : treeTest chk t776 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h777 : treeTest chk t777 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h778 : treeTest chk t778 = true := treeTest_node (by decide +kernel) h776 h777

set_option maxRecDepth 100000 in
theorem h779 : treeTest chk t779 = true := treeTest_node (by decide +kernel) h775 h778

set_option maxRecDepth 100000 in
theorem h780 : treeTest chk t780 = true := treeTest_node (by decide +kernel) h772 h779

set_option maxRecDepth 100000 in
theorem h781 : treeTest chk t781 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h782 : treeTest chk t782 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h783 : treeTest chk t783 = true := treeTest_node (by decide +kernel) h781 h782

set_option maxRecDepth 100000 in
theorem h784 : treeTest chk t784 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h785 : treeTest chk t785 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h786 : treeTest chk t786 = true := treeTest_node (by decide +kernel) h784 h785

set_option maxRecDepth 100000 in
theorem h787 : treeTest chk t787 = true := treeTest_node (by decide +kernel) h783 h786

set_option maxRecDepth 100000 in
theorem h788 : treeTest chk t788 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h789 : treeTest chk t789 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h790 : treeTest chk t790 = true := treeTest_node (by decide +kernel) h788 h789

set_option maxRecDepth 100000 in
theorem h791 : treeTest chk t791 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h792 : treeTest chk t792 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h793 : treeTest chk t793 = true := treeTest_node (by decide +kernel) h791 h792

set_option maxRecDepth 100000 in
theorem h794 : treeTest chk t794 = true := treeTest_node (by decide +kernel) h790 h793

set_option maxRecDepth 100000 in
theorem h795 : treeTest chk t795 = true := treeTest_node (by decide +kernel) h787 h794

set_option maxRecDepth 100000 in
theorem h796 : treeTest chk t796 = true := treeTest_node (by decide +kernel) h780 h795

set_option maxRecDepth 100000 in
theorem h797 : treeTest chk t797 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h798 : treeTest chk t798 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h799 : treeTest chk t799 = true := treeTest_node (by decide +kernel) h797 h798

set_option maxRecDepth 100000 in
theorem h800 : treeTest chk t800 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h801 : treeTest chk t801 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h802 : treeTest chk t802 = true := treeTest_node (by decide +kernel) h800 h801

set_option maxRecDepth 100000 in
theorem h803 : treeTest chk t803 = true := treeTest_node (by decide +kernel) h799 h802

set_option maxRecDepth 100000 in
theorem h804 : treeTest chk t804 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h805 : treeTest chk t805 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h806 : treeTest chk t806 = true := treeTest_node (by decide +kernel) h804 h805

set_option maxRecDepth 100000 in
theorem h807 : treeTest chk t807 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h808 : treeTest chk t808 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h809 : treeTest chk t809 = true := treeTest_node (by decide +kernel) h807 h808

set_option maxRecDepth 100000 in
theorem h810 : treeTest chk t810 = true := treeTest_node (by decide +kernel) h806 h809

set_option maxRecDepth 100000 in
theorem h811 : treeTest chk t811 = true := treeTest_node (by decide +kernel) h803 h810

set_option maxRecDepth 100000 in
theorem h812 : treeTest chk t812 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h813 : treeTest chk t813 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h814 : treeTest chk t814 = true := treeTest_node (by decide +kernel) h812 h813

set_option maxRecDepth 100000 in
theorem h815 : treeTest chk t815 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h816 : treeTest chk t816 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h817 : treeTest chk t817 = true := treeTest_node (by decide +kernel) h815 h816

set_option maxRecDepth 100000 in
theorem h818 : treeTest chk t818 = true := treeTest_node (by decide +kernel) h814 h817

set_option maxRecDepth 100000 in
theorem h819 : treeTest chk t819 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h820 : treeTest chk t820 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h821 : treeTest chk t821 = true := treeTest_node (by decide +kernel) h819 h820

set_option maxRecDepth 100000 in
theorem h822 : treeTest chk t822 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h823 : treeTest chk t823 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h824 : treeTest chk t824 = true := treeTest_node (by decide +kernel) h822 h823

set_option maxRecDepth 100000 in
theorem h825 : treeTest chk t825 = true := treeTest_node (by decide +kernel) h821 h824

set_option maxRecDepth 100000 in
theorem h826 : treeTest chk t826 = true := treeTest_node (by decide +kernel) h818 h825

set_option maxRecDepth 100000 in
theorem h827 : treeTest chk t827 = true := treeTest_node (by decide +kernel) h811 h826

set_option maxRecDepth 100000 in
theorem h828 : treeTest chk t828 = true := treeTest_node (by decide +kernel) h796 h827

set_option maxRecDepth 100000 in
theorem h829 : treeTest chk t829 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h830 : treeTest chk t830 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h831 : treeTest chk t831 = true := treeTest_node (by decide +kernel) h829 h830

set_option maxRecDepth 100000 in
theorem h832 : treeTest chk t832 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h833 : treeTest chk t833 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h834 : treeTest chk t834 = true := treeTest_node (by decide +kernel) h832 h833

set_option maxRecDepth 100000 in
theorem h835 : treeTest chk t835 = true := treeTest_node (by decide +kernel) h831 h834

set_option maxRecDepth 100000 in
theorem h836 : treeTest chk t836 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h837 : treeTest chk t837 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h838 : treeTest chk t838 = true := treeTest_node (by decide +kernel) h836 h837

set_option maxRecDepth 100000 in
theorem h839 : treeTest chk t839 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h840 : treeTest chk t840 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h841 : treeTest chk t841 = true := treeTest_node (by decide +kernel) h839 h840

set_option maxRecDepth 100000 in
theorem h842 : treeTest chk t842 = true := treeTest_node (by decide +kernel) h838 h841

set_option maxRecDepth 100000 in
theorem h843 : treeTest chk t843 = true := treeTest_node (by decide +kernel) h835 h842

set_option maxRecDepth 100000 in
theorem h844 : treeTest chk t844 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h845 : treeTest chk t845 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h846 : treeTest chk t846 = true := treeTest_node (by decide +kernel) h844 h845

set_option maxRecDepth 100000 in
theorem h847 : treeTest chk t847 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h848 : treeTest chk t848 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h849 : treeTest chk t849 = true := treeTest_node (by decide +kernel) h847 h848

set_option maxRecDepth 100000 in
theorem h850 : treeTest chk t850 = true := treeTest_node (by decide +kernel) h846 h849

set_option maxRecDepth 100000 in
theorem h851 : treeTest chk t851 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h852 : treeTest chk t852 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h853 : treeTest chk t853 = true := treeTest_node (by decide +kernel) h851 h852

set_option maxRecDepth 100000 in
theorem h854 : treeTest chk t854 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h855 : treeTest chk t855 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h856 : treeTest chk t856 = true := treeTest_node (by decide +kernel) h854 h855

set_option maxRecDepth 100000 in
theorem h857 : treeTest chk t857 = true := treeTest_node (by decide +kernel) h853 h856

set_option maxRecDepth 100000 in
theorem h858 : treeTest chk t858 = true := treeTest_node (by decide +kernel) h850 h857

set_option maxRecDepth 100000 in
theorem h859 : treeTest chk t859 = true := treeTest_node (by decide +kernel) h843 h858

set_option maxRecDepth 100000 in
theorem h860 : treeTest chk t860 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h861 : treeTest chk t861 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h862 : treeTest chk t862 = true := treeTest_node (by decide +kernel) h860 h861

set_option maxRecDepth 100000 in
theorem h863 : treeTest chk t863 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h864 : treeTest chk t864 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h865 : treeTest chk t865 = true := treeTest_node (by decide +kernel) h863 h864

set_option maxRecDepth 100000 in
theorem h866 : treeTest chk t866 = true := treeTest_node (by decide +kernel) h862 h865

set_option maxRecDepth 100000 in
theorem h867 : treeTest chk t867 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h868 : treeTest chk t868 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h869 : treeTest chk t869 = true := treeTest_node (by decide +kernel) h867 h868

set_option maxRecDepth 100000 in
theorem h870 : treeTest chk t870 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h871 : treeTest chk t871 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h872 : treeTest chk t872 = true := treeTest_node (by decide +kernel) h870 h871

set_option maxRecDepth 100000 in
theorem h873 : treeTest chk t873 = true := treeTest_node (by decide +kernel) h869 h872

set_option maxRecDepth 100000 in
theorem h874 : treeTest chk t874 = true := treeTest_node (by decide +kernel) h866 h873

set_option maxRecDepth 100000 in
theorem h875 : treeTest chk t875 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h876 : treeTest chk t876 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h877 : treeTest chk t877 = true := treeTest_node (by decide +kernel) h875 h876

set_option maxRecDepth 100000 in
theorem h878 : treeTest chk t878 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h879 : treeTest chk t879 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h880 : treeTest chk t880 = true := treeTest_node (by decide +kernel) h878 h879

set_option maxRecDepth 100000 in
theorem h881 : treeTest chk t881 = true := treeTest_node (by decide +kernel) h877 h880

set_option maxRecDepth 100000 in
theorem h882 : treeTest chk t882 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h883 : treeTest chk t883 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h884 : treeTest chk t884 = true := treeTest_node (by decide +kernel) h882 h883

set_option maxRecDepth 100000 in
theorem h885 : treeTest chk t885 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h886 : treeTest chk t886 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h887 : treeTest chk t887 = true := treeTest_node (by decide +kernel) h885 h886

set_option maxRecDepth 100000 in
theorem h888 : treeTest chk t888 = true := treeTest_node (by decide +kernel) h884 h887

set_option maxRecDepth 100000 in
theorem h889 : treeTest chk t889 = true := treeTest_node (by decide +kernel) h881 h888

set_option maxRecDepth 100000 in
theorem h890 : treeTest chk t890 = true := treeTest_node (by decide +kernel) h874 h889

set_option maxRecDepth 100000 in
theorem h891 : treeTest chk t891 = true := treeTest_node (by decide +kernel) h859 h890

set_option maxRecDepth 100000 in
theorem h892 : treeTest chk t892 = true := treeTest_node (by decide +kernel) h828 h891

set_option maxRecDepth 100000 in
theorem h893 : treeTest chk t893 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h894 : treeTest chk t894 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h895 : treeTest chk t895 = true := treeTest_node (by decide +kernel) h893 h894

set_option maxRecDepth 100000 in
theorem h896 : treeTest chk t896 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h897 : treeTest chk t897 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h898 : treeTest chk t898 = true := treeTest_node (by decide +kernel) h896 h897

set_option maxRecDepth 100000 in
theorem h899 : treeTest chk t899 = true := treeTest_node (by decide +kernel) h895 h898

set_option maxRecDepth 100000 in
theorem h900 : treeTest chk t900 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h901 : treeTest chk t901 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h902 : treeTest chk t902 = true := treeTest_node (by decide +kernel) h900 h901

set_option maxRecDepth 100000 in
theorem h903 : treeTest chk t903 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h904 : treeTest chk t904 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h905 : treeTest chk t905 = true := treeTest_node (by decide +kernel) h903 h904

set_option maxRecDepth 100000 in
theorem h906 : treeTest chk t906 = true := treeTest_node (by decide +kernel) h902 h905

set_option maxRecDepth 100000 in
theorem h907 : treeTest chk t907 = true := treeTest_node (by decide +kernel) h899 h906

set_option maxRecDepth 100000 in
theorem h908 : treeTest chk t908 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h909 : treeTest chk t909 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h910 : treeTest chk t910 = true := treeTest_node (by decide +kernel) h908 h909

set_option maxRecDepth 100000 in
theorem h911 : treeTest chk t911 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h912 : treeTest chk t912 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h913 : treeTest chk t913 = true := treeTest_node (by decide +kernel) h911 h912

set_option maxRecDepth 100000 in
theorem h914 : treeTest chk t914 = true := treeTest_node (by decide +kernel) h910 h913

set_option maxRecDepth 100000 in
theorem h915 : treeTest chk t915 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h916 : treeTest chk t916 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h917 : treeTest chk t917 = true := treeTest_node (by decide +kernel) h915 h916

set_option maxRecDepth 100000 in
theorem h918 : treeTest chk t918 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h919 : treeTest chk t919 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h920 : treeTest chk t920 = true := treeTest_node (by decide +kernel) h918 h919

set_option maxRecDepth 100000 in
theorem h921 : treeTest chk t921 = true := treeTest_node (by decide +kernel) h917 h920

set_option maxRecDepth 100000 in
theorem h922 : treeTest chk t922 = true := treeTest_node (by decide +kernel) h914 h921

set_option maxRecDepth 100000 in
theorem h923 : treeTest chk t923 = true := treeTest_node (by decide +kernel) h907 h922

set_option maxRecDepth 100000 in
theorem h924 : treeTest chk t924 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h925 : treeTest chk t925 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h926 : treeTest chk t926 = true := treeTest_node (by decide +kernel) h924 h925

set_option maxRecDepth 100000 in
theorem h927 : treeTest chk t927 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h928 : treeTest chk t928 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h929 : treeTest chk t929 = true := treeTest_node (by decide +kernel) h927 h928

set_option maxRecDepth 100000 in
theorem h930 : treeTest chk t930 = true := treeTest_node (by decide +kernel) h926 h929

set_option maxRecDepth 100000 in
theorem h931 : treeTest chk t931 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h932 : treeTest chk t932 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h933 : treeTest chk t933 = true := treeTest_node (by decide +kernel) h931 h932

set_option maxRecDepth 100000 in
theorem h934 : treeTest chk t934 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h935 : treeTest chk t935 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h936 : treeTest chk t936 = true := treeTest_node (by decide +kernel) h934 h935

set_option maxRecDepth 100000 in
theorem h937 : treeTest chk t937 = true := treeTest_node (by decide +kernel) h933 h936

set_option maxRecDepth 100000 in
theorem h938 : treeTest chk t938 = true := treeTest_node (by decide +kernel) h930 h937

set_option maxRecDepth 100000 in
theorem h939 : treeTest chk t939 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h940 : treeTest chk t940 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h941 : treeTest chk t941 = true := treeTest_node (by decide +kernel) h939 h940

set_option maxRecDepth 100000 in
theorem h942 : treeTest chk t942 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h943 : treeTest chk t943 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h944 : treeTest chk t944 = true := treeTest_node (by decide +kernel) h942 h943

set_option maxRecDepth 100000 in
theorem h945 : treeTest chk t945 = true := treeTest_node (by decide +kernel) h941 h944

set_option maxRecDepth 100000 in
theorem h946 : treeTest chk t946 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h947 : treeTest chk t947 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h948 : treeTest chk t948 = true := treeTest_node (by decide +kernel) h946 h947

set_option maxRecDepth 100000 in
theorem h949 : treeTest chk t949 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h950 : treeTest chk t950 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h951 : treeTest chk t951 = true := treeTest_node (by decide +kernel) h949 h950

set_option maxRecDepth 100000 in
theorem h952 : treeTest chk t952 = true := treeTest_node (by decide +kernel) h948 h951

set_option maxRecDepth 100000 in
theorem h953 : treeTest chk t953 = true := treeTest_node (by decide +kernel) h945 h952

set_option maxRecDepth 100000 in
theorem h954 : treeTest chk t954 = true := treeTest_node (by decide +kernel) h938 h953

set_option maxRecDepth 100000 in
theorem h955 : treeTest chk t955 = true := treeTest_node (by decide +kernel) h923 h954

set_option maxRecDepth 100000 in
theorem h956 : treeTest chk t956 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h957 : treeTest chk t957 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h958 : treeTest chk t958 = true := treeTest_node (by decide +kernel) h956 h957

set_option maxRecDepth 100000 in
theorem h959 : treeTest chk t959 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h960 : treeTest chk t960 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h961 : treeTest chk t961 = true := treeTest_node (by decide +kernel) h959 h960

set_option maxRecDepth 100000 in
theorem h962 : treeTest chk t962 = true := treeTest_node (by decide +kernel) h958 h961

set_option maxRecDepth 100000 in
theorem h963 : treeTest chk t963 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h964 : treeTest chk t964 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h965 : treeTest chk t965 = true := treeTest_node (by decide +kernel) h963 h964

set_option maxRecDepth 100000 in
theorem h966 : treeTest chk t966 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h967 : treeTest chk t967 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h968 : treeTest chk t968 = true := treeTest_node (by decide +kernel) h966 h967

set_option maxRecDepth 100000 in
theorem h969 : treeTest chk t969 = true := treeTest_node (by decide +kernel) h965 h968

set_option maxRecDepth 100000 in
theorem h970 : treeTest chk t970 = true := treeTest_node (by decide +kernel) h962 h969

set_option maxRecDepth 100000 in
theorem h971 : treeTest chk t971 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h972 : treeTest chk t972 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h973 : treeTest chk t973 = true := treeTest_node (by decide +kernel) h971 h972

set_option maxRecDepth 100000 in
theorem h974 : treeTest chk t974 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h975 : treeTest chk t975 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h976 : treeTest chk t976 = true := treeTest_node (by decide +kernel) h974 h975

set_option maxRecDepth 100000 in
theorem h977 : treeTest chk t977 = true := treeTest_node (by decide +kernel) h973 h976

set_option maxRecDepth 100000 in
theorem h978 : treeTest chk t978 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h979 : treeTest chk t979 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h980 : treeTest chk t980 = true := treeTest_node (by decide +kernel) h978 h979

set_option maxRecDepth 100000 in
theorem h981 : treeTest chk t981 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h982 : treeTest chk t982 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h983 : treeTest chk t983 = true := treeTest_node (by decide +kernel) h981 h982

set_option maxRecDepth 100000 in
theorem h984 : treeTest chk t984 = true := treeTest_node (by decide +kernel) h980 h983

set_option maxRecDepth 100000 in
theorem h985 : treeTest chk t985 = true := treeTest_node (by decide +kernel) h977 h984

set_option maxRecDepth 100000 in
theorem h986 : treeTest chk t986 = true := treeTest_node (by decide +kernel) h970 h985

set_option maxRecDepth 100000 in
theorem h987 : treeTest chk t987 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h988 : treeTest chk t988 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h989 : treeTest chk t989 = true := treeTest_node (by decide +kernel) h987 h988

set_option maxRecDepth 100000 in
theorem h990 : treeTest chk t990 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h991 : treeTest chk t991 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h992 : treeTest chk t992 = true := treeTest_node (by decide +kernel) h990 h991

set_option maxRecDepth 100000 in
theorem h993 : treeTest chk t993 = true := treeTest_node (by decide +kernel) h989 h992

set_option maxRecDepth 100000 in
theorem h994 : treeTest chk t994 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h995 : treeTest chk t995 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h996 : treeTest chk t996 = true := treeTest_node (by decide +kernel) h994 h995

set_option maxRecDepth 100000 in
theorem h997 : treeTest chk t997 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h998 : treeTest chk t998 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h999 : treeTest chk t999 = true := treeTest_node (by decide +kernel) h997 h998

set_option maxRecDepth 100000 in
theorem h1000 : treeTest chk t1000 = true := treeTest_node (by decide +kernel) h996 h999

set_option maxRecDepth 100000 in
theorem h1001 : treeTest chk t1001 = true := treeTest_node (by decide +kernel) h993 h1000

set_option maxRecDepth 100000 in
theorem h1002 : treeTest chk t1002 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1003 : treeTest chk t1003 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1004 : treeTest chk t1004 = true := treeTest_node (by decide +kernel) h1002 h1003

set_option maxRecDepth 100000 in
theorem h1005 : treeTest chk t1005 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1006 : treeTest chk t1006 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1007 : treeTest chk t1007 = true := treeTest_node (by decide +kernel) h1005 h1006

set_option maxRecDepth 100000 in
theorem h1008 : treeTest chk t1008 = true := treeTest_node (by decide +kernel) h1004 h1007

set_option maxRecDepth 100000 in
theorem h1009 : treeTest chk t1009 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1010 : treeTest chk t1010 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1011 : treeTest chk t1011 = true := treeTest_node (by decide +kernel) h1009 h1010

set_option maxRecDepth 100000 in
theorem h1012 : treeTest chk t1012 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1013 : treeTest chk t1013 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1014 : treeTest chk t1014 = true := treeTest_node (by decide +kernel) h1012 h1013

set_option maxRecDepth 100000 in
theorem h1015 : treeTest chk t1015 = true := treeTest_node (by decide +kernel) h1011 h1014

set_option maxRecDepth 100000 in
theorem h1016 : treeTest chk t1016 = true := treeTest_node (by decide +kernel) h1008 h1015

set_option maxRecDepth 100000 in
theorem h1017 : treeTest chk t1017 = true := treeTest_node (by decide +kernel) h1001 h1016

set_option maxRecDepth 100000 in
theorem h1018 : treeTest chk t1018 = true := treeTest_node (by decide +kernel) h986 h1017

set_option maxRecDepth 100000 in
theorem h1019 : treeTest chk t1019 = true := treeTest_node (by decide +kernel) h955 h1018

set_option maxRecDepth 100000 in
theorem h1020 : treeTest chk t1020 = true := treeTest_node (by decide +kernel) h892 h1019

set_option maxRecDepth 100000 in
theorem h1021 : treeTest chk t1021 = true := treeTest_node (by decide +kernel) h765 h1020

set_option maxRecDepth 100000 in
theorem h1022 : treeTest chk t1022 = true := treeTest_node (by decide +kernel) h510 h1021

theorem hT : ∀ x, t1022.mem x = true → ∃ h, stepOK M_ Y_ PD_ PM_ G_ t1022 x h = true := by
  intro x hx
  exact ⟨[], treeTest_sound t1022 h1022 x (BT.mem_toList t1022 x hx)⟩

set_option maxRecDepth 100000 in
theorem bound (f : BFn 10) (hy : encL f L_ = Y_) (hnc : ∃ a b : Fin 10 → Bool, f a ≠ f b) :
    ∀ s, HasCircuitSize 10 f s → 9 ≤ s :=
  lb_cert f L_ M_ Y_ XS_ PD_ PM_ G_ t1022 8 9 rfl (by decide +kernel) hy (by decide +kernel)
    hnc (by decide +kernel) (by decide +kernel) hT (by decide +kernel)

theorem oneEach_point : ∀ i j : Fin 5,
    List.ofFn (pt 10 (2 ^ i.val + 2 ^ (5 + j.val))) = PEqualNP.Represents.oneEach i j := by
  decide +kernel

theorem from_bound
    (H : ∀ f : BFn 10, encL f L_ = Y_ → (∃ a b : Fin 10 → Bool, f a ≠ f b) →
      ∀ s, HasCircuitSize 10 f s → 9 ≤ s) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 8 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) =>
        Nat.testBit 8655971 (5 * i.val + j.val)) C := by
  rintro ⟨C, hfan, _, hsize, hrep⟩
  let f : BFn 10 := fun x => C.eval (List.ofFn x)
  have p (i j : Fin 5) : f (pt 10 (2 ^ i.val + 2 ^ (5 + j.val))) =
      Nat.testBit 8655971 (5 * i.val + j.val) := by
    change C.eval _ = _
    rw [oneEach_point i j]
    exact hrep i j
  have e0 : f (pt 10 33) = true := p 0 0
  have e1 : f (pt 10 65) = true := p 0 1
  have e2 : f (pt 10 129) = false := p 0 2
  have e3 : f (pt 10 257) = false := p 0 3
  have e4 : f (pt 10 513) = false := p 0 4
  have e5 : f (pt 10 34) = true := p 1 0
  have e6 : f (pt 10 66) = true := p 1 1
  have e7 : f (pt 10 130) = false := p 1 2
  have e8 : f (pt 10 258) = false := p 1 3
  have e9 : f (pt 10 514) = false := p 1 4
  have e10 : f (pt 10 36) = true := p 2 0
  have e11 : f (pt 10 68) = false := p 2 1
  have e12 : f (pt 10 132) = true := p 2 2
  have e13 : f (pt 10 260) = false := p 2 3
  have e14 : f (pt 10 516) = false := p 2 4
  have e15 : f (pt 10 40) = false := p 3 0
  have e16 : f (pt 10 72) = false := p 3 1
  have e17 : f (pt 10 136) = false := p 3 2
  have e18 : f (pt 10 264) = true := p 3 3
  have e19 : f (pt 10 520) = false := p 3 4
  have e20 : f (pt 10 48) = false := p 4 0
  have e21 : f (pt 10 80) = false := p 4 1
  have e22 : f (pt 10 144) = false := p 4 2
  have e23 : f (pt 10 272) = true := p 4 3
  have e24 : f (pt 10 528) = false := p 4 4
  have hy : encL f L_ = Y_ := by
    simp only [L_, encL, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24]
    decide +kernel
  have hnc : ∃ a b : Fin 10 → Bool, f a ≠ f b :=
    ⟨pt 10 33, pt 10 129, by rw [e0, e2]; decide⟩
  have h := H f hy hnc 8 ⟨C, hfan, hsize, fun _ => rfl⟩
  omega

end StateData
end PEqualNP.Outside.L_meta_109267_aux

theorem PEqualNP.Outside.L_meta_109267 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8655971 (5 * i.val + j.val)) C)) :=
  PEqualNP.Outside.L_meta_109267_aux.StateData.from_bound PEqualNP.Outside.L_meta_109267_aux.StateData.bound
