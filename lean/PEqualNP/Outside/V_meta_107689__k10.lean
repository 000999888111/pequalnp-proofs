import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_107689__k10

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
  | fork : BT → List ℕ → BT → BT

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
  | .fork l k r, x => if ltL x k then l.mem x else r.mem x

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
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) &&
    (ws.length != t + 1 || monoOK pM ws) && distOK pD ws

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

def nodesOK (p : List ℕ → Bool) : BT → Bool
  | .lf => true
  | .nd l k r => p k && (nodesOK p l && nodesOK p r)
  | .fork l _ r => nodesOK p l && nodesOK p r

theorem nodesGood {p : List ℕ → Bool} (T : BT) {x : List ℕ}
    (h : nodesOK p T = true) (hx : T.mem x = true) : p x = true := by
  induction T with
  | lf => simp [BT.mem] at hx
  | nd l k r ihl ihr =>
    simp only [nodesOK, Bool.and_eq_true] at h
    simp only [BT.mem, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · rw [leqL_eq x k hx]
      exact h.1
    · split at hx
      · exact ihl h.2.1 hx
      · exact ihr h.2.2 hx
  | fork l k r ihl ihr =>
    simp only [nodesOK, Bool.and_eq_true] at h
    simp only [BT.mem] at hx
    split at hx
    · exact ihl h.1 hx
    · exact ihr h.2 hx

theorem nodesBranch {p : List ℕ → Bool} {l r : BT} {k : List ℕ}
    (hk : p k = true) (hl : nodesOK p l = true) (hr : nodesOK p r = true) :
    nodesOK p (BT.nd l k r) = true := by
  simp [nodesOK, hk, hl, hr]

theorem nodesFork {p : List ℕ → Bool} {l r : BT} {k : List ℕ}
    (hl : nodesOK p l = true) (hr : nodesOK p r = true) :
    nodesOK p (BT.fork l k r) = true := by
  simp [nodesOK, hl, hr]

def limbWord (lo hi : ℕ) : ℕ := lo + hi * 2 ^ 64

structure PackedRead where
  buffered : ℕ
  remaining : ℕ
  limbs : List ℕ

def PackedRead.read (s : PackedRead) (width : ℕ) : ℕ × PackedRead :=
  let low := (1 <<< width) - 1
  if width ≤ s.remaining then
    (s.buffered &&& low, ⟨s.buffered >>> width, s.remaining - width, s.limbs⟩)
  else
    let next := s.limbs.headD 0
    let used := width - s.remaining
    ((s.buffered ||| (next <<< s.remaining)) &&& low,
      ⟨next >>> used, 64 - used, s.limbs.tail⟩)

def packedFields (dict : ℕ → ℕ) (width : ℕ) :
    ℕ → PackedRead → List ℕ × PackedRead
  | 0, s => ([], s)
  | n + 1, s =>
    let (slot, afterSlot) := s.read width
    let (xs, afterFields) := packedFields dict width n afterSlot
    (dict slot :: xs, afterFields)

def packedRaw : ℕ → List ℕ → List ℕ
  | _, [] => []
  | mask, a :: rest =>
    let tail := packedRaw (mask >>> 1) rest
    if mask.testBit 0 then a :: tail else tail

def packedEntry (dict : ℕ → ℕ) (rawWords : List ℕ) (width : ℕ) (s : PackedRead) :
    List ℕ × PackedRead :=
  let (header, afterHead) := s.read (8 + rawWords.length)
  let (ws, afterFields) := packedFields dict width ((header >>> 4) &&& 15) afterHead
  let kept := packedRaw (header >>> 8) rawWords
  ((header &&& 15) :: isort (kept ++ ws), afterFields)

def unpackTree (dict : ℕ → ℕ) (rawWords : List ℕ) (width : ℕ) :
    ℕ → ℕ → PackedRead → BT × PackedRead
  | 0, _, s => (BT.lf, s)
  | _ + 1, 0, s => (BT.lf, s)
  | fuel + 1, count + 1, s =>
    let n := (count + 1) / 2
    let (key, afterKey) := packedEntry dict rawWords width s
    let (l, afterLeft) := unpackTree dict rawWords width fuel n afterKey
    let (r, afterRight) := unpackTree dict rawWords width fuel (count - n) afterLeft
    (BT.nd l key r, afterRight)

def packedTree (dict : ℕ → ℕ) (rawWords : List ℕ)
    (width fuel size : ℕ) (limbs : List ℕ) : BT :=
  (unpackTree dict rawWords width fuel size ⟨0, 0, limbs⟩).1

def limbExpand (dict : ℕ → ℕ) (width limbWidth : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, v =>
    dict (v &&& ((1 <<< width) - 1)) |||
      (limbExpand dict width limbWidth n (v >>> width) <<< limbWidth)

def oneFields (dict : ℕ → ℕ) (width : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, value =>
    dict (value &&& ((1 <<< width) - 1)) :: oneFields dict width n (value >>> width)

def packedSingle (dict : ℕ → ℕ) (rawWords : List ℕ) (width value : ℕ) : List ℕ :=
  let kept := packedRaw (value >>> 8) rawWords
  let ws := oneFields dict width ((value >>> 4) &&& 15) (value >>> (8 + rawWords.length))
  (value &&& 15) :: isort (kept ++ ws)

abbrev bN := BT.nd
abbrev bZ := BT.lf

def table : ℕ := 18446638523814543360 * 18446744073709551616 + 13835058055282163712

def target (x : Fin 7 → Bool) : Bool := table.testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [6, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 5]⟩,
    ⟨.or, [9, 10]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [6, 12]⟩,
    ⟨.or, [14, 13]⟩, ⟨.and, [11, 15]⟩], 16⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 10 := by
  refine ⟨witness, ?_, by decide +kernel, by intro x; revert x; decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def cfRows : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

def cfMask : ℕ := 18446744073709551615

def cfTarget : ℕ := 18419934135154900992

def cfInputs : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

def cfRaw : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

def cfDist : List (ℕ × ℕ) :=
  [(4, 25557635814129664),
  (2, 20530772335132672),
  (8, 26845951868010496),
  (32, 1067499648),
  (16, 69406679941120),
  (1, 31701946570113024),
  (24, 547084075200),
  (28, 65398376460),
  (3, 23882014654464000),
  (14, 912610790932480),
  (30, 13933675011),
  (12, 4286500976721920),
  (7, 26881967328854016),
  (15, 351574228566016),
  (31, 5356224769),
  (6, 26532876707168256)]

def cfNeg : List (ℕ × ℕ) := [(15, cfTarget), (23, cfTarget), (27, cfTarget), (43, cfTarget), (29, cfTarget), (45, cfTarget), (51, cfTarget), (54, cfTarget)]

def cfDict (i : ℕ) : ℕ :=
  if i < 304 then
    if i < 144 then
      if i < 64 then
        if i < 32 then
          if i < 16 then
            ([0, 65535, 16711935, 252645135, 858993459, 1431655765, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295, 1095216660735, 16557098929935, 56294136361779, 93823560602965] : List ℕ).getD (i &&& 15) 0
          else
            ([187647121205930, 225176545447116, 225179981368524, 264913582878960, 280375465148160, 281470681743360, 281470681808895, 281474976710655, 4222189076152335, 14355442858917939, 23925738098196565, 23925742387593215, 45036683478958240, 47851476185251840, 47851476196393130, 47851479048563370] : List ℕ).getD (i &&& 15) 0
        else
          if i < 48 then
            ([48038393173158570, 57421771435671756, 67555025218437360, 71776119077928960, 71777214277877760, 71777214294589695, 71777218572845055, 72057589759737855, 217020518514230019, 361700864190383365, 723401728380766730, 768438411859724970, 868082074056920076, 1080880403494997760, 1085086035472220160, 1085102592318504960] : List ℕ).getD (i &&& 15) 0
          else
            ([1085102592571150095, 1085102596613472255, 1085367506154029055, 1107620934310629215, 1152657617789587455, 1229782938247303441, 2459565876494606882, 2497847057451721386, 3472328296227680304, 3674993371882992384, 3689292520605548544, 3689348813882916864, 3689348814741910323, 3689348818177884159, 3689573991287357439, 3746770586177582079] : List ℕ).getD (i &&& 15) 0
      else
        if i < 96 then
          if i < 80 then
            ([4557430888798830399, 4919131752989213764, 5787213827046133840, 6124988953138320640, 6148820867675914240, 6148914689804861440, 6148914691236517205, 6148914694099828735, 6149102338357723135, 6196766167432910335, 6872316419617283935, 8608480567731124087, 9259542123273814144, 9799982325021313024, 9838113388281462784, 9838263503687778304] : List ℕ).getD (i &&& 15) 0
          else
            ([9838263505978427528, 9847833801217706154, 11529390970613309440, 11574251045037015040, 11574392331742249088, 11574392332281217152, 11574427651397386240, 11574427653553291392, 11574427654081781760, 11574427654092226560, 11574427654092267680, 11574427654260697770, 11574427655439708400, 11574427655692353535, 11574438692158220970, 11577242446809702570] : List ℕ).getD (i &&& 15) 0
        else
          if i < 112 then
            ([11719107999768421026, 12150897202622933152, 12153113714985830536, 12153140206344118432, 12153149033967255552, 12153149036257904776, 12153149036662136992, 12153149036796881064, 12249790989299875840, 12249977903424471040, 12249977906276641280, 12288259087233755784, 12295003594639319200, 12295014586892943360, 12295014589587824800, 12295014589745113600] : List ℕ).getD (i &&& 15) 0
          else
            if i < 128 then
              ([12295014589755599520, 12297266423929547432, 12297641732488560640, 12297641735351828480, 12297642465496268970, 12297783022596030592, 12297791850185490432, 12297791852476139656, 12297791853048758272, 12297791853048793224, 12297818341543772160, 12297818344238653600, 12297818344407040000, 12297818344407081120, 12297827174859843752, 12297828652328593920] : List ℕ).getD (i &&& 15) 0
            else
              ([12297829236444146312, 12297829339523361440, 12297829379609722880, 12297829379609766570, 12297829379620864170, 12297829379778152970, 12297829380182385186, 12297829381765628032, 12297829381891459072, 12297829381900337152, 12297829381900372104, 12297829382294118400, 12297829382304563200, 12297829382304604320, 12297829382439348392, 12297829382461849600] : List ℕ).getD (i &&& 15) 0
    else
      if i < 224 then
        if i < 176 then
          if i < 160 then
            ([12297829382461893120, 12297829382470806152, 12297829382472379040, 12297829382472990720, 12297829382473025672, 12297829382473031840, 12297829382473034240, 12297829382473034410, 12297829382473056255, 12297829382478605055, 12297829382557249455, 12297829382759365563, 12297829383618359022, 12297829383820475130, 12297829383899119530, 12297829383904668330] : List ℕ).getD (i &&& 15) 0
          else
            ([12297829383904690175, 12297834901506011055, 12297848147185155003, 12297922840961417130, 12297923206033637375, 12299236778831751855, 12321755120571230975, 12370169555311111083, 12587190073825341102, 12658122850304700330, 12659524727630441130, 12659530243715891200, 12659530243968536335, 12659530246579202730, 12659530246663417775, 12659530248010858495] : List ℕ).getD (i &&& 15) 0
        else
          if i < 192 then
            ([13522827173100698538, 13527612320720337851, 13835269164735971328, 13871298511510749184, 13871298511519137920, 13889101254044418048, 13889313181676863488, 13889313184898138112, 13889313184910671872, 13889313184910721216, 13889313185112837324, 13889326430589865164, 13892690936171643084, 13902823983795978432, 13902824189954408688, 14178673876263027908] : List ℕ).getD (i &&& 15) 0
          else
            if i < 208 then
              ([14450019894223751304, 14465782733441386688, 14468025737162571968, 14468034567480590528, 14468034567615334600, 14699749187159851008, 14699973484109365248, 14699973487531969536, 14699974363705298124, 14736002834306747392, 14736002834315136128, 14738254665057566720, 14738254668480171008, 14738254668489084040, 14754004313567183040, 14754017507505389760] : List ℕ).getD (i &&& 15) 0
            else
              ([14754017507694136320, 14754017507706719424, 14756269341678813376, 14756269341880667336, 14757170078986272768, 14757170082422194176, 14757320200119158920, 14757381738410590336, 14757382013086384320, 14757382013288448000, 14757382013288497344, 14757390843741259976, 14757394382794312704, 14757394966909812736, 14757394966909865096, 14757395207428033728] : List ℕ).getD (i &&& 15) 0
      else
        if i < 256 then
          if i < 240 then
            ([14757395255531667456, 14757395257822316680, 14757395258752942080, 14757395258761330816, 14757395258765475840, 14757395258765525184, 14757395258900269256, 14757395258954219520, 14757395258954271744, 14757395258963184776, 14757395258966854848, 14757395258967588864, 14757395258967623816, 14757395258967638208, 14757395258967641088, 14757395258967641292] : List ℕ).getD (i &&& 15) 0
          else
            ([14757395258967654399, 14757395258970983679, 14757395259018170319, 14757395259826634751, 14757398570387427279, 14757451553104003071, 14758239696782871759, 14762180406587280605, 14771750482783227084, 14771750701826559231, 14829735431805717965, 14902075604643794638, 14973571339666640844, 14974412466062085324, 14974415777431342284, 14974415777481871311] : List ℕ).getD (i &&& 15) 0
        else
          if i < 272 then
            ([14978919445829767135, 15987178197214944733, 16186184041790226432, 16186184042337591456, 16204163393379156160, 16204163393918124224, 16204198715190198464, 16204198715729174752, 16909585770718358186, 16927600444109941482, 17050888365133589664, 17072280789786094828, 17149969068787297792, 17197745778192984746, 17197820540979511296, 17197820543842822826] : List ℕ).getD (i &&& 15) 0
          else
            if i < 288 then
              ([17197820544402115584, 17197820544983690922, 17207390840222969548, 17216698429492559872, 17216886076613765802, 17216923605465353420, 17216923606038006988, 17216961131453612032, 17216961134316923562, 17216961134889585868, 17216961135462248174, 17293822573129236480, 17294086451893370880, 17294086455919964160, 17338858569413427200, 17339035178468679840] : List ℕ).getD (i &&& 15) 0
            else
              ([17339070224594419840, 17339070225401823360, 17339105547212873888, 17339123001959968896, 17339123135361843200, 17339123138056724640, 17339123138591506560, 17339123139130482848, 17339123139388436480, 17339123139396825216, 17339123139398860800, 17339123139398901920, 17339123139398922240, 17339123139398922400, 17339123139404165360, 17348130476094714048] : List ℕ).getD (i &&& 15) 0
  else
    if i < 448 then
      if i < 368 then
        if i < 336 then
          if i < 320 then
            ([17357084897986003136, 17357137811983089856, 17357137812790505696, 17361376563513262080, 17361376567555522560, 17361553176610775200, 17361588497613373632, 17361588498421776384, 17361588498421825728, 17361623820232876256, 17361640450346250240, 17361641137540956160, 17361641137541017760, 17361641274979971264, 17361641477096079360, 17361641479790960800] : List ℕ).getD (i &&& 15) 0
          else
            ([17361641480317353984, 17361641480329887744, 17361641480329937088, 17361641480868913376, 17361641481122611200, 17361641481122672640, 17361641481133158560, 17361641481135255744, 17361641481138339840, 17361641481138380960, 17361641481138389184, 17361641481138401280, 17361641481138401520, 17361641481138405375, 17361641481139384575, 17361641481188930547] : List ℕ).getD (i &&& 15) 0
        else
          if i < 352 then
            ([17361641481391046655, 17361644792558187507, 17361658038237331455, 17363048877497118965, 17365863670214553855, 17433981653976478193, 17577817561837401072, 17578661999652631539, 17723342345328784885, 17940362863843014904, 18014673391583296000, 18062436906849446570, 18062524863574179840, 18062524866437491370, 18062524867600773120, 18062524867779689130] : List ℕ).getD (i &&& 15) 0
          else
            ([18082228416801733360, 18084767257870336000, 18084954904991541930, 18085032171453214960, 18085043205308416000, 18085043208171727530, 18085043209350738160, 18085043209519168250, 18158790778715962368, 18206079296368868520, 18216212550151634124, 18225219886847425772, 18226345803934399728, 18229445395933298688, 18229670571670293708, 18229670572478745804] : List ℕ).getD (i &&& 15) 0
      else
        if i < 400 then
          if i < 384 then
            ([18229710309516177648, 18229723550950883328, 18229723554386857164, 18229723554993205488, 18229723555195321596, 18350759642045021866, 18374403900871474942, 18374686479671623680, 18374686483949813760, 18374779942438196480, 18374873400926579200, 18374897590182395904, 18374910783466294272, 18374910784321880064, 18374910784321932288, 18374948167717285376] : List ℕ).getD (i &&& 15) 0
          else
            ([18374950366488883200, 18374950366740480000, 18374950366740541440, 18374961361856821760, 18374963560880077824, 18374966855136706560, 18374966857988876800, 18374966858357981184, 18374966858559258624, 18374966858559310848, 18374966859129744896, 18374966859163238400, 18374966859163299840, 18374966859331074560, 18374966859364629504, 18374966859414896640] : List ℕ).getD (i &&& 15) 0
        else
          if i < 416 then
            ([18374966859414940160, 18374966859414948864, 18374966859414958080, 18374966859414961920, 18374966859414962175, 18374966859415944975, 18374966859418304307, 18374966859431673855, 18374966923839471375, 18374967078458294067, 18374967589559402410, 18374967954631622655, 18379189048491114255, 18389041707765399552, 18389322302273879859, 18398892597513158485] : List ℕ).getD (i &&& 15) 0
          else
            if i < 432 then
              ([18413248040372076424, 18419722480223518720, 18419722480234004480, 18419899089289257120, 18420003538605178880, 18420003541300060320, 18420003542883434240, 18420003542893920160, 18422255372778602496, 18422255377067868072, 18422537225712435200, 18422537229990625280, 18422537230001766400, 18422724872833597440, 18422724875696908970, 18422724877111787520] : List ℕ).getD (i &&& 15) 0
            else
              ([18422724877122972330, 18422762110200053760, 18422762113631571080, 18422762114489437320, 18422799639624286208, 18422799643913678506, 18422801795697868800, 18422801799987261600, 18422812833763819520, 18422812838053214890, 18422817605466914560, 18422818185293070336, 18422818189582466952, 18422818288372285440, 18422818292661682080, 18422818331321958400] : List ℕ).getD (i &&& 15) 0
    else
      if i < 528 then
        if i < 480 then
          if i < 464 then
            ([18422818334185269930, 18422818334753475720, 18422818335326138026, 18422818335359037600, 18422818335527467690, 18422818335600213760, 18422818335609126792, 18422818335610699680, 18422818335611289600, 18422818335611333290, 18422818335611354880, 18422818335611355050, 18422818335616925695, 18424225727680348160, 18424225731970072495, 18429010879589711808] : List ℕ).getD (i &&& 15) 0
          else
            ([18432107379212156928, 18432332554901966028, 18432332555757604044, 18432387754677305088, 18432388626559008768, 18432388629994982604, 18432388630837264128, 18432388630850633676, 18441677527564681216, 18441677528422547456, 18441902704110128332, 18441958921796059136, 18441958925232032972, 18441958926089912302, 18442240478124441600, 18442240478360371200] : List ℕ).getD (i &&& 15) 0
        else
          if i < 496 then
            ([18442240478376099840, 18442505387664998400, 18442505391707320560, 18442505391958978800, 18442520853841248000, 18442521880339415040, 18442521884381737200, 18442521884617670400, 18442521884633399280, 18445055227891548160, 18445055228143861760, 18445336673056194560, 18445336677098516720, 18445336677350834170, 18445618178097414144, 18445899631599550464] : List ℕ).getD (i &&& 15) 0
          else
            if i < 512 then
              ([18445899635894321148, 18446462598732840960, 18446462601596108800, 18446462601966649344, 18446462602155393024, 18446462602168762368, 18446462602741415936, 18446462602759372800, 18446462602769858560, 18446462602775101440, 18446462602943528960, 18446462602977214464, 18446462603011031040, 18446462603022172160, 18446462603024400384, 18446462603026759680] : List ℕ).getD (i &&& 15) 0
            else
              ([18446462603027742720, 18446462603027742975, 18446462603027746575, 18446462603027755827, 18446462603027808255, 18446462667452252175, 18446462968099962965, 18446463479201071308, 18446463698244403455, 18446479160126672655, 18446518897164104499, 18446556426588345685, 18446612720724707464, 18446639212082995360, 18446649520004508160, 18446650245854003200] : List ℕ).getD (i &&& 15) 0
      else
        if i < 560 then
          if i < 544 then
            ([18446650248717314730, 18446650250148904960, 18446650250148948650, 18446674529599094784, 18446674532832952512, 18446674533893996544, 18446674533894045888, 18446686903399861248, 18446687775278235648, 18446687778714209484, 18446687779573137408, 18446687779573189836, 18446725304702468096, 18446725308997431022, 18446726485818470400, 18446727168718274560] : List ℕ).getD (i &&& 15) 0
          else
            ([18446727173013237920, 18446727512315658240, 18446727516357980400, 18446727516610560000, 18446727516610621680, 18446738550381608960, 18446738554676574970, 18446740757994799104, 18446740762289765628, 18446742974197923840, 18446742978476179200, 18446742978492825600, 18446742978492890880, 18446743704342364160, 18446743708637265920, 18446743708637331370] : List ℕ).getD (i &&& 15) 0
        else
          if i < 576 then
            ([18446743850371252224, 18446743854666219468, 18446744004990074880, 18446744009285042160, 18446744069414584320, 18446744069414588175, 18446744069414597427, 18446744069414649855, 18446744069415567375, 18446744069420154965, 18446744069431296255, 18446744069667229455, 18446744070273577779, 18446744070846240085, 18446744071705233544, 18446744072109465760] : List ℕ).getD (i &&& 15) 0
          else
            if i < 592 then
              ([18446744072266754560, 18446744072277852160, 18446744072277895850, 18446744072648442048, 18446744072837188608, 18446744072850505728, 18446744072850558156, 18446744073423220462, 18446744073441177600, 18446744073451663520, 18446744073456844800, 18446744073456906480, 18446744073625336570, 18446744073659022588, 18446744073692774400, 18446744073692839680] : List ℕ).getD (i &&& 15) 0
            else
              ([18446744073703980970, 18446744073706209228, 18446744073708568560, 18446744073709486080, 18446744073709529770, 18446744073709538508, 18446744073709547760, 18446744073709551360, 18446744073709551615] : List ℕ).getD (i &&& 15) 0

noncomputable def cfT0 : BT :=
  packedTree cfDict cfRaw 10 7 64 [16069467433830604851, 14561031797313690226, 5424595217116608768, 12934489468027544168, 3632463242888160900, 9548196526463405056, 11569113428557565079, 926161314612938932, 8697718401070418724, 1739349928092161924, 231540345833104429, 8659947315225301734, 3704511765971941009, 4819982133596991056, 3931846299040570899, 3334972050570929283, 926161417692217791, 10428437664576932756, 14836380595647208038, 14670489933900462464, 16021296985282575465, 8668868752677496328, 10739073093619300093, 9839697998674880780, 9662337434766401825, 9596476522924479011, 15728404305960730934, 13792350976777617800, 9562834393478750349, 5128887825440409175, 3333171737474980738, 16303654528356320307, 10527568575329000229, 1396489178394678752, 6404278671313823245, 3774387922298684124, 10475234498008651184, 1601069447611549963, 3179783688377]

noncomputable def cfT1 : BT :=
  packedTree cfDict cfRaw 10 7 64 [16454570640223418404, 15098650102510460498, 14244332668809665216, 9387850958046245933, 3759948983935123819, 10478472557336532656, 5052116389099495307, 1634864290505779587, 7136957923301145785, 7602998148966295604, 12734234333056846737, 13268862393219973958, 2288642638553856278, 6530450310660729357, 17955365361039651556, 11965256631053869265, 1361312359260565061, 1634864071363660066, 9604930516952717497, 8384093717649602596, 10494028446232812100, 1356091613708835528, 9387635471025714270, 2607097916791951735, 4820079620786493112, 3334332821753923458, 16460833456358373412, 8657095265889099266, 9386315742553618715, 16514214974928425411, 2669816006388715729, 9447559781213877000, 2073402186041002263, 943435811591224696, 16465900010973579302, 15106812887572487682, 586748997328470552, 2239323114898031946, 9430698085363229325, 2629074079023580176, 20324536]

noncomputable def cfT2 : BT := BT.fork cfT0 [4, cfDict 90, cfDict 180, cfDict 403, cfDict 512, cfDict 564] cfT1

noncomputable def cfT3 : BT :=
  packedTree cfDict cfRaw 10 7 64 [16196937477445850404, 5274972779908243845, 15222981011681656366, 15151777329730106500, 9750165187345855188, 2514858273706435729, 3339740694533785882, 16470586880419992037, 5900047947230961154, 1388965458724568548, 8957010003665060638, 1413235588915408017, 5733966903371843871, 14214535325252080007, 6020267167249502791, 3937432607307408482, 4970164488219215829, 5807713315162048801, 15205074354332799512, 10459659578841633490, 2415659285462775092, 13033577468832459789, 5623043420231713912, 6976546607787690251, 5425511596261946548, 15240819631894598060, 8085210149897706098, 1320372187489421102, 13393865439441558541, 11387662144869909516, 5115284533229666955, 5263474351305582466, 16646226700890167348, 15071347246536463058, 835436537544227232, 1356400984517867597, 1921142986253]

noncomputable def cfT4 : BT :=
  packedTree cfDict cfRaw 10 7 65 [18210693021886000164, 15107158423831912070, 834587719701150000, 1901918419344801630, 13362340345267590669, 10883258986606511760, 5088355294844841931, 7569308581745584002, 16537858351885750695, 8657160432085703234, 9387362795450901806, 5722328672645600019, 11100562016299475154, 5087020015847240395, 3346232221134677763, 653816907946238405, 10494567827481775278, 1901406633292776560, 11687593255361095433, 15231035696057475217, 6976567764271172882, 5425953599936312525, 3585503075124679032, 15108533643369061363, 5538874602305932688, 13999155184426824779, 2625542331723150149, 4950812652833878892, 8056138228359712642, 18223095238505061412, 14818823075348054598, 15956413103151260783, 16647858197406828284, 16181764660970942413, 656386046787106025, 10495421452231855758, 2014135712159689696, 1875818249]

noncomputable def cfT5 : BT := BT.fork cfT3 [4, cfDict 185, cfDict 318, cfDict 403, cfDict 447, cfDict 512] cfT4

noncomputable def cfT6 : BT := BT.fork cfT2 [4, cfDict 151, cfDict 181, cfDict 332, cfDict 403, cfDict 531] cfT5

noncomputable def cfT7 : BT :=
  packedTree cfDict cfRaw 10 7 64 [12477408110472557092, 1285084004395721286, 8665191920583709801, 5115252897453631569, 5148217310499338787, 2677329029159735715, 11620566463278981446, 9116718879121491099, 5420667509723138322, 1883712157456693780, 2469829846102032202, 13728399579875439791, 9858926445636128018, 5553739391052407085, 10167990931195220344, 16225845562335695576, 5970234990673732165, 3299046896234538109, 15891259787160208957, 7534957907232972946, 10167479475567497517, 9308281348779872978, 15192481153123000903, 3290039898842211439, 15458920545099335593, 12146820946629786322, 9880779619601741101, 10519365748881494746, 2415255008782921064, 11190163200363648649, 4951603649771825297, 9877219188318451362, 125903264631329500]

noncomputable def cfT8 : BT :=
  packedTree cfDict cfRaw 10 7 65 [18264375577939742244, 15718804685358440214, 2068807236776476494, 3632313350577406349, 2776781383822100221, 7535013998029467604, 9879285566909381957, 10495447007289660518, 15764252787677677672, 7081626372250416239, 2625554763505939938, 13185827332004208278, 6775160344387356961, 9879760659011887563, 10500248729186801637, 2014852181455381048, 13791101935922222473, 4076219974420035665, 9881010818764963243, 11390851257632037875, 1471654620066354285, 8669948732376378910, 18222205544619872701, 14854132281199107990, 16305235993182726511, 1476929935592380156, 6382159678723616734, 9591530781076265380, 10818888315425070295, 7009568760941110633, 6163488305416652443, 10993814943037684060, 656386304485326283, 84794302983262078]

noncomputable def cfT9 : BT := BT.fork cfT7 [4, cfDict 239, cfDict 306, cfDict 403, cfDict 447, cfDict 512] cfT8

noncomputable def cfT10 : BT :=
  packedTree cfDict cfRaw 10 6 32 [7497192473387973157, 10527571873998113681, 1356713245840584160, 14649567629540325129, 5101383515388211345, 8052637934414134722, 7497333210876140069, 13273598218191063953, 9462146179516357125, 2668169564931858522, 6267909213669623482, 8052831448212724386, 18165964631502675493, 14001831847188619606, 17259273575237128315, 593935489282492737, 3179786369077]

noncomputable def cfT11 : BT :=
  packedTree cfDict cfRaw 10 6 32 [18172157080990850597, 4781847932331975254, 2720408564341024075, 3850509887646437736, 5814113390093274168, 9890889417232532386, 6178670520209982270, 5445248035146970088, 3246877787721797193, 11602260365349939349, 1096667671220914501, 9893160883400529197, 15301561075617530967, 9569600876422121184, 5445248095276546326, 13335923917525903241, 11620275863371704468, 470677650222661]

noncomputable def cfT12 : BT := BT.fork cfT10 [5, cfDict 37, cfDict 90, cfDict 185, cfDict 512, cfDict 564] cfT11

noncomputable def cfT13 : BT :=
  packedTree cfDict cfRaw 10 7 65 [6620664069472303157, 17952806376914518865, 5445248129636284692, 3850512842583515013, 5861401186180666616, 1622824244251547554, 6602931144343196857, 13273566352482323345, 5895594139973105941, 9589744864082619913, 10270823513088254165, 15606452745880817989, 7467620604377995350, 5016875043721139329, 8293018302398443081, 3832077992046318308, 2408196902664410808, 16200777360430992715, 3334262471263442010, 9894868957970617733, 6104935750299436462, 13273570227132269395, 833565617815861526, 9463229094380975416, 13337049885380940139, 12541763625246938156, 15196370964351036997, 16200923602993679697, 3334262471459529818, 961380962755728743, 16454711398282184110, 15395324727997062386, 5020965311321758432, 6810256665507908398, 6548468978367704589, 1958579501803705060, 12541787339784642774, 7125920432117329477, 16201185286761090401, 3334262454464210010]

noncomputable def cfT14 : BT := BT.fork cfT12 [5, cfDict 80, cfDict 239, cfDict 332, cfDict 403, cfDict 447, cfDict 512] cfT13

noncomputable def cfT15 : BT := BT.fork cfT9 [4, cfDict 255, cfDict 332, cfDict 403, cfDict 447, cfDict 512] cfT14

noncomputable def cfT16 : BT := BT.fork cfT6 [4, cfDict 239, cfDict 258, cfDict 403, cfDict 512, cfDict 564] cfT15

noncomputable def cfT17 : BT :=
  packedTree cfDict cfRaw 10 7 64 [2043201110014342693, 5020965255730938452, 7215580631971284526, 6548469425044303373, 4840883263321096932, 12541791531672723670, 3667155918300851781, 1638225280557320549, 7764860140329669837, 13557306049354616081, 11696882163794634006, 12053679535088181611, 12433691265992411349, 6085588951470982981, 5423933231062936482, 17895854204712827429, 9632787648228336213, 6546146195234497872, 12504622740929664548, 13300856030492975877, 9897770043148067930, 10782205395086149031, 6796329733516712632, 17660494464730639241, 6368189347033446485, 9819438771010104034, 10978325177541507621, 5048400309327209046, 2703925244359724933, 17894028341585843900, 6079851063210955870, 7059485199953061112, 17894040436203583572, 3180019618917]

noncomputable def cfT18 : BT :=
  packedTree cfDict cfRaw 10 7 65 [10696322159902358053, 6796413296336728292, 3250114751053080457, 17894047033273612373, 10696040681534149742, 5445348663849414880, 13338597997425397385, 1083500547016906656, 17894460603354133575, 674614019815429237, 18024844411467417407, 8320563541670440220, 9153930807369422588, 2134184083093554759, 16463454433288148504, 5508438641034387794, 9074917300498869773, 10919366600614367972, 13300675743804917255, 17285186901184471161, 16236026280714953041, 16071473648155906551, 17894526588010444423, 10701107231400154240, 833741539681272560, 9463774452314289530, 13339868964705767947, 3606189588655304852, 17335908789490388300, 670211761262269570, 10725921454986315823, 5657097011186139888, 1099443849]

noncomputable def cfT19 : BT := BT.fork cfT17 [5, cfDict 103, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT18

noncomputable def cfT20 : BT :=
  packedTree cfDict cfRaw 10 7 64 [12430700871570996261, 13413234093664592726, 7157522191906846752, 513615027229544969, 5911997420543338645, 2358238382694238548, 9897880727139702088, 10772083325400025133, 6395686937798410872, 10313443418357378441, 147178804966766741, 2354860817190979934, 640451575314683308, 10801075144925437714, 7102750430057497272, 18167712372998285193, 11676112378742864021, 7604378038459925859, 4473519180022480405, 9435206254008739105, 5916570278051271764, 9893161671551227873, 4473519729781278894, 9995902895821432098, 12647612513356240852, 7136197191273514312, 10704203457119878181, 16308158641571401200, 831275799798583862, 17335736107981438729, 9607394355527738512, 661894219086252319]

noncomputable def cfT21 : BT :=
  packedTree cfDict cfRaw 10 7 65 [10716716176621074725, 5278083879072404055, 16943944935294975625, 17460282388500443284, 9604295114224534872, 10041700382759274863, 4984914300637091205, 6134105984365818965, 5569719402120799922, 16686493995092568373, 8729455795517346514, 10616339718441612078, 3760058417340957414, 2701126110494808153, 6116092685376433785, 3339759290807412115, 5283816272056356158, 10807564252094647198, 6350892765365975508, 5201227821070654793, 16350127497565299861, 3347623002125453655, 16560393547070870919, 7864815244479651410, 15156724606025706542, 2701257744326808294, 6152121482407915117, 5287651361097443281, 10817978757516938135, 7012921360817109476, 16153964591197167177, 11405742926401263521, 11859569011792893963, 5286666206195450041, 7916446]

noncomputable def cfT22 : BT := BT.fork cfT20 [5, cfDict 147, cfDict 185, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT21

noncomputable def cfT23 : BT := BT.fork cfT19 [5, cfDict 130, cfDict 239, cfDict 263, cfDict 403, cfDict 512, cfDict 564] cfT22

noncomputable def cfT24 : BT :=
  packedTree cfDict cfRaw 10 7 64 [6108275644376046885, 10545064976682630132, 16751503397896475365, 5973904335518164117, 3348749004037835102, 6107149739465397735, 13831773526091415276, 17605910098436355156, 2580938485474301123, 17952903749758243667, 15084913361648171057, 15219794351636960051, 8056050543282308434, 6110808918210080037, 15110866270613197044, 11476676616010225536, 3818231484055963981, 14186397431938448661, 961317728094179927, 2681608895691822470, 6199445493662168733, 8922004145235520465, 5651812285048656467, 2682101477325823561, 13012276961445492781, 4996958841256535269, 5660542383411252831, 18174888884116985169, 16471046972806722645, 336107]

noncomputable def cfT25 : BT :=
  packedTree cfDict cfRaw 10 7 65 [6139229094179549989, 17002307874213660396, 17559344009060267156, 4994561003905566040, 1359182534583602927, 12778424349939152222, 17633195992632349727, 5438964524602018139, 6158758437645613845, 6851374935623153388, 2703870095906799301, 12435908533751270963, 17559909844903257406, 6056995533912486484, 1535862805487675081, 12436003529261670007, 842548131183194437, 6075009960608707157, 9134800185205223109, 14507377277847651668, 1091369173302137994, 8672971135728883806, 9653872990062991101, 14220043003724940641, 6335937232490551261, 3298139393165364677, 6987077022227220824, 7432454473888446229, 128354]

noncomputable def cfT26 : BT := BT.fork cfT24 [5, cfDict 151, cfDict 235, cfDict 332, cfDict 399, cfDict 512, cfDict 564] cfT25

noncomputable def cfT27 : BT :=
  packedTree cfDict cfRaw 10 7 64 [6178774926573235989, 10078024129628704732, 11283076020867619925, 3995069157758985612, 6474985901460976214, 3298140217799155141, 14220726899998967129, 6753083173980428987, 11224477477526828997, 14510012807375471965, 6851517506670648835, 1547741928703858041, 8957419397011831775, 6196034265537074766, 17635064754791118780, 13571028738953886805, 6202437820556793337, 18427698323568066236, 8959375430999899221, 6211163545854039585, 3493762138522398076, 10204899453093379158, 6851523622704574229, 1549712253680293262, 558061945199]

noncomputable def cfT28 : BT :=
  packedTree cfDict cfRaw 10 7 65 [6120660544225392933, 10798600121547574764, 15876901434975116373, 6168203424889066902, 5759071842435704540, 17029607641456766037, 6188768689218409814, 17506711071133858804, 17605966173532451924, 6123475289138025720, 18227287041577910260, 17606038741300737108, 7773590936359310613, 6308216386570605138, 4099566604876588422, 6177761476259961113, 9680431639111804754, 6216803795372113173, 15156985447979554036, 11476660106190493793, 9604523812647306593, 5314112637381200367, 1526238752165977989, 3025879262224001022, 9085212620153749013, 1525099684446475561, 10942]

noncomputable def cfT29 : BT := BT.fork cfT27 [5, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 533, cfDict 564] cfT28

noncomputable def cfT30 : BT := BT.fork cfT26 [5, cfDict 151, cfDict 239, cfDict 332, cfDict 393, cfDict 512, cfDict 564] cfT29

noncomputable def cfT31 : BT := BT.fork cfT23 [5, cfDict 151, cfDict 185, cfDict 403, cfDict 484, cfDict 512, cfDict 564] cfT30

noncomputable def cfT32 : BT := BT.fork cfT16 [5, cfDict 90, cfDict 185, cfDict 403, cfDict 512, cfDict 564, cfDict 564] cfT31

noncomputable def cfT33 : BT :=
  packedTree cfDict cfRaw 10 6 32 [13021288149419981861, 16236241785007628628, 10573258210576257715, 4596749192877016395, 15405456686695857685, 5426566369778119904, 13364595915486668107, 11423752995584759548, 6281809196165196235, 5425605038490969986, 13022687003239414821, 15405494411421637812, 14672456404771584480, 14075769459509572951, 12046702553545229030, 17503172154655109269, 3349593384944077147, 448]

noncomputable def cfT34 : BT :=
  packedTree cfDict cfRaw 10 6 32 [18214659799557307429, 14672174900773634646, 13398373591318013289, 2700502481275934484, 6281612117846209018, 8164127863467089826, 11297236327549025317, 926485176369668694, 14805747796350215531, 3851382468980725500, 15219777876170126196, 16182890535175156434, 962296114647971021, 12740033078310407387, 14762528397293240918, 14839525420618753391, 4542252766841689900, 491710910395085]

noncomputable def cfT35 : BT := BT.fork cfT33 [5, cfDict 185, cfDict 332, cfDict 403, cfDict 453, cfDict 512, cfDict 564] cfT34

noncomputable def cfT36 : BT :=
  packedTree cfDict cfRaw 10 6 32 [10749313831156284949, 5968258664466540016, 14643098107467656969, 12945529332765325461, 4250313323352885596, 4973074140260488651, 5782487076544832084, 1545526864029716357, 15606429868737512126, 4314822551337820433, 5968513751115358548, 1544683714704908165, 8689034981447911422, 9895204958756076829, 6137642381260870215, 75000]

noncomputable def cfT37 : BT :=
  packedTree cfDict cfRaw 10 6 33 [13178191312442847797, 4189837847631059652, 2736030408080999754, 6122975645345048661, 6778723971023288226, 10749520931292150309, 6193777295413292408, 7731407486205484681, 17633178405772847253, 16759525249067421019, 9896753328825978157, 10783670820746957532, 6540554466715839912, 3308058627290617485, 16035449879474100085, 16759538307500961746, 9898494955244467501, 8147678]

noncomputable def cfT38 : BT := BT.fork cfT36 [5, cfDict 239, cfDict 293, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT37

noncomputable def cfT39 : BT := BT.fork cfT35 [5, cfDict 218, cfDict 332, cfDict 403, cfDict 459, cfDict 512, cfDict 564] cfT38

noncomputable def cfT40 : BT :=
  packedTree cfDict cfRaw 10 7 64 [3256921209209091621, 1359675196960121431, 3308058970278208905, 16035453521606367305, 16759635064524212242, 13232231802830631213, 8801601106750301364, 11698422386177491531, 2707739654209471671, 6281753920508480378, 8057862813587403682, 16402768645640234549, 11395630516197219508, 16237496746900832079, 7964999349038110063, 17894419058135495380, 15374999223405139293, 1696042185506257048, 16309501777249946475, 11494688179875476893, 6736845662694377814, 106072728512902693, 15529974316163752535, 7158187353223580527, 14221864207910745570, 2749274224097548437, 6896741035220502876, 18114136504083715509, 13125019664013417653, 7086156203299294048, 2697964922823546431, 6281831917105668726, 8275643081688501730, 7103622693]

noncomputable def cfT41 : BT :=
  packedTree cfDict cfRaw 10 7 65 [10785549730293210661, 16237332500613802616, 4577164061592147601, 9609132965670913370, 15763598541089757807, 16309436048144190319, 2697615235176224430, 6268355890278001454, 9609502401618162402, 6552602608727841599, 6883008208761982853, 8168394518486287707, 10790334804393975333, 6734849441343324024, 15884158663181203337, 5115493624678676629, 8888970458871334242, 11655166945970347557, 11238602436626997847, 13796942387070510468, 16644708661119244397, 8060921662439655778, 18294282603453781551, 9085329296738313254, 6012268279945368945, 6270102879701268630, 1432521865017364449, 16237482034197946711, 10893893412547811099, 8564922391945250141]

noncomputable def cfT42 : BT := BT.fork cfT40 [5, cfDict 239, cfDict 332, cfDict 403, cfDict 419, cfDict 512, cfDict 564] cfT41

noncomputable def cfT43 : BT := BT.fork cfT39 [5, cfDict 239, cfDict 301, cfDict 403, cfDict 512, cfDict 512, cfDict 564] cfT42

noncomputable def cfT44 : BT :=
  packedTree cfDict cfRaw 10 6 32 [7046858626709255717, 11293771533139239512, 14679647798121342330, 13513436297743718273, 13300811346525650716, 9899922629217220043, 6206368059931450551, 14679647692986371064, 12970299131772885017, 7617299433949858140, 4442757695298598437, 15906020490214351449, 215145611660109177, 7522642986727963736, 1148805018726434801, 1569120]

noncomputable def cfT45 : BT :=
  packedTree cfDict cfRaw 10 6 32 [6357959922789048086, 575431648013191932, 6672093827362651224, 14519992419780432907, 10989349193881747638, 9538674461090777976, 13331461002626121609, 10389754183850653848, 8268810717053830539, 10956127976080727590, 16312094962168630264, 4595220693382901807, 14231656046229702017, 9317883313501077791, 155281865]

noncomputable def cfT46 : BT := BT.fork cfT44 [6, cfDict 6, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT45

noncomputable def cfT47 : BT :=
  packedTree cfDict cfRaw 10 5 16 [7500385195510836518, 102256249447047777, 1655240195079611919, 8037104682564477288, 13301584933738127489, 6625182470552103958, 9335897829326709344, 1785725026245]

noncomputable def cfT48 : BT :=
  packedTree cfDict cfRaw 10 5 16 [6351491328379502358, 17394920580093319928, 17259344429154721899, 5296831044890117505, 18380889095716930141, 2736104105711969800, 6740063867728191848, 5762]

noncomputable def cfT49 : BT := BT.fork cfT47 [6, cfDict 26, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT48

noncomputable def cfT50 : BT :=
  packedTree cfDict cfRaw 10 5 16 [9017905745291230998, 16312609758930057481, 2751209390803001495, 15607266136981965182, 11813329589175266341, 17393086416054907232, 52901218282987703]

noncomputable def cfT51 : BT :=
  packedTree cfDict cfRaw 10 5 17 [7507756321463875878, 220194264695677537, 6488629496264988175, 2360979540344367256, 882184557146622344, 14101161843077978286, 10372004975290347872, 12541462999128543113, 30806173848]

noncomputable def cfT52 : BT := BT.fork cfT50 [6, cfDict 47, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT51

noncomputable def cfT53 : BT := BT.fork cfT49 [6, cfDict 37, cfDict 130, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT52

noncomputable def cfT54 : BT := BT.fork cfT46 [6, cfDict 22, cfDict 48, cfDict 151, cfDict 239, cfDict 403, cfDict 564] cfT53

noncomputable def cfT55 : BT :=
  packedTree cfDict cfRaw 10 6 32 [13769209124603510550, 1588854869987366413, 1026000537332878463, 4334167630384348950, 17393209885895186959, 14918602166974439663, 17624980143693242499, 17866167866318054460, 9497886678433653344, 1589769665364872969, 17895256598753185727, 6359351333748496450, 4898887547986920188, 4586584]

noncomputable def cfT56 : BT :=
  packedTree cfDict cfRaw 10 6 32 [6377679805568188182, 16312609901200819964, 8019086157306765595, 17337111517604490820, 2878188409239823430, 17393218357458624865, 11613624971081900323, 1622720324047963525, 11004848317809262358, 16312376437127007480, 18430283215429706047, 1458645324515985796, 4887076075810101378, 4545947064571890577, 386895062548]

noncomputable def cfT57 : BT := BT.fork cfT55 [6, cfDict 69, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT56

noncomputable def cfT58 : BT :=
  packedTree cfDict cfRaw 10 6 32 [10978112047607627542, 16312407223463073528, 8037101450243187023, 18183633233590490757, 16454724327589828694, 9633069341711524450, 6549527442598274586, 12594751289613771492, 16183948141914376005, 9911175296430826586, 11004852161806747055, 10119988457751468792, 2096067349898964873, 12784560888096684185, 1638789401963104656, 7773886752837114174, 5313]

noncomputable def cfT59 : BT :=
  packedTree cfDict cfRaw 10 6 33 [11090139088338468374, 10917125591845853944, 7428333707372900233, 12784560895277332633, 1638789550139476380, 7773890566768073175, 13701775555060932609, 16314448370541923606, 2777319846690533739, 7578532296730614270, 10359879523534728162, 1754988345996787238, 14244755488987931241, 1592725151131047571, 1909005185130568255, 12385570658408765570, 28718762017]

noncomputable def cfT60 : BT := BT.fork cfT58 [6, cfDict 90, cfDict 239, cfDict 332, cfDict 359, cfDict 403, cfDict 512, cfDict 564] cfT59

noncomputable def cfT61 : BT := BT.fork cfT57 [6, cfDict 82, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT60

noncomputable def cfT62 : BT := BT.fork cfT54 [6, cfDict 49, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT61

noncomputable def cfT63 : BT := BT.fork cfT43 [5, cfDict 239, cfDict 332, cfDict 403, cfDict 459, cfDict 480, cfDict 564] cfT62

noncomputable def cfT64 : BT :=
  packedTree cfDict cfRaw 10 6 32 [16461770005837479462, 17393398677376328034, 1119598269285163439, 2071134783543867911, 16713247480593553538, 10917234512141218145, 2746771457622622089, 17336745288359681662, 14234631626706576514, 9813213329727260671, 9592842192406124064, 17441282896290838681, 2359365265074915726, 856356282758109383, 13701716192170447266, 72992]

noncomputable def cfT65 : BT :=
  packedTree cfDict cfRaw 10 6 32 [1478016968326954534, 589841355460305510, 9437461511271229011, 3425434339442320592, 8690104639966043656, 9916207349908247682, 11066224710440273967, 11462237068632818424, 9216271720132489, 13982518409112516762, 2359365615114750370, 856361849035725330, 9813213331069444930, 5701766199252031120, 3606224867986438298, 2503463257183848869, 2326294]

noncomputable def cfT66 : BT := BT.fork cfT64 [6, cfDict 130, cfDict 239, cfDict 308, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT65

noncomputable def cfT67 : BT :=
  packedTree cfDict cfRaw 10 6 32 [11004868933653937942, 16312675504421114104, 1118450576072684087, 9910522572649235849, 4545866774571436351, 1596876907238856232, 3223774877598493823, 15848557968220264633, 10057338216473162082, 14352546665415274313, 5973974752916272280, 3349313053502917005, 16713250539783887166, 5449154963993776738, 1224845633090]

noncomputable def cfT68 : BT :=
  packedTree cfDict cfRaw 10 6 33 [1493493694017207590, 10060840995842937446, 13399503240731108943, 11477867728087442640, 17625232066056969483, 5304522276105216185, 11066239824430287775, 11462478892472515060, 13085453138501449, 7126895184653710490, 9713032159958329298, 12734478364001074470, 837469025023283816, 13395000805040137869, 11477886488508786592, 17625491550801138379, 1428031494158654660, 3]

noncomputable def cfT69 : BT := BT.fork cfT67 [6, cfDict 151, cfDict 185, cfDict 308, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT68

noncomputable def cfT70 : BT := BT.fork cfT66 [6, cfDict 141, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT69

noncomputable def cfT71 : BT :=
  packedTree cfDict cfRaw 10 6 32 [11082007920680206102, 10233057766832130012, 9063930068023930821, 18183876346976296460, 6400165207720351943, 15128885058579517948, 5748156644417759136, 4052982912786352525, 11013267402865949990, 17393864870418241012, 1405671067540874099, 5300208744819279263, 4545884091879362063, 16786140990250231354, 0]

noncomputable def cfT72 : BT :=
  packedTree cfDict cfRaw 10 6 32 [18380949293982056214, 2754794593034507835, 7587698908005874237, 16713249436907853809, 10494547882724536675, 13818609910106038213, 14236106869560034704, 10466301287468470703, 10359846289638764485, 14524565944145003921, 18380957265443033565, 2160700045253092934, 340005717632998553]

noncomputable def cfT73 : BT := BT.fork cfT71 [6, cfDict 151, cfDict 232, cfDict 332, cfDict 403, cfDict 512, cfDict 564, cfDict 591] cfT72

noncomputable def cfT74 : BT :=
  packedTree cfDict cfRaw 10 6 32 [11040007526309411622, 12782552685886387436, 4595251294791427255, 5561706380241127827, 11041414896523434360, 12782592268362922220, 16702055605521769699, 5926480166407004499, 6431980682495441702, 5038500227088728060, 7583294230047882329, 14241847824062170097, 10759035277743068302, 23638519918533]

noncomputable def cfT75 : BT :=
  packedTree cfDict cfRaw 10 6 33 [4545919001370033942, 1609613650752902744, 6394854563087013439, 4545918726491897622, 1610458075733366362, 6538969765121513983, 6481064895362858774, 8213538170811806972, 18183692498154617945, 1547229023686121847, 11652469141610951014, 2770513724758790085, 15877861583579996087, 382]

noncomputable def cfT76 : BT := BT.fork cfT74 [6, cfDict 151, cfDict 239, cfDict 332, cfDict 344, cfDict 403, cfDict 512, cfDict 564] cfT75

noncomputable def cfT77 : BT := BT.fork cfT73 [6, cfDict 151, cfDict 239, cfDict 301, cfDict 403, cfDict 459, cfDict 512, cfDict 564] cfT76

noncomputable def cfT78 : BT := BT.fork cfT70 [6, cfDict 151, cfDict 197, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT77

noncomputable def cfT79 : BT :=
  packedTree cfDict cfRaw 10 6 32 [13769302033341808406, 2621296358588880481, 15877869280151403610, 1840244474760681865, 11868730434416243049, 4595247219100667333, 7349617945443420569, 13769307530900221718, 2767460967729010279, 18183749672765188911, 6465757677438654892, 17394922386194280700, 511142507412809475]

noncomputable def cfT80 : BT :=
  packedTree cfDict cfRaw 10 6 32 [18381008667613421334, 1617917163060794996, 8466510515157758719, 3393028832846233366, 15995758831496799864, 18183816742975896665, 14335634508911253987, 11416560865215096119, 1136488752594444229, 14528365856554993055, 13769330895524831067, 1620855058284353148, 645956356177535]

noncomputable def cfT81 : BT := BT.fork cfT79 [6, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 459, cfDict 512, cfDict 564] cfT80

noncomputable def cfT82 : BT :=
  packedTree cfDict cfRaw 10 6 32 [4545964905983229718, 18211530290662155905, 18183847529303309401, 6488275676808632841, 935721838701055996, 18183866221002161242, 6493623701533907472, 1728355418215422204, 7524373033278536858, 9795725494508349425, 17467347431527412072, 3442335884976998533, 575653282]

noncomputable def cfT83 : BT :=
  packedTree cfDict cfRaw 10 6 33 [18381033956382326550, 1624179981665900170, 10087806475500423615, 13769347388198829846, 9206975048089278094, 14241437302253405603, 11835395656061920223, 18430317437730955205, 14241613224120141219, 11875928052439819343, 13818631969059418053, 14241753961621079460, 9471]

noncomputable def cfT84 : BT := BT.fork cfT82 [6, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 550, cfDict 564] cfT83

noncomputable def cfT85 : BT := BT.fork cfT81 [6, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 508, cfDict 512, cfDict 564] cfT84

noncomputable def cfT86 : BT :=
  packedTree cfDict cfRaw 10 6 32 [6510230723955162150, 5907696123670844668, 18183938788773919834, 11121635269734586966, 11643995068110085108, 17259378852406230853, 8271880553671656842, 11082007916386221590, 10453734217311111160, 14643522523250876297, 12952319986102565017, 5151597298364418460, 8638580478673721695, 9085575548268813492, 1266292299]

noncomputable def cfT87 : BT :=
  packedTree cfDict cfRaw 10 6 32 [11082054894741110294, 11291988688188041208, 14649433497762262921, 7404332271494232153, 8275240661519029218, 11082058502513360406, 11292300949487453688, 2768022818365558665, 7448333627333241646, 9916001689694306273, 9085572297916603383, 14660059178089715313, 9741253454353660057, 8286102658507311518, 3450434930683189741, 148282664394759]

noncomputable def cfT88 : BT := BT.fork cfT86 [6, cfDict 239, cfDict 308, cfDict 332, cfDict 403, cfDict 459, cfDict 512, cfDict 564] cfT87

noncomputable def cfT89 : BT :=
  packedTree cfDict cfRaw 10 5 16 [15117449915840790054, 2071525686638535272, 14697596496518194827, 2823724432416831641, 215917226673277348, 4741156374446276134, 17397505353547903353, 2549182555]

noncomputable def cfT90 : BT :=
  packedTree cfDict cfRaw 10 4 8 [4546115796783283479, 1661616155698599692, 1458910169279173054]

noncomputable def cfT91 : BT :=
  packedTree cfDict cfRaw 10 4 8 [13697446199699750679, 1665486436851193622, 3350422077182518783]

noncomputable def cfT92 : BT := BT.fork cfT90 [7, cfDict 90, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT91

noncomputable def cfT93 : BT := BT.fork cfT89 [7, cfDict 37, cfDict 151, cfDict 239, cfDict 332, cfDict 512, cfDict 564] cfT92

noncomputable def cfT94 : BT :=
  packedTree cfDict cfRaw 10 4 8 [18381219224102895383, 1673156630364886833, 5566193257074345855]

noncomputable def cfT95 : BT :=
  packedTree cfDict cfRaw 10 4 8 [4546201300997390103, 1683571205061154643, 8286367546896508159]

noncomputable def cfT96 : BT := BT.fork cfT94 [7, cfDict 151, cfDict 239, cfDict 318, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT95

noncomputable def cfT97 : BT :=
  packedTree cfDict cfRaw 10 4 8 [4546239234151071511, 1693422829887756154, 10033764363377543487]

noncomputable def cfT98 : BT :=
  packedTree cfDict cfRaw 10 4 9 [4546261499262467863, 13800687801861080973, 13989587567939405276, 15]

noncomputable def cfT99 : BT := BT.fork cfT97 [7, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT98

noncomputable def cfT100 : BT := BT.fork cfT96 [7, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 471, cfDict 512, cfDict 564] cfT99

noncomputable def cfT101 : BT := BT.fork cfT93 [7, cfDict 151, cfDict 185, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT100

noncomputable def cfT102 : BT := BT.fork cfT88 [6, cfDict 239, cfDict 332, cfDict 403, cfDict 459, cfDict 512, cfDict 548, cfDict 564] cfT101

noncomputable def cfT103 : BT := BT.fork cfT85 [6, cfDict 151, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564, cfDict 592] cfT102

noncomputable def cfT104 : BT := BT.fork cfT78 [6, cfDict 151, cfDict 239, cfDict 332, cfDict 386, cfDict 403, cfDict 512, cfDict 564] cfT103

noncomputable def cfT105 : BT := BT.fork cfT63 [6, cfDict 106, cfDict 239, cfDict 332, cfDict 403, cfDict 459, cfDict 512, cfDict 564] cfT104

noncomputable def cfT106 : BT := BT.fork cfT32 [5, cfDict 171, cfDict 239, cfDict 332, cfDict 403, cfDict 512, cfDict 564] cfT105

noncomputable def cfTree : BT := cfT106

noncomputable def cfEntry (x : List ℕ) : Bool :=
  stepOK cfMask cfTarget cfDist cfNeg [] cfTree x []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT0OK : nodesOK cfEntry cfT0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT1OK : nodesOK cfEntry cfT1 = true := by
  decide +kernel

theorem cfT2OK : nodesOK cfEntry cfT2 = true := nodesFork cfT0OK cfT1OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT3OK : nodesOK cfEntry cfT3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT4OK : nodesOK cfEntry cfT4 = true := by
  decide +kernel

theorem cfT5OK : nodesOK cfEntry cfT5 = true := nodesFork cfT3OK cfT4OK

theorem cfT6OK : nodesOK cfEntry cfT6 = true := nodesFork cfT2OK cfT5OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT7OK : nodesOK cfEntry cfT7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT8OK : nodesOK cfEntry cfT8 = true := by
  decide +kernel

theorem cfT9OK : nodesOK cfEntry cfT9 = true := nodesFork cfT7OK cfT8OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT10OK : nodesOK cfEntry cfT10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT11OK : nodesOK cfEntry cfT11 = true := by
  decide +kernel

theorem cfT12OK : nodesOK cfEntry cfT12 = true := nodesFork cfT10OK cfT11OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT13OK : nodesOK cfEntry cfT13 = true := by
  decide +kernel

theorem cfT14OK : nodesOK cfEntry cfT14 = true := nodesFork cfT12OK cfT13OK

theorem cfT15OK : nodesOK cfEntry cfT15 = true := nodesFork cfT9OK cfT14OK

theorem cfT16OK : nodesOK cfEntry cfT16 = true := nodesFork cfT6OK cfT15OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT17OK : nodesOK cfEntry cfT17 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT18OK : nodesOK cfEntry cfT18 = true := by
  decide +kernel

theorem cfT19OK : nodesOK cfEntry cfT19 = true := nodesFork cfT17OK cfT18OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT20OK : nodesOK cfEntry cfT20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT21OK : nodesOK cfEntry cfT21 = true := by
  decide +kernel

theorem cfT22OK : nodesOK cfEntry cfT22 = true := nodesFork cfT20OK cfT21OK

theorem cfT23OK : nodesOK cfEntry cfT23 = true := nodesFork cfT19OK cfT22OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT24OK : nodesOK cfEntry cfT24 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT25OK : nodesOK cfEntry cfT25 = true := by
  decide +kernel

theorem cfT26OK : nodesOK cfEntry cfT26 = true := nodesFork cfT24OK cfT25OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT27OK : nodesOK cfEntry cfT27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT28OK : nodesOK cfEntry cfT28 = true := by
  decide +kernel

theorem cfT29OK : nodesOK cfEntry cfT29 = true := nodesFork cfT27OK cfT28OK

theorem cfT30OK : nodesOK cfEntry cfT30 = true := nodesFork cfT26OK cfT29OK

theorem cfT31OK : nodesOK cfEntry cfT31 = true := nodesFork cfT23OK cfT30OK

theorem cfT32OK : nodesOK cfEntry cfT32 = true := nodesFork cfT16OK cfT31OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT33OK : nodesOK cfEntry cfT33 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT34OK : nodesOK cfEntry cfT34 = true := by
  decide +kernel

theorem cfT35OK : nodesOK cfEntry cfT35 = true := nodesFork cfT33OK cfT34OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT36OK : nodesOK cfEntry cfT36 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT37OK : nodesOK cfEntry cfT37 = true := by
  decide +kernel

theorem cfT38OK : nodesOK cfEntry cfT38 = true := nodesFork cfT36OK cfT37OK

theorem cfT39OK : nodesOK cfEntry cfT39 = true := nodesFork cfT35OK cfT38OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT40OK : nodesOK cfEntry cfT40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT41OK : nodesOK cfEntry cfT41 = true := by
  decide +kernel

theorem cfT42OK : nodesOK cfEntry cfT42 = true := nodesFork cfT40OK cfT41OK

theorem cfT43OK : nodesOK cfEntry cfT43 = true := nodesFork cfT39OK cfT42OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT44OK : nodesOK cfEntry cfT44 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT45OK : nodesOK cfEntry cfT45 = true := by
  decide +kernel

theorem cfT46OK : nodesOK cfEntry cfT46 = true := nodesFork cfT44OK cfT45OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT47OK : nodesOK cfEntry cfT47 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT48OK : nodesOK cfEntry cfT48 = true := by
  decide +kernel

theorem cfT49OK : nodesOK cfEntry cfT49 = true := nodesFork cfT47OK cfT48OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT50OK : nodesOK cfEntry cfT50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT51OK : nodesOK cfEntry cfT51 = true := by
  decide +kernel

theorem cfT52OK : nodesOK cfEntry cfT52 = true := nodesFork cfT50OK cfT51OK

theorem cfT53OK : nodesOK cfEntry cfT53 = true := nodesFork cfT49OK cfT52OK

theorem cfT54OK : nodesOK cfEntry cfT54 = true := nodesFork cfT46OK cfT53OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT55OK : nodesOK cfEntry cfT55 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT56OK : nodesOK cfEntry cfT56 = true := by
  decide +kernel

theorem cfT57OK : nodesOK cfEntry cfT57 = true := nodesFork cfT55OK cfT56OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT58OK : nodesOK cfEntry cfT58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT59OK : nodesOK cfEntry cfT59 = true := by
  decide +kernel

theorem cfT60OK : nodesOK cfEntry cfT60 = true := nodesFork cfT58OK cfT59OK

theorem cfT61OK : nodesOK cfEntry cfT61 = true := nodesFork cfT57OK cfT60OK

theorem cfT62OK : nodesOK cfEntry cfT62 = true := nodesFork cfT54OK cfT61OK

theorem cfT63OK : nodesOK cfEntry cfT63 = true := nodesFork cfT43OK cfT62OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT64OK : nodesOK cfEntry cfT64 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT65OK : nodesOK cfEntry cfT65 = true := by
  decide +kernel

theorem cfT66OK : nodesOK cfEntry cfT66 = true := nodesFork cfT64OK cfT65OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT67OK : nodesOK cfEntry cfT67 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT68OK : nodesOK cfEntry cfT68 = true := by
  decide +kernel

theorem cfT69OK : nodesOK cfEntry cfT69 = true := nodesFork cfT67OK cfT68OK

theorem cfT70OK : nodesOK cfEntry cfT70 = true := nodesFork cfT66OK cfT69OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT71OK : nodesOK cfEntry cfT71 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT72OK : nodesOK cfEntry cfT72 = true := by
  decide +kernel

theorem cfT73OK : nodesOK cfEntry cfT73 = true := nodesFork cfT71OK cfT72OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT74OK : nodesOK cfEntry cfT74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT75OK : nodesOK cfEntry cfT75 = true := by
  decide +kernel

theorem cfT76OK : nodesOK cfEntry cfT76 = true := nodesFork cfT74OK cfT75OK

theorem cfT77OK : nodesOK cfEntry cfT77 = true := nodesFork cfT73OK cfT76OK

theorem cfT78OK : nodesOK cfEntry cfT78 = true := nodesFork cfT70OK cfT77OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT79OK : nodesOK cfEntry cfT79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT80OK : nodesOK cfEntry cfT80 = true := by
  decide +kernel

theorem cfT81OK : nodesOK cfEntry cfT81 = true := nodesFork cfT79OK cfT80OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT82OK : nodesOK cfEntry cfT82 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT83OK : nodesOK cfEntry cfT83 = true := by
  decide +kernel

theorem cfT84OK : nodesOK cfEntry cfT84 = true := nodesFork cfT82OK cfT83OK

theorem cfT85OK : nodesOK cfEntry cfT85 = true := nodesFork cfT81OK cfT84OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT86OK : nodesOK cfEntry cfT86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT87OK : nodesOK cfEntry cfT87 = true := by
  decide +kernel

theorem cfT88OK : nodesOK cfEntry cfT88 = true := nodesFork cfT86OK cfT87OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT89OK : nodesOK cfEntry cfT89 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT90OK : nodesOK cfEntry cfT90 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT91OK : nodesOK cfEntry cfT91 = true := by
  decide +kernel

theorem cfT92OK : nodesOK cfEntry cfT92 = true := nodesFork cfT90OK cfT91OK

theorem cfT93OK : nodesOK cfEntry cfT93 = true := nodesFork cfT89OK cfT92OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT94OK : nodesOK cfEntry cfT94 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT95OK : nodesOK cfEntry cfT95 = true := by
  decide +kernel

theorem cfT96OK : nodesOK cfEntry cfT96 = true := nodesFork cfT94OK cfT95OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT97OK : nodesOK cfEntry cfT97 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT98OK : nodesOK cfEntry cfT98 = true := by
  decide +kernel

theorem cfT99OK : nodesOK cfEntry cfT99 = true := nodesFork cfT97OK cfT98OK

theorem cfT100OK : nodesOK cfEntry cfT100 = true := nodesFork cfT96OK cfT99OK

theorem cfT101OK : nodesOK cfEntry cfT101 = true := nodesFork cfT93OK cfT100OK

theorem cfT102OK : nodesOK cfEntry cfT102 = true := nodesFork cfT88OK cfT101OK

theorem cfT103OK : nodesOK cfEntry cfT103 = true := nodesFork cfT85OK cfT102OK

theorem cfT104OK : nodesOK cfEntry cfT104 = true := nodesFork cfT78OK cfT103OK

theorem cfT105OK : nodesOK cfEntry cfT105 = true := nodesFork cfT63OK cfT104OK

theorem cfT106OK : nodesOK cfEntry cfT106 = true := nodesFork cfT32OK cfT105OK

theorem cfTreeOK : nodesOK cfEntry cfTree = true := cfT106OK

theorem cfClosed : ∀ x, cfTree.mem x = true → cfEntry x = true := by
  intro x hx
  exact nodesGood cfTree cfTreeOK hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certLow (f : BFn 6) (hfit : encL f cfRows = cfTarget)
    (hnc : ∃ a b, f a ≠ f b) :
    ∀ s, HasCircuitSize 6 f s → 9 ≤ s :=
  lb_cert f cfRows cfMask cfTarget cfInputs cfDist cfNeg [] cfTree 8 9 rfl
    (by decide +kernel) hfit (by decide +kernel) hnc (by decide +kernel)
    (by decide +kernel) (fun x hx => ⟨[], cfClosed x hx⟩) (by decide +kernel)

def cofactor (x : Fin 6 → Bool) : Bool := cfTarget.testBit (tableIndex x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowCofactor : ∀ s, HasCircuitSize 6 cofactor s → 9 ≤ s :=
  certLow cofactor (by decide +kernel) ⟨pt 6 63, pt 6 0, by decide +kernel⟩

namespace Restrictions

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
end Restrictions

def swapLastInput : Fin 7 → Fin 7 := ![0, 1, 6, 3, 4, 5, 2]

def restoreInputOrder : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]

def swappedTarget (x : Fin 7 → Bool) : Bool := target (x ∘ swapLastInput)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma restore_cofactor :
    (fun x : Fin 6 → Bool => swappedTarget (Fin.snoc (x ∘ restoreInputOrder) true)) = cofactor := by
  funext x
  revert x
  decide +kernel

theorem lower_from_cofactor : ∀ s, HasCircuitSize 7 target s → 10 ≤ s := by
  intro s h
  have rotated : HasCircuitSize 7 swappedTarget s := Restrictions.yn swapLastInput target s h
  obtain ⟨t, ht, hrest⟩ := Restrictions.q115 6 swappedTarget true s
    ⟨pt 7 15, by decide +kernel⟩ ⟨pt 6 0, pt 6 63, by decide +kernel⟩ rotated
  have ordered := Restrictions.yn restoreInputOrder _ t hrest
  rw [restore_cofactor] at ordered
  have hlower := lowCofactor t ordered
  omega

end PEqualNP.Outside.V_meta_107689__k10

open PEqualNP.Outside.V_meta_107689__k10 in
theorem PEqualNP.Outside.V_meta_107689__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (18446638523814543360 * 18446744073709551616 + 13835058055282163712 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (18446638523814543360 * 18446744073709551616 + 13835058055282163712 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨upper, lower_from_cofactor⟩
