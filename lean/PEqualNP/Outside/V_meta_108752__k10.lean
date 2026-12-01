import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108752__k10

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

def table : ℕ := 18446744073659022336 * 18446744073709551616 + 18445055223849287680

def target (x : Fin 7 → Bool) : Bool := table.testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [8, 9]⟩,
    ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 5]⟩,
    ⟨.and, [14, 6]⟩, ⟨.or, [10, 15]⟩], 16⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 10 := by
  refine ⟨witness, ?_, by decide +kernel, by intro x; revert x; decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def cfRows : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

def cfMask : ℕ := 18446744073709551615

def cfTarget : ℕ := 18446725248800784384

def cfInputs : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

def cfRaw : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

def cfDist : List (ℕ × ℕ) :=
  [(32, 67104480),
  (16, 18825158392832),
  (8, 18752313491456),
  (4, 17656405032960),
  (2, 23470972862464),
  (1, 28108447023104),
  (29, 30131844871),
  (3, 21152235782144),
  (7, 18954730340352),
  (15, 18825408018432),
  (31, 4362067393),
  (6, 19084686131200),
  (14, 18826041487360),
  (30, 12951993219),
  (12, 18820849713152),
  (28, 64491548175),
  (24, 133209972988)]

def cfNeg : List (ℕ × ℕ) := [(15, cfTarget), (23, cfTarget), (25, cfTarget), (35, cfTarget), (44, cfTarget)]

def cfDict (i : ℕ) : ℕ :=
  if i < 272 then
    if i < 128 then
      if i < 64 then
        if i < 32 then
          if i < 16 then
            ([0, 65535, 16711935, 252645135, 858993459, 1431655765, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295, 1095216660735, 16557098929935, 37529424241186, 56294136361779] : List ℕ).getD (i &&& 15) 0
          else
            ([93823560602965, 187647121162240, 187647121205930, 187649984473770, 225176545447116, 225179981368524, 262705969688302, 264913582878960, 264917625139440, 280375465148160, 280379743338240, 281470681743360, 281470681808895, 281474976710655, 4222189076152335, 14355442858917939] : List ℕ).getD (i &&& 15) 0
        else
          if i < 48 then
            ([23925738098196565, 47851476196393130, 48038393173158570, 57421771435671756, 67555025218437360, 67555029245030640, 71776119077928960, 71777214277877760, 71777214294589695, 71777218572845055, 72057589759737855, 217020518514230019, 361700864190383365, 723401728380766730, 723578337436019370, 868082074056920076] : List ℕ).getD (i &&& 15) 0
          else
            ([868294004923223244, 1080880403494997760, 1080880407521591040, 1085086035472220160, 1085102592318504960, 1085102592571150095, 1085102596613472255, 1085367506154029055, 1152657617789587455, 1229782938247303441, 1229782938819965747, 2459565875921944576, 2459565876494606882, 2459565878785256106, 2459715994191571626, 2497847057451721386] : List ℕ).getD (i &&& 15) 0
      else
        if i < 96 then
          if i < 80 then
            ([3038287259199220266, 3472328296227680304, 3472540227093983472, 3526372316402430192, 3674993371882992384, 3689292520605548544, 3689330050029789730, 3689348813882916864, 3689348814741910323, 3689348818177884159, 3689573991287357439, 3746770586177582079, 4557430888798830399, 4919131752989213764, 4919131755279862988, 5497853135693827148] : List ℕ).getD (i &&& 15) 0
          else
            ([5787213827046133840, 6124988953138320640, 6148820867675914240, 6148914689804861440, 6148914691236517205, 6148914694099828735, 6149102338357723135, 6196766167432910335, 6872316419617283935, 8608480567731124087, 9259542123273814144, 9799982325021313024, 9838113388281462784, 9838263503687778304, 9838263505978427528, 9838301035402668714] : List ℕ).getD (i &&& 15) 0
        else
          if i < 112 then
            ([11529390970613309440, 11574251045037015040, 11574427651397386240, 11574427654092267680, 11574438692158220970, 11719107999768421026, 12153149036796881064, 12249790989299875840, 12249977903424471040, 12249977906276641280, 12249978636421081770, 12259548201515919906, 12288259087233755784, 12295014586892943360, 12295014589587824800, 12295014589745113600] : List ℕ).getD (i &&& 15) 0
          else
            ([12295014589755599520, 12297266423929547432, 12297641732488560640, 12297641735351828480, 12297679264776069666, 12297791853048793224, 12297818344407081120, 12297828652328593920, 12297829339523361440, 12297829379609722880, 12297829379609766570, 12297829379620864170, 12297829379778152970, 12297829380182385186, 12297829381765628032, 12297829381891459072] : List ℕ).getD (i &&& 15) 0
    else
      if i < 192 then
        if i < 160 then
          if i < 144 then
            ([12297829381900337152, 12297829381900372104, 12297829382294118400, 12297829382304563200, 12297829382304604320, 12297829382439348392, 12297829382461849600, 12297829382461893120, 12297829382470806152, 12297829382472379040, 12297829382472990720, 12297829382473025672, 12297829382473031840, 12297829382473034240, 12297829382473034410, 12297829382473056255] : List ℕ).getD (i &&& 15) 0
          else
            ([12297829382478605055, 12297829382557249455, 12297829382759365563, 12297829383618359022, 12297829383820475130, 12297829383899119530, 12297829383904668330, 12297829383904690175, 12297904441321516782, 12297923206033637375, 12299236778831751855, 12316969972951591662, 12321754755499010730, 12321755120571230975, 12587190073825341102, 12659524727630441130] : List ℕ).getD (i &&& 15) 0
        else
          if i < 176 then
            ([12659530246663417775, 13527593556008217258, 13527612320720337851, 13835269164735971328, 13889101254044418048, 13889313181676863488, 13889313184910721216, 14468034567615334600, 14699749187159851008, 14699973484109365248, 14699973487531969536, 14699974363705298124, 14719114078010526788, 14738254668489084040, 14754017507694136320, 14754017507706719424] : List ℕ).getD (i &&& 15) 0
          else
            ([14756269341880667336, 14757170078986272768, 14757170082422194176, 14757245141270676548, 14757320200119158920, 14757382013288497344, 14757394382794312704, 14757395207428033728, 14757395255531667456, 14757395255733783564, 14757395257822316680, 14757395258765525184, 14757395258954219520, 14757395258954271744, 14757395258963184776, 14757395258966854848] : List ℕ).getD (i &&& 15) 0
      else
        if i < 224 then
          if i < 208 then
            ([14757395258967588864, 14757395258967623816, 14757395258967638208, 14757395258967641088, 14757395258967641292, 14757395258967654399, 14757395258970983679, 14757395259776105724, 14757395259826634751, 14757432788391873740, 14757432788391882478, 14757451553104003071, 14758239696782871759, 14766965554206919918, 14767002937602273006, 14771750482783227084] : List ℕ).getD (i &&& 15) 0
          else
            ([14771750701826559231, 14974415777481871311, 15987178197214944733, 16204198715190198464, 16204198715729174752, 16909585770718358186, 16927529800487840426, 16927600440168677376, 16927600443031988906, 16927600443402535104, 16927600444109941482, 17063273453090303180, 17072245467975044300, 17072280789247118540, 17072280789786094828, 17072282997399285486] : List ℕ).getD (i &&& 15) 0
        else
          if i < 240 then
            ([17149969068216863744, 17149969068787297792, 17197745778192984746, 17197820540979511296, 17197820543842822826, 17197820544402115584, 17197820544983690922, 17207390839652535500, 17207390840222969548, 17213020425085308096, 17213020425657839328, 17215835217802087616, 17215835218375274218, 17216398176346229964, 17216398176885206252, 17216398176918761196] : List ℕ).getD (i &&& 15) 0
          else
            if i < 256 then
              ([17216698428919906304, 17216698429492559872, 17216886072605147136, 17216886075468458666, 17216886076041068544, 17216886076613765802, 17216923605465353420, 17216923606038006988, 17216956720235866858, 17216960843404471978, 17216961131453612032, 17216961134316923562, 17216961134876216320, 17216961134889533440, 17216961134889585868, 17216961134889594606] : List ℕ).getD (i &&& 15) 0
            else
              ([17216961134891814126, 17216961135226446048, 17216961135394876138, 17216961135426464972, 17216961135428553932, 17216961135428562156, 17216961135446650368, 17216961135457791658, 17216961135460019916, 17216961135462187008, 17216961135462230698, 17216961135462239436, 17216961135462248174, 17216961135748579327, 17293822573129236480, 17294086451893370880] : List ℕ).getD (i &&& 15) 0
  else
    if i < 400 then
      if i < 336 then
        if i < 304 then
          if i < 288 then
            ([17294086455919964160, 17294087486712115440, 17339123139398922400, 17348130476094714048, 17357137812788408512, 17357137812790505696, 17361376563513262080, 17361376567555522560, 17361377598347673840, 17361553176610775200, 17361588498421825728, 17361623820232868032, 17361623820232876256, 17361640450346250240, 17361641477096079360, 17361641477904543792] : List ℕ).getD (i &&& 15) 0
          else
            ([17361641479790960800, 17361641480329937088, 17361641481122611200, 17361641481122672640, 17361641481133158560, 17361641481135255744, 17361641481138339840, 17361641481138380960, 17361641481138389184, 17361641481138401280, 17361641481138401520, 17361641481138405375, 17361641481139384575, 17361641481340517628, 17361641481391046655, 17361657973812822000] : List ℕ).getD (i &&& 15) 0
        else
          if i < 320 then
            ([17361658038237331455, 17365863605790044400, 17365863670214553855, 17578661999652631539, 17723342345328784885, 17938111029669066992, 17940354033390252272, 17940362863843014904, 18014673391583296000, 18062436906849446570, 18062524867779689130, 18082228416633958640, 18082228416801733360, 18084767257870336000, 18084954900780810240, 18084954903644121770] : List ℕ).getD (i &&& 15) 0
          else
            ([18084954904823070720, 18084954904991541930, 18085025548613642986, 18085032171284787440, 18085032171453214960, 18085043205308416000, 18085043208171727530, 18085043209350738160, 18085043209519168250, 18158790778715962368, 18216159773593488588, 18216212550151634124, 18226332609794863344, 18226345803733070064, 18226345803934399728, 18229445395933298688] : List ℕ).getD (i &&& 15) 0
      else
        if i < 368 then
          if i < 352 then
            ([18229670571670293708, 18229670572478745804, 18229705894289796332, 18229710309314064624, 18229710309516177648, 18229723503655714032, 18229723550950883328, 18229723554386857164, 18229723554993205488, 18229723555195321596, 18302908165815073792, 18302908165848628736, 18370463191033511152, 18374311181117467306, 18374386239123803340, 18374386239932255436] : List ℕ).getD (i &&& 15) 0
          else
            ([18374386239965949678, 18374388447545454832, 18374403900837788924, 18374403900871474942, 18374686479671623680, 18374686483949813760, 18374702976624234240, 18374873400926579200, 18374910784321932288, 18374948167717276672, 18374948167717285376, 18374950366740541440, 18374966855136706560, 18374966857988876800, 18374966858559310848, 18374966859163299840] : List ℕ).getD (i &&& 15) 0
        else
          if i < 384 then
            ([18374966859364629504, 18374966859414896640, 18374966859414940160, 18374966859414948864, 18374966859414958080, 18374966859414961920, 18374966859414962175, 18374966859431673855, 18374967890207113200, 18374967954631622655, 18379189048491114255, 18389322302273879859, 18398892597513158485, 18413248040372076424, 18420003542883434240, 18420003542893920160] : List ℕ).getD (i &&& 15) 0
          else
            ([18422537230001766400, 18422724872833597440, 18422724875696908970, 18422724877111787520, 18422724877122972330, 18422799643913678506, 18422817605455773440, 18422817605466914560, 18422818331321958400, 18422818334185269930, 18422818335600213760, 18422818335611355050, 18429010879577128704, 18429010879589711808, 18432107379212156928, 18432332554901966028] : List ℕ).getD (i &&& 15) 0
    else
      if i < 464 then
        if i < 432 then
          if i < 416 then
            ([18432332555757604044, 18432387754663935744, 18432387754677305088, 18432388626559008768, 18432388629994982604, 18432388630837264128, 18432388630850633676, 18441865175543753386, 18441940233534360780, 18441940234392235758, 18441958926087684044, 18441958926089912302, 18442240478376099840, 18442428082547632800, 18442505391707320560, 18442505391958978800] : List ℕ).getD (i &&& 15) 0
          else
            ([18442520853825519360, 18442520853841248000, 18442521880339415040, 18442521884381737200, 18442521884583066864, 18442521884617670400, 18442521884633399280, 18445242875265067690, 18445336677350834170, 18445899635894321148, 18446462598732840960, 18446462601596108800, 18446462602168762368, 18446462602775101440, 18446462602977214464, 18446462603011031040] : List ℕ).getD (i &&& 15) 0
        else
          if i < 448 then
            ([18446462603022172160, 18446462603024400384, 18446462603026759680, 18446462603027742720, 18446462603027742975, 18446462603027808255, 18446463698244403455, 18446479160126672655, 18446500132451983906, 18446518897164104499, 18446556426588345685, 18446612720724707464, 18446639212082954240, 18446639212082995360, 18446649520004464640, 18446649520004508160] : List ℕ).getD (i &&& 15) 0
          else
            ([18446650207199232000, 18446650207199275680, 18446650245854003200, 18446650248717314730, 18446650249289959560, 18446650249862621866, 18446650249896304800, 18446650250064734890, 18446650250132236800, 18446650250143378090, 18446650250148904960, 18446650250148939912, 18446650250148946080, 18446650250148948480, 18446650250148948650, 18446650250148970495] : List ℕ).getD (i &&& 15) 0
      else
        if i < 496 then
          if i < 480 then
            ([18446674533893996544, 18446674533894045888, 18446686903399809024, 18446686903399861248, 18446687775278235648, 18446687778714209484, 18446687779522661580, 18446687779573137408, 18446687779573189836, 18446720893771049706, 18446725016939654826, 18446725304702468096, 18446725307565779626, 18446725308138441932, 18446725308711104238, 18446725308946902252] : List ℕ).getD (i &&& 15) 0
          else
            ([18446725308997369856, 18446725308997413546, 18446725308997422284, 18446725308997431022, 18446726485818470400, 18446727512315658240, 18446727516357980400, 18446727516560093424, 18446727516610560000, 18446727516610621680, 18446738554676574970, 18446740762289765628, 18446742974197923840, 18446742978476179200, 18446742978492825600, 18446742978492890880] : List ℕ).getD (i &&& 15) 0
        else
          if i < 512 then
            ([18446743708637331370, 18446743854666219468, 18446744004990074880, 18446744009032397040, 18446744009268330240, 18446744009285042160, 18446744069414584320, 18446744069414649855, 18446744069431296255, 18446744069667229455, 18446744070273577779, 18446744070846240085, 18446744071705233544, 18446744072109465760, 18446744072266754560, 18446744072277852160] : List ℕ).getD (i &&& 15) 0
          else
            if i < 528 then
              ([18446744072277895850, 18446744072648442048, 18446744072837136384, 18446744072837188608, 18446744072850505728, 18446744072850558156, 18446744073423220462, 18446744073441116160, 18446744073441177600, 18446744073456844800, 18446744073456906480, 18446744073625336570, 18446744073659022588, 18446744073692774400, 18446744073692839680, 18446744073703980970] : List ℕ).getD (i &&& 15) 0
            else
              ([18446744073706209228, 18446744073708568560, 18446744073709486080, 18446744073709529770, 18446744073709538508, 18446744073709547760, 18446744073709551360, 18446744073709551615] : List ℕ).getD (i &&& 15) 0

noncomputable def cfT0 : BT :=
  packedTree cfDict cfRaw 10 7 78 [10442141443618223140, 15732559017122012264, 15804142795458168328, 17766192852576682125, 3214484326670862618, 8296271995611419099, 3320412539061868196, 15806110925567431792, 4844678337903892625, 9205712951347194817, 1076084423246447171, 2610676098246037001, 16181695077554928312, 657582624675805434, 10472063994148998894, 13926246882208448224, 17152264037342528499, 16181814165770618127, 653642051237484798, 13268801853557723117, 13927092670457527103, 16936100532530070523, 15029000413169085391, 655383676582270206, 10515130747916881901, 1532344835166764768, 4845794190234217993, 4899847423595045009, 7552516823055596418, 10472068941948664852, 1658506922548595824, 14630242796063186693, 13893970177003121552, 5427064089474311436, 7879452792446990372, 5822042824747745863, 9387002512119276886, 17223196534995055667, 428803349]

noncomputable def cfT1 : BT :=
  packedTree cfDict cfRaw 10 6 39 [17873644067985243173, 2330452013378158915, 15813646978272573193, 4913435923349106769, 8706845702542939010, 6058458967665990693, 1078704546912670456, 5792668516441321620, 7742057572530674657, 14001858029314888016, 2684006629150548082, 17893965669419583276, 11800086298965873710, 13552812333789171680, 3886770297289319694, 16207261336289235960, 9602747001760351567, 16903390143]

noncomputable def cfT2 : BT :=
  packedTree cfDict cfRaw 10 6 40 [17894191741621926949, 4913081190378095187, 8035903874844069765, 4991394959996142916, 16007233731975267567, 14002808770251749652, 2684011095916536187, 17894032739632289148, 17898413864240305253, 5120457879478059603, 12647592916928622469, 1981044248675289414, 10696040686754199077, 5400312667637051112, 2684012607744479109, 17894052530841590972, 16700001629754135668, 8801489183132175313, 74526]

noncomputable def cfT3 : BT := BT.fork cfT1 [5, cfDict 63, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT2

noncomputable def cfT4 : BT := BT.fork cfT0 [4, cfDict 298, cfDict 373, cfDict 435, cfDict 469, cfDict 475] cfT3

noncomputable def cfT5 : BT :=
  packedTree cfDict cfRaw 10 6 39 [10698820523839618085, 6553272792511930710, 2746767123623157129, 16278087505305761941, 2192731229522725207, 16690997832111920572, 8801529865054016833, 11698016992535853854, 2681690851504349671, 6236493623855554170, 9603925678393255874, 8945648901428955055, 14002773684663942686, 14953437163094364647, 9603908086104294727, 9085237677158647871, 1522425671995757856, 17894214334727659902, 2264421508]

noncomputable def cfT6 : BT :=
  packedTree cfDict cfRaw 10 6 39 [4473520004656807189, 9793241969138214178, 9188833980567409804, 2502916490667133256, 14162370110701458624, 16236101047518744917, 5958210982955274803, 4997397701014503377, 13624888104116112111, 5633503015743591727, 16470987599175480405, 5285804254577381560, 9013162168648518622, 8156077359011534127, 5980728991441544341, 4997399384104829905, 1233640278947351615]

noncomputable def cfT7 : BT := BT.fork cfT5 [5, cfDict 135, cfDict 189, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT6

noncomputable def cfT8 : BT :=
  packedTree cfDict cfRaw 10 6 39 [6135288445143820069, 1714909492398071788, 6085402497314281109, 14220947667090182065, 4257424824676733486, 8163252772317893962, 15876639957358865493, 6136695818626553190, 8420699629428239068, 15876721252504886357, 6174642164327011696, 12807205649307250620, 8979920354445589589, 12616131351896579861, 1543942016364123503, 29743]

noncomputable def cfT9 : BT :=
  packedTree cfDict cfRaw 10 6 40 [6191723703211768597, 8564814568932871388, 15876744342255352917, 6170173749910590846, 12778609515999629788, 6320645224061293747, 14218636728473140850, 5971427116192191262, 1542858479232048837, 17029700439020753787, 6146547442275603779, 5687014248397755628, 17029771468689763413, 10188774674984097187, 6982425718648189270, 6685979020378455749, 33434]

noncomputable def cfT10 : BT := BT.fork cfT8 [5, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 466, cfDict 502] cfT9

noncomputable def cfT11 : BT := BT.fork cfT7 [5, cfDict 142, cfDict 196, cfDict 277, cfDict 373, cfDict 435, cfDict 502] cfT10

noncomputable def cfT12 : BT := BT.fork cfT4 [5, cfDict 121, cfDict 196, cfDict 294, cfDict 373, cfDict 435, cfDict 502] cfT11

noncomputable def cfT13 : BT :=
  packedTree cfDict cfRaw 10 6 39 [13624856983169580309, 2680060783244416306, 17605916695525685683, 6110527439504692431, 16714077571076381684, 17605940884763767892, 3716126449131099382, 5903736771073889508, 15417041597266208084, 17606068428120192085, 13102612429734696272, 10544998007185068375, 6794041843875939643, 16471309072720034205, 5755972233073239377, 16236118639697977682, 595]

noncomputable def cfT14 : BT :=
  packedTree cfDict cfRaw 10 6 39 [6098428414596447269, 10878537911596522232, 17894095411788249172, 6096739562870559902, 14002795885349871608, 2685001412295631531, 6046270450013448636, 3079377286055766915, 12376547053452432652, 13557315969118461490, 14003723894638574380, 2682750093518488255, 4913623872176794812, 3223492403171101013, 16411776253900657918, 8945629951227940834, 16309659284303842349, 2698654391776060129, 6060928039524249468, 279118786]

noncomputable def cfT15 : BT := BT.fork cfT13 [5, cfDict 149, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT14

noncomputable def cfT16 : BT :=
  packedTree cfDict cfRaw 10 6 39 [9085228013317832213, 13902776762501965109, 12647603927051818808, 9605473790759765324, 5651882625808551279, 3424229126411538309, 9605843226680329550, 18308631731349573295, 1530729184337204539, 4394973639138950526, 10735165707160222245, 16236576036608342648, 6059559575078654959, 2008979301605837793, 16236646405310767444, 17983165475]

noncomputable def cfT17 : BT :=
  packedTree cfDict cfRaw 10 6 40 [10740197349294455333, 15046114410306429526, 930157271671514440, 14882520676067071061, 13300778155823679888, 9608170540943981836, 4189888691185471695, 7085632316341834819, 2695633962467775539, 6285086540244928314, 10186267762760103905, 6143182939706594905, 2875712438288072440, 6158638770638903097, 9502970181062036449, 6693975646320189781, 14869397391774494089, 6202548876561537173, 1720751141657382881, 6]

noncomputable def cfT18 : BT := BT.fork cfT16 [5, cfDict 196, cfDict 268, cfDict 277, cfDict 373, cfDict 435, cfDict 502] cfT17

noncomputable def cfT19 : BT := BT.fork cfT15 [5, cfDict 192, cfDict 268, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT18

noncomputable def cfT20 : BT :=
  packedTree cfDict cfRaw 10 6 39 [12548559898443726357, 11094711818991815274, 17894393379456284757, 13754652117215778232, 6665192604243942550, 4577166092901572485, 9609748692218119516, 6683207004632472735, 1546667096243289989, 17894449984047510462, 6186670823080220109, 15814554854918314744, 6303879869493237645, 9502972843941918689, 6791293397155635799, 34441838972514181]

noncomputable def cfT21 : BT :=
  packedTree cfDict cfRaw 10 6 39 [11079955234879454245, 11307282329871802967, 14607590216981947771, 5659156552219776957, 15606606942722945941, 674667548777100750, 6128329251482701103, 14003830680276224752, 3837926627754427203, 16379524041793090872, 4592586898243782991, 16988234636606870807, 4333940102763468179, 14003966109319233084, 2684022159752348667, 6071132606957960956, 5895193260620774338, 8718670452085472293, 1148146688598983252, 18370347142137783643, 25649473541512]

noncomputable def cfT22 : BT := BT.fork cfT20 [5, cfDict 196, cfDict 298, cfDict 373, cfDict 458, cfDict 495, cfDict 502] cfT21

noncomputable def cfT23 : BT :=
  packedTree cfDict cfRaw 10 6 39 [6989288199067515941, 10371518750686691927, 18370347305346540901, 17224396810693531176, 17335959426953474703, 674664714635487486, 10803924108400496623, 6783542275862757104, 2702880983191908101, 6341348584600190908, 6183669927566900162, 8722593785005161509, 8941196191795336596, 932409264758859073, 14918548648458605893, 17335854988381213584, 673644608363123980, 10761706710182367439, 6941229835455892720, 235097737330216713, 35182669974]

noncomputable def cfT24 : BT :=
  packedTree cfDict cfRaw 10 5 20 [9318493630328011813, 4045755931419706197, 14003161343848698947, 16813715104751490311, 16522513339228221589, 8123409006222838108, 6323713677823350237, 13557373494299811303, 215145691961742707, 18183284579316661336, 3]

noncomputable def cfT25 : BT :=
  packedTree cfDict cfRaw 10 5 20 [6343879006223523110, 359258853014505212, 6672091628339526744, 14231867596744990731, 18380893500754985135, 826578177131161090, 13242136790047023588, 215651901377055104, 3450428411988187287, 4288]

noncomputable def cfT26 : BT := BT.fork cfT24 [6, cfDict 4, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT25

noncomputable def cfT27 : BT := BT.fork cfT23 [5, cfDict 268, cfDict 334, cfDict 373, cfDict 435, cfDict 502] cfT26

noncomputable def cfT28 : BT := BT.fork cfT22 [5, cfDict 254, cfDict 298, cfDict 373, cfDict 394, cfDict 435, cfDict 502] cfT27

noncomputable def cfT29 : BT := BT.fork cfT19 [5, cfDict 196, cfDict 298, cfDict 373, cfDict 407, cfDict 435, cfDict 502] cfT28

noncomputable def cfT30 : BT := BT.fork cfT12 [5, cfDict 142, cfDict 196, cfDict 435, cfDict 486, cfDict 493, cfDict 502] cfT29

noncomputable def cfT31 : BT :=
  packedTree cfDict cfRaw 10 5 19 [6345567855345708582, 16314069799239421180, 1118441781052891181, 305987985026812289, 6348382605112819238, 1368065225312965884, 6977233250315402328, 5296725491783332466, 1180107]

noncomputable def cfT32 : BT :=
  packedTree cfDict cfRaw 10 5 20 [11028197551030910742, 9768435007908748472, 1587289165559614345, 17913575523077195583, 14236090021775357980, 9376430112683426271, 4595221930331738053, 720318711609477506, 20277421710884630]

noncomputable def cfT33 : BT := BT.fork cfT31 [6, cfDict 28, cfDict 84, cfDict 196, cfDict 298, cfDict 373, cfDict 502] cfT32

noncomputable def cfT34 : BT :=
  packedTree cfDict cfRaw 10 5 19 [3901817358872379158, 7089198153078438154, 10342941573238833315, 17913362230840554370, 14239503114173689896, 9421466111104615167, 5748144397011300293, 5297112519888848259, 1180510]

noncomputable def cfT35 : BT :=
  packedTree cfDict cfRaw 10 5 20 [11028204422978993942, 9768544959071532520, 1589061578303692425, 17913575550122069375, 14236090454493313077, 9089972705470022511, 4106253966325124110, 18183350532838127704, 572345418742011964, 1]

noncomputable def cfT36 : BT := BT.fork cfT34 [6, cfDict 53, cfDict 84, cfDict 196, cfDict 373, cfDict 435, cfDict 502] cfT35

noncomputable def cfT37 : BT := BT.fork cfT33 [6, cfDict 40, cfDict 84, cfDict 196, cfDict 298, cfDict 435, cfDict 502] cfT36

noncomputable def cfT38 : BT :=
  packedTree cfDict cfRaw 10 5 19 [16449670978441723430, 17393209561365606753, 10323804235636039955, 2181025390595655044, 6362456357975768614, 14008227051884530172, 1136460371449659683, 14232729169642374533, 1311]

noncomputable def cfT39 : BT :=
  packedTree cfDict cfRaw 10 5 20 [6416526925767212566, 5979751522980353016, 7053856343053368408, 9909413990022338530, 13769216546313569615, 1591458513672934934, 1692832388001174975, 6366959954665691257, 24060]

noncomputable def cfT40 : BT := BT.fork cfT38 [6, cfDict 82, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT39

noncomputable def cfT41 : BT :=
  packedTree cfDict cfRaw 10 6 40 [6369211757417365030, 17394080845267493372, 1136463539899359611, 1800919178604939654, 16456989321744636009, 9691682109177979489, 871725968996581257, 7033480652593034393, 9909766108621154274, 18313354067882952335, 8141479468605180956, 7437811301032459352, 2181782404717462498, 6375158350528429846, 17393434448394482684, 16271472888575517147, 2992535890443617692, 10987090225097768230, 44595704]

noncomputable def cfT42 : BT := BT.fork cfT40 [6, cfDict 94, cfDict 121, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT41

noncomputable def cfT43 : BT := BT.fork cfT37 [6, cfDict 68, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT42

noncomputable def cfT44 : BT :=
  packedTree cfDict cfRaw 10 6 39 [2051944444111781414, 549308934383985253, 8788942589366511153, 11495877724260688584, 17913374412575754119, 9913163747103621241, 11053274387609110431, 10701089149158717944, 10817222058191593353, 11666542288187291801, 2197235902892181912, 16709031523616594437, 9090078824716672225, 16314114252151042846, 11495868643051266535, 18183846576427269063, 16709032227991230593, 8945981228826861793, 9365403122053742110, 149711023788615700]

noncomputable def cfT45 : BT :=
  packedTree cfDict cfRaw 10 6 39 [13769235238006439702, 2747757718197376546, 7509901880446296382, 9629015050171857905, 9966401694739040431, 16124445841213239237, 5299170805773485449, 18380924554968730223, 876721049121396265, 7124882578010209369, 14237253549085075441, 769914922112223999, 12895100572050204278, 9424857966973117488, 6128043161125111179, 13629631071261654806, 785917794348]

noncomputable def cfT46 : BT := BT.fork cfT44 [6, cfDict 132, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502, cfDict 522] cfT45

noncomputable def cfT47 : BT :=
  packedTree cfDict cfRaw 10 6 39 [18380931968083148566, 13327446544337413678, 7128056242277279076, 14234716537379551186, 10164560089349196767, 1101565858113425349, 3836809815826793612, 13769250631169916694, 1602576776007980598, 4070997025441069631, 13769262176042516246, 2756131599224346174, 7239836484350919739, 4895804478544166897, 12854482736564400484, 19171754546243]

noncomputable def cfT48 : BT :=
  packedTree cfDict cfRaw 10 6 40 [6488077082307575574, 17394758938797873916, 11512768432486638687, 5167641404226062737, 11033252121829726629, 11593549337126575852, 1136475146137255877, 9552819571627312530, 13769273995793382166, 1607221113346004554, 5494134589294529791, 13769280043107565334, 1607643325773321806, 5872436979468489279, 13769283066764803862, 1608487750783145555, 21503]

noncomputable def cfT49 : BT := BT.fork cfT47 [6, cfDict 142, cfDict 196, cfDict 279, cfDict 286, cfDict 373, cfDict 435, cfDict 502] cfT48

noncomputable def cfT50 : BT := BT.fork cfT46 [6, cfDict 142, cfDict 184, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT49

noncomputable def cfT51 : BT := BT.fork cfT43 [6, cfDict 121, cfDict 178, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT50

noncomputable def cfT52 : BT :=
  packedTree cfDict cfRaw 10 6 39 [6461074949336186646, 6123867823452805372, 18183661711827008601, 11050140621589993828, 8243174950160131548, 1614987270947796375, 6572764349144127871, 6443521152894392846, 8501768589913189884, 18183690299131419737, 17001484732952516975, 17394555363678220645, 7350984437723653615, 1437041871689220081, 17394634528519876966, 26574153251]

noncomputable def cfT53 : BT :=
  packedTree cfDict cfRaw 10 6 39 [18380992449815969558, 1613343194420811364, 7331603340340913023, 18380990250792353558, 1614750569392445030, 7565790534922823807, 13769309729923432214, 2769290555136349801, 18183758468862602223, 6462591083640281517, 12969339665077876476, 18183779359577865305, 6465757677379934653, 14626664435324403708, 512356744690777]

noncomputable def cfT54 : BT := BT.fork cfT52 [6, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 397, cfDict 435, cfDict 502] cfT53

noncomputable def cfT55 : BT :=
  packedTree cfDict cfRaw 10 6 39 [4545955285255946006, 1618269006802654838, 8754740896678180095, 13769325947720908566, 1619887488019404409, 8880841705571908287, 13769329246255988502, 1621224494175557243, 9060985705699114623, 11515640061312220934, 16124469618153603013, 14240416955404109215, 11547165260582854671, 6901098405932601285, 547341728]

noncomputable def cfT56 : BT :=
  packedTree cfDict cfRaw 10 5 20 [4545966005494824726, 1622068919214741123, 9565388887586931647, 18381024335654846230, 1728355374953080452, 15878027609835502682, 13218460979355752869, 1508360211212759655]

noncomputable def cfT57 : BT :=
  packedTree cfDict cfRaw 10 5 20 [11099800484129520918, 11125412470429407724, 14900610436525543109, 17030936462023354582, 8922026246492953062, 5872493380011283043, 933540370166130260, 6297108036432520549, 8456263981049267616, 2489878]

noncomputable def cfT58 : BT := BT.fork cfT56 [6, cfDict 142, cfDict 196, cfDict 340, cfDict 373, cfDict 435, cfDict 502] cfT57

noncomputable def cfT59 : BT := BT.fork cfT55 [6, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502, cfDict 522] cfT58

noncomputable def cfT60 : BT := BT.fork cfT54 [6, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 467, cfDict 502] cfT59

noncomputable def cfT61 : BT :=
  packedTree cfDict cfRaw 10 5 19 [3506888599334075942, 751970969703932516, 12319764843442611779, 12612769817198486424, 17913575675816985354, 9916049947946660018, 11082845477958241167, 10431150248426517232, 2770712469001023365, 301975339218514238]

noncomputable def cfT62 : BT :=
  packedTree cfDict cfRaw 10 5 20 [3529406594284731942, 10431330568323719524, 2272505127410446213, 4539089937463919375, 11028263521732181526, 10566627673174772984, 1676251820442308489, 14137892579220191385, 4845352414146955670, 6412603791715]

noncomputable def cfT63 : BT := BT.fork cfT61 [6, cfDict 196, cfDict 218, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT62

noncomputable def cfT64 : BT :=
  packedTree cfDict cfRaw 10 6 39 [11893154055452900902, 15046396177340949095, 934665793331668582, 14954653792818325037, 17913575781043697168, 9916420826962775308, 6482442647859450063, 16314216038580948216, 2775221016431952947, 7501040916238058302, 8328949605586973666, 4114593074054348326, 5872563746053808743, 6483100774845785680, 2271394095041767225, 7133181058230487444, 12962036174015732174, 4473890370061180133, 12031535469108799073, 12648813541644724025, 29594]

noncomputable def cfT65 : BT := BT.fork cfT63 [6, cfDict 196, cfDict 268, cfDict 298, cfDict 373, cfDict 395, cfDict 435, cfDict 502] cfT64

noncomputable def cfT66 : BT :=
  packedTree cfDict cfRaw 10 5 19 [11079972573314006566, 16313986053528208120, 17260498774793184975, 17895561590840129052, 4315125251734804938, 13701775380041015143, 16242137287534178163, 17260503686998812475, 17913630964931002716, 539086]

noncomputable def cfT67 : BT :=
  packedTree cfDict cfRaw 10 4 10 [10221192691828603942, 11308408514860016231, 1691381031589648004, 4844789092918428415, 486301189]

noncomputable def cfT68 : BT :=
  packedTree cfDict cfRaw 10 4 10 [4546113580580355863, 1661119176404571914, 1530967778332708223, 26109493263639]

noncomputable def cfT69 : BT := BT.fork cfT67 [7, cfDict 28, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 502] cfT68

noncomputable def cfT70 : BT := BT.fork cfT66 [6, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 462, cfDict 502, cfDict 530] cfT69

noncomputable def cfT71 : BT :=
  packedTree cfDict cfRaw 10 4 10 [9157820249211649815, 1665907549842380570, 3080206151096671871, 50848506429207]

noncomputable def cfT72 : BT :=
  packedTree cfDict cfRaw 10 4 10 [4546177386618208023, 1677519492550170435, 6232726082455815679, 100326532333335]

noncomputable def cfT73 : BT := BT.fork cfT71 [7, cfDict 142, cfDict 196, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT72

noncomputable def cfT74 : BT :=
  packedTree cfDict cfRaw 10 4 10 [18381272275542146839, 1687371117477435234, 8520554834893957567, 136335540338455]

noncomputable def cfT75 : BT :=
  packedTree cfDict cfRaw 10 4 10 [13769615394174385943, 6901169049560876925, 14254120994471904736, 264380719]

noncomputable def cfT76 : BT := BT.fork cfT74 [7, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT75

noncomputable def cfT77 : BT := BT.fork cfT73 [7, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 373, cfDict 435, cfDict 502] cfT76

noncomputable def cfT78 : BT := BT.fork cfT70 [7, cfDict 99, cfDict 142, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT77

noncomputable def cfT79 : BT := BT.fork cfT65 [6, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 435, cfDict 462, cfDict 502] cfT78

noncomputable def cfT80 : BT := BT.fork cfT60 [6, cfDict 166, cfDict 196, cfDict 218, cfDict 298, cfDict 373, cfDict 435, cfDict 502] cfT79

noncomputable def cfT81 : BT := BT.fork cfT51 [6, cfDict 142, cfDict 196, cfDict 298, cfDict 337, cfDict 373, cfDict 435, cfDict 502] cfT80

noncomputable def cfT82 : BT := BT.fork cfT30 [6, cfDict 11, cfDict 196, cfDict 298, cfDict 373, cfDict 435, cfDict 462] cfT81

noncomputable def cfTree : BT := cfT82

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT2OK : nodesOK cfEntry cfT2 = true := by
  decide +kernel

theorem cfT3OK : nodesOK cfEntry cfT3 = true := nodesFork cfT1OK cfT2OK

theorem cfT4OK : nodesOK cfEntry cfT4 = true := nodesFork cfT0OK cfT3OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT5OK : nodesOK cfEntry cfT5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT6OK : nodesOK cfEntry cfT6 = true := by
  decide +kernel

theorem cfT7OK : nodesOK cfEntry cfT7 = true := nodesFork cfT5OK cfT6OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT8OK : nodesOK cfEntry cfT8 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT9OK : nodesOK cfEntry cfT9 = true := by
  decide +kernel

theorem cfT10OK : nodesOK cfEntry cfT10 = true := nodesFork cfT8OK cfT9OK

theorem cfT11OK : nodesOK cfEntry cfT11 = true := nodesFork cfT7OK cfT10OK

theorem cfT12OK : nodesOK cfEntry cfT12 = true := nodesFork cfT4OK cfT11OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT13OK : nodesOK cfEntry cfT13 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT14OK : nodesOK cfEntry cfT14 = true := by
  decide +kernel

theorem cfT15OK : nodesOK cfEntry cfT15 = true := nodesFork cfT13OK cfT14OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT16OK : nodesOK cfEntry cfT16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT17OK : nodesOK cfEntry cfT17 = true := by
  decide +kernel

theorem cfT18OK : nodesOK cfEntry cfT18 = true := nodesFork cfT16OK cfT17OK

theorem cfT19OK : nodesOK cfEntry cfT19 = true := nodesFork cfT15OK cfT18OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT20OK : nodesOK cfEntry cfT20 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT21OK : nodesOK cfEntry cfT21 = true := by
  decide +kernel

theorem cfT22OK : nodesOK cfEntry cfT22 = true := nodesFork cfT20OK cfT21OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT23OK : nodesOK cfEntry cfT23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT24OK : nodesOK cfEntry cfT24 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT25OK : nodesOK cfEntry cfT25 = true := by
  decide +kernel

theorem cfT26OK : nodesOK cfEntry cfT26 = true := nodesFork cfT24OK cfT25OK

theorem cfT27OK : nodesOK cfEntry cfT27 = true := nodesFork cfT23OK cfT26OK

theorem cfT28OK : nodesOK cfEntry cfT28 = true := nodesFork cfT22OK cfT27OK

theorem cfT29OK : nodesOK cfEntry cfT29 = true := nodesFork cfT19OK cfT28OK

theorem cfT30OK : nodesOK cfEntry cfT30 = true := nodesFork cfT12OK cfT29OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT31OK : nodesOK cfEntry cfT31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT32OK : nodesOK cfEntry cfT32 = true := by
  decide +kernel

theorem cfT33OK : nodesOK cfEntry cfT33 = true := nodesFork cfT31OK cfT32OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT34OK : nodesOK cfEntry cfT34 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT35OK : nodesOK cfEntry cfT35 = true := by
  decide +kernel

theorem cfT36OK : nodesOK cfEntry cfT36 = true := nodesFork cfT34OK cfT35OK

theorem cfT37OK : nodesOK cfEntry cfT37 = true := nodesFork cfT33OK cfT36OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT38OK : nodesOK cfEntry cfT38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT39OK : nodesOK cfEntry cfT39 = true := by
  decide +kernel

theorem cfT40OK : nodesOK cfEntry cfT40 = true := nodesFork cfT38OK cfT39OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT41OK : nodesOK cfEntry cfT41 = true := by
  decide +kernel

theorem cfT42OK : nodesOK cfEntry cfT42 = true := nodesFork cfT40OK cfT41OK

theorem cfT43OK : nodesOK cfEntry cfT43 = true := nodesFork cfT37OK cfT42OK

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

theorem cfT50OK : nodesOK cfEntry cfT50 = true := nodesFork cfT46OK cfT49OK

theorem cfT51OK : nodesOK cfEntry cfT51 = true := nodesFork cfT43OK cfT50OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT52OK : nodesOK cfEntry cfT52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT53OK : nodesOK cfEntry cfT53 = true := by
  decide +kernel

theorem cfT54OK : nodesOK cfEntry cfT54 = true := nodesFork cfT52OK cfT53OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT55OK : nodesOK cfEntry cfT55 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT56OK : nodesOK cfEntry cfT56 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT57OK : nodesOK cfEntry cfT57 = true := by
  decide +kernel

theorem cfT58OK : nodesOK cfEntry cfT58 = true := nodesFork cfT56OK cfT57OK

theorem cfT59OK : nodesOK cfEntry cfT59 = true := nodesFork cfT55OK cfT58OK

theorem cfT60OK : nodesOK cfEntry cfT60 = true := nodesFork cfT54OK cfT59OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT61OK : nodesOK cfEntry cfT61 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT62OK : nodesOK cfEntry cfT62 = true := by
  decide +kernel

theorem cfT63OK : nodesOK cfEntry cfT63 = true := nodesFork cfT61OK cfT62OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT64OK : nodesOK cfEntry cfT64 = true := by
  decide +kernel

theorem cfT65OK : nodesOK cfEntry cfT65 = true := nodesFork cfT63OK cfT64OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfT66OK : nodesOK cfEntry cfT66 = true := by
  decide +kernel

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

theorem cfT79OK : nodesOK cfEntry cfT79 = true := nodesFork cfT65OK cfT78OK

theorem cfT80OK : nodesOK cfEntry cfT80 = true := nodesFork cfT60OK cfT79OK

theorem cfT81OK : nodesOK cfEntry cfT81 = true := nodesFork cfT51OK cfT80OK

theorem cfT82OK : nodesOK cfEntry cfT82 = true := nodesFork cfT30OK cfT81OK

theorem cfTreeOK : nodesOK cfEntry cfTree = true := cfT82OK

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
  certLow cofactor (by decide +kernel) ⟨pt 6 26, pt 6 0, by decide +kernel⟩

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

def swapLastInput : Fin 7 → Fin 7 := ![6, 1, 2, 3, 4, 5, 0]

def restoreInputOrder : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]

def swappedTarget (x : Fin 7 → Bool) : Bool := target (x ∘ swapLastInput)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma restore_cofactor :
    (fun x : Fin 6 → Bool => swappedTarget (Fin.snoc (x ∘ restoreInputOrder) false)) = cofactor := by
  funext x
  revert x
  decide +kernel

theorem lower_from_cofactor : ∀ s, HasCircuitSize 7 target s → 10 ≤ s := by
  intro s h
  have rotated : HasCircuitSize 7 swappedTarget s := Restrictions.yn swapLastInput target s h
  obtain ⟨t, ht, hrest⟩ := Restrictions.q115 6 swappedTarget false s
    ⟨pt 7 48, by decide +kernel⟩ ⟨pt 6 0, pt 6 63, by decide +kernel⟩ rotated
  have ordered := Restrictions.yn restoreInputOrder _ t hrest
  rw [restore_cofactor] at ordered
  have hlower := lowCofactor t ordered
  omega

end PEqualNP.Outside.V_meta_108752__k10

open PEqualNP.Outside.V_meta_108752__k10 in
theorem PEqualNP.Outside.V_meta_108752__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (18446744073659022336 * 18446744073709551616 + 18445055223849287680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (18446744073659022336 * 18446744073709551616 + 18445055223849287680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨upper, lower_from_cofactor⟩
