import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108616__k10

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

def table : ℕ := 18446744069411241932 * 18446744073709551616 + 18446727516606472320

def target (x : Fin 7 → Bool) : Bool := table.testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [1, 7]⟩,
    ⟨.or, [10, 3]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [11, 13]⟩,
    ⟨.and, [12, 5]⟩, ⟨.or, [14, 15]⟩], 16⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 10 := by
  refine ⟨witness, ?_, by decide +kernel, by intro x; revert x; decide +kernel⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def directRows : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

def directMask : ℕ := (limbWord 18446744073709551615 18446744073709551615)

def directTarget : ℕ := (limbWord 18446727516606472320 18446744069411241932)

def directInputs : List ℕ := [(limbWord 12297829382473034410 12297829382473034410), (limbWord 14757395258967641292 14757395258967641292), (limbWord 17361641481138401520 17361641481138401520), (limbWord 18374966859414961920 18374966859414961920), (limbWord 18446462603027742720 18446462603027742720), (limbWord 18446744069414584320 18446744069414584320), (limbWord 0 18446744073709551615)]

def directRaw : List ℕ := [(limbWord 12297829382473034410 12297829382473034410), (limbWord 14757395258967641292 14757395258967641292), (limbWord 17361641481138401520 17361641481138401520), (limbWord 18374966859414961920 18374966859414961920), (limbWord 18446462603027742720 18446462603027742720), (limbWord 18446744069414584320 18446744069414584320), (limbWord 0 18446744073709551615)]

def directDist : List (ℕ × ℕ) :=
  [(4, (limbWord 3458782105742125704 4566560816)),
  (8, (limbWord 3674953788864552992 4315099955)),
  (2, (limbWord 13835072128819431584 5372887103)),
  (32, (limbWord 14371974188847216 3342386)),
  (16, (limbWord 14371781165997888 4298244096)),
  (1, (limbWord 9223381419212992704 6445236266)),
  (64, 16552804769612),
  (60, (limbWord 16625869741135 3)),
  (3, (limbWord 6917545446767899792 4835336245)),
  (7, (limbWord 7349891158064964033 4331890227)),
  (31, (limbWord 28727391274615137 4298309681)),
  (63, (limbWord 16548514848537 1)),
  (12, (limbWord 229700142134942858 4297261827)),
  (24, (limbWord 3675003331059667071 4298309939)),
  (48, (limbWord 298225349975935 51)),
  (15, (limbWord 28727005228916481 4298178645)),
  (6, (limbWord 14699765896465850882 4365470771)),
  (14, (limbWord 57437453354753922 4298572031)),
  (30, (limbWord 57438225446167363 4298309687)),
  (62, (limbWord 16539935006643 3)),
  (28, (limbWord 229697045722541967 4298309667)),
  (56, (limbWord 15458447092863 51))]

def directNeg : List (ℕ × ℕ) := [(14, directTarget), (19, directTarget), (43, directTarget), (85, directTarget), (96, directTarget)]

def directDict (i : ℕ) : ℕ :=
  if i < 400 then
    if i < 192 then
      if i < 96 then
        if i < 48 then
          if i < 16 then
            ([0, 4294967295, 281470681808895, 71777214294589695, 1085102592571150095, 3689348814741910323, 6148914691236517205, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615, (limbWord 65535 65535), (limbWord 16711935 16711935)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 32 then
              ([(limbWord 252645135 252645135), (limbWord 858993459 858993459), (limbWord 1431655765 1431655765), (limbWord 2863311530 2863311530), (limbWord 3435973836 3435973836), (limbWord 4042322160 4042322160), (limbWord 4278255360 4278255360), (limbWord 4294901760 4294901760), (limbWord 0 4294967295), (limbWord 4294967295 4294967295), (limbWord 18446744073709551615 4294967295), (limbWord 1095216660735 1095216660735), (limbWord 16557098929935 16557098929935), (limbWord 56294136361779 56294136361779), (limbWord 93823560602965 93823560602965), (limbWord 187647121205930 187647121205930)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 12297829382473034410 187647121205930), (limbWord 187649984473770 187649984473770), (limbWord 225176545447116 225176545447116), (limbWord 225179981368524 225179981368524), (limbWord 264913582878960 264913582878960), (limbWord 17361641481138401520 264913582878960), (limbWord 264917625139440 264917625139440), (limbWord 280375465148160 280375465148160), (limbWord 280379743338240 280379743338240), (limbWord 281470681743360 281470681743360), (limbWord 0 281470681808895), (limbWord 281470681808895 281470681808895), (limbWord 18446744073709551615 281470681808895), (limbWord 0 281474976710655), (limbWord 281474976710655 281474976710655), (limbWord 4222189076152335 4222189076152335)] : List ℕ).getD (i &&& 15) 0
        else
          if i < 64 then
            ([(limbWord 14355442858917939 14355442858917939), (limbWord 23925738098196565 23925738098196565), (limbWord 47851476196393130 47851476196393130), (limbWord 12297829382473034410 47851476196393130), (limbWord 47851479048563370 47851479048563370), (limbWord 48038393173158570 48038393173158570), (limbWord 57421771435671756 57421771435671756), (limbWord 14757395258967641292 57421771435671756), (limbWord 57421774858276044 57421774858276044), (limbWord 57646071807790284 57646071807790284), (limbWord 67555025218437360 67555025218437360), (limbWord 17361641481138401520 67555025218437360), (limbWord 67818908009165040 67818908009165040), (limbWord 71776119077928960 71776119077928960), (limbWord 18446462603027742720 71776119077928960), (limbWord 71777214277877760 71777214277877760)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 80 then
              ([(limbWord 18446744069414584320 71777214277877760), (limbWord 0 71777214294589695), (limbWord 71777214294589695 71777214294589695), (limbWord 18446744073709551615 71777214294589695), (limbWord 71777218572845055 71777218572845055), (limbWord 72057589742960640 72057589742960640), (limbWord 0 72057589759737855), (limbWord 72057589759737855 72057589759737855), (limbWord 217020518514230019 217020518514230019), (limbWord 361700864190383365 361700864190383365), (limbWord 723401728380766730 723401728380766730), (limbWord 12297829382473034410 723401728380766730), (limbWord 723401731075648170 723401731075648170), (limbWord 723578337436019370 723578337436019370), (limbWord 868082074056920076 868082074056920076), (limbWord 868082077290777804 868082077290777804)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 922126094231669964 922126094231669964), (limbWord 1080880403494997760 1080880403494997760), (limbWord 1080880407521591040 1080880407521591040), (limbWord 1085086035472220160 1085086035472220160), (limbWord 18446462603027742720 1085086035472220160), (limbWord 1085086039514480640 1085086039514480640), (limbWord 1085102592318504960 1085102592318504960), (limbWord 0 1085102592571150095), (limbWord 1085102592571150095 1085102592571150095), (limbWord 18446744073709551615 1085102592571150095), (limbWord 0 1085102596613472255), (limbWord 1085102596613472255 1085102596613472255), (limbWord 0 1085367506154029055), (limbWord 1085367506154029055 1085367506154029055), (limbWord 1152657617789587455 1152657617789587455), (limbWord 1229782938247303441 1229782938247303441)] : List ℕ).getD (i &&& 15) 0
      else
        if i < 144 then
          if i < 112 then
            ([(limbWord 2459565876494606882 2459565876494606882), (limbWord 12297829382473034410 2459565876494606882), (limbWord 2459565878785256106 2459565878785256106), (limbWord 2459715994191571626 2459715994191571626), (limbWord 3472328296227680304 3472328296227680304), (limbWord 17361641481138401520 3472328296227680304), (limbWord 3674993371882992384 3674993371882992384), (limbWord 18374966859414961920 3674993371882992384), (limbWord 3674993375305596672 3674993375305596672), (limbWord 3689292520605548544 3689292520605548544), (limbWord 18446462603027742720 3689292520605548544), (limbWord 3689348813882916864 3689348813882916864), (limbWord 18446744069414584320 3689348813882916864), (limbWord 0 3689348814741910323), (limbWord 3689348814741910323 3689348814741910323), (limbWord 18446744073709551615 3689348814741910323)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 128 then
              ([(limbWord 3689348818177884159 3689348818177884159), (limbWord 3689573991287357439 3689573991287357439), (limbWord 3746770586177582079 3746770586177582079), (limbWord 4539697694678990592 4539697694678990592), (limbWord 4557430888798830399 4557430888798830399), (limbWord 4919131752989213764 4919131752989213764), (limbWord 4919131755279862988 4919131755279862988), (limbWord 4957412933946328268 4957412933946328268), (limbWord 5787213827046133840 5787213827046133840), (limbWord 17361641481138401520 5787213827046133840), (limbWord 6124988953138320640 6124988953138320640), (limbWord 6124988955990490880 6124988955990490880), (limbWord 6148820867675914240 6148820867675914240), (limbWord 18446462603027742720 6148820867675914240), (limbWord 6148914689804861440 6148914689804861440), (limbWord 0 6148914691236517205)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 6148914691236517205 6148914691236517205), (limbWord 18446744073709551615 6148914691236517205), (limbWord 6148914694099828735 6148914694099828735), (limbWord 6149102338357723135 6149102338357723135), (limbWord 6196766165990113280 6196766165990113280), (limbWord 6196766167432910335 6196766167432910335), (limbWord 6872211557990727680 6872211557990727680), (limbWord 0 6872316419617283935), (limbWord 6872316419617283935 6872316419617283935), (limbWord 8608480567731124087 8608480567731124087), (limbWord 9259542123273814144 9259542123273814144), (limbWord 9799982325021313024 9799982325021313024), (limbWord 9838113388281462784 9838113388281462784), (limbWord 9838263503687778304 9838263503687778304), (limbWord 0 9838263505978427528), (limbWord 9838263505978427528 9838263505978427528)] : List ℕ).getD (i &&& 15) 0
        else
          if i < 160 then
            ([(limbWord 9838301035402668714 9838301035402668714), (limbWord 9857404096456984780 9857404096456984780), (limbWord 11529390970613309440 11529390970613309440), (limbWord 11574251045037015040 11574251045037015040), (limbWord 11574427651397386240 11574427651397386240), (limbWord 0 11574427654092267680), (limbWord 11574427654092267680 11574427654092267680), (limbWord 11574438692158220970 11574438692158220970), (limbWord 11577242446809702570 11577242446809702570), (limbWord 11719107999768421026 11719107999768421026), (limbWord 12153149036796881064 12153149036796881064), (limbWord 12249790989299875840 12249790989299875840), (limbWord 12249977903424471040 12249977903424471040), (limbWord 0 12249977906276641280), (limbWord 12249977906276641280 12249977906276641280), (limbWord 12249978636421081770 12249978636421081770)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 176 then
              ([(limbWord 12288259087233755784 12288259087233755784), (limbWord 12295014589755599520 12295014589755599520), (limbWord 12297641732488560640 12297641732488560640), (limbWord 0 12297641735351828480), (limbWord 12297641735351828480 12297641735351828480), (limbWord 12297791853048793224 12297791853048793224), (limbWord 12297818344407081120 12297818344407081120), (limbWord 12297828652328593920 12297828652328593920), (limbWord 0 12297829379609722880), (limbWord 12297829379609722880 12297829379609722880), (limbWord 12297829382473034410 12297829379609722880), (limbWord 12297829379609766570 12297829379609766570), (limbWord 12297829381900372104 12297829381900372104), (limbWord 11574427654092267680 12297829382304604320), (limbWord 12297829382304604320 12297829382304604320), (limbWord 12297829382439348392 12297829382439348392)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 12297829382461893120 12297829382461893120), (limbWord 12297829382470806152 12297829382470806152), (limbWord 12297829382472379040 12297829382472379040), (limbWord 12297829382472990720 12297829382472990720), (limbWord 12297829382473031840 12297829382473031840), (limbWord 0 12297829382473034410), (limbWord 2863311530 12297829382473034410), (limbWord 187647121205930 12297829382473034410), (limbWord 9838263505978427528 12297829382473034410), (limbWord 11574427654092267680 12297829382473034410), (limbWord 12153149036796881064 12297829382473034410), (limbWord 12249977906276641280 12297829382473034410), (limbWord 12288259087233755784 12297829382473034410), (limbWord 12295014589755599520 12297829382473034410), (limbWord 12297641735351828480 12297829382473034410), (limbWord 12297818344407081120 12297829382473034410)] : List ℕ).getD (i &&& 15) 0
    else
      if i < 288 then
        if i < 240 then
          if i < 208 then
            ([(limbWord 12297829379609722880 12297829382473034410), (limbWord 12297829382304604320 12297829382473034410), (limbWord 12297829382473034410 12297829382473034410), (limbWord 12659530246663417775 12297829382473034410), (limbWord 18446650250148948650 12297829382473034410), (limbWord 18446744072277895850 12297829382473034410), (limbWord 18446744073709551615 12297829382473034410), (limbWord 12297829382557249455 12297829382557249455), (limbWord 12297829383904668330 12297829383904668330), (limbWord 12297829382473034410 12297829383904690175), (limbWord 12297829383904690175 12297829383904690175), (limbWord 12297923206033637375 12297923206033637375), (limbWord 12321754755499010730 12321754755499010730), (limbWord 12321755120571230975 12321755120571230975), (limbWord 12587190073825341102 12587190073825341102), (limbWord 12658122850304700330 12658122850304700330)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 224 then
              ([(limbWord 12659524727630441130 12659524727630441130), (limbWord 12659530246663417775 12659530246663417775), (limbWord 13527593556008217258 13527593556008217258), (limbWord 13527612320720337851 13527612320720337851), (limbWord 13835269164735971328 13835269164735971328), (limbWord 13889101254044418048 13889101254044418048), (limbWord 13889313181676863488 13889313181676863488), (limbWord 0 13889313184910721216), (limbWord 13889313184910721216 13889313184910721216), (limbWord 13889366167627297008 13889366167627297008), (limbWord 13892690936171643084 13892690936171643084), (limbWord 14468034567615334600 14468034567615334600), (limbWord 14699749187159851008 14699749187159851008), (limbWord 14699973484109365248 14699973484109365248), (limbWord 0 14699973487531969536), (limbWord 14699973487531969536 14699973487531969536)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 14738254668489084040 14738254668489084040), (limbWord 14754017507706719424 14754017507706719424), (limbWord 14757170078986272768 14757170078986272768), (limbWord 0 14757170082422194176), (limbWord 14757170082422194176 14757170082422194176), (limbWord 14757170958595522764 14757170958595522764), (limbWord 14757320200119158920 14757320200119158920), (limbWord 14757382013288497344 14757382013288497344), (limbWord 14757394382794312704 14757394382794312704), (limbWord 0 14757395255531667456), (limbWord 14757395255531667456 14757395255531667456), (limbWord 14757395255545037004 14757395255545037004), (limbWord 14757395257822316680 14757395257822316680), (limbWord 14757395258765525184 14757395258765525184), (limbWord 14757395258954271744 14757395258954271744), (limbWord 14757395258967588864 14757395258967588864)] : List ℕ).getD (i &&& 15) 0
        else
          if i < 256 then
            ([(limbWord 0 14757395258967641292), (limbWord 3435973836 14757395258967641292), (limbWord 57421771435671756 14757395258967641292), (limbWord 9838263505978427528 14757395258967641292), (limbWord 13889313184910721216 14757395258967641292), (limbWord 14468034567615334600 14757395258967641292), (limbWord 14699973487531969536 14757395258967641292), (limbWord 14754017507706719424 14757395258967641292), (limbWord 14757170082422194176 14757395258967641292), (limbWord 14757320200119158920 14757395258967641292), (limbWord 14757382013288497344 14757395258967641292), (limbWord 14757395255531667456 14757395258967641292), (limbWord 14757395258765525184 14757395258967641292), (limbWord 14757395258967641292 14757395258967641292), (limbWord 14974415777481871311 14757395258967641292), (limbWord 18432388630850633676 14757395258967641292)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 272 then
              ([(limbWord 18446744072850558156 14757395258967641292), (limbWord 18446744073709551615 14757395258967641292), (limbWord 14757395259823292364 14757395259823292364), (limbWord 14757395259826634751 14757395259826634751), (limbWord 14757451334060670924 14757451334060670924), (limbWord 0 14757451553104003071), (limbWord 14757451553104003071 14757451553104003071), (limbWord 14771750701826559231 14771750701826559231), (limbWord 14973571339666640844 14973571339666640844), (limbWord 14974415777481871311 14974415777481871311), (limbWord 15982393049595305420 15982393049595305420), (limbWord 15987178197214944733 15987178197214944733), (limbWord 16204198715729174752 16204198715729174752), (limbWord 16927529800487840426 16927529800487840426), (limbWord 16927600443031988906 16927600443031988906), (limbWord 12297829382473034410 16927600444109941482)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 16927600444109941482 16927600444109941482), (limbWord 17063273453090303180 17063273453090303180), (limbWord 17072280789247118540 17072280789247118540), (limbWord 17072280789786094828 17072280789786094828), (limbWord 17149969068787297792 17149969068787297792), (limbWord 17197745778192984746 17197745778192984746), (limbWord 17197820543842822826 17197820543842822826), (limbWord 12297829382473034410 17197820544983690922), (limbWord 17197820544983690922 17197820544983690922), (limbWord 17207353456827616460 17207353456827616460), (limbWord 17207390839652535500 17207390839652535500), (limbWord 14757395258967641292 17207390840222969548), (limbWord 17207390840222969548 17207390840222969548), (limbWord 17216698429492559872 17216698429492559872), (limbWord 17216886075468458666 17216886075468458666), (limbWord 12297829382473034410 17216886076613765802)] : List ℕ).getD (i &&& 15) 0
      else
        if i < 336 then
          if i < 304 then
            ([(limbWord 17216886076613765802 17216886076613765802), (limbWord 17216923605465353420 17216923605465353420), (limbWord 17216923606038006988 17216923606038006988), (limbWord 17216961131453612032 17216961131453612032), (limbWord 12297829382473034410 17216961134316923562), (limbWord 17216961134316923562 17216961134316923562), (limbWord 14757395258967641292 17216961134889585868), (limbWord 17216961134889585868 17216961134889585868), (limbWord 17216961135460019916 17216961135460019916), (limbWord 17216961135462230698 17216961135462230698), (limbWord 0 17216961135462248174), (limbWord 12297829382473034410 17216961135462248174), (limbWord 14757395258967641292 17216961135462248174), (limbWord 17216886076613765802 17216961135462248174), (limbWord 17216961134316923562 17216961135462248174), (limbWord 17216961135462248174 17216961135462248174)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 320 then
              ([(limbWord 17293822573129236480 17293822573129236480), (limbWord 17294086451893370880 17294086451893370880), (limbWord 0 17294086455919964160), (limbWord 17294086455919964160 17294086455919964160), (limbWord 17339123139398922400 17339123139398922400), (limbWord 17348130476094714048 17348130476094714048), (limbWord 17361376563513262080 17361376563513262080), (limbWord 0 17361376567555522560), (limbWord 17361376567555522560 17361376567555522560), (limbWord 17361553176610775200 17361553176610775200), (limbWord 17361588498421825728 17361588498421825728), (limbWord 17361640450346250240 17361640450346250240), (limbWord 0 17361641477096079360), (limbWord 17361641477096079360 17361641477096079360), (limbWord 17361641481138401520 17361641477096079360), (limbWord 17361641479790960800 17361641479790960800)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 17361641480329937088 17361641480329937088), (limbWord 17361641480868913376 17361641480868913376), (limbWord 17361641481122672640 17361641481122672640), (limbWord 17361641481135255744 17361641481135255744), (limbWord 17361641481138339840 17361641481138339840), (limbWord 17361641481138380960 17361641481138380960), (limbWord 0 17361641481138401520), (limbWord 11574427654092267680 17361641481138401520), (limbWord 13889313184910721216 17361641481138401520), (limbWord 17294086455919964160 17361641481138401520), (limbWord 17361376567555522560 17361641481138401520), (limbWord 17361641477096079360 17361641481138401520), (limbWord 17361641481138401520 17361641481138401520), (limbWord 18446744073709551615 17361641481138401520), (limbWord 17361641481138401520 17361641481391046655), (limbWord 17361641481391046655 17361641481391046655)] : List ℕ).getD (i &&& 15) 0
        else
          if i < 368 then
            if i < 352 then
              ([(limbWord 17361658038237331455 17361658038237331455), (limbWord 17365863666171248640 17365863666171248640), (limbWord 17365863670214553855 17365863670214553855), (limbWord 17578658688232845552 17578658688232845552), (limbWord 17578661999652631539 17578661999652631539), (limbWord 17723342345328784885 17723342345328784885), (limbWord 17361641481138401520 17940362863843014904), (limbWord 17940362863843014904 17940362863843014904), (limbWord 18014673391583296000 18014673391583296000), (limbWord 18062436906849446570 18062436906849446570), (limbWord 18062524866437491370 18062524866437491370), (limbWord 12297829382473034410 18062524867779689130), (limbWord 18062524867779689130 18062524867779689130), (limbWord 18082217421685453040 18082217421685453040), (limbWord 17361641481138401520 18082228416801733360), (limbWord 18082228416801733360 18082228416801733360)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 18084767257870336000 18084767257870336000), (limbWord 18084954903644121770 18084954903644121770), (limbWord 12297829382473034410 18084954904991541930), (limbWord 18084954904991541930 18084954904991541930), (limbWord 18085032171284787440 18085032171284787440), (limbWord 17361641481138401520 18085032171453214960), (limbWord 18085032171453214960 18085032171453214960), (limbWord 18085043205308416000 18085043205308416000), (limbWord 12297829382473034410 18085043208171727530), (limbWord 18085043208171727530 18085043208171727530), (limbWord 17361641481138401520 18085043209350738160), (limbWord 18085043209350738160 18085043209350738160), (limbWord 18085043209519147690 18085043209519147690), (limbWord 0 18085043209519168250), (limbWord 12297829382473034410 18085043209519168250), (limbWord 17361641481138401520 18085043209519168250)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 384 then
              ([(limbWord 18084954904991541930 18085043209519168250), (limbWord 18085043208171727530 18085043209519168250), (limbWord 18085043209519168250 18085043209519168250), (limbWord 18158790778715962368 18158790778715962368), (limbWord 18216159773593488588 18216159773593488588), (limbWord 18216212549346315468 18216212549346315468), (limbWord 14757395258967641292 18216212550151634124), (limbWord 18216212550151634124 18216212550151634124), (limbWord 18226332609794863344 18226332609794863344), (limbWord 17361641481138401520 18226345803934399728), (limbWord 18226345803934399728 18226345803934399728), (limbWord 18229445395933298688 18229445395933298688), (limbWord 18229670571670293708 18229670571670293708), (limbWord 18229670572478745804 18229670572478745804), (limbWord 18229710309314064624 18229710309314064624), (limbWord 17361641481138401520 18229710309516177648)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 18229710309516177648 18229710309516177648), (limbWord 18229723550950883328 18229723550950883328), (limbWord 14757395258967641292 18229723554386857164), (limbWord 18229723554386857164 18229723554386857164), (limbWord 17361641481138401520 18229723554993205488), (limbWord 18229723554993205488 18229723554993205488), (limbWord 18229723555192175820 18229723555192175820), (limbWord 0 18229723555195321596), (limbWord 14757395258967641292 18229723555195321596), (limbWord 17361641481138401520 18229723555195321596), (limbWord 18229723555195321596 18229723555195321596), (limbWord 18360329937284300492 18360329937284300492), (limbWord 18374311181117467306 18374311181117467306), (limbWord 18374403899456662186 18374403899456662186), (limbWord 18374403900029324492 18374403900029324492), (limbWord 12297829382473034410 18374403900871474942)] : List ℕ).getD (i &&& 15) 0
  else
    if i < 592 then
      if i < 496 then
        if i < 448 then
          if i < 416 then
            ([(limbWord 17361641481138401520 18374403900871474942), (limbWord 18374403900871474942 18374403900871474942), (limbWord 18374686479671623680 18374686479671623680), (limbWord 0 18374686483949813760), (limbWord 18374686483949813760 18374686483949813760), (limbWord 18374742559042843392 18374742559042843392), (limbWord 18374873400926579200 18374873400926579200), (limbWord 18374910784321932288 18374910784321932288), (limbWord 18374950366740541440 18374950366740541440), (limbWord 0 18374966855136706560), (limbWord 18374966855136706560 18374966855136706560), (limbWord 18374966857988876800 18374966857988876800), (limbWord 18374966858559310848 18374966858559310848), (limbWord 18374966859163299840 18374966859163299840), (limbWord 18374966859414896640 18374966859414896640), (limbWord 0 18374966859414961920)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 432 then
              ([(limbWord 4278255360 18374966859414961920), (limbWord 12249977906276641280 18374966859414961920), (limbWord 14699973487531969536 18374966859414961920), (limbWord 17294086455919964160 18374966859414961920), (limbWord 18374686483949813760 18374966859414961920), (limbWord 18374873400926579200 18374966859414961920), (limbWord 18374950366740541440 18374966859414961920), (limbWord 18374966855136706560 18374966859414961920), (limbWord 18374966859414961920 18374966859414961920), (limbWord 18446744073692839680 18374966859414961920), (limbWord 18446744073709551615 18374966859414961920), (limbWord 18374966859431673855 18374966859431673855), (limbWord 18374967735588290508 18374967735588290508), (limbWord 18374967954631622655 18374967954631622655), (limbWord 18379189048491114255 18379189048491114255), (limbWord 18389322302273879859 18389322302273879859)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 18398892597513158485 18398892597513158485), (limbWord 18410996206198128512 18410996206198128512), (limbWord 18413248040363163392 18413248040363163392), (limbWord 18374966859414961920 18413248040372076424), (limbWord 18413248040372076424 18413248040372076424), (limbWord 18420003542883434240 18420003542883434240), (limbWord 18420003542893920160 18420003542893920160), (limbWord 18422537230001766400 18422537230001766400), (limbWord 18422724875696908970 18422724875696908970), (limbWord 12297829382473034410 18422724877122972330), (limbWord 18422724877122972330 18422724877122972330), (limbWord 18422817605455773440 18422817605455773440), (limbWord 18422817605466914560 18422817605466914560), (limbWord 18422818331321958400 18422818331321958400), (limbWord 12297829382473034410 18422818334185269930), (limbWord 18422818334185269930 18422818334185269930)] : List ℕ).getD (i &&& 15) 0
        else
          if i < 464 then
            ([(limbWord 18374966859414961920 18422818335600213760), (limbWord 18422818335600213760 18422818335600213760), (limbWord 18422818335611333290 18422818335611333290), (limbWord 0 18422818335611355050), (limbWord 12297829382473034410 18422818335611355050), (limbWord 18374966859414961920 18422818335611355050), (limbWord 18422724877122972330 18422818335611355050), (limbWord 18422818334185269930 18422818335611355050), (limbWord 18422818335611355050 18422818335611355050), (limbWord 18429010054955990784 18429010054955990784), (limbWord 18429010879577128704 18429010879577128704), (limbWord 18374966859414961920 18429010879589711808), (limbWord 18429010879589711808 18429010879589711808), (limbWord 18432107379212156928 18432107379212156928), (limbWord 18432332554901966028 18432332554901966028), (limbWord 14757395258967641292 18432332555757604044)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 480 then
              ([(limbWord 18432332555757604044 18432332555757604044), (limbWord 18432369939152957132 18432369939152957132), (limbWord 18432385332315749580 18432385332315749580), (limbWord 18432387754663935744 18432387754663935744), (limbWord 18374966859414961920 18432387754677305088), (limbWord 18432387754677305088 18432387754677305088), (limbWord 18432388626559008768 18432388626559008768), (limbWord 14757395258967641292 18432388629994982604), (limbWord 18432388629994982604 18432388629994982604), (limbWord 18432388630565416652 18432388630565416652), (limbWord 18432388630800301260 18432388630800301260), (limbWord 18374966859414961920 18432388630837264128), (limbWord 18432388630837264128 18432388630837264128), (limbWord 18432388630849847232 18432388630849847232), (limbWord 18432388630850620620 18432388630850620620), (limbWord 0 18432388630850633676)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 14757395258967641292 18432388630850633676), (limbWord 17207390840222969548 18432388630850633676), (limbWord 17348130476094714048 18432388630850633676), (limbWord 18216212550151634124 18432388630850633676), (limbWord 18374966859414961920 18432388630850633676), (limbWord 18429010879589711808 18432388630850633676), (limbWord 18432332555757604044 18432388630850633676), (limbWord 18432388629994982604 18432388630850633676), (limbWord 18432388630837264128 18432388630850633676), (limbWord 18432388630849847232 18432388630850633676), (limbWord 18432388630850633676 18432388630850633676), (limbWord 18441865175543753386 18441865175543753386), (limbWord 18441958924659370666 18441958924659370666), (limbWord 18441958925232032972 18441958925232032972), (limbWord 18441958926074314496 18441958926074314496), (limbWord 18441958926087684044 18441958926087684044)] : List ℕ).getD (i &&& 15) 0
      else
        if i < 544 then
          if i < 512 then
            ([(limbWord 0 18441958926089912302), (limbWord 12297829382473034410 18441958926089912302), (limbWord 18441958926089912302 18441958926089912302), (limbWord 18442240478376099840 18442240478376099840), (limbWord 18442505391707320560 18442505391707320560), (limbWord 17361641481138401520 18442505391958978800), (limbWord 18442505391958978800 18442505391958978800), (limbWord 18442520853825519360 18442520853825519360), (limbWord 18442520853841248000 18442520853841248000), (limbWord 18442521880339415040 18442521880339415040), (limbWord 17361641481138401520 18442521884381737200), (limbWord 18442521884381737200 18442521884381737200), (limbWord 18374966859414961920 18442521884617670400), (limbWord 18442521884617670400 18442521884617670400), (limbWord 18442521884630253504 18442521884630253504), (limbWord 0 18442521884633399280)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 528 then
              ([(limbWord 17361641481138401520 18442521884633399280), (limbWord 18374966859414961920 18442521884633399280), (limbWord 18442505391958978800 18442521884633399280), (limbWord 18442521884633399280 18442521884633399280), (limbWord 18445242875265067690 18445242875265067690), (limbWord 18445336675919506090 18445336675919506090), (limbWord 18445336677334449920 18445336677334449920), (limbWord 12297829382473034410 18445336677350834170), (limbWord 17361641481138401520 18445336677350834170), (limbWord 18445336677350834170 18445336677350834170), (limbWord 18445899635035524300 18445899635035524300), (limbWord 18445899635877805824 18445899635877805824), (limbWord 18445899635891175372 18445899635891175372), (limbWord 17361641481138401520 18445899635894321148), (limbWord 18445899635894321148 18445899635894321148), (limbWord 0 18446462598732840960)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 18446462598732840960 18446462598732840960), (limbWord 18446462603027742720 18446462598732840960), (limbWord 18446462601596108800 18446462601596108800), (limbWord 18446462602168762368 18446462602168762368), (limbWord 18446462602775101440 18446462602775101440), (limbWord 18446462603011031040 18446462603011031040), (limbWord 18446462603024400384 18446462603024400384), (limbWord 18446462603026759680 18446462603026759680), (limbWord 0 18446462603027742720), (limbWord 12297641735351828480 18446462603027742720), (limbWord 14757170082422194176 18446462603027742720), (limbWord 17361376567555522560 18446462603027742720), (limbWord 18374686483949813760 18446462603027742720), (limbWord 18446462598732840960 18446462603027742720), (limbWord 18446462603027742720 18446462603027742720), (limbWord 18446744073709551615 18446462603027742720)] : List ℕ).getD (i &&& 15) 0
        else
          if i < 560 then
            ([(limbWord 18446462603027742720 18446462603027808255), (limbWord 18446462603027808255 18446462603027808255), (limbWord 18446463698244403455 18446463698244403455), (limbWord 18446479160126672655 18446479160126672655), (limbWord 18446518897164104499 18446518897164104499), (limbWord 18446556426588345685 18446556426588345685), (limbWord 18446603890271944832 18446603890271944832), (limbWord 18446462603027742720 18446612720724707464), (limbWord 18446612720724707464 18446612720724707464), (limbWord 18446638524888227840 18446638524888227840), (limbWord 18446639212082954240 18446639212082954240), (limbWord 18446462603027742720 18446639212082995360), (limbWord 18446639212082995360 18446639212082995360), (limbWord 18446462603027742720 18446649520004508160), (limbWord 18446649520004508160 18446649520004508160), (limbWord 18446650245854003200 18446650245854003200)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 576 then
              ([(limbWord 12297829382473034410 18446650248717314730), (limbWord 18446650248717314730 18446650248717314730), (limbWord 18446650249862621866 18446650249862621866), (limbWord 18446650249896304800 18446650249896304800), (limbWord 18446650250064734890 18446650250064734890), (limbWord 18446650250143378090 18446650250143378090), (limbWord 18446462603027742720 18446650250148904960), (limbWord 18446650250148904960 18446650250148904960), (limbWord 18446639212082995360 18446650250148946080), (limbWord 18446650250148946080 18446650250148946080), (limbWord 0 18446650250148948650), (limbWord 12297829382473034410 18446650250148948650), (limbWord 17216886076613765802 18446650250148948650), (limbWord 17361553176610775200 18446650250148948650), (limbWord 18084954904991541930 18446650250148948650), (limbWord 18422724877122972330 18446650250148948650)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 18446462603027742720 18446650250148948650), (limbWord 18446639212082995360 18446650250148948650), (limbWord 18446650248717314730 18446650250148948650), (limbWord 18446650250148948650 18446650250148948650), (limbWord 18446674533893996544 18446674533893996544), (limbWord 18446462603027742720 18446674533894045888), (limbWord 18446674533894045888 18446674533894045888), (limbWord 18446462603027742720 18446686903399861248), (limbWord 18446686903399861248 18446686903399861248), (limbWord 18446687775278235648 18446687775278235648), (limbWord 14757395258967641292 18446687778714209484), (limbWord 18446687778714209484 18446687778714209484), (limbWord 18446687779569847500 18446687779569847500), (limbWord 18446462603027742720 18446687779573137408), (limbWord 18446687779573137408 18446687779573137408), (limbWord 0 18446687779573189836)] : List ℕ).getD (i &&& 15) 0
    else
      if i < 688 then
        if i < 640 then
          if i < 608 then
            ([(limbWord 14757395258967641292 18446687779573189836), (limbWord 18446462603027742720 18446687779573189836), (limbWord 18446687779573189836 18446687779573189836), (limbWord 18446725307565779626 18446725307565779626), (limbWord 18446725308138441932 18446725308138441932), (limbWord 18446725308997413546 18446725308997413546), (limbWord 12297829382473034410 18446725308997431022), (limbWord 18446462603027742720 18446725308997431022), (limbWord 18446650250148948650 18446725308997431022), (limbWord 18446725308997431022 18446725308997431022), (limbWord 18446726485818408960 18446726485818408960), (limbWord 18446462603027742720 18446726485818470400), (limbWord 18446726485818470400 18446726485818470400), (limbWord 18446727512315658240 18446727512315658240), (limbWord 17361641481138401520 18446727516357980400), (limbWord 18446727516357980400 18446727516357980400)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 624 then
              ([(limbWord 18446727516609638640 18446727516609638640), (limbWord 18446462603027742720 18446727516610560000), (limbWord 18446727516610560000 18446727516610560000), (limbWord 18446727516610601120 18446727516610601120), (limbWord 0 18446727516610621680), (limbWord 17361641481138401520 18446727516610621680), (limbWord 18442505391958978800 18446727516610621680), (limbWord 18446462603027742720 18446727516610621680), (limbWord 18446639212082995360 18446727516610621680), (limbWord 18446727516357980400 18446727516610621680), (limbWord 18446727516610560000 18446727516610621680), (limbWord 18446727516610621680 18446727516610621680), (limbWord 18446738550381608960 18446738550381608960), (limbWord 18446738553244920490 18446738553244920490), (limbWord 18446738554676554410 18446738554676554410), (limbWord 12297829382473034410 18446738554676574970)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 17361641481138401520 18446738554676574970), (limbWord 18446462603027742720 18446738554676574970), (limbWord 18446650250148948650 18446738554676574970), (limbWord 18446738554676574970 18446738554676574970), (limbWord 18446740761430772940 18446740761430772940), (limbWord 17361641481138401520 18446740762289765628), (limbWord 18446462603027742720 18446740762289765628), (limbWord 18446740762289765628 18446740762289765628), (limbWord 18446742974197923840 18446742974197923840), (limbWord 18374966859414961920 18446742978476179200), (limbWord 18446742978476179200 18446742978476179200), (limbWord 18446462603027742720 18446742978492825600), (limbWord 18446742978492825600 18446742978492825600), (limbWord 0 18446742978492890880), (limbWord 18374966859414961920 18446742978492890880), (limbWord 18446462603027742720 18446742978492890880)] : List ℕ).getD (i &&& 15) 0
        else
          if i < 656 then
            ([(limbWord 18446742978492890880 18446742978492890880), (limbWord 18446743707205675690 18446743707205675690), (limbWord 18446743708620619520 18446743708620619520), (limbWord 18446743708637309610 18446743708637309610), (limbWord 12297829382473034410 18446743708637331370), (limbWord 18446462603027742720 18446743708637331370), (limbWord 18446650250148948650 18446743708637331370), (limbWord 18446743708637331370 18446743708637331370), (limbWord 18446743853807226060 18446743853807226060), (limbWord 18446743854649507584 18446743854649507584), (limbWord 18446743854662877132 18446743854662877132), (limbWord 18446462603027742720 18446743854666219468), (limbWord 18446743854666219468 18446743854666219468), (limbWord 18446744009268330240 18446744009268330240), (limbWord 17361641481138401520 18446744009285042160), (limbWord 18446462603027742720 18446744009285042160)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 672 then
              ([(limbWord 18446744009285042160 18446744009285042160), (limbWord 0 18446744069414584320), (limbWord 12297829379609722880 18446744069414584320), (limbWord 14757395255531667456 18446744069414584320), (limbWord 17361641477096079360 18446744069414584320), (limbWord 18374966855136706560 18446744069414584320), (limbWord 18446462598732840960 18446744069414584320), (limbWord 18446727512315658240 18446744069414584320), (limbWord 18446744069414584320 18446744069414584320), (limbWord 18446744073709551615 18446744069414584320), (limbWord 18446744069414649855 18446744069414649855), (limbWord 18446744069431296255 18446744069431296255), (limbWord 18446744069666246400 18446744069666246400), (limbWord 18446744069667229455 18446744069667229455), (limbWord 18446744070273577779 18446744070273577779), (limbWord 18446744070846240085 18446744070846240085)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 18446744071570489472 18446744071570489472), (limbWord 18446744071696320512 18446744071696320512), (limbWord 18446744069414584320 18446744071705233544), (limbWord 18446744071705233544 18446744071705233544), (limbWord 18446744072098979840 18446744072098979840), (limbWord 18446744072109465760 18446744072109465760), (limbWord 18446744072266711040 18446744072266711040), (limbWord 18446744069414584320 18446744072266754560), (limbWord 18446744072266754560 18446744072266754560), (limbWord 18446744072277852160 18446744072277852160), (limbWord 0 18446744072277895850), (limbWord 12297829382473034410 18446744072277895850), (limbWord 18446744069414584320 18446744072277895850), (limbWord 18446744072277895850 18446744072277895850), (limbWord 18446744072648392704 18446744072648392704), (limbWord 18446744069414584320 18446744072648442048)] : List ℕ).getD (i &&& 15) 0
      else
        if i < 736 then
          if i < 704 then
            ([(limbWord 18446744072648442048 18446744072648442048), (limbWord 18446744072837136384 18446744072837136384), (limbWord 18446744069414584320 18446744072837188608), (limbWord 18446744072837188608 18446744072837188608), (limbWord 18446744069414584320 18446744072850505728), (limbWord 18446744072850505728 18446744072850505728), (limbWord 0 18446744072850558156), (limbWord 14757395258967641292 18446744072850558156), (limbWord 18446744069414584320 18446744072850558156), (limbWord 18446744072850558156 18446744072850558156), (limbWord 18446744073423220462 18446744073423220462), (limbWord 18446744073441116160 18446744073441116160), (limbWord 18446744069414584320 18446744073441177600), (limbWord 18446744073441177600 18446744073441177600), (limbWord 18446744073456844800 18446744073456844800), (limbWord 0 18446744073456906480)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 720 then
              ([(limbWord 17361641481138401520 18446744073456906480), (limbWord 18446744069414584320 18446744073456906480), (limbWord 18446744073456906480 18446744073456906480), (limbWord 18446744073625336570 18446744073625336570), (limbWord 18446744073659022588 18446744073659022588), (limbWord 18446744069414584320 18446744073692774400), (limbWord 18446744073692774400 18446744073692774400), (limbWord 18446744073692817920 18446744073692817920), (limbWord 0 18446744073692839680), (limbWord 18374966859414961920 18446744073692839680), (limbWord 18446744069414584320 18446744073692839680), (limbWord 18446744072266754560 18446744073692839680), (limbWord 18446744073692774400 18446744073692839680), (limbWord 18446744073692839680 18446744073692839680), (limbWord 18446744073703980970 18446744073703980970), (limbWord 0 18446744073706209228)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 18446744069414584320 18446744073706209228), (limbWord 18446744073706209228 18446744073706209228), (limbWord 18446744073708568560 18446744073708568560), (limbWord 0 18446744073709486080), (limbWord 18446462603027742720 18446744073709486080), (limbWord 18446744069414584320 18446744073709486080), (limbWord 18446744073709486080 18446744073709486080), (limbWord 18446744073709529770 18446744073709529770), (limbWord 18446744073709538508 18446744073709538508), (limbWord 18446744073709547760 18446744073709547760), (limbWord 18446744073709551360 18446744073709551360), (limbWord 0 18446744073709551615), (limbWord 4294967295 18446744073709551615), (limbWord 281470681808895 18446744073709551615), (limbWord 71777214294589695 18446744073709551615), (limbWord 1085102592571150095 18446744073709551615)] : List ℕ).getD (i &&& 15) 0
        else
          if i < 768 then
            if i < 752 then
              ([(limbWord 3689292520605548544 18446744073709551615), (limbWord 3689348814741910323 18446744073709551615), (limbWord 6148914691236517205 18446744073709551615), (limbWord 9259542123273814144 18446744073709551615), (limbWord 9838263505978427528 18446744073709551615), (limbWord 11529390970613309440 18446744073709551615), (limbWord 11574251045037015040 18446744073709551615), (limbWord 11574427651397386240 18446744073709551615), (limbWord 11574427654092267680 18446744073709551615), (limbWord 12249790989299875840 18446744073709551615), (limbWord 12249977906276641280 18446744073709551615), (limbWord 12297641732488560640 18446744073709551615), (limbWord 12297641735351828480 18446744073709551615), (limbWord 12297829379609722880 18446744073709551615), (limbWord 12297829382473034410 18446744073709551615), (limbWord 13889101254044418048 18446744073709551615)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 13889313181676863488 18446744073709551615), (limbWord 13889313184910721216 18446744073709551615), (limbWord 14699749187159851008 18446744073709551615), (limbWord 14699973487531969536 18446744073709551615), (limbWord 14757170078986272768 18446744073709551615), (limbWord 14757170082422194176 18446744073709551615), (limbWord 14757395255531667456 18446744073709551615), (limbWord 14757395258967641292 18446744073709551615), (limbWord 17216961135462248174 18446744073709551615), (limbWord 17293822573129236480 18446744073709551615), (limbWord 17294086451893370880 18446744073709551615), (limbWord 17294086455919964160 18446744073709551615), (limbWord 17361376563513262080 18446744073709551615), (limbWord 17361376567555522560 18446744073709551615), (limbWord 17361553176610775200 18446744073709551615), (limbWord 17361641477096079360 18446744073709551615)] : List ℕ).getD (i &&& 15) 0
          else
            if i < 784 then
              ([(limbWord 17361641479790960800 18446744073709551615), (limbWord 17361641481138339840 18446744073709551615), (limbWord 17361641481138401520 18446744073709551615), (limbWord 18085043209519168250 18446744073709551615), (limbWord 18229723555195321596 18446744073709551615), (limbWord 18374686479671623680 18446744073709551615), (limbWord 18374686483949813760 18446744073709551615), (limbWord 18374966855136706560 18446744073709551615), (limbWord 18374966859414961920 18446744073709551615), (limbWord 18422818335611355050 18446744073709551615), (limbWord 18432388630850633676 18446744073709551615), (limbWord 18442240478376099840 18446744073709551615), (limbWord 18442521884633399280 18446744073709551615), (limbWord 18446462598732840960 18446744073709551615), (limbWord 18446462602775101440 18446744073709551615), (limbWord 18446462603011031040 18446744073709551615)] : List ℕ).getD (i &&& 15) 0
            else
              ([(limbWord 18446462603027742720 18446744073709551615), (limbWord 18446650250148948650 18446744073709551615), (limbWord 18446687779573189836 18446744073709551615), (limbWord 18446727512315658240 18446744073709551615), (limbWord 18446727516610621680 18446744073709551615), (limbWord 18446742978492890880 18446744073709551615), (limbWord 18446744069414584320 18446744073709551615), (limbWord 18446744072277895850 18446744073709551615), (limbWord 18446744072850558156 18446744073709551615), (limbWord 18446744073456906480 18446744073709551615), (limbWord 18446744073692839680 18446744073709551615), (limbWord 18446744073709486080 18446744073709551615), (limbWord 18446744073709551615 18446744073709551615)] : List ℕ).getD (i &&& 15) 0

noncomputable def directT0 : BT :=
  packedTree directDict directRaw 10 6 50 [12007925039634919733, 2424003525037375902, 9435855015851079593, 11832297791576934820, 10438970130619991794, 10578236563467063904, 5308560698640464218, 3383721907917861841, 15676842640046270636, 8922990505767905938, 17678077431202096312, 4993766823043870008, 6797664157698974525, 12153435951493632333, 3165174504448060631, 6649674308777383817, 2709729037055536673, 6928695157383296369, 12360460735828808781, 3323974964797597191, 1353397132120544097, 8155018061807128599, 5437050001969707277, 5219428303236329428, 820315602618698632, 16759631836771179790, 18346226949517951710, 15606457818411411606, 5095614410204319888, 10394590412]

noncomputable def directT1 : BT :=
  packedTree directDict directRaw 10 6 51 [4024505991605698326, 11649834816296783204, 15327108759195395817, 7792787641766033003, 964957344547767029, 4011196184893142869, 13129267201929753060, 8485018121166300806, 2468951788795907923, 412803961775829260, 12396350732835789290, 6944236618974986462, 4609533080305013576, 14033532897992366256, 701869971030245919, 17606885390338416406, 13952117976605962349, 13696298585216475074, 17282757607737148173, 14232513790939746656, 17895591968010078171, 13993793866888687771, 18341765036823072706, 888295771209668115, 14232966789743473001, 2747]

noncomputable def directT2 : BT := BT.fork directT0 [5, directDict 295, directDict 332, directDict 424, directDict 556, directDict 664, directDict 731] directT1

noncomputable def directT3 : BT :=
  packedTree directDict directRaw 10 5 25 [17895168491510364950, 14043333464266158279, 9046338560583937986, 6371676669982742041, 13245475593382843836, 10020750812354945731, 9565131303231561591, 11700947735822858328, 11079178043719017655, 687220892874386872, 9671391]

noncomputable def directT4 : BT :=
  packedTree directDict directRaw 10 5 26 [17913256617430318614, 2271372906339975506, 5500441153528335123, 14034764419870796252, 3151977773334366959, 2288619509133646314, 2751065001748825483, 16312833831085300414, 6409799288679138734, 9914378707163770872, 7755402501853058875, 34493464402319329]

noncomputable def directT5 : BT := BT.fork directT3 [6, directDict 152, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT4

noncomputable def directT6 : BT :=
  packedTree directDict directRaw 10 5 25 [17895292770688007446, 11494768046646571391, 14442046911936400151, 11729449107424014515, 4359074439019990623, 7196726587616163110, 1170125095719905170, 11408695004699948123, 6515368616297152325, 14974860100856052212, 9200462380098247]

noncomputable def directT7 : BT :=
  packedTree directDict directRaw 10 5 26 [8960375376011058966, 14560051167927775907, 8902266390901448546, 6480818595716601445, 7345767123394973148, 10042164901226341075, 1635896879890217183, 14626665635798413375, 16345616872830269621, 13537692241006800519]

noncomputable def directT8 : BT := BT.fork directT6 [6, directDict 194, directDict 253, directDict 321, directDict 424, directDict 542, directDict 664, directDict 731] directT7

noncomputable def directT9 : BT := BT.fork directT5 [6, directDict 188, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT8

noncomputable def directT10 : BT := BT.fork directT2 [6, directDict 92, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664] directT9

noncomputable def directT11 : BT :=
  packedTree directDict directRaw 10 6 50 [18184140556992995094, 15538528585147528700, 6884701114150627298, 6557661266284844735, 3742891503865168124, 10039710791522312920, 972264628460897503, 17395860515390946395, 6095557956414395621, 13703702008537067403, 7705369471258221223, 17853864434038318577, 2403830552075406165, 16345311208584444086, 12821619872471821403, 7537751124638637862, 1635703365322566130, 11636274634431489503, 16343931321454393525, 10013625427564012157]

noncomputable def directT12 : BT :=
  packedTree directDict directRaw 10 5 25 [13572237247577419542, 1252830177931080833, 3252284023572499293, 3997143284624015838, 14530158185924194665, 13590289029485316659, 8918717284367203524, 5562489895109757771, 16344564640194650782, 11454777340534826669, 20672278]

noncomputable def directT13 : BT :=
  packedTree directDict directRaw 10 5 26 [13572069091012835094, 18142096520050717975, 3230478509301795663, 14679680261253926878, 14239043790694216038, 17147198772158871581, 13309146097441893932, 11335246688130524967, 17804551473501732293, 14107909123621137646, 842321552597]

noncomputable def directT14 : BT := BT.fork directT12 [6, directDict 194, directDict 253, directDict 332, directDict 424, directDict 639, directDict 664, directDict 731] directT13

noncomputable def directT15 : BT := BT.fork directT11 [6, directDict 194, directDict 253, directDict 332, directDict 424, directDict 556, directDict 664, directDict 744] directT14

noncomputable def directT16 : BT :=
  packedTree directDict directRaw 10 5 25 [15896008962110355222, 11081562488491750356, 15986751634221639868, 13811917374525978931, 12968638881060498815, 10037485555042220984, 13309855698472313723, 12082844234863962599, 8869453243509456325, 15452531153278225575, 12248408169072255507, 0]

noncomputable def directT17 : BT :=
  packedTree directDict directRaw 10 5 26 [414147779754244902, 1609963797257045412, 16135369855123369723, 7119064773369256114, 6898823238697457567, 17030789658726169366, 3192685338146943981, 1426685298685612874, 4512261164962598691, 3858735349656108427, 7295856451844037081, 33617453]

noncomputable def directT18 : BT := BT.fork directT16 [6, directDict 194, directDict 253, directDict 349, directDict 424, directDict 542, directDict 664, directDict 731] directT17

noncomputable def directT19 : BT :=
  packedTree directDict directRaw 10 5 25 [7797524766545083158, 1930250040686702513, 13829527550284349376, 7121096670921349300, 11258307802546153055, 7785032596466236182, 6905792326746200755, 11974337847951977538, 3718060060194318016, 10950945734027224759, 1126698616171043450, 536823184]

noncomputable def directT20 : BT :=
  packedTree directDict directRaw 10 5 26 [17607132780462079254, 14418222959810884117, 9118419663126040482, 8063894490397353540, 5013016158301311332, 13509978957797860575, 14503791368121610828, 15320917412150410916, 3359480363488564843, 18026992852912881291, 4585464843770042743, 24]

noncomputable def directT21 : BT := BT.fork directT19 [6, directDict 194, directDict 258, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT20

noncomputable def directT22 : BT := BT.fork directT18 [6, directDict 194, directDict 253, directDict 424, directDict 512, directDict 639, directDict 664, directDict 731] directT21

noncomputable def directT23 : BT := BT.fork directT15 [6, directDict 194, directDict 253, directDict 332, directDict 484, directDict 593, directDict 664, directDict 731] directT22

noncomputable def directT24 : BT := BT.fork directT10 [6, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 754] directT23

noncomputable def directT25 : BT :=
  packedTree directDict directRaw 10 6 50 [7469682783190809878, 10086424357142045523, 10970105480252740761, 12219649304381167256, 8834231390334079335, 11984828148220654886, 12192322603710853534, 2203168823578633827, 4316897742415398516, 5304430720222482791, 17607343886708193815, 14913618932981609393, 3275310239751974818, 9469156616824284922, 18027176192197109751, 7462438966494779873, 17328336871579670226, 15161275686503576665, 11148795767770705747, 13825672232517752052, 9775882359213997350, 16913916591640365482, 12579496381453069121, 11876559383722378874, 9117357]

noncomputable def directT26 : BT :=
  packedTree directDict directRaw 10 5 25 [13013696456042118422, 2781147238533168085, 11995244600867616109, 6524443409749229381, 6327953523589027316, 2737369176975320272, 15300928502173133389, 4506777900043161506, 3416320561061373602, 16883138725000360201, 10609721506393467318, 1115630281842913658]

noncomputable def directT27 : BT :=
  packedTree directDict directRaw 10 5 26 [2852934930486621478, 15918620449062078896, 4220784682726483881, 10640092545173605752, 16883149192372530071, 10610040192966842858, 14995814493353179834, 11886535599737188004, 4421771413970200885, 6292206467871821117, 15319783009454084047, 2793109929338489813, 12711317216521418101, 7632170137167940937, 12]

noncomputable def directT28 : BT := BT.fork directT26 [6, directDict 194, directDict 332, directDict 460, directDict 490, directDict 542, directDict 664, directDict 731] directT27

noncomputable def directT29 : BT := BT.fork directT25 [6, directDict 194, directDict 332, directDict 424, directDict 490, directDict 593, directDict 664, directDict 731] directT28

noncomputable def directT30 : BT :=
  packedTree directDict directRaw 10 5 25 [13737333134662988086, 15471442473388514980, 15336123207981640358, 11152736400265320515, 12924955614037408724, 18385057155081607958, 14498517929091824278, 5545392659770349095, 4616004429426322162, 12943878154123492499, 17688211332449379535, 6651149072856593598, 11486337980417114557, 15619605203656474185, 413660861892]

noncomputable def directT31 : BT :=
  packedTree directDict directRaw 10 5 26 [7150573491521911846, 11494747966850615265, 3199383219086494488, 5580551139098151420, 18171012937524985611, 416251024319224018, 17343993251846197455, 10439276627528606807, 9085526259972308869, 12844820673993649291, 809391394650357744, 18815]

noncomputable def directT32 : BT := BT.fork directT30 [6, directDict 196, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT31

noncomputable def directT33 : BT :=
  packedTree directDict directRaw 10 5 25 [13301713535520013846, 4577225948596963927, 6334482992218444581, 17160536551558794314, 9632782604322494615, 12167111360564635103, 1610669134514887283, 13112328566696882558, 6893634313800642738, 3862598496642727691, 1381830504087922161, 1374393626112383611]

noncomputable def directT34 : BT :=
  packedTree directDict directRaw 10 5 26 [7543937141330247190, 11494759580442527713, 16499107003582845741, 13023716979591272258, 12905619270724758817, 10359068385629061104, 13833982068139723163, 11216149821254891673, 6468572234469217985, 4026612928725878264, 16460136156123481294, 51157924918360]

noncomputable def directT35 : BT := BT.fork directT33 [6, directDict 253, directDict 332, directDict 364, directDict 424, directDict 542, directDict 664, directDict 731] directT34

noncomputable def directT36 : BT := BT.fork directT32 [6, directDict 253, directDict 297, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT35

noncomputable def directT37 : BT := BT.fork directT29 [6, directDict 194, directDict 332, directDict 490, directDict 542, directDict 664, directDict 776, directDict 784] directT36

noncomputable def directT38 : BT :=
  packedTree directDict directRaw 10 5 25 [7570012059586952726, 9188925229883205601, 3243715529168325437, 14040091010660959740, 10159851680175596319, 17895686421631041046, 15109543115535463545, 9154489692906045378, 860386373496874639, 13412906908693553513, 19004950]

noncomputable def directT39 : BT :=
  packedTree directDict directRaw 10 5 26 [7701792788784643606, 18343406556601785314, 16444828996031936666, 1004642814457161407, 10443587271583445209, 4306802664772508359, 6195876852177220260, 16242737765778323546, 5620357811746820983, 15874415721596387083, 813024178921344556, 8157293398431539647, 3213511]

noncomputable def directT40 : BT := BT.fork directT38 [6, directDict 253, directDict 332, directDict 424, directDict 542, directDict 579, directDict 664, directDict 765] directT39

noncomputable def directT41 : BT :=
  packedTree directDict directRaw 10 5 25 [14487923003572219430, 4673695730961713573, 8578044138365283258, 1112728458190792336, 15874403396733215849, 1390576677551709763, 15275233263075234039, 2387380827062697412, 11173642487015594166, 13989365470674061240, 2145071821022075664, 12769212240727807525, 5567381506124691207, 6759357006109590764]

noncomputable def directT42 : BT :=
  packedTree directDict directRaw 10 5 26 [12182150356217952806, 14766262085534714279, 5577380133010106637, 5715507054941953260, 7701129637081873171, 2447186056125039829, 5660360857432962309, 12602690037541599022, 1009074928932585097, 7979555280606700137, 2253156730989484534, 15230196482154338275, 14637255307666145092, 14446014498731970868, 12729064872255817013]

noncomputable def directT43 : BT := BT.fork directT41 [6, directDict 253, directDict 332, directDict 456, directDict 542, directDict 685, directDict 717, directDict 731] directT42

noncomputable def directT44 : BT := BT.fork directT40 [6, directDict 253, directDict 332, directDict 424, directDict 576, directDict 664, directDict 685, directDict 731] directT43

noncomputable def directT45 : BT :=
  packedTree directDict directRaw 10 5 25 [11866951158859562022, 2375733610335373726, 9084684488738498473, 9572245220663880265, 3676825140868108927, 6675881701939711969, 5426769826484779085, 3301378050477658941, 12230199038318243667, 7294172544345555559, 1386349849374952938, 14939436055383797438, 15339256098001276804, 13411448816239370547, 289]

noncomputable def directT46 : BT :=
  packedTree directDict directRaw 10 5 26 [12647464671380862006, 16227552431207517918, 5557929157132040067, 5057357399035079416, 6657429218155740691, 17337287985471522514, 1193698738125806549, 16447010404418711707, 15565001260732979090, 8843410922024981968, 4603488093846844995, 1657887112468350400, 1440127161660736383, 2357432]

noncomputable def directT47 : BT := BT.fork directT45 [6, directDict 332, directDict 424, directDict 472, directDict 542, directDict 579, directDict 664, directDict 731] directT46

noncomputable def directT48 : BT :=
  packedTree directDict directRaw 10 4 12 [10391204262117292839, 1658098218719757761, 17469753283325068927, 13701924100195573866, 5316182932308164614, 15385360662959]

noncomputable def directT49 : BT :=
  packedTree directDict directRaw 10 4 13 [17914209902629814039, 2844727812671281178, 17397480096126076670, 9403451981300949119, 18315588275525697419, 771513367]

noncomputable def directT50 : BT := BT.fork directT48 [7, directDict 13, directDict 194, directDict 332, directDict 424, directDict 490, directDict 542, directDict 664, directDict 731] directT49

noncomputable def directT51 : BT :=
  packedTree directDict directRaw 10 4 13 [8169557994834296599, 2812004885810171122, 14411631993806916823, 872005415733507913, 463742931594891897, 8100841840356154663, 1214303714]

noncomputable def directT52 : BT :=
  packedTree directDict directRaw 10 4 13 [8105345424984899111, 13818664061545539569, 9660078431831788419, 14186620238657484988, 18315594318545076733, 1241275431]

noncomputable def directT53 : BT := BT.fork directT51 [7, directDict 27, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT52

noncomputable def directT54 : BT := BT.fork directT50 [7, directDict 24, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT53

noncomputable def directT55 : BT := BT.fork directT47 [7, directDict 10, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT54

noncomputable def directT56 : BT := BT.fork directT44 [6, directDict 284, directDict 332, directDict 424, directDict 542, directDict 579, directDict 664, directDict 731] directT55

noncomputable def directT57 : BT := BT.fork directT37 [6, directDict 253, directDict 332, directDict 424, directDict 491, directDict 542, directDict 664, directDict 731] directT56

noncomputable def directT58 : BT := BT.fork directT24 [6, directDict 194, directDict 332, directDict 387, directDict 424, directDict 610, directDict 664, directDict 731] directT57

noncomputable def directT59 : BT :=
  packedTree directDict directRaw 10 4 12 [8169577923483139863, 8775759340870129649, 15164183083689582853, 11378919462658752862, 9926705311053273076, 651944408721229179]

noncomputable def directT60 : BT :=
  packedTree directDict directRaw 10 4 13 [18184463263668436759, 16248971446934091869, 3383617426490068898, 16348647661749679870, 18315613047928505135, 1844730938]

noncomputable def directT61 : BT := BT.fork directT59 [7, directDict 44, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT60

noncomputable def directT62 : BT :=
  packedTree directDict directRaw 10 5 25 [14743732939567267607, 13818666535446823045, 9418584384048007, 602719043665504569, 1689262899802558197, 2413409953037337826, 16307518244572937350, 4578903665951408098, 6650407273950549778, 11525117561246625788, 3204635628336530658, 220]

noncomputable def directT63 : BT := BT.fork directT61 [7, directDict 61, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT62

noncomputable def directT64 : BT :=
  packedTree directDict directRaw 10 5 25 [16473140485246058263, 2289453205218611377, 12819669968031224715, 9157947545476198936, 13310384697360920111, 17268176460140610552, 7637592831809780358, 17397880318296194140, 8946154398955135863, 5036204966582978103, 4034969201239887327, 0]

noncomputable def directT65 : BT :=
  packedTree directDict directRaw 10 5 26 [8211180031230114855, 4595298003285422065, 3331959036575714190, 16352377840846272766, 2323729382797330431, 8722488399442771479, 6901142318169217009, 3333225674025438096, 4033176953209784830, 14251852002029465970, 153537450495]

noncomputable def directT66 : BT := BT.fork directT64 [7, directDict 113, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT65

noncomputable def directT67 : BT := BT.fork directT63 [7, directDict 88, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT66

noncomputable def directT68 : BT :=
  packedTree directDict directRaw 10 5 25 [10546288185410551335, 4837990884253353418, 14497055243015025822, 4550646903335993285, 13250278793018200139, 13591276698306057892, 6901143967437513005, 3312571008883299219, 9157947562119195537, 16230397585582337614, 5728323270116893928, 4969672131171253326, 61]

noncomputable def directT69 : BT :=
  packedTree directDict directRaw 10 5 26 [11714963497519740711, 16872804807513982430, 17398117812815395933, 10736517509120451879, 13584636027786067851, 10368101423676300280, 12477925439678957002, 14600569864727032990, 12968322412150925129, 3188420845815980658, 8865528265148169751, 12369017548785]

noncomputable def directT70 : BT := BT.fork directT68 [7, directDict 160, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT69

noncomputable def directT71 : BT :=
  packedTree directDict directRaw 10 5 25 [17914396819612270359, 2836084000935778667, 16042622219389524719, 13021591315842252681, 3350409705658770042, 18184619394324037399, 16598000429128268151, 3342092137302601636, 3456716793611863806, 14253136231648981363, 7745935404788587135, 0]

noncomputable def directT72 : BT :=
  packedTree directDict directRaw 10 5 26 [17049745273576849175, 2254559106347260337, 17399429393638389787, 18241683564106409695, 17289727420743275631, 10059985786436051686, 16644792352838727743, 15164622668718275676, 18381224448737756967, 6301230396025228915, 8574597756625861511, 15531566]

noncomputable def directT73 : BT := BT.fork directT71 [7, directDict 194, directDict 216, directDict 240, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT72

noncomputable def directT74 : BT := BT.fork directT70 [7, directDict 181, directDict 194, directDict 253, directDict 332, directDict 424, directDict 576, directDict 664, directDict 731] directT73

noncomputable def directT75 : BT := BT.fork directT67 [7, directDict 143, directDict 194, directDict 332, directDict 424, directDict 490, directDict 542, directDict 664, directDict 731] directT74

noncomputable def directT76 : BT :=
  packedTree directDict directRaw 10 5 25 [8615650993469291799, 1674212662755951602, 16266048513025931135, 9018368158480003721, 14546243908280349304, 18184678767958728222, 16708338623354288615, 3423050861265252322, 17868236047874062590, 14254033433164509555, 9655461703701995743, 0]

noncomputable def directT77 : BT :=
  packedTree directDict directRaw 10 5 26 [18184727146467327767, 16755626420515420721, 4578933490205151202, 6711487345717090119, 6913435099052262908, 10062941273770156777, 3458252796369259711, 17398764325671533661, 12033554241800038815, 9101384516383915915, 783672]

noncomputable def directT78 : BT := BT.fork directT76 [7, directDict 194, directDict 253, directDict 272, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT77

noncomputable def directT79 : BT :=
  packedTree directDict directRaw 10 5 25 [8757598975409946391, 6901154825114349553, 11141587888087468967, 12105611957792799037, 16896341002507222419, 10063328301888299759, 5106605495898559231, 15312206753671772573, 18381251111893426117, 13446055640161988263, 11578987858936]

noncomputable def directT80 : BT :=
  packedTree directDict directRaw 10 5 26 [18184797515213668119, 16908748812275202737, 4578942561176354786, 6730346169710352215, 8066357737530509308, 10065474548628710123, 8069938956530572799, 17399076586982472797, 12700087006783531991, 18315792234938646411, 389]

noncomputable def directT81 : BT := BT.fork directT79 [7, directDict 194, directDict 253, directDict 332, directDict 340, directDict 424, directDict 542, directDict 664, directDict 731] directT80

noncomputable def directT82 : BT := BT.fork directT78 [7, directDict 194, directDict 253, directDict 314, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT81

noncomputable def directT83 : BT :=
  packedTree directDict directRaw 10 5 25 [18184854689819688727, 17025842406076496675, 13802321744856920034, 5978875765426956132, 18316002462723075174, 8538816901331836311, 4595318344251140081, 3373054384412789683, 16498492206946819582, 13660772127071001085, 14362126748664]

noncomputable def directT84 : BT :=
  packedTree directDict directRaw 10 5 26 [18184882177611497239, 17086641002857937745, 13802325043391922146, 6750893843639375722, 13830966514695233020, 10068007823497749229, 13618373858512302207, 17399397644387744861, 13375626970753330719, 18315835115893309323, 464]

noncomputable def directT85 : BT := BT.fork directT83 [7, directDict 194, directDict 253, directDict 332, directDict 419, directDict 424, directDict 542, directDict 664, directDict 731] directT84

noncomputable def directT86 : BT :=
  packedTree directDict directRaw 10 5 25 [18184949247822921495, 17201482796845546431, 4578960840557711330, 6770034142609348472, 14407428521129141756, 10070118885915353839, 71546316820807679, 17471732315365571678, 18381305812600598659, 9521098474347441927, 24]

noncomputable def directT87 : BT :=
  packedTree directDict directRaw 10 5 26 [18185003123893993239, 17338842589506878513, 9190654280688820194, 6781856091975128966, 1725292606109006332, 10071807735795540721, 2665619788085562175, 17399868235378195550, 14366418918302740855, 18315895589034655627, 576]

noncomputable def directT88 : BT := BT.fork directT86 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 531, directDict 542, directDict 664, directDict 731] directT87

noncomputable def directT89 : BT := BT.fork directT85 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 470, directDict 542, directDict 664, directDict 731] directT88

noncomputable def directT90 : BT := BT.fork directT82 [7, directDict 194, directDict 253, directDict 332, directDict 392, directDict 424, directDict 542, directDict 664, directDict 731] directT89

noncomputable def directT91 : BT := BT.fork directT75 [7, directDict 194, directDict 238, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT90

noncomputable def directT92 : BT :=
  packedTree directDict directRaw 10 5 25 [18185061398012231447, 17453684383494487191, 13802347583380955106, 6796774266227333011, 16713273248329802748, 10073707691978515186, 7349363531547384127, 17400132118178692190, 14924865289008116711, 350740310638475]

noncomputable def directT93 : BT :=
  packedTree directDict directRaw 10 5 25 [18185133965781565207, 17582036976632642841, 4578984617497362402, 6815351615193552804, 13254509748121577468, 10075642832491635444, 11384588917930436351, 17400360816603561054, 15357210865852151127, 376029078830987]

noncomputable def directT94 : BT := BT.fork directT92 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 639, directDict 664, directDict 731] directT93

noncomputable def directT95 : BT :=
  packedTree directDict directRaw 10 5 25 [18185175747224698647, 17685619771283389803, 13802361877032550370, 6826047664644102061, 17866196436563883004, 10076979838668759797, 14122777575123562687, 17400532340422343774, 15663455650177021559, 396919800381323]

noncomputable def directT96 : BT :=
  packedTree directDict directRaw 10 5 26 [18185212031109431063, 17771188166619348397, 18414052430945542114, 9158067709512980405, 13672361528114687853, 10368121352325134328, 1709256297261549038, 15419303596179550847, 16354698839146363069, 13654786384563924719]

noncomputable def directT97 : BT := BT.fork directT95 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 723, directDict 731] directT96

noncomputable def directT98 : BT := BT.fork directT94 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 685, directDict 731] directT97

noncomputable def directT99 : BT :=
  packedTree directDict directRaw 10 5 25 [18185258210599206679, 17852252962327936507, 18414058203381743586, 6847439763494868927, 5184061157198924284, 10079689035399291640, 1224468403395740543, 17400866591967149151, 16348002813401561287, 436502220160907]

noncomputable def directT100 : BT :=
  packedTree directDict directRaw 10 4 13 [3150823459567779623, 1713337684545488368, 18085434655039779903, 16498994347135858877, 13700376948222832679, 27822608938083064]

noncomputable def directT101 : BT :=
  packedTree directDict directRaw 10 4 13 [8870675911748804391, 2860747680982091249, 17107828053614877919, 6850134426242340805, 2229977477721915836, 13573586032839085426, 1187]

noncomputable def directT102 : BT := BT.fork directT100 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 685, directDict 717, directDict 731] directT101

noncomputable def directT103 : BT := BT.fork directT99 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731, directDict 795] directT102

noncomputable def directT104 : BT :=
  packedTree directDict directRaw 10 4 12 [8953837611716245271, 8919913621739486961, 17400856181505747789, 13375064024809665534, 2005751783673183123, 508486384]

noncomputable def directT105 : BT :=
  packedTree directDict directRaw 10 4 13 [15568866111091930919, 16928555478716107244, 16694530388851260213, 687632713318014409, 6628608022016406140, 8647368639760366359, 1053599666]

noncomputable def directT106 : BT := BT.fork directT104 [7, directDict 194, directDict 253, directDict 332, directDict 490, directDict 542, directDict 664, directDict 717, directDict 731] directT105

noncomputable def directT107 : BT :=
  packedTree directDict directRaw 10 4 13 [8937960766895553303, 9136078988592023473, 12860475244888929728, 18097511961570570375, 6895707672540972341, 17608487730203058259, 591]

noncomputable def directT108 : BT :=
  packedTree directDict directRaw 10 4 13 [11878218985392504103, 3457162231819487710, 9120841794267020005, 11740693402966917967, 18036623116780296063, 10645748209616922950, 853171059188414]

noncomputable def directT109 : BT := BT.fork directT107 [7, directDict 194, directDict 303, directDict 332, directDict 424, directDict 542, directDict 664, directDict 697, directDict 731] directT108

noncomputable def directT110 : BT := BT.fork directT106 [7, directDict 194, directDict 253, directDict 424, directDict 502, directDict 542, directDict 664, directDict 731] directT109

noncomputable def directT111 : BT := BT.fork directT103 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 610, directDict 664, directDict 731] directT110

noncomputable def directT112 : BT := BT.fork directT98 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731, directDict 759] directT111

noncomputable def directT113 : BT :=
  packedTree directDict directRaw 10 5 25 [8611339859923598615, 15016477336793818962, 11047229786544272541, 7775812016798508922, 7655718826457554310, 16115268507472797162, 16806260512280509084, 4506902694616643499, 9216963898060384118, 18036627599652413095, 10647370813901613546, 17326427438025046718, 4392554620457496484, 4]

noncomputable def directT114 : BT :=
  packedTree directDict directRaw 10 5 26 [15540771390443846951, 16931932912148761066, 13732542130907412909, 11886340640237060218, 4441382100425531055, 6682602193186958313, 17246483625154378319, 3239633116467212196, 13645706693373061438, 6328256464850407291, 17626825585920827471, 1706412564125602773, 5942831833745925629, 145094554769010519]

noncomputable def directT115 : BT := BT.fork directT113 [7, directDict 194, directDict 332, directDict 424, directDict 490, directDict 542, directDict 594, directDict 664, directDict 731] directT114

noncomputable def directT116 : BT :=
  packedTree directDict directRaw 10 5 25 [8400597574323731991, 4843127802872408034, 14843799467405464734, 10660368341123606416, 18180787183735661619, 849042156918451440, 17382916541731260479, 5726087230685197539, 14188977523010646012, 4235244565233881855, 2425117523322392561, 7624561689072893007, 10230100565543556040, 2930]

noncomputable def directT117 : BT :=
  packedTree directDict directRaw 10 5 26 [16558593692958457383, 2835296391056557550, 16318133477243790974, 11404060657173506967, 7969488722902855160, 3914737743376514599, 11167888182133885412, 18378017648922490621, 9219216461992437615, 8232320322159109174, 4039712628794744387, 14482537508046342628, 4545196834588621753, 143748]

noncomputable def directT118 : BT := BT.fork directT116 [7, directDict 253, directDict 332, directDict 332, directDict 424, directDict 542, directDict 579, directDict 664, directDict 731] directT117

noncomputable def directT119 : BT := BT.fork directT115 [7, directDict 194, directDict 332, directDict 490, directDict 542, directDict 664, directDict 731, directDict 776] directT118

noncomputable def directT120 : BT :=
  packedTree directDict directRaw 10 5 25 [4101637129529064999, 4865645801558214116, 16280447721028057246, 1022313057088313232, 10448091420204982905, 13335142263680425539, 4898877548433213926, 18380266579026934538, 14191973307789510544, 4427920234105824319, 7766597787727761393, 12835226482452462671, 9797685286467998681, 4]

noncomputable def directT121 : BT :=
  packedTree directDict directRaw 10 4 13 [9876377757194255911, 4898877887735630320, 18380281147556002746, 16363974965577322896, 15875057056395935959, 10108451786348670531, 30049568383]

noncomputable def directT122 : BT :=
  packedTree directDict directRaw 10 3 6 [8962211629196476184, 200394243443310643, 274147]

noncomputable def directT123 : BT :=
  packedTree directDict directRaw 10 3 7 [17032735828725497624, 324243237699633329, 20752309424067]

noncomputable def directT124 : BT := BT.fork directT122 [8, directDict 88, directDict 194, directDict 253, directDict 424, directDict 542, directDict 664, directDict 731] directT123

noncomputable def directT125 : BT := BT.fork directT121 [8, directDict 25, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 731] directT124

noncomputable def directT126 : BT := BT.fork directT120 [7, directDict 253, directDict 332, directDict 424, directDict 542, directDict 579, directDict 664, directDict 731, directDict 750] directT125

noncomputable def directT127 : BT :=
  packedTree directDict directRaw 10 3 6 [18185716706961981208, 488624628059128125, 798691]

noncomputable def directT128 : BT :=
  packedTree directDict directRaw 10 3 6 [18185787075708092184, 684531216211820991, 1040355]

noncomputable def directT129 : BT := BT.fork directT127 [8, directDict 194, directDict 223, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT128

noncomputable def directT130 : BT :=
  packedTree directDict directRaw 10 3 6 [18185879434687643416, 835401809298768487, 1363939]

noncomputable def directT131 : BT :=
  packedTree directDict directRaw 10 3 7 [18185980589760315160, 1029056599516824341, 67481554816995]

noncomputable def directT132 : BT := BT.fork directT130 [8, directDict 194, directDict 253, directDict 332, directDict 394, directDict 424, directDict 542, directDict 664, directDict 731] directT131

noncomputable def directT133 : BT := BT.fork directT129 [8, directDict 194, directDict 253, directDict 307, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT132

noncomputable def directT134 : BT :=
  packedTree directDict directRaw 10 3 6 [18186116929206320920, 1339804982261105671, 2375651]

noncomputable def directT135 : BT :=
  packedTree directDict directRaw 10 3 7 [18186240074512629528, 1571740371190858967, 97168369836003]

noncomputable def directT136 : BT := BT.fork directT134 [8, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 619, directDict 664, directDict 731] directT135

noncomputable def directT137 : BT :=
  packedTree directDict directRaw 10 3 6 [18186334632514813720, 17925997759106139547, 3003]

noncomputable def directT138 : BT :=
  packedTree directDict directRaw 10 3 7 [18186389608098135832, 1306010409512781317, 136404971427]

noncomputable def directT139 : BT := BT.fork directT137 [8, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731, directDict 770] directT138

noncomputable def directT140 : BT := BT.fork directT136 [8, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 717, directDict 731] directT139

noncomputable def directT141 : BT := BT.fork directT133 [8, directDict 194, directDict 253, directDict 332, directDict 424, directDict 515, directDict 542, directDict 664, directDict 731] directT140

noncomputable def directT142 : BT := BT.fork directT126 [8, directDict 158, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT141

noncomputable def directT143 : BT := BT.fork directT119 [7, directDict 253, directDict 332, directDict 424, directDict 536, directDict 542, directDict 571, directDict 664, directDict 731] directT142

noncomputable def directT144 : BT := BT.fork directT112 [7, directDict 194, directDict 332, directDict 394, directDict 424, directDict 542, directDict 664, directDict 697, directDict 731] directT143

noncomputable def directT145 : BT := BT.fork directT91 [7, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 582, directDict 664, directDict 731] directT144

noncomputable def directT146 : BT := BT.fork directT58 [7, directDict 41, directDict 194, directDict 253, directDict 332, directDict 424, directDict 542, directDict 664, directDict 731] directT145

noncomputable def directTree : BT := directT146

noncomputable def directEntry (x : List ℕ) : Bool :=
  stepOK directMask directTarget directDist directNeg [] directTree x []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT0OK : nodesOK directEntry directT0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT1OK : nodesOK directEntry directT1 = true := by
  decide +kernel

theorem directT2OK : nodesOK directEntry directT2 = true := nodesFork directT0OK directT1OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT3OK : nodesOK directEntry directT3 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT4OK : nodesOK directEntry directT4 = true := by
  decide +kernel

theorem directT5OK : nodesOK directEntry directT5 = true := nodesFork directT3OK directT4OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT6OK : nodesOK directEntry directT6 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT7OK : nodesOK directEntry directT7 = true := by
  decide +kernel

theorem directT8OK : nodesOK directEntry directT8 = true := nodesFork directT6OK directT7OK

theorem directT9OK : nodesOK directEntry directT9 = true := nodesFork directT5OK directT8OK

theorem directT10OK : nodesOK directEntry directT10 = true := nodesFork directT2OK directT9OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT11OK : nodesOK directEntry directT11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT12OK : nodesOK directEntry directT12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT13OK : nodesOK directEntry directT13 = true := by
  decide +kernel

theorem directT14OK : nodesOK directEntry directT14 = true := nodesFork directT12OK directT13OK

theorem directT15OK : nodesOK directEntry directT15 = true := nodesFork directT11OK directT14OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT16OK : nodesOK directEntry directT16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT17OK : nodesOK directEntry directT17 = true := by
  decide +kernel

theorem directT18OK : nodesOK directEntry directT18 = true := nodesFork directT16OK directT17OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT19OK : nodesOK directEntry directT19 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT20OK : nodesOK directEntry directT20 = true := by
  decide +kernel

theorem directT21OK : nodesOK directEntry directT21 = true := nodesFork directT19OK directT20OK

theorem directT22OK : nodesOK directEntry directT22 = true := nodesFork directT18OK directT21OK

theorem directT23OK : nodesOK directEntry directT23 = true := nodesFork directT15OK directT22OK

theorem directT24OK : nodesOK directEntry directT24 = true := nodesFork directT10OK directT23OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT25OK : nodesOK directEntry directT25 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT26OK : nodesOK directEntry directT26 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT27OK : nodesOK directEntry directT27 = true := by
  decide +kernel

theorem directT28OK : nodesOK directEntry directT28 = true := nodesFork directT26OK directT27OK

theorem directT29OK : nodesOK directEntry directT29 = true := nodesFork directT25OK directT28OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT30OK : nodesOK directEntry directT30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT31OK : nodesOK directEntry directT31 = true := by
  decide +kernel

theorem directT32OK : nodesOK directEntry directT32 = true := nodesFork directT30OK directT31OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT33OK : nodesOK directEntry directT33 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT34OK : nodesOK directEntry directT34 = true := by
  decide +kernel

theorem directT35OK : nodesOK directEntry directT35 = true := nodesFork directT33OK directT34OK

theorem directT36OK : nodesOK directEntry directT36 = true := nodesFork directT32OK directT35OK

theorem directT37OK : nodesOK directEntry directT37 = true := nodesFork directT29OK directT36OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT38OK : nodesOK directEntry directT38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT39OK : nodesOK directEntry directT39 = true := by
  decide +kernel

theorem directT40OK : nodesOK directEntry directT40 = true := nodesFork directT38OK directT39OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT41OK : nodesOK directEntry directT41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT42OK : nodesOK directEntry directT42 = true := by
  decide +kernel

theorem directT43OK : nodesOK directEntry directT43 = true := nodesFork directT41OK directT42OK

theorem directT44OK : nodesOK directEntry directT44 = true := nodesFork directT40OK directT43OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT45OK : nodesOK directEntry directT45 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT46OK : nodesOK directEntry directT46 = true := by
  decide +kernel

theorem directT47OK : nodesOK directEntry directT47 = true := nodesFork directT45OK directT46OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT48OK : nodesOK directEntry directT48 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT49OK : nodesOK directEntry directT49 = true := by
  decide +kernel

theorem directT50OK : nodesOK directEntry directT50 = true := nodesFork directT48OK directT49OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT51OK : nodesOK directEntry directT51 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT52OK : nodesOK directEntry directT52 = true := by
  decide +kernel

theorem directT53OK : nodesOK directEntry directT53 = true := nodesFork directT51OK directT52OK

theorem directT54OK : nodesOK directEntry directT54 = true := nodesFork directT50OK directT53OK

theorem directT55OK : nodesOK directEntry directT55 = true := nodesFork directT47OK directT54OK

theorem directT56OK : nodesOK directEntry directT56 = true := nodesFork directT44OK directT55OK

theorem directT57OK : nodesOK directEntry directT57 = true := nodesFork directT37OK directT56OK

theorem directT58OK : nodesOK directEntry directT58 = true := nodesFork directT24OK directT57OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT59OK : nodesOK directEntry directT59 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT60OK : nodesOK directEntry directT60 = true := by
  decide +kernel

theorem directT61OK : nodesOK directEntry directT61 = true := nodesFork directT59OK directT60OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT62OK : nodesOK directEntry directT62 = true := by
  decide +kernel

theorem directT63OK : nodesOK directEntry directT63 = true := nodesFork directT61OK directT62OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT64OK : nodesOK directEntry directT64 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT65OK : nodesOK directEntry directT65 = true := by
  decide +kernel

theorem directT66OK : nodesOK directEntry directT66 = true := nodesFork directT64OK directT65OK

theorem directT67OK : nodesOK directEntry directT67 = true := nodesFork directT63OK directT66OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT68OK : nodesOK directEntry directT68 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT69OK : nodesOK directEntry directT69 = true := by
  decide +kernel

theorem directT70OK : nodesOK directEntry directT70 = true := nodesFork directT68OK directT69OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT71OK : nodesOK directEntry directT71 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT72OK : nodesOK directEntry directT72 = true := by
  decide +kernel

theorem directT73OK : nodesOK directEntry directT73 = true := nodesFork directT71OK directT72OK

theorem directT74OK : nodesOK directEntry directT74 = true := nodesFork directT70OK directT73OK

theorem directT75OK : nodesOK directEntry directT75 = true := nodesFork directT67OK directT74OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT76OK : nodesOK directEntry directT76 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT77OK : nodesOK directEntry directT77 = true := by
  decide +kernel

theorem directT78OK : nodesOK directEntry directT78 = true := nodesFork directT76OK directT77OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT79OK : nodesOK directEntry directT79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT80OK : nodesOK directEntry directT80 = true := by
  decide +kernel

theorem directT81OK : nodesOK directEntry directT81 = true := nodesFork directT79OK directT80OK

theorem directT82OK : nodesOK directEntry directT82 = true := nodesFork directT78OK directT81OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT83OK : nodesOK directEntry directT83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT84OK : nodesOK directEntry directT84 = true := by
  decide +kernel

theorem directT85OK : nodesOK directEntry directT85 = true := nodesFork directT83OK directT84OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT86OK : nodesOK directEntry directT86 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT87OK : nodesOK directEntry directT87 = true := by
  decide +kernel

theorem directT88OK : nodesOK directEntry directT88 = true := nodesFork directT86OK directT87OK

theorem directT89OK : nodesOK directEntry directT89 = true := nodesFork directT85OK directT88OK

theorem directT90OK : nodesOK directEntry directT90 = true := nodesFork directT82OK directT89OK

theorem directT91OK : nodesOK directEntry directT91 = true := nodesFork directT75OK directT90OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT92OK : nodesOK directEntry directT92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT93OK : nodesOK directEntry directT93 = true := by
  decide +kernel

theorem directT94OK : nodesOK directEntry directT94 = true := nodesFork directT92OK directT93OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT95OK : nodesOK directEntry directT95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT96OK : nodesOK directEntry directT96 = true := by
  decide +kernel

theorem directT97OK : nodesOK directEntry directT97 = true := nodesFork directT95OK directT96OK

theorem directT98OK : nodesOK directEntry directT98 = true := nodesFork directT94OK directT97OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT99OK : nodesOK directEntry directT99 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT100OK : nodesOK directEntry directT100 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT101OK : nodesOK directEntry directT101 = true := by
  decide +kernel

theorem directT102OK : nodesOK directEntry directT102 = true := nodesFork directT100OK directT101OK

theorem directT103OK : nodesOK directEntry directT103 = true := nodesFork directT99OK directT102OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT104OK : nodesOK directEntry directT104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT105OK : nodesOK directEntry directT105 = true := by
  decide +kernel

theorem directT106OK : nodesOK directEntry directT106 = true := nodesFork directT104OK directT105OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT107OK : nodesOK directEntry directT107 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT108OK : nodesOK directEntry directT108 = true := by
  decide +kernel

theorem directT109OK : nodesOK directEntry directT109 = true := nodesFork directT107OK directT108OK

theorem directT110OK : nodesOK directEntry directT110 = true := nodesFork directT106OK directT109OK

theorem directT111OK : nodesOK directEntry directT111 = true := nodesFork directT103OK directT110OK

theorem directT112OK : nodesOK directEntry directT112 = true := nodesFork directT98OK directT111OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT113OK : nodesOK directEntry directT113 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT114OK : nodesOK directEntry directT114 = true := by
  decide +kernel

theorem directT115OK : nodesOK directEntry directT115 = true := nodesFork directT113OK directT114OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT116OK : nodesOK directEntry directT116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT117OK : nodesOK directEntry directT117 = true := by
  decide +kernel

theorem directT118OK : nodesOK directEntry directT118 = true := nodesFork directT116OK directT117OK

theorem directT119OK : nodesOK directEntry directT119 = true := nodesFork directT115OK directT118OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT120OK : nodesOK directEntry directT120 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT121OK : nodesOK directEntry directT121 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT122OK : nodesOK directEntry directT122 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT123OK : nodesOK directEntry directT123 = true := by
  decide +kernel

theorem directT124OK : nodesOK directEntry directT124 = true := nodesFork directT122OK directT123OK

theorem directT125OK : nodesOK directEntry directT125 = true := nodesFork directT121OK directT124OK

theorem directT126OK : nodesOK directEntry directT126 = true := nodesFork directT120OK directT125OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT127OK : nodesOK directEntry directT127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT128OK : nodesOK directEntry directT128 = true := by
  decide +kernel

theorem directT129OK : nodesOK directEntry directT129 = true := nodesFork directT127OK directT128OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT130OK : nodesOK directEntry directT130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT131OK : nodesOK directEntry directT131 = true := by
  decide +kernel

theorem directT132OK : nodesOK directEntry directT132 = true := nodesFork directT130OK directT131OK

theorem directT133OK : nodesOK directEntry directT133 = true := nodesFork directT129OK directT132OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT134OK : nodesOK directEntry directT134 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT135OK : nodesOK directEntry directT135 = true := by
  decide +kernel

theorem directT136OK : nodesOK directEntry directT136 = true := nodesFork directT134OK directT135OK

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT137OK : nodesOK directEntry directT137 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directT138OK : nodesOK directEntry directT138 = true := by
  decide +kernel

theorem directT139OK : nodesOK directEntry directT139 = true := nodesFork directT137OK directT138OK

theorem directT140OK : nodesOK directEntry directT140 = true := nodesFork directT136OK directT139OK

theorem directT141OK : nodesOK directEntry directT141 = true := nodesFork directT133OK directT140OK

theorem directT142OK : nodesOK directEntry directT142 = true := nodesFork directT126OK directT141OK

theorem directT143OK : nodesOK directEntry directT143 = true := nodesFork directT119OK directT142OK

theorem directT144OK : nodesOK directEntry directT144 = true := nodesFork directT112OK directT143OK

theorem directT145OK : nodesOK directEntry directT145 = true := nodesFork directT91OK directT144OK

theorem directT146OK : nodesOK directEntry directT146 = true := nodesFork directT58OK directT145OK

theorem directTreeOK : nodesOK directEntry directTree = true := directT146OK

theorem directClosed : ∀ x, directTree.mem x = true → directEntry x = true := by
  intro x hx
  exact nodesGood directTree directTreeOK hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ s, HasCircuitSize 7 target s → 10 ≤ s :=
  lb_cert target directRows directMask directTarget directInputs directDist directNeg [] directTree 9 10 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨pt 7 7, pt 7 0, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
    (fun x hx => ⟨[], directClosed x hx⟩) (by decide +kernel)

end PEqualNP.Outside.V_meta_108616__k10

open PEqualNP.Outside.V_meta_108616__k10 in
theorem PEqualNP.Outside.V_meta_108616__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (18446744069411241932 * 18446744073709551616 + 18446727516606472320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (18446744069411241932 * 18446744073709551616 + 18446727516606472320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨upper, lower⟩
