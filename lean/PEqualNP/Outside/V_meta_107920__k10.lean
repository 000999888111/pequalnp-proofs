import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_107920__k10_aux.Lower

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

def L_ : List ℕ := [4,9,12,16,18,28,31,32,33,39,40,41,42,44,48,49,51,65,68,70,72,73,74,76,80,81,88,99,101,103,104,106]

def M_ : ℕ := 4294967295

def Y_ : ℕ := 2812934144

def XS_ : List ℕ := [975407938,2823361104,814490213,3304078438,117555320,4160880512,4294836224]

def PD_ : List (ℕ × ℕ) := [(1,1954350080),(3,324847360),(20,634),(11,1903935),(6,20406240),(4,231958400),(2,239306240),(7,15117296),(9,8006908),(5,43300800),(21,1341),(10,4734),(8,938488),(19,3317),(18,4586),(15,46931),(12,230047),(17,11220),(13,312655),(23,335)]

def PM_ : List (ℕ × ℕ) := [(9,2812934144),(22,2812934144),(28,2812934144),(6,2812934144),(27,2812934144),(30,2812934144),(4,2812934144),(18,2812934144),(10,2812934144)]

def G_ : List (List ℕ) := []

namespace StateData
abbrev a : ℕ := 4294836224
abbrev b : ℕ := 4160880512
abbrev c : ℕ := 2823361104
abbrev d : ℕ := 3304078438
abbrev e : ℕ := 117555320
abbrev f : ℕ := 814490213
abbrev g : ℕ := 975407938
abbrev h : ℕ := 3354524798
abbrev i : ℕ := 932045437
abbrev j : ℕ := 1059310458
abbrev k : ℕ := 2940850808
abbrev l : ℕ := 984591207
abbrev m : ℕ := 119654522
abbrev n : ℕ := 2099266
abbrev o : ℕ := 816589415
abbrev q : ℕ := 3221355520
abbrev r : ℕ := 1068493695
abbrev s : ℕ := 2825460306
abbrev t : ℕ := 3480477082
abbrev u : ℕ := 3127614290
abbrev v : ℕ := 934144639
abbrev w : ℕ := 537395776
abbrev x : ℕ := 1471606191
abbrev y : ℕ := 3975757430
abbrev z : ℕ := 4177411975
abbrev w0 : ℕ := 131071
abbrev w1 : ℕ := 134086783
abbrev w2 : ℕ := 990888857
abbrev w3 : ℕ := 4294967168
abbrev w4 : ℕ := 814481408
abbrev w5 : ℕ := 35752002
abbrev w6 : ℕ := 3319559357
abbrev w7 : ℕ := 128051326
abbrev w8 : ℕ := 2151682112
abbrev w9 : ℕ := 850242151
abbrev w10 : ℕ := 4110171751
abbrev w11 : ℕ := 2689077824
abbrev w12 : ℕ := 117555200
abbrev w13 : ℕ := 545792612
abbrev w14 : ℕ := 2823290880
abbrev w15 : ℕ := 10496102
abbrev w16 : ℕ := 4294950912
abbrev w17 : ℕ := 3221240832
abbrev w18 : ℕ := 2818642432
abbrev w19 : ℕ := 4278321024
abbrev w20 : ℕ := 114688
abbrev w21 : ℕ := 117440512
abbrev w22 : ℕ := 3100455541
abbrev w23 : ℕ := 3304078336
abbrev w24 : ℕ := 3304193126
abbrev w25 : ℕ := 4294851584
abbrev w26 : ℕ := 4170055552
abbrev w27 : ℕ := 931930725
abbrev w28 : ℕ := 125952124
abbrev w29 : ℕ := 3304062976
abbrev w30 : ℕ := 2942950010
abbrev w31 : ℕ := 4196663168
abbrev w32 : ℕ := 2823295488
abbrev w33 : ℕ := 2823361024
abbrev w34 : ℕ := 3236969478
abbrev w35 : ℕ := 3354410086
abbrev w36 : ℕ := 2823410256
abbrev w37 : ℕ := 2831757940
abbrev w38 : ℕ := 2940801616
abbrev w39 : ℕ := 814490112
abbrev w40 : ℕ := 8396900
abbrev w41 : ℕ := 4294851686
abbrev w42 : ℕ := 2823295040
abbrev w43 : ℕ := 814490117
abbrev w44 : ℕ := 814604901
abbrev w45 : ℕ := 67108960
abbrev w46 : ℕ := 975306752
abbrev w47 : ℕ := 117555224
abbrev w48 : ℕ := 2819166784
abbrev w49 : ℕ := 3304143990
abbrev w50 : ℕ := 3337731174
abbrev w51 : ℕ := 2856948304
abbrev w52 : ℕ := 2890470000
abbrev w53 : ℕ := 814489700
abbrev w54 : ℕ := 881599077
abbrev w55 : ℕ := 65616
abbrev w56 : ℕ := 33652800
abbrev w57 : ℕ := 805315072
abbrev w58 : ℕ := 4196663234
abbrev w59 : ℕ := 4278321144
abbrev w60 : ℕ := 3122895682
abbrev w61 : ℕ := 2823361136
abbrev w62 : ℕ := 814555765
abbrev w63 : ℕ := 1059294018
abbrev w64 : ℕ := 4170055653
abbrev w65 : ℕ := 4243718118
abbrev w66 : ℕ := 4294951032
abbrev w67 : ℕ := 69208162
abbrev w68 : ℕ := 848142949
abbrev w69 : ℕ := 975407872
abbrev w70 : ℕ := 805306944
abbrev w71 : ℕ := 939625216
abbrev w72 : ℕ := 4165599184
abbrev w73 : ℕ := 2859047506
abbrev w74 : ℕ := 883698279
abbrev w75 : ℕ := 170100994
abbrev w76 : ℕ := 673253954
abbrev w77 : ℕ := 941755138
abbrev w78 : ℕ := 975424322
abbrev w79 : ℕ := 983804774
abbrev w80 : ℕ := 671154752
abbrev w81 : ℕ := 4160749568
abbrev w82 : ℕ := 4277387110
abbrev w83 : ℕ := 4294845029
abbrev w84 : ℕ := 4294906448
abbrev w85 : ℕ := 4294937410
abbrev w86 : ℕ := 1042516834
abbrev w87 : ℕ := 304253186
abbrev w88 : ℕ := 807406146
abbrev w89 : ℕ := 1068367872
abbrev w90 : ℕ := 975308866
abbrev w91 : ℕ := 975407954
abbrev w92 : ℕ := 4026138238
abbrev w93 : ℕ := 2689143376
abbrev w94 : ℕ := 4160487424
abbrev w95 : ℕ := 850307943
abbrev w96 : ℕ := 975407970
abbrev w97 : ℕ := 975416130
abbrev w98 : ℕ := 984582978
abbrev w99 : ℕ := 992988123
abbrev w100 : ℕ := 4160618111
abbrev w101 : ℕ := 4294966272
abbrev w102 : ℕ := 941722434
abbrev w103 : ℕ := 975932226
abbrev w104 : ℕ := 3211516794
abbrev w105 : ℕ := 3354394624
abbrev w106 : ℕ := 932036728
abbrev w107 : ℕ := 940442497
abbrev w108 : ℕ := 934019072
abbrev w109 : ℕ := 2162178150
abbrev w110 : ℕ := 2833857142
abbrev w111 : ℕ := 2892569202
abbrev w112 : ℕ := 537461328
abbrev w113 : ℕ := 3354524774
abbrev w114 : ℕ := 931921920
abbrev w115 : ℕ := 1354116487
abbrev w116 : ℕ := 3235656837
abbrev w117 : ℕ := 3362921858

def t0 : BT := (.nd (.nd (.nd (.nd .lf [3,w,2275539070,b,a] .lf) [4,e,w,2157983846,b,a] (.nd .lf [4,w7,w,w8,b,a] .lf)) [4,w7,f,c,q,a] (.nd (.nd .lf [4,w7,i,c,q,a] .lf) [4,w7,w108,c,d,b] .lf)) [4,f,2275539070,c,b,a] (.nd (.nd (.nd .lf [4,w108,v,c,h,b] .lf) [4,v,c,q,h,a] .lf) [4,v,c,h,b,a] (.nd (.nd .lf [4,v,s,h,b,a] .lf) [4,v,w73,h,b,a] .lf)))

def t1 : BT := (.nd (.nd (.nd (.nd .lf [4,v,w30,h,b,a] .lf) [4,934210415,c,h,b,a] (.nd .lf [4,934275967,c,h,b,a] .lf)) [4,r,w11,h,b,a] (.nd (.nd .lf [4,r,w93,h,b,a] .lf) [4,r,c,h,w94,b] .lf)) [5,n,i,c,q,h,a] (.nd (.nd (.nd .lf [5,n,i,c,h,b,a] .lf) [5,n,i,s,h,b,a] .lf) [5,n,i,k,h,b,a] (.nd (.nd .lf [5,n,v,c,h,b,a] .lf) [5,w15,e,w,w8,b,a] .lf)))

def t2 : BT := .nd t0 [4,v,k,h,b,a] t1

def t3 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w15,i,c,h,b,a] .lf) [5,w5,i,c,q,h,a] (.nd .lf [5,w5,i,c,h,b,a] .lf)) [5,w5,i,w73,h,b,a] (.nd (.nd .lf [5,w5,i,k,h,b,a] .lf) [5,w5,v,c,h,b,a] .lf)) [5,44148838,e,f,c,q,a] (.nd (.nd (.nd .lf [5,44148838,i,c,h,b,a] .lf) [5,w67,i,c,h,b,a] .lf) [5,77604966,i,c,h,b,a] (.nd (.nd .lf [5,w12,o,c,d,b,a] .lf) [5,w47,o,c,d,b,a] .lf))) [5,117555256,o,c,d,b,a] (.nd (.nd (.nd (.nd .lf [5,e,w,l,w109,b,a] .lf) [5,e,w,3132078951,d,b,a] .lf) [5,e,w13,w60,d,b,a] (.nd (.nd .lf [5,e,547891814,c,d,b,a] .lf) [5,e,f,2157983846,c,b,a] .lf)) [5,e,f,2821265986,d,b,a] (.nd (.nd (.nd .lf [5,e,f,w14,w60,d,w3] .lf) [5,e,f,s,d,4162977664,a] .lf) [5,e,f,s,d,w31,a] (.nd (.nd .lf [5,e,816587365,s,d,b,a] .lf) [5,e,816588902,c,d,b,a] .lf))))

def t4 : BT := .nd t2 [5,w15,e,f,c,q,a] t3

def t5 : BT := (.nd (.nd (.nd (.nd .lf [5,e,816589319,c,d,b,a] .lf) [5,e,816589378,c,d,b,a] (.nd .lf [5,e,816589383,c,d,b,a] .lf)) [5,e,816589413,c,w23,b,a] (.nd (.nd .lf [5,e,816589413,c,d,b,a] .lf) [5,e,o,w108,c,d,b] .lf)) [5,e,o,w109,c,b,a] (.nd (.nd (.nd .lf [5,e,o,w11,d,b,a] .lf) [5,e,o,w48,d,b,a] .lf) [5,e,o,w42,d,b,a] (.nd (.nd .lf [5,e,o,w32,d,b,a] .lf) [5,e,o,w33,d,b,a] .lf)))

def t6 : BT := (.nd (.nd (.nd (.nd .lf [5,e,o,c,q,d,a] .lf) [5,e,o,c,q,h,a] (.nd .lf [5,e,o,c,3231726694,b,a] .lf)) [5,e,o,c,w34,b,a] (.nd (.nd .lf [5,e,o,c,w23,b,a] .lf) [5,e,o,c,d,b,a] .lf)) [5,e,o,c,d,b,4294838272] (.nd (.nd (.nd .lf [5,e,o,c,d,b,w25] .lf) [5,e,o,c,d,b,w16] .lf) [5,e,o,c,d,4162977664,a] (.nd (.nd .lf [5,e,o,c,d,w26,a] .lf) [5,e,o,c,d,4172152704,a] .lf)))

def t7 : BT := .nd t5 [5,e,o,2823361040,d,b,a] t6

def t8 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,e,o,c,d,w19,a] .lf) [5,e,o,c,w49,b,a] (.nd .lf [5,e,o,c,w24,b,a] .lf)) [5,e,o,c,w50,b,a] (.nd (.nd .lf [5,e,o,c,w35,b,a] .lf) [5,e,o,c,h,b,a] .lf)) [5,e,o,w61,d,b,a] (.nd (.nd (.nd .lf [5,e,o,2823363152,d,b,a] .lf) [5,e,o,w36,d,b,a] .lf) [5,e,o,2825458256,d,b,a] (.nd (.nd .lf [5,e,o,s,d,b,a] .lf) [5,e,o,s,h,b,a] .lf))) [5,e,o,w37,d,b,a] (.nd (.nd (.nd (.nd .lf [5,e,o,w110,d,b,a] .lf) [5,e,o,w51,d,b,a] .lf) [5,e,o,w52,d,b,a] (.nd (.nd .lf [5,e,o,w38,d,b,a] .lf) [5,e,o,k,d,b,a] .lf)) [5,e,o,k,h,b,a] (.nd (.nd (.nd .lf [5,e,o,w30,d,b,a] .lf) [5,e,816654951,c,d,b,a] .lf) [5,e,816654951,c,w49,b,a] (.nd (.nd .lf [5,e,816654967,c,d,b,a] .lf) [5,e,816687719,c,d,b,a] .lf))))

def t9 : BT := .nd t7 [5,e,o,c,d,w31,a] t8

def t10 : BT := .nd t4 [5,e,816589312,c,d,b,a] t9

def t11 : BT := (.nd (.nd (.nd (.nd .lf [5,e,816687975,c,d,b,a] .lf) [5,e,816704103,c,d,b,a] (.nd .lf [5,e,816720743,c,d,b,a] .lf)) [5,e,816720743,k,d,b,a] (.nd (.nd .lf [5,e,850143847,c,d,b,a] .lf) [5,e,850143847,c,w35,b,a] .lf)) [5,e,w9,c,q,d,a] (.nd (.nd (.nd .lf [5,e,w9,c,q,h,a] .lf) [5,e,w9,c,d,b,a] .lf) [5,e,w9,c,w50,b,a] (.nd (.nd .lf [5,e,w9,c,h,b,a] .lf) [5,e,w9,w73,d,b,a] .lf)))

def t12 : BT := (.nd (.nd (.nd (.nd .lf [5,e,w9,k,d,b,a] .lf) [5,e,w9,k,h,b,a] (.nd .lf [5,e,850274919,c,d,b,a] .lf)) [5,e,w95,c,d,b,a] (.nd (.nd .lf [5,e,w95,c,h,b,a] .lf) [5,e,w95,k,d,b,a] .lf)) [5,e,850373479,c,d,b,a] (.nd (.nd (.nd .lf [5,e,w74,c,d,b,a] .lf) [5,e,w74,c,h,b,a] .lf) [5,e,w74,w111,d,b,a] (.nd (.nd .lf [5,e,w74,k,d,b,a] .lf) [5,e,w108,v,c,d,b] .lf)))

def t13 : BT := .nd t11 [5,e,w9,w73,h,b,a] t12

def t14 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,e,v,c,d,b,a] .lf) [5,e,v,c,h,b,a] (.nd .lf [5,e,v,s,d,b,a] .lf)) [5,e,v,k,d,b,a] (.nd (.nd .lf [5,e,v,w30,d,b,a] .lf) [5,e,934210415,c,d,b,a] .lf)) [5,e,934275967,c,d,b,a] (.nd (.nd (.nd .lf [5,e,939393024,l,c,d,b] .lf) [5,e,l,2008940544,c,d,b] .lf) [5,e,l,2684883520,d,b,a] (.nd (.nd .lf [5,e,l,2689077312,d,b,a] .lf) [5,e,l,w11,d,b,a] .lf))) [5,e,l,w11,h,b,a] (.nd (.nd (.nd (.nd .lf [5,e,l,2689077840,d,b,a] .lf) [5,e,l,w93,d,b,a] .lf) [5,e,l,w93,h,b,a] (.nd (.nd .lf [5,e,l,2756186720,d,b,a] .lf) [5,e,l,2806633080,d,b,a] .lf)) [5,e,l,c,d,w94,b] (.nd (.nd (.nd .lf [5,e,l,c,h,w94,b] .lf) [5,e,l,c,3841473638,b,a] .lf) [5,e,r,w11,d,b,a] (.nd (.nd .lf [5,e,r,w93,d,b,a] .lf) [5,e,r,c,d,w94,b] .lf))))

def t15 : BT := .nd t13 [5,e,934029927,c,d,b,a] t14

def t16 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,117557368,o,c,d,b,a] .lf) [5,119652472,f,s,d,b,a] (.nd .lf [5,119652472,o,c,d,b,a] .lf)) [5,119654400,f,c,d,b,a] (.nd (.nd .lf [5,119654426,f,c,d,b,a] .lf) [5,119654466,f,c,d,b,a] .lf)) [5,119654490,f,c,d,b,a] (.nd (.nd (.nd .lf [5,119654520,f,c,w23,b,a] .lf) [5,119654520,f,c,d,b,a] .lf) [5,m,w13,c,d,b,a] (.nd (.nd .lf [5,m,w53,c,d,b,a] .lf) [5,m,w39,c,d,b,a] .lf))) [5,m,w43,c,d,b,a] (.nd (.nd (.nd (.nd .lf [5,m,814490149,c,d,b,a] .lf) [5,m,f,w108,c,d,b] .lf) [5,m,f,2160078948,c,b,a] (.nd (.nd .lf [5,m,f,w11,d,b,a] .lf) [5,m,f,w48,d,b,a] .lf)) [5,m,f,w42,d,b,a] (.nd (.nd (.nd .lf [5,m,f,w32,d,b,a] .lf) [5,m,f,w33,d,b,a] .lf) [5,m,f,2823361040,d,b,a] (.nd (.nd .lf [5,m,f,c,q,d,a] .lf) [5,m,f,c,q,h,a] .lf))))

def t17 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,m,f,c,3234870276,b,a] .lf) [5,m,f,c,w34,b,a] (.nd .lf [5,m,f,c,3301979172,b,a] .lf)) [5,m,f,c,w23,b,a] (.nd (.nd .lf [5,m,f,c,d,b,a] .lf) [5,m,f,c,d,b,4294838272] .lf)) [5,m,f,c,d,b,w25] (.nd (.nd (.nd .lf [5,m,f,c,d,b,w16] .lf) [5,m,f,c,d,b,4294952960] .lf) [5,m,f,c,d,4162977664,a] (.nd (.nd .lf [5,m,f,c,d,w26,a] .lf) [5,m,f,c,d,w31,a] .lf))) [5,m,f,c,d,w19,a] (.nd (.nd (.nd (.nd .lf [5,m,f,c,d,4280418176,a] .lf) [5,m,f,c,w49,b,a] .lf) [5,m,f,c,w24,b,a] (.nd (.nd .lf [5,m,f,c,w50,b,a] .lf) [5,m,f,c,w35,b,a] .lf)) [5,m,f,c,h,b,a] (.nd (.nd (.nd .lf [5,m,f,w61,d,b,a] .lf) [5,m,f,2823363152,d,b,a] .lf) [5,m,f,w36,d,b,a] (.nd (.nd .lf [5,m,f,2823412304,d,b,a] .lf) [5,m,f,2825458256,d,b,a] .lf))))

def t18 : BT := .nd t16 [5,m,f,c,3229629540,b,a] t17

def t19 : BT := .nd t15 [5,e,c,2964077159,d,b,a] t18

def t20 : BT := .nd t10 [5,e,816687719,c,w24,b,a] t19

def t21 : BT := (.nd (.nd (.nd (.nd .lf [5,m,f,s,h,b,a] .lf) [5,m,f,w37,d,b,a] (.nd .lf [5,m,f,w51,d,b,a] .lf)) [5,m,f,w73,d,b,a] (.nd (.nd .lf [5,m,f,w73,h,b,a] .lf) [5,m,f,w52,d,b,a] .lf)) [5,m,f,w111,d,b,a] (.nd (.nd (.nd .lf [5,m,f,w38,d,b,a] .lf) [5,m,f,k,d,b,a] .lf) [5,m,f,k,h,b,a] (.nd (.nd .lf [5,m,f,2942898768,d,b,a] .lf) [5,m,f,w30,d,b,a] .lf)))

def t22 : BT := (.nd (.nd (.nd (.nd .lf [5,m,814492261,c,d,b,a] .lf) [5,m,w62,c,d,b,a] (.nd .lf [5,m,w44,c,d,b,a] .lf)) [5,m,814606949,c,d,b,a] (.nd (.nd .lf [5,m,816587365,c,d,b,a] .lf) [5,m,o,c,d,b,a] .lf)) [5,m,o,c,h,b,a] (.nd (.nd (.nd .lf [5,m,o,s,d,b,a] .lf) [5,m,o,k,d,b,a] .lf) [5,m,o,w30,d,b,a] (.nd (.nd .lf [5,m,w68,c,d,b,a] .lf) [5,m,w9,c,d,b,a] .lf)))

def t23 : BT := .nd t21 [5,m,f,w30,h,b,a] t22

def t24 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,m,w54,c,d,b,a] .lf) [5,m,w74,c,d,b,a] (.nd .lf [5,m,w27,c,d,b,a] .lf)) [5,m,i,c,d,b,a] (.nd (.nd .lf [5,m,i,c,h,b,a] .lf) [5,m,i,s,d,b,a] .lf)) [5,m,i,k,d,b,a] (.nd (.nd (.nd .lf [5,m,i,w30,d,b,a] .lf) [5,m,w108,v,c,d,b] .lf) [5,m,934027877,c,d,b,a] (.nd (.nd .lf [5,m,v,c,d,b,a] .lf) [5,m,v,c,h,b,a] .lf))) [5,m,v,s,d,b,a] (.nd (.nd (.nd (.nd .lf [5,m,v,k,d,b,a] .lf) [5,m,v,w30,d,b,a] .lf) [5,119662714,f,c,d,b,a] (.nd (.nd .lf [5,w28,o,c,d,b,a] .lf) [5,128043130,f,c,d,b,a] .lf)) [5,w7,w,c,d,b,a] (.nd (.nd (.nd .lf [5,w7,w4,c,d,b,a] .lf) [5,w7,f,w8,c,b,a] .lf) [5,w7,f,c,w17,b,a] (.nd (.nd .lf [5,w7,f,c,d,b,a] .lf) [5,w7,f,c,3310376088,b,a] .lf))))

def t25 : BT := .nd t23 [5,m,w9,c,h,b,a] t24

def t26 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,w7,f,c,h,b,a] .lf) [5,w7,f,w110,d,b,a] (.nd .lf [5,w7,f,k,d,b,a] .lf)) [5,w7,f,2951346814,d,b,a] (.nd (.nd .lf [5,w7,o,c,d,b,a] .lf) [5,w7,i,c,d,b,a] .lf)) [5,w7,i,c,h,b,a] (.nd (.nd (.nd .lf [5,w7,v,c,d,b,a] .lf) [5,136448258,i,c,h,b,a] .lf) [5,w75,i,c,h,b,a] (.nd (.nd .lf [5,254003482,f,c,h,b,a] .lf) [5,254003482,i,c,d,b,a] .lf))) [5,254003578,f,c,h,b,a] (.nd (.nd (.nd (.nd .lf [5,254003578,i,c,d,b,a] .lf) [5,w87,i,c,h,b,a] .lf) [5,388155690,f,c,h,b,a] (.nd (.nd .lf [5,388221306,f,c,h,b,a] .lf) [5,388221306,f,k,d,b,a] .lf)) [5,w,r,c,h,b,a] (.nd (.nd (.nd .lf [5,w112,r,c,h,b,a] .lf) [5,w13,790743674,c,b,a] .lf) [5,w13,j,c,h,b,a] (.nd (.nd .lf [5,654950520,l,c,d,b,a] .lf) [5,654951032,l,c,h,b,a] .lf))))

def t27 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,663347836,g,c,h,b,a] .lf) [5,w76,i,c,h,b,a] (.nd .lf [5,706841154,i,c,h,b,a] .lf)) [5,790743674,f,c,h,b,a] (.nd (.nd .lf [5,799664766,f,c,b,a] .lf) [5,w88,i,c,h,b,a] .lf)) [5,w4,r,c,h,b,a] (.nd (.nd (.nd .lf [5,w53,j,c,h,b,a] .lf) [5,w39,j,c,h,b,a] .lf) [5,w43,j,c,h,b,a] (.nd (.nd .lf [5,f,924961402,c,h,b,a] .lf) [5,f,v,c,h,b,a] .lf))) [5,f,g,2936656504,h,b,a] (.nd (.nd (.nd (.nd .lf [5,f,g,k,h,w19,a] .lf) [5,f,1059179386,c,h,b,a] .lf) [5,f,w63,k,h,b,a] (.nd (.nd .lf [5,f,1059309690,c,h,b,a] .lf) [5,f,1059310336,c,h,b,a] .lf)) [5,f,1059310402,c,w113,b,a] (.nd (.nd (.nd .lf [5,f,1059310402,c,h,b,a] .lf) [5,f,1059310426,c,h,b,a] .lf) [5,f,1059310442,c,h,b,a] (.nd (.nd .lf [5,f,1059310456,c,h,b,a] .lf) [5,f,j,w89,c,h,b] .lf))))

def t28 : BT := .nd t26 [5,663347324,g,c,d,b,a] t27

def t29 : BT := .nd t25 [5,w7,f,c,w6,b,a] t28

def t30 : BT := (.nd (.nd (.nd (.nd .lf [5,f,j,w93,h,b,a] .lf) [5,f,j,w48,h,b,a] (.nd .lf [5,f,j,w42,h,b,a] .lf)) [5,f,j,w32,h,b,a] (.nd (.nd .lf [5,f,j,2823360592,h,b,a] .lf) [5,f,j,w33,h,b,a] .lf)) [5,f,j,c,q,w105,a] (.nd (.nd (.nd .lf [5,f,j,c,q,h,a] .lf) [5,f,j,c,q,h,w101] .lf) [5,f,j,c,3354524672,b,a] (.nd (.nd .lf [5,f,j,c,w113,b,a] .lf) [5,f,j,c,3354524792,b,a] .lf)))

def t31 : BT := (.nd (.nd (.nd (.nd .lf [5,f,j,c,h,4026007552,b] .lf) [5,f,j,c,h,4026662400,a] (.nd .lf [5,f,j,c,h,w94,b] .lf)) [5,f,j,c,h,4160879616,a] (.nd (.nd .lf [5,f,j,c,h,4160880384,a] .lf) [5,f,j,c,h,b,a] .lf)) [5,f,j,c,h,b,w25] (.nd (.nd (.nd .lf [5,f,j,c,h,b,w16] .lf) [5,f,j,c,h,b,w101] .lf) [5,f,j,c,h,4161798017,a] (.nd (.nd .lf [5,f,j,c,h,w26,a] .lf) [5,f,j,c,h,w31,a] .lf)))

def t32 : BT := .nd t30 [5,f,j,c,h,3892444672,a] t31

def t33 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,f,j,c,h,4280549248,a] .lf) [5,f,j,w61,h,b,a] (.nd .lf [5,f,j,w36,h,b,a] .lf)) [5,f,j,s,h,b,a] (.nd (.nd .lf [5,f,j,w37,h,b,a] .lf) [5,f,j,w51,h,b,a] .lf)) [5,f,j,w73,h,b,a] (.nd (.nd (.nd .lf [5,f,j,w52,h,b,a] .lf) [5,f,j,w111,h,b,a] .lf) [5,f,j,w38,h,b,a] (.nd (.nd .lf [5,f,j,k,q,h,a] .lf) [5,f,j,k,h,b,a] .lf))) [5,f,j,w30,h,b,a] (.nd (.nd (.nd (.nd .lf [5,f,1059318650,c,h,b,a] .lf) [5,f,1059834746,c,h,b,a] .lf) [5,f,1060097019,c,h,b,a] (.nd (.nd .lf [5,f,1067707262,c,h,b,a] .lf) [5,f,w89,r,c,h,b] .lf)) [5,f,1068485498,c,h,b,a] (.nd (.nd (.nd .lf [5,f,r,c,q,h,a] .lf) [5,f,r,c,h,b,a] .lf) [5,f,r,k,h,b,a] (.nd (.nd .lf [5,f,w109,k,b,a] .lf) [5,f,2267142266,c,d,b,a] .lf))))

def t34 : BT := .nd t32 [5,f,j,c,h,w19,a] t33

def t35 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,f,c,3206798202,h,b,a] .lf) [5,w62,j,c,h,b,a] (.nd .lf [5,w44,j,c,h,b,a] .lf)) [5,o,i,c,h,b,a] (.nd (.nd .lf [5,o,v,c,h,b,a] .lf) [5,o,j,c,h,b,a] .lf)) [5,841058882,i,c,h,b,a] (.nd (.nd (.nd .lf [5,w68,j,c,h,b,a] .lf) [5,w9,i,c,h,b,a] .lf) [5,w9,v,c,h,b,a] (.nd (.nd .lf [5,w9,j,c,h,b,a] .lf) [5,w54,j,c,h,b,a] .lf))) [5,w74,j,c,h,b,a] (.nd (.nd (.nd (.nd .lf [5,w74,k,d,b,a] .lf) [5,898392701,g,c,h,b,a] .lf) [5,w114,r,c,h,b,a] (.nd (.nd .lf [5,w27,g,k,h,b,a] .lf) [5,w27,j,c,h,b,a] .lf)) [5,931979885,g,c,h,b,a] (.nd (.nd (.nd .lf [5,w106,l,c,h,b,a] .lf) [5,w106,l,k,d,b,a] .lf) [5,932044924,g,c,h,b,a] (.nd (.nd .lf [5,932044924,g,k,d,b,a] .lf) [5,932045312,g,c,h,b,a] .lf))))

def t36 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,932045413,g,c,h,b,a] .lf) [5,932045432,g,c,h,b,a] (.nd .lf [5,i,v,c,h,b,a] .lf)) [5,i,w102,c,h,b,a] (.nd (.nd .lf [5,i,w77,c,h,b,a] .lf) [5,i,975276866,c,h,b,a] .lf)) [5,i,w90,c,h,b,a] (.nd (.nd (.nd .lf [5,i,975407170,c,h,b,a] .lf) [5,i,w69,c,h,b,a] .lf) [5,i,g,w89,c,h,b] (.nd (.nd .lf [5,i,g,w11,h,b,a] .lf) [5,i,g,w93,h,b,a] .lf))) [5,i,g,w48,h,b,a] (.nd (.nd (.nd (.nd .lf [5,i,g,2819166800,h,b,a] .lf) [5,i,g,w42,h,b,a] .lf) [5,i,g,w32,h,b,a] (.nd (.nd .lf [5,i,g,2823360592,h,b,a] .lf) [5,i,g,w33,h,b,a] .lf)) [5,i,g,c,q,w105,a] (.nd (.nd (.nd .lf [5,i,g,c,q,h,a] .lf) [5,i,g,c,q,h,w101] .lf) [5,i,g,c,3354524672,b,a] (.nd (.nd .lf [5,i,g,c,w113,b,a] .lf) [5,i,g,c,3354524792,b,a] .lf))))

def t37 : BT := .nd t35 [5,932045413,g,c,w113,b,a] t36

def t38 : BT := .nd t34 [5,f,2279733374,c,b,a] t37

def t39 : BT := .nd t29 [5,f,j,w11,h,b,a] t38

def t40 : BT := .nd t20 [5,m,f,s,d,b,a] t39

def t41 : BT := (.nd (.nd (.nd (.nd .lf [5,i,g,c,h,4026007552,b] .lf) [5,i,g,c,h,4026662400,a] (.nd .lf [5,i,g,c,h,w94,b] .lf)) [5,i,g,c,h,4160879616,a] (.nd (.nd .lf [5,i,g,c,h,4160880384,a] .lf) [5,i,g,c,h,b,a] .lf)) [5,i,g,c,h,b,w25] (.nd (.nd (.nd .lf [5,i,g,c,h,b,w16] .lf) [5,i,g,c,h,b,w101] .lf) [5,i,g,c,h,4161798017,a] (.nd (.nd .lf [5,i,g,c,h,w26,a] .lf) [5,i,g,c,h,w31,a] .lf)))

def t42 : BT := (.nd (.nd (.nd (.nd .lf [5,i,g,c,h,4287496064,a] .lf) [5,i,g,w61,h,b,a] (.nd .lf [5,i,g,w36,h,b,a] .lf)) [5,i,g,s,h,b,a] (.nd (.nd .lf [5,i,g,w37,h,b,a] .lf) [5,i,g,w51,h,b,a] .lf)) [5,i,g,w73,h,b,a] (.nd (.nd (.nd .lf [5,i,g,w52,h,b,a] .lf) [5,i,g,2898866804,h,b,a] .lf) [5,i,g,w38,h,b,a] (.nd (.nd .lf [5,i,g,2940850296,d,b,a] .lf) [5,i,g,k,q,d,a] .lf)))

def t43 : BT := .nd t41 [5,i,g,c,h,w19,a] t42

def t44 : BT := (.nd (.nd (.nd (.nd (.nd .lf [5,i,g,k,d,b,w16] .lf) [5,i,g,k,w24,b,a] (.nd .lf [5,i,g,k,h,b,a] .lf)) [5,i,g,2949247612,h,b,a] (.nd (.nd .lf [5,i,w91,c,h,b,a] .lf) [5,i,w96,c,h,b,a] .lf)) [5,i,w97,c,h,b,a] (.nd (.nd (.nd .lf [5,i,w78,c,h,b,a] .lf) [5,i,975432514,c,h,b,a] .lf) [5,i,w103,c,h,b,a] (.nd (.nd .lf [5,i,975932242,c,h,b,a] .lf) [5,i,976194499,c,h,b,a] .lf))) [5,i,w79,c,h,b,a] (.nd (.nd (.nd (.nd .lf [5,i,w98,c,h,b,a] .lf) [5,i,l,c,q,h,a] .lf) [5,i,l,c,h,b,a] (.nd (.nd .lf [5,i,l,k,h,b,a] .lf) [5,i,w99,c,h,b,a] .lf)) [5,i,w86,c,h,b,a] (.nd (.nd (.nd .lf [5,i,1050913638,c,h,b,a] .lf) [5,i,w63,c,h,b,a] .lf) [5,i,j,c,q,h,a] (.nd (.nd .lf [5,i,j,c,h,b,a] .lf) [5,i,j,k,h,b,a] .lf))))

def t45 : BT := .nd t43 [5,i,g,k,q,h,a] t44

def t46 : BT := (.nd (.nd (.nd (.nd .lf [5,i,w89,r,c,h,b] .lf) [5,i,1068469058,c,h,b,a] (.nd .lf [5,i,r,c,q,h,a] .lf)) [5,i,r,c,h,b,a] (.nd (.nd .lf [5,i,r,k,h,b,a] .lf) [5,i,c,w60,h,b,a] .lf)) [5,v,g,c,h,b,a] (.nd (.nd (.nd .lf [5,v,j,c,h,b,a] .lf) [5,v,c,d,h,b,a] .lf) [5,v,c,d,3478377880,b,a] (.nd (.nd .lf [5,v,c,d,t,b,a] .lf) [5,v,c,h,b,a] .lf)))

def t47 : BT := (.nd (.nd (.nd (.nd .lf [5,r,c,h,w100,b,a] .lf) [5,k,2968271463,d,b,a] (.nd .lf [6,64,e,o,c,d,b,a] .lf)) [6,64,m,f,c,d,b,a] (.nd (.nd .lf [6,96,e,o,c,d,b,a] .lf) [6,96,m,f,c,d,b,a] .lf)) [6,96,f,j,c,h,b,a] (.nd (.nd (.nd .lf [6,96,i,g,c,h,b,a] .lf) [6,2048,e,o,c,d,b,a] .lf) [6,2048,m,f,c,d,b,a] (.nd (.nd .lf [6,w55,e,o,c,d,b,a] .lf) [6,w55,m,f,c,d,b,a] .lf)))

def t48 : BT := .nd t46 [5,r,c,h,w10,b,a] t47

def t49 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w55,i,g,c,h,b,a] .lf) [6,w20,e,o,c,d,b,a] (.nd .lf [6,w20,m,f,c,d,b,a] .lf)) [6,w20,f,j,c,h,b,a] (.nd (.nd .lf [6,w20,i,g,c,h,b,a] .lf) [6,w20,i,g,k,d,b,a] .lf)) [6,116736,m,f,c,d,b,a] (.nd (.nd (.nd .lf [6,w0,e,o,c,d,b] .lf) [6,w0,e,o,c,d,b,a] .lf) [6,w0,m,f,c,d,b] (.nd (.nd .lf [6,w0,m,f,c,d,b,a] .lf) [6,w0,f,j,c,h,b] .lf))) [6,w0,f,j,c,h,b,a] (.nd (.nd (.nd (.nd .lf [6,w0,f,j,k,d,b] .lf) [6,w0,f,k,u,d,b] .lf) [6,w0,i,g,c,h,b] (.nd (.nd .lf [6,w0,i,g,c,h,b,a] .lf) [6,2097152,e,f,s,d,b,a] .lf)) [6,2097152,e,o,c,d,b,a] (.nd (.nd (.nd .lf [6,2097152,m,f,c,d,b,a] .lf) [6,2099200,e,f,c,w23,b,a] .lf) [6,2099200,e,f,c,d,b,a] (.nd (.nd .lf [6,2099202,e,f,c,w34,b,a] .lf) [6,2099202,e,f,c,d,b,a] .lf))))

def t50 : BT := .nd t48 [6,w55,f,j,c,h,b,a] t49

def t51 : BT := .nd t45 [5,i,1067707262,c,h,b,a] t50

def t52 : BT := (.nd (.nd (.nd (.nd .lf [6,n,w47,f,c,d,b,a] .lf) [6,n,117555256,f,c,d,b,a] (.nd .lf [6,n,e,w13,c,d,b,a] .lf)) [6,n,e,w53,c,d,b,a] (.nd (.nd .lf [6,n,e,w39,c,d,b,a] .lf) [6,n,e,w43,c,d,b,a] .lf)) [6,n,e,814490149,c,d,b,a] (.nd (.nd (.nd .lf [6,n,e,f,2160078948,c,b,a] .lf) [6,n,e,f,w11,d,b,a] .lf) [6,n,e,f,w48,d,b,a] (.nd (.nd .lf [6,n,e,f,w42,d,b,a] .lf) [6,n,e,f,w32,d,b,a] .lf)))

def t53 : BT := (.nd (.nd (.nd (.nd .lf [6,n,e,f,2823361040,d,b,a] .lf) [6,n,e,f,c,q,d,a] (.nd .lf [6,n,e,f,c,q,h,a] .lf)) [6,n,e,f,c,3229629540,b,a] (.nd (.nd .lf [6,n,e,f,c,w34,b,a] .lf) [6,n,e,f,c,3301979172,b,a] .lf)) [6,n,e,f,c,w23,b,a] (.nd (.nd (.nd .lf [6,n,e,f,c,d,b,a] .lf) [6,n,e,f,c,d,b,4294838272] .lf) [6,n,e,f,c,d,b,w25] (.nd (.nd .lf [6,n,e,f,c,d,b,w16] .lf) [6,n,e,f,c,d,4162977664,a] .lf)))

def t54 : BT := .nd t52 [6,n,e,f,w33,d,b,a] t53

def t55 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,n,e,f,c,d,w31,a] .lf) [6,n,e,f,c,d,w19,a] (.nd .lf [6,n,e,f,c,w49,b,a] .lf)) [6,n,e,f,c,w24,b,a] (.nd (.nd .lf [6,n,e,f,c,w50,b,a] .lf) [6,n,e,f,c,w35,b,a] .lf)) [6,n,e,f,c,h,b,a] (.nd (.nd (.nd .lf [6,n,e,f,w61,d,b,a] .lf) [6,n,e,f,2823363152,d,b,a] .lf) [6,n,e,f,w36,d,b,a] (.nd (.nd .lf [6,n,e,f,2825458256,d,b,a] .lf) [6,n,e,f,s,d,b,a] .lf))) [6,n,e,f,s,h,b,a] (.nd (.nd (.nd (.nd .lf [6,n,e,f,w37,d,b,a] .lf) [6,n,e,f,w51,d,b,a] .lf) [6,n,e,f,w52,d,b,a] (.nd (.nd .lf [6,n,e,f,w38,d,b,a] .lf) [6,n,e,f,k,d,b,a] .lf)) [6,n,e,f,k,h,b,a] (.nd (.nd (.nd .lf [6,n,e,f,w30,d,b,a] .lf) [6,n,e,814492261,c,d,b,a] .lf) [6,n,e,w62,c,d,b,a] (.nd (.nd .lf [6,n,e,w44,c,d,b,a] .lf) [6,n,e,816587365,c,d,b,a] .lf))))

def t56 : BT := .nd t54 [6,n,e,f,c,d,w26,a] t55

def t57 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,n,e,o,c,h,b,a] .lf) [6,n,e,o,s,d,b,a] (.nd .lf [6,n,e,o,k,d,b,a] .lf)) [6,n,e,w68,c,d,b,a] (.nd (.nd .lf [6,n,e,w54,c,d,b,a] .lf) [6,n,e,w27,c,d,b,a] .lf)) [6,n,e,i,c,d,b,a] (.nd (.nd (.nd .lf [6,n,e,i,c,h,b,a] .lf) [6,n,e,i,s,d,b,a] .lf) [6,n,e,i,k,d,b,a] (.nd (.nd .lf [6,n,e,v,c,d,b,a] .lf) [6,n,117557368,f,c,d,b,a] .lf))) [6,n,119652472,f,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,n,m,f,c,d,b,a] .lf) [6,n,m,f,c,h,b,a] .lf) [6,n,m,f,s,d,b,a] (.nd (.nd .lf [6,n,m,f,k,d,b,a] .lf) [6,n,m,f,w30,d,b,a] .lf)) [6,n,m,o,c,d,b,a] (.nd (.nd (.nd .lf [6,n,m,i,c,d,b,a] .lf) [6,n,m,v,c,d,b,a] .lf) [6,n,w28,f,c,d,b,a] (.nd (.nd .lf [6,n,f,i,c,h,b,a] .lf) [6,n,f,j,c,h,b,a] .lf))))

def t58 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,n,i,c,d,h,b,a] .lf) [6,n,i,c,d,t,b,a] (.nd .lf [6,n,i,c,h,b,a] .lf)) [6,2099298,e,f,c,d,b,a] (.nd (.nd .lf [6,2107458,e,f,c,d,b,a] .lf) [6,2164802,e,f,c,d,b,a] .lf)) [6,2164802,e,f,c,w49,b,a] (.nd (.nd (.nd .lf [6,2164818,e,f,c,d,b,a] .lf) [6,2197570,e,f,c,d,b,a] .lf) [6,2197570,e,f,c,w24,b,a] (.nd (.nd .lf [6,2198338,e,f,c,d,b,a] .lf) [6,2213954,e,f,c,d,b,a] .lf))) [6,w40,e,o,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,w40,m,f,c,d,b,a] .lf) [6,w40,f,j,c,h,b,a] .lf) [6,w40,i,g,c,h,b,a] (.nd (.nd .lf [6,10487874,e,f,c,d,b,a] .lf) [6,w15,e,w,c,d,b,a] .lf)) [6,w15,e,w4,c,d,b,a] (.nd (.nd (.nd .lf [6,w15,e,f,w8,c,b,a] .lf) [6,w15,e,f,c,w17,b,a] .lf) [6,w15,e,f,c,d,b,a] (.nd (.nd .lf [6,w15,e,f,c,3310376088,b,a] .lf) [6,w15,e,f,c,w6,b,a] .lf))))

def t59 : BT := .nd t57 [6,n,i,g,c,h,b,a] t58

def t60 : BT := .nd t56 [6,n,e,o,c,d,b,a] t59

def t61 : BT := .nd t51 [6,n,w12,f,c,d,b,a] t60

def t62 : BT := (.nd (.nd (.nd (.nd .lf [6,w15,e,f,w110,d,b,a] .lf) [6,w15,e,f,k,d,b,a] (.nd .lf [6,w15,e,o,c,d,b,a] .lf)) [6,w15,e,i,c,d,b,a] (.nd (.nd .lf [6,w15,w7,f,c,d,b,a] .lf) [6,w56,e,o,c,d,b,a] .lf)) [6,w56,m,f,c,d,b,a] (.nd (.nd (.nd .lf [6,w56,f,j,c,h,b,a] .lf) [6,w56,i,g,c,h,b,a] .lf) [6,35653698,e,f,c,d,b,a] (.nd (.nd .lf [6,35653698,e,f,c,w35,b,a] .lf) [6,w5,e,f,c,q,d,a] .lf)))

def t63 : BT := (.nd (.nd (.nd (.nd .lf [6,w5,e,f,c,d,b,a] .lf) [6,w5,e,f,c,w50,b,a] (.nd .lf [6,w5,e,f,c,h,b,a] .lf)) [6,w5,e,f,w73,d,b,a] (.nd (.nd .lf [6,w5,e,f,w73,h,b,a] .lf) [6,w5,e,f,k,d,b,a] .lf)) [6,w5,e,f,k,h,b,a] (.nd (.nd (.nd .lf [6,w5,e,w9,c,d,b,a] .lf) [6,w5,e,w9,c,h,b,a] .lf) [6,w5,e,i,c,d,b,a] (.nd (.nd .lf [6,w5,e,i,c,h,b,a] .lf) [6,w5,m,f,c,d,b,a] .lf)))

def t64 : BT := .nd t62 [6,w5,e,f,c,q,h,a] t63

def t65 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w5,f,i,c,h,b,a] .lf) [6,w5,f,j,c,h,b,a] (.nd .lf [6,w5,i,g,c,h,b,a] .lf)) [6,w5,i,c,d,h,b,a] (.nd (.nd .lf [6,w5,i,c,h,b,a] .lf) [6,35784770,e,f,c,d,b,a] .lf)) [6,35817730,e,f,c,d,b,a] (.nd (.nd (.nd .lf [6,35883842,e,f,c,d,b,a] .lf) [6,44148838,e,f,c,d,b,a] .lf) [6,44148838,e,f,c,h,b,a] (.nd (.nd .lf [6,50446360,f,j,c,d,b,a] .lf) [6,50446360,i,g,c,d,b,a] .lf))) [6,w45,e,o,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,w45,m,f,c,d,b,a] .lf) [6,w45,f,j,c,h,b,a] .lf) [6,w45,i,g,c,h,b,a] (.nd (.nd .lf [6,69208130,e,f,c,d,b,a] .lf) [6,w67,e,f,c,d,b,a] .lf)) [6,w67,e,f,c,h,b,a] (.nd (.nd (.nd .lf [6,w67,e,f,w111,d,b,a] .lf) [6,w67,e,f,k,d,b,a] .lf) [6,w67,e,w74,c,d,b,a] (.nd (.nd .lf [6,w67,e,i,c,d,b,a] .lf) [6,w67,m,f,c,d,b,a] .lf))))

def t66 : BT := .nd t64 [6,w5,m,f,c,h,b,a] t65

def t67 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w67,f,k,d,b,a] .lf) [6,75505764,i,g,c,h,b,a] (.nd .lf [6,77604966,e,f,c,d,b,a] .lf)) [6,77604966,e,i,c,d,b,a] (.nd (.nd .lf [6,83902520,f,g,c,h,b,a] .lf) [6,w21,e,o,c,d,b,a] .lf)) [6,w21,m,f,c,d,b,a] (.nd (.nd (.nd .lf [6,w21,f,g,k,h,b,a] .lf) [6,w21,f,j,c,h,b,a] .lf) [6,w21,i,g,c,h,b,a] (.nd (.nd .lf [6,117489704,f,g,c,h,b,a] .lf) [6,w12,w39,g,c,d,b,a] .lf))) [6,w12,f,w69,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,w12,f,g,w33,d,b,a] .lf) [6,w12,f,g,c,w17,d,a] .lf) [6,w12,f,g,c,w23,b,a] (.nd (.nd .lf [6,w12,f,g,c,d,b,a] .lf) [6,w12,f,g,c,d,b,w16] .lf)) [6,w12,f,g,c,d,w19,a] (.nd (.nd (.nd .lf [6,w12,f,g,c,w113,b,a] .lf) [6,w12,f,g,c,h,b,a] .lf) [6,w12,f,g,2940850768,d,b,a] (.nd (.nd .lf [6,w12,f,g,k,d,b,a] .lf) [6,w12,f,l,c,d,b,a] .lf))))

def t68 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,w12,f,j,c,d,b,a] .lf) [6,w12,932045413,g,c,d,b,a] (.nd .lf [6,w12,i,g,c,d,b,a] .lf)) [6,w47,w75,f,c,d,b,a] (.nd (.nd .lf [6,w47,f,g,c,d,b,a] .lf) [6,w47,f,g,c,h,b,a] .lf)) [6,w47,f,g,2940850776,d,b,a] (.nd (.nd (.nd .lf [6,w47,f,g,k,d,b,a] .lf) [6,w47,f,l,c,d,b,a] .lf) [6,w47,f,1059310426,c,d,b,a] (.nd (.nd .lf [6,w47,f,j,c,d,b,a] .lf) [6,w47,i,g,c,d,b,a] .lf))) [6,117555240,f,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,117555256,f,g,c,d,b,a] .lf) [6,117555264,f,g,c,d,b,a] .lf) [6,117555280,f,g,c,d,b,a] (.nd (.nd .lf [6,117555288,f,g,c,d,b,a] .lf) [6,117555296,f,g,c,d,b,a] .lf)) [6,117555304,f,g,c,d,b,a] (.nd (.nd (.nd .lf [6,e,e,o,c,d,b,a] .lf) [6,e,119539778,f,c,d,b,a] .lf) [6,e,m,f,c,d,b,a] (.nd (.nd .lf [6,e,m,f,c,h,b,a] .lf) [6,e,m,f,s,d,b,a] .lf))))

def t69 : BT := .nd t67 [6,w12,f,1059310402,c,d,b,a] t68

def t70 : BT := .nd t66 [6,w67,f,j,c,h,b,a] t69

def t71 : BT := (.nd (.nd (.nd (.nd .lf [6,e,m,f,w30,d,b,a] .lf) [6,e,m,o,c,d,b,a] (.nd .lf [6,e,m,i,c,d,b,a] .lf)) [6,e,m,v,c,d,b,a] (.nd (.nd .lf [6,e,w7,f,c,d,b,a] .lf) [6,e,w1,o,c,d,b,a] .lf)) [6,e,w1,o,c,d,a] (.nd (.nd (.nd .lf [6,e,136448258,f,c,d,b,a] .lf) [6,e,136448258,i,c,d,b,a] .lf) [6,e,w75,f,c,d,b,a] (.nd (.nd .lf [6,e,w75,f,c,h,b,a] .lf) [6,e,w75,f,2859178834,d,b,a] .lf)))

def t72 : BT := (.nd (.nd (.nd (.nd .lf [6,e,w75,i,c,d,b,a] .lf) [6,e,170101058,f,c,d,b,a] (.nd .lf [6,e,170101570,f,c,d,b,a] .lf)) [6,e,254003482,f,c,d,b,a] (.nd (.nd .lf [6,e,254003578,f,c,d,b,a] .lf) [6,e,270665986,f,c,d,b,a] .lf)) [6,e,270665986,f,k,d,b,a] (.nd (.nd (.nd .lf [6,e,w87,f,c,d,b,a] .lf) [6,e,w87,f,c,h,b,a] .lf) [6,e,w87,f,k,d,b,a] (.nd (.nd .lf [6,e,w87,w95,c,d,b,a] .lf) [6,e,w87,i,c,d,b,a] .lf)))

def t73 : BT := .nd t71 [6,e,w75,f,k,d,b,a] t72

def t74 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,304318786,f,c,d,b,a] .lf) [6,e,304319298,f,c,d,b,a] (.nd .lf [6,e,312912167,f,c,d,b,a] .lf)) [6,e,388155690,f,c,d,b,a] (.nd (.nd .lf [6,e,388221306,f,c,d,b,a] .lf) [6,e,438536450,f,c,d,b,a] .lf)) [6,e,537395200,l,c,d,b,a] (.nd (.nd (.nd .lf [6,e,w,f,w60,d,b,a] .lf) [6,e,w,o,c,d,b,a] .lf) [6,e,w,g,3096261221,d,b,a] (.nd (.nd .lf [6,e,w,w79,c,d,b,a] .lf) [6,e,w,l,w8,d,b,a] .lf))) [6,e,w,l,w18,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,w,l,c,d,b,a] .lf) [6,e,w,l,c,h,b,a] .lf) [6,e,w,l,k,d,b,a] (.nd (.nd .lf [6,e,w,l,w22,d,b,a] .lf) [6,e,w,l,u,d,b,a] .lf)) [6,e,w,l,3136273271,d,b,a] (.nd (.nd (.nd .lf [6,e,w,r,c,d,b,a] .lf) [6,e,537395808,l,c,d,b,a] .lf) [6,e,537395808,l,k,d,b,a] (.nd (.nd .lf [6,e,w112,l,c,d,b,a] .lf) [6,e,w112,r,c,d,b,a] .lf))))

def t75 : BT := .nd t73 [6,e,304253250,f,c,d,b,a] t74

def t76 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,539494978,f,c,d,b,a] .lf) [6,e,545792100,g,c,d,b,a] (.nd .lf [6,e,w13,w76,c,d,b,a] .lf)) [6,e,w13,w76,c,b,a] (.nd (.nd .lf [6,e,w13,g,w8,d,b,a] .lf) [6,e,w13,g,w18,d,b,a] .lf)) [6,e,w13,g,c,d,b,a] (.nd (.nd (.nd .lf [6,e,w13,g,c,h,b,a] .lf) [6,e,w13,g,w37,d,b,a] .lf) [6,e,w13,g,k,d,b,a] (.nd (.nd .lf [6,e,w13,g,w22,d,b,a] .lf) [6,e,w13,g,u,d,b,a] .lf))) [6,e,w13,984329062,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,w13,l,c,d,b,a] .lf) [6,e,w13,j,c,d,b,a] .lf) [6,e,546054757,g,c,d,b,a] (.nd (.nd .lf [6,e,612967028,g,c,d,b,a] .lf) [6,e,654951032,l,c,d,b,a] .lf)) [6,e,663347836,g,c,d,b,a] (.nd (.nd (.nd .lf [6,e,w80,o,c,d,b,a] .lf) [6,e,673187906,f,c,d,b,a] .lf) [6,e,w76,f,c,d,b,a] (.nd (.nd .lf [6,e,w76,f,c,h,b,a] .lf) [6,e,w76,f,s,d,b,a] .lf))))

def t77 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,w76,i,c,d,b,a] .lf) [6,e,682175078,f,c,d,b,a] (.nd .lf [6,e,682175078,f,c,b,a] .lf)) [6,e,706841154,f,c,d,b,a] (.nd (.nd .lf [6,e,706841154,f,c,h,b,a] .lf) [6,e,706841154,f,k,d,b,a] .lf)) [6,e,706972482,f,c,d,b,a] (.nd (.nd (.nd .lf [6,e,740362866,f,c,d,b,a] .lf) [6,e,790743674,f,c,d,b,a] .lf) [6,e,w70,o,c,d,b,a] (.nd (.nd .lf [6,e,w57,o,c,d,b,a] .lf) [6,e,805317120,o,c,d,b,a] .lf))) [6,e,805831232,l,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,805839424,l,c,d,b,a] .lf) [6,e,806093313,l,c,d,b,a] .lf) [6,e,807405634,f,c,d,b,a] (.nd (.nd .lf [6,e,w88,f,w11,d,b,a] .lf) [6,e,w88,f,c,d,b,a] .lf)) [6,e,w88,f,c,h,b,a] (.nd (.nd (.nd .lf [6,e,w88,f,k,d,b,a] .lf) [6,e,w88,o,c,d,b,a] .lf) [6,e,w88,i,c,d,b,a] (.nd (.nd .lf [6,e,807414338,f,c,d,b,a] .lf) [6,e,814228068,g,c,d,b,a] .lf))))

def t78 : BT := .nd t76 [6,e,w76,f,k,d,b,a] t77

def t79 : BT := .nd t75 [6,e,538970690,f,c,d,b,a] t78

def t80 : BT := .nd t70 [6,e,m,f,k,d,b,a] t79

def t81 : BT := .nd t61 [6,w15,e,f,c,h,b,a] t80

def t82 : BT := .nd t40 [5,i,g,c,h,3892444672,a] t81

def t83 : BT := (.nd (.nd (.nd (.nd .lf [6,e,w4,g,w37,d,b,a] .lf) [6,e,w4,w97,c,d,b,a] (.nd .lf [6,e,w4,w79,c,d,b,a] .lf)) [6,e,w4,l,c,d,b,a] (.nd (.nd .lf [6,e,w4,l,c,d,b,w3] .lf) [6,e,w4,l,c,d,w26,a] .lf)) [6,e,w4,l,c,h,b,a] (.nd (.nd (.nd .lf [6,e,w4,l,k,d,b,a] .lf) [6,e,w4,r,c,d,b,a] .lf) [6,e,814481504,l,c,d,b,a] (.nd (.nd .lf [6,e,814481984,l,c,d,b,a] .lf) [6,e,814489600,g,c,d,b,a] .lf)))

def t84 : BT := (.nd (.nd (.nd (.nd .lf [6,e,814489637,g,c,d,b,a] .lf) [6,e,w53,w90,c,d,b,a] (.nd .lf [6,e,w53,g,w42,d,b,a] .lf)) [6,e,w53,g,c,d,b,a] (.nd (.nd .lf [6,e,w53,g,c,d,b,w3] .lf) [6,e,w53,g,c,h,b,a] .lf)) [6,e,w53,g,k,d,b,a] (.nd (.nd (.nd .lf [6,e,w53,984591206,c,d,b,a] .lf) [6,e,w53,l,c,d,b,a] .lf) [6,e,w53,j,c,d,b,a] (.nd (.nd .lf [6,e,w39,w69,c,d,b,a] .lf) [6,e,w39,g,w33,d,b,a] .lf)))

def t85 : BT := .nd t83 [6,e,814489600,g,c,d,b,w25] t84

def t86 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,w39,g,c,d,b,a] .lf) [6,e,w39,g,c,d,w26,a] (.nd .lf [6,e,w39,g,c,h,b,a] .lf)) [6,e,w39,g,k,d,b,a] (.nd (.nd .lf [6,e,w39,984591170,c,d,b,a] .lf) [6,e,w39,l,c,d,b,a] .lf)) [6,e,w39,j,c,d,b,a] (.nd (.nd (.nd .lf [6,e,w43,w77,c,d,b,a] .lf) [6,e,w43,g,w32,d,b,a] .lf) [6,e,w43,g,c,w34,b,a] (.nd (.nd .lf [6,e,w43,g,c,d,b,a] .lf) [6,e,w43,g,c,h,b,a] .lf))) [6,e,w43,g,k,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,w43,984591175,c,d,b,a] .lf) [6,e,w43,l,c,d,b,a] .lf) [6,e,w43,j,c,d,b,a] (.nd (.nd .lf [6,e,814490149,g,c,d,b,a] .lf) [6,e,814490176,g,c,d,b,a] .lf)) [6,e,814490181,g,c,d,b,a] (.nd (.nd (.nd .lf [6,e,814490208,g,c,d,b,a] .lf) [6,e,814490212,g,c,d,b,a] .lf) [6,e,f,816580674,c,d,b,a] (.nd (.nd .lf [6,e,f,o,c,d,b,a] .lf) [6,e,f,o,c,h,b,a] .lf))))

def t87 : BT := .nd t85 [6,e,w39,g,c,w23,b,a] t86

def t88 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,o,k,d,b,a] .lf) [6,e,f,841058882,c,d,b,a] (.nd .lf [6,e,f,841058882,c,h,b,a] .lf)) [6,e,f,841124674,c,d,b,a] (.nd (.nd .lf [6,e,f,w9,c,d,b,a] .lf) [6,e,f,w9,c,h,b,a] .lf)) [6,e,f,w95,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,874515042,c,d,b,a] .lf) [6,e,f,w74,c,d,b,a] .lf) [6,e,f,924961402,c,d,b,a] (.nd (.nd .lf [6,e,f,v,c,d,b,a] .lf) [6,e,f,939393024,g,c,d,b] .lf)))

def t89 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,941689410,c,d,b,a] .lf) [6,e,f,941722368,c,d,b,a] (.nd .lf [6,e,f,w102,c,d,b,a] .lf)) [6,e,f,w102,c,h,b,a] (.nd (.nd .lf [6,e,f,w102,k,d,b,a] .lf) [6,e,f,w77,w32,d,b,a] .lf)) [6,e,f,w77,c,w34,b,a] (.nd (.nd (.nd .lf [6,e,f,w77,c,d,b,a] .lf) [6,e,f,w77,c,h,b,a] .lf) [6,e,f,w77,k,d,b,a] (.nd (.nd .lf [6,e,f,941755202,c,d,b,a] .lf) [6,e,f,941820738,c,d,b,a] .lf)))

def t90 : BT := .nd t88 [6,e,f,941623362,c,d,b,a] t89

def t91 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,941853506,c,d,b,a] .lf) [6,e,f,950119270,c,d,b,a] (.nd .lf [6,e,f,950872679,c,d,b,a] .lf)) [6,e,f,950905703,c,d,b,a] (.nd (.nd .lf [6,e,f,950938375,c,d,b,a] .lf) [6,e,f,950938471,c,d,b,a] .lf)) [6,e,f,975276866,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,975276866,c,h,b,a] .lf) [6,e,f,w46,s,d,b,a] .lf) [6,e,f,975308800,c,d,b,a] (.nd (.nd .lf [6,e,f,975308800,c,d,b,w25] .lf) [6,e,f,w90,w42,d,b,a] .lf))) [6,e,f,w90,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,w90,c,h,b,a] .lf) [6,e,f,w90,k,d,b,a] .lf) [6,e,f,975309378,c,d,b,a] (.nd (.nd .lf [6,e,f,975309570,c,d,b,a] .lf) [6,e,f,975309634,c,d,b,a] .lf)) [6,e,f,975341826,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,975342338,c,d,b,a] .lf) [6,e,f,975374914,c,d,b,a] .lf) [6,e,f,975407170,c,d,b,a] (.nd (.nd .lf [6,e,f,975407170,c,h,b,a] .lf) [6,e,f,975407362,c,d,b,a] .lf))))

def t92 : BT := .nd t90 [6,e,f,941853442,c,d,b,a] t91

def t93 : BT := .nd t87 [6,e,f,o,s,d,b,a] t92

def t94 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,w69,c,w23,b,a] .lf) [6,e,f,w69,c,d,b,a] (.nd .lf [6,e,f,w69,c,d,w31,a] .lf)) [6,e,f,w69,c,h,b,a] (.nd (.nd .lf [6,e,f,w69,k,d,b,a] .lf) [6,e,f,975407874,c,d,b,a] .lf)) [6,e,f,975407936,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,g,w89,c,d,b] .lf) [6,e,f,g,1073610752,c,d,b] .lf) [6,e,f,g,2008940544,c,d,b] (.nd (.nd .lf [6,e,f,g,2143158272,c,d,b] .lf) [6,e,f,g,w109,c,b,a] .lf)))

def t95 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,g,2689077312,d,b,a] .lf) [6,e,f,g,w11,d,b,a] (.nd .lf [6,e,f,g,w11,h,b,a] .lf)) [6,e,f,g,2689077840,d,b,a] (.nd (.nd .lf [6,e,f,g,w93,d,b,a] .lf) [6,e,f,g,w93,h,b,a] .lf)) [6,e,f,g,2756186720,d,b,a] (.nd (.nd (.nd .lf [6,e,f,g,2806633080,d,b,a] .lf) [6,e,f,g,w18,w14,d,w3] .lf) [6,e,f,g,2818703232,c,d,a] (.nd (.nd .lf [6,e,f,g,2819166720,d,b,a] .lf) [6,e,f,g,2819166720,d,w26,a] .lf)))

def t96 : BT := .nd t94 [6,e,f,g,2684883520,d,b,a] t95

def t97 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,g,w48,d,b,a] .lf) [6,e,f,g,w48,d,a,w3] (.nd .lf [6,e,f,g,w48,h,b,a] .lf)) [6,e,f,g,2819166800,d,b,a] (.nd (.nd .lf [6,e,f,g,2819215968,d,b,a] .lf) [6,e,f,g,2823294976,d,b,a] .lf)) [6,e,f,g,2823294976,d,b,w25] (.nd (.nd (.nd .lf [6,e,f,g,2823294992,d,b,a] .lf) [6,e,f,g,w42,d,b,a] .lf) [6,e,f,g,w42,d,b,w3] (.nd (.nd .lf [6,e,f,g,w42,h,b,a] .lf) [6,e,f,g,w32,w34,b,a] .lf))) [6,e,f,g,w32,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,g,w32,h,b,a] .lf) [6,e,f,g,2823295504,d,b,a] .lf) [6,e,f,g,2823295552,d,b,a] (.nd (.nd .lf [6,e,f,g,2823295568,d,b,a] .lf) [6,e,f,g,2823360528,d,b,a] .lf)) [6,e,f,g,2823360592,d,b,a] (.nd (.nd (.nd .lf [6,e,f,g,2823360592,h,b,a] .lf) [6,e,f,g,w33,w23,b,a] .lf) [6,e,f,g,w33,d,b,a] (.nd (.nd .lf [6,e,f,g,w33,h,b,a] .lf) [6,e,f,g,2823361040,d,b,a] .lf))))

def t98 : BT := .nd t96 [6,e,f,g,2819166736,d,b,a] t97

def t99 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,g,c,2952658944,d,b] .lf) [6,e,f,g,c,w17,d,w16] (.nd .lf [6,e,f,g,c,q,w29,a] .lf)) [6,e,f,g,c,q,d,a] (.nd (.nd .lf [6,e,f,g,c,q,d,w101] .lf) [6,e,f,g,c,q,w24,a] .lf)) [6,e,f,g,c,q,w105,a] (.nd (.nd (.nd .lf [6,e,f,g,c,q,h,a] .lf) [6,e,f,g,c,q,h,w101] .lf) [6,e,f,g,c,3221356416,d,a] (.nd (.nd .lf [6,e,f,g,c,3231726694,b,a] .lf) [6,e,f,g,c,w34,b,a] .lf))) [6,e,f,g,c,3236969542,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,g,c,3236969574,b,a] .lf) [6,e,f,g,c,3299884070,b,a] .lf) [6,e,f,g,c,w23,b,a] (.nd (.nd .lf [6,e,f,g,c,w23,b,w25] .lf) [6,e,f,g,c,3304078342,b,a] .lf)) [6,e,f,g,c,3304078374,b,a] (.nd (.nd (.nd .lf [6,e,f,g,c,3304078400,b,a] .lf) [6,e,f,g,c,3304078402,b,a] .lf) [6,e,f,g,c,3304078432,b,a] (.nd (.nd .lf [6,e,f,g,c,3304078436,b,a] .lf) [6,e,f,g,c,d,3355573632,a] .lf))))

def t100 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,g,c,d,3624009088,a] .lf) [6,e,f,g,c,d,3892444672,a] (.nd .lf [6,e,f,g,c,d,4026007552,b] .lf)) [6,e,f,g,c,d,4026662400,a] (.nd (.nd .lf [6,e,f,g,c,d,w94,b] .lf) [6,e,f,g,c,d,4160879616,a] .lf)) [6,e,f,g,c,d,4160880384,a] (.nd (.nd (.nd .lf [6,e,f,g,c,d,b,a] .lf) [6,e,f,g,c,d,b,4294838272] .lf) [6,e,f,g,c,d,b,4294840320] (.nd (.nd .lf [6,e,f,g,c,d,b,4294844416] .lf) [6,e,f,g,c,d,b,w25] .lf))) [6,e,f,g,c,d,b,4294866048] (.nd (.nd (.nd (.nd .lf [6,e,f,g,c,d,b,4294897024] .lf) [6,e,f,g,c,d,b,4294901760] .lf) [6,e,f,g,c,d,b,4294934528] (.nd (.nd .lf [6,e,f,g,c,d,b,w16] .lf) [6,e,f,g,c,d,b,4294958464] .lf)) [6,e,f,g,c,d,b,w101] (.nd (.nd (.nd .lf [6,e,f,g,c,d,4161404800,a] .lf) [6,e,f,g,c,d,4161666945,a] .lf) [6,e,f,g,c,d,4161798017,a] (.nd (.nd .lf [6,e,f,g,c,d,4162977664,a] .lf) [6,e,f,g,c,d,4169269120,a] .lf))))

def t101 : BT := .nd t99 [6,e,f,g,c,d,3355574144,a] t100

def t102 : BT := .nd t98 [6,e,f,g,2823361088,d,b,a] t101

def t103 : BT := .nd t93 [6,e,f,w69,w33,d,b,a] t102

def t104 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,g,c,d,4194434944,a] .lf) [6,e,f,g,c,d,4194566016,a] (.nd .lf [6,e,f,g,c,d,w31,a] .lf)) [6,e,f,g,c,d,4205838208,a] (.nd (.nd .lf [6,e,f,g,c,d,4212129664,a] .lf) [6,e,f,g,c,d,4227989376,a] .lf)) [6,e,f,g,c,d,w19,a] (.nd (.nd (.nd .lf [6,e,f,g,c,d,4280549248,a] .lf) [6,e,f,g,c,d,4287496064,a] .lf) [6,e,f,g,c,d,4290248576,a] (.nd (.nd .lf [6,e,f,g,c,3304078463,b,a] .lf) [6,e,f,g,c,3304094950,b,a] .lf)))

def t105 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,g,c,3304143974,b,a] .lf) [6,e,f,g,c,w49,b,a] (.nd .lf [6,e,f,g,c,3304176742,b,a] .lf)) [6,e,f,g,c,w24,b,a] (.nd (.nd .lf [6,e,f,g,c,w24,b,w16] .lf) [6,e,f,g,c,3304193142,b,a] .lf)) [6,e,f,g,c,3304193150,b,a] (.nd (.nd (.nd .lf [6,e,f,g,c,3304602742,b,a] .lf) [6,e,f,g,c,3320872062,b,a] .lf) [6,e,f,g,c,3320872190,b,a] (.nd (.nd .lf [6,e,f,g,c,3337632870,b,a] .lf) [6,e,f,g,c,w50,b,a] .lf)))

def t106 : BT := .nd t104 [6,e,f,g,c,3304094975,b,a] t105

def t107 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,g,c,3337747558,b,a] .lf) [6,e,f,g,c,w35,b,a] (.nd .lf [6,e,f,g,c,w35,w19,a] .lf)) [6,e,f,g,c,3354410110,b,a] (.nd (.nd .lf [6,e,f,g,c,3354459246,b,a] .lf) [6,e,f,g,c,3354475638,b,a] .lf)) [6,e,f,g,c,3354508390,b,a] (.nd (.nd (.nd .lf [6,e,f,g,c,3354524672,b,a] .lf) [6,e,f,g,c,w113,b,a] .lf) [6,e,f,g,c,3354524792,b,a] (.nd (.nd .lf [6,e,f,g,c,h,3892444672,a] .lf) [6,e,f,g,c,h,4026007552,b] .lf))) [6,e,f,g,c,h,4026662400,a] (.nd (.nd (.nd (.nd .lf [6,e,f,g,c,h,w94,b] .lf) [6,e,f,g,c,h,4160879616,a] .lf) [6,e,f,g,c,h,4160880384,a] (.nd (.nd .lf [6,e,f,g,c,h,b,a] .lf) [6,e,f,g,c,h,b,w25] .lf)) [6,e,f,g,c,h,b,w16] (.nd (.nd (.nd .lf [6,e,f,g,c,h,b,w101] .lf) [6,e,f,g,c,h,4161798017,a] .lf) [6,e,f,g,c,h,w26,a] (.nd (.nd .lf [6,e,f,g,c,h,w31,a] .lf) [6,e,f,g,c,h,w19,a] .lf))))

def t108 : BT := .nd t106 [6,e,f,g,c,3337731190,b,a] t107

def t109 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,g,w61,d,b,a] .lf) [6,e,f,g,w61,h,b,a] (.nd .lf [6,e,f,g,2823361151,d,b,a] .lf)) [6,e,f,g,2823363152,d,b,a] (.nd (.nd .lf [6,e,f,g,2823369296,d,b,a] .lf) [6,e,f,g,2823369333,d,b,a] .lf)) [6,e,f,g,2823393872,d,b,a] (.nd (.nd (.nd .lf [6,e,f,g,2823396178,d,b,a] .lf) [6,e,f,g,w36,d,b,a] .lf) [6,e,f,g,w36,d,b,w16] (.nd (.nd .lf [6,e,f,g,w36,w24,b,a] .lf) [6,e,f,g,w36,h,b,a] .lf))) [6,e,f,g,2823410288,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,g,2823410296,d,b,a] .lf) [6,e,f,g,2823410649,d,b,a] .lf) [6,e,f,g,2825458256,d,b,a] (.nd (.nd .lf [6,e,f,g,s,d,b,a] .lf) [6,e,f,g,s,h,b,a] .lf)) [6,e,f,g,2831749712,d,b,a] (.nd (.nd (.nd .lf [6,e,f,g,w37,d,b,a] .lf) [6,e,f,g,w37,h,b,a] .lf) [6,e,f,g,w110,d,b,a] (.nd (.nd .lf [6,e,f,g,w110,b,a] .lf) [6,e,f,g,2856915536,d,b,a] .lf))))

def t110 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,g,w51,w50,b,a] .lf) [6,e,f,g,w51,h,b,a] (.nd .lf [6,e,f,g,2856948336,d,b,a] .lf)) [6,e,f,g,2856964688,d,b,a] (.nd (.nd .lf [6,e,f,g,w73,d,b,a] .lf) [6,e,f,g,w73,h,b,a] .lf)) [6,e,f,g,2859143762,d,b,a] (.nd (.nd (.nd .lf [6,e,f,g,2859178834,d,b,a] .lf) [6,e,f,g,2873741912,d,b,a] .lf) [6,e,f,g,2873873368,d,b,a] (.nd (.nd .lf [6,e,f,g,2890469968,d,b,a] .lf) [6,e,f,g,w52,d,b,a] .lf))) [6,e,f,g,w52,h,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,g,2890519152,d,b,a] .lf) [6,e,f,g,w111,d,b,a] .lf) [6,e,f,g,2898866804,d,b,a] (.nd (.nd .lf [6,e,f,g,2902004342,d,b,a] .lf) [6,e,f,g,2907263608,d,b,a] .lf)) [6,e,f,g,2924057200,d,b,a] (.nd (.nd (.nd .lf [6,e,f,g,2936656504,d,b,a] .lf) [6,e,f,g,2940735584,d,b,a] .lf) [6,e,f,g,w38,d,b,a] (.nd (.nd .lf [6,e,f,g,w38,d,w19,a] .lf) [6,e,f,g,w38,w35,b,a] .lf))))

def t111 : BT := .nd t109 [6,e,f,g,w51,d,b,a] t110

def t112 : BT := .nd t108 [6,e,f,g,c,3841473638,b,a] t111

def t113 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,g,2940801648,d,b,a] .lf) [6,e,f,g,2940801656,d,b,a] (.nd .lf [6,e,f,g,2940834384,d,b,a] .lf)) [6,e,f,g,2940850296,d,b,a] (.nd (.nd .lf [6,e,f,g,2940850688,d,b,a] .lf) [6,e,f,g,2940850768,d,b,a] .lf)) [6,e,f,g,2940850776,d,b,a] (.nd (.nd (.nd .lf [6,e,f,g,k,q,d,a] .lf) [6,e,f,g,k,q,h,a] .lf) [6,e,f,g,k,w34,b,a] (.nd (.nd .lf [6,e,f,g,k,w23,b,a] .lf) [6,e,f,g,k,d,3892444672,a] .lf)))

def t114 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,g,k,d,b,a] .lf) [6,e,f,g,k,d,b,w25] (.nd .lf [6,e,f,g,k,d,b,w16] .lf)) [6,e,f,g,k,d,w26,a] (.nd (.nd .lf [6,e,f,g,k,d,w31,a] .lf) [6,e,f,g,k,d,w19,a] .lf)) [6,e,f,g,k,w49,b,a] (.nd (.nd (.nd .lf [6,e,f,g,k,w24,b,a] .lf) [6,e,f,g,k,w50,b,a] .lf) [6,e,f,g,k,w35,b,a] (.nd (.nd .lf [6,e,f,g,k,h,b,a] .lf) [6,e,f,g,w30,d,b,a] .lf)))

def t115 : BT := .nd t113 [6,e,f,g,k,d,4026007552,b] t114

def t116 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,g,2949247612,d,b,a] .lf) [6,e,f,w91,c,d,b,a] (.nd .lf [6,e,f,w91,c,w49,b,a] .lf)) [6,e,f,w91,c,h,b,a] (.nd (.nd .lf [6,e,f,w91,k,d,b,a] .lf) [6,e,f,w96,c,d,b,a] .lf)) [6,e,f,w96,c,h,b,a] (.nd (.nd (.nd .lf [6,e,f,w96,w61,d,b,a] .lf) [6,e,f,w96,k,d,b,a] .lf) [6,e,f,975407986,c,d,b,a] (.nd (.nd .lf [6,e,f,975407999,c,d,b,a] .lf) [6,e,f,975412050,c,d,b,a] .lf))) [6,e,f,w97,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,w97,c,h,b,a] .lf) [6,e,f,w97,k,d,b,a] .lf) [6,e,f,975416162,c,d,b,a] (.nd (.nd .lf [6,e,f,975416167,c,d,b,a] .lf) [6,e,f,w78,c,d,b,a] .lf)) [6,e,f,w78,c,d,b,w16] (.nd (.nd (.nd .lf [6,e,f,w78,c,w24,b,a] .lf) [6,e,f,w78,c,h,b,a] .lf) [6,e,f,w78,w36,d,b,a] (.nd (.nd .lf [6,e,f,w78,k,d,b,a] .lf) [6,e,f,975424338,c,d,b,a] .lf))))

def t117 : BT := .nd t115 [6,e,f,g,2944078426,d,b,a] t116

def t118 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,975424378,c,d,b,a] .lf) [6,e,f,975424450,c,d,b,a] (.nd .lf [6,e,f,975424475,c,d,b,a] .lf)) [6,e,f,975432514,c,d,b,a] (.nd (.nd .lf [6,e,f,w103,c,d,b,a] .lf) [6,e,f,w103,c,h,b,a] .lf)) [6,e,f,w103,k,d,b,a] (.nd (.nd (.nd .lf [6,e,f,975932242,c,d,b,a] .lf) [6,e,f,975932258,c,d,b,a] .lf) [6,e,f,975932258,k,d,b,a] (.nd (.nd .lf [6,e,f,975940418,c,d,b,a] .lf) [6,e,f,976194371,c,d,b,a] .lf))) [6,e,f,976194499,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,976194499,c,h,b,a] .lf) [6,e,f,983796546,c,d,b,a] .lf) [6,e,f,w79,c,d,b,a] (.nd (.nd .lf [6,e,f,w79,c,h,b,a] .lf) [6,e,f,w79,w37,d,b,a] .lf)) [6,e,f,w79,k,d,b,a] (.nd (.nd (.nd .lf [6,e,f,984066919,c,d,b,a] .lf) [6,e,f,984329062,c,d,b,a] .lf) [6,e,f,984492134,c,d,b,a] (.nd (.nd .lf [6,e,f,984492647,c,d,b,a] .lf) [6,e,f,w98,c,d,b,a] .lf))))

def t119 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,w98,c,h,b,a] .lf) [6,e,f,w98,k,d,b,a] (.nd .lf [6,e,f,984583010,c,d,b,a] .lf)) [6,e,f,984583015,c,d,b,a] (.nd (.nd .lf [6,e,f,984591104,c,d,b,a] .lf) [6,e,f,984591170,c,d,b,a] .lf)) [6,e,f,984591175,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,984591205,c,d,b,a] .lf) [6,e,f,984591206,c,d,b,a] .lf) [6,e,f,l,w89,c,d,b] (.nd (.nd .lf [6,e,f,l,w109,c,b,a] .lf) [6,e,f,l,w11,d,b,a] .lf))) [6,e,f,l,w48,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,l,w42,d,b,a] .lf) [6,e,f,l,w32,d,b,a] .lf) [6,e,f,l,w33,d,b,a] (.nd (.nd .lf [6,e,f,l,2823361088,d,b,a] .lf) [6,e,f,l,c,q,d,a] .lf)) [6,e,f,l,c,q,h,a] (.nd (.nd (.nd .lf [6,e,f,l,c,3231726694,b,a] .lf) [6,e,f,l,c,w34,b,a] .lf) [6,e,f,l,c,w23,b,a] (.nd (.nd .lf [6,e,f,l,c,d,b,a] .lf) [6,e,f,l,c,d,b,w25] .lf))))

def t120 : BT := .nd t118 [6,e,f,w98,c,d,w26,a] t119

def t121 : BT := .nd t117 [6,e,f,975424354,c,d,b,a] t120

def t122 : BT := .nd t112 [6,e,f,g,w38,h,b,a] t121

def t123 : BT := .nd t103 [6,e,f,g,c,d,w26,a] t122

def t124 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,l,c,d,w26,a] .lf) [6,e,f,l,c,d,w31,a] (.nd .lf [6,e,f,l,c,d,4205838208,a] .lf)) [6,e,f,l,c,d,w19,a] (.nd (.nd .lf [6,e,f,l,c,w49,b,a] .lf) [6,e,f,l,c,w24,b,a] .lf)) [6,e,f,l,c,3320872190,b,a] (.nd (.nd (.nd .lf [6,e,f,l,c,w50,b,a] .lf) [6,e,f,l,c,w35,b,a] .lf) [6,e,f,l,c,h,b,a] (.nd (.nd .lf [6,e,f,l,w61,d,b,a] .lf) [6,e,f,l,w36,d,b,a] .lf)))

def t125 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,l,w37,d,b,a] .lf) [6,e,f,l,w110,d,b,a] (.nd .lf [6,e,f,l,w51,d,b,a] .lf)) [6,e,f,l,2856948336,d,b,a] (.nd (.nd .lf [6,e,f,l,w52,d,b,a] .lf) [6,e,f,l,w38,d,b,a] .lf)) [6,e,f,l,k,d,b,a] (.nd (.nd (.nd .lf [6,e,f,l,k,h,b,a] .lf) [6,e,f,984591223,c,d,b,a] .lf) [6,e,f,984607591,c,d,b,a] (.nd (.nd .lf [6,e,f,992201562,c,d,b,a] .lf) [6,e,f,992201690,c,d,b,a] .lf)))

def t126 : BT := .nd t124 [6,e,f,l,s,d,b,a] t125

def t127 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,992971586,c,d,b,a] .lf) [6,e,f,992971611,c,d,b,a] (.nd .lf [6,e,f,w99,c,d,b,a] .lf)) [6,e,f,w99,c,h,b,a] (.nd (.nd .lf [6,e,f,w99,k,d,b,a] .lf) [6,e,f,1001384959,c,d,b,a] .lf)) [6,e,f,1008847714,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,1042516802,c,d,b,a] .lf) [6,e,f,w86,c,d,b,a] .lf) [6,e,f,w86,c,h,b,a] (.nd (.nd .lf [6,e,f,w86,w52,d,b,a] .lf) [6,e,f,w86,k,d,b,a] .lf))) [6,e,f,1042516850,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,1042533218,c,d,b,a] .lf) [6,e,f,1050913638,c,d,b,a] .lf) [6,e,f,1051700071,c,d,b,a] (.nd (.nd .lf [6,e,f,1059179386,c,d,b,a] .lf) [6,e,f,1059194978,c,d,b,a] .lf)) [6,e,f,w63,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,w63,c,d,w19,a] .lf) [6,e,f,w63,c,w35,b,a] .lf) [6,e,f,w63,c,h,b,a] (.nd (.nd .lf [6,e,f,w63,w38,d,b,a] .lf) [6,e,f,w63,k,d,b,a] .lf))))

def t128 : BT := .nd t126 [6,e,f,992463819,c,d,b,a] t127

def t129 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,1059294050,c,d,b,a] .lf) [6,e,f,1059294074,c,d,b,a] (.nd .lf [6,e,f,1059309690,c,d,b,a] .lf)) [6,e,f,1059310336,c,d,b,a] (.nd (.nd .lf [6,e,f,1059310402,c,d,b,a] .lf) [6,e,f,1059310426,c,d,b,a] .lf)) [6,e,f,1059310442,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,1059310456,c,d,b,a] .lf) [6,e,f,j,w89,c,d,b] .lf) [6,e,f,j,w11,d,b,a] (.nd (.nd .lf [6,e,f,j,w48,d,b,a] .lf) [6,e,f,j,w42,d,b,a] .lf)))

def t130 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,j,w33,d,b,a] .lf) [6,e,f,j,c,q,d,a] (.nd .lf [6,e,f,j,c,q,h,a] .lf)) [6,e,f,j,c,w34,b,a] (.nd (.nd .lf [6,e,f,j,c,w23,b,a] .lf) [6,e,f,j,c,d,4160880384,a] .lf)) [6,e,f,j,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,j,c,d,b,w25] .lf) [6,e,f,j,c,d,b,w16] .lf) [6,e,f,j,c,d,w26,a] (.nd (.nd .lf [6,e,f,j,c,d,w31,a] .lf) [6,e,f,j,c,d,w19,a] .lf)))

def t131 : BT := .nd t129 [6,e,f,j,w32,d,b,a] t130

def t132 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,f,j,c,w49,b,a] .lf) [6,e,f,j,c,w24,b,a] (.nd .lf [6,e,f,j,c,w50,b,a] .lf)) [6,e,f,j,c,w35,b,a] (.nd (.nd .lf [6,e,f,j,c,h,b,a] .lf) [6,e,f,j,w61,d,b,a] .lf)) [6,e,f,j,w36,d,b,a] (.nd (.nd (.nd .lf [6,e,f,j,s,d,b,a] .lf) [6,e,f,j,w37,d,b,a] .lf) [6,e,f,j,w51,d,b,a] (.nd (.nd .lf [6,e,f,j,w52,d,b,a] .lf) [6,e,f,j,w111,d,b,a] .lf))) [6,e,f,j,w38,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,f,j,k,d,b,a] .lf) [6,e,f,j,k,h,b,a] .lf) [6,e,f,1059318650,c,d,b,a] (.nd (.nd .lf [6,e,f,1059834746,c,d,b,a] .lf) [6,e,f,1060097019,c,d,b,a] .lf)) [6,e,f,1067707262,c,d,b,a] (.nd (.nd (.nd .lf [6,e,f,w89,r,c,d,b] .lf) [6,e,f,1068469058,c,d,b,a] .lf) [6,e,f,1068477287,c,d,b,a] (.nd (.nd .lf [6,e,f,1068485498,c,d,b,a] .lf) [6,e,f,r,c,d,b,a] .lf))))

def t133 : BT := .nd t131 [6,e,f,j,c,d,4280549248,a] t132

def t134 : BT := .nd t128 [6,e,f,1059294034,c,d,b,a] t133

def t135 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,r,k,d,b,a] .lf) [6,e,f,x,s,d,b,a] (.nd .lf [6,e,f,2149587010,c,d,b,a] .lf)) [6,e,f,w109,c,b,a] (.nd (.nd .lf [6,e,f,w48,3123419970,d,b,a] .lf) [6,e,f,2820741698,c,d,b,a] .lf)) [6,e,f,w14,w60,d,b,a] (.nd (.nd (.nd .lf [6,e,f,c,3122891586,d,b,a] .lf) [6,e,f,c,w60,d,b,a] .lf) [6,e,f,c,w60,d,a,w3] (.nd (.nd .lf [6,e,f,c,w60,h,b,a] .lf) [6,e,f,c,3122895698,d,b,a] .lf)))

def t136 : BT := (.nd (.nd (.nd (.nd .lf [6,e,f,c,3122912066,d,b,a] .lf) [6,e,f,c,3123419970,d,b,a] (.nd .lf [6,e,f,c,u,d,w31,a] .lf)) [6,e,f,c,3132078951,d,b,a] (.nd (.nd .lf [6,e,f,c,3206798202,d,b,a] .lf) [6,e,f,s,d,b,4162977730,a] .lf)) [6,e,f,s,d,b,w58,a] (.nd (.nd (.nd .lf [6,e,f,k,w60,d,b,a] .lf) [6,e,f,k,3122912066,d,b,a] .lf) [6,e,f,w60,d,y,b,a] (.nd (.nd .lf [6,e,814490239,g,c,d,b,a] .lf) [6,e,814492261,g,c,d,b,a] .lf)))

def t137 : BT := .nd t135 [6,e,f,c,3122903874,d,b,a] t136

def t138 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,w62,g,c,d,b,a] .lf) [6,e,w62,g,c,w49,b,a] (.nd .lf [6,e,w62,g,c,h,b,a] .lf)) [6,e,w62,g,k,d,b,a] (.nd (.nd .lf [6,e,w62,w91,c,d,b,a] .lf) [6,e,w62,l,c,d,b,a] .lf)) [6,e,w62,984591223,c,d,b,a] (.nd (.nd (.nd .lf [6,e,w62,j,c,d,b,a] .lf) [6,e,814559861,g,c,d,b,a] .lf) [6,e,814588517,g,c,d,b,a] (.nd (.nd .lf [6,e,814590823,g,c,d,b,a] .lf) [6,e,w44,g,c,d,b,a] .lf))) [6,e,w44,g,c,d,b,w16] (.nd (.nd (.nd (.nd .lf [6,e,w44,g,c,w24,b,a] .lf) [6,e,w44,g,c,h,b,a] .lf) [6,e,w44,g,w36,d,b,a] (.nd (.nd .lf [6,e,w44,g,k,d,b,a] .lf) [6,e,w44,w78,c,d,b,a] .lf)) [6,e,w44,l,c,d,b,a] (.nd (.nd (.nd .lf [6,e,w44,984607591,c,d,b,a] .lf) [6,e,w44,j,c,d,b,a] .lf) [6,e,814604917,g,c,d,b,a] (.nd (.nd .lf [6,e,814604925,g,c,d,b,a] .lf) [6,e,814605309,g,c,d,b,a] .lf))))

def t139 : BT := .nd t137 [6,e,814555749,g,c,d,b,a] t138

def t140 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,816578560,o,c,d,b,a] .lf) [6,e,816587365,g,c,d,b,a] (.nd .lf [6,e,o,o,c,d,b,a] .lf)) [6,e,o,i,c,d,b,a] (.nd (.nd .lf [6,e,o,v,c,d,b,a] .lf) [6,e,o,w71,c,d,b,a] .lf)) [6,e,o,w46,c,d,b,a] (.nd (.nd (.nd .lf [6,e,o,g,c,d,b,a] .lf) [6,e,o,g,c,h,b,a] .lf) [6,e,o,g,s,d,b,a] (.nd (.nd .lf [6,e,o,g,k,d,b,a] .lf) [6,e,o,l,c,d,b,a] .lf))) [6,e,o,w2,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,o,w2,c,b,a] .lf) [6,e,o,j,c,d,b,a] .lf) [6,e,o,x,c,d,b,a] (.nd (.nd .lf [6,e,o,x,d,b,a] .lf) [6,e,o,w8,c,d,b,a] .lf)) [6,e,o,w18,c,d,b,a] (.nd (.nd (.nd .lf [6,e,o,w14,c,d,b,a] .lf) [6,e,o,c,c,d,b,a] .lf) [6,e,o,c,s,d,b,a] (.nd (.nd .lf [6,e,o,c,k,d,b,a] .lf) [6,e,o,c,w22,d,b,a] .lf))))

def t141 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,o,c,u,d,b,a] .lf) [6,e,o,c,w17,d,b,a] (.nd .lf [6,e,o,c,w29,d,b,a] .lf)) [6,e,o,c,w29,b,a] (.nd (.nd .lf [6,e,o,c,d,d,b,a] .lf) [6,e,o,c,d,w6,b,a] .lf)) [6,e,o,c,d,h,b,a] (.nd (.nd (.nd .lf [6,e,o,c,d,3478377880,b,a] .lf) [6,e,o,c,d,t,b,a] .lf) [6,e,o,c,d,y,b,a] (.nd (.nd .lf [6,e,o,c,d,w10,b,a] .lf) [6,e,o,c,d,w81,b,a] .lf))) [6,e,o,c,d,b,b,a] (.nd (.nd (.nd (.nd .lf [6,e,o,c,d,b,4162977730,a] .lf) [6,e,o,c,d,b,w72,a] .lf) [6,e,o,c,d,b,w64,a] (.nd (.nd .lf [6,e,o,c,d,b,4172152807,a] .lf) [6,e,o,c,d,b,z,a] .lf)) [6,e,o,c,d,b,w58,a] (.nd (.nd (.nd .lf [6,e,o,c,d,b,w65,a] .lf) [6,e,o,c,d,b,w82,a] .lf) [6,e,o,c,d,b,w59,a] (.nd (.nd .lf [6,e,o,c,d,b,4292868029,a] .lf) [6,e,o,c,d,b,a] .lf))))

def t142 : BT := .nd t140 [6,e,o,c,3102554743,d,b,a] t141

def t143 : BT := .nd t139 [6,e,814612479,l,c,d,b,a] t142

def t144 : BT := .nd t134 [6,e,f,r,c,h,b,a] t143

def t145 : BT := (.nd (.nd (.nd (.nd .lf [6,e,o,c,d,b,a,4294838338] .lf) [6,e,o,c,d,b,a,w83] (.nd .lf [6,e,o,c,d,b,a,4294847079] .lf)) [6,e,o,c,d,b,a,w41] (.nd (.nd .lf [6,e,o,c,d,b,a,w84] .lf) [6,e,o,c,d,b,a,w85] .lf)) [6,e,o,c,d,b,a,w66] (.nd (.nd (.nd .lf [6,e,o,c,d,b,a,w3] .lf) [6,e,o,c,h,b,a] .lf) [6,e,o,s,d,b,a] (.nd (.nd .lf [6,e,o,k,d,b,a] .lf) [6,e,831283965,g,c,d,b,a] .lf)))

def t146 : BT := (.nd (.nd (.nd (.nd .lf [6,e,848044645,g,c,d,b,a] .lf) [6,e,w68,g,c,d,b,a] (.nd .lf [6,e,w68,g,c,w50,b,a] .lf)) [6,e,w68,g,c,h,b,a] (.nd (.nd .lf [6,e,w68,g,w51,d,b,a] .lf) [6,e,w68,g,k,d,b,a] .lf)) [6,e,w68,l,c,d,b,a] (.nd (.nd (.nd .lf [6,e,w68,j,c,d,b,a] .lf) [6,e,848142965,g,c,d,b,a] .lf) [6,e,848159333,g,c,d,b,a] (.nd (.nd .lf [6,e,w9,g,c,d,b,a] .lf) [6,e,w9,g,c,h,b,a] .lf)))

def t147 : BT := .nd t145 [6,e,841058882,i,c,d,b,a] t146

def t148 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,w9,c,d,b,a] .lf) [6,e,w9,c,h,b,a] (.nd .lf [6,e,850272871,g,c,d,b,a] .lf)) [6,e,w95,g,c,d,b,a] (.nd (.nd .lf [6,e,w95,x,c,d,b,a] .lf) [6,e,w95,x,d,b,a] .lf)) [6,e,w95,c,d,b,a] (.nd (.nd (.nd .lf [6,e,864936573,g,c,d,b,a] .lf) [6,e,864952957,g,c,d,b,a] .lf) [6,e,865002477,g,c,d,b,a] (.nd (.nd .lf [6,e,w54,g,c,d,b,a] .lf) [6,e,w54,g,c,h,b,a] .lf))) [6,e,w54,g,w52,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,w54,g,k,d,b,a] .lf) [6,e,w54,l,c,d,b,a] .lf) [6,e,w54,w86,c,d,b,a] (.nd (.nd .lf [6,e,w54,1051700071,c,d,b,a] .lf) [6,e,w54,j,c,d,b,a] .lf)) [6,e,881664629,g,c,d,b,a] (.nd (.nd (.nd .lf [6,e,881713765,g,c,d,b,a] .lf) [6,e,w74,g,c,d,b,a] .lf) [6,e,w74,j,c,d,b,a] (.nd (.nd .lf [6,e,w74,c,d,b,a] .lf) [6,e,898392701,g,c,d,b,a] .lf))))

def t149 : BT := .nd t147 [6,e,w9,c,d,h,b,a] t148

def t150 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,w114,l,c,d,b,a] .lf) [6,e,w114,r,c,d,b,a] (.nd .lf [6,e,931930212,g,c,d,b,a] .lf)) [6,e,w27,g,c,d,b,a] (.nd (.nd .lf [6,e,w27,g,c,d,w19,a] .lf) [6,e,w27,g,c,w35,b,a] .lf)) [6,e,w27,g,c,h,b,a] (.nd (.nd (.nd .lf [6,e,w27,g,w38,d,b,a] .lf) [6,e,w27,g,k,d,b,a] .lf) [6,e,w27,l,c,d,b,a] (.nd (.nd .lf [6,e,w27,w63,c,d,b,a] .lf) [6,e,w27,j,c,d,b,a] .lf))) [6,e,w27,1068477287,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,931930749,g,c,d,b,a] .lf) [6,e,931979885,g,c,d,b,a] .lf) [6,e,931996277,g,c,d,b,a] (.nd (.nd .lf [6,e,932029029,g,c,d,b,a] .lf) [6,e,w106,l,c,d,b,a] .lf)) [6,e,932044924,g,c,d,b,a] (.nd (.nd (.nd .lf [6,e,932045312,g,c,d,b,a] .lf) [6,e,932045413,g,c,d,b,a] .lf) [6,e,932045432,g,c,d,b,a] (.nd (.nd .lf [6,e,i,v,c,d,b,a] .lf) [6,e,i,w102,c,d,b,a] .lf))))

def t151 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,i,w90,c,d,b,a] .lf) [6,e,i,w69,c,d,b,a] (.nd .lf [6,e,i,g,w89,c,d,b] .lf)) [6,e,i,g,w11,d,b,a] (.nd (.nd .lf [6,e,i,g,w93,d,b,a] .lf) [6,e,i,g,w48,d,b,a] .lf)) [6,e,i,g,2819166800,d,b,a] (.nd (.nd (.nd .lf [6,e,i,g,w42,d,b,a] .lf) [6,e,i,g,w32,d,b,a] .lf) [6,e,i,g,w33,d,b,a] (.nd (.nd .lf [6,e,i,g,c,q,d,a] .lf) [6,e,i,g,c,q,h,a] .lf))) [6,e,i,g,c,w34,b,a] (.nd (.nd (.nd (.nd .lf [6,e,i,g,c,w23,b,a] .lf) [6,e,i,g,c,d,4026662400,a] .lf) [6,e,i,g,c,d,w94,b] (.nd (.nd .lf [6,e,i,g,c,d,b,a] .lf) [6,e,i,g,c,d,b,w25] .lf)) [6,e,i,g,c,d,b,w16] (.nd (.nd (.nd .lf [6,e,i,g,c,d,w26,a] .lf) [6,e,i,g,c,d,w31,a] .lf) [6,e,i,g,c,d,w19,a] (.nd (.nd .lf [6,e,i,g,c,d,4287496064,a] .lf) [6,e,i,g,c,w49,b,a] .lf))))

def t152 : BT := .nd t150 [6,e,i,w77,c,d,b,a] t151

def t153 : BT := .nd t149 [6,e,915251813,g,c,d,b,a] t152

def t154 : BT := (.nd (.nd (.nd (.nd .lf [6,e,i,g,c,w50,b,a] .lf) [6,e,i,g,c,w35,b,a] (.nd .lf [6,e,i,g,c,h,b,a] .lf)) [6,e,i,g,w61,d,b,a] (.nd (.nd .lf [6,e,i,g,w36,d,b,a] .lf) [6,e,i,g,s,d,b,a] .lf)) [6,e,i,g,w37,d,b,a] (.nd (.nd (.nd .lf [6,e,i,g,w51,d,b,a] .lf) [6,e,i,g,w52,d,b,a] .lf) [6,e,i,g,2898866804,d,b,a] (.nd (.nd .lf [6,e,i,g,w38,d,b,a] .lf) [6,e,i,g,k,d,b,a] .lf)))

def t155 : BT := (.nd (.nd (.nd (.nd .lf [6,e,i,w91,c,d,b,a] .lf) [6,e,i,w96,c,d,b,a] (.nd .lf [6,e,i,w97,c,d,b,a] .lf)) [6,e,i,w78,c,d,b,a] (.nd (.nd .lf [6,e,i,975432514,c,d,b,a] .lf) [6,e,i,w103,c,d,b,a] .lf)) [6,e,i,975932242,c,d,b,a] (.nd (.nd (.nd .lf [6,e,i,w79,c,d,b,a] .lf) [6,e,i,w98,c,d,b,a] .lf) [6,e,i,l,c,d,b,a] (.nd (.nd .lf [6,e,i,l,c,h,b,a] .lf) [6,e,i,l,k,d,b,a] .lf)))

def t156 : BT := .nd t154 [6,e,i,g,k,h,b,a] t155

def t157 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,i,w86,c,d,b,a] .lf) [6,e,i,1050913638,c,d,b,a] (.nd .lf [6,e,i,w63,c,d,b,a] .lf)) [6,e,i,j,c,d,b,a] (.nd (.nd .lf [6,e,i,j,c,h,b,a] .lf) [6,e,i,j,k,d,b,a] .lf)) [6,e,i,w89,r,c,d,b] (.nd (.nd (.nd .lf [6,e,i,1068469058,c,d,b,a] .lf) [6,e,i,r,c,d,b,a] .lf) [6,e,i,r,c,h,b,a] (.nd (.nd .lf [6,e,i,r,k,d,b,a] .lf) [6,e,i,c,w60,d,b,a] .lf))) [6,e,v,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,v,c,d,b,a] .lf) [6,e,939401855,l,c,d,b,a] .lf) [6,e,g,l,w11,d,b,a] (.nd (.nd .lf [6,e,g,c,2961977957,d,b,a] .lf) [6,e,l,2009001967,c,d,b,a] .lf)) [6,e,l,w11,c,d,b,a] (.nd (.nd (.nd .lf [6,e,l,w11,d,w10,b,a] .lf) [6,e,l,w11,d,b,a] .lf) [6,e,l,c,2966172261,d,b,a] (.nd (.nd .lf [6,e,l,c,d,3841474150,b,a] .lf) [6,e,l,c,d,4035722853,b,a] .lf))))

def t158 : BT := .nd t156 [6,e,i,w99,c,d,b,a] t157

def t159 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,e,l,c,d,4110164581,b,a] .lf) [6,e,l,c,d,4110171238,b,a] (.nd .lf [6,e,l,c,d,w10,b,a] .lf)) [6,e,l,c,d,4124866301,b,a] (.nd (.nd .lf [6,e,l,c,d,w100,b,a] .lf) [6,e,l,c,h,w10,b,a] .lf)) [6,e,l,c,h,w100,b,a] (.nd (.nd (.nd .lf [6,e,l,c,3841474150,b,a] .lf) [6,e,l,c,4109385318,b,a] .lf) [6,e,l,k,d,w10,b,a] (.nd (.nd .lf [6,e,r,c,d,w10,b,a] .lf) [6,e,r,c,d,w100,b,a] .lf))) [6,e,c,2968271463,d,b,a] (.nd (.nd (.nd (.nd .lf [6,e,c,d,3478377880,b,a] .lf) [6,117555327,f,g,c,d,b,a] .lf) [6,117557368,f,g,c,d,b,a] (.nd (.nd .lf [6,117563512,f,g,c,d,b,a] .lf) [6,119537664,m,f,c,d,b,a] .lf)) [6,119652472,f,g,c,d,b,a] (.nd (.nd (.nd .lf [6,m,m,f,c,d,b,a] .lf) [6,m,w1,f,c,d,b,a] .lf) [6,m,w1,f,c,d,a] (.nd (.nd .lf [6,m,w,f,c,d,b,a] .lf) [6,m,w80,f,c,d,b,a] .lf))))

def t160 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,m,w57,f,c,d,b,a] .lf) [6,m,w4,f,c,d,b,a] (.nd .lf [6,m,f,f,c,d,b,a] .lf)) [6,m,f,o,c,d,b,a] (.nd (.nd .lf [6,m,f,i,c,d,b,a] .lf) [6,m,f,v,c,d,b,a] .lf)) [6,m,f,w71,c,d,b,a] (.nd (.nd (.nd .lf [6,m,f,w46,c,d,b,a] .lf) [6,m,f,g,c,d,b,a] .lf) [6,m,f,g,c,h,b,a] (.nd (.nd .lf [6,m,f,g,s,d,b,a] .lf) [6,m,f,g,k,d,b,a] .lf))) [6,m,f,g,w30,d,b,a] (.nd (.nd (.nd (.nd .lf [6,m,f,l,c,d,b,a] .lf) [6,m,f,w2,c,d,b,a] .lf) [6,m,f,w2,c,b,a] (.nd (.nd .lf [6,m,f,j,c,d,b,a] .lf) [6,m,f,j,c,h,b,a] .lf)) [6,m,f,x,c,d,b,a] (.nd (.nd (.nd .lf [6,m,f,x,d,b,a] .lf) [6,m,f,w8,c,d,b,a] .lf) [6,m,f,w18,c,d,b,a] (.nd (.nd .lf [6,m,f,w14,c,d,b,a] .lf) [6,m,f,c,c,d,b,a] .lf))))

def t161 : BT := .nd t159 [6,m,w70,f,c,d,b,a] t160

def t162 : BT := .nd t158 [6,e,l,c,d,4110155776,b,a] t161

def t163 : BT := .nd t153 [6,e,i,g,c,w24,b,a] t162

def t164 : BT := .nd t144 [6,e,o,c,d,b,a,a] t163

def t165 : BT := .nd t123 [6,e,f,l,c,d,b,w16] t164

def t166 : BT := .nd t82 [6,e,w4,o,c,d,b,a] t165

def t167 : BT := (.nd (.nd (.nd (.nd .lf [6,m,f,c,k,d,b,a] .lf) [6,m,f,c,w30,d,b,a] (.nd .lf [6,m,f,c,w22,d,b,a] .lf)) [6,m,f,c,u,d,b,a] (.nd (.nd .lf [6,m,f,c,w17,d,b,a] .lf) [6,m,f,c,w29,d,b,a] .lf)) [6,m,f,c,w29,b,a] (.nd (.nd (.nd .lf [6,m,f,c,d,d,b,a] .lf) [6,m,f,c,d,w6,b,a] .lf) [6,m,f,c,d,h,b,a] (.nd (.nd .lf [6,m,f,c,d,t,b,a] .lf) [6,m,f,c,d,y,b,a] .lf)))

def t168 : BT := (.nd (.nd (.nd (.nd .lf [6,m,f,c,d,w81,b,a] .lf) [6,m,f,c,d,b,b,a] (.nd .lf [6,m,f,c,d,b,4162977730,a] .lf)) [6,m,f,c,d,b,w72,a] (.nd (.nd .lf [6,m,f,c,d,b,w64,a] .lf) [6,m,f,c,d,b,4175312773,a] .lf)) [6,m,f,c,d,b,z,a] (.nd (.nd (.nd .lf [6,m,f,c,d,b,w58,a] .lf) [6,m,f,c,d,b,w65,a] .lf) [6,m,f,c,d,b,w82,a] (.nd (.nd .lf [6,m,f,c,d,b,w59,a] .lf) [6,m,f,c,d,b,4280418298,a] .lf)))

def t169 : BT := .nd t167 [6,m,f,c,d,w10,b,a] t168

def t170 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,m,f,c,d,b,a] .lf) [6,m,f,c,d,b,a,a] (.nd .lf [6,m,f,c,d,b,a,4294838338] .lf)) [6,m,f,c,d,b,a,w83] (.nd (.nd .lf [6,m,f,c,d,b,a,w41] .lf) [6,m,f,c,d,b,a,w84] .lf)) [6,m,f,c,d,b,a,w85] (.nd (.nd (.nd .lf [6,m,f,c,d,b,a,w66] .lf) [6,m,f,c,d,b,a,4294953082] .lf) [6,m,f,c,d,b,a,w3] (.nd (.nd .lf [6,m,f,c,h,b,a] .lf) [6,m,f,s,d,b,a] .lf))) [6,m,f,k,d,b,a] (.nd (.nd (.nd (.nd .lf [6,m,f,w30,d,b,a] .lf) [6,m,o,g,c,d,b,a] .lf) [6,m,o,c,d,b,a] (.nd (.nd .lf [6,m,i,g,c,d,b,a] .lf) [6,m,i,c,d,b,a] .lf)) [6,m,v,g,c,d,b,a] (.nd (.nd (.nd .lf [6,m,v,c,d,b,a] .lf) [6,m,c,d,t,b,a] .lf) [6,125943928,f,g,c,d,b,a] (.nd (.nd .lf [6,w28,w,g,c,d,b,a] .lf) [6,w28,w4,g,c,d,b,a] .lf))))

def t171 : BT := .nd t169 [6,m,f,c,d,b,4292868029,a] t170

def t172 : BT := (.nd (.nd (.nd (.nd .lf [6,w28,f,g,c,h,b,a] .lf) [6,w28,f,g,w37,d,b,a] (.nd .lf [6,w28,f,g,k,d,b,a] .lf)) [6,w28,f,g,2949247612,d,b,a] (.nd (.nd .lf [6,w28,f,w79,c,d,b,a] .lf) [6,w28,f,l,c,d,b,a] .lf)) [6,w28,f,j,c,d,b,a] (.nd (.nd (.nd .lf [6,w28,f,1067707262,c,d,b,a] .lf) [6,w28,i,g,c,d,b,a] .lf) [6,w28,i,g,c,h,b,a] (.nd (.nd .lf [6,w7,f,g,c,d,b,a] .lf) [6,w7,f,g,c,b,a] .lf)))

def t173 : BT := (.nd (.nd (.nd (.nd .lf [6,w7,f,l,c,b,a] .lf) [6,w7,f,c,d,b,a] (.nd .lf [6,w1,f,j,c,h,b,a] .lf)) [6,w1,f,j,c,h,a] (.nd (.nd .lf [6,w1,f,j,k,d,a] .lf) [6,w1,f,k,u,d,a] .lf)) [6,w1,i,g,c,h,b,a] (.nd (.nd (.nd .lf [6,w1,i,g,c,h,a] .lf) [6,w75,i,c,d,t,b,a] .lf) [6,184795544,i,g,c,d,b,a] (.nd (.nd .lf [6,w,f,j,c,h,b,a] .lf) [6,w,i,g,c,h,b,a] .lf)))

def t174 : BT := .nd t172 [6,w7,f,l,c,d,b,a] t173

def t175 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,654950520,f,g,c,d,b,a] .lf) [6,654951032,f,g,c,h,b,a] (.nd .lf [6,w80,f,j,c,h,b,a] .lf)) [6,w80,i,g,c,h,b,a] (.nd (.nd .lf [6,671154768,f,j,c,h,b,a] .lf) [6,788644472,f,g,c,h,b,a] .lf)) [6,790743674,f,c,d,b,a] (.nd (.nd (.nd .lf [6,790743674,f,c,y,b,a] .lf) [6,w70,f,j,c,h,b,a] .lf) [6,w70,i,g,c,h,b,a] (.nd (.nd .lf [6,805306976,f,j,c,h,b,a] .lf) [6,w57,f,j,c,h,b,a] .lf))) [6,w57,i,g,c,h,b,a] (.nd (.nd (.nd (.nd .lf [6,805429760,i,g,c,h,b,a] .lf) [6,w4,f,j,c,h,b,a] .lf) [6,w4,i,g,c,h,b,a] (.nd (.nd .lf [6,f,f,j,c,h,b,a] .lf) [6,f,922862200,g,c,h,b,a] .lf)) [6,f,922870392,g,c,h,b,a] (.nd (.nd (.nd .lf [6,f,924961402,c,d,b,a] .lf) [6,f,w106,g,c,h,b,a] .lf) [6,f,w106,g,k,d,b,a] (.nd (.nd .lf [6,f,i,g,c,q,h,a] .lf) [6,f,i,g,c,h,b,a] .lf))))

def t176 : BT := .nd t174 [6,w112,i,g,c,h,b,a] t175

def t177 : BT := .nd t171 [6,w28,f,g,c,d,b,a] t176

def t178 : BT := (.nd (.nd (.nd (.nd .lf [6,f,i,l,c,h,b,a] .lf) [6,f,i,j,c,h,b,a] (.nd .lf [6,f,i,r,c,h,b,a] .lf)) [6,f,v,c,d,b,a] (.nd (.nd .lf [6,f,w71,j,c,h,b,a] .lf) [6,f,939641600,j,c,h,b,a] .lf)) [6,f,w107,j,c,h,b,a] (.nd (.nd (.nd .lf [6,f,w107,j,c,b,a] .lf) [6,f,w46,j,c,h,b,a] .lf) [6,f,g,1057082232,c,h,b,a] (.nd (.nd .lf [6,f,g,1057997817,c,h,b,a] .lf) [6,f,g,1057997817,k,b,a] .lf)))

def t179 : BT := (.nd (.nd (.nd (.nd .lf [6,f,g,j,c,q,h,a] .lf) [6,f,g,j,c,h,b,a] (.nd .lf [6,f,g,j,k,h,b,a] .lf)) [6,f,g,r,c,h,b,a] (.nd (.nd .lf [6,f,g,x,k,h,b,a] .lf) [6,f,g,1471671807,k,d,b,a] .lf)) [6,f,g,2265043064,c,d,b,a] (.nd (.nd (.nd .lf [6,f,g,c,2936132216,h,b,a] .lf) [6,f,g,2936132216,y,b,a] .lf) [6,f,g,2936656504,d,b,a] (.nd (.nd .lf [6,f,g,k,w34,b,a] .lf) [6,f,g,k,d,3338796152,b,a] .lf)))

def t180 : BT := .nd t178 [6,f,g,1059307640,c,h,b,a] t179

def t181 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,f,g,k,h,b,w59,a] .lf) [6,f,l,j,c,h,b,a] (.nd .lf [6,f,l,r,c,h,b,a] .lf)) [6,f,w2,j,c,h,b,a] (.nd (.nd .lf [6,f,w2,j,k,b,a] .lf) [6,f,w2,k,u,b,a] .lf)) [6,f,w86,k,d,b,a] (.nd (.nd (.nd .lf [6,f,1059192832,j,c,h,b,a] .lf) [6,f,w63,k,d,b,a] .lf) [6,f,j,j,c,h,b,a] (.nd (.nd .lf [6,f,j,r,c,h,b,a] .lf) [6,f,j,w115,d,b,a] .lf))) [6,f,j,x,c,h,b,a] (.nd (.nd (.nd (.nd .lf [6,f,j,x,h,b,a] .lf) [6,f,j,w8,c,h,b,a] .lf) [6,f,j,2151747664,c,h,b,a] (.nd (.nd .lf [6,f,j,2269237368,c,d,b,a] .lf) [6,f,j,w18,c,h,b,a] .lf)) [6,f,j,w14,c,h,b,a] (.nd (.nd (.nd .lf [6,f,j,c,c,h,b,a] .lf) [6,f,j,c,k,h,b,a] .lf) [6,f,j,c,w22,h,b,a] (.nd (.nd .lf [6,f,j,c,u,h,b,a] .lf) [6,f,j,c,w104,h,b,a] .lf))))

def t182 : BT := .nd t180 [6,f,g,k,d,4227989472,a] t181

def t183 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,f,j,c,q,d,h,a] .lf) [6,f,j,c,q,h,b,a] (.nd .lf [6,f,j,c,q,h,a] .lf)) [6,f,j,c,w116,h,b,a] (.nd (.nd .lf [6,f,j,c,w29,h,b,a] .lf) [6,f,j,c,d,3338796152,b,a] .lf)) [6,f,j,c,d,3353212157,b,a] (.nd (.nd (.nd .lf [6,f,j,c,d,3354509432,b,a] .lf) [6,f,j,c,d,h,b,a] .lf) [6,f,j,c,w6,h,b,a] (.nd (.nd .lf [6,f,j,c,w105,h,b,a] .lf) [6,f,j,c,h,h,b,a] .lf))) [6,f,j,c,h,t,b,a] (.nd (.nd (.nd (.nd .lf [6,f,j,c,h,y,b,a] .lf) [6,f,j,c,h,w92,b,a] .lf) [6,f,j,c,h,w10,b,a] (.nd (.nd .lf [6,f,j,c,h,w100,b,a] .lf) [6,f,j,c,h,w81,b,a] .lf)) [6,f,j,c,h,b,b,a] (.nd (.nd (.nd .lf [6,f,j,c,h,b,w72,a] .lf) [6,f,j,c,h,b,w64,a] .lf) [6,f,j,c,h,b,z,a] (.nd (.nd .lf [6,f,j,c,h,b,w58,a] .lf) [6,f,j,c,h,b,w65,a] .lf))))

def t184 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,f,j,c,h,b,w59,a] .lf) [6,f,j,c,h,b,4280549370,a] (.nd .lf [6,f,j,c,h,b,4294049790,a] .lf)) [6,f,j,c,h,b,4294180734,a] (.nd (.nd .lf [6,f,j,c,h,b,a] .lf) [6,f,j,c,h,b,a,a] .lf)) [6,f,j,c,h,b,a,w83] (.nd (.nd (.nd .lf [6,f,j,c,h,b,a,w41] .lf) [6,f,j,c,h,b,a,w84] .lf) [6,f,j,c,h,b,a,w85] (.nd (.nd .lf [6,f,j,c,h,b,a,w66] .lf) [6,f,j,c,h,b,a,4294953850] .lf))) [6,f,j,c,h,b,a,4294966398] (.nd (.nd (.nd (.nd .lf [6,f,j,c,h,b,a,w3] .lf) [6,f,j,c,w92,b,a] .lf) [6,f,j,k,d,h,b,a] (.nd (.nd .lf [6,f,j,k,d,b,a] .lf) [6,f,j,k,h,b,a] .lf)) [6,f,j,k,y,b,a] (.nd (.nd (.nd .lf [6,f,j,k,w92,b,a] .lf) [6,f,r,c,d,h,b,a] .lf) [6,f,r,c,h,b,a] (.nd (.nd .lf [6,f,r,k,d,b,a] .lf) [6,f,1167353005,k,d,b,a] .lf))))

def t185 : BT := .nd t183 [6,f,j,c,h,b,w82,a] t184

def t186 : BT := .nd t182 [6,f,j,c,w17,h,b,a] t185

def t187 : BT := .nd t177 [6,f,i,g,k,h,b,a] t186

def t188 : BT := (.nd (.nd (.nd (.nd .lf [6,f,2153781314,k,d,b,a] .lf) [6,f,2271336570,c,d,b,a] (.nd .lf [6,f,c,w30,d,b,a] .lf)) [6,f,c,w104,h,b,a] (.nd (.nd .lf [6,f,c,w116,h,b,a] .lf) [6,f,c,d,b,4175312773,a] .lf)) [6,f,s,k,d,b,a] (.nd (.nd (.nd .lf [6,f,2940846200,u,d,b,a] .lf) [6,f,k,3127089986,d,b,a] .lf) [6,f,k,3127610178,d,b,a] (.nd (.nd .lf [6,f,k,u,d,b,a] .lf) [6,f,k,3136273271,d,b,a] .lf)))

def t189 : BT := (.nd (.nd (.nd (.nd .lf [6,o,i,c,d,b,a] .lf) [6,o,v,c,d,b,a] (.nd .lf [6,o,c,k,d,b,a] .lf)) [6,o,c,d,b,z,a] (.nd (.nd .lf [6,838959680,i,g,c,h,b,a] .lf) [6,w54,g,k,d,b,a] .lf)) [6,w114,i,g,c,h,b,a] (.nd (.nd (.nd .lf [6,w27,g,k,d,b,a] .lf) [6,i,i,g,c,h,b,a] .lf) [6,i,w71,g,c,h,b,a] (.nd (.nd .lf [6,i,w107,g,c,h,b,a] .lf) [6,i,w107,g,c,b,a] .lf)))

def t190 : BT := .nd t188 [6,f,k,w116,d,b,a] t189

def t191 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,i,g,g,c,h,b,a] .lf) [6,i,g,l,c,h,b,a] (.nd .lf [6,i,g,w2,c,h,b,a] .lf)) [6,i,g,j,c,h,b,a] (.nd (.nd .lf [6,i,g,r,c,h,b,a] .lf) [6,i,g,x,c,h,b,a] .lf)) [6,i,g,x,h,b,a] (.nd (.nd (.nd .lf [6,i,g,w8,c,h,b,a] .lf) [6,i,g,2151747664,c,h,b,a] .lf) [6,i,g,2269237368,c,d,b,a] (.nd (.nd .lf [6,i,g,w18,c,h,b,a] .lf) [6,i,g,w14,c,h,b,a] .lf))) [6,i,g,c,c,h,b,a] (.nd (.nd (.nd (.nd .lf [6,i,g,c,2940846200,d,b,a] .lf) [6,i,g,c,k,h,b,a] .lf) [6,i,g,c,w22,h,b,a] (.nd (.nd .lf [6,i,g,c,u,h,b,a] .lf) [6,i,g,c,3217945213,h,b,a] .lf)) [6,i,g,c,w17,h,b,a] (.nd (.nd (.nd .lf [6,i,g,c,q,d,h,a] .lf) [6,i,g,c,q,h,b,a] .lf) [6,i,g,c,q,h,a] (.nd (.nd .lf [6,i,g,c,w29,h,b,a] .lf) [6,i,g,c,d,3338796152,b,a] .lf))))

def t192 : BT := .nd t190 [6,i,w46,g,c,h,b,a] t191

def t193 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,i,g,c,d,h,b,a] .lf) [6,i,g,c,d,t,b,a] (.nd .lf [6,i,g,c,d,3480477178,b,a] .lf)) [6,i,g,c,d,3488873982,b,a] (.nd (.nd .lf [6,i,g,c,w6,h,b,a] .lf) [6,i,g,c,w105,h,b,a] .lf)) [6,i,g,c,h,h,b,a] (.nd (.nd (.nd .lf [6,i,g,c,h,w117,b,a] .lf) [6,i,g,c,h,t,b,a] .lf) [6,i,g,c,h,y,b,a] (.nd (.nd .lf [6,i,g,c,h,w92,b,a] .lf) [6,i,g,c,h,w10,b,a] .lf))) [6,i,g,c,h,w100,b,a] (.nd (.nd (.nd (.nd .lf [6,i,g,c,h,w81,b,a] .lf) [6,i,g,c,h,b,b,a] .lf) [6,i,g,c,h,b,w72,a] (.nd (.nd .lf [6,i,g,c,h,b,w64,a] .lf) [6,i,g,c,h,b,z,a] .lf)) [6,i,g,c,h,b,w58,a] (.nd (.nd (.nd .lf [6,i,g,c,h,b,w65,a] .lf) [6,i,g,c,h,b,w82,a] .lf) [6,i,g,c,h,b,w59,a] (.nd (.nd .lf [6,i,g,c,h,b,4287496189,a] .lf) [6,i,g,c,h,b,4294049790,a] .lf))))

def t194 : BT := (.nd (.nd (.nd (.nd (.nd .lf [6,i,g,c,h,b,a] .lf) [6,i,g,c,h,b,a,a] (.nd .lf [6,i,g,c,h,b,a,w83] .lf)) [6,i,g,c,h,b,a,w41] (.nd (.nd .lf [6,i,g,c,h,b,a,w84] .lf) [6,i,g,c,h,b,a,w85] .lf)) [6,i,g,c,h,b,a,w66] (.nd (.nd (.nd .lf [6,i,g,c,h,b,a,4294959741] .lf) [6,i,g,c,h,b,a,4294966398] .lf) [6,i,g,c,h,b,a,w3] (.nd (.nd .lf [6,i,g,k,d,h,b,a] .lf) [6,i,g,k,d,t,b,a] .lf))) [6,i,g,k,d,b,a,w66] (.nd (.nd (.nd (.nd .lf [6,i,g,k,h,b,a] .lf) [6,i,l,c,d,h,b,a] .lf) [6,i,l,c,d,t,b,a] (.nd (.nd .lf [6,i,l,c,h,b,a] .lf) [6,i,j,c,d,h,b,a] .lf)) [6,i,j,c,d,t,b,a] (.nd (.nd (.nd .lf [6,i,j,c,h,b,a] .lf) [6,i,r,c,d,h,b,a] .lf) [6,i,r,c,d,t,b,a] (.nd (.nd .lf [6,i,r,c,h,b,a] .lf) [6,i,c,u,h,b,a] .lf))))

def t195 : BT := .nd t193 [6,i,g,c,h,b,4294180734,a] t194

def t196 : BT := .nd t192 [6,i,g,c,d,3354509432,b,a] t195

def t197 : BT := (.nd (.nd (.nd (.nd .lf [6,g,c,h,w117,b,a] .lf) [6,g,k,2966172261,d,b,a] (.nd .lf [6,j,c,h,t,b,a] .lf)) [6,j,k,d,t,b,a] (.nd (.nd .lf [6,k,u,d,t,b,a] .lf) [7,0,e,f,g,c,d,b,a] .lf)) [7,64,n,e,f,c,d,b,a] (.nd (.nd (.nd .lf [7,64,e,f,g,c,d,b,a] .lf) [7,96,n,e,f,c,d,b,a] .lf) [7,96,e,f,g,c,d,b,a] (.nd (.nd .lf [7,96,e,f,g,c,h,b,a] .lf) [7,96,e,f,g,w61,d,b,a] .lf)))

def t198 : BT := (.nd (.nd (.nd (.nd .lf [7,96,e,f,w96,c,d,b,a] .lf) [7,96,e,f,l,c,d,b,a] (.nd .lf [7,96,e,f,j,c,d,b,a] .lf)) [7,96,e,i,g,c,d,b,a] (.nd (.nd .lf [7,127,e,f,g,c,d,b,a] .lf) [7,2048,n,e,f,c,d,b,a] .lf)) [7,2048,e,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,8192,e,f,g,c,d,b,a] .lf) [7,8805,e,f,g,c,d,b,a] .lf) [7,15462,e,f,g,c,d,b,a] (.nd (.nd .lf [7,16263,e,f,g,c,d,b,a] .lf) [7,29885,e,f,g,c,d,b,a] .lf)))

def t199 : BT := .nd t197 [7,96,e,f,g,k,d,b,a] t198

def t200 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,65536,e,f,g,c,d,b,a] .lf) [7,65600,e,f,g,c,d,b,a] (.nd .lf [7,w55,n,e,f,c,d,b,a] .lf)) [7,w55,e,f,g,c,d,b,a] (.nd (.nd .lf [7,w55,e,f,g,c,w49,b,a] .lf) [7,w55,e,f,g,c,h,b,a] .lf)) [7,w55,e,f,g,k,d,b,a] (.nd (.nd (.nd .lf [7,w55,e,f,w91,c,d,b,a] .lf) [7,w55,e,f,l,c,d,b,a] .lf) [7,w55,e,f,j,c,d,b,a] (.nd (.nd .lf [7,w55,e,w62,g,c,d,b,a] .lf) [7,w55,e,i,g,c,d,b,a] .lf))) [7,65648,e,f,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,70224,e,f,g,c,d,b,a] .lf) [7,98304,e,f,g,c,d,b,a] .lf) [7,101186,e,f,g,c,d,b,a] (.nd (.nd .lf [7,w20,n,e,f,c,d,b,a] .lf) [7,w20,w21,f,g,c,d,b,a] .lf)) [7,w20,e,f,g,c,w17,d,a] (.nd (.nd (.nd .lf [7,w20,e,f,g,c,d,b,a] .lf) [7,w20,e,f,g,c,d,b,w16] .lf) [7,w20,e,f,g,c,w24,b,a] (.nd (.nd .lf [7,w20,e,f,g,c,h,b,a] .lf) [7,w20,e,f,g,w36,d,b,a] .lf))))

def t201 : BT := .nd t199 [7,60847,e,f,g,c,d,b,a] t200

def t202 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w20,e,f,w78,c,d,b,a] .lf) [7,w20,e,f,l,c,d,b,a] (.nd .lf [7,w20,e,f,j,c,d,b,a] .lf)) [7,w20,e,w44,g,c,d,b,a] (.nd (.nd .lf [7,w20,e,i,g,c,d,b,a] .lf) [7,114768,e,f,g,c,d,b,a] .lf)) [7,114784,e,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,114808,e,f,g,c,d,b,a] .lf) [7,115609,e,f,g,c,d,b,a] .lf) [7,122266,e,f,g,c,d,b,a] (.nd (.nd .lf [7,130944,e,f,g,c,d,b,a] .lf) [7,w0,n,e,f,c,d,b] .lf))) [7,w0,n,e,f,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,w0,e,w1,f,g,c,d] .lf) [7,w0,e,f,g,w2,c,b] .lf) [7,w0,e,f,g,x,d,b] (.nd (.nd .lf [7,w0,e,f,g,c,d,b] .lf) [7,w0,e,f,g,c,d,b,a] .lf)) [7,w0,e,f,g,c,h,b] (.nd (.nd (.nd .lf [7,w0,e,f,g,c,h,b,a] .lf) [7,w0,e,f,g,c,y,b] .lf) [7,w0,e,f,g,k,d,b] (.nd (.nd .lf [7,w0,e,f,g,k,d,b,a] .lf) [7,w0,e,f,l,c,d,b] .lf))))

def t203 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w0,e,f,j,c,d,b] .lf) [7,w0,e,f,j,c,d,b,a] (.nd .lf [7,w0,e,f,c,u,d,b] .lf)) [7,w0,e,f,c,d,w6,b] (.nd (.nd .lf [7,w0,e,i,g,c,d,b] .lf) [7,w0,e,i,g,c,d,b,a] .lf)) [7,w0,e,g,c,d,t,b] (.nd (.nd (.nd .lf [7,w0,f,i,g,c,d,b] .lf) [7,w0,f,g,c,k,d,b] .lf) [7,w0,f,g,c,d,b,z] (.nd (.nd .lf [7,2097152,n,e,f,c,d,b,a] .lf) [7,2097152,e,f,g,c,d,b,a] .lf))) [7,n,n,e,f,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,n,w40,e,f,c,d,b,a] .lf) [7,n,w56,e,f,c,d,b,a] .lf) [7,n,w45,e,f,c,d,b,a] (.nd (.nd .lf [7,n,w21,e,f,c,d,b,a] .lf) [7,n,e,e,f,c,d,b,a] .lf)) [7,n,e,m,f,c,d,b,a] (.nd (.nd (.nd .lf [7,n,e,w1,f,c,d,b,a] .lf) [7,n,e,w1,f,c,d,a] .lf) [7,n,e,w,f,c,d,b,a] (.nd (.nd .lf [7,n,e,w80,f,c,d,b,a] .lf) [7,n,e,w70,f,c,d,b,a] .lf))))

def t204 : BT := .nd t202 [7,w0,e,f,l,c,d,b,a] t203

def t205 : BT := .nd t201 [7,w20,e,f,g,k,d,b,a] t204

def t206 : BT := .nd t196 [6,i,c,w6,h,b,a] t205

def t207 : BT := .nd t187 [6,f,w115,u,d,b,a] t206

def t208 : BT := (.nd (.nd (.nd (.nd .lf [7,n,e,w4,f,c,d,b,a] .lf) [7,n,e,f,f,c,d,b,a] (.nd .lf [7,n,e,f,o,c,d,b,a] .lf)) [7,n,e,f,i,c,d,b,a] (.nd (.nd .lf [7,n,e,f,w71,c,d,b,a] .lf) [7,n,e,f,w46,c,d,b,a] .lf)) [7,n,e,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,n,e,f,g,c,h,b,a] .lf) [7,n,e,f,g,s,d,b,a] .lf) [7,n,e,f,g,k,d,b,a] (.nd (.nd .lf [7,n,e,f,l,c,d,b,a] .lf) [7,n,e,f,w2,c,d,b,a] .lf)))

def t209 : BT := (.nd (.nd (.nd (.nd .lf [7,n,e,f,j,c,d,b,a] .lf) [7,n,e,f,x,c,d,b,a] (.nd .lf [7,n,e,f,x,d,b,a] .lf)) [7,n,e,f,w8,c,d,b,a] (.nd (.nd .lf [7,n,e,f,w18,c,d,b,a] .lf) [7,n,e,f,w14,c,d,b,a] .lf)) [7,n,e,f,c,c,d,b,a] (.nd (.nd (.nd .lf [7,n,e,f,c,s,d,b,a] .lf) [7,n,e,f,c,k,d,b,a] .lf) [7,n,e,f,c,w22,d,b,a] (.nd (.nd .lf [7,n,e,f,c,u,d,b,a] .lf) [7,n,e,f,c,w17,d,b,a] .lf)))

def t210 : BT := .nd t208 [7,n,e,f,w2,c,b,a] t209

def t211 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,n,e,f,c,w29,b,a] .lf) [7,n,e,f,c,d,d,b,a] (.nd .lf [7,n,e,f,c,d,w6,b,a] .lf)) [7,n,e,f,c,d,h,b,a] (.nd (.nd .lf [7,n,e,f,c,d,t,b,a] .lf) [7,n,e,f,c,d,y,b,a] .lf)) [7,n,e,f,c,d,w10,b,a] (.nd (.nd (.nd .lf [7,n,e,f,c,d,w81,b,a] .lf) [7,n,e,f,c,d,b,b,a] .lf) [7,n,e,f,c,d,b,4162977730,a] (.nd (.nd .lf [7,n,e,f,c,d,b,w72,a] .lf) [7,n,e,f,c,d,b,w64,a] .lf))) [7,n,e,f,c,d,b,z,a] (.nd (.nd (.nd (.nd .lf [7,n,e,f,c,d,b,w58,a] .lf) [7,n,e,f,c,d,b,w65,a] .lf) [7,n,e,f,c,d,b,w82,a] (.nd (.nd .lf [7,n,e,f,c,d,b,w59,a] .lf) [7,n,e,f,c,d,b,4292868029,a] .lf)) [7,n,e,f,c,d,b,a] (.nd (.nd (.nd .lf [7,n,e,f,c,d,b,a,a] .lf) [7,n,e,f,c,d,b,a,4294838338] .lf) [7,n,e,f,c,d,b,a,w83] (.nd (.nd .lf [7,n,e,f,c,d,b,a,w41] .lf) [7,n,e,f,c,d,b,a,w84] .lf))))

def t212 : BT := .nd t210 [7,n,e,f,c,w29,d,b,a] t211

def t213 : BT := (.nd (.nd (.nd (.nd .lf [7,n,e,f,c,d,b,a,w66] .lf) [7,n,e,f,c,d,b,a,w3] (.nd .lf [7,n,e,f,c,h,b,a] .lf)) [7,n,e,f,s,d,b,a] (.nd (.nd .lf [7,n,e,f,k,d,b,a] .lf) [7,n,e,o,g,c,d,b,a] .lf)) [7,n,e,o,c,d,b,a] (.nd (.nd (.nd .lf [7,n,e,i,g,c,d,b,a] .lf) [7,n,e,i,c,d,b,a] .lf) [7,n,e,c,d,t,b,a] (.nd (.nd .lf [7,n,m,f,g,c,d,b,a] .lf) [7,n,m,f,c,d,b,a] .lf)))

def t214 : BT := (.nd (.nd (.nd (.nd .lf [7,n,f,c,k,d,b,a] .lf) [7,n,f,c,d,b,z,a] (.nd .lf [7,4718672,e,f,g,c,d,b,a] .lf)) [7,8388608,e,f,g,c,d,b,a] (.nd (.nd .lf [7,w40,e,w,g,c,d,b,a] .lf) [7,w40,e,w4,g,c,d,b,a] .lf)) [7,w40,e,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,w40,e,f,g,c,h,b,a] .lf) [7,w40,e,f,g,w37,d,b,a] .lf) [7,w40,e,f,g,k,d,b,a] (.nd (.nd .lf [7,w40,e,f,w79,c,d,b,a] .lf) [7,w40,e,f,l,c,d,b,a] .lf)))

def t215 : BT := .nd t213 [7,n,f,i,c,d,b,a] t214

def t216 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w40,e,i,g,c,d,b,a] .lf) [7,w40,w28,f,g,c,d,b,a] (.nd .lf [7,9175141,e,f,g,c,d,b,a] .lf)) [7,9183269,e,f,g,c,d,b,a] (.nd (.nd .lf [7,w15,e,f,g,c,d,b,a] .lf) [7,w15,e,f,g,c,b,a] .lf)) [7,w15,e,f,l,c,d,b,a] (.nd (.nd (.nd .lf [7,w15,e,f,l,c,b,a] .lf) [7,w15,e,f,c,d,b,a] .lf) [7,16646151,e,f,g,c,d,b,a] (.nd (.nd .lf [7,17580185,e,f,g,c,d,b,a] .lf) [7,33554432,e,f,g,c,d,b,a] .lf))) [7,w56,e,f,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,w56,e,f,g,c,w50,b,a] .lf) [7,w56,e,f,g,c,h,b,a] .lf) [7,w56,e,f,g,w51,d,b,a] (.nd (.nd .lf [7,w56,e,f,g,k,d,b,a] .lf) [7,w56,e,f,l,c,d,b,a] .lf)) [7,w56,e,f,j,c,d,b,a] (.nd (.nd (.nd .lf [7,w56,e,w68,g,c,d,b,a] .lf) [7,w56,e,i,g,c,d,b,a] .lf) [7,33652816,e,f,g,c,d,b,a] (.nd (.nd .lf [7,33652832,e,f,g,c,d,b,a] .lf) [7,33652832,e,f,l,c,d,b,a] .lf))))

def t217 : BT := .nd t215 [7,w40,e,f,j,c,d,b,a] t216

def t218 : BT := .nd t212 [7,n,e,f,c,d,b,a,w85] t217

def t219 : BT := (.nd (.nd (.nd (.nd .lf [7,w5,e,f,g,c,d,b,a] .lf) [7,w5,e,f,g,c,h,b,a] (.nd .lf [7,w5,e,f,c,d,h,b,a] .lf)) [7,w5,e,f,c,d,b,a] (.nd (.nd .lf [7,w5,e,f,c,h,b,a] .lf) [7,35782722,e,f,g,c,d,b,a] .lf)) [7,50446360,e,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,51249177,e,f,g,c,d,b,a] .lf) [7,67108864,e,f,g,c,d,b,a] .lf) [7,w45,e,f,g,c,d,b,a] (.nd (.nd .lf [7,w45,e,f,g,c,h,b,a] .lf) [7,w45,e,f,g,w52,d,b,a] .lf)))

def t220 : BT := (.nd (.nd (.nd (.nd .lf [7,w45,e,f,l,c,d,b,a] .lf) [7,w45,e,f,w86,c,d,b,a] (.nd .lf [7,w45,e,f,j,c,d,b,a] .lf)) [7,w45,e,w54,g,c,d,b,a] (.nd (.nd .lf [7,w45,e,i,g,c,d,b,a] .lf) [7,w45,f,g,k,d,b,a] .lf)) [7,67174512,e,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,67223648,e,f,g,c,d,b,a] .lf) [7,w67,e,f,g,c,d,b,a] .lf) [7,w67,e,f,j,c,d,b,a] (.nd (.nd .lf [7,w67,e,f,c,d,b,a] .lf) [7,75505764,e,f,g,c,d,b,a] .lf)))

def t221 : BT := .nd t219 [7,w45,e,f,g,k,d,b,a] t220

def t222 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,82837606,e,f,g,c,d,b,a] .lf) [7,83902520,e,f,g,c,d,b,a] (.nd .lf [7,98304061,e,f,g,c,d,b,a] .lf)) [7,100761696,e,f,g,c,d,b,a] (.nd (.nd .lf [7,w21,e,f,g,c,d,b,a] .lf) [7,w21,e,f,g,c,d,w19,a] .lf)) [7,w21,e,f,g,c,w35,b,a] (.nd (.nd (.nd .lf [7,w21,e,f,g,c,h,b,a] .lf) [7,w21,e,f,g,w38,d,b,a] .lf) [7,w21,e,f,g,k,d,b,a] (.nd (.nd .lf [7,w21,e,f,l,c,d,b,a] .lf) [7,w21,e,f,w63,c,d,b,a] .lf))) [7,w21,e,f,j,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,w21,e,w27,g,c,d,b,a] .lf) [7,w21,e,i,g,c,d,b,a] .lf) [7,w21,f,g,k,d,b,a] (.nd (.nd .lf [7,117440608,e,f,g,c,d,b,a] .lf) [7,117440632,e,f,g,c,d,b,a] .lf)) [7,117489704,e,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,117489704,f,g,x,d,b,a] .lf) [7,117489704,f,g,c,d,b,a] .lf) [7,117506128,e,f,g,c,d,b,a] (.nd (.nd .lf [7,117538880,e,f,g,c,d,b,a] .lf) [7,w12,e,f,g,c,d,b,a] .lf))))

def t223 : BT := .nd t221 [7,75505764,e,i,g,c,d,b,a] t222

def t224 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w12,f,g,c,d,b,a,w3] .lf) [7,w47,e,f,g,c,d,b,a] (.nd .lf [7,w47,f,g,c,d,t,b,a] .lf)) [7,w47,f,g,c,d,b,a] (.nd (.nd .lf [7,w47,g,c,d,t,b,a] .lf) [7,e,e,f,g,c,d,b,a] .lf)) [7,e,e,f,g,c,h,b,a] (.nd (.nd (.nd .lf [7,e,e,f,g,k,d,b,a] .lf) [7,e,e,f,l,c,d,b,a] .lf) [7,e,e,f,j,c,d,b,a] (.nd (.nd .lf [7,e,e,i,g,c,d,b,a] .lf) [7,e,117571583,f,g,c,d,b,a] .lf))) [7,e,m,f,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,m,f,c,d,b,a] .lf) [7,e,124911642,f,g,c,d,b,a] .lf) [7,e,w28,f,g,c,d,b,a] (.nd (.nd .lf [7,e,129368111,f,g,c,d,b,a] .lf) [7,e,134086656,f,g,c,d,b,a] .lf)) [7,e,w1,f,g,w2,c,a] (.nd (.nd (.nd .lf [7,e,w1,f,g,x,d,a] .lf) [7,e,w1,f,g,c,d,b,a] .lf) [7,e,w1,f,g,c,d,a] (.nd (.nd .lf [7,e,w1,f,g,c,h,b,a] .lf) [7,e,w1,f,g,c,h,a] .lf))))

def t225 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,w1,f,g,k,d,b,a] .lf) [7,e,w1,f,g,k,d,a] (.nd .lf [7,e,w1,f,l,c,d,b,a] .lf)) [7,e,w1,f,l,c,d,a] (.nd (.nd .lf [7,e,w1,f,j,c,d,b,a] .lf) [7,e,w1,f,j,c,d,a] .lf)) [7,e,w1,f,c,u,d,a] (.nd (.nd (.nd .lf [7,e,w1,f,c,d,w6,a] .lf) [7,e,w1,i,g,c,d,b,a] .lf) [7,e,w1,i,g,c,d,a] (.nd (.nd .lf [7,e,w1,g,c,d,t,a] .lf) [7,e,134201471,f,g,c,d,b,a] .lf))) [7,e,134217727,f,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,w75,f,g,c,d,b,a] .lf) [7,e,w75,f,c,d,t,b,a] .lf) [7,e,w75,f,c,d,b,a] (.nd (.nd .lf [7,e,w75,c,d,t,b,a] .lf) [7,e,184795544,f,g,c,d,b,a] .lf)) [7,e,277094437,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,w87,f,g,c,d,b,a] .lf) [7,e,w87,f,x,c,d,b,a] .lf) [7,e,w87,f,x,d,b,a] (.nd (.nd .lf [7,e,w87,f,c,d,b,a] .lf) [7,e,319209865,f,g,c,d,b,a] .lf))))

def t226 : BT := .nd t224 [7,e,w1,f,g,c,y,a] t225

def t227 : BT := .nd t223 [7,w12,f,g,c,d,b,a] t226

def t228 : BT := .nd t218 [7,33669184,e,f,g,c,d,b,a] t227

def t229 : BT := (.nd (.nd (.nd (.nd .lf [7,e,536871424,f,g,c,d,b,a] .lf) [7,e,536871488,f,g,c,d,b,a] (.nd .lf [7,e,537395200,f,g,c,d,b,a] .lf)) [7,e,w,f,g,w8,d,b,a] (.nd (.nd .lf [7,e,w,f,g,w18,d,b,a] .lf) [7,e,w,f,g,c,d,b,a] .lf)) [7,e,w,f,g,c,h,b,a] (.nd (.nd (.nd .lf [7,e,w,f,g,k,d,b,a] .lf) [7,e,w,f,g,w22,d,b,a] .lf) [7,e,w,f,g,u,d,b,a] (.nd (.nd .lf [7,e,w,f,w103,c,d,b,a] .lf) [7,e,w,f,l,c,d,b,a] .lf)))

def t230 : BT := (.nd (.nd (.nd (.nd .lf [7,e,w,i,g,c,d,b,a] .lf) [7,e,w,g,l,c,d,b,a] (.nd .lf [7,e,w,l,c,d,b,a] .lf)) [7,e,537395808,f,g,c,d,b,a] (.nd (.nd .lf [7,e,537395808,f,g,k,d,b,a] .lf) [7,e,w112,f,g,c,d,b,a] .lf)) [7,e,w112,i,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,w13,f,g,c,d,b,a] .lf) [7,e,w13,g,c,d,y,b,a] .lf) [7,e,w13,g,c,d,b,a] (.nd (.nd .lf [7,e,w13,g,c,y,b,a] .lf) [7,e,654951032,f,g,c,d,b,a] .lf)))

def t231 : BT := .nd t229 [7,e,w,f,j,c,d,b,a] t230

def t232 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,671154688,f,g,c,d,b,a] .lf) [7,e,w80,f,g,c,d,b,a] (.nd .lf [7,e,w80,f,g,c,h,b,a] .lf)) [7,e,w80,f,g,k,d,b,a] (.nd (.nd .lf [7,e,w80,f,l,c,d,b,a] .lf) [7,e,w80,f,j,c,d,b,a] .lf)) [7,e,w80,i,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,671154768,f,g,c,d,b,a] .lf) [7,e,671154768,f,j,c,d,b,a] .lf) [7,e,671678992,f,g,c,d,b,a] (.nd (.nd .lf [7,e,671679040,f,g,c,d,b,a] .lf) [7,e,671679040,f,l,c,d,b,a] .lf))) [7,e,w76,f,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,w76,f,c,d,y,b,a] .lf) [7,e,w76,f,c,d,b,a] .lf) [7,e,w76,f,c,y,b,a] (.nd (.nd .lf [7,e,704741952,f,g,c,d,b,a] .lf) [7,e,704741952,f,g,k,d,b,a] .lf)) [7,e,788644472,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,805306368,f,g,c,d,b,a] .lf) [7,e,805306880,f,g,c,d,b,a] .lf) [7,e,w70,f,g,c,d,b,a] (.nd (.nd .lf [7,e,w70,f,g,c,h,b,a] .lf) [7,e,w70,f,g,k,d,b,a] .lf))))

def t233 : BT := .nd t231 [7,e,671088640,f,g,c,d,b,a] t232

def t234 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,w70,f,j,c,d,b,a] .lf) [7,e,w70,i,g,c,d,b,a] (.nd .lf [7,e,w70,l,c,d,b,a] .lf)) [7,e,805306976,f,g,c,d,b,a] (.nd (.nd .lf [7,e,805306976,f,j,c,d,b,a] .lf) [7,e,w57,w4,g,c,d,b,a] .lf)) [7,e,w57,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,w57,f,g,c,h,b,a] .lf) [7,e,w57,f,g,k,d,b,a] .lf) [7,e,w57,f,w97,c,d,b,a] (.nd (.nd .lf [7,e,w57,f,l,c,d,b,a] .lf) [7,e,w57,f,j,c,d,b,a] .lf))) [7,e,w57,i,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,w57,l,c,d,b,a] .lf) [7,e,805315136,f,g,c,d,b,a] .lf) [7,e,805315168,f,g,c,d,b,a] (.nd (.nd .lf [7,e,805429760,f,g,c,d,b,a] .lf) [7,e,805429760,i,g,c,d,b,a] .lf)) [7,e,805831232,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,805839424,f,g,c,d,b,a] .lf) [7,e,806093313,f,g,c,d,b,a] .lf) [7,e,w88,f,g,c,d,b,a] (.nd (.nd .lf [7,e,w88,f,c,d,w10,b,a] .lf) [7,e,w88,f,c,d,b,a] .lf))))

def t235 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,813703780,g,c,d,b,a] .lf) [7,e,w4,f,g,c,d,b,a] (.nd .lf [7,e,w4,f,g,c,d,b,w3] .lf)) [7,e,w4,f,g,c,d,w26,a] (.nd (.nd .lf [7,e,w4,f,g,c,h,b,a] .lf) [7,e,w4,f,g,k,d,b,a] .lf)) [7,e,w4,f,w98,c,d,b,a] (.nd (.nd (.nd .lf [7,e,w4,f,l,c,d,b,a] .lf) [7,e,w4,f,j,c,d,b,a] .lf) [7,e,w4,i,g,c,d,b,a] (.nd (.nd .lf [7,e,w4,g,l,c,d,b,a] .lf) [7,e,w4,g,c,w22,d,b,a] .lf))) [7,e,w4,l,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,814481504,f,g,c,d,b,a] .lf) [7,e,814481984,f,g,c,d,b,a] .lf) [7,e,w53,f,g,c,d,b,a] (.nd (.nd .lf [7,e,w53,g,c,d,b,a] .lf) [7,e,w53,g,c,d,b,a,w41] .lf)) [7,e,w39,f,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,w39,g,c,d,b,a] .lf) [7,e,w39,g,c,d,b,a,w3] .lf) [7,e,w43,f,g,c,d,b,a] (.nd (.nd .lf [7,e,w43,g,c,d,b,z,a] .lf) [7,e,w43,g,c,d,b,a] .lf))))

def t236 : BT := .nd t234 [7,e,813703780,f,g,c,d,b,a] t235

def t237 : BT := .nd t233 [7,e,w70,f,l,c,d,b,a] t236

def t238 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,f,g,c,h,b,a] .lf) [7,e,f,f,g,k,d,b,a] (.nd .lf [7,e,f,f,l,c,d,b,a] .lf)) [7,e,f,f,j,c,d,b,a] (.nd (.nd .lf [7,e,f,w62,g,c,d,b,a] .lf) [7,e,f,w44,g,c,d,b,a] .lf)) [7,e,f,814612479,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,o,g,c,d,b,a] .lf) [7,e,f,o,c,d,b,a] .lf) [7,e,f,838959680,g,c,d,b,a] (.nd (.nd .lf [7,e,f,w68,g,c,d,b,a] .lf) [7,e,f,w54,g,c,d,b,a] .lf)))

def t239 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,922870392,g,c,d,b,a] .lf) [7,e,f,w114,g,c,d,b,a] (.nd .lf [7,e,f,w27,g,c,d,b,a] .lf)) [7,e,f,w106,g,c,d,b,a] (.nd (.nd .lf [7,e,f,i,g,c,d,b,a] .lf) [7,e,f,i,g,c,h,b,a] .lf)) [7,e,f,i,g,k,d,b,a] (.nd (.nd (.nd .lf [7,e,f,i,l,c,d,b,a] .lf) [7,e,f,i,j,c,d,b,a] .lf) [7,e,f,i,r,c,d,b,a] (.nd (.nd .lf [7,e,f,939401855,g,c,d,b,a] .lf) [7,e,f,939524096,g,c,d,b,a] .lf)))

def t240 : BT := .nd t238 [7,e,f,922862200,g,c,d,b,a] t239

def t241 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,w71,w46,c,d,b,a] .lf) [7,e,f,w71,g,c,d,b,a] (.nd .lf [7,e,f,w71,g,c,h,b,a] .lf)) [7,e,f,w71,g,k,d,b,a] (.nd (.nd .lf [7,e,f,w71,l,c,d,b,a] .lf) [7,e,f,w71,j,c,d,b,a] .lf)) [7,e,f,939625280,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,939633408,g,c,d,b,a] .lf) [7,e,f,939633408,l,c,d,b,a] .lf) [7,e,f,939639680,g,c,d,b,a] (.nd (.nd .lf [7,e,f,939641600,g,c,d,b,a] .lf) [7,e,f,939641600,j,c,d,b,a] .lf))) [7,e,f,w107,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,w107,g,c,h,b,a] .lf) [7,e,f,w107,g,c,b,a] .lf) [7,e,f,w102,g,c,d,b,a] (.nd (.nd .lf [7,e,f,w102,c,d,b,w65,a] .lf) [7,e,f,w102,c,d,b,a] .lf)) [7,e,f,w77,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,w77,c,d,b,z,a] .lf) [7,e,f,w77,c,d,b,a] .lf) [7,e,f,948773477,g,c,d,b,a] (.nd (.nd .lf [7,e,f,948808549,g,c,d,b,a] .lf) [7,e,f,973179712,g,c,d,b,a] .lf))))

def t242 : BT := .nd t240 [7,e,f,939590208,g,c,d,b,a] t241

def t243 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,w46,g,c,d,b,a] .lf) [7,e,f,w46,g,c,d,w31,a] (.nd .lf [7,e,f,w46,g,c,h,b,a] .lf)) [7,e,f,w46,g,k,d,b,a] (.nd (.nd .lf [7,e,f,w46,l,c,d,b,a] .lf) [7,e,f,w46,j,c,d,b,a] .lf)) [7,e,f,w46,c,u,d,b,a] (.nd (.nd (.nd .lf [7,e,f,975307328,g,c,d,b,a] .lf) [7,e,f,w90,g,c,d,b,a] .lf) [7,e,f,w90,c,d,b,a] (.nd (.nd .lf [7,e,f,w90,c,d,b,a,w41] .lf) [7,e,f,975372864,g,c,d,b,a] .lf))) [7,e,f,975405120,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,w69,g,c,d,b,a] .lf) [7,e,f,w69,c,d,b,a] .lf) [7,e,f,w69,c,d,b,a,w3] (.nd (.nd .lf [7,e,f,g,g,c,d,b,a] .lf) [7,e,f,g,g,c,h,b,a] .lf)) [7,e,f,g,g,k,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,w91,c,d,b,a] .lf) [7,e,f,g,w96,c,d,b,a] .lf) [7,e,f,g,w97,c,d,b,a] (.nd (.nd .lf [7,e,f,g,w78,c,d,b,a] .lf) [7,e,f,g,975437823,c,d,b,a] .lf))))

def t244 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,w79,c,d,b,a] .lf) [7,e,f,g,984481792,c,d,b,a] (.nd .lf [7,e,f,g,984490597,c,d,b,a] .lf)) [7,e,f,g,w98,c,d,b,a] (.nd (.nd .lf [7,e,f,g,l,c,d,b,a] .lf) [7,e,f,g,l,c,h,b,a] .lf)) [7,e,f,g,l,k,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,990773248,c,d,b,a] .lf) [7,e,f,g,w2,x,b,a] .lf) [7,e,f,g,w2,c,d,b,a] (.nd (.nd .lf [7,e,f,g,w2,c,h,b,a] .lf) [7,e,f,g,w2,c,b,a] .lf))) [7,e,f,g,w2,k,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,w2,k,b,a] .lf) [7,e,f,g,990904319,c,d,b,a] .lf) [7,e,f,g,w99,c,d,b,a] (.nd (.nd .lf [7,e,f,g,999285757,c,d,b,a] .lf) [7,e,f,g,w86,c,d,b,a] .lf)) [7,e,f,g,1057082232,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,1057997817,c,d,b,a] .lf) [7,e,f,g,1057997817,c,b,a] .lf) [7,e,f,g,1059192832,c,d,b,a] (.nd (.nd .lf [7,e,f,g,w63,c,d,b,a] .lf) [7,e,f,g,1059307640,c,d,b,a] .lf))))

def t245 : BT := .nd t243 [7,e,f,g,w103,c,d,b,a] t244

def t246 : BT := .nd t242 [7,e,f,973308672,g,c,d,b,a] t245

def t247 : BT := .nd t237 [7,e,f,f,g,c,d,b,a] t246

def t248 : BT := .nd t228 [7,e,319209865,f,g,c,b,a] t247

def t249 : BT := .nd t207 [7,n,e,w57,f,c,d,b,a] t248

def t250 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,j,c,h,b,a] .lf) [7,e,f,g,j,k,d,b,a] (.nd .lf [7,e,f,g,r,c,d,b,a] .lf)) [7,e,f,g,1073711999,c,d,b,a] (.nd (.nd .lf [7,e,f,g,1073726463,c,d,b,a] .lf) [7,e,f,g,1152396326,x,b,a] .lf)) [7,e,f,g,1152396326,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,1152396326,c,b,a] .lf) [7,e,f,g,1167353005,c,d,b,a] .lf) [7,e,f,g,1194511754,c,d,b,a] (.nd (.nd .lf [7,e,f,g,1342238080,c,d,b,a] .lf) [7,e,f,g,w115,c,d,b,a] .lf)))

def t251 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,w115,d,b,a] .lf) [7,e,f,g,1471545344,c,d,b,a] (.nd .lf [7,e,f,g,x,c,d,b,a] .lf)) [7,e,f,g,x,c,h,b,a] (.nd (.nd .lf [7,e,f,g,x,k,d,b,a] .lf) [7,e,f,g,x,d,b,a] .lf)) [7,e,f,g,x,h,b,a] (.nd (.nd (.nd .lf [7,e,f,g,x,y,b,a] .lf) [7,e,f,g,1471671807,c,d,b,a] .lf) [7,e,f,g,1471671807,d,b,a] (.nd (.nd .lf [7,e,f,g,1471676415,c,d,b,a] .lf) [7,e,f,g,1476324863,c,d,b,a] .lf)))

def t252 : BT := .nd t250 [7,e,f,g,w115,k,d,b,a] t251

def t253 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,2142760943,c,d,b,a] .lf) [7,e,f,g,2143285183,c,d,b,a] (.nd .lf [7,e,f,g,2147487744,c,d,b,a] .lf)) [7,e,f,g,2151677952,c,d,b,a] (.nd (.nd .lf [7,e,f,g,w8,w14,d,b,a] .lf) [7,e,f,g,w8,c,d,b,a] .lf)) [7,e,f,g,w8,c,h,b,a] (.nd (.nd (.nd .lf [7,e,f,g,w8,k,d,b,a] .lf) [7,e,f,g,w8,d,y,b,a] .lf) [7,e,f,g,w8,y,b,a] (.nd (.nd .lf [7,e,f,g,2151747664,c,d,b,a] .lf) [7,e,f,g,2151747664,c,h,b,a] .lf))) [7,e,f,g,2152206352,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,2153781314,c,d,b,a] .lf) [7,e,f,g,2160078948,c,d,b,a] .lf) [7,e,f,g,2218791008,c,d,b,a] (.nd (.nd .lf [7,e,f,g,2218791008,k,d,b,a] .lf) [7,e,f,g,2269237368,c,d,b,a] .lf)) [7,e,f,g,2285965328,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,w11,c,d,b,a] .lf) [7,e,f,g,w11,d,w10,b,a] .lf) [7,e,f,g,w11,d,b,a] (.nd (.nd .lf [7,e,f,g,2818572288,c,d,b,a] .lf) [7,e,f,g,w18,w14,d,b,a] .lf))))

def t254 : BT := .nd t252 [7,e,f,g,2009001967,c,d,b,a] t253

def t255 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,w18,c,d,a,w3] .lf) [7,e,f,g,w18,c,h,b,a] (.nd .lf [7,e,f,g,w18,k,d,b,a] .lf)) [7,e,f,g,w18,d,y,b,a] (.nd (.nd .lf [7,e,f,g,w18,y,b,a] .lf) [7,e,f,g,2818642496,c,d,b,a] .lf)) [7,e,f,g,2818642512,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,2818691584,c,d,b,a] .lf) [7,e,f,g,2818691584,k,d,b,a] .lf) [7,e,f,g,w48,c,d,b,a] (.nd (.nd .lf [7,e,f,g,w48,d,b,w64,a] .lf) [7,e,f,g,w48,d,b,a] .lf)))

def t256 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,w14,c,d,b,a] .lf) [7,e,f,g,w14,c,d,b,w3] (.nd .lf [7,e,f,g,w14,c,h,b,a] .lf)) [7,e,f,g,w14,k,d,b,a] (.nd (.nd .lf [7,e,f,g,w14,w22,d,b,a] .lf) [7,e,f,g,w14,u,d,b,a] .lf)) [7,e,f,g,2823291456,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,w42,c,d,b,a] .lf) [7,e,f,g,w42,d,b,a] .lf) [7,e,f,g,w42,d,b,a,w41] (.nd (.nd .lf [7,e,f,g,w32,c,d,b,a] .lf) [7,e,f,g,w32,d,b,z,a] .lf)))

def t257 : BT := .nd t255 [7,e,f,g,2822836800,c,d,b,a] t256

def t258 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,2823356496,c,d,b,a] .lf) [7,e,f,g,2823356992,c,d,b,a] (.nd .lf [7,e,f,g,w33,c,d,b,a] .lf)) [7,e,f,g,w33,d,b,a] (.nd (.nd .lf [7,e,f,g,w33,d,b,a,w3] .lf) [7,e,f,g,c,c,d,b,a] .lf)) [7,e,f,g,c,c,h,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,w61,d,b,a] .lf) [7,e,f,g,c,w36,d,b,a] .lf) [7,e,f,g,c,2823421951,d,b,a] (.nd (.nd .lf [7,e,f,g,c,s,d,b,a] .lf) [7,e,f,g,c,w37,d,b,a] .lf))) [7,e,f,g,c,w51,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,w52,d,b,a] .lf) [7,e,f,g,c,2936132216,d,b,a] .lf) [7,e,f,g,c,2940731392,d,b,a] (.nd (.nd .lf [7,e,f,g,c,w38,d,b,a] .lf) [7,e,f,g,c,2940846200,d,b,a] .lf)) [7,e,f,g,c,k,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,k,h,b,a] .lf) [7,e,f,g,c,2952729215,d,b,a] .lf) [7,e,f,g,c,2966172261,d,b,a] (.nd (.nd .lf [7,e,f,g,c,3087086080,d,b,a] .lf) [7,e,f,g,c,3087112960,d,b,a] .lf))))

def t259 : BT := .nd t257 [7,e,f,g,w32,d,b,a] t258

def t260 : BT := .nd t254 [7,e,f,g,w18,c,d,b,a] t259

def t261 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,3091804752,d,b,a] .lf) [7,e,f,g,c,3091831632,d,b,a] (.nd .lf [7,e,f,g,c,3096261221,d,b,a] .lf)) [7,e,f,g,c,3100377088,d,b,a] (.nd (.nd .lf [7,e,f,g,c,3100385893,d,b,a] .lf) [7,e,f,g,c,3100447312,d,b,a] .lf)) [7,e,f,g,c,w22,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,w22,h,b,a] .lf) [7,e,f,g,c,w60,d,b,a] .lf) [7,e,f,g,c,3127089986,d,b,a] (.nd (.nd .lf [7,e,f,g,c,3127508992,d,b,a] .lf) [7,e,f,g,c,3127579216,d,b,a] .lf)))

def t262 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,u,d,b,a] .lf) [7,e,f,g,c,u,h,b,a] (.nd .lf [7,e,f,g,c,3136273271,d,b,a] .lf)) [7,e,f,g,c,3142570969,d,b,a] (.nd (.nd .lf [7,e,f,g,c,3142570969,b,a] .lf) [7,e,f,g,c,w104,d,b,a] .lf)) [7,e,f,g,c,3217945213,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,3221225472,d,b,a] .lf) [7,e,f,g,c,w17,w29,b,a] .lf) [7,e,f,g,c,w17,d,b,a] (.nd (.nd .lf [7,e,f,g,c,w17,d,b,w25] .lf) [7,e,f,g,c,w17,d,a,w3] .lf)))

def t263 : BT := .nd t261 [7,e,f,g,c,3127610178,d,b,a] t262

def t264 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,w17,w65,a] .lf) [7,e,f,g,c,3221255296,d,b,a] (.nd .lf [7,e,f,g,c,q,d,h,a] .lf)) [7,e,f,g,c,q,d,b,a] (.nd (.nd .lf [7,e,f,g,c,q,d,a] .lf) [7,e,f,g,c,q,h,b,a] .lf)) [7,e,f,g,c,q,h,a] (.nd (.nd (.nd .lf [7,e,f,g,c,3223338050,d,b,a] .lf) [7,e,f,g,c,3225435200,d,b,a] .lf) [7,e,f,g,c,3229629540,d,b,a] (.nd (.nd .lf [7,e,f,g,c,w116,d,b,a] .lf) [7,e,f,g,c,w34,d,b,a] .lf))) [7,e,f,g,c,w34,b,z,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,w34,b,a] .lf) [7,e,f,g,c,3288349792,d,b,a] .lf) [7,e,f,g,c,3295681538,d,b,a] (.nd (.nd .lf [7,e,f,g,c,3301979172,d,b,a] .lf) [7,e,f,g,c,w29,d,b,a] .lf)) [7,e,f,g,c,w29,h,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,w29,b,w41] .lf) [7,e,f,g,c,3304063072,d,b,a] .lf) [7,e,f,g,c,3304065090,d,b,a] (.nd (.nd .lf [7,e,f,g,c,3304065090,b,a] .lf) [7,e,f,g,c,3304067136,d,b,a] .lf))))

def t265 : BT := .nd t263 [7,e,f,g,c,w17,h,b,a] t264

def t266 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,w23,d,b,a] .lf) [7,e,f,g,c,w23,b,a] (.nd .lf [7,e,f,g,c,w23,b,a,w3] .lf)) [7,e,f,g,c,d,d,b,a] (.nd (.nd .lf [7,e,f,g,c,d,w49,b,a] .lf) [7,e,f,g,c,d,w24,b,a] .lf)) [7,e,f,g,c,d,3304194047,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,3310376088,b,a] .lf) [7,e,f,g,c,d,3319529472,b,a] .lf) [7,e,f,g,c,d,w6,b,a] (.nd (.nd .lf [7,e,f,g,c,d,3319660543,b,a] .lf) [7,e,f,g,c,d,3321658623,b,a] .lf))) [7,e,f,g,c,d,w50,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,3338796152,b,a] .lf) [7,e,f,g,c,d,3353212157,b,a] .lf) [7,e,f,g,c,d,w105,b,a] (.nd (.nd .lf [7,e,f,g,c,d,w35,b,a] .lf) [7,e,f,g,c,d,3354509432,b,a] .lf)) [7,e,f,g,c,d,h,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,3355327615,b,a] .lf) [7,e,f,g,c,d,3355342079,b,a] .lf) [7,e,f,g,c,d,3355565440,b,a] (.nd (.nd .lf [7,e,f,g,c,d,w117,b,a] .lf) [7,e,f,g,c,d,3480354816,b,a] .lf))))

def t267 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,3480477178,b,a] .lf) [7,e,f,g,c,d,3480485887,b,a] (.nd .lf [7,e,f,g,c,d,3488873982,b,a] .lf)) [7,e,f,g,c,d,3489652223,b,a] (.nd (.nd .lf [7,e,f,g,c,d,3489660351,b,a] .lf) [7,e,f,g,c,d,3623288303,b,a] .lf)) [7,e,f,g,c,d,3623812543,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,3757571519,b,a] .lf) [7,e,f,g,c,d,3841474150,b,a] .lf) [7,e,f,g,c,d,3892395520,b,a] (.nd (.nd .lf [7,e,f,g,c,d,3897114192,b,a] .lf) [7,e,f,g,c,d,3975233126,b,a] .lf))) [7,e,f,g,c,d,3975675904,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,3975691366,b,a] .lf) [7,e,f,g,c,d,3975746128,b,a] .lf) [7,e,f,g,c,d,y,b,a] (.nd (.nd .lf [7,e,f,g,c,d,3990714109,b,a] .lf) [7,e,f,g,c,d,4017872858,b,a] .lf)) [7,e,f,g,c,d,w92,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,4026547712,b,a] .lf) [7,e,f,g,c,d,4035722853,b,a] .lf) [7,e,f,g,c,d,4109385318,b,a] (.nd (.nd .lf [7,e,f,g,c,d,4110155776,b,a] .lf) [7,e,f,g,c,d,4110164581,b,a] .lf))))

def t268 : BT := .nd t266 [7,e,f,g,c,d,t,b,a] t267

def t269 : BT := .nd t265 [7,e,f,g,c,3304071268,d,b,a] t268

def t270 : BT := .nd t260 [7,e,f,g,c,3091796560,d,b,a] t269

def t271 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,w10,b,a] .lf) [7,e,f,g,c,d,4124866301,b,a] (.nd .lf [7,e,f,g,c,d,w100,b,a] .lf)) [7,e,f,g,c,d,w81,b,a] (.nd (.nd .lf [7,e,f,g,c,d,4160758272,b,a] .lf) [7,e,f,g,c,d,4160764928,b,a] .lf)) [7,e,f,g,c,d,4160765824,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,4160819712,b,a] .lf) [7,e,f,g,c,d,4160850688,b,a] .lf) [7,e,f,g,c,d,4160864000,b,a] (.nd (.nd .lf [7,e,f,g,c,d,4160864256,b,a] .lf) [7,e,f,g,c,d,b,b,a] .lf)))

def t272 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,4160880592,a] .lf) [7,e,f,g,c,d,b,4160880608,a] (.nd .lf [7,e,f,g,c,d,b,4160880639,a] .lf)) [7,e,f,g,c,d,b,4161404864,a] (.nd (.nd .lf [7,e,f,g,c,d,b,4162977730,a] .lf) [7,e,f,g,c,d,b,4165074880,a] .lf)) [7,e,f,g,c,d,b,4165468160,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,4165538384,a] .lf) [7,e,f,g,c,d,b,4165599104,a] .lf) [7,e,f,g,c,d,b,w72,a] (.nd (.nd .lf [7,e,f,g,c,d,b,4169269220,a] .lf) [7,e,f,g,c,d,b,4169924608,a] .lf)))

def t273 : BT := .nd t271 [7,e,f,g,c,d,b,4160880576,a] t272

def t274 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,w26,a] .lf) [7,e,f,g,c,d,b,w64,a] (.nd .lf [7,e,f,g,c,d,b,4174249973,a] .lf)) [7,e,f,g,c,d,b,4177395712,a] (.nd (.nd .lf [7,e,f,g,c,d,b,z,a] .lf) [7,e,f,g,c,d,b,4177412071,a] .lf)) [7,e,f,g,c,d,b,4177477591,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,4177526663,a] .lf) [7,e,f,g,c,d,b,4177526783,a] .lf) [7,e,f,g,c,d,b,4194435008,a] (.nd (.nd .lf [7,e,f,g,c,d,b,4196532224,a] .lf) [7,e,f,g,c,d,b,4196633410,a] .lf))) [7,e,f,g,c,d,b,4196646722,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,w31,a] .lf) [7,e,f,g,c,d,b,w58,a] .lf) [7,e,f,g,c,d,b,4201381842,a] (.nd (.nd .lf [7,e,f,g,c,d,b,4205838311,a] .lf) [7,e,f,g,c,d,b,4211064775,a] .lf)) [7,e,f,g,c,d,b,4212129689,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,4227858335,a] .lf) [7,e,f,g,c,d,b,4227989472,a] .lf) [7,e,f,g,c,d,b,4243587072,a] (.nd (.nd .lf [7,e,f,g,c,d,b,4243602534,a] .lf) [7,e,f,g,c,d,b,4243701606,a] .lf))))

def t275 : BT := .nd t273 [7,e,f,g,c,d,b,4169933413,a] t274

def t276 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,w65,a] .lf) [7,e,f,g,c,d,b,4244242422,a] (.nd .lf [7,e,f,g,c,d,b,4244455031,a] .lf)) [7,e,f,g,c,d,b,4244504551,a] (.nd (.nd .lf [7,e,f,g,c,d,b,4244520935,a] .lf) [7,e,f,g,c,d,b,4259184573,a] .lf)) [7,e,f,g,c,d,b,4261314495,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,4277272576,a] .lf) [7,e,f,g,c,d,b,4277288038,a] .lf) [7,e,f,g,c,d,b,4277373762,a] (.nd (.nd .lf [7,e,f,g,c,d,b,w82,a] .lf) [7,e,f,g,c,d,b,4277403622,a] .lf))) [7,e,f,g,c,d,b,4277911414,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,4278173543,a] .lf) [7,e,f,g,c,d,b,4278190080,a] .lf) [7,e,f,g,c,d,b,4278304888,a] (.nd (.nd .lf [7,e,f,g,c,d,b,w19,a] .lf) [7,e,f,g,c,d,b,w59,a] .lf)) [7,e,f,g,c,d,b,4280549370,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,4283039736,a] .lf) [7,e,f,g,c,d,b,4285784026,a] .lf) [7,e,f,g,c,d,b,4285792154,a] (.nd (.nd .lf [7,e,f,g,c,d,b,4286570395,a] .lf) [7,e,f,g,c,d,b,4287496189,a] .lf))))

def t277 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,4292868029,a] .lf) [7,e,f,g,c,d,b,4294049790,a] (.nd .lf [7,e,f,g,c,d,b,4294180734,a] .lf)) [7,e,f,g,c,d,b,a] (.nd (.nd .lf [7,e,f,g,c,d,b,a,a] .lf) [7,e,f,g,c,d,b,a,4294836320] .lf)) [7,e,f,g,c,d,b,a,4294836351] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294836800] .lf) [7,e,f,g,c,d,b,a,4294838338] .lf) [7,e,f,g,c,d,b,a,4294840384] (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294844516] .lf) [7,e,f,g,c,d,b,a,4294844928] .lf))) [7,e,f,g,c,d,b,a,w83] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,a,w25] .lf) [7,e,f,g,c,d,b,a,w41] .lf) [7,e,f,g,c,d,b,a,4294852199] (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294852487] .lf) [7,e,f,g,c,d,b,a,4294852607] .lf)) [7,e,f,g,c,d,b,a,4294866109] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294897071] .lf) [7,e,f,g,c,d,b,a,4294901679] .lf) [7,e,f,g,c,d,b,a,4294901840] (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294902336] .lf) [7,e,f,g,c,d,b,a,4294906368] .lf))))

def t278 : BT := .nd t276 [7,e,f,g,c,d,b,4290248623,a] t277

def t279 : BT := .nd t275 [7,e,f,g,c,d,b,4243718016,a] t278

def t280 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294914677] .lf) [7,e,f,g,c,d,b,a,4294917750] (.nd .lf [7,e,f,g,c,d,b,a,4294934592] .lf)) [7,e,f,g,c,d,b,a,4294937344] (.nd (.nd .lf [7,e,f,g,c,d,b,a,w85] .lf) [7,e,f,g,c,d,b,a,4294941522] .lf)) [7,e,f,g,c,d,b,a,4294945639] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294950758] .lf) [7,e,f,g,c,d,b,a,w16] .lf) [7,e,f,g,c,d,b,a,w66] (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294951833] .lf) [7,e,f,g,c,d,b,a,4294953850] .lf)))

def t281 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294958490] .lf) [7,e,f,g,c,d,b,a,4294959741] (.nd .lf [7,e,f,g,c,d,b,a,4294966398] .lf)) [7,e,f,g,c,d,b,a,w3] (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294967199] .lf) [7,e,f,g,c,d,b,a,4294967234] .lf)) [7,e,f,g,c,d,b,a,4294967248] (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294967269] .lf) [7,e,f,g,c,d,b,a,4294967270] .lf) [7,e,f,g,c,d,b,a,4294967288] (.nd (.nd .lf [7,e,f,g,c,d,b,a,4294967295] .lf) [7,e,f,g,c,d,b,4294836320] .lf)))

def t282 : BT := .nd t280 [7,e,f,g,c,d,b,a,4294955640] t281

def t283 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,b,w25] .lf) [7,e,f,g,c,d,b,w41,w3] (.nd .lf [7,e,f,g,c,d,b,4294901840] .lf)) [7,e,f,g,c,d,b,4294934592] (.nd (.nd .lf [7,e,f,g,c,d,b,w16] .lf) [7,e,f,g,c,d,b,w66,w3] .lf)) [7,e,f,g,c,d,4160880576,a] (.nd (.nd (.nd .lf [7,e,f,g,c,d,4160880592,a] .lf) [7,e,f,g,c,d,4160880608,a] .lf) [7,e,f,g,c,d,4161404864,a] (.nd (.nd .lf [7,e,f,g,c,d,w26,a] .lf) [7,e,f,g,c,d,w64,a,w3] .lf))) [7,e,f,g,c,d,4194435008,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,d,w31,a] .lf) [7,e,f,g,c,d,w58,a,w3] .lf) [7,e,f,g,c,d,4227989472,a] (.nd (.nd .lf [7,e,f,g,c,d,w19,a] .lf) [7,e,f,g,c,d,w59,a,w3] .lf)) [7,e,f,g,c,w49,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,w24,b,a] .lf) [7,e,f,g,c,w6,h,b,a] .lf) [7,e,f,g,c,w50,b,a] (.nd (.nd .lf [7,e,f,g,c,w105,h,b,a] .lf) [7,e,f,g,c,w35,b,a] .lf))))

def t284 : BT := .nd t282 [7,e,f,g,c,d,b,4294840384] t283

def t285 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,h,t,b,a] .lf) [7,e,f,g,c,h,y,b,a] (.nd .lf [7,e,f,g,c,h,w92,b,a] .lf)) [7,e,f,g,c,h,w10,b,a] (.nd (.nd .lf [7,e,f,g,c,h,w100,b,a] .lf) [7,e,f,g,c,h,w81,b,a] .lf)) [7,e,f,g,c,h,b,b,a] (.nd (.nd (.nd .lf [7,e,f,g,c,h,b,w72,a] .lf) [7,e,f,g,c,h,b,w64,a] .lf) [7,e,f,g,c,h,b,z,a] (.nd (.nd .lf [7,e,f,g,c,h,b,w58,a] .lf) [7,e,f,g,c,h,b,w65,a] .lf))) [7,e,f,g,c,h,b,w82,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,h,b,w59,a] .lf) [7,e,f,g,c,h,b,4294049790,a] .lf) [7,e,f,g,c,h,b,4294180734,a] (.nd (.nd .lf [7,e,f,g,c,h,b,a] .lf) [7,e,f,g,c,h,b,a,a] .lf)) [7,e,f,g,c,h,b,a,w83] (.nd (.nd (.nd .lf [7,e,f,g,c,h,b,a,w41] .lf) [7,e,f,g,c,h,b,a,w84] .lf) [7,e,f,g,c,h,b,a,w85] (.nd (.nd .lf [7,e,f,g,c,h,b,a,w66] .lf) [7,e,f,g,c,h,b,a,4294966398] .lf))))

def t286 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,c,3841474150,b,a] .lf) [7,e,f,g,c,3975233126,b,a] (.nd .lf [7,e,f,g,c,3975691366,b,a] .lf)) [7,e,f,g,c,y,b,a] (.nd (.nd .lf [7,e,f,g,c,w92,b,a] .lf) [7,e,f,g,c,4109385318,b,a] .lf)) [7,e,f,g,c,b,4243602534,a] (.nd (.nd (.nd .lf [7,e,f,g,w61,d,b,a] .lf) [7,e,f,g,w36,d,b,a] .lf) [7,e,f,g,s,d,b,a] (.nd (.nd .lf [7,e,f,g,w37,d,b,a] .lf) [7,e,f,g,w51,d,b,a] .lf))) [7,e,f,g,w52,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,g,2940731392,k,d,b,a] .lf) [7,e,f,g,w38,d,b,a] .lf) [7,e,f,g,k,k,d,b,a] (.nd (.nd .lf [7,e,f,g,k,w22,d,b,a] .lf) [7,e,f,g,k,u,d,b,a] .lf)) [7,e,f,g,k,w104,d,b,a] (.nd (.nd (.nd .lf [7,e,f,g,k,3217945213,d,b,a] .lf) [7,e,f,g,k,w17,d,b,a] .lf) [7,e,f,g,k,w29,d,b,a] (.nd (.nd .lf [7,e,f,g,k,d,d,b,a] .lf) [7,e,f,g,k,d,w6,b,a] .lf))))

def t287 : BT := .nd t285 [7,e,f,g,c,h,b,a,w3] t286

def t288 : BT := .nd t284 [7,e,f,g,c,h,h,b,a] t287

def t289 : BT := .nd t279 [7,e,f,g,c,d,b,a,w84] t288

def t290 : BT := .nd t270 [7,e,f,g,c,d,4110171238,b,a] t289

def t291 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,k,d,t,b,a] .lf) [7,e,f,g,k,d,y,b,a] (.nd .lf [7,e,f,g,k,d,w92,b,a] .lf)) [7,e,f,g,k,d,w10,b,a] (.nd (.nd .lf [7,e,f,g,k,d,w81,b,a] .lf) [7,e,f,g,k,d,b,b,a] .lf)) [7,e,f,g,k,d,b,w72,a] (.nd (.nd (.nd .lf [7,e,f,g,k,d,b,w64,a] .lf) [7,e,f,g,k,d,b,z,a] .lf) [7,e,f,g,k,d,b,w58,a] (.nd (.nd .lf [7,e,f,g,k,d,b,w65,a] .lf) [7,e,f,g,k,d,b,w82,a] .lf)))

def t292 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,g,k,d,b,4283039736,a] .lf) [7,e,f,g,k,d,b,a] (.nd .lf [7,e,f,g,k,d,b,a,a] .lf)) [7,e,f,g,k,d,b,a,w83] (.nd (.nd .lf [7,e,f,g,k,d,b,a,w41] .lf) [7,e,f,g,k,d,b,a,w84] .lf)) [7,e,f,g,k,d,b,a,w85] (.nd (.nd (.nd .lf [7,e,f,g,k,d,b,a,w66] .lf) [7,e,f,g,k,d,b,a,4294955640] .lf) [7,e,f,g,k,d,b,a,w3] (.nd (.nd .lf [7,e,f,g,k,h,b,a] .lf) [7,e,f,g,k,y,b,a] .lf)))

def t293 : BT := .nd t291 [7,e,f,g,k,d,b,w59,a] t292

def t294 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,g,w22,d,y,b,a] .lf) [7,e,f,g,w22,y,b,a] (.nd .lf [7,e,f,g,u,d,y,b,a] .lf)) [7,e,f,g,u,y,b,a] (.nd (.nd .lf [7,e,f,w91,c,d,b,a] .lf) [7,e,f,w96,c,d,b,a] .lf)) [7,e,f,w97,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,w78,c,d,b,a] .lf) [7,e,f,w103,c,d,b,a] .lf) [7,e,f,w79,c,d,b,a] (.nd (.nd .lf [7,e,f,984481792,l,c,d,b,a] .lf) [7,e,f,w98,c,d,b,a] .lf))) [7,e,f,l,l,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,l,w2,c,d,b,a] .lf) [7,e,f,l,w2,c,b,a] .lf) [7,e,f,l,j,c,d,b,a] (.nd (.nd .lf [7,e,f,l,r,c,d,b,a] .lf) [7,e,f,l,x,c,d,b,a] .lf)) [7,e,f,l,x,d,b,a] (.nd (.nd (.nd .lf [7,e,f,l,w8,c,d,b,a] .lf) [7,e,f,l,w18,c,d,b,a] .lf) [7,e,f,l,w14,c,d,b,a] (.nd (.nd .lf [7,e,f,l,c,c,d,b,a] .lf) [7,e,f,l,c,k,d,b,a] .lf))))

def t295 : BT := .nd t293 [7,e,f,g,k,w92,b,a] t294

def t296 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,l,c,u,d,b,a] .lf) [7,e,f,l,c,3136273271,d,b,a] (.nd .lf [7,e,f,l,c,w17,d,b,a] .lf)) [7,e,f,l,c,w29,d,b,a] (.nd (.nd .lf [7,e,f,l,c,d,d,b,a] .lf) [7,e,f,l,c,d,3310376088,b,a] .lf)) [7,e,f,l,c,d,w6,b,a] (.nd (.nd (.nd .lf [7,e,f,l,c,d,h,b,a] .lf) [7,e,f,l,c,d,t,b,a] .lf) [7,e,f,l,c,d,y,b,a] (.nd (.nd .lf [7,e,f,l,c,d,w10,b,a] .lf) [7,e,f,l,c,d,w81,b,a] .lf)))

def t297 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,l,c,d,b,w72,a] .lf) [7,e,f,l,c,d,b,w64,a] (.nd .lf [7,e,f,l,c,d,b,z,a] .lf)) [7,e,f,l,c,d,b,w58,a] (.nd (.nd .lf [7,e,f,l,c,d,b,4205838311,a] .lf) [7,e,f,l,c,d,b,w65,a] .lf)) [7,e,f,l,c,d,b,w82,a] (.nd (.nd (.nd .lf [7,e,f,l,c,d,b,4278173543,a] .lf) [7,e,f,l,c,d,b,w59,a] .lf) [7,e,f,l,c,d,b,a] (.nd (.nd .lf [7,e,f,l,c,d,b,a,a] .lf) [7,e,f,l,c,d,b,a,w83] .lf)))

def t298 : BT := .nd t296 [7,e,f,l,c,d,b,b,a] t297

def t299 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,l,c,d,b,a,w84] .lf) [7,e,f,l,c,d,b,a,w85] (.nd .lf [7,e,f,l,c,d,b,a,4294945639] .lf)) [7,e,f,l,c,d,b,a,w66] (.nd (.nd .lf [7,e,f,l,c,d,b,a,w3] .lf) [7,e,f,l,c,h,b,a] .lf)) [7,e,f,l,c,y,b,a] (.nd (.nd (.nd .lf [7,e,f,l,k,d,b,a] .lf) [7,e,f,w2,w99,c,d,b,a] .lf) [7,e,f,w2,w99,c,b,a] (.nd (.nd .lf [7,e,f,w2,j,c,d,b,a] .lf) [7,e,f,w2,j,c,b,a] .lf))) [7,e,f,w2,c,u,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,w2,c,w6,b,a] .lf) [7,e,f,w99,c,d,b,a] .lf) [7,e,f,w86,c,d,b,a] (.nd (.nd .lf [7,e,f,1059192832,j,c,d,b,a] .lf) [7,e,f,w63,c,d,b,a] .lf)) [7,e,f,j,j,c,d,b,a] (.nd (.nd (.nd .lf [7,e,f,j,r,c,d,b,a] .lf) [7,e,f,j,x,c,d,b,a] .lf) [7,e,f,j,x,d,b,a] (.nd (.nd .lf [7,e,f,j,w8,c,d,b,a] .lf) [7,e,f,j,w18,c,d,b,a] .lf))))

def t300 : BT := .nd t298 [7,e,f,l,c,d,b,a,w41] t299

def t301 : BT := .nd t295 [7,e,f,l,c,w22,d,b,a] t300

def t302 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,j,c,c,d,b,a] .lf) [7,e,f,j,c,k,d,b,a] (.nd .lf [7,e,f,j,c,w22,d,b,a] .lf)) [7,e,f,j,c,u,d,b,a] (.nd (.nd .lf [7,e,f,j,c,w104,d,b,a] .lf) [7,e,f,j,c,w17,d,b,a] .lf)) [7,e,f,j,c,w116,d,b,a] (.nd (.nd (.nd .lf [7,e,f,j,c,w29,d,b,a] .lf) [7,e,f,j,c,d,d,b,a] .lf) [7,e,f,j,c,d,w6,b,a] (.nd (.nd .lf [7,e,f,j,c,d,h,b,a] .lf) [7,e,f,j,c,d,t,b,a] .lf)))

def t303 : BT := (.nd (.nd (.nd (.nd .lf [7,e,f,j,c,d,w10,b,a] .lf) [7,e,f,j,c,d,w81,b,a] (.nd .lf [7,e,f,j,c,d,b,b,a] .lf)) [7,e,f,j,c,d,b,w72,a] (.nd (.nd .lf [7,e,f,j,c,d,b,w64,a] .lf) [7,e,f,j,c,d,b,z,a] .lf)) [7,e,f,j,c,d,b,w58,a] (.nd (.nd (.nd .lf [7,e,f,j,c,d,b,w65,a] .lf) [7,e,f,j,c,d,b,w82,a] .lf) [7,e,f,j,c,d,b,w59,a] (.nd (.nd .lf [7,e,f,j,c,d,b,4280549370,a] .lf) [7,e,f,j,c,d,b,4294180734,a] .lf)))

def t304 : BT := .nd t302 [7,e,f,j,c,d,y,b,a] t303

def t305 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,j,c,d,b,a,a] .lf) [7,e,f,j,c,d,b,a,w83] (.nd .lf [7,e,f,j,c,d,b,a,w41] .lf)) [7,e,f,j,c,d,b,a,w84] (.nd (.nd .lf [7,e,f,j,c,d,b,a,w85] .lf) [7,e,f,j,c,d,b,a,w66] .lf)) [7,e,f,j,c,d,b,a,4294953850] (.nd (.nd (.nd .lf [7,e,f,j,c,d,b,a,w3] .lf) [7,e,f,j,c,h,b,a] .lf) [7,e,f,j,c,y,b,a] (.nd (.nd .lf [7,e,f,j,k,d,b,a] .lf) [7,e,f,r,c,d,b,a] .lf))) [7,e,f,1167353005,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,x,c,u,d,b,a] .lf) [7,e,f,x,u,d,b,a] .lf) [7,e,f,x,d,w6,b,a] (.nd (.nd .lf [7,e,f,2153781314,c,d,b,a] .lf) [7,e,f,w18,c,w60,d,b,a] .lf)) [7,e,f,w14,u,d,b,a] (.nd (.nd (.nd .lf [7,e,f,c,s,d,b,a] .lf) [7,e,f,c,w60,d,b,a] .lf) [7,e,f,c,3127089986,d,b,a] (.nd (.nd .lf [7,e,f,c,3127610178,d,b,a] .lf) [7,e,f,c,u,d,b,w58,a] .lf))))

def t306 : BT := .nd t304 [7,e,f,j,c,d,b,a] t305

def t307 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,f,c,u,h,b,a] .lf) [7,e,f,c,3136273271,d,b,a] (.nd .lf [7,e,f,c,w104,d,b,a] .lf)) [7,e,f,c,w116,d,b,a] (.nd (.nd .lf [7,e,f,c,3301979172,d,b,a] .lf) [7,e,f,c,d,3310376088,b,a] .lf)) [7,e,f,c,d,w6,b,a] (.nd (.nd (.nd .lf [7,e,f,c,d,3353212157,b,a] .lf) [7,e,f,c,d,3990714109,b,a] .lf) [7,e,f,c,d,4124866301,b,a] (.nd (.nd .lf [7,e,f,c,d,b,4196633410,a] .lf) [7,e,f,c,d,b,4292868029,a] .lf))) [7,e,f,c,w6,h,b,a] (.nd (.nd (.nd (.nd .lf [7,e,f,c,w6,y,b,a] .lf) [7,e,f,k,u,d,b,a] .lf) [7,e,f,k,w104,d,b,a] (.nd (.nd .lf [7,e,f,k,d,w6,b,a] .lf) [7,e,w62,g,c,d,b,a] .lf)) [7,e,w44,g,c,d,b,a] (.nd (.nd (.nd .lf [7,e,o,g,c,d,b,a] .lf) [7,e,o,c,d,b,a] .lf) [7,e,838959680,i,g,c,d,b,a] (.nd (.nd .lf [7,e,w68,g,c,d,b,a] .lf) [7,e,w54,g,c,d,b,a] .lf))))

def t308 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,w27,g,c,d,b,a] .lf) [7,e,i,i,g,c,d,b,a] (.nd .lf [7,e,i,w71,g,c,d,b,a] .lf)) [7,e,i,w46,g,c,d,b,a] (.nd (.nd .lf [7,e,i,g,g,c,d,b,a] .lf) [7,e,i,g,l,c,d,b,a] .lf)) [7,e,i,g,w2,c,d,b,a] (.nd (.nd (.nd .lf [7,e,i,g,w2,c,b,a] .lf) [7,e,i,g,j,c,d,b,a] .lf) [7,e,i,g,r,c,d,b,a] (.nd (.nd .lf [7,e,i,g,x,c,d,b,a] .lf) [7,e,i,g,x,d,b,a] .lf))) [7,e,i,g,w8,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,e,i,g,w18,c,d,b,a] .lf) [7,e,i,g,w14,c,d,b,a] .lf) [7,e,i,g,c,c,d,b,a] (.nd (.nd .lf [7,e,i,g,c,k,d,b,a] .lf) [7,e,i,g,c,w22,d,b,a] .lf)) [7,e,i,g,c,u,d,b,a] (.nd (.nd (.nd .lf [7,e,i,g,c,3217945213,d,b,a] .lf) [7,e,i,g,c,w17,d,b,a] .lf) [7,e,i,g,c,w29,d,b,a] (.nd (.nd .lf [7,e,i,g,c,d,d,b,a] .lf) [7,e,i,g,c,d,w6,b,a] .lf))))

def t309 : BT := .nd t307 [7,e,w114,i,g,c,d,b,a] t308

def t310 : BT := .nd t306 [7,e,f,c,u,d,b,a] t309

def t311 : BT := .nd t301 [7,e,f,j,w14,c,d,b,a] t310

def t312 : BT := (.nd (.nd (.nd (.nd .lf [7,e,i,g,c,d,w117,b,a] .lf) [7,e,i,g,c,d,t,b,a] (.nd .lf [7,e,i,g,c,d,y,b,a] .lf)) [7,e,i,g,c,d,w10,b,a] (.nd (.nd .lf [7,e,i,g,c,d,w100,b,a] .lf) [7,e,i,g,c,d,w81,b,a] .lf)) [7,e,i,g,c,d,b,b,a] (.nd (.nd (.nd .lf [7,e,i,g,c,d,b,w72,a] .lf) [7,e,i,g,c,d,b,w64,a] .lf) [7,e,i,g,c,d,b,z,a] (.nd (.nd .lf [7,e,i,g,c,d,b,w58,a] .lf) [7,e,i,g,c,d,b,w65,a] .lf)))

def t313 : BT := (.nd (.nd (.nd (.nd .lf [7,e,i,g,c,d,b,w59,a] .lf) [7,e,i,g,c,d,b,4287496189,a] (.nd .lf [7,e,i,g,c,d,b,a] .lf)) [7,e,i,g,c,d,b,a,a] (.nd (.nd .lf [7,e,i,g,c,d,b,a,w83] .lf) [7,e,i,g,c,d,b,a,w41] .lf)) [7,e,i,g,c,d,b,a,w84] (.nd (.nd (.nd .lf [7,e,i,g,c,d,b,a,w85] .lf) [7,e,i,g,c,d,b,a,w66] .lf) [7,e,i,g,c,d,b,a,4294959741] (.nd (.nd .lf [7,e,i,g,c,d,b,a,w3] .lf) [7,e,i,g,c,h,b,a] .lf)))

def t314 : BT := .nd t312 [7,e,i,g,c,d,b,w82,a] t313

def t315 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,e,i,g,k,d,b,a] .lf) [7,e,i,l,c,d,b,a] (.nd .lf [7,e,i,j,c,d,b,a] .lf)) [7,e,i,r,c,d,b,a] (.nd (.nd .lf [7,e,i,c,u,d,b,a] .lf) [7,e,i,c,d,w6,b,a] .lf)) [7,e,g,l,c,d,w10,b,a] (.nd (.nd (.nd .lf [7,e,g,w2,c,t,b,a] .lf) [7,e,g,x,d,t,b,a] .lf) [7,e,g,c,2966172261,d,b,a] (.nd (.nd .lf [7,e,g,c,d,w117,b,a] .lf) [7,e,g,c,d,t,b,a] .lf))) [7,e,g,c,d,3480477178,b,a] (.nd (.nd (.nd (.nd .lf [7,e,g,c,h,t,b,a] .lf) [7,e,g,c,t,y,b,a] .lf) [7,e,g,k,d,t,b,a] (.nd (.nd .lf [7,e,l,c,d,t,b,a] .lf) [7,e,l,c,d,w10,b,a] .lf)) [7,e,j,c,d,t,b,a] (.nd (.nd (.nd .lf [7,e,c,u,d,t,b,a] .lf) [7,e,c,d,w6,t,b,a] .lf) [7,m,f,g,c,d,b,a] (.nd (.nd .lf [7,m,f,c,d,b,a] .lf) [7,w28,f,g,c,d,b,a] .lf))))

def t316 : BT := .nd t314 [7,e,i,g,c,y,b,a] t315

def t317 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,w1,f,g,c,k,d,a] .lf) [7,w1,f,g,c,d,z,a] (.nd .lf [7,654951032,f,g,c,d,b,a] .lf)) [7,788644472,f,g,c,d,b,a] (.nd (.nd .lf [7,w43,g,c,d,b,z,a] .lf) [7,f,922862200,g,c,d,b,a] .lf)) [7,f,922870392,g,c,d,b,a] (.nd (.nd (.nd .lf [7,f,w106,g,c,d,b,a] .lf) [7,f,i,g,w2,c,b,a] .lf) [7,f,i,g,x,d,b,a] (.nd (.nd .lf [7,f,i,g,c,d,h,b,a] .lf) [7,f,i,g,c,d,t,b,a] .lf))) [7,f,i,g,c,d,b,a] (.nd (.nd (.nd (.nd .lf [7,f,i,g,c,h,b,a] .lf) [7,f,i,g,c,y,b,a] .lf) [7,f,i,g,k,d,b,a] (.nd (.nd .lf [7,f,i,l,c,d,b,a] .lf) [7,f,i,j,c,d,b,a] .lf)) [7,f,i,r,c,d,b,a] (.nd (.nd (.nd .lf [7,f,i,c,u,d,b,a] .lf) [7,f,i,c,d,w6,b,a] .lf) [7,f,w77,c,d,b,z,a] (.nd (.nd .lf [7,f,g,w2,c,k,b,a] .lf) [7,f,g,w2,c,b,z,a] .lf))))

def t318 : BT := (.nd (.nd (.nd (.nd (.nd .lf [7,f,g,j,c,h,b,a] .lf) [7,f,g,j,k,d,b,a] (.nd .lf [7,f,g,w115,c,d,b,a] .lf)) [7,f,g,x,k,d,b,a] (.nd (.nd .lf [7,f,g,x,d,b,z,a] .lf) [7,f,g,w8,k,d,b,a] .lf)) [7,f,g,2269237368,c,d,b,a] (.nd (.nd (.nd .lf [7,f,g,w14,k,d,b,a] .lf) [7,f,g,w32,d,b,z,a] .lf) [7,f,g,c,2936132216,d,b,a] (.nd (.nd .lf [7,f,g,c,2940846200,d,b,a] .lf) [7,f,g,c,k,d,b,a] .lf))) [7,f,g,c,k,h,b,a] (.nd (.nd (.nd (.nd .lf [7,f,g,c,k,y,b,a] .lf) [7,f,g,c,k,w92,b,a] .lf) [7,f,g,c,3217945213,d,b,a] (.nd (.nd .lf [7,f,g,c,w34,b,z,a] .lf) [7,f,g,c,d,3338796152,b,a] .lf)) [7,f,g,c,d,w117,b,a] (.nd (.nd (.nd .lf [7,f,g,c,d,b,z,a] .lf) [7,f,g,c,d,b,4177412071,a] .lf) [7,f,g,c,d,b,4177477591,a] (.nd (.nd .lf [7,f,g,c,d,b,4278304888,a] .lf) [7,f,g,c,h,b,z,a] .lf))))

def t319 : BT := .nd t317 [7,f,g,j,c,d,h,b,a] t318

def t320 : BT := .nd t316 [7,w1,f,i,g,c,d,a] t319

def t321 : BT := (.nd (.nd (.nd (.nd .lf [7,f,g,k,w22,d,b,a] .lf) [7,f,g,k,u,d,b,a] (.nd .lf [7,f,g,k,d,b,w72,a] .lf)) [7,f,g,k,d,b,z,a] (.nd (.nd .lf [7,f,g,k,d,b,w59,a] .lf) [7,f,l,c,k,d,b,a] .lf)) [7,f,l,c,d,b,z,a] (.nd (.nd (.nd .lf [7,f,j,c,k,d,b,a] .lf) [7,f,j,c,d,h,b,a] .lf) [7,f,j,c,d,b,z,a] (.nd (.nd .lf [7,f,j,c,h,b,a] .lf) [7,f,j,k,d,b,a] .lf)))

def t322 : BT := (.nd (.nd (.nd (.nd .lf [7,f,c,k,w104,d,b,a] .lf) [7,f,c,k,d,w6,b,a] (.nd .lf [7,f,c,u,d,b,z,a] .lf)) [7,f,c,d,w6,b,z,a] (.nd (.nd .lf [7,f,k,u,d,b,a] .lf) [7,i,g,c,d,h,b,a] .lf)) [7,i,g,c,d,t,b,a] (.nd (.nd (.nd .lf [7,i,g,c,d,w10,b,a] .lf) [7,i,g,c,d,b,z,a] .lf) [7,i,g,c,h,b,a] (.nd (.nd .lf [7,g,c,k,d,t,b,a] .lf) [7,g,c,d,t,b,z,a] .lf)))

def t323 : BT := .nd t321 [7,f,c,k,u,d,b,a] t322

def t324 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,w55,e,f,g,c,d,b,a] .lf) [8,w20,e,f,g,c,d,b,a] (.nd .lf [8,w0,e,f,g,c,d,b] .lf)) [8,w0,e,f,g,c,d,b,a] (.nd (.nd .lf [8,n,e,f,g,c,d,b,a] .lf) [8,n,e,f,c,d,b,a] .lf)) [8,w40,e,f,g,c,d,b,a] (.nd (.nd (.nd .lf [8,w56,e,f,g,c,d,b,a] .lf) [8,w45,e,f,g,c,d,b,a] .lf) [8,w21,e,f,g,c,d,b,a] (.nd (.nd .lf [8,e,e,f,g,c,d,b,a] .lf) [8,e,w1,f,g,c,d,b,a] .lf))) [8,e,w1,f,g,c,d,a] (.nd (.nd (.nd (.nd .lf [8,e,w,f,g,c,d,b,a] .lf) [8,e,w80,f,g,c,d,b,a] .lf) [8,e,w70,f,g,c,d,b,a] (.nd (.nd .lf [8,e,w57,f,g,c,d,b,a] .lf) [8,e,w4,f,g,c,d,b,a] .lf)) [8,e,f,f,g,c,d,b,a] (.nd (.nd (.nd .lf [8,e,f,i,g,c,d,b,a] .lf) [8,e,f,w71,g,c,d,b,a] .lf) [8,e,f,w46,g,c,d,b,a] (.nd (.nd .lf [8,e,f,g,g,c,d,b,a] .lf) [8,e,f,g,l,c,d,b,a] .lf))))

def t325 : BT := .nd t323 [8,96,e,f,g,c,d,b,a] t324

def t326 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,e,f,g,w2,c,b,a] .lf) [8,e,f,g,j,c,d,b,a] (.nd .lf [8,e,f,g,x,c,d,b,a] .lf)) [8,e,f,g,x,d,b,a] (.nd (.nd .lf [8,e,f,g,w8,c,d,b,a] .lf) [8,e,f,g,w18,c,d,b,a] .lf)) [8,e,f,g,w14,c,d,b,a] (.nd (.nd (.nd .lf [8,e,f,g,c,c,d,b,a] .lf) [8,e,f,g,c,k,d,b,a] .lf) [8,e,f,g,c,w22,d,b,a] (.nd (.nd .lf [8,e,f,g,c,u,d,b,a] .lf) [8,e,f,g,c,w17,d,b,a] .lf))) [8,e,f,g,c,w29,d,b,a] (.nd (.nd (.nd (.nd .lf [8,e,f,g,c,d,d,b,a] .lf) [8,e,f,g,c,d,w6,b,a] .lf) [8,e,f,g,c,d,h,b,a] (.nd (.nd .lf [8,e,f,g,c,d,t,b,a] .lf) [8,e,f,g,c,d,y,b,a] .lf)) [8,e,f,g,c,d,w10,b,a] (.nd (.nd (.nd .lf [8,e,f,g,c,d,w81,b,a] .lf) [8,e,f,g,c,d,b,b,a] .lf) [8,e,f,g,c,d,b,w72,a] (.nd (.nd .lf [8,e,f,g,c,d,b,w64,a] .lf) [8,e,f,g,c,d,b,z,a] .lf))))

def t327 : BT := (.nd (.nd (.nd (.nd (.nd .lf [8,e,f,g,c,d,b,w65,a] .lf) [8,e,f,g,c,d,b,w82,a] (.nd .lf [8,e,f,g,c,d,b,w59,a] .lf)) [8,e,f,g,c,d,b,a] (.nd (.nd .lf [8,e,f,g,c,d,b,a,a] .lf) [8,e,f,g,c,d,b,a,w83] .lf)) [8,e,f,g,c,d,b,a,w41] (.nd (.nd (.nd .lf [8,e,f,g,c,d,b,a,w84] .lf) [8,e,f,g,c,d,b,a,w85] .lf) [8,e,f,g,c,d,b,a,w66] (.nd (.nd .lf [8,e,f,g,c,d,b,a,w3] .lf) [8,e,f,g,c,h,b,a] .lf))) [8,e,f,g,c,y,b,a] (.nd (.nd (.nd (.nd .lf [8,e,f,g,k,d,b,a] .lf) [8,e,f,l,c,d,b,a] .lf) [8,e,f,j,c,d,b,a] (.nd (.nd .lf [8,e,f,c,u,d,b,a] .lf) [8,e,f,c,d,w6,b,a] .lf)) [8,e,i,g,c,d,b,a] (.nd (.nd (.nd .lf [8,e,g,c,d,t,b,a] .lf) [8,f,i,g,c,d,b,a] .lf) [8,f,g,c,k,d,b,a] (.nd (.nd .lf [8,f,g,c,d,b,z,a] .lf) [9,e,f,g,c,d,b,a] .lf))))

def t328 : BT := .nd t326 [8,e,f,g,c,d,b,w58,a] t327

def t329 : BT := .nd t325 [8,e,f,g,w2,c,d,b,a] t328

def t330 : BT := .nd t320 [7,f,g,c,y,b,z,a] t329

def t331 : BT := .nd t311 [7,e,i,g,c,d,h,b,a] t330

def t332 : BT := .nd t290 [7,e,f,g,k,d,h,b,a] t331

def t333 : BT := .nd t249 [7,e,f,g,j,c,d,b,a] t332

def t334 : BT := .nd t166 [6,m,f,c,s,d,b,a] t333

def chk (k : List ℕ) := stepOK M_ Y_ PD_ PM_ G_ t334 k []

set_option maxRecDepth 100000 in
theorem h0 : treeTest chk t0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : treeTest chk t1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2 : treeTest chk t2 = true := treeTest_node (by decide +kernel) h0 h1

set_option maxRecDepth 100000 in
theorem h3 : treeTest chk t3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h4 : treeTest chk t4 = true := treeTest_node (by decide +kernel) h2 h3

set_option maxRecDepth 100000 in
theorem h5 : treeTest chk t5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h6 : treeTest chk t6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h7 : treeTest chk t7 = true := treeTest_node (by decide +kernel) h5 h6

set_option maxRecDepth 100000 in
theorem h8 : treeTest chk t8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h9 : treeTest chk t9 = true := treeTest_node (by decide +kernel) h7 h8

set_option maxRecDepth 100000 in
theorem h10 : treeTest chk t10 = true := treeTest_node (by decide +kernel) h4 h9

set_option maxRecDepth 100000 in
theorem h11 : treeTest chk t11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h12 : treeTest chk t12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h13 : treeTest chk t13 = true := treeTest_node (by decide +kernel) h11 h12

set_option maxRecDepth 100000 in
theorem h14 : treeTest chk t14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h15 : treeTest chk t15 = true := treeTest_node (by decide +kernel) h13 h14

set_option maxRecDepth 100000 in
theorem h16 : treeTest chk t16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h17 : treeTest chk t17 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h18 : treeTest chk t18 = true := treeTest_node (by decide +kernel) h16 h17

set_option maxRecDepth 100000 in
theorem h19 : treeTest chk t19 = true := treeTest_node (by decide +kernel) h15 h18

set_option maxRecDepth 100000 in
theorem h20 : treeTest chk t20 = true := treeTest_node (by decide +kernel) h10 h19

set_option maxRecDepth 100000 in
theorem h21 : treeTest chk t21 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h22 : treeTest chk t22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h23 : treeTest chk t23 = true := treeTest_node (by decide +kernel) h21 h22

set_option maxRecDepth 100000 in
theorem h24 : treeTest chk t24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h25 : treeTest chk t25 = true := treeTest_node (by decide +kernel) h23 h24

set_option maxRecDepth 100000 in
theorem h26 : treeTest chk t26 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h27 : treeTest chk t27 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h28 : treeTest chk t28 = true := treeTest_node (by decide +kernel) h26 h27

set_option maxRecDepth 100000 in
theorem h29 : treeTest chk t29 = true := treeTest_node (by decide +kernel) h25 h28

set_option maxRecDepth 100000 in
theorem h30 : treeTest chk t30 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h31 : treeTest chk t31 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h32 : treeTest chk t32 = true := treeTest_node (by decide +kernel) h30 h31

set_option maxRecDepth 100000 in
theorem h33 : treeTest chk t33 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h34 : treeTest chk t34 = true := treeTest_node (by decide +kernel) h32 h33

set_option maxRecDepth 100000 in
theorem h35 : treeTest chk t35 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h36 : treeTest chk t36 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h37 : treeTest chk t37 = true := treeTest_node (by decide +kernel) h35 h36

set_option maxRecDepth 100000 in
theorem h38 : treeTest chk t38 = true := treeTest_node (by decide +kernel) h34 h37

set_option maxRecDepth 100000 in
theorem h39 : treeTest chk t39 = true := treeTest_node (by decide +kernel) h29 h38

set_option maxRecDepth 100000 in
theorem h40 : treeTest chk t40 = true := treeTest_node (by decide +kernel) h20 h39

set_option maxRecDepth 100000 in
theorem h41 : treeTest chk t41 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h42 : treeTest chk t42 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h43 : treeTest chk t43 = true := treeTest_node (by decide +kernel) h41 h42

set_option maxRecDepth 100000 in
theorem h44 : treeTest chk t44 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h45 : treeTest chk t45 = true := treeTest_node (by decide +kernel) h43 h44

set_option maxRecDepth 100000 in
theorem h46 : treeTest chk t46 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h47 : treeTest chk t47 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h48 : treeTest chk t48 = true := treeTest_node (by decide +kernel) h46 h47

set_option maxRecDepth 100000 in
theorem h49 : treeTest chk t49 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h50 : treeTest chk t50 = true := treeTest_node (by decide +kernel) h48 h49

set_option maxRecDepth 100000 in
theorem h51 : treeTest chk t51 = true := treeTest_node (by decide +kernel) h45 h50

set_option maxRecDepth 100000 in
theorem h52 : treeTest chk t52 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h53 : treeTest chk t53 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h54 : treeTest chk t54 = true := treeTest_node (by decide +kernel) h52 h53

set_option maxRecDepth 100000 in
theorem h55 : treeTest chk t55 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h56 : treeTest chk t56 = true := treeTest_node (by decide +kernel) h54 h55

set_option maxRecDepth 100000 in
theorem h57 : treeTest chk t57 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h58 : treeTest chk t58 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h59 : treeTest chk t59 = true := treeTest_node (by decide +kernel) h57 h58

set_option maxRecDepth 100000 in
theorem h60 : treeTest chk t60 = true := treeTest_node (by decide +kernel) h56 h59

set_option maxRecDepth 100000 in
theorem h61 : treeTest chk t61 = true := treeTest_node (by decide +kernel) h51 h60

set_option maxRecDepth 100000 in
theorem h62 : treeTest chk t62 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h63 : treeTest chk t63 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h64 : treeTest chk t64 = true := treeTest_node (by decide +kernel) h62 h63

set_option maxRecDepth 100000 in
theorem h65 : treeTest chk t65 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h66 : treeTest chk t66 = true := treeTest_node (by decide +kernel) h64 h65

set_option maxRecDepth 100000 in
theorem h67 : treeTest chk t67 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h68 : treeTest chk t68 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h69 : treeTest chk t69 = true := treeTest_node (by decide +kernel) h67 h68

set_option maxRecDepth 100000 in
theorem h70 : treeTest chk t70 = true := treeTest_node (by decide +kernel) h66 h69

set_option maxRecDepth 100000 in
theorem h71 : treeTest chk t71 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h72 : treeTest chk t72 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h73 : treeTest chk t73 = true := treeTest_node (by decide +kernel) h71 h72

set_option maxRecDepth 100000 in
theorem h74 : treeTest chk t74 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h75 : treeTest chk t75 = true := treeTest_node (by decide +kernel) h73 h74

set_option maxRecDepth 100000 in
theorem h76 : treeTest chk t76 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h77 : treeTest chk t77 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h78 : treeTest chk t78 = true := treeTest_node (by decide +kernel) h76 h77

set_option maxRecDepth 100000 in
theorem h79 : treeTest chk t79 = true := treeTest_node (by decide +kernel) h75 h78

set_option maxRecDepth 100000 in
theorem h80 : treeTest chk t80 = true := treeTest_node (by decide +kernel) h70 h79

set_option maxRecDepth 100000 in
theorem h81 : treeTest chk t81 = true := treeTest_node (by decide +kernel) h61 h80

set_option maxRecDepth 100000 in
theorem h82 : treeTest chk t82 = true := treeTest_node (by decide +kernel) h40 h81

set_option maxRecDepth 100000 in
theorem h83 : treeTest chk t83 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h84 : treeTest chk t84 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h85 : treeTest chk t85 = true := treeTest_node (by decide +kernel) h83 h84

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
theorem h91 : treeTest chk t91 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h92 : treeTest chk t92 = true := treeTest_node (by decide +kernel) h90 h91

set_option maxRecDepth 100000 in
theorem h93 : treeTest chk t93 = true := treeTest_node (by decide +kernel) h87 h92

set_option maxRecDepth 100000 in
theorem h94 : treeTest chk t94 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h95 : treeTest chk t95 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h96 : treeTest chk t96 = true := treeTest_node (by decide +kernel) h94 h95

set_option maxRecDepth 100000 in
theorem h97 : treeTest chk t97 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h98 : treeTest chk t98 = true := treeTest_node (by decide +kernel) h96 h97

set_option maxRecDepth 100000 in
theorem h99 : treeTest chk t99 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h100 : treeTest chk t100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h101 : treeTest chk t101 = true := treeTest_node (by decide +kernel) h99 h100

set_option maxRecDepth 100000 in
theorem h102 : treeTest chk t102 = true := treeTest_node (by decide +kernel) h98 h101

set_option maxRecDepth 100000 in
theorem h103 : treeTest chk t103 = true := treeTest_node (by decide +kernel) h93 h102

set_option maxRecDepth 100000 in
theorem h104 : treeTest chk t104 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h105 : treeTest chk t105 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h106 : treeTest chk t106 = true := treeTest_node (by decide +kernel) h104 h105

set_option maxRecDepth 100000 in
theorem h107 : treeTest chk t107 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h108 : treeTest chk t108 = true := treeTest_node (by decide +kernel) h106 h107

set_option maxRecDepth 100000 in
theorem h109 : treeTest chk t109 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h110 : treeTest chk t110 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h111 : treeTest chk t111 = true := treeTest_node (by decide +kernel) h109 h110

set_option maxRecDepth 100000 in
theorem h112 : treeTest chk t112 = true := treeTest_node (by decide +kernel) h108 h111

set_option maxRecDepth 100000 in
theorem h113 : treeTest chk t113 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h114 : treeTest chk t114 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h115 : treeTest chk t115 = true := treeTest_node (by decide +kernel) h113 h114

set_option maxRecDepth 100000 in
theorem h116 : treeTest chk t116 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h117 : treeTest chk t117 = true := treeTest_node (by decide +kernel) h115 h116

set_option maxRecDepth 100000 in
theorem h118 : treeTest chk t118 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h119 : treeTest chk t119 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h120 : treeTest chk t120 = true := treeTest_node (by decide +kernel) h118 h119

set_option maxRecDepth 100000 in
theorem h121 : treeTest chk t121 = true := treeTest_node (by decide +kernel) h117 h120

set_option maxRecDepth 100000 in
theorem h122 : treeTest chk t122 = true := treeTest_node (by decide +kernel) h112 h121

set_option maxRecDepth 100000 in
theorem h123 : treeTest chk t123 = true := treeTest_node (by decide +kernel) h103 h122

set_option maxRecDepth 100000 in
theorem h124 : treeTest chk t124 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h125 : treeTest chk t125 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h126 : treeTest chk t126 = true := treeTest_node (by decide +kernel) h124 h125

set_option maxRecDepth 100000 in
theorem h127 : treeTest chk t127 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h128 : treeTest chk t128 = true := treeTest_node (by decide +kernel) h126 h127

set_option maxRecDepth 100000 in
theorem h129 : treeTest chk t129 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h130 : treeTest chk t130 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h131 : treeTest chk t131 = true := treeTest_node (by decide +kernel) h129 h130

set_option maxRecDepth 100000 in
theorem h132 : treeTest chk t132 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h133 : treeTest chk t133 = true := treeTest_node (by decide +kernel) h131 h132

set_option maxRecDepth 100000 in
theorem h134 : treeTest chk t134 = true := treeTest_node (by decide +kernel) h128 h133

set_option maxRecDepth 100000 in
theorem h135 : treeTest chk t135 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h136 : treeTest chk t136 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h137 : treeTest chk t137 = true := treeTest_node (by decide +kernel) h135 h136

set_option maxRecDepth 100000 in
theorem h138 : treeTest chk t138 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h139 : treeTest chk t139 = true := treeTest_node (by decide +kernel) h137 h138

set_option maxRecDepth 100000 in
theorem h140 : treeTest chk t140 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h141 : treeTest chk t141 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h142 : treeTest chk t142 = true := treeTest_node (by decide +kernel) h140 h141

set_option maxRecDepth 100000 in
theorem h143 : treeTest chk t143 = true := treeTest_node (by decide +kernel) h139 h142

set_option maxRecDepth 100000 in
theorem h144 : treeTest chk t144 = true := treeTest_node (by decide +kernel) h134 h143

set_option maxRecDepth 100000 in
theorem h145 : treeTest chk t145 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h146 : treeTest chk t146 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h147 : treeTest chk t147 = true := treeTest_node (by decide +kernel) h145 h146

set_option maxRecDepth 100000 in
theorem h148 : treeTest chk t148 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h149 : treeTest chk t149 = true := treeTest_node (by decide +kernel) h147 h148

set_option maxRecDepth 100000 in
theorem h150 : treeTest chk t150 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h151 : treeTest chk t151 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h152 : treeTest chk t152 = true := treeTest_node (by decide +kernel) h150 h151

set_option maxRecDepth 100000 in
theorem h153 : treeTest chk t153 = true := treeTest_node (by decide +kernel) h149 h152

set_option maxRecDepth 100000 in
theorem h154 : treeTest chk t154 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h155 : treeTest chk t155 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h156 : treeTest chk t156 = true := treeTest_node (by decide +kernel) h154 h155

set_option maxRecDepth 100000 in
theorem h157 : treeTest chk t157 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h158 : treeTest chk t158 = true := treeTest_node (by decide +kernel) h156 h157

set_option maxRecDepth 100000 in
theorem h159 : treeTest chk t159 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h160 : treeTest chk t160 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h161 : treeTest chk t161 = true := treeTest_node (by decide +kernel) h159 h160

set_option maxRecDepth 100000 in
theorem h162 : treeTest chk t162 = true := treeTest_node (by decide +kernel) h158 h161

set_option maxRecDepth 100000 in
theorem h163 : treeTest chk t163 = true := treeTest_node (by decide +kernel) h153 h162

set_option maxRecDepth 100000 in
theorem h164 : treeTest chk t164 = true := treeTest_node (by decide +kernel) h144 h163

set_option maxRecDepth 100000 in
theorem h165 : treeTest chk t165 = true := treeTest_node (by decide +kernel) h123 h164

set_option maxRecDepth 100000 in
theorem h166 : treeTest chk t166 = true := treeTest_node (by decide +kernel) h82 h165

set_option maxRecDepth 100000 in
theorem h167 : treeTest chk t167 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h168 : treeTest chk t168 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h169 : treeTest chk t169 = true := treeTest_node (by decide +kernel) h167 h168

set_option maxRecDepth 100000 in
theorem h170 : treeTest chk t170 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h171 : treeTest chk t171 = true := treeTest_node (by decide +kernel) h169 h170

set_option maxRecDepth 100000 in
theorem h172 : treeTest chk t172 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h173 : treeTest chk t173 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h174 : treeTest chk t174 = true := treeTest_node (by decide +kernel) h172 h173

set_option maxRecDepth 100000 in
theorem h175 : treeTest chk t175 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h176 : treeTest chk t176 = true := treeTest_node (by decide +kernel) h174 h175

set_option maxRecDepth 100000 in
theorem h177 : treeTest chk t177 = true := treeTest_node (by decide +kernel) h171 h176

set_option maxRecDepth 100000 in
theorem h178 : treeTest chk t178 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h179 : treeTest chk t179 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h180 : treeTest chk t180 = true := treeTest_node (by decide +kernel) h178 h179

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
theorem h187 : treeTest chk t187 = true := treeTest_node (by decide +kernel) h177 h186

set_option maxRecDepth 100000 in
theorem h188 : treeTest chk t188 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h189 : treeTest chk t189 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h190 : treeTest chk t190 = true := treeTest_node (by decide +kernel) h188 h189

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
theorem h201 : treeTest chk t201 = true := treeTest_node (by decide +kernel) h199 h200

set_option maxRecDepth 100000 in
theorem h202 : treeTest chk t202 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h203 : treeTest chk t203 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h204 : treeTest chk t204 = true := treeTest_node (by decide +kernel) h202 h203

set_option maxRecDepth 100000 in
theorem h205 : treeTest chk t205 = true := treeTest_node (by decide +kernel) h201 h204

set_option maxRecDepth 100000 in
theorem h206 : treeTest chk t206 = true := treeTest_node (by decide +kernel) h196 h205

set_option maxRecDepth 100000 in
theorem h207 : treeTest chk t207 = true := treeTest_node (by decide +kernel) h187 h206

set_option maxRecDepth 100000 in
theorem h208 : treeTest chk t208 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h209 : treeTest chk t209 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h210 : treeTest chk t210 = true := treeTest_node (by decide +kernel) h208 h209

set_option maxRecDepth 100000 in
theorem h211 : treeTest chk t211 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h212 : treeTest chk t212 = true := treeTest_node (by decide +kernel) h210 h211

set_option maxRecDepth 100000 in
theorem h213 : treeTest chk t213 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h214 : treeTest chk t214 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h215 : treeTest chk t215 = true := treeTest_node (by decide +kernel) h213 h214

set_option maxRecDepth 100000 in
theorem h216 : treeTest chk t216 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h217 : treeTest chk t217 = true := treeTest_node (by decide +kernel) h215 h216

set_option maxRecDepth 100000 in
theorem h218 : treeTest chk t218 = true := treeTest_node (by decide +kernel) h212 h217

set_option maxRecDepth 100000 in
theorem h219 : treeTest chk t219 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h220 : treeTest chk t220 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h221 : treeTest chk t221 = true := treeTest_node (by decide +kernel) h219 h220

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
theorem h228 : treeTest chk t228 = true := treeTest_node (by decide +kernel) h218 h227

set_option maxRecDepth 100000 in
theorem h229 : treeTest chk t229 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h230 : treeTest chk t230 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h231 : treeTest chk t231 = true := treeTest_node (by decide +kernel) h229 h230

set_option maxRecDepth 100000 in
theorem h232 : treeTest chk t232 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h233 : treeTest chk t233 = true := treeTest_node (by decide +kernel) h231 h232

set_option maxRecDepth 100000 in
theorem h234 : treeTest chk t234 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h235 : treeTest chk t235 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h236 : treeTest chk t236 = true := treeTest_node (by decide +kernel) h234 h235

set_option maxRecDepth 100000 in
theorem h237 : treeTest chk t237 = true := treeTest_node (by decide +kernel) h233 h236

set_option maxRecDepth 100000 in
theorem h238 : treeTest chk t238 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h239 : treeTest chk t239 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h240 : treeTest chk t240 = true := treeTest_node (by decide +kernel) h238 h239

set_option maxRecDepth 100000 in
theorem h241 : treeTest chk t241 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h242 : treeTest chk t242 = true := treeTest_node (by decide +kernel) h240 h241

set_option maxRecDepth 100000 in
theorem h243 : treeTest chk t243 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h244 : treeTest chk t244 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h245 : treeTest chk t245 = true := treeTest_node (by decide +kernel) h243 h244

set_option maxRecDepth 100000 in
theorem h246 : treeTest chk t246 = true := treeTest_node (by decide +kernel) h242 h245

set_option maxRecDepth 100000 in
theorem h247 : treeTest chk t247 = true := treeTest_node (by decide +kernel) h237 h246

set_option maxRecDepth 100000 in
theorem h248 : treeTest chk t248 = true := treeTest_node (by decide +kernel) h228 h247

set_option maxRecDepth 100000 in
theorem h249 : treeTest chk t249 = true := treeTest_node (by decide +kernel) h207 h248

set_option maxRecDepth 100000 in
theorem h250 : treeTest chk t250 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h251 : treeTest chk t251 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h252 : treeTest chk t252 = true := treeTest_node (by decide +kernel) h250 h251

set_option maxRecDepth 100000 in
theorem h253 : treeTest chk t253 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h254 : treeTest chk t254 = true := treeTest_node (by decide +kernel) h252 h253

set_option maxRecDepth 100000 in
theorem h255 : treeTest chk t255 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h256 : treeTest chk t256 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h257 : treeTest chk t257 = true := treeTest_node (by decide +kernel) h255 h256

set_option maxRecDepth 100000 in
theorem h258 : treeTest chk t258 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h259 : treeTest chk t259 = true := treeTest_node (by decide +kernel) h257 h258

set_option maxRecDepth 100000 in
theorem h260 : treeTest chk t260 = true := treeTest_node (by decide +kernel) h254 h259

set_option maxRecDepth 100000 in
theorem h261 : treeTest chk t261 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h262 : treeTest chk t262 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h263 : treeTest chk t263 = true := treeTest_node (by decide +kernel) h261 h262

set_option maxRecDepth 100000 in
theorem h264 : treeTest chk t264 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h265 : treeTest chk t265 = true := treeTest_node (by decide +kernel) h263 h264

set_option maxRecDepth 100000 in
theorem h266 : treeTest chk t266 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h267 : treeTest chk t267 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h268 : treeTest chk t268 = true := treeTest_node (by decide +kernel) h266 h267

set_option maxRecDepth 100000 in
theorem h269 : treeTest chk t269 = true := treeTest_node (by decide +kernel) h265 h268

set_option maxRecDepth 100000 in
theorem h270 : treeTest chk t270 = true := treeTest_node (by decide +kernel) h260 h269

set_option maxRecDepth 100000 in
theorem h271 : treeTest chk t271 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h272 : treeTest chk t272 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h273 : treeTest chk t273 = true := treeTest_node (by decide +kernel) h271 h272

set_option maxRecDepth 100000 in
theorem h274 : treeTest chk t274 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h275 : treeTest chk t275 = true := treeTest_node (by decide +kernel) h273 h274

set_option maxRecDepth 100000 in
theorem h276 : treeTest chk t276 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h277 : treeTest chk t277 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h278 : treeTest chk t278 = true := treeTest_node (by decide +kernel) h276 h277

set_option maxRecDepth 100000 in
theorem h279 : treeTest chk t279 = true := treeTest_node (by decide +kernel) h275 h278

set_option maxRecDepth 100000 in
theorem h280 : treeTest chk t280 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h281 : treeTest chk t281 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h282 : treeTest chk t282 = true := treeTest_node (by decide +kernel) h280 h281

set_option maxRecDepth 100000 in
theorem h283 : treeTest chk t283 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h284 : treeTest chk t284 = true := treeTest_node (by decide +kernel) h282 h283

set_option maxRecDepth 100000 in
theorem h285 : treeTest chk t285 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h286 : treeTest chk t286 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h287 : treeTest chk t287 = true := treeTest_node (by decide +kernel) h285 h286

set_option maxRecDepth 100000 in
theorem h288 : treeTest chk t288 = true := treeTest_node (by decide +kernel) h284 h287

set_option maxRecDepth 100000 in
theorem h289 : treeTest chk t289 = true := treeTest_node (by decide +kernel) h279 h288

set_option maxRecDepth 100000 in
theorem h290 : treeTest chk t290 = true := treeTest_node (by decide +kernel) h270 h289

set_option maxRecDepth 100000 in
theorem h291 : treeTest chk t291 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h292 : treeTest chk t292 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h293 : treeTest chk t293 = true := treeTest_node (by decide +kernel) h291 h292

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
theorem h299 : treeTest chk t299 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h300 : treeTest chk t300 = true := treeTest_node (by decide +kernel) h298 h299

set_option maxRecDepth 100000 in
theorem h301 : treeTest chk t301 = true := treeTest_node (by decide +kernel) h295 h300

set_option maxRecDepth 100000 in
theorem h302 : treeTest chk t302 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h303 : treeTest chk t303 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h304 : treeTest chk t304 = true := treeTest_node (by decide +kernel) h302 h303

set_option maxRecDepth 100000 in
theorem h305 : treeTest chk t305 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h306 : treeTest chk t306 = true := treeTest_node (by decide +kernel) h304 h305

set_option maxRecDepth 100000 in
theorem h307 : treeTest chk t307 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h308 : treeTest chk t308 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h309 : treeTest chk t309 = true := treeTest_node (by decide +kernel) h307 h308

set_option maxRecDepth 100000 in
theorem h310 : treeTest chk t310 = true := treeTest_node (by decide +kernel) h306 h309

set_option maxRecDepth 100000 in
theorem h311 : treeTest chk t311 = true := treeTest_node (by decide +kernel) h301 h310

set_option maxRecDepth 100000 in
theorem h312 : treeTest chk t312 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h313 : treeTest chk t313 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h314 : treeTest chk t314 = true := treeTest_node (by decide +kernel) h312 h313

set_option maxRecDepth 100000 in
theorem h315 : treeTest chk t315 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h316 : treeTest chk t316 = true := treeTest_node (by decide +kernel) h314 h315

set_option maxRecDepth 100000 in
theorem h317 : treeTest chk t317 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h318 : treeTest chk t318 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h319 : treeTest chk t319 = true := treeTest_node (by decide +kernel) h317 h318

set_option maxRecDepth 100000 in
theorem h320 : treeTest chk t320 = true := treeTest_node (by decide +kernel) h316 h319

set_option maxRecDepth 100000 in
theorem h321 : treeTest chk t321 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h322 : treeTest chk t322 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h323 : treeTest chk t323 = true := treeTest_node (by decide +kernel) h321 h322

set_option maxRecDepth 100000 in
theorem h324 : treeTest chk t324 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h325 : treeTest chk t325 = true := treeTest_node (by decide +kernel) h323 h324

set_option maxRecDepth 100000 in
theorem h326 : treeTest chk t326 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h327 : treeTest chk t327 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h328 : treeTest chk t328 = true := treeTest_node (by decide +kernel) h326 h327

set_option maxRecDepth 100000 in
theorem h329 : treeTest chk t329 = true := treeTest_node (by decide +kernel) h325 h328

set_option maxRecDepth 100000 in
theorem h330 : treeTest chk t330 = true := treeTest_node (by decide +kernel) h320 h329

set_option maxRecDepth 100000 in
theorem h331 : treeTest chk t331 = true := treeTest_node (by decide +kernel) h311 h330

set_option maxRecDepth 100000 in
theorem h332 : treeTest chk t332 = true := treeTest_node (by decide +kernel) h290 h331

set_option maxRecDepth 100000 in
theorem h333 : treeTest chk t333 = true := treeTest_node (by decide +kernel) h249 h332

set_option maxRecDepth 100000 in
theorem h334 : treeTest chk t334 = true := treeTest_node (by decide +kernel) h166 h333

theorem hT : ∀ x, t334.mem x = true → ∃ h, stepOK M_ Y_ PD_ PM_ G_ t334 x h = true := by
  intro x hx
  exact ⟨[], treeTest_sound t334 h334 x (BT.mem_toList t334 x hx)⟩

set_option maxRecDepth 100000 in
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446742703614982848 : ℕ) * 2^64 + 18446741874686296064).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ t334 9 10 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT (by decide +kernel)

end StateData
end PEqualNP.Outside.V_meta_107920__k10_aux.Lower

namespace PEqualNP.Outside.V_meta_107920__k10_aux.Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [14, 15]⟩], 16⟩

def entry (x : Fin 7 → Bool) : Bool :=
  ((0xfffffec0fffffac0 : ℕ) * 2^64 + 0xfffffe0000000000).testBit (tableIndex x)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 10000 in
lemma upper : HasCircuitSize 7 entry 10 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  have h : ∀ a b c d e f g : Bool,
      witness.eval (List.ofFn (![a,b,c,d,e,f,g] : Fin 7 → Bool)) = entry ![a,b,c,d,e,f,g] := by decide
  intro x
  have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

end PEqualNP.Outside.V_meta_107920__k10_aux.Upper

theorem PEqualNP.Outside.V_meta_107920__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282341647154596639073621900296978432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282341647154596639073621900296978432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107920__k10_aux.Upper.upper, PEqualNP.Outside.V_meta_107920__k10_aux.Lower.StateData.lower⟩
