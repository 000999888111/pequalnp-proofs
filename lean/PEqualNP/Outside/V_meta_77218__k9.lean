import Mathlib.Data.Tree.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77218__k9

namespace CofactorCert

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

def L_ : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
def M_ : ℕ := 4294967295
def Y_ : ℕ := 3939033216
def XS_ : List ℕ := [2863311530,3435973836,4042322160,4278255360,4294901760]
def PD_ : List (ℕ × ℕ) := [(1,531402944),(2,276486304),(3,395443344),(4,73690760),(5,94283652),(6,23315202),(7,18706753),(8,2238560),(9,4031728),(10,3297976),(11,1423772),(12,412686),(13,505543),(14,215971),(15,79121),(16,2632),(17,5604),(18,6706),(19,7641),(20,3628),(21,2006),(22,811),(23,341),(24,106),(25,117),(26,58),(27,29),(28,14),(29,7),(30,3),(31,1)]
def PM_ : List (ℕ × ℕ) := [(0,3939033216),(1,3939033216),(2,3939033216),(3,3939033216),(4,3939033216),(5,3939033216),(6,3939033216),(8,3939033216),(9,3939033216),(10,3939033216),(11,3939033216),(12,3939033216),(16,3939033216),(17,3939033216),(18,3939033216),(20,3939033216),(21,3939033216),(24,3939033216),(26,3939033216),(28,3939033216)]
def G_ : List (List ℕ) := [[0,1,4,5,2,3,6,7,16,17,20,21,18,19,22,23,8,9,12,13,10,11,14,15,24,25,28,29,26,27,30,31]]

noncomputable def T_cert : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [2,2861083272,3233857728,4294963200] BT.lf) [2,2863311530,3233857728,4291620864] (BT.nd BT.lf [3,2861083272,3233857728,4026593280,4294901760] BT.lf)) [3,2861083272,3435973632,4042322160,4294901760] (BT.nd (BT.nd BT.lf [3,2861083272,3435973836,4042322160,4294963200] BT.lf) [3,2861083272,3770736832,4278255360,4294901760] (BT.nd BT.lf [3,2863311530,3233857728,3435921408,4278251520] BT.lf))) [3,2863311530,3233857728,4291624704,4294963440] (BT.nd (BT.nd (BT.nd BT.lf [3,2863311530,3368599744,4194365440,4294901760] BT.lf) [3,2863311530,3435973836,4042322160,4291620864] (BT.nd BT.lf [3,2863311530,3435973836,4210749680,4291624704] BT.lf)) [3,3435973836,4008618666,4210749680,4278255360] (BT.nd (BT.nd BT.lf [4,268369920,2863311530,3435973836,4042322160,4278255360] BT.lf) [4,1154237644,2863311530,4042322160,4278255360,4294901760] (BT.nd BT.lf [4,1600061440,2863311530,3435973836,4042322160,4278255360] BT.lf)))) [4,2852170240,2863311530,3435973836,4042322160,4294963200] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,2852170240,3435973836,4042322160,4205509290,4294901760] BT.lf) [4,2852192000,2863311530,3435973836,4042322160,4294901760] (BT.nd BT.lf [4,2861083272,3233857728,4042322160,4278255360,4294901760] BT.lf)) [4,2861083272,3422604288,3435973836,4042322160,4294901760] (BT.nd (BT.nd BT.lf [4,2861083272,3435973836,4026593280,4042322160,4294901760] BT.lf) [4,2861083272,3435973836,4039176384,4278255360,4294901760] (BT.nd BT.lf [4,2861083272,3435973836,4042322160,4278255360,4291559424] BT.lf))) [4,2861083272,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [4,2861083272,3435973836,4042322160,4287168392,4294901760] BT.lf) [4,2861083272,3435973836,4042322160,4289396650,4294901760] (BT.nd BT.lf [4,2861083272,3435973836,4042322160,4294901760,4294967040] BT.lf)) [4,2861083272,4006407884,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [4,2863180456,3435973836,4042322160,4278255360,4294901760] BT.lf) [4,2863311496,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [4,2863311530,3233857728,3435921408,4278255360,4294963440] BT.lf))))) [4,2863311530,3233857728,3435973836,4278251520,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,2863311530,3233857728,3435973836,4278255360,4294942880] BT.lf) [4,2863311530,3233857728,3435973836,4278255360,4294963200] (BT.nd BT.lf [4,2863311530,3233870064,3435973836,4278255360,4294901760] BT.lf)) [4,2863311530,3368599744,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [4,2863311530,3368599744,4210749680,4278255360,4294901760] BT.lf) [4,2863311530,3368601800,4042322160,4194368000,4294901760] (BT.nd BT.lf [4,2863311530,3368601800,4042322160,4210688000,4278255360] BT.lf))) [4,2863311530,3368601800,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [4,2863311530,3368601800,4278255360,4294901760,4294963440] BT.lf) [4,2863311530,3422604288,4006407884,4042322160,4294901760] (BT.nd BT.lf [4,2863311530,3435711688,4042322160,4278255360,4294901760] BT.lf)) [4,2863311530,3435921408,3435973836,4042322160,4278251520] (BT.nd (BT.nd BT.lf [4,2863311530,3435921408,3435973836,4210749680,4278255360] BT.lf) [4,2863311530,3435970752,4042322160,4278251520,4294901760] (BT.nd BT.lf [4,2863311530,3435970752,4042322160,4278255360,4294901760] BT.lf)))) [4,2863311530,3435972808,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,2863311530,3435973632,4042322160,4291624908,4294901760] BT.lf) [4,2863311530,3435973768,4042322160,4278255360,4294901760] (BT.nd BT.lf [4,2863311530,3435973824,4042322160,4278255360,4294901760] BT.lf)) [4,2863311530,3435973836,3486449664,4042322160,4278255360] (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,3925928448,4042322160,4294901760] BT.lf) [4,2863311530,3435973836,3993038336,4008574976,4042322160] (BT.nd BT.lf [4,2863311530,3435973836,3993038336,4042322160,4294901760] BT.lf))) [4,2863311530,3435973836,4006346752,4042322160,4278255360] (BT.nd (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,4008574976,4042322160,4278255360] BT.lf) [4,2863311530,3435973836,4042322160,4261477888,4294901760] (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4278251008,4294901760] BT.lf)) [4,2863311530,3435973836,4042322160,4278251520,4294901760] (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4278251520,4294963200] BT.lf) [4,2863311530,3435973836,4042322160,4278254080,4294901760] BT.lf))))) [4,2863311530,3435973836,4042322160,4278254592,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [4,2863311530,3435973836,4042322160,4278255360,4294901811] (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4278255360,4294903045] BT.lf)) [4,2863311530,3435973836,4042322160,4278255360,4294906129] (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4278255360,4294914096] BT.lf) [4,2863311530,3435973836,4042322160,4278255360,4294923520] (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4278255360,4294934656] BT.lf))) [4,2863311530,3435973836,4042322160,4278255360,4294942720] (BT.nd (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4278255360,4294942880] BT.lf) [4,2863311530,3435973836,4042322160,4278255360,4294950912] (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4278255360,4294963200] BT.lf)) [4,2863311530,3435973836,4042322160,4278255360,4294963360] (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,4042322160,4291624704,4294963440] BT.lf) [4,2863311530,3435973836,4042518771,4278255360,4294901760] (BT.nd BT.lf [4,2863311530,3435973836,4059165169,4278255360,4294901760] BT.lf)))) [4,2863311530,3435973836,4092850416,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,4177064176,4278255360,4294901760] BT.lf) [4,2863311530,3435973836,4194365440,4210749680,4294901760] (BT.nd BT.lf [4,2863311530,3435973836,4210094320,4278255360,4294901760] BT.lf)) [4,2863311530,3435973836,4210688000,4210749680,4278255360] (BT.nd (BT.nd BT.lf [4,2863311530,3435973836,4210749680,4278255360,4294901760] BT.lf) [4,2863311530,3435973836,4210749680,4278255360,4294945450] (BT.nd BT.lf [4,2863311530,3435973836,4210749680,4278255360,4294967040] BT.lf))) [4,2863312815,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [4,3435973836,3937069738,4042322160,4278255360,4294901760] BT.lf) [5,0,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,255,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)) [5,3855,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,13107,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,21845,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)))) [5,43690,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,52428,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,61680,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,65280,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)) [5,65535,16711935,2863311530,3435973836,4042322160] (BT.nd (BT.nd BT.lf [5,65535,252645135,2863311530,3435973836,4278255360] BT.lf) [5,65535,858993459,2863311530,4042322160,4278255360] (BT.nd BT.lf [5,65535,1431655765,3435973836,4042322160,4278255360] BT.lf))) [5,65535,2863311530,3435973836,4042322160,4278255360] (BT.nd (BT.nd (BT.nd BT.lf [5,65535,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,16777215,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,50529027,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)) [5,84215045,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,168430090,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,202116108,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,251662080,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)))) [5,252641280,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,252645135,858993459,2863311530,4278255360,4294901760] BT.lf) [5,252645135,1431655765,3435973836,4278255360,4294901760] (BT.nd BT.lf [5,252645135,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)) [5,252645135,2863311530,3435973836,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,252706815,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,268374015,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,1061109567,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf))) [5,1145324612,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [5,1426085120,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,1431655765,3435973836,4042322160,4278255360,4294901760] BT.lf)) [5,1431699455,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,1600085855,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,2155905152,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)))))) [5,2281736192,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2290614272,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,2290649224,2852170240,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2290649224,2863311530,3233857728,4042322160,4278255360,4294901760] BT.lf)) [5,2290649224,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,2290649224,2863311530,3435973836,4042322160,4287168392,4294901760] BT.lf) [5,2829625512,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2852126720,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf))) [5,2852170240,2863311530,3422604288,3435973836,4042322160,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [5,2852170240,2863311530,3435973836,4026593280,4042322160,4294901760] BT.lf) [5,2852170240,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2852170240,2863311530,3435973836,4042322160,4289396650,4294901760] BT.lf)) [5,2852170240,2863311530,3435973836,4042322160,4294901760,4294967040] (BT.nd (BT.nd BT.lf [5,2852170240,2863311530,4006407884,4042322160,4278255360,4294901760] BT.lf) [5,2861083272,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2861083272,3435973836,4042322160,4278255360,4291624908,4294901760] BT.lf)))) [5,2861083272,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2862656160,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,2863311360,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)) [5,2863311530,2863333375,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,2947526575,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,2863311530,3221274624,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3233857728,3435921408,4042322160,4278255360,4294901760] BT.lf))) [5,2863311530,3233857728,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3233857728,3435973836,4278255360,4294901760,4294963440] BT.lf) [5,2863311530,3368601800,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3368601800,4042322160,4210752250,4278255360,4294901760] BT.lf)) [5,2863311530,3368601800,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,3422552064,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,2863311530,3422604288,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3422604288,3435973836,4042322160,4291624908,4294901760] BT.lf))))) [5,2863311530,3431517320,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435187392,3435973836,4042322160,4278255360,4294901760] BT.lf) [5,2863311530,3435921408,3435973836,4042322160,4278190080,4278255360] (BT.nd BT.lf [5,2863311530,3435921408,3435973836,4042322160,4278255360,4294901760] BT.lf)) [5,2863311530,3435921408,3435973836,4042322160,4278255360,4294963440] (BT.nd (BT.nd BT.lf [5,2863311530,3435921408,3435973836,4042322160,4291624704,4294901760] BT.lf) [5,2863311530,3435956360,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3435970752,3435973836,4042322160,4278255360,4294901760] BT.lf))) [5,2863311530,3435970752,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435970752,4042322160,4278255360,4294901760,4294963440] BT.lf) [5,2863311530,3435973632,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,3435973836,4042322160,4278255360,4294901760] BT.lf)) [5,2863311530,3435973836,3435986943,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,3439316223,4042322160,4278255360,4294901760] BT.lf) [5,2863311530,3435973836,3486502863,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,3722304989,4042322160,4278255360,4294901760] BT.lf)))) [5,2863311530,3435973836,3941264106,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,3974950124,4042322160,4278255360,4294901760] BT.lf) [5,2863311530,3435973836,3993038336,4008636142,4042322160,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,3993038336,4042322160,4278255360,4294901760] BT.lf)) [5,2863311530,3435973836,3993038336,4042322160,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4004179626,4042322160,4278255360,4294901760] BT.lf) [5,2863311530,3435973836,4006407884,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4008574976,4008636142,4042322160,4278255360] BT.lf))) [5,2863311530,3435973836,4008574976,4042322160,4278255360] (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4008574976,4042322160,4278255360,4294901760] BT.lf) [5,2863311530,3435973836,4008618666,4042322160,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4008627404,4042322160,4278255360,4294901760] BT.lf)) [5,2863311530,3435973836,4008636142,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4227922944,4278255360,4294901760] BT.lf) [5,2863311530,3435973836,4042322160,4241292492,4278255360,4294901760] BT.lf))))) [5,2863311530,3435973836,4042322160,4243651824,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4244438268,4278255360,4294901760] BT.lf) [5,2863311530,3435973836,4042322160,4278124286,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278190080,4278255360,4294901760] BT.lf)) [5,2863311530,3435973836,4042322160,4278233600,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278242304,4278255360,4294901760] BT.lf) [5,2863311530,3435973836,4042322160,4278251520,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278251520,4294901760] BT.lf))) [5,2863311530,3435973836,4042322160,4278251520,4294901760,4294963440] (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4278255360,4294901760] BT.lf) [5,2863311530,3435973836,4042322160,4278255360,4278255615,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4279238415,4294901760] BT.lf)) [5,2863311530,3435973836,4042322160,4278255360,4281597747,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4283826005,4294901760] BT.lf) [5,2863311530,3435973836,4042322160,4278255360,4287168392,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4288741280,4294901760] BT.lf)))) [5,2863311530,3435973836,4042322160,4278255360,4289374890,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4289396480,4294901760] BT.lf) [5,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4290838464,4294901760] BT.lf)) [5,2863311530,3435973836,4042322160,4278255360,4291611852,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4291624704,4294901760] BT.lf) [5,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4293853166,4294901760] BT.lf))) [5,2863311530,3435973836,4042322160,4278255360,4293984000,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760] BT.lf) [5,2863311530,3435973836,4042322160,4278255360,4294639610,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4294770684,4294901760] BT.lf)) [5,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4294901760,4294967040] BT.lf) [5,2863311530,3435973836,4042322160,4278255360,4294901760,4294967210] BT.lf)))) [5,2863311530,3435973836,4042322160,4278255360,4294901760,4294967244] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295] BT.lf) [5,2863311530,3435973836,4042322160,4278255360,4294942880] (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4294945450,4294963440] BT.lf)) [5,2863311530,3435973836,4042322160,4278255360,4294963200] (BT.nd (BT.nd BT.lf [5,2863311530,3435973836,4042322160,4278255360,4294963440,4294967040] BT.lf) [5,2863311530,3435973836,4210749680,4278255360,4294901760] (BT.nd BT.lf [5,2863311530,3435973836,4210752250,4278255360,4294901760,4294963440] BT.lf))) [6,65535,2863311530,3435973836,4042322160,4278255360] (BT.nd (BT.nd (BT.nd BT.lf [6,65535,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf) [6,252645135,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [6,252645135,2863311530,3435973836,4278255360,4294901760] BT.lf)) [6,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [6,1431655765,3435973836,4042322160,4278255360,4294901760] BT.lf) [6,2290649224,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [6,2852170240,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)))) [6,2863311530,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6,2863311530,3233857728,3435973836,4042322160,4278255360,4294901760] BT.lf) [6,2863311530,3422604288,3435973836,4042322160,4278255360,4294901760] (BT.nd BT.lf [6,2863311530,3435921408,3435973836,4042322160,4278255360,4294901760] BT.lf)) [6,2863311530,3435973836,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [6,2863311530,3435973836,4008636142,4042322160,4278255360,4294901760] BT.lf) [6,2863311530,3435973836,4042322160,4244438268,4278255360,4294901760] (BT.nd BT.lf [6,2863311530,3435973836,4042322160,4278190080,4278255360,4294901760] BT.lf))) [6,2863311530,3435973836,4042322160,4278255360,4278255360,4294901760] (BT.nd (BT.nd (BT.nd BT.lf [6,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760] BT.lf) [6,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760] (BT.nd BT.lf [6,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760] BT.lf)) [6,2863311530,3435973836,4042322160,4278255360,4294901760] (BT.nd (BT.nd BT.lf [6,2863311530,3435973836,4042322160,4278255360,4294901760,4294967040] BT.lf) [7,2863311530,3435973836,4042322160,4278255360,4294901760] BT.lf)))))))

noncomputable def K_0 : List (List ℕ × List (ℕ × ℕ)) := [([2,2861083272,3233857728,4294963200],[]),([2,2863311530,3233857728,4291620864],[]),([3,2861083272,3233857728,4026593280,4294901760],[]),([3,2861083272,3435973632,4042322160,4294901760],[]),([3,2861083272,3435973836,4042322160,4294963200],[]),([3,2861083272,3770736832,4278255360,4294901760],[]),([3,2863311530,3233857728,3435921408,4278251520],[]),([3,2863311530,3233857728,4291624704,4294963440],[(100,0)]),([3,2863311530,3368599744,4194365440,4294901760],[]),([3,2863311530,3435973836,4042322160,4291620864],[]),([3,2863311530,3435973836,4210749680,4291624704],[]),([3,3435973836,4008618666,4210749680,4278255360],[]),([4,268369920,2863311530,3435973836,4042322160,4278255360],[]),([4,1154237644,2863311530,4042322160,4278255360,4294901760],[]),([4,1600061440,2863311530,3435973836,4042322160,4278255360],[]),([4,2852170240,2863311530,3435973836,4042322160,4294963200],[(72,0)]),([4,2852170240,3435973836,4042322160,4205509290,4294901760],[(56,0)]),([4,2852192000,2863311530,3435973836,4042322160,4294901760],[]),([4,2861083272,3233857728,4042322160,4278255360,4294901760],[]),([4,2861083272,3422604288,3435973836,4042322160,4294901760],[]),([4,2861083272,3435973836,4026593280,4042322160,4294901760],[]),([4,2861083272,3435973836,4039176384,4278255360,4294901760],[]),([4,2861083272,3435973836,4042322160,4278255360,4291559424],[]),([4,2861083272,3435973836,4042322160,4278255360,4294901760],[]),([4,2861083272,3435973836,4042322160,4287168392,4294901760],[]),([4,2861083272,3435973836,4042322160,4289396650,4294901760],[]),([4,2861083272,3435973836,4042322160,4294901760,4294967040],[]),([4,2861083272,4006407884,4042322160,4278255360,4294901760],[]),([4,2863180456,3435973836,4042322160,4278255360,4294901760],[]),([4,2863311496,3435973836,4042322160,4278255360,4294901760],[]),([4,2863311530,3233857728,3435921408,4278255360,4294963440],[(132,0)]),([4,2863311530,3233857728,3435973836,4278251520,4294901760],[]),([4,2863311530,3233857728,3435973836,4278255360,4294942880],[]),([4,2863311530,3233857728,3435973836,4278255360,4294963200],[(112,0)]),([4,2863311530,3233870064,3435973836,4278255360,4294901760],[]),([4,2863311530,3368599744,4042322160,4278255360,4294901760],[]),([4,2863311530,3368599744,4210749680,4278255360,4294901760],[(76,0)]),([4,2863311530,3368601800,4042322160,4194368000,4294901760],[]),([4,2863311530,3368601800,4042322160,4210688000,4278255360],[]),([4,2863311530,3368601800,4042322160,4278255360,4294901760],[]),([4,2863311530,3368601800,4278255360,4294901760,4294963440],[]),([4,2863311530,3422604288,4006407884,4042322160,4294901760],[]),([4,2863311530,3435711688,4042322160,4278255360,4294901760],[]),([4,2863311530,3435921408,3435973836,4042322160,4278251520],[]),([4,2863311530,3435921408,3435973836,4210749680,4278255360],[]),([4,2863311530,3435970752,4042322160,4278251520,4294901760],[]),([4,2863311530,3435970752,4042322160,4278255360,4294901760],[]),([4,2863311530,3435972808,4042322160,4278255360,4294901760],[]),([4,2863311530,3435973632,4042322160,4291624908,4294901760],[]),([4,2863311530,3435973768,4042322160,4278255360,4294901760],[]),([4,2863311530,3435973824,4042322160,4278255360,4294901760],[]),([4,2863311530,3435973836,3486449664,4042322160,4278255360],[]),([4,2863311530,3435973836,3925928448,4042322160,4294901760],[]),([4,2863311530,3435973836,3993038336,4008574976,4042322160],[]),([4,2863311530,3435973836,3993038336,4042322160,4294901760],[]),([4,2863311530,3435973836,4006346752,4042322160,4278255360],[]),([4,2863311530,3435973836,4008574976,4042322160,4278255360],[]),([4,2863311530,3435973836,4042322160,4261477888,4294901760],[]),([4,2863311530,3435973836,4042322160,4278251008,4294901760],[]),([4,2863311530,3435973836,4042322160,4278251520,4294901760],[]),([4,2863311530,3435973836,4042322160,4278251520,4294963200],[]),([4,2863311530,3435973836,4042322160,4278254080,4294901760],[]),([4,2863311530,3435973836,4042322160,4278254592,4294901760],[]),([4,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([4,2863311530,3435973836,4042322160,4278255360,4294901811],[]),([4,2863311530,3435973836,4042322160,4278255360,4294903045],[]),([4,2863311530,3435973836,4042322160,4278255360,4294906129],[]),([4,2863311530,3435973836,4042322160,4278255360,4294914096],[]),([4,2863311530,3435973836,4042322160,4278255360,4294923520],[]),([4,2863311530,3435973836,4042322160,4278255360,4294934656],[]),([4,2863311530,3435973836,4042322160,4278255360,4294942720],[]),([4,2863311530,3435973836,4042322160,4278255360,4294942880],[]),([4,2863311530,3435973836,4042322160,4278255360,4294950912],[]),([4,2863311530,3435973836,4042322160,4278255360,4294963200],[]),([4,2863311530,3435973836,4042322160,4278255360,4294963360],[]),([4,2863311530,3435973836,4042322160,4291624704,4294963440],[(132,0)]),([4,2863311530,3435973836,4042518771,4278255360,4294901760],[]),([4,2863311530,3435973836,4059165169,4278255360,4294901760],[]),([4,2863311530,3435973836,4092850416,4278255360,4294901760],[]),([4,2863311530,3435973836,4177064176,4278255360,4294901760],[]),([4,2863311530,3435973836,4194365440,4210749680,4294901760],[]),([4,2863311530,3435973836,4210094320,4278255360,4294901760],[]),([4,2863311530,3435973836,4210688000,4210749680,4278255360],[]),([4,2863311530,3435973836,4210749680,4278255360,4294901760],[]),([4,2863311530,3435973836,4210749680,4278255360,4294945450],[]),([4,2863311530,3435973836,4210749680,4278255360,4294967040],[]),([4,2863312815,3435973836,4042322160,4278255360,4294901760],[]),([4,3435973836,3937069738,4042322160,4278255360,4294901760],[]),([5,0,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,255,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,3855,2863311530,3435973836,4042322160,4278255360,4294901760],[(72,0),(128,0)]),([5,13107,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,21845,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,43690,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,52428,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,61680,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,65280,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,65535,16711935,2863311530,3435973836,4042322160],[]),([5,65535,252645135,2863311530,3435973836,4278255360],[]),([5,65535,858993459,2863311530,4042322160,4278255360],[])]
noncomputable def K_1 : List (List ℕ × List (ℕ × ℕ)) := [([5,65535,1431655765,3435973836,4042322160,4278255360],[]),([5,65535,2863311530,3435973836,4042322160,4278255360],[]),([5,65535,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,16777215,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,50529027,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,84215045,2863311530,3435973836,4042322160,4278255360,4294901760],[(72,0),(128,0)]),([5,168430090,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,202116108,2863311530,3435973836,4042322160,4278255360,4294901760],[(128,0)]),([5,251662080,2863311530,3435973836,4042322160,4278255360,4294901760],[(72,0)]),([5,252641280,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,252645135,858993459,2863311530,4278255360,4294901760],[]),([5,252645135,1431655765,3435973836,4278255360,4294901760],[]),([5,252645135,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,252645135,2863311530,3435973836,4278255360,4294901760],[]),([5,252706815,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,268374015,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,1061109567,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,1145324612,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,1426085120,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,1431655765,3435973836,4042322160,4278255360,4294901760],[]),([5,1431699455,2863311530,3435973836,4042322160,4278255360,4294901760],[(100,0)]),([5,1600085855,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,2155905152,2863311530,3435973836,4042322160,4278255360,4294901760],[(128,0)]),([5,2281736192,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,2290614272,2863311530,3435973836,4042322160,4278255360,4294901760],[(128,0)]),([5,2290649224,2852170240,3435973836,4042322160,4278255360,4294901760],[]),([5,2290649224,2863311530,3233857728,4042322160,4278255360,4294901760],[(128,0)]),([5,2290649224,2863311530,3435973836,4042322160,4278255360,4294901760],[(128,0)]),([5,2290649224,2863311530,3435973836,4042322160,4287168392,4294901760],[(56,0),(72,0),(128,0)]),([5,2829625512,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,2852126720,2863311530,3435973836,4042322160,4278255360,4294901760],[(72,0)]),([5,2852170240,2863311530,3422604288,3435973836,4042322160,4294901760],[]),([5,2852170240,2863311530,3435973836,4026593280,4042322160,4294901760],[(72,0),(96,0)]),([5,2852170240,2863311530,3435973836,4042322160,4278255360,4294901760],[(72,0)]),([5,2852170240,2863311530,3435973836,4042322160,4289396650,4294901760],[(72,0)]),([5,2852170240,2863311530,3435973836,4042322160,4294901760,4294967040],[(72,0)]),([5,2852170240,2863311530,4006407884,4042322160,4278255360,4294901760],[(56,0),(72,0),(128,0)]),([5,2861083272,2863311530,3435973836,4042322160,4278255360,4294901760],[(72,0),(128,0)]),([5,2861083272,3435973836,4042322160,4278255360,4291624908,4294901760],[]),([5,2861083272,3435973836,4042322160,4278255360,4294901760],[]),([5,2862656160,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311360,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,2863333375,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,2947526575,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3221274624,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3233857728,3435921408,4042322160,4278255360,4294901760],[(144,0)]),([5,2863311530,3233857728,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3233857728,3435973836,4278255360,4294901760,4294963440],[(172,0)]),([5,2863311530,3368601800,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3368601800,4042322160,4210752250,4278255360,4294901760],[]),([5,2863311530,3368601800,4042322160,4278255360,4294901760],[]),([5,2863311530,3422552064,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3422604288,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3422604288,3435973836,4042322160,4291624908,4294901760],[]),([5,2863311530,3431517320,3435973836,4042322160,4278255360,4294901760],[(136,0)]),([5,2863311530,3435187392,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3435921408,3435973836,4042322160,4278190080,4278255360],[(136,0)]),([5,2863311530,3435921408,3435973836,4042322160,4278255360,4294901760],[(136,0)]),([5,2863311530,3435921408,3435973836,4042322160,4278255360,4294963440],[(172,0)]),([5,2863311530,3435921408,3435973836,4042322160,4291624704,4294901760],[(80,0),(136,0),(176,0)]),([5,2863311530,3435956360,3435973836,4042322160,4278255360,4294901760],[(136,0)]),([5,2863311530,3435970752,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3435970752,4042322160,4278255360,4294901760],[]),([5,2863311530,3435970752,4042322160,4278255360,4294901760,4294963440],[(172,0)]),([5,2863311530,3435973632,3435973836,4042322160,4278255360,4294901760],[(136,0)]),([5,2863311530,3435973836,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,3435986943,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,3439316223,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,3486502863,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,3722304989,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,3941264106,4042322160,4278255360,4294901760],[(116,0),(188,0)]),([5,2863311530,3435973836,3974950124,4042322160,4278255360,4294901760],[(116,0)]),([5,2863311530,3435973836,3993038336,4008636142,4042322160,4294901760],[(156,0)]),([5,2863311530,3435973836,3993038336,4042322160,4278255360,4294901760],[(80,0)]),([5,2863311530,3435973836,3993038336,4042322160,4294901760],[(81,0)]),([5,2863311530,3435973836,4004179626,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,4006407884,4042322160,4278255360,4294901760],[(80,0),(116,0)]),([5,2863311530,3435973836,4008574976,4008636142,4042322160,4278255360],[(156,0)]),([5,2863311530,3435973836,4008574976,4042322160,4278255360],[]),([5,2863311530,3435973836,4008574976,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,4008618666,4042322160,4278255360,4294901760],[(172,0)]),([5,2863311530,3435973836,4008627404,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,4008636142,4042322160,4278255360,4294901760],[(116,0)]),([5,2863311530,3435973836,4042322160,4227922944,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4241292492,4278255360,4294901760],[(116,0)]),([5,2863311530,3435973836,4042322160,4243651824,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4244438268,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4278124286,4278255360,4294901760],[(196,0)]),([5,2863311530,3435973836,4042322160,4278190080,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4278233600,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4278242304,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4278251520,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4278251520,4294901760],[]),([5,2863311530,3435973836,4042322160,4278251520,4294901760,4294963440],[(172,0)]),([5,2863311530,3435973836,4042322160,4278255360,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4278255615,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4279238415,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4281597747,4294901760],[])]
noncomputable def K_2 : List (List ℕ × List (ℕ × ℕ)) := [([5,2863311530,3435973836,4042322160,4278255360,4283826005,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4287168392,4294901760],[(152,0)]),([5,2863311530,3435973836,4042322160,4278255360,4288741280,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4289374890,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4289396480,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4290838464,4294901760],[(148,0)]),([5,2863311530,3435973836,4042322160,4278255360,4291611852,4294901760],[(204,0)]),([5,2863311530,3435973836,4042322160,4278255360,4291624704,4294901760],[(152,0),(204,0)]),([5,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760],[(148,0),(204,0)]),([5,2863311530,3435973836,4042322160,4278255360,4293853166,4294901760],[(148,0),(204,0)]),([5,2863311530,3435973836,4042322160,4278255360,4293984000,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4294639610,4294901760],[(204,0)]),([5,2863311530,3435973836,4042322160,4278255360,4294770684,4294901760],[(204,0)]),([5,2863311530,3435973836,4042322160,4278255360,4294901760],[]),([5,2863311530,3435973836,4042322160,4278255360,4294901760,4294967040],[]),([5,2863311530,3435973836,4042322160,4278255360,4294901760,4294967210],[(188,0)]),([5,2863311530,3435973836,4042322160,4278255360,4294901760,4294967244],[(188,0)]),([5,2863311530,3435973836,4042322160,4278255360,4294901760,4294967295],[]),([5,2863311530,3435973836,4042322160,4278255360,4294942880],[(133,0)]),([5,2863311530,3435973836,4042322160,4278255360,4294945450,4294963440],[(172,0)]),([5,2863311530,3435973836,4042322160,4278255360,4294963200],[(106,0)]),([5,2863311530,3435973836,4042322160,4278255360,4294963440,4294967040],[(132,0),(188,0)]),([5,2863311530,3435973836,4210749680,4278255360,4294901760],[(77,0)]),([5,2863311530,3435973836,4210752250,4278255360,4294901760,4294963440],[]),([6,65535,2863311530,3435973836,4042322160,4278255360],[]),([6,65535,2863311530,3435973836,4042322160,4278255360,4294901760],[(2,0),(97,0)]),([6,252645135,2863311530,3435973836,4042322160,4278255360,4294901760],[(2,0),(169,0)]),([6,252645135,2863311530,3435973836,4278255360,4294901760],[(14,0)]),([6,1431655765,2863311530,3435973836,4042322160,4278255360,4294901760],[(97,0),(101,0),(169,0),(173,0)]),([6,1431655765,3435973836,4042322160,4278255360,4294901760],[(6,0),(14,0)]),([6,2290649224,2863311530,3435973836,4042322160,4278255360,4294901760],[(2,0),(97,0),(128,0),(169,0)]),([6,2852170240,2863311530,3435973836,4042322160,4278255360,4294901760],[(2,0),(72,0),(97,0),(101,0),(169,0)]),([6,2863311530,2863311530,3435973836,4042322160,4278255360,4294901760],[(97,0),(101,0),(169,0),(173,0)]),([6,2863311530,3233857728,3435973836,4042322160,4278255360,4294901760],[(102,0),(105,0),(177,0),(181,0),(145,0),(157,0)]),([6,2863311530,3422604288,3435973836,4042322160,4278255360,4294901760],[(6,0),(177,0)]),([6,2863311530,3435921408,3435973836,4042322160,4278255360,4294901760],[(174,0),(6,0),(105,0),(109,0),(136,0),(177,0)]),([6,2863311530,3435973836,3435973836,4042322160,4278255360,4294901760],[(6,0),(177,0)]),([6,2863311530,3435973836,4008636142,4042322160,4278255360,4294901760],[(137,0),(10,0),(116,0),(118,0),(117,0),(185,0)]),([6,2863311530,3435973836,4042322160,4244438268,4278255360,4294901760],[(118,0),(193,0),(197,0)]),([6,2863311530,3435973836,4042322160,4278190080,4278255360,4294901760],[(114,0),(118,0),(150,0),(193,0)]),([6,2863311530,3435973836,4042322160,4278255360,4278255360,4294901760],[(118,0),(14,0)]),([6,2863311530,3435973836,4042322160,4278255360,4289396650,4294901760],[(106,0),(150,0),(18,0),(205,0)]),([6,2863311530,3435973836,4042322160,4278255360,4291624908,4294901760],[(58,0),(98,0),(85,0),(118,0),(148,0),(150,0),(149,0),(193,0),(18,0),(204,0),(206,0),(205,0)]),([6,2863311530,3435973836,4042322160,4278255360,4293984240,4294901760],[(150,0),(18,0),(201,0),(205,0)]),([6,2863311530,3435973836,4042322160,4278255360,4294901760],[(75,0),(79,0),(131,0),(135,0),(6,0),(7,0),(139,0),(9,0),(119,0),(147,0),(151,0),(14,0),(15,0),(17,0)]),([6,2863311530,3435973836,4042322160,4278255360,4294901760,4294967040],[(134,0),(106,0),(186,0),(190,0),(206,0)]),([7,2863311530,3435973836,4042322160,4278255360,4294901760],[(75,0),(79,0),(131,0),(135,0),(6,0),(7,0),(139,0),(9,0),(119,0),(147,0),(151,0),(14,0),(15,0),(17,0)])]
set_option maxRecDepth 100000 in
theorem c_0 : K_0.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_1 : K_1.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_2 : K_2.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem hK_cert : T_cert.toList = (((K_0 ++ K_1) ++ K_2)).map Prod.fst := by decide +kernel
set_option maxRecDepth 100000 in
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=
  cover (p := stepOK M_ Y_ PD_ PM_ G_ T_cert) T_cert _ hK_cert (all_app (all_app c_0 c_1) c_2)

theorem base : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => Nat.testBit 3939033216 ((if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) + (if x 3 then 8 else 0) + (if x 4 then 16 else 0))) s → 8 ≤ s :=
  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert 7 8 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

def fn (x : Fin 5 → Bool) : Bool :=
  (3939033216 : ℕ).testBit (tableIndex x)

theorem lower (s : ℕ) (h : HasCircuitSize 5 fn s) : 8 ≤ s := by
  have eq : fn = (fun x : Fin 5 → Bool => Nat.testBit 3939033216
      ((if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
       (if x 2 then 4 else 0) + (if x 3 then 8 else 0) + (if x 4 then 16 else 0))) := by
    funext x
    revert x
    decide +kernel
  rw [eq] at h
  exact base s h

end CofactorCert

namespace ValueRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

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

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool ℕ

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

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, Stat.Valid w.length s) :
    Stat.Valid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    Stat.val (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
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
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, Stat.Valid m s → Stat.Valid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, Stat.Valid w.length s →
    Stat.val (w ++ t) s = Stat.val w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    Stat.Valid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    Stat.val (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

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
    show Stat.Valid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, Stat.Valid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Sum.inr i)

theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

end CircuitProof
namespace Restrict

open CircuitProof

theorem elim_snoc (n : ℕ) (A : List Gate) (g : Gate) (acc : List Stat × List Gate) :
    elim n (A ++ [g]) acc = elimStep n (elim n A acc) g := by
  simp [elim, List.foldl_append]

theorem elim_stats_length (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]
    simp [elimStep]
    omega

theorem inv_start {n n' : ℕ} (s0 : Fin n → Stat) (hv : ∀ i, Stat.Valid n' (s0 i))
    (y : Fin n' → Bool) :
    Inv n' (List.ofFn y) (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) (List.ofFn s0, []) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hlt : i < n
  · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
      getD_ofFn n s0 _ ⟨i, hlt⟩
    have h2 : (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)).getD i false
        = Stat.val (List.ofFn y) (s0 ⟨i, hlt⟩) :=
      getD_ofFn n (fun i => Stat.val (List.ofFn y) (s0 i)) _ ⟨i, hlt⟩
    show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [h1, h2]
    exact ⟨by simpa using hv ⟨i, hlt⟩, rfl⟩
  · show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem restrict_sem {n n' : ℕ} (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) :
    CleanL n' (elim n' gs (List.ofFn s0, [])).2 ∧
    ∀ (y : Fin n' → Bool) (o : ℕ),
      Stat.val (wiresFrom (elim n' gs (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' gs (List.ofFn s0, [])).1.getD o (Sum.inl false)) =
      (wiresFrom gs (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i))).getD o false := by
  constructor
  · exact clean_elim n' (List.ofFn fun _ : Fin n' => false) (by simp) gs _ _ hok
      (inv_start s0 hv _) (by intro p g hp; simp at hp)
  · intro y o
    exact ((inv_elim n' (List.ofFn y) (by simp) gs _ _ hok (inv_start s0 hv y)).2 o).2

theorem clean_fan (n : ℕ) (gs : List Gate) (o : ℕ) (h : CleanL n gs) : FanInTwo ⟨gs, o⟩ := by
  intro g hg
  exact (clean_nok n gs h g hg).1

theorem restrict_core {n n' : ℕ} (C : Circuit) (hfan : FanInTwo C) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) (f' : (Fin n' → Bool) → Bool)
    (he : ∀ y : Fin n' → Bool,
      C.eval (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) = f' y)
    (hnc : ∃ y y', f' y ≠ f' y') :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates ≤ nonNotCount C.gates ∧
      ∀ y : Fin n' → Bool, C'.eval (List.ofFn y) = f' y := by
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n' → Bool,
      Stat.val (wiresFrom (elim n' C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false)) = f' y := by
    intro y
    rw [hsem y C.output, ← he y]
    rfl
  cases hst : (elim n' C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr j =>
    refine ⟨⟨(elim n' C.gates (List.ofFn s0, [])).2, j⟩, clean_fan n' _ j hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n' C.gates (List.ofFn s0, [])
    · simpa [nonNotCount] using elim_nonNotCount n' C.gates (List.ofFn s0, [])
    · intro y
      have h := hval y
      rw [hst] at h
      exact h

theorem elim_count_marked (n : ℕ) (A B : List Gate) (g : Gate) (acc : List Stat × List Gate)
    (hg : isNotGate g.op = false)
    (hnone : (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1 = none) :
    nonNotCount (elim n (A ++ g :: B) acc).2 + 1 ≤ nonNotCount acc.2 + nonNotCount (A ++ g :: B) := by
  have h1 : elim n (A ++ g :: B) acc = elim n B (elimStep n (elim n A acc) g) := by
    simp [elim, List.foldl_append]
  have h2 := elim_nonNotCount n B (elimStep n (elim n A acc) g)
  have h3 := elim_nonNotCount n A acc
  have h4 : nonNotCount (elimStep n (elim n A acc) g).2 = nonNotCount (elim n A acc).2 := by
    show nonNotCount ((elim n A acc).2 ++ (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1.toList) = _
    rw [hnone]
    simp
  have h5 : nonNotCount (A ++ g :: B) = nonNotCount A + nonNotCount B + 1 := by
    simp [nonNotCount, List.countP_append, List.countP_cons, hg]
    omega
  rw [h1, h5]
  omega

theorem simplify_binary_some (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (m : ℕ)
    (ins : List Stat) (h : (simplify op m ins).1 ≠ none) :
    ∃ a b, ins = [Sum.inr a, Sum.inr b] := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd] at h ⊢
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr] at h ⊢

theorem simplify_not_inr (m : ℕ) (ins : List Stat) (k : ℕ)
    (h : (simplify GateOp.not m ins).2 = Sum.inr k) : ∃ a rest, ins = Sum.inr a :: rest := by
  rcases ins with _ | ⟨a, l⟩
  · simp [simplify, simpNot] at h
  · cases a with
    | inl c => simp [simplify, simpNot] at h
    | inr a => exact ⟨a, l, rfl⟩

theorem restrict_drop {n : ℕ} (C : Circuit) (hfan : FanInTwo C) (p : Fin n) (b : Bool)
    (f : (Fin n → Bool) → Bool) (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (hnc : ∃ x y : Fin n → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b)) :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates + 1 ≤ nonNotCount C.gates ∧
      ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = f (Function.update x p b) := by
  classical
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  let s0 : Fin n → Stat := fun i => if i = p then Sum.inl b else Sum.inr i.val
  have s0p : ∀ i : Fin n, i = p → s0 i = Sum.inl b := fun i h => if_pos h
  have s0n : ∀ i : Fin n, i ≠ p → s0 i = Sum.inr i.val := fun i h => if_neg h
  have hv : ∀ i, Stat.Valid n (s0 i) := by
    intro i
    by_cases h : i = p
    · rw [s0p i h]; trivial
    · rw [s0n i h]; exact i.isLt
  have hold : ∀ y : Fin n → Bool,
      (fun i => Stat.val (List.ofFn y) (s0 i)) = Function.update y p b := by
    intro y
    funext i
    by_cases h : i = p
    · rw [s0p i h, h, Function.update_self]; rfl
    · rw [s0n i h, Function.update_of_ne h]
      exact getD_ofFn n y false i
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n → Bool,
      Stat.val (wiresFrom (elim n C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false))
        = f (Function.update y p b) := by
    intro y
    rw [hsem y C.output, hold y, ← he]
    rfl
  cases hst : (elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr jo =>
    refine ⟨⟨(elim n C.gates (List.ofFn s0, [])).2, jo⟩, clean_fan n _ jo hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n C.gates (List.ofFn s0, [])
    swap
    · intro y
      have h := hval y
      rw [hst] at h
      exact h
    · by_cases hstrict : ∃ A g B, C.gates = A ++ g :: B ∧ isNotGate g.op = false ∧
          (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
            (g.inputs.map fun i => (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).1
              = none
      · obtain ⟨A, g, B, hsplit, hg, hnone⟩ := hstrict
        have hc := elim_count_marked n A B g (List.ofFn s0, []) hg hnone
        rw [← hsplit] at hc
        have hz : nonNotCount (([] : List Gate)) = 0 := rfl
        show nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1 ≤ nonNotCount C.gates
        have hc' : nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1
            ≤ nonNotCount ([] : List Gate) + nonNotCount C.gates := hc
        omega
      · exfalso
        push_neg at hstrict
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have key : ∀ A B, C.gates = A ++ B → ∀ i k,
            (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false) = Sum.inr k →
            (wiresFrom A (List.ofFn (Function.update x p true))).getD i false
              = (wiresFrom A (List.ofFn (Function.update x p false))).getD i false := by
          intro A
          induction A using List.reverseRecOn with
          | nil =>
            intro B _ i k hik
            have hik0 : (List.ofFn s0).getD i (Sum.inl false) = Sum.inr k := hik
            show (List.ofFn (Function.update x p true)).getD i false
              = (List.ofFn (Function.update x p false)).getD i false
            by_cases hlt : i < n
            · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
                getD_ofFn n s0 _ ⟨i, hlt⟩
              have hne : (⟨i, hlt⟩ : Fin n) ≠ p := by
                intro h
                rw [h1, s0p _ h] at hik0
                cases hik0
              have e1 : (List.ofFn (Function.update x p true)).getD i false
                  = Function.update x p true ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              have e2 : (List.ofFn (Function.update x p false)).getD i false
                  = Function.update x p false ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne]
            · exfalso
              rw [List.getD_eq_default _ _ (by simp; omega)] at hik0
              cases hik0
          | append_singleton A g ih =>
            intro B hsplit i k hik
            have hsplit' : C.gates = A ++ g :: B := by rw [hsplit]; simp
            have ihA := ih (g :: B) hsplit'
            have hgok : Ok g := hok g (by rw [hsplit']; simp)
            have hlen : (elim n A (List.ofFn s0, [])).1.length = n + A.length := by
              rw [elim_stats_length]; simp
            have hw : ∀ X : List Bool, wiresFrom (A ++ [g]) X = wiresFrom A X ++
                [g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false)] := by
              intro X; rw [wiresFrom_append]; rfl
            have hwl : ∀ X : List Bool, X.length = n →
                (wiresFrom A X).length = n + A.length := by
              intro X hX; rw [length_wiresFrom, hX]
            rw [elim_snoc] at hik
            have hik1 : ((elim n A (List.ofFn s0, [])).1 ++
                [(simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2]).getD i
                  (Sum.inl false) = Sum.inr k := hik
            rw [hw, hw]
            by_cases hi : i = n + A.length
            · have hik2 : (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2 = Sum.inr k := by
                rw [hi, ← hlen, getD_snoc_eq] at hik1
                exact hik1
              have e1 : ∀ X : List Bool, X.length = n →
                  (wiresFrom A X ++ [g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A X).getD i false)]).getD i false
                  = g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false) := by
                intro X hX
                rw [hi, ← hwl X hX, getD_snoc_eq]
              rw [e1 _ (by simp), e1 _ (by simp)]
              have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hgok.1
              have binary : (g.op = GateOp.and ∨ g.op = GateOp.or) →
                  g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p true))).getD i false)
                  = g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p false))).getD i false) := by
                intro hb
                have hnn : isNotGate g.op = false := by
                  rcases hb with h | h <;> rw [h] <;> rfl
                have hemit := hstrict A g B hsplit' hnn
                obtain ⟨a, b, hins⟩ := simplify_binary_some g.op hb _ _ hemit
                rcases hgi : g.inputs with _ | ⟨u, _ | ⟨v, _ | ⟨c, l⟩⟩⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hins
                  have hu := ihA u a hins.1
                  have hv' := ihA v b hins.2
                  simp only [List.map_cons, List.map_nil, hu, hv']
                · rw [hgi] at hins; simp at hins
              rcases hop with hop | hop | hop
              · exact binary (Or.inl hop)
              · exact binary (Or.inr hop)
              · rw [hop] at hik2
                obtain ⟨a, rest, hins⟩ := simplify_not_inr _ _ _ hik2
                rcases hgi : g.inputs with _ | ⟨u, l⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.cons.injEq] at hins
                  have hu := ihA u a hins.1
                  rw [hop]
                  simp only [GateOp.eval, List.map_cons, List.headD_cons, hu]
            · rw [getD_snoc_ne _ _ _ _ (by rw [hlen]; exact hi)] at hik1
              rw [getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi),
                getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi)]
              exact ihA i k hik1
        have hfin := key C.gates [] (by simp) C.output jo hst
        rw [← he, ← he]
        exact hfin

end Restrict

open CircuitProof Restrict

theorem partition_count (gs : List Gate) :
    opCount isNotGate gs + nonNotCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : isNotGate g.op <;>
      simp [opCount, nonNotCount, List.countP_cons, h] at ih ⊢ <;> omega

theorem hasCircuitSize_restrict {n m t : ℕ} {f : (Fin n → Bool) → Bool}
    (has : HasCircuitSize n f t) (p : Fin n) (b : Bool)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (pin : Fin n → Stat) (valid : ∀ i, Stat.Valid m (pin i))
    (sub : (Fin m → Bool) → Bool)
    (map : ∀ y, f (Function.update (fun i => Stat.val (List.ofFn y) (pin i)) p b) = sub y)
    (nonconst : ∃ y y', sub y ≠ sub y') :
    ∃ u, u + 1 ≤ t ∧ HasCircuitSize m sub u := by
  obtain ⟨C, fan, size, correct⟩ := has
  obtain ⟨y, y', different⟩ := nonconst
  have nc : ∃ x x' : Fin n → Bool,
      f (Function.update x p b) ≠ f (Function.update x' p b) := by
    refine ⟨(fun i => Stat.val (List.ofFn y) (pin i)), (fun i => Stat.val (List.ofFn y') (pin i)), ?_⟩
    rw [map y, map y']
    exact different
  obtain ⟨D, fd, nd, bd, correctD⟩ := restrict_drop C fan p b f correct hdep nc
  have evalD : ∀ z : Fin m → Bool, D.eval (List.ofFn fun i =>
      Stat.val (List.ofFn z) (pin i)) = sub z := by
    intro z
    rw [correctD, map]
  obtain ⟨E, fe, ne, be, evalE⟩ :=
    restrict_core D fd pin valid sub evalD ⟨y, y', different⟩
  refine ⟨E.size, ?_, ⟨E, fe, le_rfl, evalE⟩⟩
  have he := partition_count E.gates
  have hc := partition_count C.gates
  change E.gates.length + 1 ≤ t
  change C.gates.length ≤ t at size
  omega

end ValueRestriction

open PEqualNP.MetaComplexity ValueRestriction.CircuitProof

def fn (x : Fin 6 → Bool) : Bool := (16909548241125671040 : ℕ).testBit (tableIndex x)

private def pin0 : Fin 6 → Stat := ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl false, Sum.inr 3, Sum.inr 4]

theorem lower (t : ℕ) (has : HasCircuitSize 6 fn t) : 9 ≤ t := by
  have dep : ∃ x : Fin 6 → Bool, fn (Function.update x 3 true) ≠
      fn (Function.update x 3 false) :=
    ⟨(fun i => (22 : ℕ).testBit i.val), by decide⟩
  have valid : ∀ i : Fin 6, Stat.Valid 5 (pin0 i) := by
    intro i
    fin_cases i <;> norm_num [pin0, Stat.Valid]
  have cofactor : ∀ y : Fin 5 → Bool,
      fn (Function.update (fun i => Stat.val (List.ofFn y) (pin0 i)) 3 true) = CofactorCert.fn y := by
    decide +kernel
  have nc : ∃ x y : Fin 5 → Bool, CofactorCert.fn x ≠ CofactorCert.fn y :=
    ⟨(fun i => (7 : ℕ).testBit i.val), (fun i => (0 : ℕ).testBit i.val), by decide⟩
  obtain ⟨u, hu, hsmall⟩ :=
    ValueRestriction.hasCircuitSize_restrict has 3 true dep pin0 valid CofactorCert.fn cofactor nc
  have hlower := CofactorCert.lower u hsmall
  omega

end PEqualNP.Outside.V_meta_77218__k9

theorem PEqualNP.Outside.V_meta_77218__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548241125671040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548241125671040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  constructor
  · let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [9, 13]⟩], 14⟩
    exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · exact PEqualNP.Outside.V_meta_77218__k9.lower
