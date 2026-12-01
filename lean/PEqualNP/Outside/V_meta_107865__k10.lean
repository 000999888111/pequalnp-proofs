import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_107865__k10

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

-- Semantic live-wire lemmas adapted from lean/PEqualNP/Outside/L_meta_4159.lean at
-- 9e2a04f7eb4396b8185b8651ea31dc12556b0ca6.
-- Uses Sum for constants and wire names; instantiates the barrier with the row pairs below.

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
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
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_start gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)


abbrev Stat := Bool ⊕ ℕ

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
    obtain ⟨t, ht, htl⟩ := wiresFrom_start r.1.toList w'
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

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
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

def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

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

theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Sum.inl false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this

theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp
theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

inductive Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) : ℕ → List α → Prop
  | done : Run inv meet join y 0 [y]
  | perm {s xs zs} : xs.Perm zs → Run inv meet join y s xs → Run inv meet join y s zs
  | one {s a rest} (neg save : Bool) :
      Run inv meet join y s ((if neg then inv a else a) :: kept save a rest) →
      Run inv meet join y (s+1) (a :: rest)
  | two {s a b rest} (conj ka kb : Bool) :
      Run inv meet join y s ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)) →
      Run inv meet join y (s+1) (a :: b :: rest)

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by
  cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by
  cases b <;> simp [kept]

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
  induction h with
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

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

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

def shift (K a : ℕ) : ℕ := if a < K then a else a - 1

def shGate (K : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (shift K)⟩

def RelD (K : ℕ) (W W' : List Bool) : Prop :=
  W.length = W'.length + 1 ∧ K ≤ W'.length ∧
    ∀ a, a ≠ K → W'.getD (shift K a) false = W.getD a false

theorem relD_wires (K : ℕ) (post : List Gate) : ∀ W W' : List Bool,
    (∀ g ∈ post, K ∉ g.inputs) → RelD K W W' →
    RelD K (wiresFrom post W) (wiresFrom (post.map (shGate K)) W') := by
  induction post with
  | nil => intro W W' _ h; exact h
  | cons g post ih =>
    intro W W' hno h
    obtain ⟨h1, h2, h3⟩ := h
    have hv : (shGate K g).op.eval ((shGate K g).inputs.map fun i => W'.getD i false)
        = g.op.eval (g.inputs.map fun i => W.getD i false) := by
      simp only [shGate, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun e => hno g List.mem_cons_self (e ▸ ha))
    have s1 : wiresFrom (g :: post) W
        = wiresFrom post (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)]) := rfl
    have s2 : wiresFrom ((g :: post).map (shGate K)) W'
        = wiresFrom (post.map (shGate K))
          (W' ++ [(shGate K g).op.eval ((shGate K g).inputs.map fun i => W'.getD i false)]) := rfl
    rw [s1, s2, hv]
    apply ih _ _ (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    intro a haK
    rcases Nat.lt_trichotomy a W.length with hw | hw | hw
    · have hlt : shift K a < W'.length := by
        unfold shift; split <;> omega
      rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
      exact h3 a haK
    · have he : shift K a = W'.length := by
        unfold shift; split <;> omega
      rw [he, hw, getD_snoc_eq, getD_snoc_eq]
    · have hge : W'.length + 1 ≤ shift K a := by
        unfold shift; split <;> omega
      rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem del_gate (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate) (o : ℕ) (f : BFn n)
    (hok : ∀ g' ∈ pre ++ g :: post, Ok g')
    (hno : ∀ g' ∈ post, n + pre.length ∉ g'.inputs) (ho : o ≠ n + pre.length)
    (hev : ∀ x, val (pre ++ g :: post) n o x = f x) :
    HasCircuitSize n f (pre.length + post.length) := by
  refine ⟨⟨pre ++ post.map (shGate (n + pre.length)), shift (n + pre.length) o⟩, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.1 hg' with h | h
    · exact hok g' (List.mem_append_left _ h)
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 h
      have := hok g0 (List.mem_append_right _ (List.mem_cons_of_mem _ hg0))
      exact ⟨this.1, by simpa [shGate] using this.2⟩
  · simp [Circuit.size]
  · intro x
    rw [← hev x]
    show (wiresFrom (pre ++ post.map (shGate (n + pre.length))) (List.ofFn x)).getD
      (shift (n + pre.length) o) false = _
    unfold val
    have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
        (wiresFrom pre (List.ofFn x) ++
          [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
      rw [wiresFrom_append]; rfl
    have hl : (wiresFrom pre (List.ofFn x)).length = n + pre.length := by
      rw [length_wiresFrom]; simp
    rw [h1, wiresFrom_append]
    refine (relD_wires (n + pre.length) post _ _ hno ⟨by simp, by omega, ?_⟩).2.2 o ho
    intro a ha
    by_cases hlt : a < n + pre.length
    · have : shift (n + pre.length) a = a := by simp [shift, hlt]
      rw [this, List.getD_append _ _ _ _ (by omega)]
    · have : shift (n + pre.length) a = a - 1 := by simp [shift, hlt]
      rw [this, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

def Live (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live gs o (p + 1) a)) := by
  have hplt : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases hnd p hplt with h | ⟨q, g', hg', hin⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin⟩
        have := (hcl q g' hg').lt _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs) :
    ∀ d p, p + d = gs.length →
      Run (invF (n := n)) meetF joinF (val gs n o) d ((liveList gs n o p).map (val gs n)) := by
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
      · rintro ⟨_, h | ⟨q, hq, g', hg', _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1
          omega
    exact Run.perm (hperm.map (val gs n)) Run.done
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    have IH := ih (p + 1) (by omega)
    have hstep := live_succ n gs o hcl hnd p g hg
    have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
      (mem_liveList _ _ _ _ _).2 ⟨(hcl p g hg).lt a ha, Or.inr ⟨p, le_rfl, g, hg, ha⟩⟩
    have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
      Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
    have hvg := val_gate n gs p g hg (hcl p g hg).lt
    have hnd0 := nodup_liveList gs n o p
    
    have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
        val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
        Run (invF (n := n)) meetF joinF (val gs n o) (d + 1)
          ((liveList gs n o p).map (val gs n)) := by
      intro j neg hmem hval
      have hj := hin j ((hmem j).2 rfl)
      have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
        List.perm_cons_erase hj
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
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
    rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
    · apply single j true
      · intro a; simp [hinp]
      · funext x
        rw [hvg x, hop, hinp]
        simp [GateOp.eval]
    · by_cases hjk : j = k
      · subst hjk
        apply single j false
        · intro a; simp [hinp]
        · funext x
          rw [hvg x, hinp]
          rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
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
          intro a
          rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live gs o (p + 1) j)) j
              (kept (decide (Live gs o (p + 1) k)) k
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
          funext x
          rw [hvg x, hinp]
          rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        rw [List.map_cons, kept_map, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  classical
  let P : ℕ → Prop := fun t => ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length = t ∧
    ∀ x, val gs n o x = f x
  have hP : ∀ t, HasCircuitSize n f t → ∃ t', t' ≤ t ∧ P t' := by
    intro t ht
    obtain ⟨gs, o, hcl, hsz, hev⟩ := clean_of n f t hnc ht
    exact ⟨gs.length, hsz, gs, o, hcl, rfl, hev⟩
  obtain ⟨t0, ht0, hPt0⟩ := hP s h
  have hex : ∃ t, P t := ⟨t0, hPt0⟩
  have hmin : Nat.find hex ≤ t0 := Nat.find_min' hex hPt0
  obtain ⟨gs, o, hcl, hlen, hev⟩ := Nat.find_spec hex
  have hok : ∀ g ∈ gs, Ok g := fun g hg => (clean_nok _ gs hcl g hg).1
  have ho : o < n + gs.length := by
    by_contra hge
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hev y, ← hev y']
    unfold val
    rw [List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega),
      List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)]
  have hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs := by
    intro p hp
    by_contra hcon
    push_neg at hcon
    obtain ⟨hpo, hno⟩ := hcon
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
    obtain ⟨pre, post, rfl, hpl⟩ := split_at gs p g hg
    have hsz := del_gate n pre g post o f hok (by
      intro g' hg'
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hg'
      have := hno (pre.length + 1 + q) g' (by
        rw [List.getElem?_append_right (by omega)]
        have e : pre.length + 1 + q - pre.length = q + 1 := by omega
        rw [e]; simpa using hq)
      rw [hpl]; exact this) (by rw [hpl]; exact fun e => hpo e.symm) hev
    obtain ⟨t', ht', hPt'⟩ := hP _ hsz
    have := Nat.find_min' hex hPt'
    simp at hlen
    omega
  refine ⟨gs.length, by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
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
    exact run_live n gs o hcl ho hnd gs.length 0 (by omega)

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h with
  | done => simp
  | perm hp _ ih => rwa [←hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha,hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha,hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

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
      simp [mask,lo,Nat.testBit_two_pow_sub_one,show i < k+k by omega,show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal,lo,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,hi,show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo,Nat.testBit_two_pow_sub_one,hi]

def keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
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
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl,?_⟩
  apply List.any_eq_true.2 ⟨neg,by cases neg <;> simp,?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht,hsl2]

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
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨conj,by cases conj <;> simp,?_⟩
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
  · apply next_two_sorted (conj:=conj) (ka:=kb) (kb:=ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h with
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
  induction h with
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
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or,Nat.testBit_and] <;>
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
  | cons a t ih =>
    simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal,lo,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,hi,show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo,Nat.testBit_two_pow_sub_one,hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers,he,required_up h he]
  · simp [covers,he,required h]

def unpackWords (wt : Nat → Nat) (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | t+1, v => if v = 0 then [] else
      wt (v &&& (2^bits-1)) :: unpackWords wt bits t (v >>> bits)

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
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih
def barrier (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat)
    (action : Nat → Nat → Nat → Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s+1, i =>
    let ws := S (s+1) i
    !(next (mask k) (s+2-ws.length) ws fun tag zs =>
        covers k s zs &&
        (let j := action (s+1) i tag
         !(j < N s && zs.isPerm (S s j))))

theorem barrier_sound {k S N action : _} {s i : Nat}
    (hb : barrier k S N action s i = true)
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [barrier, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (tag : Nat) (zs : List Nat) := covers k s zs &&
        (let j := action (s+1) i tag
         !(j < N s && zs.isPerm (S s j)))
    have hF (tag : Nat) (zs : List Nat) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, Bool.true_and, Bool.not_eq_true',
        Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p hz)
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem barrier_all {k S N action : _} {cap : Nat}
    (hc : ∀ s ≤ cap, ∀ i < N s, barrier k S N action s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := barrier_sound (hc s hs i hi) hh
    exact ih q hq (by omega) j hj h

private def f (x : Fin 7 → Bool) : Bool :=
  (340282304884970476247818029617570119680 : ℕ).testBit (tableIndex x)

private def witness : Circuit :=
  ⟨[⟨.and, [4, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [7, 5]⟩,
    ⟨.and, [1, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [11, 13]⟩,
    ⟨.and, [10, 14]⟩, ⟨.or, [9, 15]⟩], 16⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem replay : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = f x := by
  decide +kernel

private theorem upper : HasCircuitSize 7 f 10 := by
  refine ⟨witness, ?_, by decide, replay⟩
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def rows : List Nat := [79, 31, 55, 99, 55, 82, 88, 56, 80, 104, 57, 99, 41, 71, 22, 88, 82, 82, 36, 31, 39, 67, 77, 57, 40, 27, 88, 78, 105, 31, 39, 79, 82, 99, 99, 68, 36, 53, 105, 27, 97, 53, 54, 57, 99, 12, 75, 79, 82, 105, 57, 29, 88, 104, 88, 28, 82, 88, 78, 105, 38, 40, 27, 97, 57, 34, 56, 38, 38, 17, 80, 52, 74, 99, 80, 74, 84, 42, 100, 100, 44, 81, 90, 120, 112, 120, 61, 107, 43, 103, 86, 89, 86, 90, 44, 81, 103, 83, 45, 42, 44, 59, 84, 90, 107, 90, 42, 100, 83, 114, 103, 84, 100, 61, 44, 91, 81, 84, 114, 44, 42, 44, 106, 95, 112, 100, 59, 61, 81, 42, 112, 92, 84, 92, 106, 113, 42, 42, 90, 100, 113, 42, 42, 44, 46, 81, 81, 100, 106, 115, 84, 90]
def inputs : List Nat := [0x261081c81a51278bc20221c80edbe6f2f83c1f, 0xb167424d4877ab37842b1a5501d487ea3b683f, 0x498838aaa7c8555641d0981488a638e85c6017, 0x91e76acf8e07bc69ed29056efee8c0bfc896c3, 0xe614bdd87ab2e2bc7e14e543dd0ea1268bc5f6, 0x39fbc6f7c76d3d43f9e29fb8261f7651941e9c, 0xfe1cfd3c79fbc3bebedf408f73d14f9c63ab69]
set_option maxRecDepth 4000 in
theorem rows_len : rows.length = 152 := by decide
theorem mask_rows : mask 76 = 2 ^ rows.length - 1 := by rw [rows_len]; rfl
theorem enc_inputs : (List.ofFn fun i : Fin 7 => (fun x : Fin 7 → Bool => x i)).map
    (fun a => encL a rows) = inputs := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem enc_goal : encL f rows = goal 76 := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem proper_fail : ∀ zs ∈ inputs.sublists, zs ≠ inputs →
    (cov 76 zs &&& lo 76) ≠ lo 76 := by decide +kernel

def wordE (i : Nat) : Nat :=
  (if i < 516 then (if i < 258 then (if i < 129 then (if i < 64 then (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then 0x0 else (if i < 3 then 0x204088208022084002 else 0xba1000063040144014)) else (if i < 6 then (if i < 5 then 0x9000400e00888602001 else 0x4105038002008802d146d0703809) else (if i < 7 then 0x8000000140000000000040020084016 else 0x8004001020000000000800080402001))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x80040010200000000008000e0182017 else 0x8004001160000000400800088002001) else (if i < 11 then 0x8080100088000000802c04090400001 else 0x48080120018000004000c080a2080003)) else (if i < 14 then (if i < 13 then 0x80020000004000800000062000000014 else 0x80024005024000000000022040100014) else (if i < 15 then 0x88020000004000000008022020080016 else 0x880200040040000000088000a0480003)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x880240050240000000088220e0582017 else 0xc0020020004000a5408c0ea022884496) else (if i < 19 then 0xc0020020006800050004080000800480 else 0xc002002401400021400c0aa062981416)) else (if i < 22 then (if i < 21 then 0xc002012401c000010806084010801400 else 0xc80a002008400001400c088022880402) else (if i < 23 then 0xc80a012401c000004008c080a2480003 else 0xc80a012409c00001480ec8c0b2c81403))) else (if i < 28 then (if i < 26 then (if i < 25 then 0xc80a412503c000004008c2a0e2582017 else 0xc80a41250bc00001480ecae0f2d83417) else (if i < 27 then 0x2808000000000000000400800088400001 else 0x2888020000004000000088000020080002)) else (if i < 30 then (if i < 29 then 0x630241000428010020276004088003801480 else 0x800082860014404100a5208c2a3001841480) else (if i < 31 then 0x802882860014486900052afe284015c096c0 else 0x1000000004001020000181000040040100014))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x10000080000000000000004008000a8080003 else 0x10000080040011600001814008400e8186017) else (if i < 35 then 0x10000880240051640001814088620e8586017 else 0x16302410004280100201a5000048062184016)) else (if i < 38 then (if i < 37 then 0x1800082860014404100000000000000000000 else 0x18000828600144041009810882630601c4016) else (if i < 39 then 0x180288a860014404100000488a000a8480003 else 0x180288a864015424100000488a220e8582017))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x180288a864015564100181488a400e8586017 else 0x18028ca8e013449c100014c8ee8c0bac81403) else (if i < 43 then 0x1e302038404184001209e3080241001044080 else 0x1e3020384041c4101201a3000201041141000)) else (if i < 46 then (if i < 45 then 0x1e302c386043c41412005608c288023881482 else 0x1e302c386043c4141209f30040e3041941494) else (if i < 47 then 0x1e302c386043c414120bf708c2eb0639c5496 else 0x6000100181002880200204000408002200000)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x6000108181002880200000000c00080602001 else 0x6000108181002880200204008008022080002) else (if i < 51 then 0x6000108181002880200204008c080a2682003 else 0x60001081851078b820220c80ad1c6f278380b)) else (if i < 54 then (if i < 53 then 0x60001881a50078a4200204008c2a0e2782017 else 0x60001c81a102689420021400ccaa0e2f83417) else (if i < 55 then 0x60001c81a112689c20021480ec8c0b2e83403 else 0x610818012000488420021880e0b6010c01400))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x61081881a100688420021c80ecbe0b2e83403 else 0x6108510100000883a0465aa760940158097c0) else (if i < 59 then 0x80800200148010200c0000000000000000000 else 0x80800200148010200c21a9000111e40342808)) else (if i < 62 then (if i < 61 then 0x88800228508144001c000a822215811441200 else 0x89884b28708144079c085a8260b7011841680) else (if i < 63 then 0x98800228548154201c0181400a018c8542001 else 0x98800a28748154241c0981000063040140014)))))) else (if i < 96 then (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0x98800aa8748154241c09810088630e05c2017 else 0x98800aa8748155641c09814008630e81c6017) else (if i < 67 then 0x98828aa8748154241c0981488a630e85c0017 else 0x1000400400010000a800000822004010000200)) else (if i < 70 then (if i < 69 then 0x1063420500050801802b02a822514611201a08 else 0x1163420500450903802b1a1400d006c8302809) else (if i < 71 then 0x11634245000528018020000000000000000000 else 0x11e3420784051c418129002c22e04099401201))) else (if i < 76 then (if i < 74 then (if i < 73 then 0x11e342c786053c41c120000000000000000000 else 0x11e342c786053c41e920052826084011801680) else (if i < 75 then 0x11e342cf8e053c49e92005682ec8c0b3c81683 else 0x11e36acf86053c41e920052caea840b9c81683)) else (if i < 78 then (if i < 77 then 0x180840240149010280cb008c22d14e98602a09 else 0x19eb4227850c184001e91a3420201809040200) else (if i < 79 then 0x19eb4227854d1d4381e21ab822115651141a08 else 0x19eb4227854d1d4381eb1abc22f15ed9743a09)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0x19eb42e7874d3d43c1e0981000063040140014 else 0x19eb42e7874d3d43c1ebbffcaefffefbfc7e9f) else (if i < 83 then 0x19eb42e7874d3d43e9e09d38260e7051941694 else 0x19eb4637c52c184039e09e3020041001040280)) else (if i < 86 then (if i < 85 then 0x200000004070031600021a110114074033683c else 0x20000008085103028002000000d00680202809) else (if i < 87 then 0x2000004000412103800200000010064010081c else 0x20000040402020000000000000040000000014))) else (if i < 92 then (if i < 90 then (if i < 89 then 0x20000048081022000000004000008022080016 else 0x20000048085123038002004000d086e238281f) else (if i < 91 then 0x200000c80a512703c002004008d2a6e278281f else 0x200000c80a51270bc00201480ed8c6f2f83c1f)) else (if i < 94 then (if i < 93 then 0x20108000004101028002008802114610000808 else 0x201080c00200200040000100040a2000800414) else (if i < 95 then 0x201080c002412503c0020188061b6650901c1c else 0x201080c802412503c00201880e9b66f0d83c1f))))) else (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0x201080c80a41250bc00201c80edbe6f2d81c1f else 0x201080c80a512703c00201c806dbe6f2b83c1f) else (if i < 99 then 0x20108410402000003800000000000000000000 else 0x201084d04220200078008500040e2000800494)) else (if i < 102 then (if i < 101 then 0x201084d042612503f8028588061f6650901c9c else 0x21000048085123178002185400d486ea38681f) else (if i < 103 then 0x260001481851238b8202204008d086e278281f else 0x26108100101002880202218806194610a01c08))) else (if i < 108 then (if i < 106 then (if i < 105 then 0x2610810010500382020220800013264030281c else 0x261081001050038a02022188061b6650b03c1c) else (if i < 107 then 0x26108100181102888202008802514610200808 else 0x26108108181002880200000000000000000000)) else (if i < 110 then (if i < 109 then 0x26108108181102888200000802c04090400001 else 0x261081081850038a0200000000000000000000) else (if i < 111 then 0x261081081850038a0200000000800080402001 else 0x261081081850038a020220c008d3a6e278281f)))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0x261081081851038a8202000000d00680202809 else 0x261081081851038a8202008802114610000808) else (if i < 115 then 0x261081081851038a8202008802d14690602809 else 0x261081081851038a8202008802d146f078281f)) else (if i < 118 then (if i < 117 then 0x261081081851038a8202208802d366d070281d else 0x261081081851038a820220c80ad1c6b268280b) else (if i < 119 then 0x261081081851039e8202008c02d14698602809 else 0x261081081851078b8202008802d146d0703809))) else (if i < 124 then (if i < 122 then (if i < 121 then 0x26108140181022880200214004088002800400 else 0x2610814018112289820221c80659c612a01c08) else (if i < 123 then 0x261081401851238b820221c8065be652b03c1c else 0x261081401851278b820221c806d9c6d2f03c09)) else (if i < 126 then (if i < 125 then 0x26108148181022880200004000008022080016 else 0x2610814818112289820221c80ed9c6b2e83c0b) else (if i < 127 then 0x261081481851238a820200c802d1c6b268281f else (if i < 128 then 0x261081481851238b8202004000d086e238281f else 0x261081481851238b8202008802d146d070281d)))))))) else (if i < 193 then (if i < 161 then (if i < 145 then (if i < 137 then (if i < 133 then (if i < 131 then (if i < 130 then 0x261081481851238b820200c802d1c6b268280b else 0x261081481851238b820200c802d1c6f278281f) else (if i < 132 then 0x261081481851238b820221c806d9c692e03c09 else 0x261081481851238b820221c806d9c6f2b83c1f)) else (if i < 135 then (if i < 134 then 0x261081801250078a420221880e1b6650f03c1c else 0x261081881a1002884200000008022020080016) else (if i < 136 then 0x261081881a50078a42000000088220e0582017 else 0x261081881a51038ac20200880ad366b068281f))) else (if i < 141 then (if i < 139 then (if i < 138 then 0x261081881a51078ac202008802d366d070281d else 0x261081881a51078ac20200880ad146b068280b) else (if i < 140 then 0x261081881a51078ac20200880ad366f078281f else 0x261081881a51078ac20221880edb6690e03c09)) else (if i < 143 then (if i < 142 then 0x261081c01a112689c20221c80e5be612e01c08 else 0x261081c01a112689c20221c80e5be672b81c1e) else (if i < 144 then 0x261081c01a51278bc20221c8065be652b01c1c else 0x261081c81a10228842000100040a2000800414)))) else (if i < 153 then (if i < 149 then (if i < 147 then (if i < 146 then 0x261081c81a102288420001400c088022880402 else 0x261081c81a102288420021400c0aa022880416) else (if i < 148 then 0x261081c81a102288420021400ccaa0a2e82417 else 0x261081c81a1022884200a1400c0ea022880416)) else (if i < 151 then (if i < 150 then 0x261081c81a1022884200a5408c0ea022884496 else 0x261081c81a1022886a0025400c0aa022880496) else (if i < 152 then 0x261081c81a10229c420021400c0ea022884416 else 0x261081c81a102688420021400c8aa0a2c80417))) else (if i < 157 then (if i < 155 then (if i < 154 then 0x261081c81a102688420021c80e0be032c81416 else 0x261081c81a102689420021400c0aa062981416) else (if i < 156 then 0x261081c81a112288c20021480ecae0b2c80417 else 0x261081c81a112289c20021400ccaa0a2880417)) else (if i < 159 then (if i < 158 then 0x261081c81a112289c20221c80e5be632a81c1e else 0x261081c81a112689c20001480ec8c0b2c81403) else (if i < 160 then 0x261081c81a112689c20021400ccaa0a2c80417 else 0x261081c81a112689c20021480e0ae032881416))))) else (if i < 177 then (if i < 169 then (if i < 165 then (if i < 163 then (if i < 162 then 0x261081c81a112689c20021480ecae0b2c81417 else 0x261081c81a112689c20221c80ed9c6b2e81c0b) else (if i < 164 then 0x261081c81a50238a420021400c8aa0a2c82417 else 0x261081c81a50238a420021400c8aa0e2982417)) else (if i < 167 then (if i < 166 then 0x261081c81a50238a420221c00c1ba662b82c1e else 0x261081c81a50278a420021400c0aa062980416) else (if i < 168 then 0x261081c81a50278a420021400c8aa0e2d82417 else 0x261081c81a51238ac202018806db6690e02c1d))) else (if i < 173 then (if i < 171 then (if i < 170 then 0x261081c81a51238ac20201c80ed9c6b2e82c0b else 0x261081c81a51238ac20221400cdaa6a2a82c1f) else (if i < 172 then 0x261081c81a51238ac20221c80e1be632880c1e else 0x261081c81a51238ac20221c80edbe6b2e82c1f)) else (if i < 175 then (if i < 174 then 0x261081c81a51238bc20221400c1aa662980c1e else 0x261081c81a51238bc20221400cdaa6e2b82c1f) else (if i < 176 then 0x261081c81a51238bc20221c80edbe6f2f82c1f else 0x261081c81a51278ac20221c80edbe6f2f82c1f)))) else (if i < 185 then (if i < 181 then (if i < 179 then (if i < 178 then 0x261081c81a51278bc20021400ccaa0e2d82417 else 0x261081c81a51278bc20021480ecae0f2d83417) else (if i < 180 then 0x261081c81a51278bc20200c80ad1c6b268280b else 0x261081c81a51278bc20200c80ad3e6f278281f)) else (if i < 183 then (if i < 182 then 0x261081c81a51278bc2020188061b6650901c1c else 0x261081c81a51278bc202018806d94690e03c09) else (if i < 184 then 0x261081c81a51278bc202018806db66d0f03c1d else 0x261081c81a51278bc20201880edb66f0f83c1f))) else (if i < 189 then (if i < 187 then (if i < 186 then 0x261081c81a51278bc20201c806dbe6f2f83c1f else 0x261081c81a51278bc20201c80ed9c6b2e83c0b) else (if i < 188 then 0x261081c81a51278bc20201c80ed9c6f2f83c1f else 0x261081c81a51278bc20201c80edbe6f2f83c1f)) else (if i < 191 then (if i < 190 then 0x261081c81a51278bc20221400cdaa6e2f82c1f else 0x261081c81a51278bc20221480edae6f2f83c1f) else (if i < 192 then 0x261081c81a51278bc20221c80e1be672981c1e else 0x261081c81a51278bc20221c80e9be6f2d83c1f)))))) else (if i < 225 then (if i < 209 then (if i < 201 then (if i < 197 then (if i < 195 then (if i < 194 then 0x261081c81a51278bc20221c80edbe6b2e83c1f else 0x261081c81a51278bc20221c80edbe6f2b83c1f) else (if i < 196 then 0x261081c81a51278bc20221c80edbe6f2d81c1f else 0x261081c81a51278bc20221c80edbe6f2f83c1f)) else (if i < 199 then (if i < 198 then 0x261081c81a51278bc20221c88efbe6f2f87c1f else 0x261081c81a51278bc202a1c80edfe6f2f83c1f) else (if i < 200 then 0x261081c81a51278bc202a5c88edfe6f2f87c9f else 0x261081c81a51278bc202bbd80edff6f2fc7c1f))) else (if i < 205 then (if i < 203 then (if i < 202 then 0x261081c81a51278bc20b21cc0efbeefaf83c1f else 0x261081c81a51278bea0225c80edbe6f2f83c9f) else (if i < 204 then 0x261081c81a51279fc20221c80edfe6f2f87c1f else 0x261081c81a51279fc20221cc0edbe6faf83c1f)) else (if i < 207 then (if i < 206 then 0x261081c85a302288420021400c0ea022880416 else 0x261081c85a71278bc20221c80edfe6f2f83c1f) else (if i < 208 then 0x26108510503002801206628101110700230928 else 0x26108510503002883a0667ab77194715a39fe8)))) else (if i < 217 then (if i < 213 then (if i < 211 then (if i < 210 then 0x26108518583002883a00000000000000000000 else 0x261085185871038aba02008802d14690602809) else (if i < 212 then 0x261085d85a3022887a0021400c0aa022880416 else 0x261085d85a3022887a008500040e2000800494)) else (if i < 215 then (if i < 214 then 0x261085d85a3022887a00a5400c0ea022880496 else 0x261085d85a71238afa02858806df6690e02c9d) else (if i < 216 then 0x261085d85a71278bfa0221c80edbe6f2f83c1f else 0x261085d85a71278bfa02a5c80edfe6f2f83c9f))) else (if i < 221 then (if i < 219 then (if i < 218 then 0x2610a9081851038a8202008c02d14698602809 else 0x2610a9c81a102288420021408c0aa022880416) else (if i < 220 then 0x2610a9c81a51278bc20221c88edbe6f2f83c1f else 0x2610a9c81a51278bc20221cc0edbe6faf83c1f)) else (if i < 223 then (if i < 222 then 0x267383c91a552f8bc22227e80edbe6f3f83c9f else 0x269081ca9e5137cbc302a5e88efbf6f3fc3c9f) else (if i < 224 then 0x271081081851039e8202189c02d546f878681f else 0x271081c81a50239e420039540c8ea0ea986417))))) else (if i < 241 then (if i < 233 then (if i < 229 then (if i < 227 then (if i < 226 then 0x271081c81a51278bc20221cc0edbe6faf83c1f else 0x271081c81a51278bc20239d80edfe6f2f83c1f) else (if i < 228 then 0x271081c81a51279fc20239dc0edfe6faf87c1f else 0x277383c91a552f8bc2223bd80edfe6f2f87c1f)) else (if i < 231 then (if i < 230 then 0x279081ca9e5137cbc30221c80edbe6f2f83c1f else 0x279081ca9e5137cbc302b9d88efff6f2fc7c1f) else (if i < 232 then 0x2790a98a9e5117cac302008c8af146b868280b else 0x2790a9ca9e1036c8430021448caaa0aac80417))) else (if i < 237 then (if i < 235 then (if i < 234 then 0x2790a9ca9e5137cbc30221cc8efbe6faf83c1f else 0x2790a9ca9e5137dfc30239dc8effe6faf87c1f) else (if i < 236 then 0x27f383cb9e143ec94320bf708c2eb0639c5496 else 0x27f383cb9e553fcbc32225e88efbe6f3f83c9f)) else (if i < 239 then (if i < 238 then 0x27f383cb9e553fcbc3223bf80efbf6f3fc3c1f else 0x27f383cb9e553fcbc322bff80edff6f3fc3c9f) else (if i < 240 then 0x27f383cb9e553fcbc322bff88efff6f3fc7c9f else 0x281884304168010210c29a900017364014081c)))) else (if i < 249 then (if i < 245 then (if i < 243 then (if i < 242 then 0x299880e287493543c1c29998061f7650941c1c else 0x299884f2c768354279c09d10040e3040940494) else (if i < 244 then 0x2e1881281959038a82c2008802d14690602809 else 0x2e1881e81b59278bc2c221c80edbe6f2f83c1f)) else (if i < 247 then (if i < 246 then 0x2e1881e81b59278bc2c23bd80edbfef2fc3c1f else 0x2e1885f85b79278bd2c2bbd80edff6f2fc3c1f) else (if i < 248 then 0x2e9881ea9f5937cbc3c221e82efbfef3fc3e1f else 0x2e9885fa9f5937cbfbc2a5e82edbf6f3fc3e9f))) else (if i < 253 then (if i < 251 then (if i < 250 then 0x2f9881aa9f5917cac3c2989802d776d074281d else 0x2f9881ea9f5837ca43c0b9500c0eb0629c0416) else (if i < 252 then 0x2f9881ea9f5937cbc3c239dc0efbfefafc3c1f else 0x2f9881ea9f5937cbc3c2b9d80edff6f2fc3c1f)) else (if i < 255 then (if i < 254 then 0x2f9881ea9f5937dfc3c2b9dc0edff6fafc7c1f else 0x2f9885fadf7837ca7bc0bd500c8eb0e2dc2497) else (if i < 256 then 0x2f9885fadf7937cbfbc2bdd80edff6f2fc3c9f else (if i < 257 then 0x2f98a9ea9f5937cbc3c2b9dc8efff6fafc3c1f else 0x30004004406101028002000000100600000808))))))))) else (if i < 387 then (if i < 322 then (if i < 290 then (if i < 274 then (if i < 266 then (if i < 262 then (if i < 260 then (if i < 259 then 0x3073c65540252801b82207a826194611801e88 else 0x316342454065290380221a100014064010081c) else (if i < 261 then 0x3163424d4065291780221a14009406e818681f else 0x3163424d48752b0380221a5000d486e238281f)) else (if i < 264 then (if i < 263 then 0x3173c2c542652d03c0221b98061f6650901c1c else 0x3173c6d542652903f8229f10041e2640900c9c) else (if i < 265 then 0x31e342c7c6653d43e9221f38261c4651901e9c else 0x31f3c2c786453d43e92205a8261b6651901e9c))) else (if i < 270 then (if i < 268 then (if i < 267 then 0x31f3c6d7c6253c41f9208528260e6011801694 else 0x3610c10c1851038aaa02008822d14690602a09) else (if i < 269 then 0x3610c10c5871038a8202008802d14690602809 else 0x3610c1cc1a51278bea0221c82edbe6f2f83e1f)) else (if i < 272 then (if i < 271 then 0x3610c1cc5a71278bc20221c80edbe6f2f83c1f else 0x3673c3cd1a552f8bc22b23e82edbe6f3f83e1f) else (if i < 273 then 0x3673c75558352a89ba2227e82659c613a01e88 else 0x3673c7dd5a752f8bfa2227e82edbe6f3f83e9f)))) else (if i < 282 then (if i < 278 then (if i < 276 then (if i < 275 then 0x3773c34d58752b8b82221a9802d546d070281d else 0x3773c3cd1a552f8bc22221c80edbe6f2f83c1f) else (if i < 277 then 0x3773c3cd1a552f8bc22b3bdc0edbe6faf83c1f else 0x3773c3cd5a752b8bc2223b500c1ea662980c1e)) else (if i < 280 then (if i < 279 then 0x3773c3cd5a752f8bc2223bd80edfe6f2f83c1f else 0x3773c3cd5a752f9fc2223bdc0edfe6faf87c1f) else (if i < 281 then 0x3773c7dd5a752b8bfa22bf500cdea6e2b82c9f else 0x3773c7dd5a752f8bfa22bfd80edfe6f2f83c9f))) else (if i < 286 then (if i < 284 then (if i < 283 then 0x37f3c3cf9e153ec9eb2025682e0ae033881696 else 0x37f3c3cf9e553fcbc32221c80edbe6f2f83c1f) else (if i < 285 then 0x37f3c3cf9e553fcbc32b21ec2efbe6fbf83e1f else 0x37f3c3cf9e553fcbeb2205a826d94691e03e89)) else (if i < 288 then (if i < 287 then 0x37f3c3cf9e553fcbeb2225e82edbe6f3f83e9f else 0x37f3c3cfde753fcbeb223ff82edfe6f3f83e9f) else (if i < 289 then 0x37f3c7dfde353ec9fb20a5682ecee0b3c81697 else 0x37f3c7dfde753fcbfb22a5e82edfe6f3f83e9f))))) else (if i < 306 then (if i < 298 then (if i < 294 then (if i < 292 then (if i < 291 then 0x37f3ebcf9e553fcbeb2225ecaefbe6fbf83e9f else 0x3818c43441690102b8c2008822114610000a08) else (if i < 293 then 0x3818c4f443692102f8c28588261f6610800e9c else 0x3818c4f443692503f8c20188261b6650901e1c)) else (if i < 296 then (if i < 295 then 0x397bc675416d2903b8e21a9822154650100a1c else 0x3998c4b6c7691542f9c2989822177650140a1c) else (if i < 297 then 0x39eb42e7c76d3d43c1e29a100016364014081c else 0x39fbc6f7c76d3d43f9e09d10040e3040940494))) else (if i < 302 then (if i < 300 then (if i < 299 then 0x39fbc6f7c76d3d43f9e09d38260e7051941694 else 0x39fbc6f7c76d3d43f9e2008822114610000a08) else (if i < 301 then 0x39fbc6f7c76d3d43f9e205a826194611801e88 else 0x39fbc6f7c76d3d43f9e205a8261b6651901e9c)) else (if i < 304 then (if i < 303 then 0x39fbc6f7c76d3d43f9e21fb8261d4651901e9c else 0x39fbc6f7c76d3d43f9e285a8261f6611801e9c) else (if i < 305 then 0x39fbc6f7c76d3d43f9e2989822177650140a1c else 0x39fbc6f7c76d3d43f9e29a9822177650140a1c)))) else (if i < 314 then (if i < 310 then (if i < 308 then (if i < 307 then 0x39fbc6f7c76d3d43f9e29db8261f7651941e9c else 0x39fbc6f7c76d3d43f9e29f10041e3640940c9c) else (if i < 309 then 0x39fbc6f7c76d3d43f9e29fb8261f7651941e9c else 0x39fbc6f7c76d3d43f9e2bfb8261f7651945e9c)) else (if i < 312 then (if i < 311 then 0x39fbc6f7c76d3d43f9e2bff8ae3ff6739c5e9e else 0x39fbc6f7c76d3d43f9eb9fbc26ff7ed9f43e9d) else (if i < 313 then 0x39fbc6ffc76d3d43f9e29fb82e9f76f1dc3e9f else 0x39fbc6ffc76d3d57f9e29fbc269f76f99c7e9f))) else (if i < 318 then (if i < 316 then (if i < 315 then 0x39fbc6ffcf6d3d4bf9e29ff82edff6f3dc1e9f else 0x39fbc6ffcf7d3f43f9e29ff826dff6f3bc3e9f) else (if i < 317 then 0x39fbeeffc76d3d43f9e29fbcaebf76f9dc1e9f else 0x3e18c12c1959038a82cb008c22d14e98602a09)) else (if i < 320 then (if i < 319 then 0x3e18c1ec1b59278bc2cb21cc2edbeefaf83e1f else 0x3e18c53c5979038abac2008822114610000a08) else (if i < 321 then 0x3e18c53c5979038abac2008822d14690602a09 else 0x3e18c5fc5b79238afac221c82e1be632880e1e)))))) else (if i < 354 then (if i < 338 then (if i < 330 then (if i < 326 then (if i < 324 then (if i < 323 then 0x3e18c5fc5b79238afac2a5c82edfe6b2e82e9f else 0x3e18c5fc5b79278bfac221c82edbe6f2f83e1f) else (if i < 325 then 0x3e18c5fc5b79278bfac2a5c82edfe6f2f83e9f else 0x3f7bc77d597d2b8bbae21ad822d5c6f2782a1f)) else (if i < 328 then (if i < 327 then 0x3f7bc7fd5b7d2f8bfae23bd82edfe6f2f83e1f else 0x3f98c5bedf7917cafbc298982ad776f07c2a1f) else (if i < 329 then 0x3f98c5fedf7937cbfbc2b9d82edff6f2fc3e1f else 0x3ffbc32f9d5d1fcb83eb1abc22f15ed9743a09))) else (if i < 334 then (if i < 332 then (if i < 331 then 0x3ffbc3ef9f5d3fcbc3e23bf82edbf6f3fc3e1f else 0x3ffbc3ef9f5d3fcbc3e2b9d80edff6f2fc3c1f) else (if i < 333 then 0x3ffbc3ef9f5d3fcbc3eb3bfc2efbfefbfc3e1f else 0x3ffbc3ef9f5d3fcbc3ebbffcaefffefbfc7e9f)) else (if i < 336 then (if i < 335 then 0x3ffbc3ef9f5d3fcbebe2bdf82edff6f3fc3e9f else 0x3ffbc3efdf7d3fcbc3e2bbd80edff6f2fc3c1f) else (if i < 337 then 0x3ffbc7f7d77d3fcbfbe2bfb8261f7651b41e9c else 0x3ffbc7f7df7d3fcbfbe2bff8265ff653b41e9c)))) else (if i < 346 then (if i < 342 then (if i < 340 then (if i < 339 then 0x3ffbc7ffdf7d3fcbfbe205a826194611801e88 else 0x3ffbc7ffdf7d3fcbfbe205e82ed9c6b3e83e8b) else (if i < 341 then 0x3ffbc7ffdf7d3fcbfbe225e82edbe6f3f83e9f else 0x3ffbc7ffdf7d3fcbfbe29fb8261f7651941e9c)) else (if i < 344 then (if i < 343 then 0x3ffbc7ffdf7d3fcbfbe29fb826df76d1f43e9d else 0x3ffbc7ffdf7d3fcbfbe29fb82edf76f1fc3e9f) else (if i < 345 then 0x3ffbc7ffdf7d3fcbfbe29ff826dff6f3fc3e9f else 0x3ffbc7ffdf7d3fcbfbe29ff82edff6f3fc3e9f))) else (if i < 350 then (if i < 348 then (if i < 347 then 0x3ffbc7ffdf7d3fcbfbe2bff82e1ff6739c1e9e else 0x3ffbc7ffdf7d3fcbfbe2bff82e9ff6f3dc3e9f) else (if i < 349 then 0x3ffbc7ffdf7d3fcbfbe2bff82edff6f3bc3e9f else 0x3ffbc7ffdf7d3fcbfbe2bff82edff6f3dc1e9f)) else (if i < 352 then (if i < 351 then 0x3ffbc7ffdf7d3fcbfbe2bff82edff6f3fc3e9f else 0x3ffbc7ffdf7d3fcbfbe2bff8aefff6f3fc7e9f) else (if i < 353 then 0x3ffbc7ffdf7d3fcbfbebbffc2efffefbfc3e9f else 0x3ffbc7ffdf7d3fdffbe2bffc2edff6fbfc7e9f))))) else (if i < 370 then (if i < 362 then (if i < 358 then (if i < 356 then (if i < 355 then 0x3ffbefffdf7d3fcbfbe2bffcaefff6fbfc3e9f else 0x40003808208040140010000000000000000000) else (if i < 357 then 0x40003808208040140010000488a008a8486003 else 0x40003888228040144010800088062020084016)) else (if i < 360 then (if i < 359 then 0x4000388822c0451640108000888620e0586017 else 0x4100388822c0411640109814888620e8186017) else (if i < 361 then 0x4180388aa68054544110800488a620a8484017 else 0x46001100309042940214600101000900236120))) else (if i < 366 then (if i < 364 then (if i < 363 then 0x460039003080408802146002d8200804408140 else 0x460039083890429c0210204488e088aa686003) else (if i < 365 then 0x4610bd90328040887a14e502dc0a20048085c0 else 0x4808102021c8411600d0981000063840146014)) else (if i < 368 then (if i < 367 then 0x4808143061a8401410d4da1101041900074120 else 0x4808382821c8411600d0000400800888402001) else (if i < 369 then 0x480838a823c8411640d08004888628a8486017 else 0x480838a823c8451640d00004088228e8582017)))) else (if i < 378 then (if i < 374 then (if i < 372 then (if i < 371 then 0x488838a2a788544041d0800088223800440000 else 0x488838a2a7c8555641d0981088263840546014) else (if i < 373 then 0x488838aaa7c8555641d0800488a23888442001 else 0x48883c32a588504039d4c422f02018050483c0)) else (if i < 376 then (if i < 375 then 0x4908382821c8411600d01814008408e8586017 else 0x49883822a588505401d0981480241808044000) else (if i < 377 then 0x498838a2a7c8555641d0981480263848144014 else 0x498838aaa7c8555641d0000400800888402001))) else (if i < 382 then (if i < 380 then (if i < 379 then 0x498838aaa7c8555641d0000488a008a8482003 else 0x498838aaa7c8555641d0000488a228e8582017) else (if i < 381 then 0x498838aaa7c8555641d0181488a408e8586017 else 0x498838aaa7c8555641d0800488a628a8486017)) else (if i < 384 then (if i < 383 then 0x498838aaa7c8555641d0981000063040140014 else 0x498838aaa7c8555641d09810880630601c4016) else (if i < 385 then 0x498838aaa7c8555641d09810888630e05c6017 else (if i < 386 then 0x498838aaa7c8555641d09814008638c8542015 else 0x498838aaa7c8555641d09814008638e85c6017)))))))) else (if i < 451 then (if i < 419 then (if i < 403 then (if i < 395 then (if i < 391 then (if i < 389 then (if i < 388 then 0x498838aaa7c8555641d09814088638e85c2017 else 0x498838aaa7c8555641d09814888630e81c6017) else (if i < 390 then 0x498838aaa7c8555641d09814888638e85c6017 else 0x498838aaa7c8555641d0981488a630e85c4017)) else (if i < 393 then (if i < 392 then 0x498838aaa7c8555641d0981488a638e85c2017 else 0x498838aaa7c8555641d0981488a638e85c6017) else (if i < 394 then 0x498838aaa7c8555641d0b85488a6b8ea5c6017 else 0x498838aaa7c8555641d0ba1488a638e85c6017))) else (if i < 399 then (if i < 397 then (if i < 396 then 0x498838aaa7c8555641d9981488e638e87c6017 else 0x498838eaafc97557c1d0985488e6b8ea5c6017) else (if i < 398 then 0x498838eaafc9755fc1d0995c8eeef8fadc7417 else 0x49eb3aeba7cc7d5741f09a5488a6b8ea5c6017)) else (if i < 401 then (if i < 400 then 0x49eb3aeba7cc7d5741f0bf748caeb8ebdc7497 else 0x4e1895303188408012d4e08000033800040100) else (if i < 402 then 0x4e18bd30318840883ad4408a72014814408340 else 0x4e98bdb2b78854c87bd4e5aafe2b7815c497c0)))) else (if i < 411 then (if i < 407 then (if i < 405 then (if i < 404 then 0x4f8839aabfd857de43d0981488e638e87c6017 else 0x4f8839aabfd857de43d0b85488a6b8ea5c6017) else (if i < 406 then 0x4f8839aabfd857de43d0b85488e6b8ea7c6017 else 0x4f98bdbab7c855de7bd4fdbefeaf78fddcf7d7)) else (if i < 409 then (if i < 408 then 0x4ffbbff3b78c7cc97bf4fffafe2ff877dcd7d6 else 0x59eb7aafa7cd5d57c1fb9abcaaf77ef97c7a1f) else (if i < 410 then 0x59eb7aefa7cd7d57c1f0981488a638e85c6017 else 0x59eb7aefa7cd7d57e9f09d3caeae78f9dc7697))) else (if i < 415 then (if i < 413 then (if i < 412 then 0x5ffbffb7b7cd5dcbfbffffbefefb7eddf4bfc9 else 0x6010bcd862a06014781085008c0e2020884496) else (if i < 414 then 0x6610951070b042941214e00101062100034134 else 0x6610b9083890429c0210000000000000000000)) else (if i < 417 then (if i < 416 then 0x6610b90838d1439e8212008802d14690602809 else 0x6610b9883a90429c4210800088062020084016) else (if i < 418 then 0x6610b9883ad1439ec21280888ad766b068681f else 0x6610b9c83a90629c421021400c0aa022880416))))) else (if i < 435 then (if i < 427 then (if i < 423 then (if i < 421 then (if i < 420 then 0x6610b9c83a90629c4210a1408c0ea022884416 else 0x6610b9c83ad1679fc21221c80edbe6f2f83c1f) else (if i < 422 then 0x6610b9c83ad1679fc21221cc8efbeefaf87c1f else 0x6610b9c83ad1679fc212a1c88edfe6f2f87c1f)) else (if i < 425 then (if i < 424 then 0x6610bdd87ab0629c7a10a5408c0ea022884496 else 0x6610bdd87af1679ffa12a5c88edfe6f2f87c9f) else (if i < 426 then 0x6710b9c83ad1639fc212b9548cdea6eab86c1f else 0x6710b9c83ad1679fc212b9dc8edfe6faf87c1f))) else (if i < 431 then (if i < 429 then (if i < 428 then 0x6790b9cabe9176ddc310a14c8eeee0bac85417 else 0x6790b9cabed177dfc312a1cc8effe6faf87c1f) else (if i < 430 then 0x698838eaafd8775641d0985488a6b8ea5c6017 else 0x698838eaafd97757c1d2985488f6beea7c681f)) else (if i < 433 then (if i < 432 then 0x698838eae7e8755641d0981488a638e85c6017 else 0x6998b8eaa7c97557c1d2999c8ebf7ef8dc7c1f) else (if i < 434 then 0x6998bcbae7e8555679d0981488a638e85c6017 else 0x6998bcfae7e8755679d09d148cae38e8dc6497)))) else (if i < 443 then (if i < 439 then (if i < 437 then (if i < 436 then 0x6e1891e83bd9679fc2d2b9d80edffef2fc7c1f else 0x6e18953071f8439612d6408101110f00232928) else (if i < 438 then 0x6e18953071f8439612d6fa9101173f4037693c else 0x6e18953071f8439e3ad6ffbb771f7f55b7fffc)) else (if i < 441 then (if i < 440 then 0x6e1895f87bf9679fd2d6fbd90fdffff2ff7d3f else 0x6e18b92839d8439e02d0000400800888402001) else (if i < 442 then 0x6e18b92839d9439e82d2008c02d14e98602809 else 0x6e18b9e83bd8639e42d021440c8aa8aac82417))) else (if i < 447 then (if i < 445 then (if i < 444 then 0x6e18b9e83bd9639ec2d2a1cc8edfeebae86c1f else 0x6e18b9e83bd9679fc2d221cc0edbeefaf83c1f) else (if i < 446 then 0x6e18b9e83bd9679fc2d2a1cc8edfeefaf87c1f else 0x6e98b9eabfd977cbc3d2a1c88efbfef2fc3c1f)) else (if i < 449 then (if i < 448 then 0x6e98bdb2f7f857de7bd6ffbbff3f7f55f7fffc else 0x6e98bdfabfd977cbfbd6e5eafefbfef7fcbfdf) else (if i < 450 then 0x6f18b96839d9639f82d218dc02d5cefa78681f else 0x6f18b9e83bd9679fc2d239dc0edfeefaf87c1f)))))) else (if i < 483 then (if i < 467 then (if i < 459 then (if i < 455 then (if i < 453 then (if i < 452 then 0x6f98b9aabfd857de43d0000488a008a8482003 else 0x6f98b9aabfd857de43d0981488a638e85c6017) else (if i < 454 then 0x6f98b9aabfd957dec3d2989c8af77ef87c681f else 0x6f98b9eabfd877de43d0985488a6b8ea5c6017)) else (if i < 457 then (if i < 456 then 0x6f98b9eabfd877de43d0b9548caeb8eadc6417 else 0x6f98b9eabfd977dec3d2b9dc8efffefafc6c1f) else (if i < 458 then 0x6f98b9eabfd977dfc3d0b9548ceeb8eadc6417 else 0x6f98b9eabfd977dfc3d0b95c8eeef8fadc7417))) else (if i < 463 then (if i < 461 then (if i < 460 then 0x6f98b9eabfd977dfc3d201cc8ef9cebae83c0b else 0x6f98b9eabfd977dfc3d221cc8efbeefaf83c1f) else (if i < 462 then 0x6f98b9eabfd977dfc3d298dc8af7fefa7c681f else 0x6f98b9eabfd977dfc3d2999c06df7ed8f43c1d)) else (if i < 465 then (if i < 464 then 0x6f98b9eabfd977dfc3d2999c8eff7ef8fc7c1f else 0x6f98b9eabfd977dfc3d299dc8efffefafc7c1f) else (if i < 466 then 0x6f98b9eabfd977dfc3d2b9548cfebeeafc6c1f else 0x6f98b9eabfd977dfc3d2b9d88e1ff6729c5c1e)))) else (if i < 475 then (if i < 471 then (if i < 469 then (if i < 468 then 0x6f98b9eabfd977dfc3d2b9d88edff6f2fc7c1f else 0x6f98b9eabfd977dfc3d2b9dc0edffefafc3c1f) else (if i < 470 then 0x6f98b9eabfd977dfc3d2b9dc8ebffefadc7c1f else 0x6f98b9eabfd977dfc3d2b9dc8efffefafc7c1f)) else (if i < 473 then (if i < 472 then 0x6f98bdbaf7f857d653d6fa9589b73fe87f693f else 0x6f98bdbafff857de7bd0981488a638e85c6017) else (if i < 474 then 0x6f98bdfafff877de7bd0bd548caeb8eadc6497 else 0x6f98bdfafff977dffbd2bddc8efffefafc7c9f))) else (if i < 479 then (if i < 477 then (if i < 476 then 0x6ffb97f3f7fc7fd753f6fff18d3fbf63bf7dbe else 0x6ffbbbebbfdd7fdfc3f2bffc8efffefbfc7c9f) else (if i < 478 then 0x7818fc3c61e94116b8d2008c22914e98402a09 else 0x7998fcbee7e95556f9d2989caab77ef85c6a1f)) else (if i < 481 then (if i < 480 then 0x79eb7aefe7ed7d57c1f29a1488b63ee85c681f else 0x79fbfeffe7ed7d57f9f29fb8261f7651941e9c) else (if i < 482 then 0x79fbfeffe7ed7d57f9f29fb8ae1f76719c5e9e else 0x79fbfeffe7ed7d57f9f29fbc269f7ed9d43e9d))))) else (if i < 499 then (if i < 491 then (if i < 487 then (if i < 485 then (if i < 484 then 0x79fbfeffe7ed7d57f9f29fbcaebf7ef9dc7e9f else 0x7e18fd3c79f9439ebad2008c22d14e98602a09) else (if i < 486 then 0x7e18fdfc7bf9679ffad221cc2edbeefaf83e1f else 0x7f98fdbefff957defbd2989caaf77ef87c6a1f)) else (if i < 489 then (if i < 488 then 0x7f98fdfefff977dffbd2b9dcaefffefafc7e1f else 0x7ffbd737f5fd5fd793fffabd23f77fd9777b3d) else (if i < 490 then 0x7ffbd7f7f7fd7fd7fbf6ffb9271f7f51b77fbc else 0x7ffbfbefbfdd7fdfc3fbbbfcaefffefbfc7e1f))) else (if i < 495 then (if i < 493 then (if i < 492 then 0x7ffbfbefbfdd7fdfebf2bdfcaefffefbfc7e9f else 0x7ffbfbeffffd7fdfc3f2bbdc8efffefafc7c1f) else (if i < 494 then 0x7ffbfff7f7ed7dcbfbf6ffbafe3f7e55d49fdc else 0x7ffbfffffffd7fdffbf29fb8261f7651941e9c)) else (if i < 497 then (if i < 496 then 0x7ffbfffffffd7fdffbf29fbc26df7ed9f43e9d else 0x7ffbfffffffd7fdffbf29fbcaeff7ef9fc7e9f) else (if i < 498 then 0x7ffbfffffffd7fdffbf2bff8ae1ff6739c5e9e else 0x7ffbfffffffd7fdffbf2bff8aedff6f3fc7e9f)))) else (if i < 507 then (if i < 503 then (if i < 501 then (if i < 500 then 0x7ffbfffffffd7fdffbf2bffc2edffefbfc3e9f else 0x7ffbfffffffd7fdffbf2bffcaebffefbdc7e9f) else (if i < 502 then 0x7ffbfffffffd7fdffbf2bffcaefffefbfc7e9f else 0x80040008081282340409004501c081aa2b6023)) else (if i < 505 then (if i < 504 then 0x800400480802a0200400004000008022080002 else 0x800428080802802804090046d8e080ae488043) else (if i < 506 then 0x80042808080280282c00000250000004008040 else 0x800428c80a02a0204400004088008022080002))) else (if i < 511 then (if i < 509 then (if i < 508 then 0x800428c80a02a0286c000542dc0880268884c2 else 0x800428c80a03a429ec00054adec8c0b6c894c3) else (if i < 510 then 0x818428ca8e02b4686d000546dca880aec884c3 else 0x86040100181282a8060d604351408106238160)) else (if i < 513 then (if i < 512 then 0x9004400c080380208409000400c00088000001 else 0x9004680c080380208409000400c00088400001) else (if i < 514 then 0x9004680c08038028ac09000e72c0409c408241 else (if i < 515 then 0x900468cc0a03a028ec09054efec8c0bec886c3 else 0x900468cc0a03a429ec09014e7ec8c0bec89643)))))))))) else (if i < 774 then (if i < 645 then (if i < 580 then (if i < 548 then (if i < 532 then (if i < 524 then (if i < 520 then (if i < 518 then (if i < 517 then 0x906742450807a8218429004000408002000000 else 0x906742450807a829ac29056a7648c0178096c0) else (if i < 519 then 0x90674615402688203c2d4623710001050383e0 else 0x916742054026883404291a1501040108034020)) else (if i < 522 then (if i < 521 then 0x9167424d0807a8218420004000008022080002 else 0x9167424d0807a8218429000400c00088000001) else (if i < 523 then 0x9167424d0807a8218429004400c080aa080003 else 0x9167424d0807a82184291a5400c480ea184017))) else (if i < 528 then (if i < 526 then (if i < 525 then 0x9167424d0807a8358429004400c480aa084017 else 0x9167424d0817aa358429004501c081aa2b6023) else (if i < 527 then 0x9167424d0847a9238429004400c080ea182017 else 0x9167424d0847a9238429185400c480ea180017)) else (if i < 530 then (if i < 529 then 0x9167424d0847a923842b1a5400d086ea38280b else 0x9167424d0847a9378429004400c080aa082003) else (if i < 531 then 0x9167424d0847a9378429185400c480ea186017 else 0x9167424d4827a83584291a5501c481aa0b4023)))) else (if i < 540 then (if i < 536 then (if i < 534 then (if i < 533 then 0x916742cd0a07ac21c429004408c080aa480003 else 0x916742cd0a07ac29c429014c0ec8c0bac81403) else (if i < 535 then 0x916742cd0a47ad23c429004408c2a0ea582017 else 0x91676a4d0807a8218429004400c080aa480003)) else (if i < 538 then (if i < 537 then 0x91676a4d0807a829ac29004e72c0c0be488243 else 0x91676acd0a07a821c429004488c080aa080003) else (if i < 539 then 0x91676acd0a07a829ec290546dcc880ae8884c3 else 0x9184688e8e039468ed09000efae040bc488243))) else (if i < 544 then (if i < 542 then (if i < 541 then 0x91e742c78e07bc69ed29056a7648c0178096c0 else 0x91e742c78e07bc69ed29056afe68c0378896c2) else (if i < 543 then 0x91e742cf8e07bc61c529004400c080aa080003 else 0x91e742cf8e07bc61c529004408c080aa480003)) else (if i < 546 then (if i < 545 then 0x91e742cf8e07bc61c529004488e080aa080003 else 0x91e742cf8e07bc61c52905648ce880ab881483) else (if i < 547 then 0x91e742cf8e07bc61ed2005682608c033881682 else 0x91e742cf8e07bc61ed29052c26c84099801681))))) else (if i < 564 then (if i < 556 then (if i < 552 then (if i < 550 then (if i < 549 then 0x91e742cf8e07bc61ed29056c26c8c0bb881683 else 0x91e742cf8e07bc69ed29056c2ec8c0bbc81683) else (if i < 551 then 0x91e76a07840698602d290426f020000d0082c0 else 0x91e76ac78607bc61ed29052ef628401d8096c0)) else (if i < 554 then (if i < 553 then 0x91e76acf8e07bc61c520004088008022080002 else 0x91e76acf8e07bc61c520004488a080aa480003) else (if i < 555 then 0x91e76acf8e07bc61c529000400c00088400001 else 0x91e76acf8e07bc61c529000488e000a8480003))) else (if i < 560 then (if i < 558 then (if i < 557 then 0x91e76acf8e07bc61c529004400c080aa480003 else 0x91e76acf8e07bc61c529004488c080aa080003) else (if i < 559 then 0x91e76acf8e07bc61c529004488e080aa480003 else 0x91e76acf8e07bc61ed29056caee8c0bbc81683)) else (if i < 562 then (if i < 561 then 0x91e76acf8e07bc69c529004488e080aa480003 else 0x91e76acf8e07bc69c529014c8ee8c0bac81403) else (if i < 563 then 0x91e76acf8e07bc69ed20052a760840158096c0 else 0x91e76acf8e07bc69ed20056afe08c0378896c2)))) else (if i < 572 then (if i < 568 then (if i < 566 then (if i < 565 then 0x91e76acf8e07bc69ed20056afec8c0b7c896c3 else 0x91e76acf8e07bc69ed20056efea8c0bfc896c3) else (if i < 567 then 0x91e76acf8e07bc69ed29004efae0c0be488243 else 0x91e76acf8e07bc69ed29052e76c8409dc096c1)) else (if i < 570 then (if i < 569 then 0x91e76acf8e07bc69ed29052efee840bdc896c3 else 0x91e76acf8e07bc69ed290546dce880aec884c3) else (if i < 571 then 0x91e76acf8e07bc69ed29056e76c8c0bfc896c3 else 0x91e76acf8e07bc69ed29056e7ec8c0bfc896c3))) else (if i < 576 then (if i < 574 then (if i < 573 then 0x91e76acf8e07bc69ed29056efec8c0bf8896c3 else 0x91e76acf8e07bc69ed29056efec8c0bfc896c3) else (if i < 575 then 0x91e76acf8e07bc69ed29056efee8c0bfc896c3 else 0x91e76acf8e07bc69ed29056efee8c8bfe8b6c3)) else (if i < 578 then (if i < 577 then 0x91e76acf8e07bc69ed29256efee8c0bfc8d6c3 else 0x91e76acf8e07bc69ed29bf7efeeef0ffdcd6d7) else (if i < 579 then 0x91e76acf8e47bd6bed29056efee8c0bfc8b6c3 else 0x91e76acf8e47bd6bed29056efeeae0ffd8b6d7)))))) else (if i < 612 then (if i < 596 then (if i < 588 then (if i < 584 then (if i < 582 then (if i < 581 then 0x91e76acf8e47bd7fed29056efee8c0bfc8b6c3 else 0x91e76acf8e47bd7fed291d7efeecc0ffd8f6d7) else (if i < 583 then 0x9767434d1817aaa98629204408c080aa682003 else 0x97e76bcf9e17bee9c729204488e080aa682003)) else (if i < 586 then (if i < 585 then 0x97e76bcf9e17bee9ef29256efee8c0bfe8b6c3 else 0x97f7efdf9e07bce9ff2d65eefee9c0bfc897c3) else (if i < 587 then 0x99ef42ef8f4fbd63c5e9985400c6b0ea1c0017 else 0x99ef6aef8f4fbd6bede9056efee8c0bfc896c3))) else (if i < 592 then (if i < 590 then (if i < 589 then 0x99ef6aef8f4fbd6bede99d7efeeef0ffdc96d7 else 0x99ef6aef8f4fbd6bedeb1ffefef9defffcbecb) else (if i < 591 then 0xa0040008483282340400000101000100030020 else 0xa00400484832a23404000041010481220b4036)) else (if i < 594 then (if i < 593 then 0xa00400484873a3378402004101d487e23b683f else 0xa00428c84a32a23c6c000543dd0c81268bc4f6) else (if i < 595 then 0xa01484d84a32a2347c008541050ea1228b44b6 else 0xa014acd84a22a0287c008542dc0ea0268884d6)))) else (if i < 604 then (if i < 600 then (if i < 598 then (if i < 597 then 0xa10400484872a33604001855018481ea1b6037 else 0xa61481c81a12a2a8460021400c0aa022880416) else (if i < 599 then 0xa61481c81a53a7abc60221c80edbe6f2f83c1f else 0xa61481c85a32a2bc460021410d0ea1228b4436)) else (if i < 602 then (if i < 601 then 0xa61481c85a73a7bfc60221c90fdfe7f2fb7c3f else 0xa61485505832a2a83e046543550881068385e0) else (if i < 603 then 0xa614a9c81a12a2a8460021408c0aa022880416 else 0xa614a9c81a12a2a86e002542dc0aa0268884d6))) else (if i < 608 then (if i < 606 then (if i < 605 then 0xa614a9c81a53a7abc60221c88edbe6f2f83c1f else 0xa614a9c81a53a7abee0225cadedbe6f6f8bcdf) else (if i < 607 then 0xb004400c48738336840b000501d00788232829 else 0xb004404c4873a336840b004501d487aa2b683f)) else (if i < 610 then (if i < 609 then 0xb004404c4873a337840b004501d087ea3b283f else 0xb004680c4873833eac0b000f73d0479c63aa69) else (if i < 611 then 0xb06742454837aa21842b024101508702230828 else 0xb06742454877ab37842b1a510154874233683c))))) else (if i < 628 then (if i < 620 then (if i < 616 then (if i < 614 then (if i < 613 then 0xb067424d4837aa35842b0241015487222b483e else 0xb067424d4837aa35842b024501d087aa2b682b) else (if i < 615 then 0xb067424d4877ab23842b024101d087e23b283f else 0xb067424d4877ab37842b024501d0878a232829)) else (if i < 618 then (if i < 617 then 0xb104400c48738336840b181501d407e83b683f else 0xb16742454067a937842b1a150114074813483c) else (if i < 619 then 0xb16742454837aa21842b1a51015487623b483e else 0xb16742454837aa35842b1a550154870a234828))) else (if i < 624 then (if i < 622 then (if i < 621 then 0xb16742454877ab23842b1a510154874233083c else 0xb16742454877ab23842b1a5501d087ca332829) else (if i < 623 then 0xb167424d0817aa218429004400c080aa080017 else 0xb167424d0847a923842b004400d086ea18081f)) else (if i < 626 then (if i < 625 then 0xb167424d0857ab23842b004400d086aa28280b else 0xb167424d0857ab23842b004400d086ea38281f) else (if i < 627 then 0xb167424d0857ab37842b185400d486ea38681f else 0xb167424d4827a8218429004400c480aa080017)))) else (if i < 636 then (if i < 632 then (if i < 630 then (if i < 629 then 0xb167424d4837aa21842b024501d087aa2b082b else 0xb167424d4837aa3584200041010481220b4036) else (if i < 631 then 0xb167424d4837aa358429004501c081aa0b0023 else 0xb167424d4837aa358429004501c481aa0b4037)) else (if i < 634 then (if i < 633 then 0xb167424d4867a92384221a500014866218081e else 0xb167424d4867a923842b004400d086aa08080b) else (if i < 635 then 0xb167424d4867a923842b1a1400d406c810081d else 0xb167424d4867a923842b1a5400d486ea18081f))) else (if i < 640 then (if i < 638 then (if i < 637 then 0xb167424d4867a937842b1a5400d486ea18681f else 0xb167424d4877ab23842b1a5400d486ea38281f) else (if i < 639 then 0xb167424d4877ab3784221a110114074013083c else 0xb167424d4877ab3784221a51011487621b483e)) else (if i < 642 then (if i < 641 then 0xb167424d4877ab3784221a5101d487e23b683f else 0xb167424d4877ab3784221a55019487ea1b683f) else (if i < 643 then 0xb167424d4877ab378429185501c481ea1b6037 else (if i < 644 then 0xb167424d4877ab37842b000501d00788232829 else 0xb167424d4877ab37842b004501d087aa2b282b)))))))) else (if i < 709 then (if i < 677 then (if i < 661 then (if i < 653 then (if i < 649 then (if i < 647 then (if i < 646 then 0xb167424d4877ab37842b004501d087ea3b283f else 0xb167424d4877ab37842b004501d487aa2b683f) else (if i < 648 then 0xb167424d4877ab37842b004501d487ea3b683f else 0xb167424d4877ab37842b185501d487ea3b683f)) else (if i < 651 then (if i < 650 then 0xb167424d4877ab37842b1a1501d407c833283d else 0xb167424d4877ab37842b1a1501d407e83b683f) else (if i < 652 then 0xb167424d4877ab37842b1a5501d487ea1b483f else 0xb167424d4877ab37842b1a5501d487ea3b283f))) else (if i < 657 then (if i < 655 then (if i < 654 then 0xb167424d4877ab37842b1a5501d487ea3b683f else 0xb167424d4877ab37842b1a5501d487ea7b683f) else (if i < 656 then 0xb167424d4877ab37842b1a5501f48fea7b683f else 0xb167424d4877ab37842b3a5589f487ea3b683f)) else (if i < 659 then (if i < 658 then 0xb167424d4877ab37842bba5501d6b7ea3f683f else 0xb16742cd4a77ab37c42b1a5509d6a7ea3b683f) else (if i < 660 then 0xb16742cd4a77ab37c42b9a5501d6a7ea3b683f else 0xb16742cd4a77af37c42b1a5501d6a7ea3b683f)))) else (if i < 669 then (if i < 665 then (if i < 663 then (if i < 662 then 0xb16742cd4a77af37c42b1a5509d487ea7b683f else 0xb16742cd4a77af37c42b1a5509d6a7ea7b683f) else (if i < 664 then 0xb16742cd4a77af3fc42b1b5d0fdcc7fafb7c3f else 0xb1676a4d4877ab37842b1a5501d487ea7b683f)) else (if i < 667 then (if i < 666 then 0xb1676a4d4877ab3fac2b1a5f73d4c7fe7bea7f else 0xb1676acd4a77ab37c42b1a5589d487ea3b683f) else (if i < 668 then 0xb1676acd4a77ab3fec2b1f57dddc87eebbecff else 0xb177c2cd4a77af37c42b1bdd07dfe7fabb7c3f))) else (if i < 673 then (if i < 671 then (if i < 670 then 0xb177c65d4877ab37bc2b1a5501d487ea3b683f else 0xb177c6dd4a77ab37fc2b9f5505dea7eabb6cbf) else (if i < 672 then 0xb1e742cfce77bf77c52b1a5501d487ea3b683f else 0xb1e742cfce77bf77c52b9a5589f6b7ea3f683f)) else (if i < 675 then (if i < 674 then 0xb1e742cfce77bf77c52bbf758dfeb7ebbf7cbf else 0xb1e742cfce77bf77ed2b1f7d27dcc7fbbb7ebf) else (if i < 676 then 0xb1e76acf8e57bf63c52b004488f2a6ea78281f else 0xb1e76acf8e57bf6bed2b056efef8c6fff8bedf))))) else (if i < 693 then (if i < 685 then (if i < 681 then (if i < 679 then (if i < 678 then 0xb1e76acfce37be7ded29056fffecc1bfcbd6f7 else 0xb1e76acfce67bd6bed2b1f7efefcc6ffd89edf) else (if i < 680 then 0xb1e76acfce77bf77c52b1a5589f487ea7b683f else 0xb1e76acfce77bf77c52b1a5589f6a7ea7b683f)) else (if i < 683 then (if i < 682 then 0xb1e76acfce77bf7fed2b056ffff8c7bfebbeeb else 0xb1e76acfce77bf7fed2b1f7ffffcc7fffbfeff) else (if i < 684 then 0xb1f7eacf8e47bd6bed2b05eefefbe6ffd89edf else 0xb1f7eedfce27bc69fd29056efee8c0bfc896c3))) else (if i < 689 then (if i < 687 then (if i < 686 then 0xb1f7eedfce27bc69fd29856efeeee0bfc896d7 else 0xb614c10c185383aa860b008c02d14698602809) else (if i < 688 then 0xb614c10c587383be860b008d03d14798632829 else 0xb614c1cc1a53a7abc60b21cc0edbe6faf83c1f)) else (if i < 691 then (if i < 690 then 0xb614c1cc5a73a7bfc60b21cd0fdbe7fafb3c3f else 0xb614c514583382a8be0f408b73514714238b68) else (if i < 692 then 0xb614e90c185383aa860b008c02d14698602809 else 0xb614e90c185383aaae0b008e72d1469c60aa49)))) else (if i < 701 then (if i < 697 then (if i < 695 then (if i < 694 then 0xb614e9cc1a53a7abc60b21cc0edbe6faf83c1f else 0xb614e9cc1a53a7abee0b21ce7edbe6fef8be5f) else (if i < 696 then 0xb677c7555837aaa9be2f67eb7759c717a39fe8 else 0xb677c7dd5a77afabfe2f67eb7fdbe7f7fbbfff)) else (if i < 699 then (if i < 698 then 0xb767434d5877abbf862b3a5509d487ea7b683f else 0xb777c34d1817aaa98629004400c080aa080003) else (if i < 700 then 0xb777c34d1857abab862b00cc02d1c6ba68280b else 0xb777c34d5877abb7862b3ad501d7a7ea3b683f))) else (if i < 705 then (if i < 703 then (if i < 702 then 0xb777c34d5877abbf862b1a5501d487ea3b683f else 0xb777c34d5877abbf862b1add03d5c7fa7b683f) else (if i < 704 then 0xb777c3cd1a17aaa9c62921440ccaa0aa880417 else 0xb777c3cd1a57afabc62b21cc0edbe6faf83c1f)) else (if i < 707 then (if i < 706 then 0xb777c3cd1a57afbfc62b39dc0edfe6faf87c1f else 0xb777c3cd5a77abbfc62b3b550ddea7eabb6c3f) else (if i < 708 then 0xb777c3cd5a77afabc62b3bdc0edfe6faf83c1f else 0xb777c3cd5a77afbfc62b3bdd0fdfe7fafb7c3f)))))) else (if i < 741 then (if i < 725 then (if i < 717 then (if i < 713 then (if i < 711 then (if i < 710 then 0xb777c75d5877abb7962f7ad501d587ea3b693f else 0xb777c75d5877abbfbe2f7fff77ddc7ffbbffff) else (if i < 712 then 0xb7f7c3cf9e57bfebc72b21cc0edbe6faf83c1f else 0xb7f7c3cf9e57bfebef2b25ec2edbe6fbf83e9f)) else (if i < 715 then (if i < 714 then 0xb7f7c7d7de37bee9ff2ffffbff7ff777bfdffe else 0xb7f7ebcf9e17bee9c729004488e080aa480003) else (if i < 716 then 0xb7f7ebcf9e17bee9c72921448ceaa0aac80417 else 0xb7f7ebcf9e17bee9ef29056efee8c0bfc896c3))) else (if i < 721 then (if i < 719 then (if i < 718 then 0xb7f7ebcf9e17bee9ef29256efeeae0bfc896d7 else 0xb7f7ebcf9e57bfebc72b00cc8af1c6ba68280b) else (if i < 720 then 0xb7f7ebcf9e57bfebc72b21cc8efbe6faf83c1f else 0xb7f7ebcf9e57bfebef2b05eefef9c6bfe8becb)) else (if i < 723 then (if i < 722 then 0xb7f7ebcf9e57bfebef2b25eefefbe6fff8bedf else 0xb7f7ebcfde77bfffef2b3fffffffe7fffbfeff) else (if i < 724 then 0xb7f7efdfde37bee9ff2f67effff9c7bfeb9feb else 0xb81cc43c497b8336bccb008d23d14798232a29)))) else (if i < 733 then (if i < 729 then (if i < 727 then (if i < 726 then 0xb81cec3c496b812abccb008e72d1469c408a49 else 0xb96f426d497fab3784eb1a5501d487ea3b683f) else (if i < 728 then 0xb96f426d497fab3784eb1ad501d59fea3f683f else 0xb97fc67d497fab3794eb9ad501d7b7ea3f683f)) else (if i < 731 then (if i < 730 then 0xb97fc67d497fab37bceb1add23d5c7fa3b6a3f else 0xb9ef426fcd7fbf7785eb1a5501f49fea7f683f) else (if i < 732 then 0xb9ef426fcd7fbf7785eb1afd23f5dffb7f7a3f else 0xb9ef42efcf7fbf77c5eb9a5501d6b7ea3f683f))) else (if i < 737 then (if i < 735 then (if i < 734 then 0xb9ef42efcf7fbf77c5eb9a5509d6b7ea7f683f else 0xb9ef6aefcf6fbd63c5eb9a5488f6b6ea5c081f) else (if i < 736 then 0xb9ef6aefcf7fbf77c5eb9a5589f6b7ea7f683f else 0xb9ffc6ffcf6fbd63fdeb9ffc26dff6fb9c1e9f)) else (if i < 739 then (if i < 738 then 0xb9ffc6ffcf7fbf77fde29ff9271ff7739f5ebe else 0xb9ffc6ffcf7fbf77fdeb9fbd27df77d9b73ebd) else (if i < 740 then 0xb9ffc6ffcf7fbf77fdeb9ffd27dff7fbbf7ebf else 0xb9ffeeffcf6fbd63fdeb9ffcaefff6fbdc1e9f))))) else (if i < 757 then (if i < 749 then (if i < 745 then (if i < 743 then (if i < 742 then 0xb9ffeeffcf6fbd6bfde29ffafe1ff6779c9ede else 0xb9ffeeffcf6fbd6bfdeb05eefef9c6bfc89ecb) else (if i < 744 then 0xb9ffeeffcf6fbd6bfdeb9fbe76df76ddd49edd else 0xb9ffeeffcf6fbd6bfdeb9ffefefff6ffdc9edf)) else (if i < 747 then (if i < 746 then 0xb9ffeeffcf7fbf7ffdeb9ffffffff7fffffeff else 0xbfffc777dd7fbfebbfef7fff77f9dfdff7bfe9) else (if i < 748 then 0xbfffc7f7df7fbfebffeffffb775ff757b79ffc else 0xbfffc7ffdf7fbfebffebbffc2edff6fbfc3e9f))) else (if i < 753 then (if i < 751 then (if i < 750 then 0xbfffc7ffdf7fbfffffebbffd2fdff7fbff7ebf else 0xbfffefffdf7fbfebffebbffcaefff6fbfc3e9f) else (if i < 752 then 0xbfffefffdf7fbfebffebbffefefff6fffcbedf else 0xc00438002082c034041d4007d120090c03c160)) else (if i < 755 then (if i < 754 then 0xc00438c82a82e034441080408806a022084016 else 0xc00438c82a82e03c6c108542dc0ea02688c4d6) else (if i < 756 then 0xc0043c1060a2c0343c14c403d104010403c1e0 else 0xc60439083892c2bc06146043d90081260bc162)))) else (if i < 765 then (if i < 761 then (if i < 759 then (if i < 758 then 0xc60439083892c2bc061d400751c0098c63a161 else 0xc60439083892c2bc061d6047d9e089ae6be163) else (if i < 760 then 0xc7e73bcbbe96fefd473dff77ddeeb9effff5f7 else 0xc98c38eaafcaf57645d0985488a6b8ea5c6017)) else (if i < 763 then (if i < 762 then 0xc98c38eaafcaf57e6dd09d56dcaeb8eedce4d7 else 0xce9cbdbabf9ad6fc7fdde5efffebf9bfeff7e3) else (if i < 764 then 0xcf8c39aabfdad7fe47ddf857d9e6b9ee7fe177 else 0xd1677acd2a87e835c439804488c6a0aa084017))) else (if i < 769 then (if i < 767 then (if i < 766 then 0xd1e77acfae87fc7ded39056efee8c0bfc896c3 else 0xd1e77acfae87fc7ded39056efee8c8bfc8f6c3) else (if i < 768 then 0xd1e77acfae87fc7ded39856efeeee0bfc8d6d7 else 0xd7e77bcfbe87fce9ef3d656efee8c8bfc897c3)) else (if i < 771 then (if i < 770 then 0xd7e77bcfbe97fefdef3d656fffe8c9bfebf7e3 else 0xd80c782c29cbc13684d9000400c00888402001) else (if i < 772 then 0xd80c782c29cbc13eacd9000e72c0489c40a241 else (if i < 773 then 0xd80c7c3461aac0343cdd40077100090c038360 else 0xd96f7a6d29cfe93784f9004400c088aa482003))))))))) else (if i < 903 then (if i < 838 then (if i < 806 then (if i < 790 then (if i < 782 then (if i < 778 then (if i < 776 then (if i < 775 then 0xd98c78aeafcbd576c5d9981488e638e85c6017 else 0xd98c78aeafcbd57eedd9981efae678fc5ce257) else (if i < 777 then 0xd9ef7aefafcffd77c5f098508806b0621c4016 else 0xd9ef7aefafcffd77c5f0985488a6b8ea5c6017)) else (if i < 780 then (if i < 779 then 0xd9ef7aefafcffd77c5f9000400c00888402001 else 0xd9ef7aefafcffd77c5f9004400c088aa482003) else (if i < 781 then 0xd9ef7aefafcffd77c5f9004488e088aa482003 else 0xd9ef7aefafcffd77c5f9981400c638c8542015))) else (if i < 786 then (if i < 784 then (if i < 783 then 0xd9ef7aefafcffd77c5f9981488e638e85c6017 else 0xd9ef7aefafcffd77c5f9985400c6b8ea5c2017) else (if i < 785 then 0xd9ef7aefafcffd77c5f9985488c6b0ea1c4017 else 0xd9ef7aefafcffd77c5f9985488e6b8ea5c6017)) else (if i < 788 then (if i < 787 then 0xd9ef7aefafcffd77c5f99a5488e6b8ea5c6017 else 0xd9ef7aefafcffd7fedf9056efee8c8bfc8b6c3) else (if i < 789 then 0xd9ef7aefafcffd7fedf99d7efeeef8ffdcf6d7 else 0xd9ef7e37e5aed8743dfdde37f124190d07c3e0)))) else (if i < 798 then (if i < 794 then (if i < 792 then (if i < 791 then 0xd9ef7e37e5efdd77bdffdebff3f55fdd77fbe9 else 0xd9ef7ebfe7eedd767dfdde37f9a639ed5fe3f7) else (if i < 793 then 0xd9ef7ef7e7aefc757dfdff77fd2eb96f9fd7f6 else 0xd9ef7effefaffc7dfdfddf7fffecd9bfcfd7e3)) else (if i < 796 then (if i < 795 then 0xdfef7b2fbddfdfff87ff7afffbf1dfff7ffb6b else 0xdfef7befbfdfffffc7f9b85488e6b8ea7c6017) else (if i < 797 then 0xdfef7f3ffdbedafc3ffdfe77f9e499af6fe3e3 else 0xdfffffb7f7aedcfc7ffdffbfff2f791dc7d7e0))) else (if i < 802 then (if i < 800 then (if i < 799 then 0xdfffffffbf8ffce9fffd45eefee9c8bfc897c3 else 0xdfffffffbf8ffce9fffde5eefeebf8bfcc97c3) else (if i < 801 then 0xe00438c86ab2e234441080418906a1220b4036 else 0xe614b9c83a92e2bc4610a1408c0ea022884416)) else (if i < 804 then (if i < 803 then 0xe614b9c83ad3e7bfc612a1c88edfe6f2f87c1f else 0xe614b9c83ad3e7bfc61f61cfdffbeffefbfd7f) else (if i < 805 then 0xe614bd1878b2c2bc3e14400351000104038160 else 0xe614bd1878b2c2bc3e144003510401240bc176))))) else (if i < 822 then (if i < 814 then (if i < 810 then (if i < 808 then (if i < 807 then 0xe614bd1878b2c2bc3e146043d90081260bc162 else 0xe614bd1878b2c2bc3e14c403d104010403c1e0) else (if i < 809 then 0xe614bd1878b2c2bc3e14e0035106210403c174 else 0xe614bd1878f3c3bebe16408b53d1479463a969)) else (if i < 812 then (if i < 811 then 0xe614bd5878b2e2bc3e14400351040104038174 else 0xe614bd5878b2e2bc3e144043510081260b8162) else (if i < 813 then 0xe614bd5878b2e2bc3e144043510081260b8176 else 0xe614bd5878b2e2bc3e144043510481260bc176))) else (if i < 818 then (if i < 816 then (if i < 815 then 0xe614bd5878b2e2bc3e146543550881068385e0 else 0xe614bd5878b2e2bc3e146543dd0881268bc5e2) else (if i < 817 then 0xe614bd987ab2c2bc7e144003590221240b8176 else 0xe614bd987ab2c2bc7e144003d90001240b8162)) else (if i < 820 then (if i < 819 then 0xe614bd987ab2c2bc7e14c00351062104038174 else 0xe614bd987ab2c2bc7e14c003d90621240bc176) else (if i < 821 then 0xe614bd987ab2c2bc7e14e503dd0a21048385e0 else 0xe614bdd87ab2e2bc7e10a5408c0ea022884496)))) else (if i < 830 then (if i < 826 then (if i < 824 then (if i < 823 then 0xe614bdd87ab2e2bc7e144043d90081260b8162 else 0xe614bdd87ab2e2bc7e144103550a2104838574) else (if i < 825 then 0xe614bdd87ab2e2bc7e1441435d0881268b8562 else 0xe614bdd87ab2e2bc7e144503550801048385e0)) else (if i < 828 then (if i < 827 then 0xe614bdd87ab2e2bc7e144543dd0881268b85e2 else 0xe614bdd87ab2e2bc7e144543dd0c81268bc5f6) else (if i < 829 then 0xe614bdd87ab2e2bc7e1461435d0aa1268b8576 else 0xe614bdd87ab2e2bc7e1461435d0ea1268bc576))) else (if i < 834 then (if i < 832 then (if i < 831 then 0xe614bdd87ab2e2bc7e146543dd0aa1268b85f6 else 0xe614bdd87ab2e2bc7e14c043d906a1260bc176) else (if i < 833 then 0xe614bdd87ab2e2bc7e14c503550e21048385f4 else 0xe614bdd87ab2e2bc7e14c503dd0e21248bc5f6)) else (if i < 836 then (if i < 835 then 0xe614bdd87ab2e2bc7e14c543550ea1268bc5f6 else 0xe614bdd87ab2e2bc7e14c543dd0ea1268b85f6) else (if i < 837 then 0xe614bdd87ab2e2bc7e14c543dd0ea1268bc5f6 else 0xe614bdd87ab2e2bc7e14e143dd0ea1268bc576)))))) else (if i < 870 then (if i < 854 then (if i < 846 then (if i < 842 then (if i < 840 then (if i < 839 then 0xe614bdd87ab2e2bc7e14e5435d0ea1268b85f6 else 0xe614bdd87ab2e2bc7e14e543dd0ea1268bc5f6) else (if i < 841 then 0xe614bdd87ab2e2bc7e14e543dd2ea1268bc5f6 else 0xe614bdd87ab2e2bc7e14ff53dd0eb1669fc5f6)) else (if i < 844 then (if i < 843 then 0xe614bdd87ab2e2bc7e1de547ddeea9aeebe5f7 else 0xe614bdd87ab2e6bd7e14e543dd0ea1669bd5f6) else (if i < 845 then 0xe614bdd87ab3e6bdfe14e54bdfcee1b6cbd5f7 else 0xe614bdd87af2e7be7e14e543dd0ea1669bc5f6))) else (if i < 850 then (if i < 848 then (if i < 847 then 0xe614bdd87af2e7be7e14e543dd8ea1e6dbe5f7 else 0xe614bdd87af3e3befe16e5cbdfdfe7b6ebedff) else (if i < 849 then 0xe614bdd87af3e3bffe16e543dddea7e6bbedff else 0xe614bdd87af3e7bffe1661cb5fdbe7f6fbbd7f)) else (if i < 852 then (if i < 851 then 0xe614bdd87af3e7bffe16e5cbdf1fe7769bddfe else 0xe614bdd87af3e7bffe16e5cbdfdfe7f6fbfdff) else (if i < 853 then 0xe677bfd97ab6eabd7e34e763dd0ea1278bd5f6 else 0xe694bddafeb2f6fc7f14e563dd2eb1278fd5f6)))) else (if i < 862 then (if i < 858 then (if i < 856 then (if i < 855 then 0xe714bdd87af2e3be7e14fd53dd0ea1669bc5f6 else 0xe714bdd87af2e3be7e14fd57dd8ea1ee9be5f7) else (if i < 857 then 0xe777bfd97ab6eabd7e34ff53dd0ea1669bc5f6 else 0xe794bddafeb2f6fc7f14e543dd0ea1268bc5f6)) else (if i < 860 then (if i < 859 then 0xe794bddafeb2f6fc7f14e547ddaea1aecbc5f7 else 0xe794bddafeb2f6fc7f14fd53dd2eb1669fc5f6) else (if i < 861 then 0xe7f7bfdbfeb6fafc7f34ff73dd2eb1278fc5f6 else 0xe7f7bfdbfeb6fefd7f34e563dd2ea1278bd5f6))) else (if i < 866 then (if i < 864 then (if i < 863 then 0xe7f7bfdbfeb6fefd7f34ff73dd0eb1679fd5f6 else 0xe7f7bfdbfeb6fefd7f34ff73dd2eb1679fd5f6) else (if i < 865 then 0xe98c38eaeffaf77645d0985589a6b9ea5f6037 else 0xee1cbd3879fac3be16dffad7d9f7bfee7fe97f)) else (if i < 868 then (if i < 867 then 0xee1cbd3879fac3be3ed4400351000104038160 else 0xee1cbd3879fac3be3ed440075180098c43a161) else (if i < 869 then 0xee1cbd3879fac3be3ed6408351110f0423a968 else 0xee1cbd3879fbc3bebed6408f53d14f9c63a969))))) else (if i < 886 then (if i < 878 then (if i < 874 then (if i < 872 then (if i < 871 then 0xee1cbdf87bfae3be7ed4e543dd0ea1268bc5f6 else 0xee1cbdf87bfae3be7ed4e547dd8ea9aecbe5f7) else (if i < 873 then 0xee1cbdf87bfae3be7ed6ffd3dd1fbf66bfedfe else 0xee9cbdfaffbaf6fc7fd4e5ebff2ff937cfd7f6)) else (if i < 876 then (if i < 875 then 0xef9cb9eabfdaf7fe47d0b9548caeb8eadc6417 else 0xef9cbdbafffad7fe7fd4d81351063144178174) else (if i < 877 then 0xef9cbdbafffad7fe7fd4d817d9a639ec5fe177 else 0xef9cbdfafffaf7fe7fd4fd53dd0eb1669fc5f6))) else (if i < 882 then (if i < 880 then (if i < 879 then 0xef9cbdfafffaf7fe7fd4fd57ddaeb9eedfe5f7 else 0xef9cbdfafffbf7ffffd6fddfdffffffefffdff) else (if i < 881 then 0xf1677a4d68f7eb37843b1a5501d487ea3b683f else 0xf1677a4d68f7eb37843b1a5589f48fea7b683f)) else (if i < 884 then (if i < 883 then 0xf1677acd6af7eb37c43b9a5589d6a7ea3b683f else 0xf1677acd6af7ef37c43b9a5589d6a7ea7b683f) else (if i < 885 then 0xf1e77acfeeb7fe75c539804589e6a1aa4b4037 else 0xf1e77acfeef7ff77c53b9a5589f6a7ea7b683f)))) else (if i < 894 then (if i < 890 then (if i < 888 then (if i < 887 then 0xf614fd1c78b3c2bcbe1d400f73c0419c438361 else 0xf614fd1c78f3c3bebe1f400751d0078c23a969) else (if i < 889 then 0xf614fddc7ab3e2bcfe1de54fffcee1becbc7f7 else 0xf614fddc7af3e3befe1fe547dddea7aeabedff)) else (if i < 892 then (if i < 891 then 0xf677ff5d78b7eabdbe3f67effff9cfbfebffeb else 0xf677ffdd7ab7eabdfe3fe7ebff5fe737abdffe) else (if i < 893 then 0xf767534d78f7ebb7863f7a5501d48fea3b693f else 0xf7677b4d78f7ebbf863f7a57d9f48fee7be97f))) else (if i < 898 then (if i < 896 then (if i < 895 then 0xf777d75d78f7ebb7963ffa5501d6a7ea3b693f else 0xf777ff5d78f7ebbfbe3f5a5751d487ee3be97f) else (if i < 897 then 0xf777ffdd7ab7eabdfe34e543dd0ea1268bc5f6 else 0xf777ffdd7ab7eabdfe3de547ddcea1ae8bc5f7)) else (if i < 900 then (if i < 899 then 0xf777ffdd7af7ebbffe36ff53dd1ea7669bcdfe else 0xf777ffdd7af7ebbffe3fff57dddea7eebbedff) else (if i < 901 then 0xf777ffdd7af7efbffe3fffdfdfdfe7fefbfdff else (if i < 902 then 0xf7f7ffdffeb7fefdff34e543dd0ea1268bc5f6 else 0xf7f7ffdffeb7fefdff34e56bff0ee1378bd7f6)))))))) else (if i < 968 then (if i < 935 then (if i < 919 then (if i < 911 then (if i < 907 then (if i < 905 then (if i < 904 then 0xf7f7ffdffeb7fefdff3d456fffe8c1bfcb97e3 else 0xf7f7ffdffeb7fefdff3de547ddeea1aecbc5f7) else (if i < 906 then 0xf7f7ffdffeb7fefdff3de56fffeee1bfcbd7f7 else 0xf7f7ffdffef7ffffff3fe5efffffe7fffbffff)) else (if i < 909 then (if i < 908 then 0xf7f7ffdffef7ffffff3fff7ffffee7fffbffff else 0xf80c782c69fbc33684db000501d00f88632829) else (if i < 910 then 0xf96f526d69ffeb3784fb9a5501d6bfea3f683f else 0xf96f567d69ffeb3794ffda5501d49fea3f693f))) else (if i < 915 then (if i < 913 then (if i < 912 then 0xf96f7a6d69ffeb3784fb1a5501d48fea7b683f else 0xf96f7aed6bffeb37c4fb9a5589d6afea7b683f) else (if i < 914 then 0xf96f7aed6bffef37c4fb1a5509d6afea7b683f else 0xf98c78aeeffbd776c5db981589f63fe87f683f)) else (if i < 917 then (if i < 916 then 0xf9ef7a6fedfffb7785fb9a5581f49fea3f683f else 0xf9ef7aefafdfff77c5f9985488e6b8ea5c6017) else (if i < 918 then 0xf9ef7aefafdfff77c5fb985488f6beea7c681f else 0xf9ef7aefefeffd77c5f9985488e6b8ea5c6017)))) else (if i < 927 then (if i < 923 then (if i < 921 then (if i < 920 then 0xf9ef7aefefeffd77c5fb9a5488f6beea5c681f else 0xf9ef7aefefffff77c5f29a518916b7621f483e) else (if i < 922 then 0xf9ef7aefefffff77c5f29a5589b6bfea5f683f else 0xf9ef7aefefffff77c5f9985589e6b9ea5f6037)) else (if i < 925 then (if i < 924 then 0xf9ef7aefefffff77c5fb004589f08faa6b282b else 0xf9ef7aefefffff77c5fb1a5589f48fea7b683f) else (if i < 926 then 0xf9ef7aefefffff77c5fb985589f6bfea7f683f else 0xf9ef7aefefffff77c5fb9a1501d63fc877283d))) else (if i < 931 then (if i < 929 then (if i < 928 then 0xf9ef7aefefffff77c5fb9a1589f63fe87f683f else 0xf9ef7aefefffff77c5fb9a5501d6bfea7f683f) else (if i < 930 then 0xf9ef7aefefffff77c5fb9a5589d6b7ea3f683f else 0xf9ef7aefefffff77c5fb9a5589f6bfea7f683f)) else (if i < 933 then (if i < 932 then 0xf9ef7aefefffff7fedfb9f7ffffefffffffeff else 0xf9ef7e7fedfffb77bdffde77f1f49fef3febff) else (if i < 934 then 0xf9fffef7e7effd77fdffdfbff73f7f5d97dffc else 0xf9fffeffefeffd77fdfb9ffcaefffefbdc7e9f))))) else (if i < 951 then (if i < 943 then (if i < 939 then (if i < 937 then (if i < 936 then 0xf9fffeffefeffd7ffdfb9ffefefffeffdcfedf else 0xf9fffeffefffff77fdfb9ffdaffffffbff7ebf) else (if i < 938 then 0xfe1cf92c39dbc3be86db008c02d14e98602809 else 0xfe1cf9ec3bdbe7bfc6db21cc0edbeefaf83c1f)) else (if i < 941 then (if i < 940 then 0xfe1cfd3c79fbc3bebed4400351000104038160 else 0xfe1cfd3c79fbc3bebed6408b73114714038b68) else (if i < 942 then 0xfe1cfd3c79fbc3bebed6408b73d1479463ab69 else 0xfe1cfd3c79fbc3bebed6408f73914f9c43ab69))) else (if i < 947 then (if i < 945 then (if i < 944 then 0xfe1cfd3c79fbc3bebedb008c22d14e98602a09 else 0xfe1cfd3c79fbc3bebedd400751c0098c43a161) else (if i < 946 then 0xfe1cfd3c79fbc3bebedd400f73c0499c43a361 else 0xfe1cfd3c79fbc3bebedf400751d00f8c63a969)) else (if i < 949 then (if i < 948 then 0xfe1cfd3c79fbc3bebedf408f73d1479c23ab69 else 0xfe1cfd3c79fbc3bebedf408f73d1479c438b69) else (if i < 950 then 0xfe1cfd3c79fbc3bebedf408f73d14f9c63ab69 else 0xfe1cfd3c79fbc3bebedf408f73f14f9c63ab69)))) else (if i < 959 then (if i < 955 then (if i < 953 then (if i < 952 then 0xfe1cfd3c79fbc3bebedf60cffbf1cfbe6beb6b else 0xfe1cfd3c79fbc3bebedffa9f73d77fdc77eb7d) else (if i < 954 then 0xfe1cfd7c79fbe3bebedf40cf73d5cfbe6beb7f else 0xfe1cfd7c79fbe3bfbedf40cf73d1cffe7bab7f)) else (if i < 957 then (if i < 956 then 0xfe1cfdbc7bfbc3befedfc08ffbd76fbc6beb7f else 0xfe1cfdbc7bfbc7befedf408f7bd36ffc7bab7f) else (if i < 958 then 0xfe1cfdfc7bfbe3befed6e5cbff1fe7368bcffe else 0xfe1cfdfc7bfbe3befedf45cfffd9cfbeebafeb))) else (if i < 963 then (if i < 961 then (if i < 960 then 0xfe1cfdfc7bfbe3befedf61cf7fdbefbeebaf7f else 0xfe1cfdfc7bfbe3befedfc58f77df6f9ce3affd) else (if i < 962 then 0xfe1cfdfc7bfbe3befedfe5cfffdfefbeebefff else 0xfe1cfdfc7bfbe7bffedf418f77db6fdcf3bf7d)) else (if i < 965 then (if i < 964 then 0xfe1cfdfc7bfbe7bffedf41cf7fd9cfbeebbf6b else 0xfe1cfdfc7bfbe7bffedf61cf7fdbeffefbbf7f) else (if i < 966 then 0xfe1cfdfc7bfbe7bffedfe5cfffdfeffefbffff else (if i < 967 then 0xfe7fd77579ffebbfbefffffb775fff57b7fffc else 0xfe7fff3d79ffcbbfbeff42af73d14f9d63bb69))))))) else (if i < 1000 then (if i < 984 then (if i < 976 then (if i < 972 then (if i < 970 then (if i < 969 then 0xfe7fff7d79ffebbfbeff67ef77d9cf9fe3bfe9 else 0xfe9cfdbefffbd7feffdfe5affffb7f9de7bfe9) else (if i < 971 then 0xfefffff7ffbffee9ffffe7ebff7bff17e79fe8 else 0xff1cfd3c79fbc3bebedf589f73d54ffc7beb7f)) else (if i < 974 then (if i < 973 then 0xff7fd77d79ffebb796ff5ad501d58fea3b693f else 0xff7fd77d79ffebb796fffad501d7bfea3f693f) else (if i < 975 then 0xff7fff7d79ffebbfbeff408f73d14f9c63ab69 else 0xff7fff7d79ffebbfbeff40cf73d1cfbe6bab6b))) else (if i < 980 then (if i < 978 then (if i < 977 then 0xff7fff7d79ffebbfbeff5a9f73d54fdc73ab7d else 0xff7fff7d79ffebbfbeff5adf73d5cffe7beb7f) else (if i < 979 then 0xff7ffffd7bffebbffeffffdfffdfeffefbefff else 0xff7ffffd7bffefbffeff7bdf7fdfeffefbff7f)) else (if i < 982 then (if i < 981 then 0xff9cfdbefffbd7feffdf408f73d14f9c63ab69 else 0xff9cfdbefffbd7feffdf408ffbf14fbc6bab6b) else (if i < 983 then 0xff9cfdbefffbd7feffdfd89f73d77fdc77ab7d else 0xff9cfdbefffbd7feffdfd89ffbf77ffc7feb7f)))) else (if i < 992 then (if i < 988 then (if i < 986 then (if i < 985 then 0xff9cfdfefffbf7feffdffddffffffffeffefff else 0xff9cfdfefffbf7ffffdff9dffffffffeffff7f) else (if i < 987 then 0xffef7befffffffffc7fbba5589f6bfea7f683f else 0xfffffbefbfdfffffc7f9004488e088aa482003)) else (if i < 990 then (if i < 989 then 0xfffffbefbfdfffffc7f9985488e6b8ea5c6017 else 0xfffffbefbfdfffffc7f9b9548ceeb8eadc6417) else (if i < 991 then 0xfffffbefbfdfffffc7fb01cc8ef9cebae83c0b else 0xfffffbefbfdfffffc7fb21cc8efbeefaf83c1f))) else (if i < 996 then (if i < 994 then (if i < 993 then 0xfffffbefbfdfffffc7fb98dc8af7fefa7c681f else 0xfffffbefbfdfffffc7fbb9dc8efffefafc7c1f) else (if i < 995 then 0xfffffbefbfdfffffeff9056efee8c8bfc8b6c3 else 0xfffffbefbfdfffffeffbbdfefefffefffcfedf)) else (if i < 998 then (if i < 997 then 0xfffffbefffffffffc7fb9a5589f6bfea7f683f else 0xfffffbefffffffffc7fbbbdd8ffffffaff7c3f) else (if i < 999 then 0xffffff37f5fedbf63ffffeb7f1373f4d37ebfc else 0xffffff3ffdffdbfebfffdebff3f55f9d67ebe9))))) else (if i < 1016 then (if i < 1008 then (if i < 1004 then (if i < 1002 then (if i < 1001 then 0xffffff3ffdffdfffbfff40af73f14f9d63bb69 else 0xffffff3ffdffdfffbfff5abf73f15fdd77bb69) else (if i < 1003 then 0xffffff77fdbffafdbffffffff77ddf1fa7dfe8 else 0xffffffffffbefafc7ffdff77fd2eb92f8fc7f6)) else (if i < 1006 then (if i < 1005 then 0xfffffffffffffff7d7fffad589f7bfea7f693f else 0xfffffffffffffffffff4fd53dd0eb1669fc5f6) else (if i < 1007 then 0xfffffffffffffffffff6dfbb771f7755979ffc else 0xfffffffffffffffffff6fffbff1ff7779fdffe))) else (if i < 1012 then (if i < 1010 then (if i < 1009 then 0xfffffffffffffffffff6fffbffdff7f7ffffff else 0xfffffffffffffffffff6ffffffbfffffdfffff) else (if i < 1011 then 0xfffffffffffffffffffbbffcaefffefbfc7e9f else 0xfffffffffffffffffffdfd57ddeeb9eedfe5f7)) else (if i < 1014 then (if i < 1013 then 0xfffffffffffffffffffdfd7fffeef9ffdff7f7 else 0xffffffffffffffffffff408f73d14f9c63ab69) else (if i < 1015 then 0xffffffffffffffffffff40cffbf1cfbe6bab6b else 0xffffffffffffffffffff45af77d94f9de3bfe9)))) else (if i < 1024 then (if i < 1020 then (if i < 1018 then (if i < 1017 then 0xffffffffffffffffffff45effff9cfbfebbfeb else 0xffffffffffffffffffff5ffffffdcffffbffff) else (if i < 1019 then 0xffffffffffffffffffff65effffbeffffbbfff else 0xffffffffffffffffffffd8dffbf7fffe7feb7f)) else (if i < 1022 then (if i < 1021 then 0xffffffffffffffffffffdadffbf7fffe7feb7f else 0xffffffffffffffffffffddffffffffffffffff) else (if i < 1023 then 0xffffffffffffffffffffdfbf77df7fddf7bffd else 0xffffffffffffffffffffdfbfffff7ffdffffff))) else (if i < 1028 then (if i < 1026 then (if i < 1025 then 0xffffffffffffffffffffdfff77dfffffffffff else 0xffffffffffffffffffffdfffffffffffffbfff) else (if i < 1027 then 0xffffffffffffffffffffe5efffffefbfebffff else 0xffffffffffffffffffffff57ddfebfeeffedff)) else (if i < 1030 then (if i < 1029 then 0xffffffffffffffffffffffff7fdfffffffbfff else 0xffffffffffffffffffffffffffdff7ffbfffff) else (if i < 1031 then 0xffffffffffffffffffffffffffdfffffffffff else (if i < 1032 then 0xfffffffffffffffffffffffffffff7ffdfdfff else 0xffffffffffffffffffffffffffffffffffffff)))))))))))

def stateWordE (i : Nat) : Nat :=
  let t := i / 16
  let w : Nat := (if t < 111 then (if t < 55 then (if t < 27 then (if t < 13 then (if t < 6 then (if t < 3 then (if t < 1 then 0x648c30960c400000000000648c44958c400000000000648c309a0ba00000000000648c44960ba00000000000648c309a09200000000000648c449609200000000000648c309a07200000000000648c449607200000000000648c309a06b00000000000648c449606b0000000000075ed1d1f0500000000000076acd51f05000000000000000c918615500000000000000c918895200000000000000f6d9213400000000000000f719212c else (if t < 2 then 0x6488b8dc13400000000000648ae8bd13400000000000648b28b793400000000000648c30af13400000000000648c44a9934000000000007c2c918892c00000000000648c456012c00000000000648c44eb12c00000000000648828e212c00000000000648ae8c412c00000000000648c44af12c00000000000648c44aa12c00000000000648c309a0c400000000000648c2c9a0c400000000000648c289a0c400000000000648c44960c4 else 0x648828c4152000000000007b6ed5a3934000000000007c8f8992134000000000007f0f7192134000000000007bcc9188934000000000007c2c9186134000000000007bec918613400000000000648c316793400000000000648c316013400000000000648c30eb134000000000006c48b8eb134000000000006c4878eb13400000000000648c30e613400000000000648828e193400000000000648c30de134000000000006488c0dc134)) else (if t < 4 then 0x32445c5bc9a072000000003b568ec44960720000000032441462096072000000003a2648c4c9a06b000000003f8648c449a06b000000003244145e89a06b0000000032445c5bc9a06b000000003244146209606b000000003f276ad1d1f050000000003b568ec44ad0490000000032462248c620490000000032460a4d06202600000000000744c9189955000000000007f0c918895500000000000648828bd155000000000006488b8b7955 else (if t < 5 then 0x3f8648c449a0ba000000003b568ec309a0ba000000003244145e89a0ba000000003b568ec44960ba00000000324414620960ba000000003a2648c4c9a092000000003f8648c449a092000000003b568ec309a092000000003244145e89a0920000000032445c5bc9a092000000003b568ec44960920000000032441462096092000000003a2648c4c9a072000000003f8648c449a072000000003b568ec309a072000000003244145e89a072 else 0x3f8648c44960c4000000003b5648c44960c400000000347648c44960c400000000000648c44960c4000000003b568ec30960c400000000324622a34960c4000000003246228f8960c400000000324622828960c400000000324622620960c40000000032445c620960c400000000324424620960c400000000324414620960c4000000003244145e8960c4000000003246224d0960c4000000003b568ec44958c40000000032445c620958c4))) else (if t < 9 then (if t < 7 then 0x3246048b89a0c4000000003246188289a0c4000000003246186209a0c40000000036245c6209a0c40000000036243c6209a0c4000000003246185e89a0c40000000032445c5e89a0c4000000003244225e89a0c4000000003244145e89a0c4000000003244145e49a0c4000000003246185bc9a0c40000000032445c5bc9a0c40000000032443c5bc9a0c4000000003a2648c50960c4000000003b568ec44960c4000000003b5674c44960c4 else (if t < 8 then 0x3b5674c309a0c4000000003f8648c309a0c4000000003b5648c309a0c4000000003a2648c309a0c400000000347648c309a0c400000000000648c309a0c400000000324626c309a0c400000000324622c309a0c4000000003b568ec2c9a0c4000000003b568ec289a0c400000000324622b989a0c400000000324618a349a0c4000000003ab6228f89a0c4000000003626228f89a0c4000000003246188f89a0c4000000003246188b89a0c4 else 0x324580828c412c00000000324414758c412c000000003b568ec44af12c00000000324414620af12c000000003b568ec44aa12c00000000324414620aa12c000000003b568ec449a11d0000000039b648c509a0c4000000003a2648c4c9a0c40000000039c648c4c9a0c4000000003f568ec449a0c4000000003f8648c449a0c4000000003f7648c449a0c4000000003f6648c449a0c400000000324626c449a0c4000000003b568ec309a0c4)) else (if t < 11 then (if t < 10 then 0x32459e8b8b79340000000032445c758b79340000000032445c6f0b7934000000003a2648c4caf134000000003f8648c44af134000000003b568ec30af134000000003244145e8af1340000000032445c5bcaf134000000003b568ec44a993400000000324414620a9934000000003246228f8a01340000000032445c620a0134000000003e176ad1d8892c000000003b568ec456012c000000003b568ec44eb12c0000000032451a8f8e212c else 0x3b568e8b8dd134000000003246228f8dc934000000003e46488f8dc134000000003a26488f8dc134000000003b568e8b8dc134000000003b568e8c0ca934000000003b568e8b8ca934000000003b568eb28c4134000000003b5648b28c4134000000003f8648ae8c4134000000003b568e91cc41340000000032441472cc41340000000032445c6e4c413400000000324580828bd13400000000324414758bd13400000000324414730bd134) else (if t < 12 then 0x3b568ec30e6134000000003b568e8b8e4934000000003b568e8b8e3934000000003b56488b8e3934000000003b568e878e3934000000003e2648a34e213400000000324626a34e21340000000036251a8f8e2134000000003b568e8c0e2134000000003b56488c0e2134000000003b568e8b8e2134000000003b56488b8e2134000000003f8648828e21340000000032451a8f8e1934000000003a2648c4cde134000000003b568ec30de134 else 0x3dc76ac911f134000000003b568ec6d1f134000000003af68ec451f134000000003b566ac451f134000000003a9648c451f134000000003dd76ad1d17134000000003b56d4d1d17134000000003b568e8b8ec934000000003a2648c4ceb134000000003f8648c44eb134000000003b568ec30eb134000000003a26c48f8eb134000000003625b88f8eb134000000003b56da8b8eb1340000000036368e8b8eb134000000003b56da878eb134)))) else (if t < 20 then (if t < 16 then (if t < 14 then 0x3b568e8b8c4155000000003b56488b8c4155000000003f8648828c41550000000032451a8f8bd155000000003a26488f8b79550000000032451a8f8c4152000000003b568ec451f150000000003de76ad1d88934000000003f87c2c9188934000000003e176ad1d86134000000003df76ad1d86134000000003b568ec3167934000000003b568ec4567134000000003f8648c4560134000000003b568ec3160134000000003dc76ad1d1f134 else (if t < 15 then 0x1dab476224d062048000001b128d47c7589a03f000001dab4745c7589a03f000001dab4743c7589a03f0000019228d47c6e49a03f000001dab476228f89a032000001dab4745c6209a032000001dab476224d06202c000001dab4741471c9a026000001dab4760a4d0620260000019220a2de4d062026000000003ee76aa351f1d8000000003b568ec451f155000000003b5648c451f15500000000324626a34c41550000000036251a8f8c4155 else 0x1dab476224d06204b000001dab476225789a04a000001dab476224d06204a000001dab47414620ad049000001f0bb568ec449a049000001dab47622b009a049000001dab476227589a049000001dab476225789a049000001dab476224d08f049000001dab476224d062049000001dab246224d062049000001dab4762248c620490000019220a31048c62049000001dab476224d049049000001dab476224d039049000001dab4759e6209a048)) else (if t < 18 then (if t < 17 then 0x1dab4741462096072000001b128d47c6209a06d000001dab476228f89a06b000001dab246228f89a06b0000019231351a6209a06b000001dab4745c6209a06b000001dab2445c6209a06b000001fc3244146209a06b0000019228d47c5e89a06b000001d132447c5bc9a06b0000019228d47c6209606b000001dab4745c6209a069000001dab476228f89a067000001dab476228f8af050000001f0bb568e8f89a050000001daba668e8f862050 else 0x1fc3b568ec449a072000001dab47622b409a072000001dab476228f89a072000001dab246228f89a072000001dab476228b89a0720000019231351a6209a072000001b128d47c6209a072000001dab4745c6209a072000001dab2445c6209a072000001dab4743c6209a072000001fc3244146209a0720000019228d47c5e89a072000001dab474145e89a072000001d132447c5bc9a072000001dab4745c5bc9a0720000019228d47c62096072) else (if t < 19 then 0x1fc3244146209a0920000019228d47c5e89a092000001dab474145e89a092000001d132447c5bc9a092000001dab4745c5bc9a0920000019228d47c62096092000001dab4741462096092000001dab476228f89a08b000001dab4745c6209a08b000001dab476228f89a085000001dab476228f89a082000001dab4745c6209a082000001dab476228f89a081000001dab476228f89a079000001dab4745c6209a079000001daba268ec4c9a072 else 0x1dab476228f89a0a1000001dab4745c6209a0a1000001dab4745c6209a09f000001dab476228f89a09c000001daba268ec4c9a092000001fc3b568ec449a092000001dab9468e8f89a092000001dab476228f89a092000001dab246228f89a092000001dab476228b89a092000001dab4745c71c9a0920000019231351a6209a092000001b128d47c6209a092000001dab4745c6209a092000001dab2445c6209a092000001dab4743c6209a092))) else (if t < 23 then (if t < 21 then 0x1dab474145e89a0ba0000019228d47c620960ba000001dab47414620960ba000001dab476228f89a0b7000001dab4745c6209a0b7000001dab476228f89a0b4000001dab4745c6209a0b4000001dab4745c6209a0b3000001dab476228f89a0b1000001dab476228f89a0ae000001dab4745c6209a0ae000001dab476228f89a0ac000001dab4745c6209a0ac000001dab476228f89a0a7000001dab4745c6209a0a7000001b128d47c6209a0a6 else (if t < 22 then 0x1dab474145e8960c4000001dab476224d0960c40000019220a3104d0960c4000001dab4745c620958c4000001dab476228f8948c40000019228d464620918c40000019231147c4d0918c40000019222e3104d0918c4000001dab476228f89a0bf000001dab4745c6209a0bf000001dab4745c6209a0bd000001fc3b568ec449a0ba000001dab476228f89a0ba000001dab4745c6209a0ba000001fc3244146209a0ba0000019228d47c5e89a0ba else 0x1dab47622620960c40000019231451a620960c4000001d132447c620960c40000019228d47c620960c40000019228447c620960c4000001dab4745c620960c4000001dab47424620960c4000001dab47414620960c4000001dab3a414620960c4000001fc324414620960c4000001dab24414620960c4000001a3b24414620960c400000000324414620960c40000019228d414620960c40000019223e414620960c40000019228d47c5e8960c4)) else (if t < 25 then (if t < 24 then 0x1a3b2445c5bc9a0c40000000032445c5bc9a0c40000019228d45c5bc9a0c40000019223e45c5bc9a0c4000001dab4743c5bc9a0c40000019222e3105bc9a0c4000001dab4745c5b49a0c4000001dab4745c620998c4000001dab4745c620988c4000001dab476228f8980c4000001daba268ec50960c4000001fc3b568ec44960c4000000003b568ec44960c4000001dab47622a34960c4000001dab476228f8960c4000001dab47622828960c4 else 0x19223e4145e89a0c40000019220a3105e89a0c40000019228d47c5e49a0c4000001dab474145e49a0c4000001dab4745c5d89a0c4000001dab4745c5c49a0c4000001dab4745c5c09a0c4000001d13246265bc9a0c4000001dab476185bc9a0c4000001d132447c5bc9a0c40000019231147c5bc9a0c4000001922dc47c5bc9a0c4000001922a747c5bc9a0c4000001dab4745c5bc9a0c4000001dab2445c5bc9a0c4000001d132445c5bc9a0c4) else (if t < 26 then 0x1dab4745a5fc9a0c4000001dab476185e89a0c40000019231351a5e89a0c4000001d132447c5e89a0c4000001ce32447c5e89a0c40000019228d47c5e89a0c40000019228447c5e89a0c4000001dab4745c5e89a0c4000001dab474225e89a0c4000001dab474145e89a0c4000001dab3a4145e89a0c4000001fc3244145e89a0c4000001dab244145e89a0c4000001a3b244145e89a0c4000000003244145e89a0c40000019228d4145e89a0c4 else 0x1dab6d43c6209a0c4000001dab4743c6209a0c4000001dab2443c6209a0c4000001fc3244246209a0c4000001923134226209a0c4000001ea3474146209a0c4000001fc3244146209a0c4000001fbb244146209a0c4000001eab244146209a0c4000001923134146209a0c4000001922e64146209a0c4000001b123e4146209a0c4000001dab4745c6049a0c4000001dab474586049a0c4000001b128d47c5fc9a0c4000001dab4745c5fc9a0c4))))) else (if t < 41 then (if t < 34 then (if t < 30 then (if t < 28 then 0x1dab3a45c6209a0c4000001dab3645c6209a0c4000001dab3345c6209a0c4000001dab2d45c6209a0c4000001fc32445c6209a0c4000001fb32445c6209a0c4000001dab2445c6209a0c4000001c632445c6209a0c4000001dab4745a6209a0c4000001dab474586209a0c4000001dab474566209a0c4000001dab474546209a0c4000001dab474526209a0c4000001dab474506209a0c4000001dab474406209a0c4000001dab4743e6209a0c4 else (if t < 29 then 0x1d136247c6209a0c4000001cdb2447c6209a0c40000019230547c6209a0c4000001b12dc47c6209a0c4000001b128d47c6209a0c4000001dab8545c6209a0c4000001dab6d45c6209a0c4000001dab5f45c6209a0c4000001fab4745c6209a0c4000001dab4745c6209a0c4000001d934745c6209a0c4000001d634745c6209a0c4000001b1b4745c6209a0c4000001dab4045c6209a0c4000001dab3f45c6209a0c4000001dab3c45c6209a0c4 else 0x1dab475f08b89a0c4000001dab476228909a0c4000001dab476228789a0c4000001fc3246228289a0c4000001dab476188289a0c4000001dab4745c71c9a0c4000001dab4745c6c89a0c4000001dab4745c6649a0c4000001dab4745c63c9a0c4000001dab4745c6309a0c4000001d13246266209a0c4000001c7b246266209a0c4000001fc3246226209a0c4000001dab476186209a0c40000019231351a6209a0c40000019228d4966209a0c4)) else (if t < 32 then (if t < 31 then 0x1dab476108f89a0c4000001d13246068f89a0c4000001923116048f89a0c4000001dab476228e49a0c4000001dab476228dc9a0c4000001dab4761c8dc9a0c4000001dab476228d89a0c4000001dab476228cc9a0c4000001dab476128cc9a0c4000001dab476228c49a0c4000001dab476228bc9a0c4000001dab476228b89a0c4000001dab246228b89a0c4000001dab476188b89a0c4000001dab4760c8b89a0c4000001dab476048b89a0c4 else 0x1dab406228f89a0c4000001dab3f6228f89a0c4000001dab3c6228f89a0c4000001dab3a6228f89a0c4000001dab336228f89a0c4000001dab2d6228f89a0c4000001dab2b6228f89a0c4000001fc3246228f89a0c4000001e7b246228f89a0c4000001dab246228f89a0c4000001dab476208f89a0c4000001dab4761e8f89a0c4000001dab4761c8f89a0c4000001dab4761a8f89a0c4000001dab476188f89a0c4000001dab476128f89a0c4) else (if t < 33 then 0x1d1324626a349a0c4000001fc324622a349a0c4000001dab47618a349a0c4000001dab9668e8f89a0c4000001dab9468e8f89a0c4000001d13246268f89a0c4000001dab476248f89a0c4000001f6bb56228f89a0c4000001dab806228f89a0c4000001dab6d6228f89a0c4000001dab5f6228f89a0c4000001e73476228f89a0c4000001dab476228f89a0c4000001d83476228f89a0c4000001d63476228f89a0c4000001b1b476228f89a0c4 else 0x1fc3b5674c449a0c4000000003f8648c449a0c4000001fc3b5648c449a0c4000001dab87648c449a0c4000001fc347648c449a0c4000001dab47626c449a0c4000001fc3b568ec309a0c4000000003b568ec309a0c4000001daba268ec309a0c4000001dab47626c309a0c4000001dab47622c309a0c4000001dab47622c049a0c4000001dab47622b989a0c4000001dab47622b4c9a0c4000001dab47622b409a0c4000001dab47622aa49a0c4))) else (if t < 37 then (if t < 35 then 0x1f73b551a8f8c40d5000001dab476228f89a0d5000001d628d47c6209a0d5000001dab4745c6209a0d5000001f73b551a8f8c40d1000001dab9b68ec509a0c4000001fc3a2648c509a0c4000001daba268ec4c9a0c4000001dab9c68ec4c9a0c4000001daba2648c4c9a0c4000000003a2648c4c9a0c4000001d1347648c4c9a0c4000001fc3b568ec449a0c4000001fbbb568ec449a0c4000001fb3b568ec449a0c4000001dab8768ec449a0c4 else (if t < 36 then 0x1dab476228f89a113000001dab476228f89a0fc000001b128d47c6209a0fc000001dab4745c6209a0fc000001dab4743c6209a0fc0000019228d47c6209a0f3000001dab476228f89a0ef000001dab4745c6209a0ef000001dab476228f89a0e9000001dab4745c6209a0e9000001dab474146209a0e7000001dab476228f89a0e3000001dab4745c6209a0e3000001dab476228f89a0e1000001dab476228f89a0d8000001dab4745c6209a0d8 else 0x1dab47580828c412c0000019228d47c758c412c000001dab47414758c412c0000019228d47c620af12c000001dab47414620af12c0000019228d47c620aa12c000001dab47414620aa12c000001dab4745c620af1280000019228d47c620aa9230000019228d47c7109a123000001dab476228f89a11e000001dab4745c6209a11e000001dab474146209a11d000001dab4745c6209a11b000001dab476228f89a116000001dab4745c6209a116)) else (if t < 39 then (if t < 38 then 0x1dab4745c620ab1340000019228d47c620a9934000001dab47414620a9934000001dab4745c620a7934000001dab476228f8a6134000001dab4745c620a6134000001dab476228f8a5934000001dab476228f8a1934000001dab4745c620a1934000001dab476228f8a0134000001d132447c620a01340000019228d47c620a0134000001dab4745c620a01340000019223e414620a01340000019228d47c6209f9340000019228d47c6209e934 else 0x1dab246228f8af134000001dab476228b8af1340000019231351a620af134000001b128d47c620af134000001dab4745c620af134000001dab2445c620af134000001dab4743e620af134000001dab4743c620af134000001fc324414620af1340000019228d47c5e8af134000001dab474145e8af134000001d132447c5bcaf134000001dab4745c5bcaf134000001dab476228f8ad134000001dab4745c620ad134000001dab476228f8ab134) else (if t < 40 then 0x1dab4745c698c4134000001dab4745c68cc4134000001dab47580828bd1340000019228d47c758bd134000001dab47414758bd1340000019228d47c730bd134000001dab47414730bd134000001dab4759e8b8b7934000001d132447c758b7934000001dab4745c758b79340000019228d47c710b7934000001d132447c6f0b7934000001dab4745c6f0b7934000001daba268ec4caf134000001fc3b568ec44af134000001dab476228f8af134 else 0x1b128d47c758c4134000001dab4745c758c4134000001dab2445c758c4134000001dab4743c758c4134000001fc324414758c41340000019228d47c72cc4134000001dab4741472cc4134000001dab4745c71cc4134000001dab4745c714c41340000019231351a6f0c4134000001dab4745c6f0c4134000001d132447c6e4c41340000019228d47c6e4c4134000001dab4745c6e4c41340000019223e4146e4c41340000019228d47c6e0c4134)))) else (if t < 48 then (if t < 44 then (if t < 42 then 0x1f0bb568e8b8c4134000001dab475dc8b8c4134000001dab4759e8b8c4134000001dab2459e8b8c4134000001dab4759c8b8c4134000001dab475968b8c4134000001dab475808b8c4134000001dab4756a8b8c4134000001dab475668b8c4134000001dab474b88b8c4134000001dab474b48b8c4134000001dab4758e878c4134000001fc324580828c4134000001dab4745c7d4c41340000019228d47c790c41340000019231351a758c4134 else (if t < 43 then 0x1dab475808f8cc934000001dab4751a920ca934000001ed3b568e8f8ca934000001daba268e8f8ca934000001dab475728f8ca934000001dab4751a8f8ca934000001dab2451a8f8ca934000001dab4747c828ca934000001dab4751a8f8ca134000001dab4751a8f8c9934000001dab47598af4c4134000001dab24598af4c4134000001dab47572920c4134000001dab475748f8c4134000001dab245748f8c4134000001dab4748c8f8c4134 else 0x1dab4751a8f8e2134000001b1b4751a8f8e2134000001dab3351a8f8e2134000001fc32451a8f8e2134000001dab2451a8f8e2134000001dab4747c828e2134000001dab2447c828e2134000001daba268ec4cde134000001dab476228f8de134000001daba268e8f8dd134000001dab476228f8dc934000001b632451a8f8dc934000001daba268e8f8dc1340000019228d47c710dc134000001dab476228f8d3134000001dab476228f8d1934)) else (if t < 46 then (if t < 45 then 0x3b568e8b8e3934000001daba268e8b8e3934000001dab4751a8b8e3934000001dab4747c8b8e3934000001dab4751a8f8e3134000001dab2d51a8f8e3134000001dab476228f8e2934000001dab6d51a8f8e2934000001dab47598a34e2134000001dab24598a34e2134000001f23b568e8f8e2134000001daba268e8f8e2134000001f23b56488f8e2134000001daba26488f8e2134000001dab4757a8f8e2134000001dab2457a8f8e2134 else 0x1daba26da8f8eb134000001dab9a68e8f8eb134000001d136368e8f8eb134000001dab476228f8eb134000001dab246228f8eb134000001dab6d5b88f8eb134000001dab6b51a8f8eb134000001dab474948f8eb134000001dab6e68e8b8eb134000001dab476228b8eb134000001daba268e8f8e5134000001daba268e8f8e3934000001daba26488f8e3934000001dab476228f8e3934000001dab475b88f8e3934000001dab4754e8f8e3934) else (if t < 47 then 0x1dab47622afd1f134000001dab47622aed1f134000001dab47622ac11f134000001dab47622ab91f134000001dab476229591f134000001dab476229551f134000001f0bb568ec4518934000001f0bb568ec4517134000001dab47622b3d17134000001dab47622b0117134000001dab476228f8fa934000001daba268e8f8ec934000001dab4751a8f8ec134000001dab2451a8f8ec134000001daba268ec4ceb134000001fc3b568ec44eb134 else 0x1fc3e176ad1d88934000001fc3b568ec4560134000001f93b568ec451f134000001f0bb568ec451f134000001f03b568ec451f134000001eebb568ec451f134000001dabaa68ec451f134000001daba968ec451f134000001f0bb5648c451f134000001dab47644c451f134000001dab47642c451f134000001dab47622bb11f134000001dab47622b3d1f134000001dab47622b051f134000001dab47622b011f134000001dab24622b011f134))) else (if t < 51 then (if t < 49 then 0x1dab47598a34c4155000001dab24598a34c4155000001daba268e8f8c4155000001daba26488f8c4155000001dab4757a8f8c4155000001dab2457a8f8c4155000001dab4751a8f8c4155000001d634751a8f8c4155000001dab4051a8f8c4155000001fc32451a8f8c4155000001dab2451a8f8c4155000001dab4747c828c4155000001dab2447c828c41550000019228d47c620b7955000001f732451a8f8c41400000019228d47c620aa93f else (if t < 50 then 0xed5a3b1147c4d062021000ed5a3a2e3104d062021000ed5a3b1147c4d062020000ed5a3a0a3104d06201e000ed5a3b1147c4d062018000ed5a3b1147c4d062017000ed5a3a2e3104d062017000ed5a3a2e3104d062016000ed5a3b1147c4d062010000ed5a3a2e3104d062010000ed5a3b1147c4d06200b000001dab4751a8f8f7188000001dab2451a8f8f7188000001dab4751a8dcc415a000001dab4751a8f8e2155000001dab2451a8f8e2155 else 0xed5a3a0a3104d062029000ed5a3a8d47c71c9a026000ed5a3ac04146209a026000ed5a3a0a3ac6209a026000ed5a3a0a3105789a026000ed5a3a0a3104d074826000ed5a3b1147c4d062026000ed5a3b114144d062026000ed5a3a2e3104d062026000ed5a3a0a3104d062026000ed59220a3104d062026000c9146a3e2de4d062026000ed5a3a0a2de4d062026000ed5a3a0a3104d049026000ed5a3a0a3104d039026000ed5a3a0a3104d062024)) else (if t < 53 then (if t < 52 then 0xed5a3a8d47c6549a032000ed5a3a8d4906209a032000ed5d134747c6209a032000ed5a3ab947c6209a032000ed5a3a8d47c6209a032000ed59228d47c6209a032000ed5a3a3e4146209a032000ed5a3a8d47c6209a031000ed5a3a8d47c6209a030000ed5a3a8d47c6209a02f000ed5a3b1147c4d06202e000001a3b1147c4d06202e000ed5a3a2e3104d06202e000001a3a2e3104d06202e000ed5a3a0a3104d06202c000ed5a3a0a3ac6209a029 else 0xed5a3a8d47c6f09a03f000ed5a3a8d47c6e49a03f000ed5a3a8d47c6989a03f000ed5a3a8d47c68c9a03f000ed5a3b1147c4d06203f000d8946a3e3104d06203f000ed5a3a2e3104d06203f000ed5a3a1e3104d06203f000c9146a3e2de4d06203f000c9146a3e3104d06203a000ed5a3a2e3104d062039000ed5a3a8d47c6209a038000ed5a3a8d47c6209a036000ed5a3a8d47c6209a035000ed5a3a8d47c6209a034000ed5a3a8d47c6209a033) else (if t < 54 then 0xed5a3a2e3104d062048000ed5a3ac047c6209a046000ed5a3b1147c4d062046000ed5a3a8d47c7589a042000ed5a3a8d47c7589a041000ed5a3a8d47c7d49a040000ed5a3a8d47c7589a040000ed5a3a8d47c7d49a03f000ed5d134747c7589a03f000ed5a3adc47c7589a03f000ed5b6a8d47c7589a03f000ed5a3a8d47c7589a03f000ed59228d47c7589a03f000ed5a3a3e4147589a03f000ed5a3a8d47c71c9a03f000ed5a3a8d47c7149a03f else 0xed5d13476284d062049000001dab476224d062049000ed5a3b1151a4d062049000ed5a3b1147c4d062049000ed5a3b114144d062049000ed5a3b113104d062049000ed5a3a7b3104d062049000ed5a3a713104d062049000ed5a3a2e3104d062049000ed5a3a123104d062049000ed5a3a0a3104d062049000ed59220a3104d062049000c9146a3e31048c62049000ed5a3a0a31048c62049000ed5a3a0a3104d049049000ed5a3a0a3104d039049)))))) else (if t < 83 then (if t < 69 then (if t < 62 then (if t < 58 then (if t < 56 then 0xed5a3a8d47c620af052000ed5a3b1147c4d062050000001dab1147c4d06204f000ed5a3b1147c4d06204f000001daa2e3104d06204f000ed5a3a2e3104d06204f000c9146a3e3104d06204c000ed5a3a0a3104d06204b000ed5a3a0a3105789a04a000ed5a3a0a3104d06204a000ed5a3a8d47c620ad049000ed5a3ac051a6209a049000ed5a3ac04146209a049000ed5a3a0a3ac6209a049000ed5a3a0a3105789a049000ed5a3a0a3104d08f049 else (if t < 57 then 0xed5a3a8d47c6209a06b000fe19228d47c6209a06b000ed59228d47c6209a06b000ed5a3a3e4146209a06b000ed59223e4146209a06b000c9146a3e3105bc9a06b000c9146a3e3104d09186b000ed5a3a8d47c6209a06a000ed5a3a8d47c6209a066000ed5a3b1147c4d062063000ed5a3a2e3104d062063000ed5a3b1147c4d06205e000ed5a3a2e3104d06205e000ed5a3a2e3104d06205a000ed5a3b1147c4d062059000ed5a3a2e3104d062059 else 0xeb1a3a8d47c6209a071000ed5a3a8d47c6209a070000ed5a3a8d47c6209a06f000ed5a3a8d47c6209a06e000d8da3a8d47c6209a06e000ed5a3a8d47c6209a06c000ed5a3a8d47c620aa86b000ed59228d47c620aa86b000ed5a3a8d47c7109a06b000ed59228d47c7109a06b000ed5a3acc51a6209a06b000ed5922cc51a6209a06b000ed5d134747c6209a06b000ed5d132447c6209a06b000ed5a3abd47c6209a06b000ed5922bd47c6209a06b)) else (if t < 60 then (if t < 59 then 0xed5a3a8d4486209a072000ed5a3a3e4246209a072000fe1dab474146209a072000ed5a3ad04146209a072000ed5a3a3e4146209a072000ed59223e4146209a072000ed5a3a8d47c6049a072000ed5a3a8d47c5fc9a072000ed5a3a8d47c5e89a072000ed5d134747c5bc9a072000c9146a3e3105bc9a072000ed5a3a8d47c62096072000c9146a3e3104d091872000ed5a3b1147c4d062072000ed5a3a2e3104d062072000ed5a3a8d47c6209a071 else 0xed59228d47c6209a072000d1d8228d47c6209a072000ed5a3a8947c6209a072000ed5a3a8447c6209a072000ed5a3a7f47c6209a072000ed5a3a7b47c6209a072000ed5a3a7747c6209a072000ed5a3a7147c6209a072000ed5a3a7047c6209a072000ed5a3a6247c6209a072000ed5a3a8d46e6209a072000ed5a3a8d4666209a072000001dab4745c6209a072000ed5d134745c6209a072000ed5a3a8d45c6209a072000ed5a3a3e45c6209a072) else (if t < 61 then 0xed5a3adc47c6209a072000ed5a3abd47c6209a072000ed5a3aa747c6209a072000ed5a3a9647c6209a072000ed5a3a8e47c6209a072000ed5b6a8d47c6209a072000ed5afa8d47c6209a072000ed5a3a8d47c6209a072000eb1a3a8d47c6209a072000d8da3a8d47c6209a072000ed5a028d47c6209a072000ed59e28d47c6209a072000ed59d28d47c6209a072000ed599a8d47c6209a072000ed596a8d47c6209a072000fe19228d47c6209a072 else 0xed5a3a8d47c6209a073000ed5a3a8d47c620aa872000ed5d13476288f89a072000001dab476228f89a072000ed5a3b1151a8f89a072000ed5a3b1147c8289a072000ed5a3a8d47c7109a072000ed5a3b1351a6209a072000ed5a3acc51a6209a072000ed5a3a8d4846209a072000f35dab4747c6209a072000ed5d134747c6209a072000ed5c7b4747c6209a072000ed5b934747c6209a072000ed5d132447c6209a072000ed5a3b1147c6209a072))) else (if t < 65 then (if t < 63 then 0xed5a3a8d47c6209a07e000ed5a3a8d47c6209a07d000ed5a3a8d47c6209a07c000ed596a8d47c6209a07c000ed5a3a8d47c6209a07b000ed5a3a8d47c6209a07a000ed5d134747c6209a079000ed5a3a8d47c6209a079000ed59228d47c6209a079000ed5a3a6247c6209a079000ed5a3a3e4146209a079000ed5a3a8d47c6209a078000ed5a3a8d47c6209a077000ed5a3a8d47c6209a076000ed5a3a8d47c6209a075000ed5a3a8d47c6209a074 else (if t < 64 then 0xed5a3a8d47c6209a086000ed599a8d47c6209a086000ed5a3a8d47c6209a085000ed5a3a3e4146209a085000ed5a3a8d47c6209a084000ed5a3a8d47c6209a083000ed5d134747c6209a082000ed5a3a8d47c6209a082000ed596a8d47c6209a082000ed59228d47c6209a082000ed5a3a3e4146209a082000ed5a3a8d47c6209a081000ed5a3a3e4146209a081000ed5a3a8d47c6209a080000ed5a3a8d47c6209a07f000ed59228d47c6209a07f else 0xed5a3a8d47c6209a090000ed5a028d47c6209a090000ed5a3a8d47c6209a08f000ed5a3a8d47c6209a08e000ed5a3a8d47c6209a08d000ed5a3a8d47c6209a08c000ed5d134747c6209a08b000ed5a3a8d47c6209a08b000ed599a8d47c6209a08b000ed59228d47c6209a08b000ed5a3a3e4146209a08b000ed5a3a8d47c6209a08a000ed5a3a8d47c6209a089000ed5a3a8d47c6209a088000ed5a3a8d47c6209a087000ed59228d47c6209a087)) else (if t < 67 then (if t < 66 then 0xed5a3a8d4486209a092000ed5a3a3e4246209a092000fe1dab474146209a092000ed5a3a3e4146209a092000ed59223e4146209a092000ed5a3a8d47c6049a092000ed5a3a8d47c5fc9a092000ed5a3a8d47c5e89a092000ed5d134747c5bc9a092000c9146a3e3105bc9a092000ed5a3a8d47c62096092000c9146a3e3104d091892000ed5a3b1147c4d062092000ed5a3a2e3104d062092000ed5a3a8d47c6209a091000ed59d28d47c6209a091 else 0xed59228d47c6209a092000ed579a8d47c6209a092000ed5a3a8947c6209a092000ed5a3a8447c6209a092000ed5a3a7f47c6209a092000ed5a3a7b47c6209a092000ed5a3a7747c6209a092000ed5a3a7147c6209a092000ed5a3a6e47c6209a092000ed5a3a6247c6209a092000ed5a3a8d46e6209a092000ed5a3a8d4666209a092000001dab4745c6209a092000ed5d134745c6209a092000ed5a3a8d45c6209a092000ed5a3a3e45c6209a092) else (if t < 68 then 0xed5a3adc47c6209a092000ed5a3abd47c6209a092000ed5a3aa747c6209a092000ed5a3a9647c6209a092000ed5a3a9247c6209a092000ed5b6a8d47c6209a092000ed5afa8d47c6209a092000ed5a3a8d47c6209a092000eb1a3a8d47c6209a092000d8da3a8d47c6209a092000ed5a028d47c6209a092000ed59e28d47c6209a092000ed59d28d47c6209a092000ed599a8d47c6209a092000ed596a8d47c6209a092000fe19228d47c6209a092 else 0xed5a3a8d47c620aa892000ed5d13476288f89a092000001dab476228f89a092000ed5a3b1151a8f89a092000ed5a3b1147c8289a092000ed5d134747c71c9a092000ed5a3a8d47c7109a092000ed5a3a8d47c6b49a092000ed5a3b1351a6209a092000ed5a3acc51a6209a092000f35dab4747c6209a092000ed5d134747c6209a092000ed5c7b4747c6209a092000ed5b934747c6209a092000ed5d132447c6209a092000ed5a3b1147c6209a092)))) else (if t < 76 then (if t < 72 then (if t < 70 then 0xed5a3a8d47c6209a0a0000ed5a3a8d47c6209a09e000ed59228d47c6209a09e000ed5a3a8d47c6209a09d000ed5a3a8d47c6209a09c000ed5a3a3e4146209a09c000ed5a3a8d47c6209a09b000ed5afa8d47c6209a09a000ed5a3a8d47c6209a09a000ed5a3a8d47c6209a099000ed5a3a8d47c6209a098000ed5a3a8d47c6209a097000ed5a3a8d47c6209a096000ed5a3a8d47c6209a095000ed5a3a8d47c6209a094000ed5a3a8d47c6209a093 else (if t < 71 then 0xed5d134747c6209a0a7000ed5a3a8d47c6209a0a7000d8da3a8d47c6209a0a7000ed59228d47c6209a0a7000ed5a3a3e4146209a0a7000ed5b6a8d47c6209a0a6000ed5a3a8d47c6209a0a6000ed5a3a8d47c6209a0a5000ed5a3a8d47c6209a0a4000ed5a3a8d47c6209a0a3000ed5a3a8d47c6209a0a2000ed5d134747c6209a0a1000ed5a3a8d47c6209a0a1000ed59228d47c6209a0a1000ed5a3a7747c6209a0a1000ed5a3a3e4146209a0a1 else 0xed5a3a8d47c6209a0b2000ed5a3a8d47c6209a0b0000ed5a3a8d47c6209a0af000ed5d134747c6209a0ae000ed5a3a8d47c6209a0ae000ed59228d47c6209a0ae000ed5a3a3e4146209a0ae000ed5a3a8d47c6209a0ad000ed5d134747c6209a0ac000ed5a3a8d47c6209a0ac000ed59228d47c6209a0ac000ed5a3a3e4146209a0ac000ed5a3a8d47c6209a0ab000ed5a3a8d47c6209a0aa000ed5a3a8d47c6209a0a9000ed5a3a8d47c6209a0a8)) else (if t < 74 then (if t < 73 then 0xed5a3a8d47c620960ba000ed5a3a8d47c6209a0b9000ed5a3a8d47c6209a0b8000ed5d134747c6209a0b7000ed5a3a8d47c6209a0b7000ed5a028d47c6209a0b7000ed59228d47c6209a0b7000ed5a3a8947c6209a0b7000ed5a3a8d46e6209a0b7000ed5a3a3e4146209a0b7000ed5a3a8d47c6049a0b7000ed5a3a8d47c6209a0b6000ed5a3a8d47c6209a0b5000ed59228d47c6209a0b5000ed5d134747c6209a0b4000ed5a3a8d47c6209a0b4 else 0xed5a3a3e4146209a0bf000ed5a3a8d47c5fc9a0bf000ed5a3a8d47c6209a0be000ed5d134747c6209a0bd000ed5a3a8d47c6209a0bd000ed5a3a8d47c6209a0bc000ed5a3a8d47c6209a0bb000ed5d134747c6209a0ba000ed5a3a8d47c6209a0ba000ed59d28d47c6209a0ba000fe19228d47c6209a0ba000ed59228d47c6209a0ba000ed5a3a8447c6209a0ba000fe1dab474146209a0ba000ed5a3a3e4146209a0ba000ed5a3a8d47c5e89a0ba) else (if t < 75 then 0xed5a3a2e3104d0818c4000ed5a3a243104d0818c4000001dab4747c4d0680c4000ed5a3b1147c4d0680c4000ed5a3b1147c4d0620c4000ed5a3a2e3104d0620c4000ed5a3a8d47c6209a0c3000ed5a3a8d47c6209a0c2000ed5a3a8d47c6209a0c1000ed5a3a8d47c6209a0c0000ed5d134747c6209a0bf000ed5a3a8d47c6209a0bf000eb1a3a8d47c6209a0bf000ed59228d47c6209a0bf000ed5a3a7f47c6209a0bf000ed5a3a8d4666209a0bf else 0xfe1dab47414620960c4000001dab47414620960c4000ed5a3a8d414620960c4000ed5a3a3e414620960c4000ed5a3a8d47c5e8960c4000c9146a3e3104d0960c4000ed5a3a0a3104d0960c4000ed5a3a8d47c620950c4000ed5a3a2e3104d0940c4000fb99228d47c620918c4000ed5a3b1147c4d0918c4000e899223e3104d0918c4000c9146a3e3104d0918c4000ed5a3a2e3104d0918c4000c911f20a3104d0918c4000ed5a3b1147c4d0818c4))) else (if t < 79 then (if t < 77 then 0xed5a3a8d47c620998c4000ed5a3a8d47c620990c4000ed5d134747c620988c4000ed5a3a8d47c620988c4000ed5a3a8d47c620978c4000ed5a3a8d47c620970c4000ed5a3a8d47c620968c4000ed5a3b1451a620960c4000ed5d134747c620960c4000ed5a3a8d47c620960c4000ed59d28d47c620960c4000fe19228d47c620960c4000ed59228d47c620960c4000d1d9228d47c620960c40000019228d47c620960c4000ed5a3a8447c620960c4 else (if t < 78 then 0xed5a3a3e45c5bc9a0c4000c9189a8d3105bc9a0c4000e899223e3105bc9a0c4000e3d9223e3105bc9a0c4000c9146a3e3105bc9a0c4000ed5a3a2e3105bc9a0c4000c911f20a3105bc9a0c4000ed5d134747c5b49a0c4000ed5a3b1147c5949a0c4000ed5a3a2e3105949a0c4000ed5a3b1147c5789a0c4000ed5a3a2e3105789a0c4000c9146a3e3105009a0c4000ed5a3b1147c4d09a0c4000ed5a3a2e3104d09a0c4000ed5d134747c620998c4 else 0xed5a3a3e4145cc9a0c4000ed5d134747c5c49a0c4000ed5d134747c5c09a0c4000ed5d13476265bc9a0c4000ed5d134747c5bc9a0c4000ed5d132447c5bc9a0c4000001d132447c5bc9a0c4000e89a3b2447c5bc9a0c4000ed5a3b1147c5bc9a0c4000ed5a3adc47c5bc9a0c4000ed5a3aa747c5bc9a0c4000e899228d47c5bc9a0c4000db19228d47c5bc9a0c4000001dab4745c5bc9a0c4000ed5d134745c5bc9a0c4000ed5a3a8d45c5bc9a0c4)) else (if t < 81 then (if t < 80 then 0xfe19228d47c5e89a0c4000ed59228d47c5e89a0c4000d1d9228d47c5e89a0c40000019228d47c5e89a0c4000ed5a3a8447c5e89a0c4000fe1dab474145e89a0c4000001dab474145e89a0c4000ed5a3a8d4145e89a0c4000ed5a3a3e4145e89a0c4000c9146a3e3105e89a0c4000ed5a3a0a3105e89a0c4000ed5a3a8d47c5e49a0c4000ed5a3a8d47c5e09a0c4000ed5d134747c5d89a0c4000ed5a3a8d47c5d09a0c4000ed5a3a8d47c5cc9a0c4 else 0xed5a3a8d47c5fc9a0c4000eb1a3a8d47c5fc9a0c4000ed59228d47c5fc9a0c4000ed5a3a7f47c5fc9a0c4000ed5a3a8d4665fc9a0c4000ed5a3a3e4145fc9a0c4000ed5a3a8d47c5f89a0c4000ed59228d47c5f89a0c4000ed5a3a8d47c5f49a0c4000ed5a3a8d47c5f09a0c4000ed5a3a8d47c5ec9a0c4000ed5a3b1351a5e89a0c4000ed5d134747c5e89a0c4000ed5ce34747c5e89a0c4000ed5a3a8d47c5e89a0c4000ed59d28d47c5e89a0c4) else (if t < 82 then 0xed5a3a8d47c6149a0c4000ed5a3a8d47c6109a0c4000ed5a3a8d47c60c9a0c4000ed5a3a8d47c6089a0c4000ed5d134747c6049a0c4000ed5d034747c6049a0c4000ed5a3a8d47c6049a0c4000ed5a028d47c6049a0c4000ed59228d47c6049a0c4000ed5a3a8947c6049a0c4000ed5a3a8d46e6049a0c4000ed5a3a3e4146049a0c4000ed5a3a8d47c6009a0c4000ed5d134747c5fc9a0c4000ed5d0b4747c5fc9a0c4000ed5b6a8d47c5fc9a0c4 else 0xed5a3a2e4006209a0c4000ed5a3a0a3fa6209a0c4000ed5a3a2e3f66209a0c4000ed5a3a2e3f46209a0c4000ed5a3a2e3c66209a0c4000c9146a3e3ba6209a0c4000ed5a3a2e3ac6209a0c4000c9146a3e3726209a0c4000001dab4736c6209a0c4000ed5a3a2e36c6209a0c4000ed5a3a2e36a6209a0c4000c9146a3e3686209a0c4000ed5a3a2e3246209a0c4000ed5a3a2e3106209a0c4000ed5a3a8d47c61c9a0c4000ed5a3a8d47c6189a0c4))))) else (if t < 97 then (if t < 90 then (if t < 86 then (if t < 84 then 0xed596a3e4146209a0c4000ed595a3e4146209a0c4000fe19223e4146209a0c4000f3d9223e4146209a0c4000ed59223e4146209a0c4000ed5a3a374146209a0c4000ed5a3a334146209a0c4000ed5a3a2e4146209a0c4000ed5a3a244146209a0c4000ed5a3a1b4146209a0c4000ed5a3a3e4126209a0c4000ed5a3a374126209a0c4000ed5a3a3e4106209a0c4000ed5a3a334106209a0c4000ed5a3a3e4086209a0c4000ed5a3a2e4026209a0c4 else (if t < 85 then 0xed5a3ae64146209a0c4000ed5a3ad34146209a0c4000ed5a3ad04146209a0c4000ed5a3aa94146209a0c4000fe19228d4146209a0c4000ed5c023e4146209a0c4000ed5b6a3e4146209a0c4000ed5afa3e4146209a0c4000f39a3a3e4146209a0c4000ed5a3a3e4146209a0c4000eb1a3a3e4146209a0c4000d8da3a3e4146209a0c4000ed5a023e4146209a0c4000ed59e23e4146209a0c4000ed59d23e4146209a0c4000ed599a3e4146209a0c4 else 0xed5a3a3e41e6209a0c4000ed5a3a3e41c6209a0c4000ed5a3a3e41a6209a0c4000ed5a3a3e4186209a0c4000ed5a3a3e4166209a0c4000fe1dab474146209a0c4000fdddab474146209a0c4000f55dab474146209a0c4000ed5c3b474146209a0c4000fe1dab3a4146209a0c4000001fc3244146209a0c4000fe1dab244146209a0c4000ed5c3b244146209a0c4000fe1a3b244146209a0c4000ed5a3b134146209a0c4000ed5a3b014146209a0c4)) else (if t < 88 then (if t < 87 then 0xed5a3adc43c6209a0c4000ed5a3a8d43c6209a0c4000ed5a3a3e43c6209a0c4000ed5a3a8d43a6209a0c4000ed5a3a8d4386209a0c4000ed5a3a3e4326209a0c4000ed5a3a3e42e6209a0c4000ed5a3a3e42c6209a0c4000ed5a3a3e4286209a0c4000ed5a3a3e4266209a0c4000fe1dab474246209a0c4000ed5a3a3e4246209a0c4000ed59223e4246209a0c4000ed5a3b134226209a0c4000ed5a3a3e4226209a0c4000ed5a3a3e4206209a0c4 else 0xed5a3a8d45c6209a0c4000ed59228d45c6209a0c4000ed5a3a5e45c6209a0c4000ed5a3a4f45c6209a0c4000ed5a3a3e45c6209a0c4000ed59223e45c6209a0c4000ed5a3a2e45c6209a0c4000ed5a3a8d44e6209a0c4000ed5a3a8d44a6209a0c4000ed5d13474486209a0c4000ed5a3a8d4486209a0c4000ed59228d4486209a0c4000ed5a3a8d4466209a0c4000ed5a3a8d4446209a0c4000ed5a3a8d4426209a0c4000001dab4743c6209a0c4) else (if t < 89 then 0xed5d132445c6209a0c4000ed5a3b2445c6209a0c4000ed5a3b2045c6209a0c4000ed5a3b1545c6209a0c4000ed5a3b1445c6209a0c4000ed5a3b1145c6209a0c4000ed5a3af645c6209a0c4000ed5a3ae845c6209a0c4000ed5a3ae445c6209a0c4000ed5a3ae345c6209a0c4000ed5a3ad145c6209a0c4000ed5a3acf45c6209a0c4000ed5a3ac445c6209a0c4000ed5a3ab745c6209a0c4000ed5a3aaa45c6209a0c4000ed5a3aa745c6209a0c4 else 0xf45dab4745c6209a0c4000f11dab4745c6209a0c4000f05dab4745c6209a0c4000ed5dab4745c6209a0c4000001dab4745c6209a0c4000ed5d434745c6209a0c4000ed5d1b4745c6209a0c4000ed5d134745c6209a0c4000ed5c634745c6209a0c4000ed5c4b4745c6209a0c4000ed5c434745c6209a0c4000ed5c1b4745c6209a0c4000ed5b734745c6209a0c4000ed5a9b4745c6209a0c4000ed5a3b4745c6209a0c4000001dab2445c6209a0c4))) else (if t < 93 then (if t < 91 then 0xed59228d4666209a0c4000ed5a3a7f4666209a0c4000ed5a3a8d4646209a0c4000ed59228d4646209a0c4000ed5d13474626209a0c4000ed5a3a8d4626209a0c4000ed5d134745e6209a0c4000ed5a3a8d45e6209a0c400100ddab4745c6209a0c4000ff9dab4745c6209a0c4000ff1dab4745c6209a0c4000fe1dab4745c6209a0c4000fd9dab4745c6209a0c4000fbddab4745c6209a0c4000f95dab4745c6209a0c4000f5ddab4745c6209a0c4 else (if t < 92 then 0xed5a3a8d4746209a0c4000ed5d13474726209a0c4000ed5a3a8d4726209a0c4000ed5a3a8d4706209a0c4000ed5d134746e6209a0c4000ed5a3a8d46e6209a0c4000ed5a028d46e6209a0c4000ed59228d46e6209a0c4000ed5a3a8946e6209a0c4000ed5d134746c6209a0c4000ed5a3a8d46c6209a0c4000ed5a3a8d46a6209a0c4000ed5a3a8d4686209a0c4000ed5d13474666209a0c4000ed5a3a8d4666209a0c4000eb1a3a8d4666209a0c4 else 0xed5a3a6d47c6209a0c4000ed5a3a6c47c6209a0c4000ed5a3a6b47c6209a0c4000ed5a3a6a47c6209a0c4000ed5a3a6947c6209a0c4000ed5a3a6747c6209a0c4000ed5a3a6647c6209a0c4000ed5a3a6547c6209a0c4000ed5a3a6447c6209a0c4000ed5a3a6347c6209a0c4000ed5a3a6247c6209a0c4000ed59226247c6209a0c4000ed5a3a4a47c6209a0c4000ed5a3a8d47a6209a0c4000ed5a3a8d4786209a0c4000ed5a3a8d4766209a0c4)) else (if t < 95 then (if t < 94 then 0xed5a3a7a47c6209a0c4000ed5a3a7947c6209a0c4000ed5a3a7847c6209a0c4000ed5a3a7747c6209a0c4000ed59227747c6209a0c4000ed5a3a7647c6209a0c4000ed59227647c6209a0c4000ed5a3a7547c6209a0c4000ed5a3a7447c6209a0c4000ed5a3a7347c6209a0c4000ed5a3a7247c6209a0c4000ed5a3a7147c6209a0c4000ed59227147c6209a0c4000ed5a3a7047c6209a0c4000ed5a3a6f47c6209a0c4000ed5a3a6e47c6209a0c4 else 0xed59d28447c6209a0c4000fe19228447c6209a0c4000ed59228447c6209a0c4000ed5a3a8347c6209a0c4000ed5a3a8247c6209a0c4000ed5a3a8147c6209a0c4000ed5a3a8047c6209a0c4000ed5a3a7f47c6209a0c4000eb1a3a7f47c6209a0c4000ed59227f47c6209a0c4000ed5a3a7e47c6209a0c4000ed59227e47c6209a0c4000ed5a3a7d47c6209a0c4000ed5a3a7c47c6209a0c4000ed5a3a7b47c6209a0c4000ed59227b47c6209a0c4) else (if t < 96 then 0xc9189a8d47c6209a0c4000c9181a8d47c6209a0c4000c917328d47c6209a0c4000c916aa8d47c6209a0c4000c916a28d47c6209a0c4000ed5a3a8c47c6209a0c4000ed5a3a8b47c6209a0c4000ed5a3a8a47c6209a0c4000ed5a3a8947c6209a0c4000ed5a028947c6209a0c4000ed59228947c6209a0c4000ed5a3a8847c6209a0c4000ed5a3a8747c6209a0c4000ed5a3a8647c6209a0c4000ed5a3a8547c6209a0c4000ed5a3a8447c6209a0c4 else 0xed59428d47c6209a0c4000ed593a8d47c6209a0c4000ed59328d47c6209a0c4000ed592a8d47c6209a0c4000fe19228d47c6209a0c4000fdd9228d47c6209a0c4000f559228d47c6209a0c4000f3d9228d47c6209a0c4000f219228d47c6209a0c4000f0d9228d47c6209a0c4000ef99228d47c6209a0c4000edd9228d47c6209a0c4000ed59228d47c6209a0c4000eb19228d47c6209a0c4000e319228d47c6209a0c4000d8d9228d47c6209a0c4)))) else (if t < 104 then (if t < 100 then (if t < 98 then 0xed59da8d47c6209a0c4000ed59d28d47c6209a0c4000ed59ca8d47c6209a0c4000ed59c28d47c6209a0c4000ed59ba8d47c6209a0c4000ed59a28d47c6209a0c4000ed599a8d47c6209a0c4000ed59928d47c6209a0c4000ed598a8d47c6209a0c4000ed59828d47c6209a0c4000ed597a8d47c6209a0c4000ed59728d47c6209a0c4000ed596a8d47c6209a0c4000ed59628d47c6209a0c4000ed595a8d47c6209a0c4000ed59528d47c6209a0c4 else (if t < 99 then 0xeb1a3a8d47c6209a0c4000d95a3a8d47c6209a0c4000d91a3a8d47c6209a0c4000d8da3a8d47c6209a0c4000d89a3a8d47c6209a0c4000ed5a328d47c6209a0c4000ed5a2a8d47c6209a0c4000ed5a228d47c6209a0c4000ed5a1a8d47c6209a0c4000ed5a128d47c6209a0c4000ed5a0a8d47c6209a0c4000ed5a028d47c6209a0c4000ed59fa8d47c6209a0c4000ed59f28d47c6209a0c4000ed59ea8d47c6209a0c4000ed59e28d47c6209a0c4 else 0xed5a6a8d47c6209a0c4000ed5a5a8d47c6209a0c4000ed5a4a8d47c6209a0c4000ed5a428d47c6209a0c4000fa1a3a8d47c6209a0c4000f51a3a8d47c6209a0c4000f39a3a8d47c6209a0c4000f1da3a8d47c6209a0c4000ed9a3a8d47c6209a0c4000ed5a3a8d47c6209a0c4000ed1a3a8d47c6209a0c4000ecda3a8d47c6209a0c4000ec9a3a8d47c6209a0c4000ec5a3a8d47c6209a0c4000eb9a3a8d47c6209a0c4000eb5a3a8d47c6209a0c4)) else (if t < 102 then (if t < 101 then 0xed5b5a8d47c6209a0c4000ed5b328d47c6209a0c4000fbdb1a8d47c6209a0c4000ed5b128d47c6209a0c4000db5b128d47c6209a0c4000001b128d47c6209a0c4000ed5afa8d47c6209a0c4000ed5af28d47c6209a0c4000ed5aea8d47c6209a0c4000ed5ae28d47c6209a0c4000ed5ada8d47c6209a0c4000ed5aca8d47c6209a0c4000ed5ac28d47c6209a0c4000ed5ab28d47c6209a0c4000ed5aaa8d47c6209a0c4000ed5aa28d47c6209a0c4 else 0xed59229d47c6209a0c4000ed5a3a9a47c6209a0c4000ed5a3a9847c6209a0c4000ed5a3a9647c6209a0c4000ed59229647c6209a0c4000ed5a3a9547c6209a0c4000ed5a3a9447c6209a0c4000ed5a3a9347c6209a0c4000ed5a3a9247c6209a0c4000ed5a3a9147c6209a0c4000ed5a3a9047c6209a0c4000ed5a3a8f47c6209a0c4000ed5a3a8e47c6209a0c4000ed5c028d47c6209a0c4000eb1b728d47c6209a0c4000ed5b6a8d47c6209a0c4) else (if t < 103 then 0xed5a3ada47c6209a0c4000ed5a3ad847c6209a0c4000ed5a3ad747c6209a0c4000ed5a3ad647c6209a0c4000ed5a3ac547c6209a0c4000ed5a3abd47c6209a0c4000ed5922bd47c6209a0c4000ed5a3abc47c6209a0c4000ed5a3ab947c6209a0c4000ed5a3aa847c6209a0c4000ed5a3aa747c6209a0c4000ed5922a747c6209a0c4000ed5a3aa347c6209a0c4000ed5a3aa047c6209a0c4000ed5a3a9f47c6209a0c4000ed5a3a9d47c6209a0c4 else 0xfe1d132447c6209a0c4000ed5d132447c6209a0c4000ed5c7b2447c6209a0c4000e89c632447c6209a0c4000ed5b932447c6209a0c4000ed5b832447c6209a0c4000ed5a3b1147c6209a0c4000ed59231147c6209a0c4000ed5a3b0547c6209a0c4000ed5a3afc47c6209a0c4000ed5a3adf47c6209a0c4000ed5a3ade47c6209a0c4000ed5a3add47c6209a0c4000ed5b6adc47c6209a0c4000ed5a3adc47c6209a0c4000ed5922dc47c6209a0c4))) else (if t < 107 then (if t < 105 then 0xed5bf34747c6209a0c4000ed5be34747c6209a0c4000ed5bab4747c6209a0c4000ed5ba34747c6209a0c4000ed5b9b4747c6209a0c4000ed5b934747c6209a0c4000ed5b8b4747c6209a0c4000ed5b834747c6209a0c4000e89b1b4747c6209a0c4000ed5d134047c6209a0c4000ed5d133f47c6209a0c4000ed5d133c47c6209a0c4000ed5d133a47c6209a0c4000ed5d133347c6209a0c4000ed5d132d47c6209a0c4000f35dab2447c6209a0c4 else (if t < 106 then 0xed5cfb4747c6209a0c4000ed5cf34747c6209a0c4000ed5ceb4747c6209a0c4000ed5ce34747c6209a0c4000ed5cdb4747c6209a0c4000ed5cd34747c6209a0c4000ed5ccb4747c6209a0c4000ed5cc34747c6209a0c4000ed5cbb4747c6209a0c4000ed5cab4747c6209a0c4000ed5c9b4747c6209a0c4000ed5c8b4747c6209a0c4000ed5c834747c6209a0c4000ed5c7b4747c6209a0c4000ed5c734747c6209a0c4000ed5c6b4747c6209a0c4 else 0xed5a3a8d4926209a0c4000ed5a3a8d4906209a0c4000ed5a3a8d4886209a0c4000ed5a3a8d4846209a0c4000ed5a3a8d4806209a0c4000ed5a3a8d47e6209a0c4000ed5d136d47c6209a0c4000ed5d135f47c6209a0c4000fb1dab4747c6209a0c4000f35dab4747c6209a0c4000f31dab4747c6209a0c4000ed5d134747c6209a0c4000ec9d134747c6209a0c4000eb1d134747c6209a0c4000ed5d0b4747c6209a0c4000ed5d034747c6209a0c4)) else (if t < 109 then (if t < 108 then 0xed5a3b1e51a6209a0c4000fe19231451a6209a0c4000ed5a3b1351a6209a0c4000ed59231351a6209a0c4000d1d9231351a6209a0c40000019231351a6209a0c4000ed5a3b0051a6209a0c4000ed5a3afe51a6209a0c4000ed5a3afd51a6209a0c4000ed5922fd51a6209a0c4000ed5a3acc51a6209a0c4000ed5922cc51a6209a0c4000ed5a3aac51a6209a0c4000ed5922ac51a6209a0c4000ed5a3a8d4966209a0c4000ed5d13474926209a0c4 else 0xed5a3a8d47c6649a0c4000ed5a3a3e4146649a0c4000ed5d134747c6589a0c4000ed5a3a8d47c6549a0c4000ed5a3b1147c6489a0c4000ed5d134747c63c9a0c4000ed5a3a8d47c6389a0c4000ed5d134747c6349a0c4000ed5a3a8d47c6309a0c4000ed5a3a3e4146309a0c4000ed5a3a8d47c62c9a0c4000ed5a3a8d47c6289a0c4000ed5a3a8d47c6249a0c4000ed5d13476266209a0c4000ed5c7b476266209a0c4000fe1dab476226209a0c4) else (if t < 110 then 0xed5a3b1147c7ec9a0c4000ed5a3b1147c7dc9a0c4000ed5a3b1147c78c9a0c4000ed5a3b1147c7589a0c4000ed5d134747c71c9a0c4000ed5a3a8d47c7109a0c4000ed59228d47c7109a0c4000ed5a3b1147c6fc9a0c4000001dab476226d49a0c4000ed5a3b1147c6d49a0c4000ed5d134747c6c89a0c4000ed5a3a8d47c6c49a0c4000ed59228d47c6c49a0c4000ed5a3a8d47c6bc9a0c4000ed5a3a8d47c6b49a0c4000ed5d134747c6689a0c4 else 0xed5a3b1147c8f89a0c4000ed5d13476288b89a0c4000001dab476228b89a0c4000ed5d13476228b89a0c4000001dab4756e8b89a0c4000ed5a3b1151a8b89a0c4000ed5a3b1147c8b89a0c4000ed5a3b1147c8489a0c4000fe1dab476228289a0c4000ed5a3b1147c8289a0c4000ed59231147c8289a0c4000ed5a3b0647c8289a0c4000ed5a3af847c8289a0c4000ed5a3b1145c8289a0c4000ed5a3b1147c8049a0c4000ed5a3b1147c7fc9a0c4))))))) else (if t < 167 then (if t < 139 then (if t < 125 then (if t < 118 then (if t < 114 then (if t < 112 then 0xed5a3b115ec8f89a0c4000ed5a3b115e28f89a0c4000ed5a3b115d08f89a0c4000ed5a3b115c68f89a0c4000ed5a3b115c08f89a0c4000ed5a3b115a28f89a0c4000ed5a3b115888f89a0c4000ed5a3b115808f89a0c4000ed5a3b1156e8f89a0c4000ed5a3b115548f89a0c4000ed5a3b1151a8f89a0c4000ed59231151a8f89a0c4000ed5a3b0651a8f89a0c4000ed5a3af851a8f89a0c4000ed5a3b114bc8f89a0c4000ed5a3b1149e8f89a0c4 else (if t < 113 then 0xed5d13476228f89a0c4000ed5c4b476228f89a0c4000ed5c1b476228f89a0c4000ed5c0b476228f89a0c4000ed5b73476228f89a0c4000ed5a9b476228f89a0c4000ed5a3b476228f89a0c4000001dab246228f89a0c4000ed5a3b246228f89a0c4000ed5a3b156228f89a0c4000ed5a3b146228f89a0c4000ed5a3b116228f89a0c4000ed5d134760e8f89a0c4000ed5d13476068f89a0c4000ed5a3b116048f89a0c4000ed5d13475f28f89a0c4 else 0xed5d13246288f89a0c4000ed5d13476268f89a0c4000ff9dab476228f89a0c4000feddab476228f89a0c4000fe1dab476228f89a0c4000fcddab476228f89a0c4000fbddab476228f89a0c4000f85dab476228f89a0c4000f5ddab476228f89a0c4000f45dab476228f89a0c4000f3ddab476228f89a0c4000f11dab476228f89a0c4000f05dab476228f89a0c4000ed5dab476228f89a0c4000001dab476228f89a0c4000ed5d33476228f89a0c4)) else (if t < 116 then (if t < 115 then 0xed5a3a8d47c6209a0c7000ed5a3a8d47c6209a0c6000ed5a3a8d47c6209a0c5000001dab47622bd91f0c4000001dab475ec8b8c40c4000ed5a3a8d47c780c40c4000ed59228d47c780c40c4000ed5a3a8d47c620aa8c4000ed59228d47c620aa8c4000ed5a3a8d47c6209a8c4000fe1daba268ec509a0c4000001daba268ec4c9a0c4000001fc3b568ec449a0c4000ed5d1347626a349a0c4000fe1dab47622a349a0c4000ed5d13476288f89a0c4 else 0xfbddaa8d47c6209a0d5000ed5a3a8d47c6209a0d5000ed59228d47c6209a0d5000ed5a3a3e4146209a0d5000ed5a3a8d47c6209a0d4000ed5a3a8d47c6209a0d3000ed5a3a8d47c6209a0d2000ed5a3a8d47c6209a0d1000ed59228d47c6209a0d1000ed5a3a8d47c6209a0ce000ed5a3a8d47c6209a0cd000ed5a3a8d47c6209a0cc000ed5a3a8d47c6209a0cb000ed5a3a8d47c6209a0ca000ed5a3a8d47c6209a0c9000ed5a3a8d47c6209a0c8) else (if t < 117 then 0xed5a3a8d47c6209a0e0000ed5a3a8d47c6209a0df000ed5a3a8d47c6209a0de000ed5a3a8d47c6209a0dd000ed5a3a8d47c6209a0dc000ed5a3a8d47c6209a0db000ed5a3a8d47c6209a0da000ed5a3a8d47c6209a0d9000ed5d134747c6209a0d8000ed5a3a8d47c6209a0d8000ed59228d47c6209a0d8000ed5a3a3e4146209a0d8000ed5a3a8d47c6209a0d7000ed59228d47c6209a0d7000ed5a3a8d47c6209a0d6000ed5d134747c6209a0d5 else 0xed5a3aa747c6209a0e9000ed5a3a8d47c6209a0e9000ed59228d47c6209a0e9000ed5a3a3e4146209a0e9000ed5a3a8d47c6209a0e8000ed5a3a8d47c6209a0e7000ed5a3a8d47c6209a0e6000ed5a3a8d47c6209a0e5000ed5a3a8d47c6209a0e4000ed5d134747c6209a0e3000ed5a3a8d47c6209a0e3000ed59228d47c6209a0e3000ed5a3a3e4146209a0e3000ed5a3a8d47c6209a0e2000ed5a3a8d47c6209a0e1000ed5a3a3e4146209a0e1))) else (if t < 121 then (if t < 119 then 0xed5a3a8d47c6209a0f7000ed5a3a8d47c6209a0f6000ed5a3a8d47c6209a0f5000ed5a3a8d47c6209a0f4000ed5a3a8d47c6209a0f3000ed5d134747c6209a0ef000ed5afa8d47c6209a0ef000ed5a3a8d47c6209a0ef000ed59228d47c6209a0ef000ed5a3a3e4146209a0ef000ed5a3a8d47c6209a0ee000ed5a3a8d47c6209a0ed000ed5a3a8d47c6209a0ec000ed5a3a8d47c6209a0eb000ed5a3a8d47c6209a0ea000ed5d134747c6209a0e9 else (if t < 120 then 0xed5a3a8d47c6209a10b000ed5a3ac047c6209a103000ed5a3a8d47c6209a100000ed5a3a8d47c6209a0ff000ed5a3a8d47c6209a0fe000ed5a3a8d47c6209a0fd000ed5d134747c6209a0fc000ed5a3adc47c6209a0fc000ed5b6a8d47c6209a0fc000ed5a3a8d47c6209a0fc000ed59228d47c6209a0fc000ed5a3a3e4146209a0fc000ed5a3a8d47c6209a0fb000ed5a3a8d47c6209a0fa000ed5a3a8d47c6209a0f9000ed5a3a8d47c6209a0f8 else 0xed5a3a8d47c6209a117000ed5d134747c6209a116000ed5a3a8d47c6209a116000ed59228d47c6209a116000ed5a3a3e4146209a116000ed5a3a8d47c6209a115000ed5a3a8d47c6209a114000ed5a3a8d47c6209a113000ed5a3a3e4146209a113000ed5a3a8d47c6209a112000ed5a3a8d47c6209a111000ed5a3a8d47c6209a110000ed5a3a8d47c6209a10f000ed5a3a8d47c6209a10e000ed5a3a8d47c6209a10d000ed5a3a8d47c6209a10c)) else (if t < 123 then (if t < 122 then 0xc9146a3e3ac6209a123000c9146a3e3105789a123000c9146a3e31050c9a123000ed5a3a8d47c6209a122000ed5a3a8d47c6209a121000ed5a3a8d47c6209a120000ed5a3a8d47c6209a11f000ed5d134747c6209a11e000ed5a3a8d47c6209a11e000ed59228d47c6209a11e000ed5a3a3e4146209a11e000ed5a3a8d47c6209a11d000ed5a3a8d47c6209a11c000ed5a3a8d47c6209a11a000ed5a3a8d47c6209a119000ed5a3a8d47c6209a118 else 0xed5a3a8d47c620a0934000ed5d134747c620a0134000ed5a3a8d47c620a0134000ed59228d47c620a0134000d1d9228d47c620a01340000019228d47c620a0134000ed5a3a3e414620a0134000c9146a3e310578a0134000ed5a3a8d47c6209f934000ed5a3a8d47c6209f134000ed5a3a8d47c6209e934000ed5a3a8d47c758c412c000ed5a3a8d47c620af12c000ed5a3a8d47c620aa12c000ed5d134747c620af128000ed5a3a8d47c620af128) else (if t < 124 then 0xed5d134747c620a6134000ed5a3a8d47c620a6134000ed59228d47c620a6134000ed5a3a3e414620a6134000ed5a3a8d47c620a5134000ed5a3a8d47c620a4934000ed5a3a8d47c620a4134000ed5a3a8d47c620a3934000ed5a3a8d47c620a3134000ed5a3a8d47c620a2934000ed5a3a8d47c620a2134000ed5d134747c620a1934000ed5a3a8d47c620a1934000ed59228d47c620a1934000ed5a3a3e414620a1934000ed5a3a8d47c620a1134 else 0xed5a3a8d47c620ac134000ed5a3a8d47c620ab934000ed5d134747c620ab134000ed5a3a8d47c620ab134000ed59228d47c620ab134000ed5a3a3e414620ab134000ed5a3a8d47c620aa934000ed59228d47c620aa934000ed5a3a8d47c620aa134000ed5a3a8d47c620a9934000ed5a3a8d47c620a8934000ed5d134747c620a7934000ed5a3a8d47c620a7934000ed5a3a8d47c620a7134000ed5a3a8d47c620a6934000ed59228d47c620a6934)))) else (if t < 132 then (if t < 128 then (if t < 126 then 0xed59223e414620af134000ed5a3a8d47c60caf134000ed5a3a8d47c604af134000ed5a3a8d47c600af134000ed5a3a8d47c5fcaf134000ed5a3a8d47c5e8af134000ed5d134747c5bcaf134000c9146a3e3105bcaf134000ed5a3a8d47c620ae934000ed5a3a8d47c620ae134000ed5a3a8d47c620ad934000ed5d134747c620ad134000ed5a3a8d47c620ad134000ed59228d47c620ad134000ed5a3a3e414620ad134000ed5a3a8d47c620ac934 else (if t < 127 then 0xed5a3a7747c620af134000ed5a3a7147c620af134000ed5a3a6247c620af134000ed5a3a8d476620af134000ed5a3a8d46e620af134000ed5a3a8d468620af134000ed5a3a8d466620af134000001dab4745c620af134000ed5d134745c620af134000ed5a3a8d45c620af134000ed5a3a3e45c620af134000ed5a3a8d44a620af134000ed5a3a8d448620af134000ed5a3a3e424620af134000fe1dab47414620af134000ed5a3a3e414620af134 else 0xd8da3a8d47c620af134000ed5a328d47c620af134000ed5a028d47c620af134000ed59e28d47c620af134000ed59d28d47c620af134000ed599a8d47c620af134000ed596a8d47c620af134000fe19228d47c620af134000ed59228d47c620af134000ed5a3a8c47c620af134000ed5a3a8947c620af134000ed5a3a8447c620af134000ed5a3a8047c620af134000ed5a3a7f47c620af134000ed5a3a7d47c620af134000ed5a3a7b47c620af134)) else (if t < 130 then (if t < 129 then 0xed5a3b1351a620af134000f35dab4747c620af134000ed5d134747c620af134000ed5c7b4747c620af134000ed5b934747c620af134000ed5d132447c620af134000ed5a3b1147c620af134000ed5a3add47c620af134000ed5a3adc47c620af134000ed5a3aa747c620af134000ed5a3a9647c620af134000ed5b6a8d47c620af134000ed5afa8d47c620af134000ed5a3a8d47c620af134000eb5a3a8d47c620af134000eb1a3a8d47c620af134 else 0xed5a3a8d47c74cbf934000ed5a3a8d47c758bd134000ed5a3a8d47c730bd134000ed5d134747c758b7934000ed5d134747c6f0b7934000c9146a3e3ac620b7934000c9146a3e378620b7934000ed5a3a8d47c620b5934000ed5a3a8d47c620b1134000ed5a3a8d47c620b0934000ed5a3a8d47c620b0134000ed5a3a8d47c620af934000ed5d13476288f8af134000001dab476228f8af134000ed5a3b1151a8f8af134000ed5a3b1147c828af134) else (if t < 131 then 0xed5a3a8d47c690c4134000ed59228d47c690c4134000ed5d134747c68cc4134000ed5a3a8d47c68cc4134000ed59228d47c68cc4134000ed5a3a3e41468cc4134000ed5a3a8d47c688c4134000ed5a3a8d47c684c4134000ed5a3a8d47c680c4134000ed5a3a8d47c67cc4134000ed5a3a8d47c678c4134000ed59228d47c678c4134000ed5a3a8d47c654c4134000ed5a3a8d47c758c0934000ed5a3a8d47c750c0934000ed5a3a8d47c758bf934 else 0xed5a3a3e4146e4c4134000c9146a3e3ac6e4c4134000ed5a3a8d47c6e0c4134000ed5a3a8d47c6ccc4134000ed5a3a8d47c6b0c4134000ed5a3a8d47c6acc4134000ed5a3a8d47c6a8c4134000ed5a3a8d47c6a4c4134000ed5a3a8d47c6a0c4134000ed5a3a8d47c69cc4134000ed5d134747c698c4134000ed5b934747c698c4134000ed5a3a8d47c698c4134000ed59228d47c698c4134000ed5a3a3e414698c4134000ed5a3a8d47c694c4134))) else (if t < 135 then (if t < 133 then 0xed5a3a8d47c704c4134000ed5a3a8d47c6f8c4134000ed5a3a8d47c6f4c4134000ed5a3b1351a6f0c4134000ed5d134747c6f0c4134000ed5c7b4747c6f0c4134000ed5a3a8d47c6f0c4134000ed59228d47c6f0c4134000ed5a3a3e4146f0c4134000ed5a3a8d47c6ecc4134000ed5a3a8d47c6e8c4134000ed5d134747c6e4c4134000ed5a3a8d47c6e4c4134000ed59228d47c6e4c4134000d1d9228d47c6e4c41340000019228d47c6e4c4134 else (if t < 134 then 0xed5a3a8d47c734c4134000ed5a3a8d47c730c4134000ed5a3a8d47c72cc4134000ed5a3a8d47c728c4134000ed5a3a8d47c720c4134000ed5d134747c71cc4134000ed5a3a8d47c71cc4134000ed59228d47c71cc4134000ed5a3a3e41471cc4134000ed5d134747c714c4134000ed5a3a8d47c714c4134000ed59228d47c714c4134000ed5a3a3e414714c4134000ed5a3a8d47c710c4134000ed59228d47c710c4134000ed5a3a8d47c708c4134 else 0xed5d134745c758c4134000ed5a3a8d45c758c4134000ed5a3a3e45c758c4134000ed5a3a8d448758c4134000ed5a3a3e424758c4134000fe1dab47414758c4134000ed5a3a3e414758c4134000ed59223e414758c4134000ed5a3a8d47c754c4134000ed5a3a8d47c750c4134000ed5a3a8d47c74cc4134000ed5a3a8d47c748c4134000ed5a3a8d47c744c4134000ed5a3a8d47c740c4134000ed5a3a8d47c73cc4134000ed5a3a8d47c738c4134)) else (if t < 137 then (if t < 136 then 0xed599a8d47c758c4134000ed596a8d47c758c4134000fe19228d47c758c4134000ed59228d47c758c4134000ed5a3a8947c758c4134000ed5a3a8447c758c4134000ed5a3a7f47c758c4134000ed5a3a7b47c758c4134000ed5a3a7747c758c4134000ed5a3a7247c758c4134000ed5a3a7147c758c4134000ed5a3a6247c758c4134000ed5a3a8d46e758c4134000ed5a3a8d466758c4134000ed5a3a8d462758c4134000001dab4745c758c4134 else 0xed5b934747c758c4134000ed5d132447c758c4134000ed5a3b1147c758c4134000ed5a3adc47c758c4134000ed5a3aa747c758c4134000ed5a3a9647c758c4134000ed5b6a8d47c758c4134000ed5afa8d47c758c4134000ed5a3a8d47c758c4134000eb1a3a8d47c758c4134000d95a3a8d47c758c4134000d8da3a8d47c758c4134000ed5a2a8d47c758c4134000ed5a028d47c758c4134000ed59e28d47c758c4134000ed59d28d47c758c4134) else (if t < 138 then 0xed5a3a8d47c7c0c4134000ed5a3a8d47c7bcc4134000ed5a3a8d47c7b0c4134000ed5a3a8d47c7acc4134000ed5a3a8d47c7a8c4134000ed5a3a8d47c79cc4134000ed5a3a8d47c798c4134000ed5a3a8d47c794c4134000ed5a3a8d47c790c4134000ed5a3a8d47c770c4134000ed5a3a8d47c768c4134000ed5a3a8d47c764c4134000ed5a3b1351a758c4134000f35dab4747c758c4134000ed5d134747c758c4134000ed5c7b4747c758c4134 else 0xed5a3ac047c828c4134000ed5922c047c828c4134000ed5a3abf47c828c4134000ed5a3abb47c828c4134000ed5a3ab047c828c4134000ed5a3aae47c828c4134000ed5a3a5647c828c4134000ed5a3a5547c828c4134000ed5d134747c7d4c4134000ed5a3a8d47c7d4c4134000ed59228d47c7d4c4134000ed5a3a3e4147d4c4134000ed5a3a8d47c7d0c4134000ed5a3a8d47c7ccc4134000ed5a3a8d47c7c8c4134000ed5a3a8d47c7c4c4134))))) else (if t < 153 then (if t < 146 then (if t < 142 then (if t < 140 then 0xed5a3ab051a8f8c4134000ed5a3aae51a8f8c4134000ed5a3ac34f68f8c4134000ed5a3ac04e28f8c4134000ed5a3a8d4ac8f8c4134000ed5a3a8d4aa8f8c4134000001dab4762a8b8c4134000001dab4759e8b8c4134000ed5d134759e8b8c4134000ed5a3acf51a8b8c4134000ed5a3acf47c8b8c4134000ed5a3ac851a890c4134000ed5a3ac147c848c4134000fe1dab47580828c4134000f85dab4747c828c4134000ed5a3aec47c828c4134 else (if t < 141 then 0x1dab4751a8f8ca934000ed5a3af651a8f8ca934000f85dab476228f8c4134000ed5d134759e8f8c4134000ed5d13475808f8c4134000ed5a3b115808f8c4134000f85dab4751a8f8c4134000ed5a3aec51a8f8c4134000ed5a3acf51a8f8c4134000ed5a3ac851a8f8c4134000ed5a3ac351a8f8c4134000ed5a3ac151a8f8c4134000ed5a3ac051a8f8c4134000ed5922c051a8f8c4134000ed5a3abf51a8f8c4134000ed5a3abb51a8f8c4134 else 0xed5d13476288f8eb134000001dab476228f8eb134000ed5b634751a8f8eb134000ed5b034751a8f8eb134000ed5b632451a8f8eb134000ed5a3b1751a8f8eb134000ed5a3b1151a8f8eb134000ed5a3afb51a8f8eb134000ed5a3b1147c828eb134000001daba268e8f8e3934000f5ddab4751a8f8e3934000ed5d134751a8f8e3934000ed5b734751a8f8e2934000001dab4751a8f8e2134000001dab2451a8f8e2134000ed5a3b2451a8f8e2134)) else (if t < 144 then (if t < 143 then 0xfb9dab4751a8f8c415e000ed5d2b4751a8f8c415e000fb9dab2451a8f8c415e000ff9dab4751a8f8c415a000fbddab4751a8f8c4156000001dab4751a8f8c4155000001dab2451a8f8c4155000ed5a3b2451a8f8c4155000001f0bb568ec451f134000001dab4762ac451f134000001dab47622b011f134000f85dab47622a351f134000ed5a3b11580a351f134000f85dab476228f905134000ed5a3b115808f905134000ed5d136e68e8f8eb134 else 0x76ad1d46a3e3104d06200c76ad1d46a3e3104d06200b76ad1d1f20a3104d06200b76ad1d46a3e3104d06200a76ad1d46a3e3104d03900a76ad1d46a3e3104d06200976ad1d46a3e3104d06200876ad1d46a3e3104d06200776ad1d46a3e3104d03900776ad1d46a3e3104d06200676ad1d46a3e3104d06200576ad1d46a3e3104d06200476ad1d46a3e3104d06200376ad1d46a3e3104d06200276ad1d46a3e3104d062001000001dab475eca351f195) else (if t < 145 then 0x76ad1d46a3e3104d06201376ad1d46a3e3104d06201276ad1d46a3e3104d06201176ad1d46a3e3ac6209a01076ad1d46a3e3105789a01076ae89a3a3e3104d06201076ad1d4b23e3104d06201076ad1d46a3e3104d06201076ac9146a3e3104d06201076ad1d1f20a3104d06201076ad1d46a3e3104d04901076ad1d46a3e3104d03901076ad1d46a3e3104d06200f76ad1d46a3e3104d06200e76ad1d46a3e3104d04900e76ad1d46a3e3104d06200d else 0x76ad1d46a3e3104d06201d76ad1d46a3e3104d06201c76ad1d46a3e3104d06201b76ad1d46a3e3104d06201a76ad1d46a3e3104d06201976ad1d46a3e3ac6209a01776ad1d46a3e3105789a01776ae89a3a3e3104d06201776ad1d46a3e3104d06201776ac9146a3e3104d06201776ad1d1f20a3104d06201776ad1d46a3e3104d04901776ad1d46a3e3104d03901776ad1d46a3e3104d06201576ad1d46a3e3104d04901576ad1d46a3e3104d062014))) else (if t < 149 then (if t < 147 then 0x76ad1d46a3e3104d06202376ad1d46a3e3104d06202276ad1d46a3e3ac6209a02176ad1d46a3e3105789a02176ad1d46a3e3104d07182176ae89a3a3e3104d06202176ad1d46a3e3104d06202176ac9146a3e3104d06202176ad1d1f20a3104d06202176ad1d46a3e3104d04902176ad1d46a3e3104d03902176ad1d46a3e3104d06202076ad1d1f20a3104d06202076ad1d46a3e3104d06201f000ed5a3a3e3104d06201e76ad1d46a3e3104d06201e else (if t < 148 then 0x76ad1d46a3e3104d06202776ad1d46a3e3ac6209a02676ad1d46a3e3105789a02676ad1d46a3e3104d07482676ae89a3a3e3104d06202676ad1d53a3e3104d06202676ad1d46a3e3104d06202676ac9146a3e3104d062026000ed5a3a0a3104d06202676ad1d46a0a3104d06202676ad1d1f20a3104d06202676ad1d46a3e2de4d06202676ad1d46a3e3104d04902676ad1d46a3e3104d03902676ad1d46a3e3104d06202576ad1d46a3e3104d062024 else 0x76ad1d1f20a3104d06202e000d1d1f20a3104d06202e000d1d469b53104d06202e000d1d1f1923104d06202e76ad1d46a3e3104d04902e000d1d46a3e3104d04902e76ad1d46a3e3104d03902e000d1d46a3e3104d03902e000a351f1882683102782e76ad1d46a3e3104d06202d76ad1d46a3e3104d06202c76ad1d46a3e3104d06202b76ad1d46a3e3104d06202a76ad1d46a3e3ac6209a02976ad1d46a3e3104d06202976ad1d46a3e3104d062028)) else (if t < 151 then (if t < 150 then 0x76ad1d46a3e3ac6209a02e000d1d46a3e3ac6209a02e76ad1d46a3e3105789a02e000d1d46a3e3105789a02e76ad1d46a3e3104d07782e000d1d46a3e3104d07782e000d1d7b28d47c6206202e000d1d5ba8d47c4d06202e76ae89a3a3e3104d06202e000e89a3a3e3104d06202e76ad7d46a3e3104d06202e000d7d46a3e3104d06202e76ad1d46a3e3104d06202e000d1d46a3e3104d06202e76ac9146a3e3104d06202e000c9146a3e3104d06202e else 0x76ad1d46a3e3104d04903f76ad1d46a3e3104d03903f76ad1d46a3e3104d06203e76ad1d46a3e3104d06203d76ad1d46a3e3104d06203c76ad1d46a3e3104d06203b76ad1d46a3e3104d06203a000ed5a3a3e3104d06203976ae89a3a3e3104d06203976ad1d46a3e3104d06203976ad1d46a3e3104d062037000ed5a3af651a8f8c4032000ed5a3a8d47c6209a03276ad1d7b28d47c6209a03276ad1d46a3e3104d062032000d1d8aa8d47c6209a02e) else (if t < 152 then 0x76ad1d46a3e3105789a04076ad1d46a3e3104d062040000ed5a3a8d47c7589a03f76ad1d46a3e3ac6209a03f76ad1d46a3e3105789a03f76ad1d46a3e3104d07e03f76ad1d46a3e3c64d06203f76ad1d46a3e3ac4d06203f76ae89a3a3e3104d06203f76ad1d6e23e3104d06203f76adb546a3e3104d06203f76ad1d46a3e3104d06203f76ac9146a3e3104d06203f76ad1d1f20a3104d06203f76ad1d46a3e2de4d06203f76ad1d46a3e2ca4d06203f else 0xed5a3a0a3104d06204976ad1d46a0a3104d06204976ad1d1f20a3104d06204976ad1d46a013104d06204976ad1d469fb3104d06204976ad1d46a3e31048c6204976ad1d46a3e3104d04904976ad1d46a3e3104d03904976ad1d46a3e3104d06204776ad1d46a3e3104d06204676ad1d1f20a3104d06204676ad1d46a3e3104d06204576ad1d46a3e3104d06204476ad1d46a3e3104d06204376ad1d46a3e3104d06204276ad1d46a3e3104d062041)))) else (if t < 160 then (if t < 156 then (if t < 154 then 0x76ad1d46a3e3104d06204e76ad1d46a3e3104d06204d000ed546a3e3104d06204c76ad1d46a3e3104d06204c76ad1d46a3e3104d06204b76ad1d46a3e3105789a04a76ad1d46a3e3104d06204a76ad1d46a3e3ac6209a04976ad1d46a3e3105789a04976ad1d46a3e3104d08f04976ad1d8a28d3104d06204976ad1d7428d3104d06204976ad1d68a8d3104d06204976ae89a3a3e3104d06204976ad1d46a3e3104d06204976ac9146a3e3104d062049 else (if t < 155 then 0x76ad1d46a3e3105309a04f000ed57b28d47c6206204f000ed55ba8d47c4d06204f000ed5d123e3104d06204f76ae89a3a3e3104d06204f000ed546a3e3104d06204f76ad1d46a3e3104d06204f76ac9146a3e3104d06204f000ed51f20a3104d06204f76ad1d1f20a3104d06204f000ed5469b53104d06204f000ed51f1923104d06204f000ed546a3e3104d04904f76ad1d46a3e3104d04904f000ed546a3e3104d03904f76ad1d46a3e3104d03904f else 0x76ad1d46a3e3104d06205776ad1d46a3e3104d06205676ad1d46a3e3104d06205576ad1d46a3e3104d03905576ad1d46a3e3104d06205476ad1d46a3e3104d06205376ad1d46a3e3104d062052000ed546a3e3104d06205176ad1d46a3e3104d06205176ac9146a3e3104d062051000ed58aa8d47c6209a04f000ed546a3e3ac6209a04f76ad1d46a3e3ac6209a04f000ed546a3e3105789a04f76ad1d46a3e3105789a04f000ed546a3e3105309a04f)) else (if t < 158 then (if t < 157 then 0x76ad1d46a3e3104d04905d76ad1d46a3e3104d06205c76ad1d46a3e3104d03905c76ad1d46a3e3104d06205b76ae89a3a3e3104d06205a76ad1d46a3e3104d06205a76ad1d46a3e3ac6209a05976ad1d46a3e3105789a05976ae89a3a3e3104d06205976ad1d46a3e3104d06205976ac9146a3e3104d06205976ad1d1f20a3104d06205976ad1d46a3e3104d04905976ad1d46a3e3104d03905976ad1d46a3e3104d06205876ad1d46a3e3104d049058 else 0x76ad1d46a3e3104d04906376ad1d46a3e3104d03906376ad1d46a3e3104d06206276ac9146a3e3104d06206276ad1d46a3e3104d06206176ad1d46a3e3104d06206076ad1d46a3e3104d06205f76ad1d46a3e3ac6209a05e76ad1d46a3e3105789a05e76ae89a3a3e3104d06205e76ad1d46a3e3104d06205e76ac9146a3e3104d06205e76ad1d1f20a3104d06205e76ad1d46a3e3104d04905e76ad1d46a3e3104d03905e76ad1d46a3e3104d06205d) else (if t < 159 then 0x76ad1d9228d47c6209a06b76ad1d46a3e3104d06206b76ac9146a3e3104d06206b76ad1d46a3e3104d04906b76ad1d46a3e3104d03906b76ad1d46a3e3104d06206876ad1d46a3e3ac6209a06576ad1d46a3e3104d06206576ad1d46a3e3104d06206476ad1d46a3e3ac6209a06376ad1d46a3e3105789a06376ad1d46a3e3104d06c06376ae89a3a3e3104d06206376ad1d46a3e3104d06206376ac9146a3e3104d06206376ad1d1f20a3104d062063 else 0x76ad1d46a3e3106209a07276ad1d46a3e3105bc9a07276ad1d46a3e3105949a07276ad1d46a3e3105789a07276ad1d46a3e3105589a07276ad1d46a3e3104d09a07276ad1d46a3e3104d09187276ad1d46a3e3104d08187276ae89a3a3e3104d06207276ad1d46a3e3104d06207276ac9146a3e3104d06207276ad1d1f20a3104d06207276ad1d46a3e3104d04907276ad1d46a3e3104d039072000ed5a3a8d47c6209a06b000ed59228d47c6209a06b))) else (if t < 163 then (if t < 161 then 0x76ad1d5528d47c6209a07276ad1d46a8d47c6209a07276ad1d46a5e47c6209a07276ad1d46a4f47c6209a07276ad1d46a3e47c6209a072000ed5a3a3e4146209a07276ad1d46a3e4146209a07276ad1d46a3e4026209a07276ad1d46a3e3f66209a07276ad1d46a3e3c66209a07276ad1d46a3e3ac6209a07276ad1d46a3e38a6209a072000ed5a3a8d36a6209a07276ad1d46a3e36a6209a072000ed5a3a3e3246209a07276ad1d46a3e3246209a072 else (if t < 162 then 0x76ad4da3a8d47c6209a07276ad3da3a8d47c6209a07276ad1da3a8d47c6209a072000ed59228d47c6209a07276ad1d9228d47c6209a07276ad1d8c28d47c6209a07276ad1d8aa8d47c6209a07276ad1d8a28d47c6209a07276ad1d7b28d47c6209a07276ad1d7428d47c6209a07276ad1d71a8d47c6209a07276ad1d68a8d47c6209a07276ad1d6828d47c6209a07276ad1d6228d47c6209a07276ad1d5f28d47c6209a07276ad1d5ba8d47c6209a072 else 0xed5a3af651a8f8c4072000ed5a3ab751a8f89a072000ed5d134747c6209a0727fced5a3a8d47c6209a0727f0ed5a3a8d47c6209a0727deed5a3a8d47c6209a0727aeed5a3a8d47c6209a0727a2ed5a3a8d47c6209a072788ed5a3a8d47c6209a072782ed5a3a8d47c6209a07276aed5a3a8d47c6209a072000ed5a3a8d47c6209a07276ae89a3a8d47c6209a07276ae25a3a8d47c6209a07276ae0da3a8d47c6209a07276adb9a3a8d47c6209a072)) else (if t < 165 then (if t < 164 then 0x76ad1d46a3e3104d08189276ae89a3a3e3104d06209276ad1d46a3e3104d06209276ac9146a3e3104d06209276ad1d1f20a3104d06209276ad1d46a3e3104d0490927aeed5a3a8d47c6209a08b000ed5a3a8d47c6209a08b76ad1d46a3e3104d06208b7a2ed5a3a8d47c6209a082000ed5a3a8d47c6209a08276ad1d46a3e3104d062082000ed5a3ab751a8f89a079000ed5a3a8d47c6209a07976ad1d5ba8d47c6209a07976ad1d46a3e3104d062079 else 0x76ad1d46a3e4026209a09276ad1d46a3e3f66209a09276ad1d46a3e3c66209a09276ad1d46a3e3ac6209a09276ad1d46a3e38e6209a092000ed5a3a8d36a6209a09276ad1d46a3e36a6209a092000ed5a3a3e3246209a09276ad1d46a3e3246209a09276ad1d46a3e3106209a09276ad1d46a3e3105bc9a09276ad1d46a3e3105949a09276ad1d46a3e3105789a09276ad1d46a3e3105689a09276ad1d46a3e3104d09a09276ad1d46a3e3104d091892) else (if t < 166 then 0x76ad1d8a28d47c6209a09276ad1d7b28d47c6209a09276ad1d7428d47c6209a09276ad1d71a8d47c6209a09276ad1d68a8d47c6209a09276ad1d66a8d47c6209a09276ad1d6228d47c6209a09276ad1d6128d47c6209a09276ad1d5ba8d47c6209a09276ad1d5528d47c6209a09276ad1d46a8d47c6209a09276ad1d46a5e47c6209a09276ad1d46a4f47c6209a09276ad1d46a3e47c6209a092000ed5a3a3e4146209a09276ad1d46a3e4146209a092 else 0x7a2ed5a3a8d47c6209a092788ed5a3a8d47c6209a092782ed5a3a8d47c6209a09277eed5a3a8d47c6209a09276aed5a3a8d47c6209a092000ed5a3a8d47c6209a09276ae89a3a8d47c6209a09276ae25a3a8d47c6209a09276ae0da3a8d47c6209a09276adb9a3a8d47c6209a09276ad4da3a8d47c6209a09276ad1da3a8d47c6209a092000ed59228d47c6209a09276ad1d9228d47c6209a09276ad1d8b28d47c6209a09276ad1d8aa8d47c6209a092)))))) else (if t < 195 then (if t < 181 then (if t < 174 then (if t < 170 then (if t < 168 then 0x782ed5a3a8d47c6209a0ac000ed5a3a8d47c6209a0ac76ad1d46a3e3104d0620ac000ed5a3a8d47c6209a0a776adb9a3a8d47c6209a0a776ad1d46a3e3104d0620a7000ed5a3a8d47c6209a0a176ae25a3a8d47c6209a0a176ad1d46a3e3104d0620a1000ed5a3af651a8f8c4092000ed5a3ab751a8f89a092000ed5d134747c6209a0927fced5a3a8d47c6209a0927f0ed5a3a8d47c6209a0927deed5a3a8d47c6209a0927aeed5a3a8d47c6209a092 else (if t < 169 then 0x76ae89a3a3e3104d0620c476ad1d46a3e3104d0620c476ac9146a3e3104d0620c476ad1d1f20a3104d0620c47deed5a3a8d47c6209a0bf000ed5a3a8d47c6209a0bf76ad1d46a3e3104d0620bf7f0ed5a3a8d47c6209a0ba000ed5a3a8d47c6209a0ba76ad1d46a3e3104d0620ba7fced5a3a8d47c6209a0b7000ed5a3a8d47c6209a0b776ad1d46a3e3104d0620b7000ed5a3a8d47c6209a0ae76ae0da3a8d47c6209a0ae76ad1d46a3e3104d0620ae else 0x76ac9146a3e3104d0818c476ad1d2f23e3104d0818c476ad1d27a3e3104d0818c476ad1d1f20a3104d0818c476ad1d46a3e3104d0810c476ad1d46a3e3104d0808c476ad1d46a3e3104d07e0c476ad1d46a3e3104d0790c476ad1d46a3e3104d0788c476ad1d46a3e3104d0780c476ad1d46a3e3104d0778c476ad1d46a3e3104d0748c476ad1d46a3e3104d0718c476ad1d46a3e3104d06c0c476ad1d46a3e3104d06a8c476ad1d46a3e3104d0678c4)) else (if t < 172 then (if t < 171 then 0x68ec9146a3e3104d0918c4000c9146a3e3104d0918c476ad1d1f20a3104d0918c476ad1d46a3e3104d08f0c476ad1d46a3e3104d08b0c476ad1d46a3e3104d0850c476ad1d46a3e3104d0848c476ad1d46a3e3104d0840c476ad1d46a3e3104d0838c476ad1d46a3e3104d0830c476ad1d46a3e3104d0828c476ad1d46a3e3104d0820c476ae89a3a3e3104d0818c476ad1d71a3e3104d0818c476ad1d6223e3104d0818c476ad1d46a3e3104d0818c4 else 0x76ae89a3a3e3104d09a0c476ad1d46a3e3104d09a0c476ac9146a3e3104d09a0c476ad1d1f20a3104d09a0c47f0ed5a3a8d47c620960c4000ed5a3a8d47c620960c476ad1d46a3e3104d0960c476ae89a3a3e3104d0940c476ad1d46a3e3104d0940c476ad1d46a3e3104d0938c476ad1d46a3e3104d0930c476ad1d46a3e3104d0928c476ad1d46a3e3104d0920c476ae89a3a3e3104d0918c476ad1d46a3e3104d0918c476ac9146a3e3104d0918c4) else (if t < 173 then 0x76ae89a3a3e3105789a0c476ad1d46a3e3105789a0c476ac9146a3e3105789a0c476ad1d1f20a3105789a0c476ad1d46a3e3105689a0c476ad1d46a3e3105589a0c476ad1d46a3e3105309a0c476ad1d46a3e31050c9a0c476ad1d46a3e3105009a0c476ad1d46a3e3104f09a0c476ad1d46a3e3104ec9a0c476ad1d46a3e3104e89a0c476ad1d46a3e3104e49a0c476ad1d46a3e3104e09a0c476ad1d46a3e3104dc9a0c476ad1d46a3e3104d89a0c4 else 0x76ad1d46a3e3105b89a0c476ad1d46a3e3105b49a0c476ad1d46a3e3105b09a0c476ad1d46a3e3105a89a0c476ad1d46a3e3105a49a0c476ad1d46a3e3105a09a0c476ad1d46a3e31059c9a0c476ad1d46a3e3105989a0c476ae89a3a3e3105949a0c476adc9a3a3e3105949a0c476ad1d46a3e3105949a0c476ac9146a3e3105949a0c476ad1d1f20a3105949a0c476ad1d46a3e3105909a0c476ad1d46a3e31058c9a0c476ac9146a3e31058c9a0c4))) else (if t < 177 then (if t < 175 then 0x76ad1d46a3e3105dc9a0c476ad1d46a3e3105d89a0c476ad1d46a3e3105d49a0c476ad1d46a3e3105c89a0c476ad1d46a3e3105c49a0c476ad1d46a3e3105c09a0c4000ed5d134747c5bc9a0c476ae89a3a8d47c5bc9a0c476ad1d89a8d3105bc9a0c476ae89a3a3e3105bc9a0c476ae3da3a3e3105bc9a0c476ad1d46a3e3105bc9a0c476ac9146a3e3105bc9a0c468ec9146a3e3105bc9a0c4000c9146a3e3105bc9a0c476ad1d1f20a3105bc9a0c4 else (if t < 176 then 0x76ad1d46a3e3206209a0c476ad1d46a3e31e6209a0c476ad1d46a3e31a6209a0c476ae89a3a3e3106209a0c476ad1d46a3e3106209a0c476ac9146a3e3106209a0c476ad1d1f20a3106209a0c47fced5a3a8d47c6049a0c4000ed5a3a8d47c6049a0c476ad1d46a3e3106049a0c47deed5a3a8d47c5fc9a0c4000ed5a3a8d47c5fc9a0c476ad1d46a3e3105fc9a0c47f0ed5a3a8d47c5e89a0c4000ed5a3a8d47c5e89a0c476ad1d46a3e3105e89a0c4 else 0x76ad1d46a3e33a6209a0c476ad1d46a3e3386209a0c476ad1d46a3e3366209a0c476ad1d46a3e3346209a0c476ad1d46a3e3306209a0c476ad1d46a3e32e6209a0c4000ed5a3a3e32c6209a0c476ad1d46a3e32c6209a0c4000ed5a3a3e3246209a0c476ae89a3a3e3246209a0c4000ed59223e3246209a0c476ad1d46a3e3246209a0c476ac9146a3e3246209a0c476ad1d1f20a3246209a0c4000ed5a39b53246209a0c476ad1d46a3e3226209a0c4)) else (if t < 179 then (if t < 178 then 0xf35dab4736a6209a0c4000ed5d134736a6209a0c4000ed5a3a8d36a6209a0c4000ed59228d36a6209a0c479aed5a3a3e36a6209a0c476ae89a3a3e36a6209a0c476ad1d46a3e36a6209a0c476ac9146a3e36a6209a0c4000ed5a3a0a36a6209a0c476ad1d1f20a36a6209a0c476ad1d46a3e3686209a0c476ad1d46a3e3646209a0c476ad1d46a3e3606209a0c476ad1d46a3e35c6209a0c476ad1d46a3e34c6209a0c476ad1d46a3e3466209a0c4 else 0x76ad1d46a3e3ba6209a0c476ad1d46a3e3b66209a0c476ad1d46a3e3ae6209a0c476ae89a3a3e3ac6209a0c476ad1d46a3e3ac6209a0c476ac9146a3e3ac6209a0c476ad1d1f20a3ac6209a0c476ad1d46a3e38e6209a0c476ad1d46a3e38a6209a0c476ad1d46a3e3806209a0c4000ed5a3a3e37e6209a0c476ad1d46a3e37e6209a0c476ad1d1f20a37e6209a0c476ad1d46a3e3786209a0c476ad1d46a3e3726209a0c476ad1d46a3e36e6209a0c4) else (if t < 180 then 0x76ad1d46a3e3f06209a0c476ad1d46a3e3ee6209a0c476ad1d1f20a3ee6209a0c476ad1d46a3e3ec6209a0c476ad1d46a3e3ea6209a0c476ad1d46a3e3da6209a0c476ad1d46a3e3d26209a0c476ad1d46a3e3d06209a0c476ae89a3a3e3c66209a0c476ad1d46a3e3c66209a0c476ac9146a3e3c66209a0c476ad1d1f20a3c66209a0c476ad1d46a3e3c46209a0c476ad1d46a3e3c26209a0c476ad1d46a3e3be6209a0c476ad1d46a3e3bc6209a0c4 else 0x76ad1d46a3e4046209a0c476ae89a3a3e4026209a0c476ad1d46a3e4026209a0c476ac9146a3e4026209a0c476ad1d1f20a4026209a0c476ad1d46a3e3fe6209a0c476ad1d1f20a3fe6209a0c476ad1d46a3e3fc6209a0c476ad1d46a3e3fa6209a0c476ad1d46a3e3f86209a0c476ae89a3a3e3f66209a0c476ad1d46a3e3f66209a0c476ac9146a3e3f66209a0c476ad1d1f20a3f66209a0c476ad1d46a3e3f26209a0c476ac9146a3e3f26209a0c4)))) else (if t < 188 then (if t < 184 then (if t < 182 then 0x76ad1d7023e4146209a0c476ad1d68a3e4146209a0c476ad1d6223e4146209a0c476ad1d6023e4146209a0c476ad1d5ba3e4146209a0c476ad1d5523e4146209a0c476ad1d46a3e4146209a0c476ac9146a3e4146209a0c476ad1d2f23e4146209a0c476ad1d27a3e4146209a0c476ad1d1f23e4146209a0c476ad1d1f20a4146209a0c476ad1d46a3e40e6209a0c476ad1d46a3e40c6209a0c476ad1d46a3e40a6209a0c476ad1d46a3e4066209a0c4 else (if t < 183 then 0xed5a3a3e4146209a0c476ae89a3a3e4146209a0c476ae25a3a3e4146209a0c476ae0da3a3e4146209a0c476ae05a3a3e4146209a0c476adb9a3a3e4146209a0c476ad4da3a3e4146209a0c476ad1da3a3e4146209a0c4000ed59223e4146209a0c476ad1d9223e4146209a0c476ad1d8aa3e4146209a0c476ad1d8a23e4146209a0c476ad1d88a3e4146209a0c476ad1d7b23e4146209a0c476ad1d7423e4146209a0c476ad1d71a3e4146209a0c4 else 0x76ad1d46a3e4306209a0c476ad1d46a3e42a6209a0c4000ed5a3a3e4246209a0c476ad1d8a23e4246209a0c476ad1d46a3e4246209a0c4000fe1dab474146209a0c47f0ed5a3a8d4146209a0c47fced5a3a3e4146209a0c47f0ed5a3a3e4146209a0c47deed5a3a3e4146209a0c47aeed5a3a3e4146209a0c47a2ed5a3a3e4146209a0c479eed5a3a3e4146209a0c4788ed5a3a3e4146209a0c4782ed5a3a3e4146209a0c476aed5a3a3e4146209a0c4)) else (if t < 186 then (if t < 185 then 0x7deed5a3a8d4666209a0c4000ed5a3a8d4666209a0c476ad1d46a3e4666209a0c4000001dab4745c6209a0c4000ed5d134745c6209a0c4000ed5a3a8d45c6209a0c476ae89a3a8d45c6209a0c4000ed5a3a3e45c6209a0c476ae89a3a3e45c6209a0c476ad1d46a3e45c6209a0c476ad1d46a3e44c6209a0c4000ed5a3a8d4486209a0c476ad1d71a8d4486209a0c476ad1d46a3e4486209a0c476ad1d46a3e4366209a0c476ad1d46a3e4346209a0c4 else 0x76ae89a3a4f47c6209a0c476ad1d46a4f47c6209a0c476ac9146a4f47c6209a0c476ad1d46a4e47c6209a0c476ac9146a4e47c6209a0c476ad1d46a4d47c6209a0c476ad1d46a4c47c6209a0c476ad1d46a4547c6209a0c476ad1d46a4347c6209a0c476ad1d46a4147c6209a0c476ae89a3a3e47c6209a0c476ad1d46a3e47c6209a0c476ac9146a3e47c6209a0c47fced5a3a8d46e6209a0c4000ed5a3a8d46e6209a0c476ad1d46a3e46e6209a0c4) else (if t < 187 then 0x76ad1d46a6147c6209a0c476ad1d46a6047c6209a0c476ad1d46a5f47c6209a0c476ae89a3a5e47c6209a0c476ad1d46a5e47c6209a0c476ac9146a5e47c6209a0c476ad1d46a5d47c6209a0c476ad1d46a5b47c6209a0c476ad1d46a5947c6209a0c476ad1d46a5847c6209a0c476ad1d46a5747c6209a0c476ad1d46a5447c6209a0c476ad1d46a5347c6209a0c476ad1d46a5247c6209a0c476ad1d46a5147c6209a0c476ad1d46a5047c6209a0c4 else 0x7deed5a3a7f47c6209a0c4000ed5a3a7f47c6209a0c476ad1d46a7f47c6209a0c4000ed5a3a7b47c6209a0c476ad1d7427b47c6209a0c476ad1d46a7b47c6209a0c4000ed5a3a7747c6209a0c476ae25a3a7747c6209a0c476ad1d46a7747c6209a0c4000ed5a3a7147c6209a0c476ad1d68a7147c6209a0c476ad1d46a7147c6209a0c476ad1d46a6847c6209a0c4000ed5a3a6247c6209a0c476ad1d5ba6247c6209a0c476ad1d46a6247c6209a0c4))) else (if t < 191 then (if t < 189 then 0x76ad1d5128d47c6209a0c476ad1d50a8d47c6209a0c476ad1d4f28d47c6209a0c476ad1d4e28d47c6209a0c476ad1d4da8d47c6209a0c476ad1d4ca8d47c6209a0c476ad1d4ba8d47c6209a0c476ad1d4b28d47c6209a0c476ad1d46a8d47c6209a0c476ac9146a8d47c6209a0c47fced5a3a8947c6209a0c4000ed5a3a8947c6209a0c476ad1d46a8947c6209a0c47f0ed5a3a8447c6209a0c4000ed5a3a8447c6209a0c476ad1d46a8447c6209a0c4 else (if t < 190 then 0x76ad1d5ba8d47c6209a0c476ac915ba8d47c6209a0c476ad1d5b28d47c6209a0c476ad1d5a28d47c6209a0c476ad1d5928d47c6209a0c476ad1d58a8d47c6209a0c476ad1d57a8d47c6209a0c476ad1d56a8d47c6209a0c476ad1d55a8d47c6209a0c476ad1d5528d47c6209a0c476ac915528d47c6209a0c476ad1d54a8d47c6209a0c476ad1d53a8d47c6209a0c476ad1d5328d47c6209a0c476ad1d52a8d47c6209a0c476ad1d5228d47c6209a0c4 else 0x76ad1d6aa8d47c6209a0c476ad1d6a28d47c6209a0c476ad1d69a8d47c6209a0c476ad1d6928d47c6209a0c476ad1d68a8d47c6209a0c476ac9168a8d47c6209a0c476ad1d6828d47c6209a0c476ad1d66a8d47c6209a0c476ad1d64a8d47c6209a0c476ad1d6328d47c6209a0c476ad1d6228d47c6209a0c476ac916228d47c6209a0c476ad1d6128d47c6209a0c476ad1d6028d47c6209a0c476ad1d5f28d47c6209a0c476ad1d5c28d47c6209a0c4)) else (if t < 193 then (if t < 192 then 0x76ad1d75a8d47c6209a0c476ad1d7528d47c6209a0c476ad1d74a8d47c6209a0c476ad1d7428d47c6209a0c476ac917428d47c6209a0c476ad1d73a8d47c6209a0c476ad1d7328d47c6209a0c476ad1d72a8d47c6209a0c476ad1d71a8d47c6209a0c476ac9171a8d47c6209a0c476ad1d7128d47c6209a0c476ad1d70a8d47c6209a0c476ad1d7028d47c6209a0c476ad1d6e28d47c6209a0c476ad1d6da8d47c6209a0c476ad1d6ca8d47c6209a0c4 else 0x76ad1d81a8d47c6209a0c476ad1d80a8d47c6209a0c476ad1d7fa8d47c6209a0c476ad1d7da8d47c6209a0c476ad1d7d28d47c6209a0c476ad1d7ca8d47c6209a0c476ad1d7ba8d47c6209a0c476ad1d7b28d47c6209a0c476ac917b28d47c6209a0c476ad1d7aa8d47c6209a0c476ad1d7a28d47c6209a0c476ad1d79a8d47c6209a0c476ad1d7928d47c6209a0c476ad1d7828d47c6209a0c476ad1d77a8d47c6209a0c476ad1d76a8d47c6209a0c4) else (if t < 194 then 0x76ad1d8fa8d47c6209a0c476ad1d8ea8d47c6209a0c476ad1d8e28d47c6209a0c476ad1d8d28d47c6209a0c476ad1d8ca8d47c6209a0c476ad1d8c28d47c6209a0c476ad1d8ba8d47c6209a0c476ad1d8b28d47c6209a0c476ad1d8aa8d47c6209a0c476ac918aa8d47c6209a0c476ad1d8a28d47c6209a0c476ac918a28d47c6209a0c476ad1d89a8d47c6209a0c476ad1d88a8d47c6209a0c476ad1d83a8d47c6209a0c476ad1d8228d47c6209a0c4 else 0x76aed59228d47c6209a0c4000ed59228d47c6209a0c476ae899228d47c6209a0c476ae259228d47c6209a0c476ae1d9228d47c6209a0c476ae0d9228d47c6209a0c476adfd9228d47c6209a0c476adb99228d47c6209a0c476adb19228d47c6209a0c476ad4d9228d47c6209a0c476ad459228d47c6209a0c47f0d1d9228d47c6209a0c476ad1d9228d47c6209a0c476ac919228d47c6209a0c476ad1d91a8d47c6209a0c476ad1d9028d47c6209a0c4))))) else (if t < 209 then (if t < 202 then (if t < 198 then (if t < 196 then 0x7aeed599a8d47c6209a0c4000ed599a8d47c6209a0c476ad1d99a8d47c6209a0c47a2ed596a8d47c6209a0c4000ed596a8d47c6209a0c476ad1d96a8d47c6209a0c476ad1d94a8d47c6209a0c4000fe19228d47c6209a0c47fced59228d47c6209a0c47f0ed59228d47c6209a0c47deed59228d47c6209a0c47dced59228d47c6209a0c47aeed59228d47c6209a0c47a2ed59228d47c6209a0c4788ed59228d47c6209a0c4782ed59228d47c6209a0c4 else (if t < 197 then 0x76ad45a3a8d47c6209a0c476ad41a3a8d47c6209a0c476ad3da3a8d47c6209a0c476ad39a3a8d47c6209a0c476ad31a3a8d47c6209a0c476ad29a3a8d47c6209a0c476ad1da3a8d47c6209a0c47fced5a028d47c6209a0c4000ed5a028d47c6209a0c476ad1da028d47c6209a0c4788ed59e28d47c6209a0c4000ed59e28d47c6209a0c476ad1d9e28d47c6209a0c47f0ed59d28d47c6209a0c4000ed59d28d47c6209a0c476ad1d9d28d47c6209a0c4 else 0x76adb9a3a8d47c6209a0c476adb5a3a8d47c6209a0c476adb1a3a8d47c6209a0c476ada5a3a8d47c6209a0c476ada1a3a8d47c6209a0c476ad9da3a8d47c6209a0c476ad8da3a8d47c6209a0c46dcd8da3a8d47c6209a0c4000d8da3a8d47c6209a0c476ad85a3a8d47c6209a0c476ad81a3a8d47c6209a0c476ad7da3a8d47c6209a0c476ad69a3a8d47c6209a0c476ad5da3a8d47c6209a0c476ad4da3a8d47c6209a0c476ad49a3a8d47c6209a0c4)) else (if t < 200 then (if t < 199 then 0x76ae1da3a8d47c6209a0c476ae19a3a8d47c6209a0c476ae11a3a8d47c6209a0c476ae0da3a8d47c6209a0c476ae09a3a8d47c6209a0c476ae05a3a8d47c6209a0c476adfda3a8d47c6209a0c476adf5a3a8d47c6209a0c476adeda3a8d47c6209a0c476ade9a3a8d47c6209a0c476ade5a3a8d47c6209a0c476ade1a3a8d47c6209a0c476addda3a8d47c6209a0c476add9a3a8d47c6209a0c476adc9a3a8d47c6209a0c476adbda3a8d47c6209a0c4 else 0xed5a3a8d47c6209a0c47deeb1a3a8d47c6209a0c476aeb1a3a8d47c6209a0c4000eb1a3a8d47c6209a0c476aea1a3a8d47c6209a0c476ae9da3a8d47c6209a0c476ae95a3a8d47c6209a0c476ae91a3a8d47c6209a0c476ae8da3a8d47c6209a0c476ae89a3a8d47c6209a0c476ae49a3a8d47c6209a0c476ae3da3a8d47c6209a0c476ae31a3a8d47c6209a0c476ae2da3a8d47c6209a0c476ae29a3a8d47c6209a0c476ae25a3a8d47c6209a0c4) else (if t < 201 then 0x78aed5a3a8d47c6209a0c4788ed5a3a8d47c6209a0c4786ed5a3a8d47c6209a0c4784ed5a3a8d47c6209a0c4782ed5a3a8d47c6209a0c4780ed5a3a8d47c6209a0c477eed5a3a8d47c6209a0c477ced5a3a8d47c6209a0c477aed5a3a8d47c6209a0c4778ed5a3a8d47c6209a0c4776ed5a3a8d47c6209a0c4774ed5a3a8d47c6209a0c4772ed5a3a8d47c6209a0c4770ed5a3a8d47c6209a0c476eed5a3a8d47c6209a0c476aed5a3a8d47c6209a0c4 else 0x7b2ed5a3a8d47c6209a0c47b0ed5a3a8d47c6209a0c47aeed5a3a8d47c6209a0c47aced5a3a8d47c6209a0c47aaed5a3a8d47c6209a0c47a6ed5a3a8d47c6209a0c47a4ed5a3a8d47c6209a0c47a2ed5a3a8d47c6209a0c47a0ed5a3a8d47c6209a0c479eed5a3a8d47c6209a0c479aed5a3a8d47c6209a0c4796ed5a3a8d47c6209a0c4794ed5a3a8d47c6209a0c4792ed5a3a8d47c6209a0c4790ed5a3a8d47c6209a0c478ced5a3a8d47c6209a0c4))) else (if t < 205 then (if t < 203 then 0x7f4ed5a3a8d47c6209a0c47f2ed5a3a8d47c6209a0c47f0ed5a3a8d47c6209a0c47eeed5a3a8d47c6209a0c47e8ed5a3a8d47c6209a0c47e2ed5a3a8d47c6209a0c47e0ed5a3a8d47c6209a0c47deed5a3a8d47c6209a0c47dced5a3a8d47c6209a0c47d6ed5a3a8d47c6209a0c47d4ed5a3a8d47c6209a0c47d2ed5a3a8d47c6209a0c47ceed5a3a8d47c6209a0c47cced5a3a8d47c6209a0c47caed5a3a8d47c6209a0c47c6ed5a3a8d47c6209a0c4 else (if t < 204 then 0x7deed5b728d47c6209a0c4000ed5b6a8d47c6209a0c4000ed5afa8d47c6209a0c4810ed5a3a8d47c6209a0c480eed5a3a8d47c6209a0c480ced5a3a8d47c6209a0c480aed5a3a8d47c6209a0c4808ed5a3a8d47c6209a0c4806ed5a3a8d47c6209a0c4804ed5a3a8d47c6209a0c4802ed5a3a8d47c6209a0c4800ed5a3a8d47c6209a0c47feed5a3a8d47c6209a0c47fced5a3a8d47c6209a0c47faed5a3a8d47c6209a0c47f8ed5a3a8d47c6209a0c4 else 0xed5d132447c6209a0c476ae89a3b2447c6209a0c476ae89a3b2047c6209a0c476ae89a3b1547c6209a0c476ae89a3b1447c6209a0c4000ed5a3b1147c6209a0c476ae89a3af647c6209a0c476ae89a3ae847c6209a0c476ae89a3ae347c6209a0c4000ed5a3adc47c6209a0c476ae89a3ad147c6209a0c476ae89a3ac447c6209a0c476ae89a3ab747c6209a0c476ae89a3aaa47c6209a0c4000ed5a3aa747c6209a0c4000ed5a3a9647c6209a0c4)) else (if t < 207 then (if t < 206 then 0x7a2ed5d134747c6209a0c4788ed5d134747c6209a0c4782ed5d134747c6209a0c476aed5d134747c6209a0c4000ed5d134747c6209a0c476aea1d134747c6209a0c476ae8dd134747c6209a0c476ae89d134747c6209a0c4000ed5c7b4747c6209a0c476ae89c634747c6209a0c476ae89c4b4747c6209a0c476ae89c1b4747c6209a0c4000ed5b934747c6209a0c476ae89b734747c6209a0c476ae89a9b4747c6209a0c476ae89a3b4747c6209a0c4 else 0xed5a3ab74c48f89a0c4000ed5a3b1147c8289a0c4000ed5a3ab747c8289a0c476ad1d88a8d47c8289a0c4000ed5a3ab751a6d49a0c4000ed5a3ab747c6489a0c47f0ed5a3b1451a6209a0c4000ed5a3b1351a6209a0c4000f35dab4747c6209a0c4806ed5d134747c6209a0c47fced5d134747c6209a0c47f8ed5d134747c6209a0c47f0ed5d134747c6209a0c47deed5d134747c6209a0c47caed5d134747c6209a0c47aeed5d134747c6209a0c4) else (if t < 208 then 0xed5a3a8d47c6209a0d576ad1d46a3e3105789a0d5000ed5a3af656ea351f0c4000ed5d13475ec8f8c40c4000ed5a3af651a8f8c40c4000ed5922f651a8f8c40c4000ed5a3af647c828c40c4000ed5a3af651a6d4c40c4000ed5a3af647c648c40c4000ed5d13476288f89a0c4000001dab476228f89a0c4000ed5d134756e8f89a0c476ae89a3b1451a8f89a0c4000ed5a3b1151a8f89a0c4000ed5a3ab751a8f89a0c4000ed5922b751a8f89a0c4 else 0x76ad1d46a3e3105789a13476ad1d46a3e3ac6209a12376ad1d46a3e3105789a12376ad1d46a3e31050c9a123000ed5a3a8d47c6209a11e000ed5a3a8d47c6209a11676ad1d46a3e3105789a10576ad1d46a3e3ac6209a10376ad1d46a3e3105789a10376ad1d46a3e3104d08b103000ed5a3a8d47c6209a0fc76ad1d46a3e3ac6209a0f1000ed5a3a8d47c6209a0ef000ed5a3a8d47c6209a0e9000ed5a3a8d47c6209a0e3000ed5a3a8d47c6209a0d8)))) else (if t < 216 then (if t < 212 then (if t < 210 then 0x76ad1d46a3e3ac620af134000ed5a3a8d36a620af13476ad1d46a3e36a620af134000ed5a3a3e324620af13476ad1d46a3e324620af13476ad1d46a3e310620af13476ad1d46a3e3105bcaf13476ad1d46a3e310594af13476ad1d46a3e310578af134000ed5a3a8d47c620ad134000ed5a3a8d47c620ab134000ed5a3a8d47c620a6134000ed5a3a8d47c620a1934000ed5a3a8d47c620a013476ad1d46a3e310578a013476ad1d46a3e3ac6209a134 else (if t < 211 then 0x76ad1d7428d47c620af13476ad1d71a8d47c620af13476ad1d68a8d47c620af13476ad1d6228d47c620af13476ad1d5ba8d47c620af13476ad1d5528d47c620af13476ad1d46a8d47c620af13476ad1d46a5e47c620af13476ad1d46a4f47c620af13476ad1d46a3e47c620af134000ed5a3a3e414620af13476ad1d46a3e414620af13476ad1d46a3e402620af13476ad1d46a3e3f6620af13476ad1d46a3e3ea620af13476ad1d46a3e3c6620af134 else 0x76aed5a3a8d47c620af134000ed5a3a8d47c620af13476ae89a3a8d47c620af13476ae25a3a8d47c620af13476ae0da3a8d47c620af13476adb9a3a8d47c620af13476ad4da3a8d47c620af13476ad1da3a8d47c620af134000ed59228d47c620af13476ad1d9228d47c620af13476ad1d8aa8d47c620af13476ad1d8a28d47c620af13476ad1d7b28d47c620af13476ad1d7828d47c620af13476ad1d77a8d47c620af13476ad1d76a8d47c620af134)) else (if t < 214 then (if t < 213 then 0x76ad1d46a3e3ac620c413476ad1d46a3e3ac620b793476ad1d46a3e378620b793476ad1d46a3e3ac620b293476ad1d46a3e34c620b2934000ed5a3ab751a8f8af134000ed5d134747c620af134808ed5a3a8d47c620af1347fced5a3a8d47c620af1347f0ed5a3a8d47c620af1347e0ed5a3a8d47c620af1347deed5a3a8d47c620af1347aeed5a3a8d47c620af1347a2ed5a3a8d47c620af134788ed5a3a8d47c620af134782ed5a3a8d47c620af134 else 0x76ad1d46a3e3c6758c413476ad1d46a3e3ac758c4134000ed5a3a8d47c71cc4134000ed5a3a8d47c714c4134000ed5a3a8d47c6f0c4134000ed5a3a8d47c6e4c413476ad1d46a3e3ac6e4c4134000ed5a3b1551a6d4c4134000ed5a3a8d3ac6d4c413476ad1d46a3e3ac6d4c4134000ed5a3a8d47c698c4134000ed5a3a8d47c68cc413476ad1d46a3e3ac68cc4134000ed5a3b1547c648c4134000ed5a3a3e3ac648c413476ad1d46a3e3ac648c4134) else (if t < 215 then 0x76ad1d7428d47c758c413476ad1d71a8d47c758c413476ad1d68a8d47c758c413476ad1d6228d47c758c413476ad1d5ba8d47c758c413476ad1d5528d47c758c413476ad1d46a8d47c758c413476ad1d46a5e47c758c413476ad1d46a4f47c758c413476ad1d46a3e47c758c4134000ed5a3a3e414758c413476ad1d46a3e414758c413476ad1d46a3e40c758c413476ad1d46a3e402758c413476ad1d46a3e3f6758c413476ad1d46a3e3ea758c4134 else 0x788ed5a3a8d47c758c4134782ed5a3a8d47c758c413476aed5a3a8d47c758c4134000ed5a3a8d47c758c413476ae89a3a8d47c758c413476ae25a3a8d47c758c413476ae0da3a8d47c758c413476adbda3a8d47c758c413476adb9a3a8d47c758c413476ad4da3a8d47c758c413476ad1da3a8d47c758c4134000ed59228d47c758c413476ad1d9228d47c758c413476ad1d8aa8d47c758c413476ad1d8a28d47c758c413476ad1d7b28d47c758c4134))) else (if t < 219 then (if t < 217 then 0xed5a3ac051a8f8c4134000ed5a3b1547c828c4134000ed5a3ac047c828c413476ad1d6028d47c828c4134000ed5a3a8d47c818c4134000ed5a3a8d47c7d4c413476ad1d46a3e3ea78cc4134000ed5d134747c758c41347fced5a3a8d47c758c41347f0ed5a3a8d47c758c41347deed5a3a8d47c758c41347caed5a3a8d47c758c41347c6ed5a3a8d47c758c41347b2ed5a3a8d47c758c41347aeed5a3a8d47c758c41347a2ed5a3a8d47c758c4134 else (if t < 218 then 0xed5a3b155eca351f188000ed5a3af651a8f8eb188000ed5a3af651a8f8c415e000ed5a3b1556ea351f134000ed5a3ab751a8f8eb134000ed5d134762a8f8c4134000ed5d2b4751a8f8c4134000ed5a3b1851a8f8c4134000ed5a3b1751a8f8c4134000ed5a3b1651a8f8c4134000ed5a3b1551a8f8c4134000ed59231551a8f8c4134000ed5a3b0451a8f8c4134000ed5a3af351a8f8c4134000ed5a3af051a8f8c413476ad1d68ac451a8f8c4134 else 0x76ad1d46a3e3104d062092000ed5a3a8d47c6209a07276ad1d46a3e3104d06207276ad1d46a3e3104d06206376ad1d46a3e3104d06205e76ad1d46a3e3104d062059000ed546a3e3104d06204f76ad1d46a3e3104d06204f76ad1d46a3e3104d06204976ad1d46a3e3104d06203f76ad1d46a3e3104d06202e000d1d46a3e3104d06202e76ad1d46a3e3104d06202676ad1d46a3e3104d06202176ad1d46a3e3104d06201776ad1d46a3e3104d062010)) else (if t < 221 then (if t < 220 then 0x76ad1d46a3e3f66209a0c476ad1d46a3e3c66209a0c476ad1d46a3e3ac6209a0c4000ed5a3a8d36a6209a0c476ad1d46a3e36a6209a0c4000ed5a3a3e3246209a0c476ad1d46a3e3246209a0c476ad1d46a3e3106209a0c476ad1d46a3e3105bc9a0c476ad1d46a3e3105949a0c476ad1d46a3e3105789a0c476ad1d46a3e3104d09a0c476ad1d46a3e3104d0918c476ad1d46a3e3104d0818c476ad1d46a3e3104d0620c4000ed5a3a8d47c6209a092 else 0x76ad1d8aa8d47c6209a0c476ad1d8a28d47c6209a0c476ad1d7b28d47c6209a0c476ad1d7428d47c6209a0c476ad1d71a8d47c6209a0c476ad1d68a8d47c6209a0c476ad1d6228d47c6209a0c476ad1d5ba8d47c6209a0c476ad1d5528d47c6209a0c476ad1d46a8d47c6209a0c476ad1d46a5e47c6209a0c476ad1d46a4f47c6209a0c476ad1d46a3e47c6209a0c4000ed5a3a3e4146209a0c476ad1d46a3e4146209a0c476ad1d46a3e4026209a0c4) else (if t < 222 then 0x7f0ed5a3a8d47c6209a0c47deed5a3a8d47c6209a0c47aeed5a3a8d47c6209a0c47a2ed5a3a8d47c6209a0c4788ed5a3a8d47c6209a0c4782ed5a3a8d47c6209a0c476aed5a3a8d47c6209a0c4000ed5a3a8d47c6209a0c476ae89a3a8d47c6209a0c476ae25a3a8d47c6209a0c476ae0da3a8d47c6209a0c476adb9a3a8d47c6209a0c476ad4da3a8d47c6209a0c476ad1da3a8d47c6209a0c4000ed59228d47c6209a0c476ad1d9228d47c6209a0c4 else 0xed5a3a8d47c6209a0c4000ed5a3b1551a8f8c4134000ed5a3a8d47c758c4134000ed5a3a8d47c620af134000ed5a3af651a8f8c40c4000ed5a3ab751a8f89a0c4000ed5d134747c6209a0c47fced5a3a8d47c6209a0c4))))))))
  (w >>> (88 * (i % 16))) &&& 0xffffffffffffffffffffff

def actionWordE (i : Nat) : Nat :=
  (if i < 1780 then (if i < 890 then (if i < 445 then (if i < 222 then (if i < 111 then (if i < 55 then (if i < 27 then (if i < 13 then (if i < 6 then 0x0 else (if i < 9 then (if i < 7 then 0x24800638 else (if i < 8 then 0x44800838 else 0x0)) else 0x0)) else (if i < 20 then 0x0 else (if i < 23 then (if i < 21 then 0x0 else (if i < 22 then 0x0 else 0x250)) else (if i < 25 then (if i < 24 then 0x250 else 0x0) else 0x0)))) else (if i < 41 then (if i < 34 then (if i < 30 then (if i < 28 then 0x0 else (if i < 29 then 0x0 else 0x450)) else (if i < 32 then 0x450 else (if i < 33 then 0x450 else 0x0))) else (if i < 37 then (if i < 35 then 0x450 else 0x0) else 0x0)) else (if i < 48 then (if i < 44 then 0x0 else (if i < 46 then (if i < 45 then 0x47400264 else 0x474) else (if i < 47 then 0x454 else 0x650))) else (if i < 51 then (if i < 49 then 0x850 else (if i < 50 then 0x850 else 0x86c00664)) else (if i < 53 then (if i < 52 then 0x86c else 0x2060) else (if i < 54 then 0x1a48 else 0x0)))))) else (if i < 83 then (if i < 69 then (if i < 62 then (if i < 58 then (if i < 56 then 0x49c00294 else (if i < 57 then 0x670026600284805838 else 0x870034600384805a38)) else (if i < 60 then (if i < 59 then 0x8700366003e4805c38 else 0x8940068c0524805e38) else (if i < 61 then 0x89406038 else 0xa70))) else (if i < 65 then (if i < 63 then 0xa9c else 0xc70) else (if i < 67 then (if i < 66 then 0xc9c else 0xc9400a8c) else (if i < 68 then 0xc94 else 0xe70)))) else (if i < 76 then (if i < 72 then (if i < 70 then 0xe9c else 0x1070) else (if i < 74 then (if i < 73 then 0x109c else 0x109400e8c) else (if i < 75 then 0x1094 else 0x1270))) else (if i < 79 then (if i < 77 then 0x129c else (if i < 78 then 0x1470 else 0x149c)) else (if i < 81 then (if i < 80 then 0x14940128c else 0x1670) else (if i < 82 then 0x169c else 0x1a5402448))))) else (if i < 97 then (if i < 90 then (if i < 86 then (if i < 84 then 0x1870 else 0x1a70) else (if i < 88 then (if i < 87 then 0x1a70 else 0x1a7002a48) else (if i < 89 then 0x1a7002c48 else 0x0))) else (if i < 93 then (if i < 91 then 0x0 else (if i < 92 then 0x189c else 0x66502e490223901a0c01a0801a0401a00)) else (if i < 95 then (if i < 94 then 0x1a9c00e84 else 0x1a9c00a84) else (if i < 96 then 0x1a9c0189401a8c01284 else 0x1a9c)))) else (if i < 104 then (if i < 100 then (if i < 98 then 0x1a9c else (if i < 99 then 0x1a94 else 0x1e70)) else (if i < 102 then (if i < 101 then 0x2070 else 0x207003c48) else (if i < 103 then 0x1e70 else 0x2070))) else (if i < 107 then (if i < 105 then 0x2070 else (if i < 106 then 0x2070 else 0x207004048)) else (if i < 109 then (if i < 108 then 0x4248 else 0x4448) else (if i < 110 then 0x4648 else 0x207004848))))))) else (if i < 166 then (if i < 138 then (if i < 124 then (if i < 117 then (if i < 114 then (if i < 112 then 0x2070 else (if i < 113 then 0x207004a48 else 0x0)) else 0x0) else (if i < 120 then (if i < 118 then 0x1a54 else (if i < 119 then 0x1c9c else 0x1e9c)) else (if i < 122 then (if i < 121 then 0x207404e60 else 0x2074) else (if i < 123 then 0x86504c49032390200c020080200402000 else 0x209c01084)))) else (if i < 131 then (if i < 127 then (if i < 125 then 0x2094 else (if i < 126 then 0x209c00c84 else 0x209c020940188c01484)) else (if i < 129 then 0x209c else (if i < 130 then 0x2074 else 0x20940168c))) else (if i < 134 then (if i < 132 then 0x1c9401a8c else (if i < 133 then 0x209401a8c else 0x0)) else (if i < 136 then 0x2094 else (if i < 137 then 0x2094 else 0x0))))) else (if i < 152 then (if i < 145 then (if i < 141 then (if i < 139 then 0x2270 else (if i < 140 then 0x229c else 0x2470)) else (if i < 143 then (if i < 142 then 0x249c else 0x2a68) else (if i < 144 then 0x2c50 else 0x2874))) else (if i < 148 then (if i < 146 then 0x2a9c else (if i < 147 then 0x2c9c else 0x2e74)) else (if i < 150 then 0x0 else (if i < 151 then 0x3070 else 0x309c)))) else (if i < 159 then (if i < 155 then (if i < 153 then 0x3270 else (if i < 154 then 0x3270 else 0x329c)) else (if i < 157 then (if i < 156 then 0x32940308c02484 else 0x3294) else (if i < 158 then 0x3c68 else 0x4668))) else (if i < 162 then (if i < 160 then 0x4a50 else (if i < 161 then 0x4068 else 0x4668)) else (if i < 164 then (if i < 163 then 0x4850 else 0x0) else 0x0))))) else (if i < 194 then (if i < 180 then (if i < 173 then (if i < 169 then (if i < 167 then 0x368c0268405250 else (if i < 168 then 0x348c else 0x0)) else (if i < 171 then 0x0 else (if i < 172 then 0x389c05650 else 0x3894))) else (if i < 176 then (if i < 174 then 0x3a9405450 else 0x0) else (if i < 178 then (if i < 177 then 0x3c9c else 0x3c94) else (if i < 179 then 0x3e74 else 0x3e8c0288405250)))) else (if i < 187 then (if i < 183 then (if i < 181 then 0x388c else (if i < 182 then 0x0 else 0x3a8c)) else (if i < 185 then 0x0 else (if i < 186 then 0x0 else 0x5450))) else (if i < 190 then (if i < 188 then 0x0 else (if i < 189 then 0x388c else 0x0)) else (if i < 192 then (if i < 191 then 0x0 else 0x409c) else (if i < 193 then 0x429c else 0x0))))) else (if i < 208 then (if i < 201 then (if i < 197 then (if i < 195 then 0x449c else (if i < 196 then 0x4274 else 0x4494)) else (if i < 199 then (if i < 198 then 0x469c else 0x469402a84) else (if i < 200 then 0x4694 else 0x0))) else (if i < 204 then 0x0 else (if i < 206 then (if i < 205 then 0x24c else 0x44c) else (if i < 207 then 0x0 else 0x5268)))) else (if i < 215 then (if i < 211 then (if i < 209 then 0x0 else (if i < 210 then 0x489c else 0x489402c84)) else (if i < 213 then (if i < 212 then 0x0 else 0x4a9c) else (if i < 214 then 0x4c74 else 0x4e74))) else (if i < 218 then (if i < 216 then 0x509c04e8c02e84 else (if i < 217 then 0x5074 else 0x0)) else (if i < 220 then (if i < 219 then 0x5874 else 0x5a9406050) else (if i < 221 then 0x5c74 else 0x5c8c0588405e50)))))))) else (if i < 333 then (if i < 277 then (if i < 249 then (if i < 235 then (if i < 228 then (if i < 225 then (if i < 223 then 0x5a8c else 0x0) else (if i < 226 then 0x6050 else (if i < 227 then 0x5e88 else 0x0))) else (if i < 231 then (if i < 229 then 0x0 else (if i < 230 then 0x2980628006860 else 0x2cc09a60)) else (if i < 233 then (if i < 232 then 0x11460 else 0x0) else (if i < 234 then 0xe4600ec48 else 0x13660)))) else (if i < 242 then (if i < 238 then (if i < 236 then 0x0 else (if i < 237 then 0x11a80 else 0x11e80)) else (if i < 240 then (if i < 239 then 0x12080 else 0xa4a8) else (if i < 241 then 0x0 else 0xac38))) else (if i < 245 then (if i < 243 then 0x650 else (if i < 244 then 0x49804248 else 0x4cc05c48)) else (if i < 247 then (if i < 246 then 0x4bc0a0a8 else 0x0) else 0x0)))) else (if i < 263 then (if i < 256 then (if i < 252 then 0x0 else (if i < 254 then (if i < 253 then 0x670 else 0x0) else 0x0)) else (if i < 259 then (if i < 257 then 0x888 else (if i < 258 then 0x8b0 else 0x868)) else (if i < 261 then (if i < 260 then 0x14c38 else 0x0) else (if i < 262 then 0xa9c0ba4814e38 else 0xcc4012700f24815038)))) else (if i < 270 then (if i < 266 then (if i < 264 then 0xe9c0fe4815238 else (if i < 265 then 0xebc00ab4010700e6601004815438 else 0xcbc0e8601024815638)) else (if i < 268 then (if i < 267 then 0xea601044815838 else 0x127010c4815c38) else (if i < 269 then 0x10b81386015e38 else 0x13a6016038))) else (if i < 273 then (if i < 271 then 0x10a4815a38 else (if i < 272 then 0x14cc01670 else 0x149c)) else (if i < 275 then (if i < 274 then 0x18cc01c70 else 0x18c402070) else (if i < 276 then 0x1acc01c70 else 0x1a9c)))))) else (if i < 305 then (if i < 291 then (if i < 284 then (if i < 280 then (if i < 278 then 0x1abc014b401e70 else (if i < 279 then 0x0 else 0x18bc)) else (if i < 282 then 0x0 else (if i < 283 then 0x2070 else 0x14048))) else (if i < 287 then (if i < 285 then 0x1eb8 else 0x0) else (if i < 289 then (if i < 288 then 0x1cbc016b401e9c else 0x20c401c94) else 0x0))) else (if i < 298 then (if i < 294 then 0x0 else (if i < 296 then 0x0 else (if i < 297 then 0x0 else 0x22cc02470))) else (if i < 301 then (if i < 299 then 0x229c else (if i < 300 then 0x26cc02a700f848 else 0x26c402e70)) else (if i < 303 then (if i < 302 then 0x28cc02a70 else 0x289c) else (if i < 304 then 0x28bc022b402c70 else 0x11048))))) else (if i < 319 then (if i < 312 then (if i < 308 then (if i < 306 then 0x26bc11248 else (if i < 307 then 0x11448 else 0x0)) else (if i < 310 then (if i < 309 then 0x2e70 else 0x1148011448) else (if i < 311 then 0x12e60 else 0x2cb8))) else (if i < 315 then (if i < 313 then 0x0 else (if i < 314 then 0x0 else 0x2abc024b402c9c)) else (if i < 317 then (if i < 316 then 0x2ec402a94 else 0x0) else (if i < 318 then 0x11648 else 0x0)))) else (if i < 326 then (if i < 322 then (if i < 320 then 0x0 else (if i < 321 then 0x0 else 0x11448)) else 0x0) else 0x0)))) else (if i < 389 then (if i < 361 then (if i < 347 then (if i < 340 then (if i < 336 then (if i < 334 then 0x30cc03270 else (if i < 335 then 0x309c else 0x34cc03670)) else (if i < 338 then (if i < 337 then 0x349c else 0x34bc030b403870) else 0x0)) else (if i < 343 then (if i < 341 then 0x36bc032b40389c else 0x0) else (if i < 345 then 0x0 else (if i < 346 then 0x47408468 else 0x0)))) else (if i < 354 then (if i < 350 then (if i < 348 then 0x0 else (if i < 349 then 0x3acc03c70 else 0x3e98042540b248)) else (if i < 352 then (if i < 351 then 0x3ecc05c540b448 else 0x40cc05070) else (if i < 353 then 0x409c else 0x429c04c70))) else (if i < 357 then (if i < 355 then 0x429c04e70 else (if i < 356 then 0xa850487204a71052700b8610b6490ae39042100420c042080420404200 else 0x42cc022ac05470)) else (if i < 359 then (if i < 358 then 0x42cc014ac05670 else 0x42cc042c4040bc042b4030ac05870) else (if i < 360 then 0x42cc05a70 else 0x42cc05c70))))) else (if i < 375 then (if i < 368 then (if i < 364 then (if i < 362 then 0x44cc05c70 else (if i < 363 then 0x46cc05c70 else 0x429c)) else (if i < 366 then (if i < 365 then 0x429c else 0x46c405e70) else (if i < 367 then 0x449c05e70 else 0x48cc05c700bc48))) else (if i < 371 then (if i < 369 then 0x4acc05c700be48 else (if i < 370 then 0x4ccc else 0x4ecc)) else (if i < 373 then (if i < 372 then 0x549e0569d0529c01685024650c0490b03905c1005c0c05c0805c0405c00 else 0x5ccc05ac4050bc05cb4032ac0589c) else (if i < 374 then 0x5ec405c94 else 0x0)))) else (if i < 382 then (if i < 378 then 0x0 else (if i < 380 then (if i < 379 then 0x7490062740d660 else 0x60cc08870) else (if i < 381 then 0x629c07c70 else 0x8270))) else (if i < 385 then (if i < 383 then 0xc850647207a7108e700d8610d4490ca39062100620c062080620406200 else (if i < 384 then 0x62cc026ac09070 else 0x62c4062bc09270)) else (if i < 387 then (if i < 386 then 0x62cc062bc018ac09470 else 0x62cc09a70) else (if i < 388 then 0x629c else 0x609c)))))) else (if i < 417 then (if i < 403 then (if i < 396 then (if i < 392 then (if i < 390 then 0x629c09c70 else (if i < 391 then 0x62c40a870 else 0x64cc09ab809a700fa48)) else (if i < 394 then (if i < 393 then 0x64c40a8b80a8700fc48 else 0x0) else 0x0)) else (if i < 399 then (if i < 397 then 0x66cc08870 else (if i < 398 then 0x669c else 0x7490068740dc60)) else (if i < 401 then (if i < 400 then 0x689c07c70 else 0x689c08270) else (if i < 402 then 0xe8506e720767108e700de610da490cc39068100680c068080680406800 else 0x68cc028ac09070)))) else (if i < 410 then (if i < 406 then (if i < 404 then 0x68cc01aac09470 else (if i < 405 then 0x68cc068c4068bc040b4034ac09670 else 0x68cc09870)) else (if i < 408 then (if i < 407 then 0x68cc09a70 else 0x6acc09a70) else (if i < 409 then 0x6ccc09a70 else 0x689c))) else (if i < 413 then (if i < 411 then 0x689c else (if i < 412 then 0x6cc40a670 else 0x6cc40a870)) else (if i < 415 then (if i < 414 then 0x6a9c0a670 else 0x6ecc09a7011848) else 0x0)))) else (if i < 431 then (if i < 424 then (if i < 420 then 0x0 else (if i < 422 then (if i < 421 then 0x7e70 else 0x428c08470) else (if i < 423 then 0x689409c70 else 0x68bc))) else (if i < 427 then (if i < 425 then 0x66bc042b40a070 else (if i < 426 then 0x68bc042b40a270 else 0x0)) else (if i < 429 then (if i < 428 then 0x6a9409c70 else 0x44b40a270) else (if i < 430 then 0x60bc else 0x0)))) else (if i < 438 then (if i < 434 then (if i < 432 then 0x70cc11a48 else 0x0) else 0x0) else (if i < 441 then (if i < 439 then 0x0 else (if i < 440 then 0x0 else 0x62bc)) else (if i < 443 then (if i < 442 then 0x62bc else 0x6cbc03ab409e70) else (if i < 444 then 0x6cbc046b40a270 else 0x0))))))))) else (if i < 667 then (if i < 556 then (if i < 500 then (if i < 472 then (if i < 458 then (if i < 451 then 0x0 else (if i < 454 then (if i < 452 then 0x11c48 else 0x0) else (if i < 456 then (if i < 455 then 0x0 else 0xa470) else (if i < 457 then 0x0 else 0x72cc11e48)))) else (if i < 465 then (if i < 461 then (if i < 459 then 0x0 else (if i < 460 then 0x0 else 0x709c12048)) else (if i < 463 then (if i < 462 then 0x274 else 0xaa70) else (if i < 464 then 0x72c412248 else 0x0))) else (if i < 468 then (if i < 466 then 0xa870 else (if i < 467 then 0x74cc12448 else 0x74c4048b40a27012648)) else (if i < 470 then (if i < 469 then 0xa8b8 else 0x74c40a8b812848) else 0x0)))) else (if i < 486 then (if i < 479 then (if i < 475 then 0x0 else (if i < 477 then (if i < 476 then 0x76cc09a7013c48 else 0x76c40a2b804ab40a27013e48) else 0x0)) else (if i < 482 then (if i < 480 then 0x0 else (if i < 481 then 0x78cc09a70 else 0x0)) else (if i < 484 then (if i < 483 then 0x7acc09a7014248 else 0x78c409eb8) else 0x0))) else (if i < 493 then 0x0 else (if i < 496 then (if i < 494 then 0x789409c70 else (if i < 495 then 0xa870 else 0x0)) else (if i < 498 then (if i < 497 then 0x0 else 0x7ccc) else 0x0))))) else (if i < 528 then (if i < 514 then (if i < 507 then (if i < 503 then (if i < 501 then 0x0 else (if i < 502 then 0x0 else 0xa2b8)) else (if i < 505 then (if i < 504 then 0xa2b8 else 0x7cc40a2b804cb4) else 0x0)) else 0x0) else (if i < 521 then (if i < 517 then 0x0 else (if i < 519 then (if i < 518 then 0x0 else 0x7ecc) else (if i < 520 then 0x0 else 0x80cc))) else (if i < 524 then (if i < 522 then 0x0 else (if i < 523 then 0x7cc40a870 else 0x0)) else (if i < 526 then (if i < 525 then 0x0 else 0x82cc) else (if i < 527 then 0x82c404eb4 else 0x82c40a8b8))))) else (if i < 542 then (if i < 535 then (if i < 531 then 0x0 else (if i < 533 then (if i < 532 then 0x84cc05c54 else 0x0) else (if i < 534 then 0x8acc09a7414660 else 0x8ccc09a74))) else (if i < 538 then (if i < 536 then 0x92c409a94 else (if i < 537 then 0x909e0949d08e9c01c8502a65144490ce3909a1009a0c09a0809a0409a00 else 0x9acc098c409abc050b4036ac0969c)) else (if i < 540 then (if i < 539 then 0x9ccc09a74 else 0x90bc054b40a29c02c84) else (if i < 541 then 0xa2c8 else 0xa2c8094bc056b40a29c01e84)))) else (if i < 549 then (if i < 545 then (if i < 543 then 0xa29d0a29a08a960969508e9403e8e0588d0528c0388501065148490d0390a2100a20c0a2080a2040a200 else (if i < 544 then 0x98bc05ab40a29c else 0x0)) else (if i < 547 then (if i < 546 then 0x9abc03cb409e9c else 0x86bc05cb40a09c) else (if i < 548 then 0x9abc05cb40a29c else 0x90bc0a89c02e84))) else (if i < 552 then (if i < 550 then 0x8c960929508e94012650d2390a8100a80c0a8080a8040a800 else (if i < 551 then 0xa8c4020ac09494 else 0xa6c409a94)) else (if i < 554 then (if i < 553 then 0xa8c409a94 else 0xaacc0a8bc05eb40a294) else (if i < 555 then 0xaac409a94 else 0x16238))))))) else (if i < 611 then (if i < 583 then (if i < 569 then (if i < 562 then (if i < 559 then (if i < 557 then 0x12a48 else 0x0) else 0x0) else 0x0) else (if i < 576 then 0x0 else (if i < 579 then 0x0 else (if i < 581 then (if i < 580 then 0xac70 else 0x0) else 0x0)))) else (if i < 597 then (if i < 590 then (if i < 586 then (if i < 584 then 0x0 else (if i < 585 then 0x0 else 0xaecc0b070)) else (if i < 588 then (if i < 587 then 0xae9c else 0xb2cc0b470) else (if i < 589 then 0xb29c else 0xb6cc0bc68))) else (if i < 593 then (if i < 591 then 0xb69c else (if i < 592 then 0xb8cc0be50 else 0x0)) else (if i < 595 then (if i < 594 then 0x0 else 0xc470) else (if i < 596 then 0xc2cc else 0x0)))) else (if i < 604 then (if i < 600 then (if i < 598 then 0xc2c4 else (if i < 599 then 0xc4cc else 0x0)) else 0x0) else (if i < 607 then (if i < 605 then 0x0 else (if i < 606 then 0xc6cc0c870 else 0xc69c)) else (if i < 609 then 0x0 else (if i < 610 then 0x0 else 0x64c)))))) else (if i < 639 then (if i < 625 then (if i < 618 then (if i < 614 then (if i < 612 then 0xcacc0ce70 else (if i < 613 then 0xcac40d270 else 0xcccc0ce70)) else (if i < 616 then (if i < 615 then 0xcc9c else 0xccbc0c6b40b2ac0d070) else 0x0)) else (if i < 621 then (if i < 619 then 0xcabc0c2b4 else 0x0) else (if i < 623 then (if i < 622 then 0xd270 else 0x0) else (if i < 624 then 0xd0b80c4b4 else 0x0)))) else (if i < 632 then (if i < 628 then (if i < 626 then 0xcebc0c8b40b4ac0d09c else (if i < 627 then 0xd2c40ce94 else 0xd4cc0fa68)) else (if i < 630 then (if i < 629 then 0xd4c40fc68 else 0x10c68) else (if i < 631 then 0xd6cc12468 else 0xd6c412868))) else (if i < 635 then (if i < 633 then 0xd8cc14250 else (if i < 634 then 0xdacc11868 else 0xda9c)) else (if i < 637 then (if i < 636 then 0xdccc12468 else 0xdc9c) else (if i < 638 then 0xdecc13c50 else 0x11450))))) else (if i < 653 then (if i < 646 then (if i < 642 then (if i < 640 then 0x0 else (if i < 641 then 0xf288 else 0xf668)) else (if i < 644 then (if i < 643 then 0xe0cc else 0x0) else (if i < 645 then 0xe0c4 else 0x0))) else (if i < 649 then (if i < 647 then 0xfc68 else (if i < 648 then 0x0 else 0x11450)) else (if i < 651 then (if i < 650 then 0xe2cc else 0xe29c) else (if i < 652 then 0xe2bc0dcb40b6ac12668 else 0x0)))) else (if i < 660 then (if i < 656 then (if i < 654 then 0xe0bc0d6b4 else (if i < 655 then 0x0 else 0x12288)) else (if i < 658 then (if i < 657 then 0x12868 else 0x0) else (if i < 659 then 0x0 else 0xdeb40b8ac13e50))) else (if i < 663 then (if i < 661 then 0x0 else (if i < 662 then 0x12c68 else 0x0)) else (if i < 665 then 0x0 else (if i < 666 then 0x0 else 0x12e68)))))))) else (if i < 778 then (if i < 722 then (if i < 694 then (if i < 680 then (if i < 673 then (if i < 670 then (if i < 668 then 0x14050 else (if i < 669 then 0xd8b4 else 0x0)) else (if i < 671 then 0x0 else (if i < 672 then 0x0 else 0x13668))) else (if i < 676 then (if i < 674 then 0xe6b813868 else (if i < 675 then 0x13a68 else 0x0)) else 0x0)) else (if i < 687 then (if i < 683 then (if i < 681 then 0x13650 else 0x0) else (if i < 685 then (if i < 684 then 0x0 else 0xec94) else (if i < 686 then 0xeebc else 0x0))) else (if i < 690 then 0x0 else (if i < 692 then (if i < 691 then 0xf49010e68 else 0xf2c40f094) else (if i < 693 then 0x0 else 0xf6cc))))) else (if i < 708 then (if i < 701 then (if i < 697 then (if i < 695 then 0xf894 else (if i < 696 then 0x0 else 0xfcc40fa94)) else (if i < 699 then (if i < 698 then 0x100c013850 else 0x13a50) else (if i < 700 then 0x0 else 0xfeb40baac10074))) else (if i < 704 then 0x0 else (if i < 706 then 0x0 else (if i < 707 then 0xf2b410294 else 0x106bc0f48c)))) else (if i < 715 then (if i < 711 then (if i < 709 then 0x10494 else (if i < 710 then 0x108bc else 0x0)) else 0x0) else (if i < 718 then (if i < 716 then 0x0 else (if i < 717 then 0x11474 else 0x0)) else (if i < 720 then (if i < 719 then 0x11494 else 0x1129d0f08d12e51114101140c114081140411400) else (if i < 721 then 0x11474 else 0x11074)))))) else (if i < 750 then (if i < 736 then (if i < 729 then (if i < 725 then (if i < 723 then 0x11474 else (if i < 724 then 0xf2b411294 else 0x11494)) else (if i < 727 then 0x0 else (if i < 728 then 0x11ccc1148c else 0x0))) else (if i < 732 then (if i < 730 then 0x0 else (if i < 731 then 0x120cc11a74 else 0x126b80f6b4)) else (if i < 734 then (if i < 733 then 0x0 else 0x11cbc) else (if i < 735 then 0x0 else 0x122c411e94)))) else (if i < 743 then (if i < 739 then (if i < 737 then 0x124bc0bcac1269c else (if i < 738 then 0x128c412494 else 0x16280)) else (if i < 741 then (if i < 740 then 0x0 else 0x12a94) else 0x0)) else 0x0)) else (if i < 764 then (if i < 757 then (if i < 753 then (if i < 751 then 0x0 else (if i < 752 then 0x0 else 0x13eb0)) else 0x0) else (if i < 760 then (if i < 758 then 0x0 else (if i < 759 then 0x0 else 0x130cc14888)) else (if i < 762 then (if i < 761 then 0x130c4 else 0x0) else (if i < 763 then 0x12e54 else 0x0)))) else (if i < 771 then (if i < 767 then (if i < 765 then 0x0 else (if i < 766 then 0x134cc132c40084c else 0x13cbc0beac13e9c)) else (if i < 769 then (if i < 768 then 0x14acc146b40c0ac14874 else 0x0) else (if i < 770 then 0x0 else 0x1509015c68))) else (if i < 774 then (if i < 772 then 0x154c015e50 else (if i < 773 then 0x16050 else 0x0)) else (if i < 776 then (if i < 775 then 0x152b414eac15474 else 0x0) else 0x0)))))) else (if i < 834 then (if i < 806 then (if i < 792 then (if i < 785 then (if i < 781 then (if i < 779 then 0x0 else (if i < 780 then 0x0 else 0x150b415694)) else (if i < 783 then (if i < 782 then 0x15894 else 0x0) else 0x0)) else (if i < 788 then 0x0 else (if i < 790 then (if i < 789 then 0x0 else 0x23e8023e6023e38) else (if i < 791 then 0x1c4601c438 else 0x23e8023e38)))) else (if i < 799 then (if i < 795 then (if i < 793 then 0x1c4801e4601c438 else (if i < 794 then 0x1c438 else 0x23e6023e38)) else (if i < 797 then (if i < 796 then 0x23e8023e38 else 0x0) else (if i < 798 then 0x23e8023e6029c38 else 0x1c46029e38))) else (if i < 802 then (if i < 800 then 0x23e802a038 else (if i < 801 then 0x18cd819480 else 0x68802a238)) else (if i < 804 then (if i < 803 then 0x9c8000668 else 0x3040049813c8016460) else (if i < 805 then 0x2cc13ea816c60 else 0x2f4186d81aa80))))) else (if i < 820 then (if i < 813 then (if i < 809 then (if i < 807 then 0x1c480 else (if i < 808 then 0x1c4801c4602a438 else 0x20060)) else (if i < 811 then (if i < 810 then 0x23e8023e602a638 else 0x2a480) else (if i < 812 then 0x30e80 else 0x35480))) else (if i < 816 then (if i < 814 then 0x36a60 else (if i < 815 then 0x69c3d880 else 0x0)) else (if i < 818 then (if i < 817 then 0x0 else 0x898) else (if i < 819 then 0x1c402 else 0x1c8a81e6602a838)))) else (if i < 827 then (if i < 823 then (if i < 821 then 0x23e02 else (if i < 822 then 0x242a8008642aa38 else 0x38c48)) else (if i < 825 then (if i < 824 then 0x38448 else 0x38648) else (if i < 826 then 0xc703786038848 else 0x38a48))) else (if i < 830 then (if i < 828 then 0x38c48 else (if i < 829 then 0x37e6038e48 else 0xac439048)) else (if i < 832 then (if i < 831 then 0x37e8039448 else 0x38e803946038c48) else (if i < 833 then 0x0 else 0x38c48)))))) else (if i < 862 then (if i < 848 then (if i < 841 then (if i < 837 then 0x0 else (if i < 839 then (if i < 838 then 0x0 else 0x1ced81d880) else (if i < 840 then 0x140a8 else 0x196a80106819460194482ae38))) else (if i < 844 then (if i < 842 then 0x1caa8012681c4601c4482b038 else (if i < 843 then 0x1d0a8014681ce601ce482b238 else 0x244a823e8023e482b438)) else (if i < 846 then 0x0 else (if i < 847 then 0xf04 else 0x0)))) else (if i < 855 then (if i < 851 then (if i < 849 then 0x3c8a8 else (if i < 850 then 0x3da80 else 0x3e860)) else (if i < 853 then (if i < 852 then 0xeec3eaa8 else 0x0) else (if i < 854 then 0x15043ec80 else 0x3eca80109c))) else (if i < 858 then (if i < 856 then 0x12c43f680 else 0x0) else (if i < 860 then 0x0 else (if i < 861 then 0x0 else 0x240d8246a823e8023e6023e482b638))))) else (if i < 876 then (if i < 869 then (if i < 865 then (if i < 863 then 0x39648 else (if i < 864 then 0x1c6d81cca801698018881c4801e8601c4482bc38 else 0x1a982be38)) else (if i < 867 then (if i < 866 then 0x1c9803050 else 0x1f040209810848) else (if i < 868 then 0x1ecc11048 else 0x1eec188d802298))) else (if i < 872 then (if i < 870 then 0x2498 else (if i < 871 then 0x2498 else 0x24981c4482c038)) else (if i < 874 then 0x0 else (if i < 875 then 0x249802a68 else 0x249802c681f460)))) else (if i < 883 then (if i < 879 then (if i < 877 then 0x246423e6023e482c238 else (if i < 878 then 0x0 else 0x22cd020bd01ab527ca901c8d02e6901665028510244d0244a0263a02414024100240c024080240402400)) else (if i < 881 then (if i < 880 then 0x24c4 else 0x2698) else (if i < 882 then 0x2898 else 0x2a90))) else (if i < 886 then (if i < 884 then 0x2c70 else (if i < 885 then 0x0 else 0x309c)) else (if i < 888 then (if i < 887 then 0x3298 else 0x3498) else (if i < 889 then 0x3698 else 0x0)))))))))) else (if i < 1335 then (if i < 1112 then (if i < 1001 then (if i < 945 then (if i < 917 then (if i < 903 then (if i < 896 then (if i < 893 then (if i < 891 then 0x2ec38 else (if i < 892 then 0x1c402 else 0x2ee38)) else (if i < 894 then 0x23e02 else (if i < 895 then 0x248a80389003a8823e800166403c5023e482ea38 else 0x0))) else (if i < 899 then (if i < 897 then 0x1c438 else (if i < 898 then 0x23e38 else 0x1c438)) else (if i < 901 then (if i < 900 then 0x1c4481c438 else 0x23e4823e38) else (if i < 902 then 0x1c4a81ea601c44829838 else 0x23ea823e4829a38)))) else (if i < 910 then (if i < 906 then (if i < 904 then 0x0 else (if i < 905 then 0x0 else 0x2c4602c6482da38)) else (if i < 908 then (if i < 907 then 0x44c004e90322603384843c38 else 0x48f80507037a603aa4843e38) else (if i < 909 then 0x527037c603ac4844038 else 0x3ae4844238))) else (if i < 913 then (if i < 911 then 0x46ec042e40489c3b04844438 else (if i < 912 then 0x3b64844a38 else 0x380603b84844c38)) else (if i < 915 then (if i < 914 then 0x382603ba4844e38 else 0x44ec04ac43bc4845038) else (if i < 916 then 0x4cc43c04845238 else 0x380603c44845438))))) else (if i < 931 then (if i < 924 then (if i < 920 then (if i < 918 then 0x382603c64845638 else (if i < 919 then 0x3aed83aea83b8803c4603ae4845838 else 0x3b6d83b6a83ba803c6603b64845a38)) else (if i < 922 then (if i < 921 then 0x442d8442a844c80454604584844238 else 0x44ad844aa844e804566045a4844a38) else (if i < 923 then 0x0 else 0x3b448))) else (if i < 927 then (if i < 925 then 0x3b648 else 0x0) else (if i < 929 then (if i < 928 then 0x44838 else 0x44a38) else (if i < 930 then 0x1c4d80683c1c438 else 0x23ed825a600723c23e38)))) else (if i < 938 then (if i < 934 then (if i < 932 then 0x2e038 else (if i < 933 then 0x59040569c else 0x5cc006c9033e48)) else (if i < 936 then (if i < 935 then 0x5cfc05ac407870 else 0x610405e9c) else 0x0)) else (if i < 941 then (if i < 939 then 0x62f807070 else (if i < 940 then 0x7270 else 0x7470)) else (if i < 943 then (if i < 942 then 0x5eec056e4062cc07670 else 0x7270) else (if i < 944 then 0x0 else 0x689c07270)))))) else (if i < 973 then (if i < 959 then (if i < 952 then (if i < 948 then (if i < 946 then 0x0 else (if i < 947 then 0x68c4068bc else 0x66cd05abd068ad068aa04c8506e7136e61346492f63906814068100680c068080680406800)) else 0x0) else 0x0) else (if i < 966 then (if i < 962 then (if i < 960 then 0x0 else (if i < 961 then 0x60ec058e40629c else 0x0)) else 0x0) else (if i < 969 then 0x0 else (if i < 971 then (if i < 970 then 0x0 else 0x6b043c848) else 0x0)))) else (if i < 987 then (if i < 980 then (if i < 976 then (if i < 974 then 0x689c else (if i < 975 then 0x0 else 0x649c)) else (if i < 978 then (if i < 977 then 0x689c072903ca48 else 0x5cec066c4) else 0x0)) else (if i < 983 then (if i < 981 then 0x68c4 else 0x0) else (if i < 985 then (if i < 984 then 0x0 else 0x6d0407870) else (if i < 986 then 0x3b6d8 else 0x72900727041448)))) else (if i < 994 then (if i < 990 then (if i < 988 then 0x0 else (if i < 989 then 0x70cd076b9072ad072aa0528506e7542e6101a560744a2f83907214072100720c072080720407200 else 0x72c4)) else (if i < 992 then (if i < 991 then 0x44ad8 else 0x0) else 0x0)) else (if i < 997 then 0x0 else (if i < 999 then (if i < 998 then 0x7c70 else 0x0) else 0x0)))))) else (if i < 1056 then (if i < 1028 then (if i < 1014 then (if i < 1007 then (if i < 1004 then (if i < 1002 then 0x7ac4 else 0x0) else (if i < 1005 then 0x3cc48 else (if i < 1006 then 0x3ce48 else 0x0))) else (if i < 1010 then 0x0 else (if i < 1012 then (if i < 1011 then 0x0 else 0x7e70) else (if i < 1013 then 0x0 else 0x8270)))) else (if i < 1021 then (if i < 1017 then 0x0 else (if i < 1019 then (if i < 1018 then 0x80c4 else 0x0) else (if i < 1020 then 0x0 else 0x8470))) else (if i < 1024 then (if i < 1022 then 0x0 else (if i < 1023 then 0x3b248 else 0x3b648)) else (if i < 1026 then (if i < 1025 then 0x3ae48 else 0x3b648) else 0x0)))) else (if i < 1042 then (if i < 1035 then (if i < 1031 then (if i < 1029 then 0x0 else (if i < 1030 then 0x8870 else 0x0)) else (if i < 1033 then 0x0 else (if i < 1034 then 0x86c4 else 0x0))) else (if i < 1038 then 0x0 else (if i < 1040 then (if i < 1039 then 0x44638 else 0x44a38) else 0x0))) else (if i < 1049 then (if i < 1045 then (if i < 1043 then 0x1c4a81ec6009c3c1c438 else (if i < 1044 then 0x23ea80a83c23e38 else 0x0)) else (if i < 1047 then (if i < 1046 then 0x8d0408a9c else 0x90c00a090) else (if i < 1048 then 0x90fc08ec40ae703a448 else 0x95040929c))) else (if i < 1052 then (if i < 1050 then 0x0 else (if i < 1051 then 0x0 else 0x96f80a670)) else (if i < 1054 then (if i < 1053 then 0xa870 else 0x92ec08ae4096cc0ac70) else (if i < 1055 then 0xa870 else 0x0)))))) else (if i < 1084 then (if i < 1070 then (if i < 1063 then (if i < 1059 then (if i < 1057 then 0x9c9c0a8703d048 else (if i < 1058 then 0x3d248 else 0x9cc409cbc3d448)) else (if i < 1061 then (if i < 1060 then 0x9acd08ebd04cad09c8509c820a47136c610a24a348493d6482fa3909c1409c1009c0c09c0809c0409c00 else 0x0) else (if i < 1062 then 0x45c38 else 0x0))) else (if i < 1066 then (if i < 1064 then 0xaa90 else 0x0) else 0x0)) else (if i < 1077 then (if i < 1073 then (if i < 1071 then 0x0 else (if i < 1072 then 0x0 else 0x94ec08ce40969c)) else 0x0) else (if i < 1080 then 0x0 else (if i < 1082 then 0x0 else (if i < 1083 then 0x9f04 else 0x0))))) else (if i < 1098 then (if i < 1091 then (if i < 1087 then (if i < 1085 then 0x0 else (if i < 1086 then 0x9c9c3d848 else 0x0)) else (if i < 1089 then (if i < 1088 then 0x989c3da48 else 0x9c9c0a8903dc48) else (if i < 1090 then 0x90ec09ac43de48 else 0x0))) else (if i < 1094 then (if i < 1092 then 0x0 else (if i < 1093 then 0x9cc43e048 else 0x0)) else (if i < 1096 then (if i < 1095 then 0x0 else 0xa1040ae70) else (if i < 1097 then 0x0 else 0x3b6a8)))) else (if i < 1105 then (if i < 1101 then (if i < 1099 then 0xa2c43e0803e048 else (if i < 1100 then 0xa8900a87041648 else 0x0)) else (if i < 1103 then (if i < 1102 then 0xa6cd0acb9052ad0a8850a8820a47542c6101c562fc390a8140a8100a80c0a8080a8040a800 else 0xa8c4) else (if i < 1104 then 0x44aa8 else 0x0))) else 0x0))))) else (if i < 1223 then (if i < 1167 then (if i < 1139 then (if i < 1125 then (if i < 1118 then (if i < 1115 then (if i < 1113 then 0x0 else (if i < 1114 then 0x0 else 0xb070)) else 0x0) else (if i < 1121 then (if i < 1119 then 0x0 else (if i < 1120 then 0x0 else 0xb670)) else (if i < 1123 then 0x0 else (if i < 1124 then 0x0 else 0xb4c43e248)))) else (if i < 1132 then (if i < 1128 then 0x0 else (if i < 1130 then 0x0 else (if i < 1131 then 0xb904 else 0xbc70))) else (if i < 1135 then 0x0 else (if i < 1137 then (if i < 1136 then 0xbac43e048 else 0x0) else 0x0)))) else (if i < 1153 then (if i < 1146 then (if i < 1142 then (if i < 1140 then 0x0 else (if i < 1141 then 0xc070 else 0x0)) else (if i < 1144 then (if i < 1143 then 0x0 else 0xbec4) else (if i < 1145 then 0x0 else 0xc470))) else (if i < 1149 then (if i < 1147 then 0x0 else (if i < 1148 then 0x0 else 0xc2c4)) else 0x0)) else (if i < 1160 then (if i < 1156 then (if i < 1154 then 0xcac4 else (if i < 1155 then 0x44238 else 0x44a38)) else (if i < 1158 then 0x0 else (if i < 1159 then 0xd070 else 0x0))) else (if i < 1163 then 0x0 else (if i < 1165 then (if i < 1164 then 0x0 else 0xcec4) else 0x0))))) else (if i < 1195 then (if i < 1181 then (if i < 1174 then (if i < 1170 then (if i < 1168 then 0xd5040d29c else (if i < 1169 then 0xd9040d69c else 0xde70)) else (if i < 1172 then (if i < 1171 then 0xd6ec0d2e40dacc0e070 else 0x0) else (if i < 1173 then 0x0 else 0xd8ec0d4e40da9c))) else (if i < 1177 then (if i < 1175 then 0x0 else (if i < 1176 then 0x0 else 0xdcc4)) else (if i < 1179 then 0x0 else (if i < 1180 then 0x0 else 0xe2c4)))) else (if i < 1188 then (if i < 1184 then (if i < 1182 then 0x0 else (if i < 1183 then 0x0 else 0xe670)) else 0x0) else (if i < 1191 then (if i < 1189 then 0x0 else (if i < 1190 then 0xe4c4 else 0x0)) else (if i < 1193 then 0x0 else (if i < 1194 then 0x0 else 0x1c4341c430))))) else (if i < 1209 then (if i < 1202 then (if i < 1198 then (if i < 1196 then 0x23e3423e30 else (if i < 1197 then 0x25c6803e3c else 0x23e06)) else (if i < 1200 then (if i < 1199 then 0x0 else 0x1c4502b838) else (if i < 1201 then 0x23e502ba38 else 0x1ebc182b00ea98))) else (if i < 1205 then (if i < 1203 then 0xe9041c4e01c4502e638 else (if i < 1204 then 0x0 else 0xe8fc)) else (if i < 1207 then (if i < 1206 then 0xeb0423ee00207425e6823e502e838 else 0xecf4) else (if i < 1208 then 0x1c4502c8482f038 else 0x0)))) else (if i < 1216 then (if i < 1212 then (if i < 1210 then 0xf3040f498108542ce48 else (if i < 1211 then 0xf2cc110542d048 else 0xf9040f69c)) else (if i < 1214 then (if i < 1213 then 0xfb041089c11a70 else 0xfd041089c11c70) else (if i < 1215 then 0x100ce102cd0fecc056ad08a85116721187111e702d6612d2492ca3910814108101080c108081080410800 else 0x10904106fc108f40f6ec108e40d2dc104cc12070))) else (if i < 1219 then (if i < 1217 then 0x10f041089c else (if i < 1218 then 0x42ad0fa9e0fc9d0fe9c11292114722d4492cc3911014110101100c110081100411000 else 0x1110408cdc1009c)) else (if i < 1221 then (if i < 1220 then 0x11104058dc1029c else 0x1110410efc110f40f8ec110e40d4dc1049c) else (if i < 1222 then 0x111041069c else 0x111041089c))))))) else (if i < 1279 then (if i < 1251 then (if i < 1237 then (if i < 1230 then (if i < 1226 then (if i < 1224 then 0x112fc10cc412270 else (if i < 1225 then 0x1150410a9c12270 else 0x0)) else (if i < 1228 then 0x0 else (if i < 1229 then 0x0 else 0x126c4))) else (if i < 1233 then (if i < 1231 then 0x0 else (if i < 1232 then 0x0 else 0x128c4)) else (if i < 1235 then (if i < 1234 then 0x1c4441c44030e38 else 0x246c23e4423e4031838) else (if i < 1236 then 0x0 else 0x1c4541c44c30e48)))) else (if i < 1244 then (if i < 1240 then (if i < 1238 then 0x327423e5423e4c31848 else (if i < 1239 then 0x1c4b81c47033648 else 0x23eb823e9039a48)) else (if i < 1242 then (if i < 1241 then 0x12ac4 else 0x2c4184b8142981d290) else (if i < 1243 then 0x12d041c4e81dc9013c741c4703246034248 else 0x144c01da90))) else (if i < 1247 then (if i < 1245 then 0x144f01e090 else (if i < 1246 then 0x12cfc144f01e2901447432660 else 0x1dab8148981e0901da7034448)) else (if i < 1249 then (if i < 1248 then 0x1310413c9c21a70 else 0x1330425270) else (if i < 1250 then 0x138fc13cc413cbc26670 else 0x136ce13acd134cc13cbd13cba05aad08e85146721fc71268703286131e492fe3913c1413c1013c0c13c0813c0413c00))))) else (if i < 1265 then (if i < 1258 then (if i < 1254 then (if i < 1252 then 0x0 else (if i < 1253 then 0x144f8132f425670 else 0x13f0413c9c)) else (if i < 1256 then (if i < 1255 then 0x1410412e9c else 0x1430423ee813c9c23e9026c703a648) else (if i < 1257 then 0x136f4144cc090ac28070 else 0x130c6138c5134c4144bd144ba044851487224c7128270320493003914414144101440c144081440414400))) else (if i < 1261 then (if i < 1259 then 0x144fc144ec05cdc13ac428470 else (if i < 1260 then 0x144fc13cc428870 else 0x148fc288e8146c4288b8288703a848)) else (if i < 1263 then (if i < 1262 then 0x14ac4 else 0x14cc4) else (if i < 1264 then 0x23e70 else 0x0)))) else (if i < 1272 then (if i < 1268 then (if i < 1266 then 0x0 else (if i < 1267 then 0x14ec4 else 0x0)) else (if i < 1270 then (if i < 1269 then 0x153041509c else 0x155041dc901647432e60) else (if i < 1271 then 0x154cc170c01da9016c7433060 else 0x157041649c21a70))) else (if i < 1275 then (if i < 1273 then 0x159041649c25270 else (if i < 1274 then 0x15cce15ecd15acc05ead09285174721ee71268703326132a493023916414164101640c164081640416400 else 0x16504162fc164f4164ec0f6e40d6dc160cc26a70)) else (if i < 1277 then (if i < 1276 then 0x16b041649c else 0x46ad1569e1589d15a9c16e921727232c493043916c1416c1016c0c16c0816c0416c00) else (if i < 1278 then 0x16d04094dc15c9c else 0x16d04060dc15e9c)))))) else (if i < 1307 then (if i < 1293 then (if i < 1286 then (if i < 1282 then (if i < 1280 then 0x16d0416afc16cf416cec0f8e40d8dc1609c else (if i < 1281 then 0x16d041629c else 0x16d041649c)) else (if i < 1284 then (if i < 1283 then 0x16efc168c428670 else 0x170fc168c428870) else (if i < 1285 then 0x173041669c28670 else 0x0))) else (if i < 1289 then 0x0 else (if i < 1291 then (if i < 1290 then 0x0 else 0x22270) else 0x0))) else (if i < 1300 then (if i < 1296 then 0x0 else (if i < 1298 then (if i < 1297 then 0x17b04 else 0x176c4) else (if i < 1299 then 0x178c4 else 0x0))) else (if i < 1303 then (if i < 1301 then 0x22070 else 0x0) else (if i < 1305 then 0x0 else (if i < 1306 then 0x0 else 0x17cc4))))) else (if i < 1321 then (if i < 1314 then (if i < 1310 then (if i < 1308 then 0x17ec4 else 0x0) else 0x0) else (if i < 1317 then (if i < 1315 then 0x1c45c1c45835448 else 0x0) else (if i < 1319 then (if i < 1318 then 0x12a74 else 0x12a7404064) else (if i < 1320 then 0x1c40e else 0x0)))) else (if i < 1328 then (if i < 1324 then (if i < 1322 then 0x1c4741c46435460 else (if i < 1323 then 0x0 else 0x1c4741c46c35c60)) else (if i < 1326 then (if i < 1325 then 0x1c4c01c4981f67036460 else 0x1c4c0) else (if i < 1327 then 0x0 else 0x1c4f01c4981fa7036860))) else (if i < 1331 then (if i < 1329 then 0x1c4f0 else (if i < 1330 then 0x23e70 else 0x20670)) else (if i < 1333 then (if i < 1332 then 0x21870 else 0x20c70) else (if i < 1334 then 0x21e70 else 0x0))))))))) else (if i < 1557 then (if i < 1446 then (if i < 1390 then (if i < 1362 then (if i < 1348 then (if i < 1341 then (if i < 1338 then (if i < 1336 then 0x1f470 else (if i < 1337 then 0x1c4982007036a60 else 0x20870)) else (if i < 1339 then 0x20e70 else (if i < 1340 then 0x18af822470 else 0x18af822670))) else (if i < 1344 then (if i < 1342 then 0x18af8156ec0fae418a9c22870 else (if i < 1343 then 0x22a70 else 0x22c70)) else (if i < 1346 then (if i < 1345 then 0x22e70 else 0x23070) else (if i < 1347 then 0x23270 else 0x23670)))) else (if i < 1355 then (if i < 1351 then (if i < 1349 then 0x23870 else (if i < 1350 then 0x23a70 else 0x23e70)) else (if i < 1353 then (if i < 1352 then 0x24070 else 0x24270) else (if i < 1354 then 0x1810424470 else 0x24670))) else (if i < 1358 then (if i < 1356 then 0x158ec0fce418a9c25470 else (if i < 1357 then 0x25870 else 0x25a70)) else (if i < 1360 then (if i < 1359 then 0x25c70 else 0x183041088c25e70) else (if i < 1361 then 0x26070 else 0x185041649426c70))))) else (if i < 1376 then (if i < 1369 then (if i < 1365 then (if i < 1363 then 0x15cec100e418acc096ac26e70 else (if i < 1364 then 0x18b0027070 else 0x18b0015eec102e418acc062ac27270)) else (if i < 1367 then (if i < 1366 then 0x18acd18aca18ac518ac2154be160bd15abc0f2b6104b50feb40daad048851de721f0712747035e6134e493063918a1418a1018a0c18a0818a0418a00 else 0x162ec106e418acc27670) else (if i < 1368 then 0x27870 else 0x164ec186cc))) else (if i < 1372 then (if i < 1370 then 0x150ec108e4188cc27c70 else (if i < 1371 then 0x164ec108e418acc27e70 else 0x24a70)) else (if i < 1374 then (if i < 1373 then 0x23e70 else 0x0) else 0x23e70))) else (if i < 1383 then (if i < 1379 then (if i < 1377 then 0x0 else (if i < 1378 then 0x23e70 else 0x18f041669426c70)) else (if i < 1381 then (if i < 1380 then 0x190f822470 else 0x23e70) else (if i < 1382 then 0x10ae4190cc27e70 else 0x0))) else (if i < 1386 then 0x23e70 else (if i < 1388 then (if i < 1387 then 0x23e70 else 0x0) else (if i < 1389 then 0x0 else 0x1949c23e70)))))) else (if i < 1418 then (if i < 1404 then (if i < 1397 then (if i < 1393 then (if i < 1391 then 0x0 else (if i < 1392 then 0x1949c else 0x192cd12ebd064ad098851f27136061350493083919414194101940c194081940419400)) else 0x0) else (if i < 1400 then (if i < 1398 then 0x0 else (if i < 1399 then 0x194c4 else 0x0)) else (if i < 1402 then (if i < 1401 then 0x0 else 0x1c47c1c4782007037260) else (if i < 1403 then 0x1aef8130ec1aa9c22470 else 0x1c49c23e70)))) else (if i < 1411 then (if i < 1407 then (if i < 1405 then 0x1c4c8 else (if i < 1406 then 0x1c4f8 else 0x132ec)) else (if i < 1409 then (if i < 1408 then 0x0 else 0x1c49c) else (if i < 1410 then 0x1c49c else 0x7a84))) else (if i < 1414 then (if i < 1412 then 0x1c484 else (if i < 1413 then 0x1c49c1c48437280 else 0x1c49c1c484)) else (if i < 1416 then (if i < 1415 then 0x1949c1c48c else 0x1c49c1c48c37480) else (if i < 1417 then 0x1c49c1c48c else 0xa84))))) else (if i < 1432 then (if i < 1425 then (if i < 1421 then (if i < 1419 then 0x1c49c1c49420090376803e448 else (if i < 1420 then 0x1c49c1c494 else 0x0)) else (if i < 1423 then (if i < 1422 then 0x1c4c8 else 0x1c4f8136ec1aacc1c4c809aac04c84) else (if i < 1424 then 0x1a904138ec1aac41aabc else 0x1aacd1aaca1acc212cbe13abd134bc0e8b6066ad04a851fe71370613524930c391aa141aa101aa0c1aa081aa041aa00))) else (if i < 1428 then (if i < 1426 then 0x1c4a41c4a009c84 else (if i < 1427 then 0x1c4cc1c4ac else 0x1bf041c4cc1c4bc0baac3e648)) else (if i < 1430 then (if i < 1429 then 0x1c4cc0c2ac else 0x1c4cc1c4c40b2ac) else (if i < 1431 then 0x1c4cc1c4c40b4ac else 0x1c5001a8fc13cbc)))) else (if i < 1439 then (if i < 1435 then (if i < 1433 then 0x1c4c41c4bc else (if i < 1434 then 0x1c4c41c4bc else 0x1c4c41c4bc1c4b4)) else (if i < 1437 then (if i < 1436 then 0x1aacd13cbd068ad09c8520071372613544930e391c4141c4101c40c1c4081c4041c400 else 0x1c4d41c4d01aacc13cbc068ac) else (if i < 1438 then 0x1c5041c4fc14aec0bedc else 0x1c5041b8fc14cec1c4dc))) else (if i < 1442 then (if i < 1440 then 0x1c5041b0fc14eec080dc else (if i < 1441 then 0x1c5041b2fc1c4ec086dc else 0x1c4f41c4ec1c4dc)) else (if i < 1444 then (if i < 1443 then 0x1c1041c4fc19cf4178ec1c4e40e4dc else 0x1c5041b4fc1c4f4168ec0f0e40c8dc1accc27a70) else (if i < 1445 then 0x1c5041b6fc1c4f4168ec10ce40dcdc1aecc27e70 else 0x1c5041bafc1c4f41c4ec126e40cadc))))))) else (if i < 1501 then (if i < 1473 then (if i < 1459 then (if i < 1452 then (if i < 1449 then (if i < 1447 then 0x1c5041bcfc1a0f417eec1c4e40cedc else (if i < 1448 then 0x1c3041c4fc1c4f41c4ec128e40e2dc else 0x0)) else (if i < 1450 then 0x1c4c4 else (if i < 1451 then 0x0 else 0x1c4c4))) else (if i < 1455 then (if i < 1453 then 0xece4 else 0x0) else (if i < 1457 then 0x0 else (if i < 1458 then 0x0 else 0x19cc4)))) else (if i < 1466 then (if i < 1462 then 0x0 else (if i < 1464 then (if i < 1463 then 0x1c4c4 else 0x0) else 0x0)) else (if i < 1469 then (if i < 1467 then 0x0 else (if i < 1468 then 0x1a0c4 else 0x0)) else (if i < 1471 then (if i < 1470 then 0x0 else 0x1c4c4) else 0x0)))) else (if i < 1487 then (if i < 1480 then (if i < 1476 then (if i < 1474 then 0x0 else (if i < 1475 then 0x0 else 0x1949c23e903e848)) else 0x0) else 0x0) else (if i < 1494 then (if i < 1490 then (if i < 1488 then 0x0 else (if i < 1489 then 0x24e90 else 0x0)) else 0x0) else (if i < 1497 then (if i < 1495 then 0x25090 else 0x0) else 0x0)))) else (if i < 1529 then (if i < 1515 then 0x0 else (if i < 1522 then (if i < 1518 then 0x0 else (if i < 1520 then (if i < 1519 then 0x16aec10ee418a9c else 0x0) else 0x0)) else 0x0)) else (if i < 1543 then (if i < 1536 then (if i < 1532 then 0x0 else (if i < 1534 then (if i < 1533 then 0x0 else 0x110b41829c) else (if i < 1535 then 0x1dac021490 else 0x1dac016cbc1849c24c90))) else 0x0) else (if i < 1550 then (if i < 1546 then (if i < 1544 then 0x0 else (if i < 1545 then 0x0 else 0x16cec1869c)) else (if i < 1548 then (if i < 1547 then 0x152ec110e41889c else 0x16cec110e418a9c) else 0x0)) else 0x0))))) else (if i < 1668 then (if i < 1612 then (if i < 1584 then (if i < 1570 then 0x0 else (if i < 1577 then 0x0 else (if i < 1580 then (if i < 1578 then 0x0 else (if i < 1579 then 0x0 else 0x9eac)) else 0x0))) else (if i < 1598 then (if i < 1591 then 0x0 else (if i < 1594 then 0x0 else (if i < 1596 then (if i < 1595 then 0x18c9c else 0x0) else 0x0))) else (if i < 1605 then 0x0 else (if i < 1608 then 0x0 else (if i < 1610 then 0x0 else (if i < 1611 then 0x54ad1809e1d69235649310391ce141ce101ce0c1ce081ce041ce00 else 0x1cf0417aec0b8dc)))))) else (if i < 1640 then (if i < 1626 then (if i < 1619 then (if i < 1615 then (if i < 1613 then 0x1cf0406adc else 0x1cf04) else (if i < 1617 then (if i < 1616 then 0x1cf043ea48 else 0x1cf04) else (if i < 1618 then 0x1cf04 else 0x0))) else 0x0) else (if i < 1633 then 0x0 else (if i < 1636 then (if i < 1634 then 0x1949c else (if i < 1635 then 0x19a9c else 0x1c49c)) else (if i < 1638 then (if i < 1637 then 0x13eec1aa9c else 0x1c49c) else (if i < 1639 then 0x1c49c else 0x0))))) else (if i < 1654 then (if i < 1647 then 0x0 else (if i < 1650 then (if i < 1648 then 0x0 else (if i < 1649 then 0x140ec1929c else 0x1949c)) else (if i < 1652 then (if i < 1651 then 0x1d1041969c3ec48 else 0x1989c) else 0x1c49c))) else (if i < 1661 then (if i < 1657 then (if i < 1655 then 0x23e90 else (if i < 1656 then 0x1d30423e9000474 else 0x1def0142ec1aa9c224903ee48)) else (if i < 1659 then (if i < 1658 then 0x1c49c23e903f048 else 0x0) else (if i < 1660 then 0x0 else 0x1a8f4144bc))) else (if i < 1664 then (if i < 1662 then 0x0 else (if i < 1663 then 0x144ec1aac4 else 0x1d504170ec112e41aec428a70)) else (if i < 1666 then (if i < 1665 then 0x0 else 0x1b0c4) else (if i < 1667 then 0x1b2c4 else 0x1b6c4))))))) else (if i < 1724 then (if i < 1696 then (if i < 1682 then (if i < 1675 then (if i < 1671 then (if i < 1669 then 0x1b8c4 else (if i < 1670 then 0x1bac4 else 0x1bcc4)) else (if i < 1673 then (if i < 1672 then 0x1bef43f248 else 0x0) else 0x0)) else (if i < 1678 then (if i < 1676 then 0x0 else 0x1c4c4) else 0x0)) else (if i < 1689 then (if i < 1685 then 0x0 else (if i < 1687 then (if i < 1686 then 0x0 else 0x1c4c4) else (if i < 1688 then 0x1c4c4 else 0x19cc4))) else (if i < 1692 then (if i < 1690 then 0x19ec4 else (if i < 1691 then 0x1c4c43f448 else 0x1d4fc1c4c428c70)) else (if i < 1694 then 0x1c4c4 else (if i < 1695 then 0x1a0c4 else 0x1a2c4))))) else (if i < 1710 then (if i < 1703 then (if i < 1699 then (if i < 1697 then 0x1a4c4 else (if i < 1698 then 0x1a6c4 else 0x1c0c4)) else (if i < 1701 then (if i < 1700 then 0x1c2c4 else 0x1c4c4) else 0x0)) else (if i < 1706 then (if i < 1704 then 0x1c4f4 else (if i < 1705 then 0x1c8c4 else 0x1d6fc1cac43f648)) else 0x0)) else (if i < 1717 then (if i < 1713 then (if i < 1711 then 0x0 else (if i < 1712 then 0x0 else 0x1c4c4)) else (if i < 1715 then (if i < 1714 then 0x1d904 else 0x0) else 0x0)) else (if i < 1720 then 0x0 else (if i < 1722 then 0x0 else (if i < 1723 then 0x4ead18e9d172951e272256712827035849312391da141da101da0c1da081da041da00 else 0x1db040a0dc28070)))))) else (if i < 1752 then (if i < 1738 then (if i < 1731 then (if i < 1727 then (if i < 1725 then 0x1db0406cdc28470 else (if i < 1726 then 0x1db0428870 else 0x1dafc114e41909c28a70)) else (if i < 1729 then (if i < 1728 then 0x0 else 0x1dcf4116e41decc27e703f848) else (if i < 1730 then 0x1e0fc288b8 else 0x1e2fc1dcc4288b83fa48))) else (if i < 1734 then 0x0 else (if i < 1736 then (if i < 1735 then 0x23e70 else 0x0) else 0x0))) else (if i < 1745 then (if i < 1741 then (if i < 1739 then 0x1e6c4 else 0x0) else (if i < 1743 then (if i < 1742 then 0x0 else 0x23e7039660) else 0x0)) else (if i < 1748 then 0x0 else (if i < 1750 then (if i < 1749 then 0x0 else 0x1eac4) else (if i < 1751 then 0x0 else 0x23e0a))))) else (if i < 1766 then (if i < 1759 then (if i < 1755 then (if i < 1753 then 0x844c else 0x0) else (if i < 1757 then (if i < 1756 then 0x1ecc4 else 0x23e4c3f048) else (if i < 1758 then 0x367423e5440248 else 0x23eb823e9023e7040e48))) else (if i < 1762 then (if i < 1760 then 0x23eb823e70 else (if i < 1761 then 0x23ee823e9023e7041248 else 0x23ee823e70)) else (if i < 1764 then (if i < 1763 then 0x200902007040448 else 0x23e90) else (if i < 1765 then 0x23e90 else 0x1f0f0226e8224902247041848)))) else (if i < 1773 then (if i < 1769 then (if i < 1767 then 0x23e9023e7041a48 else (if i < 1768 then 0x1eef427ee8118e41f0cc27e7043448 else 0x23e9041c48)) else (if i < 1771 then (if i < 1770 then 0x23e902007423e7041e48 else 0x0) else (if i < 1772 then 0x1c40e else 0x200c4200bc))) else (if i < 1776 then (if i < 1774 then 0x1fecd1f8c527ab906ead0a48520075200724086101656406493143920014200102000c200082000420000 else (if i < 1775 then 0x200c4 else 0x23e5c23e58)) else (if i < 1778 then (if i < 1777 then 0x23ec0 else 0x23ef025870) else 0x0)))))))))) else (if i < 2670 then (if i < 2225 then (if i < 2002 then (if i < 1891 then (if i < 1835 then (if i < 1807 then (if i < 1793 then (if i < 1786 then (if i < 1783 then (if i < 1781 then 0x254e8 else (if i < 1782 then 0x0 else 0x23e74)) else (if i < 1784 then 0x25c7007c64 else (if i < 1785 then 0x23e6441a60 else 0x23e64))) else (if i < 1789 then (if i < 1787 then 0x23e7423e64 else (if i < 1788 then 0x1f47423e6c42060 else 0x1f47423e6c)) else (if i < 1791 then (if i < 1790 then 0x23e7423e6c else 0x23ec023e9842460) else (if i < 1792 then 0x2607000c64 else 0x0)))) else (if i < 1800 then (if i < 1796 then (if i < 1794 then 0x2130423ef023e981f89426c7042a60 else (if i < 1795 then 0x214fc28870 else 0x0)) else (if i < 1798 then (if i < 1797 then 0x23e7c23e782007443060 else 0x23e9c23e94) else (if i < 1799 then 0x0 else 0x23ef826ee8224cc23ec80a6ac2789005284))) else (if i < 1803 then (if i < 1801 then 0x224cd224ca212c6228ba272b9274b80eab6070ad27091050851fe7542661022563163922414224102240c224082240422400 else (if i < 1802 then 0x23ea423ea00a884 else 0x23ecc23eac)) else (if i < 1805 then (if i < 1804 then 0x2390423ecc0bcac else 0x23ecc0b0ac) else (if i < 1806 then 0x23ecc0c4ac else 0x23ecc23ebc0b6ac))))) else (if i < 1821 then (if i < 1814 then (if i < 1810 then (if i < 1808 then 0x23ec4200bc else (if i < 1809 then 0x23ec4202bc23eb4432a80386c else 0x224cd27eb9072ad0a8852007543061024563183923e1423e1023e0c23e0823e0423e00)) else (if i < 1812 then (if i < 1811 then 0x23ed423ed0224cc27eb8072ac else 0x23f0423efc0c0dc) else (if i < 1813 then 0x23f04232fc23edc else 0x23f0422afc27ee807edc226cc))) else (if i < 1817 then (if i < 1815 then 0x23f0422cfc082dc else (if i < 1816 then 0x23f0422efc088dc else 0x23ef4204ec23edc430d8)) else (if i < 1819 then (if i < 1818 then 0x23b0423efc216f4208ec23ee40e6dc else 0x23d0423efc23ef4210ec0eee40c6dc) else (if i < 1820 then 0x23f04230fc21af423eec27ee811ae40dedc228cc else 0x23f04234fc23ef420aec124e40ccdc)))) else (if i < 1828 then (if i < 1824 then (if i < 1822 then 0x23f04236fc21cf420eec23ee40d0dc else (if i < 1823 then 0x24cfc21ac428870 else 0x214f428ae8224c4)) else (if i < 1826 then (if i < 1825 then 0x23ec4 else 0x252f411ce4254cc) else (if i < 1827 then 0x256fc252c4288b8 else 0x27ecd27eca276c5262be26abd268bc0f4b6120b511eb40e0ad26e9e2729d2749c076850ac654364931a3927e1427e1027e0c27e0827e0427e00))) else (if i < 1831 then (if i < 1829 then 0x280c6284c5282c4078ad2649626695268940ae6531c3928814288102880c288082880428800 else (if i < 1830 then 0x28cfc288ec122e428ac427e94 else 0x0)) else 0x0)))) else (if i < 1863 then (if i < 1849 then (if i < 1842 then (if i < 1838 then (if i < 1836 then 0x1c40e else (if i < 1837 then 0x23e0a else 0x0)) else 0x0) else (if i < 1845 then 0x0 else (if i < 1847 then 0x0 else (if i < 1848 then 0x28eb03fc4844238 else 0x3fe4844a38)))) else (if i < 1856 then (if i < 1852 then (if i < 1850 then 0x0 else (if i < 1851 then 0x0 else 0x44a38)) else (if i < 1854 then (if i < 1853 then 0x29470 else 0x296b0) else (if i < 1855 then 0x0 else 0x29304))) else (if i < 1859 then (if i < 1857 then 0x290c440048 else 0x0) else (if i < 1861 then (if i < 1860 then 0x0 else 0x29a70) else 0x0)))) else (if i < 1877 then (if i < 1870 then (if i < 1866 then (if i < 1864 then 0x298c4 else 0x0) else 0x0) else (if i < 1873 then (if i < 1871 then 0x0 else (if i < 1872 then 0x0 else 0x29c70)) else (if i < 1875 then 0x0 else (if i < 1876 then 0x2a070 else 0x0)))) else (if i < 1884 then (if i < 1880 then (if i < 1878 then 0x0 else (if i < 1879 then 0x29ec4 else 0x0)) else (if i < 1882 then 0x0 else (if i < 1883 then 0x2a29c else 0x0))) else (if i < 1887 then (if i < 1885 then 0x2a670 else 0x0) else (if i < 1889 then (if i < 1888 then 0x2a49c else 0x2a4c4) else 0x0)))))) else (if i < 1946 then (if i < 1918 then (if i < 1904 then (if i < 1897 then (if i < 1894 then 0x0 else (if i < 1895 then 0x2aa70 else 0x0)) else (if i < 1900 then (if i < 1898 then 0x0 else (if i < 1899 then 0x2a8c4 else 0x2ad04)) else 0x0)) else (if i < 1911 then (if i < 1907 then 0x0 else (if i < 1909 then (if i < 1908 then 0x0 else 0x2b470) else (if i < 1910 then 0x2acdc else 0x0))) else (if i < 1914 then (if i < 1912 then 0x2b304 else (if i < 1913 then 0x2ae9c else 0x2b0c4)) else 0x0))) else (if i < 1932 then (if i < 1925 then 0x0 else (if i < 1928 then (if i < 1926 then 0x0 else (if i < 1927 then 0x0 else 0x2b670)) else (if i < 1930 then 0x0 else (if i < 1931 then 0x0 else 0x2ba70)))) else (if i < 1939 then (if i < 1935 then (if i < 1933 then 0x0 else (if i < 1934 then 0x0 else 0x2b8c4)) else 0x0) else (if i < 1942 then (if i < 1940 then 0x0 else (if i < 1941 then 0x2be9c else 0x2c270)) else (if i < 1944 then 0x0 else (if i < 1945 then 0x2c0c4 else 0x0)))))) else (if i < 1974 then (if i < 1960 then (if i < 1953 then 0x0 else (if i < 1956 then (if i < 1954 then 0x2c8c4 else (if i < 1955 then 0x2cd042ca9c else 0x2d1042ce9c)) else (if i < 1958 then (if i < 1957 then 0x2d5042d29c else 0x2d904) else (if i < 1959 then 0x0 else 0x2db0444a38)))) else (if i < 1967 then (if i < 1963 then (if i < 1961 then 0x2e0542e04c else (if i < 1962 then 0x2dd042e470 else 0x43aa92dc9e2e2922e0142e0102e00c2e0082e0042e000)) else (if i < 1965 then (if i < 1964 then 0x2e104 else 0x2e1042e0e4) else (if i < 1966 then 0x2e104 else 0x2e2fc2dec4))) else (if i < 1970 then (if i < 1968 then 0x0 else (if i < 1969 then 0x0 else 0x2e870)) else (if i < 1972 then (if i < 1971 then 0x2e0e4 else 0x0) else (if i < 1973 then 0x2e6c4 else 0x0))))) else (if i < 1988 then (if i < 1981 then (if i < 1977 then 0x0 else (if i < 1979 then 0x0 else (if i < 1980 then 0x0 else 0x2ee70))) else (if i < 1984 then (if i < 1982 then 0x2d8e4 else (if i < 1983 then 0x0 else 0x2ecc4)) else (if i < 1986 then (if i < 1985 then 0x2d8e4 else 0x0) else 0x0))) else (if i < 1995 then (if i < 1991 then (if i < 1989 then 0x2f0c4 else (if i < 1990 then 0x0 else 0x2f5042f29c)) else (if i < 1993 then (if i < 1992 then 0x0 else 0x2dae42c6dc44238) else (if i < 1994 then 0x44a38 else 0x2f870))) else (if i < 1998 then (if i < 1996 then 0x2e0e4 else (if i < 1997 then 0x0 else 0x2f6c4)) else (if i < 2000 then 0x0 else (if i < 2001 then 0x0 else 0x30842fc70)))))))) else (if i < 2113 then (if i < 2057 then (if i < 2029 then (if i < 2015 then (if i < 2008 then (if i < 2005 then (if i < 2003 then 0x2dae4 else (if i < 2004 then 0x0 else 0x2fac4)) else 0x0) else (if i < 2011 then (if i < 2009 then 0x300c031290 else (if i < 2010 then 0x300fc2fec431c70 else 0x305043029c)) else 0x0)) else (if i < 2022 then (if i < 2018 then (if i < 2016 then 0x306f82dce431670 else (if i < 2017 then 0x31870 else 0x302ec2f2e42cedc306cc31a70)) else (if i < 2020 then (if i < 2019 then 0x31870 else 0x0) else (if i < 2021 then 0x0 else 0x30e9c31870))) else (if i < 2025 then (if i < 2023 then 0x0 else (if i < 2024 then 0x30ec430ebc2c8ac else 0x30ccd2febd2deb52908d314713746935c5130e3d30e3a30e1430e1030e0c30e0830e0430e00)) else 0x0))) else (if i < 2043 then (if i < 2036 then 0x0 else (if i < 2039 then 0x0 else (if i < 2041 then (if i < 2040 then 0x2e0e4 else 0x304ec2f4e42d0dc3069c) else 0x0))) else (if i < 2050 then (if i < 2046 then 0x0 else (if i < 2048 then 0x0 else (if i < 2049 then 0x292b4 else 0x0))) else (if i < 2053 then (if i < 2051 then 0x0 else (if i < 2052 then 0x0 else 0x31104)) else (if i < 2055 then (if i < 2054 then 0x0 else 0x30e9c) else (if i < 2056 then 0x3089c else 0x30a9c)))))) else (if i < 2085 then (if i < 2071 then (if i < 2064 then (if i < 2060 then (if i < 2058 then 0x30e9c3189040250 else (if i < 2059 then 0x300ec2e2e430cc4 else 0x0)) else (if i < 2062 then (if i < 2061 then 0x0 else 0x30ec4) else (if i < 2063 then 0x0 else 0x3130431c70))) else (if i < 2067 then (if i < 2065 then 0x318903187042050 else (if i < 2066 then 0x0 else 0x316cd31ab92e4b52948d314754326903c65034560284e3183d3183a31814318103180c318083180431800)) else (if i < 2069 then (if i < 2068 then 0x318c4 else 0x0) else 0x0))) else (if i < 2078 then (if i < 2074 then (if i < 2072 then 0x0 else (if i < 2073 then 0x38c50 else 0x320b834488)) else (if i < 2076 then (if i < 2075 then 0x326b835888 else 0x320fc31ec43a868) else (if i < 2077 then 0x326fc324c43fa68 else 0x32d0432a9c))) else (if i < 2081 then (if i < 2079 then 0x3310432e9c else 0x0) else (if i < 2083 then 0x0 else (if i < 2084 then 0x3908838c50 else 0x3ae5045e48))))) else (if i < 2099 then (if i < 2092 then (if i < 2088 then (if i < 2086 then 0x3b65046048 else (if i < 2087 then 0x0 else 0x3b650)) else (if i < 2090 then 0x0 else (if i < 2091 then 0x39868 else 0x0))) else (if i < 2095 then (if i < 2093 then 0x0 else (if i < 2094 then 0x334c43e050 else 0x0)) else (if i < 2097 then 0x0 else (if i < 2098 then 0x39a68 else 0x0)))) else (if i < 2106 then (if i < 2102 then (if i < 2100 then 0x0 else (if i < 2101 then 0x0 else 0x336c4)) else 0x0) else (if i < 2109 then 0x0 else (if i < 2111 then (if i < 2110 then 0x3390439e883b650 else 0x33e7433e6c) else (if i < 2112 then 0x33b043a268 else 0x3a0b133a9e3408a00e3e33e1433e1033e0c33e0833e0433e00))))))) else (if i < 2169 then (if i < 2141 then (if i < 2127 then (if i < 2120 then (if i < 2116 then (if i < 2114 then 0x33f04 else (if i < 2115 then 0x33f0433eec else 0x33f04)) else (if i < 2118 then (if i < 2117 then 0x340fc33cc4 else 0x3a488) else (if i < 2119 then 0x0 else 0x3a668))) else (if i < 2123 then (if i < 2121 then 0x33eec else 0x0) else (if i < 2125 then (if i < 2124 then 0x342c4 else 0x345043a868) else 0x0))) else (if i < 2134 then (if i < 2130 then (if i < 2128 then 0x0 else (if i < 2129 then 0x0 else 0x338ec322e43bc883ae50)) else (if i < 2132 then (if i < 2131 then 0x3c0883b650 else 0x3ca68) else (if i < 2133 then 0x33eec else 0x0))) else (if i < 2137 then (if i < 2135 then 0x346c4 else (if i < 2136 then 0x68c3dc68 else 0x338ec3de88)) else (if i < 2139 then (if i < 2138 then 0x3e088 else 0x348c43e0b03e050) else (if i < 2140 then 0x0 else 0x3e288))))) else (if i < 2155 then (if i < 2148 then (if i < 2144 then (if i < 2142 then 0x34d0434a9c else 0x0) else 0x0) else (if i < 2151 then 0x0 else (if i < 2153 then (if i < 2152 then 0x0 else 0x34ef833aec3ee68) else (if i < 2154 then 0x3f068 else 0x34aec32ee42d2dc34ecc3f868)))) else (if i < 2162 then (if i < 2158 then (if i < 2156 then 0x3f068 else (if i < 2157 then 0x0 else 0x3549c3f068)) else (if i < 2160 then (if i < 2159 then 0x0 else 0x354c4354b4) else (if i < 2161 then 0x352cd33cbd324b5334953e689376713e469354553545235c4a0123e35414354103540c354083540435400 else 0x0))) else (if i < 2165 then 0x0 else (if i < 2167 then 0x0 else (if i < 2168 then 0x3f488 else 0x0)))))) else (if i < 2197 then (if i < 2183 then (if i < 2176 then (if i < 2172 then 0x0 else (if i < 2174 then (if i < 2173 then 0x33eec else 0x34cec330e42d4dc34e9c) else 0x0)) else (if i < 2179 then 0x0 else (if i < 2181 then (if i < 2180 then 0x0 else 0x3f288) else 0x0))) else (if i < 2190 then (if i < 2186 then (if i < 2184 then 0x0 else (if i < 2185 then 0x0 else 0x357043f688)) else (if i < 2188 then (if i < 2187 then 0x0 else 0x3549c) else (if i < 2189 then 0x3509c else 0x3549c3f0883f050))) else (if i < 2193 then (if i < 2191 then 0x340ec326e4352c4 else 0x0) else (if i < 2195 then (if i < 2194 then 0x354c4 else 0x0) else (if i < 2196 then 0x359043fa68 else 0x40088))))) else (if i < 2211 then (if i < 2204 then (if i < 2200 then (if i < 2198 then 0x0 else (if i < 2199 then 0x0 else 0x35b04)) else 0x0) else 0x0) else (if i < 2218 then (if i < 2214 then (if i < 2212 then 0x0 else (if i < 2213 then 0x40268 else 0x35aec)) else (if i < 2216 then (if i < 2215 then 0x0 else 0x35cc4) else (if i < 2217 then 0x40c50 else 0x40e50))) else (if i < 2221 then (if i < 2219 then 0x41050 else (if i < 2220 then 0x41250 else 0x41450)) else (if i < 2223 then (if i < 2222 then 0x41650 else 0x35ef041850) else (if i < 2224 then 0x41a50 else 0x42050))))))))) else (if i < 2447 then (if i < 2336 then (if i < 2280 then (if i < 2252 then (if i < 2238 then (if i < 2231 then (if i < 2228 then (if i < 2226 then 0x43050 else (if i < 2227 then 0x332e42d6dc35ecc43450 else 0x41c50)) else (if i < 2229 then 0x0 else (if i < 2230 then 0x3727441e50 else 0x0))) else (if i < 2234 then (if i < 2232 then 0x372bc372b4 else (if i < 2233 then 0x370cd366c5328b53629d37275372723766a37462406510184e37214372103720c372083720437200 else 0x1c40e)) else 0x0)) else (if i < 2245 then 0x0 else (if i < 2248 then 0x0 else (if i < 2250 then 0x0 else (if i < 2251 then 0x36a9441a8843068 else 0x36abc))))) else (if i < 2266 then (if i < 2259 then (if i < 2255 then (if i < 2253 then 0x372bc else (if i < 2254 then 0x430e03767443068 else 0x0)) else (if i < 2257 then (if i < 2256 then 0x38acd388763926a38c1438c1038c0c38c0838c0438c00 else 0x3b6f83aecc3b6c8) else (if i < 2258 then 0x3aecd3aeca3b0ba39cb62c4ae3aa763be6a3ae143ae103ae0c3ae083ae043ae00 else 0x3aecd3ac763c26a3b6143b6103b60c3b6083b6043b600))) else (if i < 2262 then (if i < 2260 then 0x3b6b4 else (if i < 2261 then 0x3e0c03d2bc else 0x3b6e4)) else (if i < 2264 then (if i < 2263 then 0x3dec539eb53d0963d4953d6943e0143e0103e00c3e0083e0043e000 else 0x3f0903f07043050) else (if i < 2265 then 0x38c8c else 0x0)))) else (if i < 2273 then (if i < 2269 then (if i < 2267 then 0x0 else (if i < 2268 then 0x3a0e43aeb4 else 0x0)) else (if i < 2271 then (if i < 2270 then 0x3b6b4 else 0x3eecd3f8b93a2b53988d3e4754306902a4e4023a3f0143f0103f00c3f0083f0043f000) else (if i < 2272 then 0x3f0c4 else 0x3f2fc3e6bc3e08c))) else (if i < 2276 then (if i < 2274 then 0x41a8841a6841a50 else (if i < 2275 then 0x430e04306843050 else 0x0)) else (if i < 2278 then (if i < 2277 then 0x0 else 0x418cd410bd434b140c95430714046d4204a02c3e41a1441a1041a0c41a0841a0441a00) else (if i < 2279 then 0x23e0e else 0x428ce422c6430bd430ba40ab5432aa4269d436894085503a4e02e3e43014430104300c430084300443000)))))) else (if i < 2308 then (if i < 2294 then (if i < 2287 then (if i < 2283 then (if i < 2281 then 0x44af8442cc44ac8 else (if i < 2282 then 0x442cd442ca444ba43cb6438ae43e764506a44214442104420c442084420444200 else 0x442cd440764526a44a1444a1044a0c44a0844a0444a00)) else (if i < 2285 then (if i < 2284 then 0x44adc else 0x45cec44adc) else (if i < 2286 then 0x442dc43aac28e84 else 0x0))) else (if i < 2290 then (if i < 2288 then 0x44adc29684 else (if i < 2289 then 0x38c0e else 0x64510644d8644a864480644606444864438)) else (if i < 2292 then (if i < 2291 then 0x650d8682a872e8075e6083238 else 0x652d8684a8760608244883838) else (if i < 2293 then 0x64710680a872c807626083a38 else 0x64438)))) else (if i < 2301 then (if i < 2297 then (if i < 2295 then 0x644d8644a86446083e38 else (if i < 2296 then 0x1691016ea8184801686016838 else 0x6451067ea8730806446064438)) else (if i < 2299 then (if i < 2298 then 0x644a86446064438 else 0x64510644a8732806446084038) else (if i < 2300 then 0x169101688016838 else 0x645106448064438))) else (if i < 2304 then (if i < 2302 then 0x464a800298464807646046438 else (if i < 2303 then 0x644a8644807666064438 else 0x644d8688a8644606444883438)) else (if i < 2306 then (if i < 2305 then 0x656d868aa8644606444864438 else 0x248d824ea82486024838) else (if i < 2307 then 0x644d8686a86446064438 else 0x68ca8644806446064438))))) else (if i < 2322 then (if i < 2315 then (if i < 2311 then (if i < 2309 then 0x170a8168601e838 else (if i < 2310 then 0x250a8248602b438 else 0x6984a8804646046438)) else (if i < 2313 then (if i < 2312 then 0x68ea85de605de38 else 0x690a86446064438) else (if i < 2314 then 0x690a86906069038 else 0x4fc720d87206072038))) else (if i < 2318 then (if i < 2316 then 0x9e2a89dc609dc48 else (if i < 2317 then 0xaeca8ae660ae648 else 0x644d883638)) else (if i < 2320 then (if i < 2319 then 0x644d8644806444883c38 else 0x654d864438) else (if i < 2321 then 0x644806444864438 else 0x248d82488024838)))) else (if i < 2329 then (if i < 2325 then (if i < 2323 then 0x644d86448064438 else (if i < 2324 then 0x1688030638 else 0x2488029e38)) else (if i < 2327 then (if i < 2326 then 0x464a800c9846438 else 0x5e5105de805de38) else (if i < 2328 then 0x6448064438 else 0xafc720807686072038))) else (if i < 2332 then (if i < 2330 then 0x9dc809dc48 else (if i < 2331 then 0xae680ae660 else 0x64438)) else (if i < 2334 then (if i < 2333 then 0x64510692a8644806446086e38 else 0x644d8694a8644806446086c38) else (if i < 2335 then 0x658d887038 else 0x65ad887238))))))) else (if i < 2391 then (if i < 2363 then (if i < 2349 then (if i < 2342 then (if i < 2339 then (if i < 2337 then 0x10cc64480 else (if i < 2338 then 0x72402 else 0x65cd8644a8644606444887c38)) else (if i < 2340 then 0x464a801298464804646087838 else (if i < 2341 then 0x644a8644806446087a38 else 0x168a81686087438))) else (if i < 2345 then (if i < 2343 then 0x248a82486087638 else (if i < 2344 then 0x16984a0804646087e38 else 0x5dea85de6088038)) else (if i < 2347 then (if i < 2346 then 0x644a86446088238 else 0x14fc720d87206088438) else (if i < 2348 then 0x882a88826088238 else 0x9dca89dc60a0448)))) else (if i < 2356 then (if i < 2352 then (if i < 2350 then 0xae6a8ae660ae648 else (if i < 2351 then 0x690a86446088238 else 0x65ed8644a876a6088638)) else (if i < 2354 then (if i < 2353 then 0x64d10660d8018cc69aa864480644606444888838 else 0x662d869ca86446088a38) else (if i < 2355 then 0x1acc172a8168801686088c38 else 0x1ccc252a824880034682486088e38))) else (if i < 2359 then (if i < 2357 then 0x214401ecc3a2a83da60 else (if i < 2358 then 0x24cc024ac464a802a984ce804646089038 else 0x24cc4d680)) else (if i < 2361 then (if i < 2360 then 0x230501ef501ae5488d901cb50289903289026824488150e8003069024650246202e510184d02c3a0241802414024100240c024080240402400 else 0x212c5eb10022cc6a0a85de805de6089238) else (if i < 2362 then 0x24cc6a2a8644806446089438 else 0x26cc6a2a86a2806a26089638))))) else (if i < 2377 then (if i < 2370 then (if i < 2366 then (if i < 2364 then 0x26fc720d8720807206089838 else (if i < 2365 then 0x2ccc896a8894808946089438 else 0x2ecc9e4a89dc809dc60a0648)) else (if i < 2368 then (if i < 2367 then 0x30ccaeea8ae680ae660ae648 else 0x6a4a86446089438) else (if i < 2369 then 0x6a2a86446089a38 else 0x36cc6448089438))) else (if i < 2373 then (if i < 2371 then 0x38ccae680ae660 else (if i < 2372 then 0x664d88a838 else 0x66ad88a038)) else (if i < 2375 then (if i < 2374 then 0x666d803acc6448089e38 else 0x668d8644488a238) else (if i < 2376 then 0x0 else 0x16802)))) else (if i < 2384 then (if i < 2380 then (if i < 2378 then 0x16ad88a838 else (if i < 2379 then 0x24802 else 0x24ad889c38)) else (if i < 2382 then 0x0 else (if i < 2383 then 0x409846402 else 0x468d803aac042988a438))) else (if i < 2387 then (if i < 2385 then 0x5de02 else (if i < 2386 then 0x66ad88a638 else 0x64402)) else (if i < 2389 then (if i < 2388 then 0x66ad88a838 else 0x66a02) else (if i < 2390 then 0x66ad88aa38 else 0x3cfc72002)))))) else (if i < 2419 then (if i < 2405 then (if i < 2398 then (if i < 2394 then (if i < 2392 then 0x3efc728a876c608ac38 else 0x0) else (if i < 2396 then (if i < 2395 then 0x8a802 else 0x8aad88a838) else (if i < 2397 then 0x9dc02 else 0x9ded8a0048))) else (if i < 2401 then (if i < 2399 then 0xae602 else (if i < 2400 then 0xae8d8b0460 else 0x0)) else (if i < 2403 then (if i < 2402 then 0x6a6a8734807706004e3c64438 else 0x4eacb7448) else (if i < 2404 then 0x4d05046dd048ad04a9e0529205082054620564aa1e49b76489dc3904e1804e1404e1004e0c04e0804e0404e00 else 0xbb83804e12)))) else (if i < 2412 then (if i < 2408 then (if i < 2406 then 0x64438 else (if i < 2407 then 0x73680 else 0x62fc7388077260)) else (if i < 2410 then (if i < 2409 then 0x72002 else 0x654464510674d86b0a873a8064460644488b038) else (if i < 2411 then 0x6b2a88b238 else 0x8b638))) else (if i < 2415 then (if i < 2413 then 0x644488b838 else (if i < 2414 then 0x6b6a8644608be38 else 0x16cd8176a80786816860168488ba38)) else (if i < 2417 then (if i < 2416 then 0x24cd8256a807a6824860248488bc38 else 0x72683f660) else (if i < 2418 then 0x67443a4a80766840a60 else 0x46ad8018ac06e9855e8007c6846460464488c038))))) else (if i < 2433 then (if i < 2426 then (if i < 2422 then (if i < 2420 then 0x672c06514676d86b8a807e685de605de488c238 else (if i < 2421 then 0x678d86baa80806864460644488c438 else 0x6d44678d86bca80826867860678488c638)) else (if i < 2424 then (if i < 2423 then 0x6bcd8068cc6baa8084686ba606ba488c838 else 0x6afc720d872aa80866872060720488ca38) else (if i < 2425 then 0x8068 else 0x8868))) else (if i < 2429 then (if i < 2427 then 0x8c6d88c8a8080688c4608c4488c438 else (if i < 2428 then 0x9e0d89e6a8088709dc609dc489dc38 else 0xaead8086b8af0a808070ae6600804cae648ae638)) else (if i < 2431 then (if i < 2430 then 0x7f05074ed070bd082aa07c9e08482088520804d0804a0803d0803a0801808014080100800c080080800408000 else 0x6bea808a68644608c438) else (if i < 2432 then 0x9e8a808c709dc609dc48 else 0x6baa808e68644608cc38)))) else (if i < 2440 then (if i < 2436 then (if i < 2434 then 0x6c2a809068644608d238 else (if i < 2435 then 0x6451064480644488da38 else 0x649108de38)) else (if i < 2438 then (if i < 2437 then 0x644a88ea38 else 0x4671046cd8464a809298094884648077460464488e638) else (if i < 2439 then 0x64b1067cd8644a86448077660644488e838 else 0x64f10644808fe38))) else (if i < 2443 then (if i < 2441 then 0x98cc168801684890038 else (if i < 2442 then 0x9acc248800c250248488fc38 else 0x9f4409ccc36448)) else (if i < 2445 then (if i < 2444 then 0x53a80 else 0x54c80) else (if i < 2446 then 0xa2cc0a2ac464a80b0984644890238 else 0xa2cc0b2980c0884c280)))))))) else (if i < 2558 then (if i < 2502 then (if i < 2474 then (if i < 2460 then (if i < 2453 then (if i < 2450 then (if i < 2448 then 0xa10509ced098e548ad909ab50ac9a0ae990b4980be89446810bc69018650ba510a24d0a24a0b83a0a2180a2140a2100a20c0a2080a2040a200 else (if i < 2449 then 0x9f245ed100a0cc5de805de4890438 else 0xa2cc644806444890638)) else (if i < 2451 then 0xa6fc0b69872080778607204890838 else (if i < 2452 then 0xa8cc else 0xaacc))) else (if i < 2456 then (if i < 2454 then 0xa4cc0b698 else (if i < 2455 then 0xb8cc906809064890638 else 0xbacc9dc809dc489dc38)) else (if i < 2458 then (if i < 2457 then 0xbcccae680b1060ae638 else 0xc4cc6448090638) else (if i < 2459 then 0xc6cc9dc809dc48 else 0xc8cc6448091038)))) else (if i < 2467 then (if i < 2463 then (if i < 2461 then 0xcb446451092438 else (if i < 2462 then 0x66a02 else 0x95438)) else (if i < 2465 then (if i < 2464 then 0x6444894e38 else 0x94c38) else (if i < 2466 then 0x16802 else 0x95438))) else (if i < 2470 then (if i < 2468 then 0x24802 else 0x0) else (if i < 2472 then (if i < 2471 then 0xd09895038 else 0xd29846402) else (if i < 2473 then 0xcb1495238 else 0x95438))))) else (if i < 2488 then (if i < 2481 then (if i < 2477 then (if i < 2475 then 0x64402 else (if i < 2476 then 0xccfc95638 else 0xcecc72002)) else (if i < 2479 then 0x0 else (if i < 2480 then 0x95448 else 0x95402))) else (if i < 2484 then (if i < 2482 then 0xa0248 else (if i < 2483 then 0x9dc02 else 0xb0e60)) else (if i < 2486 then (if i < 2485 then 0xae602 else 0x0) else (if i < 2487 then 0xcb1495838 else 0x95a38)))) else (if i < 2495 then (if i < 2491 then (if i < 2489 then 0x5de02 else (if i < 2490 then 0xd6506444895c38 else 0x644489dc38)) else (if i < 2493 then (if i < 2492 then 0x644a8 else 0x16910168a816838) else (if i < 2494 then 0x64510644a864438 else 0x644a86444864438))) else (if i < 2498 then (if i < 2496 then 0x644d8644a877c606444884438 else (if i < 2497 then 0x248d8248a82686024838 else 0x644d8644a877a6064438)) else (if i < 2500 then (if i < 2499 then 0x168a81c838 else 0x248a82ce38) else (if i < 2501 then 0xda985808046438 else 0x5dea85de38)))))) else (if i < 2530 then (if i < 2516 then (if i < 2509 then (if i < 2505 then (if i < 2503 then 0x644a864438 else (if i < 2504 then 0xd8fc720d872038 else 0x9dca89dc48)) else (if i < 2507 then (if i < 2506 then 0xae6a8ae660 else 0x690a864438) else (if i < 2508 then 0xdcfc720d872038 else 0x64438))) else (if i < 2512 then (if i < 2510 then 0x169101684816838 else (if i < 2511 then 0x645106444864438 else 0x248d82484824838)) else (if i < 2514 then (if i < 2513 then 0x644d86444864438 else 0x168482ee38) else (if i < 2515 then 0x2484832038 else 0xe0984644846438)))) else (if i < 2523 then (if i < 2519 then (if i < 2517 then 0x5de485de38 else (if i < 2518 then 0x6444864438 else 0xdefc7204872038)) else (if i < 2521 then (if i < 2520 then 0x9dc489dc38 else 0xae660ae638) else 0x64438)) else (if i < 2526 then (if i < 2524 then 0x64438 else (if i < 2525 then 0x5df105ded8696a873c8077e605de4885c38 else 0x64510644d8698a873e80780606444885e38)) else (if i < 2528 then (if i < 2527 then 0x168d81684885a38 else 0x248d82484885438) else (if i < 2529 then 0x464d80e4984644886038 else 0x620d85de4886238))))) else (if i < 2544 then (if i < 2537 then (if i < 2533 then (if i < 2531 then 0x644d86444886438 else (if i < 2532 then 0xe2fc720a8782607204886638 else 0x864d88644886438)) else (if i < 2535 then (if i < 2534 then 0x9dcd89dc489dc38 else 0xae6d8b0260ae638) else (if i < 2536 then 0x6444886438 else 0x644a888238))) else (if i < 2540 then (if i < 2538 then 0xae6a8ae660 else (if i < 2539 then 0x6a8a864438 else 0xf71816910168d8174a81868018a60194480f63c16838)) else (if i < 2542 then (if i < 2541 then 0x249100f6e0248d8254a82648026a60276480f63c24838 else 0x5df105ded86aaa87408078a60826480f23c5de38) else (if i < 2543 then 0x64510644d86aca87428078c60828480f63c64438 else 0xf7380f3040f7000f2dc0f6acb7848ba838)))) else (if i < 2551 then (if i < 2547 then (if i < 2545 then 0xf3050f3020f4f20ecee0eae60f2dd0f2da0f2ad0f2aa0ee9e0fc920f882100621044aa7a49b7a481083a96839baa380f2180f2140f2100f20c0f2080f2040f200 else (if i < 2546 then 0xf3050f6dd0f6da0f6ad0f6aa0f09e0fe920fa82102621064aa7c49b7c4810a3a96a39bac380f6180f6140f6100f60c0f6080f6040f600 else 0x169101683416830)) else (if i < 2549 then (if i < 2548 then 0x24910168e00f63c2c438 else 0x46510472a811c9812e3c46438) else (if i < 2550 then 0x5df101563c5de38 else 0x645101683c64438))) else (if i < 2554 then (if i < 2552 then 0x7211011afc1803c72038 else (if i < 2553 then 0x168b0168508e438 else 0x11f44169181685093238)) else (if i < 2556 then (if i < 2555 then 0x168441684097038 else 0x97110168541684c97048) else (if i < 2557 then 0x9dd10168541684c9dc48 else 0x168e817cb816870a2848))))))) else (if i < 2614 then (if i < 2586 then (if i < 2572 then (if i < 2565 then (if i < 2561 then (if i < 2559 then 0x1234416920124c017eb81889016870a5e48 else (if i < 2560 then 0x180b81685c16858a8248 else 0x0)) else (if i < 2563 then (if i < 2562 then 0x1680e else 0x182c0) else (if i < 2564 then 0x1680e else 0xa83101687416864a8260))) else (if i < 2568 then (if i < 2566 then 0xae7101687416864ae660 else (if i < 2567 then 0x168741686cb1660 else 0x168f016898)) else (if i < 2570 then (if i < 2569 then 0x1692816898 else 0x12ec4168c01689818e70b5860) else (if i < 2571 then 0x12d05132f912edd12eda0f0ad12e9d12e9a01a960988e130821787218c7119070b3061a7e4996c3912e1812e1412e1012e0c12e0812e0412e00 else 0x12ec41687c16878)))) else (if i < 2579 then (if i < 2575 then (if i < 2573 then 0x168f8168c8 else (if i < 2574 then 0x16930168c8 else 0x168a4168a0)) else (if i < 2577 then (if i < 2576 then 0x168cc168c4 else 0x144cc0e8ac) else 0x168cc168ac)) else (if i < 2582 then (if i < 2580 then 0x146cc168c4168ac1309c else (if i < 2581 then 0x148cc168c4168ac else 0x168cc136c4168b4)) else (if i < 2584 then (if i < 2583 then 0x14ccc168c4168b4 else 0x46ac) else (if i < 2585 then 0x134cc168c4168bc19290 else 0x1553c))))) else (if i < 2600 then (if i < 2593 then (if i < 2589 then (if i < 2587 then 0x1553c else (if i < 2588 then 0x1693815704169000f2dc0f6ac else 0x1570515702158f2122ee11ee6156dd156da0f2ad12c9e17a92a804996e391561815614156101560c156081560415600)) else (if i < 2591 then (if i < 2590 then 0x168d4168d00f6ac else 0x16904168dc) else (if i < 2592 then 0x16904168dc else 0x1654416904168ec110dcb7e48))) else (if i < 2596 then (if i < 2594 then 0x16904168fc114dc else (if i < 2595 then 0x1690414afc168f410cdc else 0x168fc180f813af4168ec)) else (if i < 2598 then (if i < 2597 then 0x15705168dd168da0f6ad12e9e18092a8249970391681816814168101680c168081680416800 else 0x1690c1690815704168dc) else (if i < 2599 then 0x169441693c16914 else 0x169441613c16914)))) else (if i < 2607 then (if i < 2603 then (if i < 2601 then 0x1694415b3c1693416914 else (if i < 2602 then 0x1694415d3c1692416914 else 0x167441693c14f341412c129241691c11914bae38)) else (if i < 2605 then (if i < 2604 then 0x1694415f3c151341692c127241211c16914159041329c else 0x169441633c153341432c12b241691c16914) else (if i < 2606 then 0x17afd124ed180dd180da138c613cc513ec4180bd180ba0fe8519271a8449972391801818014180101800c180081800418000 else 0x16812))) else (if i < 2610 then (if i < 2608 then 0x16812 else (if i < 2609 then 0x1a83c64438 else 0x1a4cc1a8ac)) else (if i < 2612 then (if i < 2611 then 0x1a7050e8dd1a0ad1a29e1aa92ae649962391a8181a8141a8101a80c1a8081a8041a800 else 0x1a812) else (if i < 2613 then 0x1c83c64438 else 0x1c505168dd1b2ad1c29e1ca92a9649976391c8181c8141c8101c80c1c8081c8041c800)))))) else (if i < 2642 then (if i < 2628 then (if i < 2621 then (if i < 2617 then (if i < 2615 then 0x1c9441c73c1c9341c914 else (if i < 2616 then 0x1e83c64438 else 0x1e505168dd1d6ad1e29e1ea92a8249974391e8181e8141e8101e80c1e8081e8041e800)) else (if i < 2619 then (if i < 2618 then 0x1e9441e73c1e9241e914 else 0x248d82483424830) else (if i < 2620 then 0x464d81fe982103c46438 else 0x618d82363c5de38))) else (if i < 2624 then (if i < 2622 then 0x644d82483c64438 else (if i < 2623 then 0x1fcfc720a878e602603c72038 else 0x248b0248508ec38)) else (if i < 2626 then (if i < 2625 then 0x20144249182485093638 else 0x248442484097e38) else (if i < 2627 then 0x97ed8248542484c97e48 else 0x9dcd8248542484c9dc48)))) else (if i < 2635 then (if i < 2631 then (if i < 2629 then 0x248e825cb824870a3048 else (if i < 2630 then 0x2054424920206c025eb82669024870a6248 else 0x260b82485c24858a8a48)) else (if i < 2633 then (if i < 2632 then 0x0 else 0x2480e) else (if i < 2634 then 0x262c0 else 0x2480e))) else (if i < 2638 then (if i < 2636 then 0xa8ad826cb82487424864a8a60 else (if i < 2637 then 0xae6d82487424864ae660 else 0x248742486cb1e60)) else (if i < 2640 then (if i < 2639 then 0x248f024898 else 0x2492824898) else (if i < 2641 then 0x210c4248c02489827070b5a60 else 0x20f05212f90f0dd210ad210aa2109d2109a01c9609a8e2587226e7127270b3261a864997a392101821014210102100c210082100421000))))) else (if i < 2656 then (if i < 2649 then (if i < 2645 then (if i < 2643 then 0x210c42487c24878 else (if i < 2644 then 0x248f8248c8 else 0x24930248c8)) else (if i < 2647 then (if i < 2646 then 0x248a4248a0 else 0x248cc248c4) else (if i < 2648 then 0x224cc1a0ac else 0x248cc248ac))) else (if i < 2652 then (if i < 2650 then 0x248cc248ac else (if i < 2651 then 0x226cc248c4248ac else 0x228cc248c4248ac)) else (if i < 2654 then (if i < 2653 then 0x248cc216c4248b4 else 0x22ccc248c4248b4) else (if i < 2655 then 0x48ac else 0x214cc248c4248bc27490)))) else (if i < 2663 then (if i < 2659 then (if i < 2657 then 0x23504 else (if i < 2658 then 0x23504 else 0x249382370424900236dc0f6ac)) else (if i < 2661 then (if i < 2660 then 0x2370523702238f2204ee200e60f2dd0f2ad240aa20e9e25a92a884997c392361823614236102360c236082360423600 else 0x248d4248d0248ac) else (if i < 2662 then 0x24904248dc else 0x2454424904248ec248dc))) else (if i < 2666 then (if i < 2664 then 0x24904248fc248dc else (if i < 2665 then 0x2490422afc248f4248dc else 0x248fc260f821af4248ecb8048)) else (if i < 2668 then (if i < 2667 then 0x237050f6dd248ad248aa2109e26092a8a4997e392481824814248102480c248082480424800 else 0x2490c24908237040f6dc) else (if i < 2669 then 0x249442413c24914 else 0x249442493c24914)))))))))) else (if i < 3115 then (if i < 2892 then (if i < 2781 then (if i < 2725 then (if i < 2697 then (if i < 2683 then (if i < 2676 then (if i < 2673 then (if i < 2671 then 0x249442413c24914 else (if i < 2672 then 0x2494423b3c249341b314 else 0x2494423d3c249241d714b8248)) else (if i < 2674 then 0x247442493c22f342212c20b242491c24914 else (if i < 2675 then 0x2494423f3c231342492c209242031c1fb14239042129c else 0x249442433c233342232c20d242491c1f714bb038))) else (if i < 2679 then (if i < 2677 then 0x25afd206ed0fedd218c621cc521ec4260bd260ba26085260822747126c4aa8c49b8448980392601826014260102600c260082600426000 else 0x24812) else (if i < 2681 then (if i < 2680 then 0x29e3c64438 else 0x29f0429afc29ef429edc) else (if i < 2682 then 0x29d0510cdd248ad2989e2a092a90499863929e1829e1429e1029e0c29e0829e0429e00 else 0x2b43c64438)))) else (if i < 2690 then (if i < 2686 then (if i < 2684 then 0x2b3442b5042b4ec2b4dc else (if i < 2685 then 0x2b105110dd248ad2ae9e2b692a8a49982392b4182b4142b4102b40c2b4082b4042b400 else 0x2c43c64438)) else (if i < 2688 then (if i < 2687 then 0x2c305168dd248ad2c09e2c692a8e499dc392c4182c4142c4102c40c2c4082c4042c400 else 0x2c5442c53c2c514) else (if i < 2689 then 0x2ce3c64438 else 0x2cf042cefc2cedc))) else (if i < 2693 then (if i < 2691 then 0x2cd05114dd248ad2ca9e2d092a9e49984392ce182ce142ce102ce0c2ce082ce042ce00 else (if i < 2692 then 0x2ee3c64438 else 0x2eb05168dd1f6ad2e49e2f092a9a49970392ee182ee142ee102ee0c2ee082ee042ee00)) else (if i < 2695 then (if i < 2694 then 0x2ef442ed3c2e9342e72c2e3242ef1c2ef14 else 0x3063c64438) else (if i < 2696 then 0x30105168dd1faad2fa9e30892a9c49978393061830614306103060c306083060430600 else 0x307443053c2ff343072c2f9242f71c30714303042fc9c))))) else (if i < 2711 then (if i < 2704 then (if i < 2700 then (if i < 2698 then 0x3203c64438 else (if i < 2699 then 0x31d05118dd248ad3169e32292aa64997e393201832014320103200c320083200432000 else 0x31f443213c31b343192c315243211c32114)) else (if i < 2702 then (if i < 2701 then 0x32e984643446430 else 0x5de345de30) else (if i < 2703 then 0x6443464430 else 0x32cfc7203472030))) else (if i < 2707 then (if i < 2705 then 0x6aeb0 else (if i < 2706 then 0x644e02483c86438 else 0x6443c86438)) else (if i < 2709 then (if i < 2708 then 0x6443c88238 else 0x6443c89438) else (if i < 2710 then 0x6443c8a838 else 0x6b4b0644508b438)))) else (if i < 2718 then (if i < 2714 then (if i < 2712 then 0x644508c438 else (if i < 2713 then 0x678e0644508d038 else 0x6443c8c438)) else (if i < 2716 then (if i < 2715 then 0x64518644b0644508dc38 else 0x644508e238) else (if i < 2717 then 0x3389859a888d480464508ee38 else 0x5a8b0))) else (if i < 2721 then (if i < 2719 then 0x5c6b0 else (if i < 2720 then 0x5deb05de508f038 else 0x644b0644508f238)) else (if i < 2723 then (if i < 2722 then 0x0 else 0x334cc) else (if i < 2724 then 0x336fc720e0720508f438 else 0x644b08f638)))))) else (if i < 2753 then (if i < 2739 then (if i < 2732 then (if i < 2728 then (if i < 2726 then 0x644b08f238 else (if i < 2727 then 0x644508f238 else 0x644508fa38)) else (if i < 2730 then (if i < 2729 then 0x6445090a38 else 0x6445090638) else (if i < 2731 then 0x6445090e38 else 0x6443c8f238))) else (if i < 2735 then (if i < 2733 then 0x6443c90638 else (if i < 2734 then 0x33b444651809cbc476b0342984645093a38 else 0x344e95dce10eadd33ace340c209e955d2890646d9166133e5533e52914499123933e1833e1433e1033e0c33e0833e0433e00)) else (if i < 2737 then (if i < 2736 then 0x33f4420114636e0 else 0x33f4433f1c5df1811f145de5093c38) else (if i < 2738 then 0x33f44645186445093e38 else 0x3413c7211833cfc7205094038)))) else (if i < 2746 then (if i < 2742 then (if i < 2740 then 0x6445094238 else (if i < 2741 then 0x6445093e38 else 0x6445094638)) else (if i < 2744 then (if i < 2743 then 0x6445094a38 else 0x6bab0644509184895e38) else (if i < 2745 then 0x346fc720e07205091a4896038 else 0x34d4434acc364546445091e4896638))) else (if i < 2749 then (if i < 2747 then 0x35d0635f0535b04120dd202ad3509e3529d3549c36692368729204991c393641836414364103640c364083640436400 else (if i < 2748 then 0x365443633c359343652c34f243651c2f714361043569c else 0xa2b437c98464444644099838)) else (if i < 2751 then (if i < 2750 then 0x33f1c5de445de409c638 else 0x64444644409dc38) else (if i < 2752 then 0x37afc72044720409f238 else 0x64454a0048))))) else (if i < 2767 then (if i < 2760 then (if i < 2756 then (if i < 2754 then 0x64454a0248 else (if i < 2755 then 0x644549dc48 else 0x64454a0448)) else (if i < 2758 then 0x644549dc48 else (if i < 2759 then 0x64454a0648 else 0x37f44645201684c93e48))) else (if i < 2763 then (if i < 2761 then 0x6444c93e48 else (if i < 2762 then 0x6444c95448 else 0x644542ee4c9dc48)) else (if i < 2765 then (if i < 2764 then 0x644543204c9dc48 else 0xc4bc38298464544644c99848) else (if i < 2766 then 0x37f245de545de4c9c648 else 0x644546444c9dc48)))) else (if i < 2774 then (if i < 2770 then (if i < 2768 then 0x380fc720547204c9f248 else (if i < 2769 then 0x5df205dee86ccb8744905de7082a50a3448 else 0x64520644e86e8b8746906447082c50a3648)) else (if i < 2772 then (if i < 2771 then 0x6eab87489064470a3848 else 0x464e8386986c49046470a3a48) else (if i < 2773 then 0x60ae86ceb85de70a3c48 else 0x644e86ecb864470a3e48))) else (if i < 2777 then (if i < 2775 then 0x6ece86ecb86ec70a4048 else (if i < 2776 then 0x384fc720e8720b872070a4248 else 0x6eeb864470a3e48)) else (if i < 2779 then (if i < 2778 then 0x6ecb864470a4a48 else 0x6f2b864470a4e48) else (if i < 2780 then 0x6f4b8 else 0x74a90))))))) else (if i < 2836 then (if i < 2808 then (if i < 2794 then (if i < 2787 then (if i < 2784 then (if i < 2782 then 0x644e8 else (if i < 2783 then 0x388c06f8b864470a5048 else 0x6fab8)) else (if i < 2785 then 0x38b444652001ec447ab83a6986c69046470a6648 else (if i < 2786 then 0x39ef15d8e90ecdd38ace392c23a0c13aac0390ba0209d394925d69174c9038e7538e720666ea0c6106456a0a499883938e1838e1438e1038e0c38e0838e0438e00 else 0x38f4420514630e83a8c074e90))) else (if i < 2790 then (if i < 2788 then 0x38f4438f245df20123143acc06d2b8750905de70a6848 else (if i < 2789 then 0x38f44645203aec06fcb87529064470a6a48 else 0x3913c6fd203aef06fce875a906fc70a6c48)) else (if i < 2792 then (if i < 2791 then 0x3933c7212038cfc3aef0720e875c903ae7472070a1060a6e48 else 0x3954475320752b83b09875a9075270a7048) else (if i < 2793 then 0x3a13c3aef8398f481c70 else 0x3a8fe3acfd3aafc3aeed3aeea124dd396c639ac539cc43aebd3aeba206853b0728147182070a0e4998a393ae183ae143ae103ae0c3ae083ae043ae00)))) else (if i < 2801 then (if i < 2797 then (if i < 2795 then 0x3b2c06feb864470a7248 else (if i < 2796 then 0x3b4c0700b864470a6a48 else 0x720b864470a7448)) else (if i < 2799 then (if i < 2798 then 0x0 else 0x3bcc06fcb864470a7848) else (if i < 2800 then 0x702b864470ae648 else 0x3c5443c2cc3dec0710b8752903da7464470a1460a9448))) else (if i < 2804 then (if i < 2802 then 0x3d3063d5053d104126dd208ad3c69e3c89d3ca9c3dc923e072a124998c393da183da143da103da0c3da083da043da00 else (if i < 2803 then 0x3db443d93c3cf343db2c3db2434f1c2f9143d7043cc9c else 0x678e83fcc071ab83f67464470a1860aa248)) else (if i < 2806 then (if i < 2805 then 0x3f305128dd3f8ba20aad3ec9e3fa92a164998e393f6183f6143f6103f60c3f6083f6043f600 else 0x3f5443f73c3f1343ef2c3f7243f71c31514) else (if i < 2807 then 0x40ec0718b840a7464470a1c60aa448 else 0x4070512add20cad4009e40c92a1a499923940a1840a1440a1040a0c40a0840a0440a00))))) else (if i < 2822 then (if i < 2815 then (if i < 2811 then (if i < 2809 then 0x40b444093c405344032c40b2440b1c2e314 else (if i < 2810 then 0x24bc6ca904645c46458aaa48 else 0x38f246d4b85de5c5de58ad048)) else (if i < 2813 then (if i < 2812 then 0x720b86445c64458ae648 else 0x41cfc720e87205c72058afa48) else (if i < 2814 then 0x768b864474ae660 else 0x76cb864474b0460))) else (if i < 2818 then (if i < 2816 then 0x724c0 else (if i < 2817 then 0x6452875698 else 0x0)) else (if i < 2820 then (if i < 2819 then 0x10c476e90 else 0x0) else (if i < 2821 then 0x0 else 0x5de0e)))) else (if i < 2829 then (if i < 2825 then (if i < 2823 then 0x41efc77270 else (if i < 2824 then 0x6440e else 0x772b864474)) else (if i < 2827 then (if i < 2826 then 0x5620e else 0x0) else (if i < 2828 then 0x64474b0e60 else 0x778b864474b1060))) else (if i < 2832 then (if i < 2830 then 0x0 else (if i < 2831 then 0x644f0a4660 else 0x644f06f6c0)) else (if i < 2834 then (if i < 2833 then 0x644f024864a3e60 else 0x64464a3e60) else (if i < 2835 then 0x720c064474ae660 else 0x64474ae660)))))) else (if i < 2864 then (if i < 2850 then (if i < 2843 then (if i < 2839 then (if i < 2837 then 0x782b864474b0260 else (if i < 2838 then 0x4214464528722c0 else 0x7249878490)) else (if i < 2841 then (if i < 2840 then 0x786904640e else 0x4212c6d8c0) else (if i < 2842 then 0x724c0 else 0x422fc726f038874))) else (if i < 2846 then (if i < 2844 then 0x72528 else (if i < 2845 then 0x5de0e else 0x6440e)) else (if i < 2848 then (if i < 2847 then 0x7200e else 0x7240e) else (if i < 2849 then 0x64464 else 0x429446452816864a6a60)))) else (if i < 2857 then (if i < 2853 then (if i < 2851 then 0x64464a6a60 else (if i < 2852 then 0x10c4788903b6741d064 else 0x3b8741d264)) else (if i < 2855 then (if i < 2854 then 0x4640e else 0x64464) else (if i < 2856 then 0x644741e864ae660 else 0x78eb8644742b464ae660))) else (if i < 2860 then (if i < 2858 then 0x36c4790904647446464aaa60 else (if i < 2859 then 0x4292c5de745de64ad060 else 0x6447464464ae660)) else (if i < 2862 then (if i < 2861 then 0x42afc7207472064afa60 else 0x726c064474) else (if i < 2863 then 0x0 else 0x42d4464528b0860))))) else (if i < 2878 then (if i < 2871 then (if i < 2867 then (if i < 2865 then 0x64474b0c60 else (if i < 2866 then 0x720c064474b1260 else 0x3f6746446cb1a60)) else (if i < 2869 then (if i < 2868 then 0x40a746446cb1c60 else 0xc8c479290464744646cb2060) else (if i < 2870 then 0x42d2c5de745de6cb2260 else 0x644746446cb2460))) else (if i < 2874 then (if i < 2872 then 0x42efc720747206cb2660 else (if i < 2873 then 0x0 else 0x6446c)) else (if i < 2876 then (if i < 2875 then 0x6446c else 0x644746446c64464b2460) else (if i < 2877 then 0x644c0 else 0x464f0464c0464987949079e70b2a60)))) else (if i < 2885 then (if i < 2881 then (if i < 2879 then 0x644f0644c0644987bc70b4e60 else (if i < 2880 then 0x64498 else 0x5df285def05de98)) else (if i < 2883 then (if i < 2882 then 0x64528644f064498 else 0x464f0464c079690) else (if i < 2884 then 0x5e328614f05de98 else 0x644f064498))) else (if i < 2888 then (if i < 2886 then 0x432fc720c0720987d870 else (if i < 2887 then 0x64498 else 0x434cc64498)) else (if i < 2890 then (if i < 2889 then 0x4464 else 0x46528464c046498798907a070b2e60) else (if i < 2891 then 0x64528644c0644987be70b5660 else 0x46528464c079a90)))))))) else (if i < 3003 then (if i < 2947 then (if i < 2919 then (if i < 2905 then (if i < 2898 then (if i < 2895 then (if i < 2893 then 0x5df285de98 else (if i < 2894 then 0x6452864498 else 0x72128438fc720987de70)) else (if i < 2896 then 0x64498 else (if i < 2897 then 0x64498 else 0x43ac464498))) else (if i < 2901 then (if i < 2899 then 0x0 else (if i < 2900 then 0x644c0 else 0x464c04647c464787a470b3660)) else (if i < 2903 then (if i < 2902 then 0x464a4464a04649c7b670 else 0x46500590c07b870) else (if i < 2904 then 0x46538470c85b8c07ba70 else 0x46f305e92844ec45dec05de987c070b5c60)))) else (if i < 2912 then (if i < 2908 then (if i < 2906 then 0x464c4644c0644987c270b5e60 else (if i < 2907 then 0x464cc464c47c470 else 0x474c843ac41a2ac7c670)) else (if i < 2910 then (if i < 2909 then 0x464c4464acb36a87c870 else 0x464c4464ac7ca70) else (if i < 2911 then 0x464cc464c4464ac7cc70 else 0x446cc464c4464b4b38a87ce70))) else (if i < 2915 then (if i < 2913 then 0x446cc464c4464b47d070 else (if i < 2914 then 0x464cc464c4464b47d270 else 0x478c804aac7d670)) else (if i < 2917 then (if i < 2916 then 0x448cc464c46cac0464bc7a4b8b3aa86ca9802894012747e070b6c60b8648 else 0x464cc464c4464bc7e270) else (if i < 2918 then 0x7e470 else 0x4653847d3044f044650020edc486c80f0ac7e670))))) else (if i < 2933 then (if i < 2926 then (if i < 2922 then (if i < 2920 then 0x44f0544f02452fa480f9482f8450f238aee33ae612cdd47ec90eead44e9d44e9a022960a08e6c8727a2717e870b3461aa8499963944e1844e1444e1044e0c44e0844e0444e00 else (if i < 2921 then 0x464d4464d0210ac7ea70 else 0x46504464dc7ec70)) else (if i < 2924 then (if i < 2923 then 0x4614446504434fc464ec2aedc7ee70 else 0x46504464f428cdc7f070) else (if i < 2925 then 0x46504464f42cadc7f270 else 0x46504464fc464f4298dc7f470))) else (if i < 2929 then (if i < 2927 then 0x448fc464f4720f0464ec720987f670b6e60 else (if i < 2928 then 0x44f0548cf912edd210ad4649d4649a024960a28e6ca727a4717fa70b3661aaa49998394641846414464104640c464084640446400 else 0x4650c4650844f0448cf812edc7fc70)) else (if i < 2931 then (if i < 2930 then 0x465444653c2c1147fe70 else 0x4654445d3c4651480070) else (if i < 2932 then 0x465444553c48d304652c1bf144510480270 else 0x465444573c4652c1c31480470)))) else (if i < 2940 then (if i < 2936 then (if i < 2934 then 0x465444593c44534465241e31480670 else (if i < 2935 then 0x463444653c44b3443f2c3ed244651c3171480a70 else 0x4654445b3c4653448d304652c3c7243511c2fb144530448c9c80e70)) else (if i < 2938 then (if i < 2937 then 0x4654445f3c44d344432c401244651c2e51481270 else 0x3c9243531c46f0448c9c81a70) else (if i < 2939 then 0x48d0548d02484fd48cf548cf23c2ee3cced3caec34ae6356e5354e42fcdd47cce480cd482cc132ad21285758727a67181e70b3c61aac4999a3948c1848c1448c1048c0c48c0848c0448c00 else 0x4a0c4644c07c270b6060))) else (if i < 2943 then (if i < 2941 then 0x4a0cc4a0c44a0bc7e270 else (if i < 2942 then 0x49f054a2f9134dd214ad4649d0a48e6ca727a8717fa70b3e61aae4999c394a0184a0144a0104a00c4a0084a0044a000 else 0x464c464498b5e60)) else (if i < 2945 then 0x464c464498 else (if i < 2946 then 0x444cc64498 else 0x446cc464c44c29c64498b6460)))))) else (if i < 2975 then (if i < 2961 then (if i < 2954 then (if i < 2950 then (if i < 2948 then 0x4c2cc4c2c44c2b4 else (if i < 2949 then 0x4c105136dd216ad4469e4c4923348eb4061ab04999e394c2184c2144c2104c20c4c2084c2044c200 else 0x64498)) else (if i < 2952 then (if i < 2951 then 0x448cc4dac8464c46a2c04d69c644987c270b6660 else 0x4cafc50af84cef4720f04ceec5089c720987b4907f670b7060) else (if i < 2953 then 0x4cd05438fd520f9396ed138dd432cd504c9218ad4ca9e4ce9d50e9c4ce9a026964ee920a68e4e88a00a864e2826ca727aa717fa70b4261ab2499a2394ce184ce14422124ce104ce0c4ce084ce044ce00 else 0x4d6fc508f84d6f44d6ec))) else (if i < 2957 then (if i < 2955 then 0x4d5054d2fd516f9398ed13add4d0cd500c921aad4489e4d89a01496508923368e4e48a0d8864de827ac71b4461ab4499a4394d6184d61441e124d6104d60c4d6084d6044d600 else (if i < 2956 then 0x50705523014f6fd39aed13cdd4f2ce526ca4cac6508c550ec4508c241cbe508bd50ebc508ba346b650cb20dcae51aaa21c857b071b4661ab6499a639508180621650814508105080c508085080450800 else 0x4f4cf4f8cd512cb436c751ec338cbf39cbd518bb33cb7524b311aaf13ead514ab4309f5029b384974fe930e28f51c8b1fc8721e854fc83026774ec737b2710966f4e66b008674e063b486106a5742e530044f42a4bab8490de3f3803b9a83903e1703c165101550e140cc130ce124fa1150e104240f4260e4ca0d50e0c4dc0b7ae0a41c0950e084ea0782e0637a0550e044f003b4a0232c0150e00)) else (if i < 2959 then (if i < 2958 then 0x44acc43ec453a9c64498 else 0x53705140dd220ad43c9e53c92abc499aa3953a1853a1453a1053a0c53a0853a0453a00) else (if i < 2960 then 0x5394453b3c5353453b2c3ef2453b1c31914 else 0x44ccc442c454c9c64498)))) else (if i < 2968 then (if i < 2964 then (if i < 2962 then 0x54905142dd222ad4409e54e92abe499ae3954c1854c1454c1054c0c54c0854c0454c00 else (if i < 2963 then 0x54d4454b3c5473454d2c4032454d1c2e714 else 0x5ef2844ec45de7c5de78)) else (if i < 2966 then (if i < 2965 then 0x464c46447c64478 else 0x4cef47207c7207881870) else (if i < 2967 then 0x48ecc6449c else 0x494cc6449c))) else (if i < 2971 then (if i < 2969 then 0x4a0cc6449c else (if i < 2970 then 0x496cc6449c else 0x498cc6449c)) else (if i < 2973 then (if i < 2972 then 0x5df305def85dec8 else 0x64530644f8644c8) else (if i < 2974 then 0x5fef85dec8 else 0x644f8644c8))))) else (if i < 2989 then (if i < 2982 then (if i < 2978 then (if i < 2976 then 0x720f84d0f4720c8 else (if i < 2977 then 0x644c8 else 0x644f8)) else (if i < 2980 then 0x644f8 else (if i < 2981 then 0x644c8 else 0x644f824884))) else (if i < 2985 then (if i < 2983 then 0x64484 else (if i < 2984 then 0x644f81a084 else 0x644f824884)) else (if i < 2987 then (if i < 2986 then 0x64484 else 0x5df305dec8) else (if i < 2988 then 0x64530644c8 else 0x72130720f84d2f4)))) else (if i < 2996 then (if i < 2992 then (if i < 2990 then 0x644c8 else (if i < 2991 then 0x644c8 else 0x64530)) else (if i < 2994 then (if i < 2993 then 0x562cc644c8 else 0x562cc1a4ac) else (if i < 2995 then 0x56105144dd224ad43a9e72092ac0499b2395621856214562105620c562085620456200 else 0x644c8))) else (if i < 2999 then (if i < 2997 then 0x580cc644c8b5e80 else (if i < 2998 then 0x580cc580c4580ac else 0x57f05148dd228ad4649e70492b50810a86eac2499b4395801858014580105800c580085800458000)) else (if i < 3001 then (if i < 3000 then 0x590cc644c8 else 0x59104590fc590f429adc) else (if i < 3002 then 0x58f0514add22aad4649e70c92ac6499b6395901859014590105900c590085900459000 else 0x59acc644c8b6280))))))) else (if i < 3059 then (if i < 3031 then (if i < 3017 then (if i < 3010 then (if i < 3006 then (if i < 3004 then 0x59acc59ac459ab4 else (if i < 3005 then 0x5990514cdd22cad4649e70692b52810aa6eac8499b83959a1859a1459a1059a0c59a0859a0459a00 else 0x5a8cc644c8)) else (if i < 3008 then (if i < 3007 then 0x5a50514edd22ead43e9e70a92aca499bc395a8185a8145a8105a80c5a8085a8045a800 else 0x5a7445a93c5a9345352c3f1245a91c31b14) else (if i < 3009 then 0x5b8cc644c8 else 0x5b305150dd230ad4649e71292acc499c0395b8185b8145b8105b80c5b8085b8045b800))) else (if i < 3013 then (if i < 3011 then 0x5b9445b73c5b9345b92c3cf243591c2ff145b50448c9c else (if i < 3012 then 0x5c6cc644c8 else 0x5c305152dd232ad4429e71692ace499c2395c6185c6145c6105c60c5c6085c6045c600)) else (if i < 3015 then (if i < 3014 then 0x5c7445c53c5c7345472c405245c71c2e914 else 0x5dea45dea0) else (if i < 3016 then 0x644a4644a0 else 0x644cc690c8)))) else (if i < 3024 then (if i < 3020 then 0x644cc else (if i < 3022 then 0x644cc else (if i < 3023 then 0x644cc4bac4 else 0x644cc4c2c4))) else (if i < 3027 then (if i < 3025 then 0x580cc644c4 else (if i < 3026 then 0x590cc644c4 else 0x59acc644c4)) else (if i < 3029 then (if i < 3028 then 0x644cc6a2c84d6c4 else 0x5b8cc644c44709c) else (if i < 3030 then 0x5decc5dec4 else 0x644cc644c4))))) else (if i < 3045 then (if i < 3038 then (if i < 3034 then (if i < 3032 then 0x57acc644c4 else (if i < 3033 then 0x584cc644c4 else 0x64538168ac)) else (if i < 3036 then (if i < 3035 then 0x644ac else 0x645380e8ac) else (if i < 3037 then 0x64538168ac else 0x644ac))) else (if i < 3041 then (if i < 3039 then 0x5e738560cc1a6ac else (if i < 3040 then 0x562cc1a8ac else 0x56acc644ac)) else (if i < 3043 then (if i < 3042 then 0x644cc1c8ac else 0x580cc644acb5ea8) else (if i < 3044 then 0x644cc2ceac else 0x5decc5deac)))) else (if i < 3052 then (if i < 3048 then (if i < 3046 then 0x644cc644ac else (if i < 3047 then 0x644cc1ceac else 0x570cc4b0c41f0ac)) else (if i < 3050 then (if i < 3049 then 0x578cc644c429eac else 0x57ccc644c4306ac4729c) else (if i < 3051 then 0x57ecc5dec45deac else 0x580cc644c4644ac))) else (if i < 3055 then (if i < 3053 then 0x644cc644c4644ac else (if i < 3054 then 0x586cc644c42a2ac4749c else 0x5cf4464538)) else (if i < 3057 then (if i < 3056 then 0x5d14464538 else 0x644cc) else (if i < 3058 then 0x644cc else 0x644cc6bac84b4c4)))))) else (if i < 3087 then (if i < 3073 then (if i < 3066 then (if i < 3062 then (if i < 3060 then 0x59acc4c2c4644b4b68a8 else (if i < 3061 then 0x5a8cc4bcc4644b4 else 0x5c6cc4bec4644b4)) else (if i < 3064 then (if i < 3063 then 0x5cf3c5decc4c0c45deb4 else 0x644cc4c2c4644b4) else (if i < 3065 then 0x592cc53ac4644b4 else 0x5d344594cc644c4364b44769c))) else (if i < 3069 then (if i < 3067 then 0x596cc54cc4644b4 else (if i < 3068 then 0x5d13c598cc5dec45deb4 else 0x59acc644c4644b4)) else (if i < 3071 then (if i < 3070 then 0x644cc644c4644b4 else 0x576cc1aeac) else (if i < 3072 then 0x574cc4aec4644b41f2ac else 0x644cc4c6c4644b4644ac)))) else (if i < 3080 then (if i < 3076 then (if i < 3074 then 0x59ecc644c4644b4644ac else (if i < 3075 then 0x0 else 0x64500)) else (if i < 3078 then (if i < 3077 then 0x64500234dc else 0x64500048ac) else (if i < 3079 then 0x64538046ac else 0x5e13804cac))) else (if i < 3083 then (if i < 3081 then 0x4eac else (if i < 3082 then 0x5cac else 0x644bc7d890)) else (if i < 3085 then (if i < 3084 then 0x60ac else 0x644bc05aacb8848) else (if i < 3086 then 0x490cc644c4 else 0x492cc644c405eac4789c))))) else (if i < 3101 then (if i < 3094 then (if i < 3090 then (if i < 3088 then 0x5d54464538752c07dc90 else (if i < 3089 then 0x6453815514 else 0x644bc7de90)) else (if i < 3092 then (if i < 3091 then 0x4a0cc720c84d6c4644bc7c2b8b6aa8016947f690b8a48 else 0x5d74449acc644c4752c03dabc47a9c81490) else (if i < 3093 then 0x5d53c7552849ecc5dec45debc81690 else 0x4a0cc644c4644bc81890))) else (if i < 3097 then 0x0 else (if i < 3099 then (if i < 3098 then 0x644bcb8c48 else 0x0) else (if i < 3100 then 0x4a4cc644c4 else 0x58ac)))) else (if i < 3108 then (if i < 3104 then (if i < 3102 then 0x4eac else (if i < 3103 then 0x0 else 0x464cc644c4)) else (if i < 3106 then (if i < 3105 then 0x645006ecc8 else 0x644ac) else (if i < 3107 then 0x5df385ded45ded00f2ac else 0x645385df0464500236dc0f6ac))) else (if i < 3111 then (if i < 3109 then 0x3d32435d1c5ef04238dc47c9c else 0x5df045dedc) else (if i < 3113 then (if i < 3112 then 0x5d94439f245df045deec1d8dcb8e48 else 0x5d9445df045deec2b0dc) else (if i < 3114 then 0x5df045defc1b8dc else 0x5df045defc2ccdc))))))))) else (if i < 3337 then (if i < 3226 then (if i < 3170 then (if i < 3142 then (if i < 3128 then (if i < 3121 then (if i < 3118 then (if i < 3116 then 0x5ef405df0458afc5def4292dc47e9c else (if i < 3117 then 0x5df0458efc5def429cdc else 0x5db443a1245defc6d4f84d4f45deec)) else (if i < 3119 then 0x5df055df025eef238eee33ee6156dd0f2ad44e9e6d492ad0499c6395de185de145de105de0c5de085de045de00 else (if i < 3120 then 0x5df0c5df085df04156dc else 0x5df445df3c2c314))) else (if i < 3124 then (if i < 3122 then 0x5df445df3c5df14 else (if i < 3123 then 0x5df445df3c5df341c514 else 0x5df445df3c5df241e514)) else (if i < 3126 then (if i < 3125 then 0x5dd445df3c5a1345312c3e9245df1c2dd14344e4bb238 else 0x5dd445df3c5a5345372c3f3245df1c31d14) else (if i < 3127 then 0x5df445ef405df3c5b3345df2c3d52435f1c301145ef04158dc4809c else 0x5df445df3c5c3345492c407245df1c2eb14)))) else (if i < 3135 then (if i < 3131 then (if i < 3129 then 0x5ef055ef025b4fd5eef55eef23c4ee3d6ed3d0ec34ce6360e535ae4302dd0f4ad4529e46e9d4829c6d69275472ad2499c8395ee185ee145ee105ee0c5ee085ee045ee00 else (if i < 3130 then 0x645385df04168ac else 0x5ff046450023adc1b2ac)) else (if i < 3133 then (if i < 3132 then 0x5df0515add1b0ad4569e6da92ad4499ca395fe185fe145fe105fe0c5fe085fe045fe00 else 0x5ff445ff3c5ff341c714) else (if i < 3134 then 0x60b046450023cdc1d6ac else 0x5df0515cdd1d4ad4589e6dc92ad6499cc3960a1860a1460a1060a0c60a0860a0460a00))) else (if i < 3138 then (if i < 3136 then 0x60b4460b3c60b241e714 else (if i < 3137 then 0x615046450023edc1faac else 0x5df0515edd1f8ad45a9e6de92ad8499ce396141861414614106140c614086140461400)) else (if i < 3140 then (if i < 3139 then 0x615446153c5b7346152c3d9243631c305145ef044849c else 0x6190464500240dc248ac) else (if i < 3141 then 0x5df05160dd240ad45c9e6e092ada499d0396181861814618106180c618086180461800 else 0x619446193c61914))))) else (if i < 3156 then (if i < 3149 then (if i < 3145 then (if i < 3143 then 0x6210464500242dc1f6ac else (if i < 3144 then 0x5df05162dd1f4ad45e9e6e492adc499d2396201862014620106200c620086200462000 else 0x621446213c5c53454b2c409246211c2ed14)) else (if i < 3147 then (if i < 3146 then 0x644d4644d0248ac else 0x64504278dc) else (if i < 3148 then 0x6450429edc else 0x645042b4dc))) else (if i < 3152 then (if i < 3150 then 0x645042c4dc else (if i < 3151 then 0x645042cedc else 0x61904644dc)) else (if i < 3154 then (if i < 3153 then 0x64504320dc else 0x64504644dc) else (if i < 3155 then 0x645042a6dc else 0x64504282dc)))) else (if i < 3163 then (if i < 3159 then (if i < 3157 then 0x6450466b00286dc24aac else (if i < 3158 then 0x720f8644ecb9048 else 0x112dc)) else (if i < 3161 then (if i < 3160 then 0x5d90510edd672b2244ad4609e6e692ae0499d6396301863014630106300c630086300463000 else 0x631446313c631242b314) else (if i < 3162 then 0x63144645405d93c165145df04110dc else 0x63144645042a4dc))) else (if i < 3166 then (if i < 3164 then 0x63344645042a8dc else (if i < 3165 then 0x64504284dc else 0x6314460b04644ec1dadcb9248)) else (if i < 3168 then (if i < 3167 then 0x62f4464504679003f6ec2aadc24cac else 0x6314464504644ec2b4dc) else (if i < 3169 then 0x6354464504644ec644dc else 0x644fc6ecf8)))))) else (if i < 3198 then (if i < 3184 then (if i < 3177 then (if i < 3173 then (if i < 3171 then 0x645405df0410cdc else (if i < 3172 then 0x645405df04114dc else 0x6450428adc)) else (if i < 3175 then (if i < 3174 then 0x645042bcdc else 0x60304568fc1b4dc) else (if i < 3176 then 0x64504566fc290dc else 0x644fc0e6dc))) else (if i < 3180 then (if i < 3178 then 0x5ff04644fc1badc else (if i < 3179 then 0x64504590fc28edc else 0x645045a8fc2c8dc)) else (if i < 3182 then (if i < 3181 then 0x64504644fc2cedc else 0x64504644fc644dc) else (if i < 3183 then 0x64504588fc53af4296dc else 0x6150458cfc644f4294dc4869c)))) else (if i < 3191 then (if i < 3187 then (if i < 3185 then 0x64504590fc644f429edc else (if i < 3186 then 0x645045befc644f4644dc else 0x64504644fc644f4312dc)) else (if i < 3189 then (if i < 3188 then 0x645405db3c6fcf8 else 0x644fc6fcf8) else (if i < 3190 then 0x720f8644ec else 0x644fc720f84d6f4644ec))) else (if i < 3194 then (if i < 3192 then 0x644fc644f4644ec else (if i < 3193 then 0x644fc else 0x56efc4c8f43beec644e4bb438)) else (if i < 3196 then (if i < 3195 then 0x59cfc644f4644ec644e4 else 0x644fc528f4644ec644e4) else (if i < 3197 then 0x5dd05116dd67aba246ad4629e71c92ae4499d8396361863614636106360c636086360463600 else 0x63744645405dd3c167145df04118dc))))) else (if i < 3212 then (if i < 3205 then (if i < 3201 then (if i < 3199 then 0x637446373c5a7345392c3f5246371c31f14 else (if i < 3200 then 0x5df05168dd248ad4649e72092ae6499dc396441864414644106440c644086440464400 else 0x6450c645085df04168dc)) else (if i < 3203 then (if i < 3202 then 0x645445f33c19b145e104 else 0x645445f73c19914) else (if i < 3204 then 0x645445ff3c1b714 else 0x645445fd3c1c914))) else (if i < 3208 then (if i < 3206 then 0x6454460b3c1dd14 else (if i < 3207 then 0x645446053c1e914 else 0x637446453c2bf14)) else (if i < 3210 then (if i < 3209 then 0x645446153c2bb145e304 else 0x645446193c2c514) else (if i < 3211 then 0x645446213c2b914 else 0x645446453c2c514)))) else (if i < 3219 then (if i < 3215 then (if i < 3213 then 0x6454460f3c2ef14 else (if i < 3214 then 0x645446113c307145e504 else 0x645446193c64514)) else (if i < 3217 then (if i < 3216 then 0x645446453c64514 else 0x565341ad14) else (if i < 3218 then 0x645446013c56d341cd145e704 else 0x6454460d3c3bb241ed14))) else (if i < 3222 then (if i < 3220 then 0x563341ef14 else (if i < 3221 then 0x645445f13c19714 else 0x6453472530)) else (if i < 3224 then (if i < 3223 then 0x645445fb3c5b9341c1145e904 else 0x645445f93c5c7341bd14) else (if i < 3225 then 0x645445ff3c645341c914 else 0x645446453c645342d314))))))) else (if i < 3281 then (if i < 3253 then (if i < 3239 then (if i < 3232 then (if i < 3229 then (if i < 3227 then 0x6454461b3c6453464514 else (if i < 3228 then 0x645446073c3db241e1145eb044889c else 0x645446093c40b241df14)) else (if i < 3230 then 0x6454460b3c645241e914 else (if i < 3231 then 0x645446453c645242d514 else 0x6454462b3c6452464514))) else (if i < 3235 then (if i < 3233 then 0x583346452c6452464514 else (if i < 3234 then 0x6453452d2c6452464514 else 0x0)) else (if i < 3237 then (if i < 3236 then 0x645445f53c16914 else 0x645445df3c19f14) else (if i < 3238 then 0x573341a914 else 0x6453c24914)))) else (if i < 3246 then (if i < 3242 then (if i < 3240 then 0x637446213c5a3345332c3eb246451c2df14bb638 else (if i < 3241 then 0x637446453c5a93453b2c3f7246451c32114 else 0x639446453c5ab3453f2c3ff246451c64514)) else (if i < 3244 then (if i < 3243 then 0x63b446453c5ad345412c645246451c32514 else 0x63d446453c5af346452c645243491c2d714) else (if i < 3245 then 0x645446133c5b13454d2c3c1243651c2e1145ed0448a9c else 0x645446153c5b9346452c3db243651c307145ef0448c9c))) else (if i < 3249 then (if i < 3247 then 0x645446173c645346452c3e52436d1c30b14 else (if i < 3248 then 0x6454461d3c5bb346452c3e32436b1c64514 else 0x6454461f3c645345432c645243711c2d914)) else (if i < 3251 then (if i < 3250 then 0x645446293c5c1346452c645243751c30d14 else 0x645446213c5c73454d2c40b246451c2ef14) else (if i < 3252 then 0x645446233c5c9345512c645246451c2f314 else 0x645446253c645345572c411246451c2f514))))) else (if i < 3267 then (if i < 3260 then (if i < 3256 then (if i < 3254 then 0x645446273c5cd346452c41b246451c30d14 else (if i < 3255 then 0x645446453c5bd346452c3e72436f1c32714 else 0x63f446453c645345532c645243771c30f14)) else (if i < 3258 then (if i < 3257 then 0x6454462d3c5cd345592c413246451c64514 else 0x641446453c6453455b2c415246451c32914) else (if i < 3259 then 0x645446453c6453455d2c417246451c64514 else 0x643446453c5cb346452c419246451c32b14))) else (if i < 3263 then (if i < 3261 then 0x645446453c645346452c645246451c64514 else (if i < 3262 then 0x5df0516add288ad4689e72892ae8499de3966a1866a1466a1066a0c66a0866a0466a00 else 0x66f066710566d0416cdd3f8bd2acad46a9e72a92aea499e0396781867814678106780c678086780467800)) else (if i < 3265 then (if i < 3264 then 0x67b446793c67304 else 0x68f05170dd250ad4a69e72092aec499e2396901869014690106900c690086900469000) else (if i < 3266 then 0x6a1053a2ed172dd252ad4ce9e4d89d50e9c72092aee499e4396a2186a2146a2106a20c6a2086a2046a200 else 0x6a2fc4daf47209c)))) else (if i < 3274 then (if i < 3270 then (if i < 3268 then 0x562fc4dcf41aa84 else (if i < 3269 then 0x690fc4def472084 else 0x69efc4e2f47209c72084)) else (if i < 3272 then (if i < 3271 then 0x6b9053a4ed176dd256ad4b29e4b69d4b89c72092af0499e6396ba186ba146ba106ba0c6ba086ba046ba00 else 0x6bafc4e4f44c49c7208c) else (if i < 3273 then 0x6c0fc4e8f47209c7208c else 0x4eaf405284))) else (if i < 3277 then (if i < 3275 then 0x6c905758f13a6ed806e9178dd386bd7eeb9258ad4ce9e4ec9d50e9c6ca956ca927e0917fa90b728102a757e2710ac6e06e56792520064e7904aaf249b94489ea396ca186ca146ca106ca0c7c60a6ca086ca046ca00 else (if i < 3276 then 0x6cafc4eef4818e87209c7209481890b9648 else 0x4f0f4)) else (if i < 3279 then (if i < 3278 then 0x720f84f2f4720c8 else 0x721303a9244f4f46d4cc720c825aac0fe84) else (if i < 3280 then 0x6d1066d4fd6d4fa6d6f2392ee3aced3aaec340e617add4ccc64f6c54f8c46d4bd6d4ba0fc8581671af4499ec396d4186d4146d4106d40c6d4086d4046d400 else 0x4faf4720a4720a026084)))))) else (if i < 3309 then (if i < 3295 then (if i < 3288 then (if i < 3284 then (if i < 3282 then 0x4fcf4720cc720ac else (if i < 3283 then 0x6e73c4fef4720cc720bc2b6acb9848 else 0x6cefd17cdd4acc6720ba25c85af6499ee396ec186ec146ec106ec0c6ec086ec046ec00)) else (if i < 3286 then (if i < 3285 then 0x6ed04500f4720cc2d0ac else 0x6f104504f4720cc720c42a0ac) else (if i < 3287 then 0x721386d13472100506f43aebc else 0x6d2fd17edd4aac6720ba25e85af8499f0396fc186fc146fc106fc0c6fc086fc046fc00))) else (if i < 3291 then (if i < 3289 then 0x720d4720d0508c4720bc else (if i < 3290 then 0x72104720f4720ec50ac4 else 0x7210452af4720ec720e450cc4)) else (if i < 3293 then (if i < 3292 then 0x6d4fd3aeed180dd4cec6508c550ec4720bd720ba2608581871afa499f2397201872014720107200c720087200472000 else 0x7210c721086d4fc3aeec180dc510c4) else (if i < 3294 then 0x72144721343b3242c714512c4 else 0x721446e1343b52472114514c4)))) else (if i < 3302 then (if i < 3298 then (if i < 3296 then 0x721446fd3c6db343bd241cb14516c4 else (if i < 3297 then 0x721446dd34721241eb14518c4 else 0x7213c52f2c721247211451ac4)) else (if i < 3300 then (if i < 3299 then 0x71d447093c7213453d2c3fd247211c3231451cc4 else 0x7214470f3c6df347212c3df243671c309146d6fc520c482270) else (if i < 3301 then 0x721447213c6e3345452c721243731c2db14522c4 else 0x721447153c6e53454f2c40f247211c2f114524c4))) else (if i < 3305 then (if i < 3303 then 0x71f447213c721345552c721243791c31114526c4 else (if i < 3304 then 0x464f6726ea6d8cd182ad26285afc499f4397241872414724107240c724087240472400 else 0x74f067510574d04188dd266ad49c9d3e09575c7281c7182070afe499f6397521875214752107520c752087520475200)) else (if i < 3307 then (if i < 3306 then 0x753343691c755044a29c82270 else 0x0) else (if i < 3308 then 0x0 else 0x7c2b87a4947c2907c270b9e48))))) else (if i < 3323 then (if i < 3316 then (if i < 3312 then (if i < 3310 then 0x46412 else (if i < 3311 then 0x7a3057a6f1798ed802e918cdd794bd7f0b926ead79c9d7a4957a4927e0917fa90b9c817a4757a4727b6717fa700ae6e092567ce520024e7c84ab9a49ba2489f8397a4187a4147a4107a40c7880a7a4087a4047a400 else 0x56212)) else (if i < 3314 then (if i < 3313 then 0x5de12 else 0x64412) else (if i < 3315 then 0x7c1057baf5804f181ae918edd7b8c57f2c1270ad7a89d7f6997ac95ba0817a4767c4723386e7d06a0da667ca620b2569fa397c2187c2147c21076e0e7c20c7c2087c2047c200 else 0x7c2fc818f0))) else (if i < 3319 then (if i < 3317 then 0x7aebc7200e else (if i < 3318 then 0x7e6cf7e8cd7fecb7dac7810c379abf80ebb81eb9342b7812b311caf190ad800ab7d49f80c9b796977f4930e48f80a8b1fe87272857ec837aa777b2757e2730d46f7f86b00e6780863ba6610b0570b4567d25300c4f7cc4b0e03f3823b9fc3904217040167fc157fa140d0130d2127ea117fa103300f3320e7e00d7fa0c7840b7860a7b6097fa087d6078300637c057fa047e403ba40232e017fa00 else 0x816fd7dcf5822e9192dd7e2c67f6c57fac47b4bd2748581875818720b6569fe398181881814818108180c818088180481800)) else (if i < 3321 then 0x0 else (if i < 3322 then 0x8305046412 else 0x5de12)))) else (if i < 3330 then (if i < 3326 then (if i < 3324 then 0x64412 else (if i < 3325 then 0x82ebc7200e else 0x0)) else (if i < 3328 then (if i < 3327 then 0x9dcd8854548544c9dc48 else 0x85305848dd856b2854ad854aa8509e85892b004997e398541885414854108540c854088540485400) else (if i < 3329 then 0x8630584add854ad8609e86692b02499dc398641886414864108640c864088640486400 else 0x8810519cdd280ad87e9e88492ae649a04398821888214882108820c882088820488200))) else (if i < 3333 then (if i < 3331 then 0x89305868dd86aad8909e89892ae649a06398941889414894108940c894088940489400 else (if i < 3332 then 0x8a705168dd27cad8a49e8ac92b0449a00398a8188a8148a8108a80c8a8088a8048a800 else 0xae6600804cae638)) else (if i < 3335 then (if i < 3334 then 0x8c3058aedd27aad8c09e8ca92ae6499dc398c4188c4148c4108c40c8c4088c4048c400 else 0x8f2a88f2488f238) else (if i < 3336 then 0x9dca89dc489dc38 else 0xae6a8b1260ae638)))))))) else (if i < 3448 then (if i < 3392 then (if i < 3364 then (if i < 3350 then (if i < 3343 then (if i < 3340 then (if i < 3338 then 0x9dca89dc48 else (if i < 3339 then 0x8f1058d8dd842ad8ee9e8f492b12499dc398f2188f2148f2108f20c8f2088f2048f200 else 0x905058d6dd27ead9029e90892b10499dc399061890614906109060c906089060490600)) else (if i < 3341 then 0x9134493f1093e4893e38 else (if i < 3342 then 0x915449dd109dc489dc38 else 0x91744ae710b0c60ae638))) else (if i < 3346 then (if i < 3344 then 0x9dc489dc349dc30 else (if i < 3345 then 0xb24600804cae634ae630 else 0x929449dd18932549dc509324c)) else (if i < 3348 then (if i < 3347 then 0x92f069310592d04932e5932e2848b592a9e93492b0a519703a9321893214932109320c932089320493200 else 0x93d05932e584cb593a9e94092b0c519dc3a93e1893e1493e1093e0c93e0893e0493e00) else (if i < 3349 then 0x95305922e5248b59509e95692b0e51a023a9541895414954109540c954089540495400 else 0x96f05932e584eb5baea996c9e97292b16519703d9703a9701897014970109700c970089700497000)))) else (if i < 3357 then (if i < 3353 then (if i < 3351 then 0x97d05926e5bb0d9854b597a9e980920c265b1e5197e3d97e3a97e1897e1497e1097e0c97e0897e0497e00 else (if i < 3352 then 0x9dc449dc409dc3c else 0x9dce89eeb89dc70b1a50)) else (if i < 3355 then (if i < 3354 then 0x989449dd2098ac09f0b89f6909dc70b1c50 else 0x9f2b89dc5c9dc58b2450) else (if i < 3356 then 0x0 else 0x9dc0e))) else (if i < 3360 then (if i < 3358 then 0x9f4c0 else (if i < 3359 then 0x9dc0e else 0x9dc748c46cb246808a54ae63c)) else (if i < 3362 then (if i < 3361 then 0x9dc74b24689dc64 else 0x9dc749dc6cb24689dc6408c54b243c) else (if i < 3363 then 0x9dcf09dc98 else 0x9dd289dc98))))) else (if i < 3378 then (if i < 3371 then (if i < 3367 then (if i < 3365 then 0x998c49dcc09dc989fa70b6868 else (if i < 3366 then 0x9970599af992ae5850b59989d9989a02e960c68e0ba869ea729f8719fc70b3869b20519983d9983a9981899814998109980c998089980499800 else 0x998c49dc7c9dc78)) else (if i < 3369 then (if i < 3368 then 0x9dcf89dcc8 else 0x9dd309dcc8) else (if i < 3370 then 0x9dca49dca0 else 0x9dccc9dcc4))) else (if i < 3374 then (if i < 3372 then 0x9b2cc8e0b4 else (if i < 3373 then 0x9dccc8f2b4 else 0x9b4cc9dcc4906b4)) else (if i < 3376 then (if i < 3375 then 0x9dccc99ec49dcac else 0x9b8cc9dcc49dcac) else (if i < 3377 then 0x9dccc9a0c49dcb49dcac else 0x9bacc9dcc49dcb49dcac)))) else (if i < 3385 then (if i < 3381 then (if i < 3379 then 0xbb4a8 else (if i < 3380 then 0x4eb4 else 0x99ccc9dcc49dcbc0d6ac9fe90)) else (if i < 3383 then (if i < 3382 then 0xbb4a8 else 0x9dd3892f1c9c7049dd00852e4848b4bb6a8) else (if i < 3384 then 0x9c7059c7029c8f2988ee928e6930e592ce4914de846b5bb2a99969e9ec92b22519c63d9c63a9c6189c6149c6109c60c9c6089c6049c600 else 0x9dcd49dcd0854b4))) else (if i < 3388 then (if i < 3386 then 0x9dd04864e4 else (if i < 3387 then 0x9d7449dd049dcec8cee4 else 0x9dd049dcfc8f8e4)) else (if i < 3390 then (if i < 3389 then 0x9dd049b6fc9dcf490ce4 else 0x9dcfc9f2f89a4f49dcec918dc) else (if i < 3391 then 0x9c705932e5854b59989e9f292b24519dc3d9dc3a9dc189dc149dc109dc0c9dc089dc049dc00 else 0x9dd0c9dd089c704932e4)))))) else (if i < 3420 then (if i < 3406 then (if i < 3399 then (if i < 3395 then (if i < 3393 then 0x9dd449dd3c9391c else (if i < 3394 then 0x9dd449d13c93f1c else 0x9dd449cb3c9dd349451c)) else (if i < 3397 then (if i < 3396 then 0x9dd449cd3c9dd249491c else 0x9d9449dd3c9bd349ab2c98f2497f1c9dd14856b4) else (if i < 3398 then 0x9db449dd3c9bf349ad2c991249dd1c9dd14 else 0x9dd449cf3c9c1349dd2c98d249651c91f149c90499a9c))) else (if i < 3402 then (if i < 3400 then 0x9dd449d33c9c3349af2c993249711c9dd14 else (if i < 3401 then 0x9dd449d53c9c5349b12c995249dd1c9dd14 else 0x9ecfd98aed934e59a2c69a6c59a8c49f2bd9f2ba91aad8588d9fe71b26519f23d9f23a9f2189f2149f2109f20c9f2089f2049f200)) else (if i < 3404 then (if i < 3403 then 0x9dc12 else 0xa3ee0a40b0a3e68a3e50) else (if i < 3405 then 0xae6e0af6b0ae668ae650 else 0xa0b44a6b18a0eb8a6cb0a7088a6a68a6a50)))) else (if i < 3413 then (if i < 3409 then (if i < 3407 then 0xa0d44ae718a10b8af8b0afe88ae668ae650 else (if i < 3408 then 0xafab0ae668ae644ae640 else 0x0)) else (if i < 3411 then (if i < 3410 then 0xae60a else 0x0) else (if i < 3412 then 0xae6e8a3074ae670a306c else 0xa2f05a22eda30bda30baa2c9ea328aa8a52b184a0703ea3018a3014a3010a300ca3008a3004a3000))) else (if i < 3416 then (if i < 3414 then 0xa3d05a24eda30bda3a9ea428aae652b1a4a0723ea3e18a3e14a3e10a3e0ca3e08a3e04a3e00 else (if i < 3415 then 0xafcb8 else 0xae60a)) else (if i < 3418 then (if i < 3417 then 0x0 else 0xa5544ae720a5e74ae670a5e6c) else (if i < 3419 then 0xa5b06a5d05a5904a5eeda5eeaa22bda569ea608aa8252b144a0743ea5e18a5e14a5e10a5e0ca5e08a5e04a5e00 else 0xa6905a5eeda2abda669ea6e8aae652b1c4a0763ea6a18a6a14a6a10a6a0ca6a08a6a04a6a00))))) else (if i < 3434 then (if i < 3427 then (if i < 3423 then (if i < 3421 then 0xa8105a5eeda26bdb7eb1a7e9ea848aa8255a8252b164a0783ea8218a8214a8210a820ca8208a8204a8200 else (if i < 3422 then 0xa8905a52edb82e1a30bda869ea8c8ab8089b84880346da8a55a8a52b1e4a07a3ea8a18a8a14a8a10a8a0ca8a08a8a04a8a00 else 0xae65cae658ae654)) else (if i < 3425 then (if i < 3424 then 0xb2470ae66cae664 else 0xae674b2470ae66cae664b2454) else (if i < 3426 then 0xae6f0ae698 else 0xae728ae698))) else (if i < 3430 then (if i < 3428 then 0xb8c68 else (if i < 3429 then 0xaaac4ae6c0ae698b6a70b8a68 else 0xaa905aacf9a56eda2cbdaaa9daaa9a038960308e0bc86b3a71af26ab8669b9468aaa55aaa52b204a07c3eaaa18aaa14aaa10aaa0caaa08aaa04aaa00)) else (if i < 3432 then (if i < 3431 then 0xaaac4ae67cae678 else 0xae6f8ae6c8b9088) else (if i < 3433 then 0xae730ae6c8 else 0xae6a4ae6a0)))) else (if i < 3441 then (if i < 3437 then (if i < 3435 then 0xae6ccae6c4 else (if i < 3436 then 0xac0cc1a8bc else 0xae6cc882bc)) else (if i < 3439 then (if i < 3438 then 0xac2ccae6c4894bc else 0xae6ccab0c408eb4ae6ac) else (if i < 3440 then 0xac8ccae6c4090b4ae6ac else 0xa08bcb88b0))) else (if i < 3444 then (if i < 3442 then 0xaaeccae6c4ae6b4b9688 else (if i < 3443 then 0xb8cb0 else 0xae738a5b24ad104ae700a2eeca22bcb92b0)) else (if i < 3446 then (if i < 3445 then 0xad105ad102ad2f2a54eea5ceda58eca0ce6916dea20bdb8eb1aa89eaf48aad055ad052b224a07e3ead018ad014ad010ad00cad008ad004ad000 else 0xae6d4ae6d0a30bc) else (if i < 3447 then 0xae704a3eec else 0xae144ae704a8aecae6e4b9888))))))) else (if i < 3504 then (if i < 3476 then (if i < 3462 then (if i < 3455 then (if i < 3451 then (if i < 3449 then 0xae344ae704ae6ecae6e4 else (if i < 3450 then 0xae704ae6fca48ec else 0xae704ac6fcae6f4a4cec)) else (if i < 3453 then (if i < 3452 then 0xae6fcafaf8ab4f4ae6e4 else 0xad105a5eeda30bdaaa9eafa8aae655ae652b244a0803eae618ae614ae610ae60cae608ae604ae600) else (if i < 3454 then 0xae70cae708ad104a5eec else 0xae744ae73ca6524))) else (if i < 3458 then (if i < 3456 then 0xae744adb3ca6b24 else (if i < 3457 then 0xae744ad53cae734a7724 else 0xae744ad73ca8324ae71c)) else (if i < 3460 then (if i < 3459 then 0xae744adf3cae724ae71c else 0xac534ae72cae724ae71c) else (if i < 3461 then 0xae734abb2cae724ae71c else 0xae544ae73cacb34abd2caa124a191cae714)))) else (if i < 3469 then (if i < 3465 then (if i < 3463 then 0xae744ad93cacd34ae72ca9324a151c92114ad304aac9c else (if i < 3464 then 0xae744add3cacf34abf2ca9924a1d1cae714 else 0xaf4fda60eda10e5ab2c6ab6c5ab8c4afab5afab2a3295b9889b9669afa55afa52b264a0863eafa18afa14afa10afa0cafa08afa04afa00)) else (if i < 3467 then (if i < 3466 then 0xb2470b2454b244c else 0xb2305b06eda44bdb209eb268ab2455b2452b244db244a0883eb2418b2414b2410b240cb2408b2404b2400) else (if i < 3468 then 0xae60a else 0xb5eb8b3694b5e90b5e70b9e50))) else (if i < 3472 then (if i < 3470 then 0xb3505b2cfdb3cf1b28cdb3695b3692b3a8ab3882b3675b36720326e0be66b6c52b9a51ba2500944eb3618b3614b3610b360cb3608b3604b3600 else (if i < 3471 then 0xba45046412 else 0xb5d05b54fdb4ccdb509db6a8ab6882b3676b6e6a8d4660c04eb5e18b5e14b5e10b5e0cb5e08b5e04b5e00)) else (if i < 3474 then (if i < 3473 then 0xb5ecc else 0x9dc12) else (if i < 3475 then 0x95412 else 0x8a812))))) else (if i < 3490 then (if i < 3483 then (if i < 3479 then (if i < 3477 then 0x5de12 else (if i < 3478 then 0x64412 else 0x24812)) else (if i < 3481 then (if i < 3480 then 0x1a812 else 0x16812) else (if i < 3482 then 0x4e16 else 0xb4abc7200e))) else (if i < 3486 then (if i < 3484 then 0xae612 else (if i < 3485 then 0x0 else 0x9dc12)) else (if i < 3488 then (if i < 3487 then 0xae612 else 0x0) else (if i < 3489 then 0x2f450291d0111572d1102ae5024dd6b8d902cce034c2012ad032aa5b0a97a0a80268554e810386903065030624166171e60036510204d3a4490303d0303a33c3971e380301c0301803014030100300c030080300476a0203000 else 0x4d450471d0191573b11048e5044dd6b6d904ace050c201cad5b2a904e8504e825488171e80054690266541a61052510404d3a84904e3d04e3a33c3971e3804e1c04e1804e1404e1004e0c04e0804e047640204e00)))) else (if i < 3497 then (if i < 3493 then (if i < 3491 then 0x714506b1d015157491106ce500cdd6c4d906ece074c2072ad072aa5aea971ea8068855508107a6907265072624166171e60078510644d3a6490123d0763a34639822380721c0721807214072100720c07208072047460207200 else (if i < 3492 then 0x91450892d0851d0591575711086e505add6c6d908ace08ccd08ecc096c2068ad094aa5c6a97a2a809285092825488171e8009c6909265092624166171e6009a510804d3ac490263d0983a34839824380921c0921809214092100920c09208092047400209200 else 0xb4e50c8da0bcce0ccc20dc690d8510d43a0ae1a0c4180b8160c4140ba120c4100d00e0c40c0d20a0c4080e0060c4040c60371e020c400)) else (if i < 3495 then (if i < 3494 then 0xc3450c1440b31d0b11c00315799110b6e503add0cada6c8d979ad80bece0cec207ead5bca90aa8554c810de690826541c610da510ac4d3a04903e3d0d63a34a39826380c61c0c6180c6140c6100c60c0c6080c604720020c600 else 0x107451032d0fd1d0f31575911100f50fee501edd10ada6dcd979cd8104ce10ec2064ad10caa604a97aca80808555281112721106a1186911a6810865108624166171e60116511084d1084a39c4971e480203d1143a3523982a381081c1081810814108101080c10808108046ec0210800) else (if i < 3496 then 0x1414513935135251311d1251577911136fd132e503cdd6fcd913ace13ccd13ecc144c212cad5bea914a9a148921468a14285142825488171e8015069080654386114e511424d1424a39c4971e480403d14c3a37839836381421c1421814214142101420c14208142046cc0214200 else 0x171451611d1591576911164e5166e4002dd798d916cce176c2128ad602a912e8555481186690fa65436611825115e4d3a24900a3d17e3a3b239848381721c1721817214172101720c17208172046b20217200))) else (if i < 3500 then (if i < 3498 then 0x162e515add16ece178c218869184511803a0ae1a17418168161741416a121741017a0e1740c17c0a1740818a06174041720371e0217400 else (if i < 3499 then 0x1ab451a51d19b15729111a6e51a2dd6bcd91a8ce1aec21acad1acaa5aea971ea801c855c0811b26901265444611b05119c4d3aa491ac3d1ac3a33c3971e381ac1c1ac181ac141ac101ac0c1ac081ac0465c021ac00 else 0x1c9451c31d1bd15739111c4e51c0dd6c0d91c6ce1ccc219cad5b8a9040855ce811d06902065446611ce511ca4d1ca4a39c4971e481ca3d1ca3a33c3971e381ca1c1ca181ca141ca101ca0c1ca081ca0465a021ca00)) else (if i < 3502 then (if i < 3501 then 0x1e3451dd1d1db15735111dee51e4dd1e4da6b2d971ed81e0ce1e6c219ead5baa903c855d0811ec6901e65448611ea511e44d1e44a39c4971e481c03d1e83a34439820381e41c1e4181e4141e4101e40c1e4081e404658021e400 else 0x20b452051d26f1920d1520d127211171f10206e525ee11fcdd6bad9208ce20ec21a4b5244b119aad5e2a90468d24889018855f2810286d22a690106546e611c255218511bc4d3b4492043e20c3d2683c20c3a33c3971e3820c1c20c1820c1420c1020c0c20c082520620c046540220c00) else (if i < 3503 then 0x257072590526d0323aff270fb230f7276f321cef272eb212e7278e3204df268dd26adb268da238cf262cb22ec7264c321abf260bb1dcb7274b31f6af202ad25cab2329f2349e23e9b06a972669327a922108f24a8b198872428308477250731306f24c6b01667246630fc5722c5300e4f2284b8d8491ba3f2163b84a390b21b0b01a26a1926818160171621625a1526814220132221223c11268102240f2260e2360d2680c2400b27c0a21e092680824e0727e06214052680425403950022040126800 else 0x299452071d2fd191fd1573311294e52eae129add29ada6b2d971ed8296ce29cc21a6b52d2b11a2ad5e6a90488d2d689044855f08102a6d2b86902465470611c4552a6511c04d3b6492943e29a3d2f43c29a3a33c3971e3829a1c29a1829a1429a1029a0c29a082e00629a046500229a00)))))) else (if i < 3532 then (if i < 3518 then (if i < 3511 then (if i < 3507 then (if i < 3505 then 0x2e5072e7052fb032c8ff2fefb2bef7304f32aaef300eb2a0e7306e31f8df202dd2f8db2c6cf2eecb2bcc72f0c32a8bf2ecbb1deb7302b3294af2f4ad2e8ab2f4aa2c09f2c29e2cc9b06c972f2933089229e8f2d88b1a0872d083086772de731326f2da6b042672d4630fe572ba530224f2b64b8da491be3f2a43b84c390b61b0b41a2f6192f41816417166162e8152f4142ae132b0122ca112f4102b20f2b40e2c40d2f40c2ce0b30a0a2ac092f4082dc0730c062a2052f4042e20394c02294012f400 else (if i < 3506 then 0x33b4520d1573d1129add6c2d9338ce33ec21acad5eaa904e855f68103065476611ca4d3bc4933c3633c3571e3433c3233c3171e3033c1c33c1833c1433c1033c0c33c0864e0233c00 else 0x35f4535d3d3551d74f192111535b0519ee56f6e129edd358ce366c2364ba360b5360b25aeb171eb0362aa12c8d5c4890646d4826983061360553605239c5171e5082e4919c3e3763a82c39834383601c3601836014360103600c36008636063600436000)) else (if i < 3509 then (if i < 3508 then 0x37f463814537d443831d3831a7211971f18213151dae572ee12a0dd37ace384c2354b5600b1134951248d612890f26d4806983c61382553825239c5171e5083a491bc3e3b03a83839846383821c3821838214382103820c38208632063820438200 else 0x39b453831d78519215151e4e5770e12a2dd398ce39ec2360b560eb11428d618891086d48c698406139c4639c4571e4439c4239c4171e401ca3e3bc3a83e3989c3839c1c39c1839c1439c1039c0c6300639c0439c00) else (if i < 3510 then 0x3bb453af2579121219158a311342ed772e92a6dd892d93b8ce3bec236abd620b91b0ad878a915295622910528587a8111c75496710366585e6139c563bc5571e543bc5233c4e3bc4d71e4c3bc4a84e4989c481ce3d84e393bc1c3bc183bc143bc103bc0c6240a3bc083bc0488a023bc00 else 0x3c9453c32572b2121b153caed3caea6b2e971ee82a8dd3c6ce3cec200cbd3ccba6e2b97c6b805a9563a913ca753ca724167171e701006e8b86101e56484520244e4424a8b6498ca48850393ca1c3ca183ca143ca103ca0c61c0a3ca083ca043ca00))) else (if i < 3514 then (if i < 3512 then 0x3e5463e7453e3443e9253e9227212171f2021d153c2ed6d4e92aadd3e0ce3ecc23f0c13f2c0014bd3eaba708b97ceb80889d058953ee92646917f0903e8753e8724167171e701026e8bc610f256486520104e4644a8ba498d648852393e81c3e8183e8143e8103e80c5ee0a3e8083e8043e800 else (if i < 3513 then 0x415453e92575b2121f153caed6dee92acdd412ce072bd418ba70cb97d6b80929564a914165e4165d71e5c4165a4165971e581085648c520304e4764a8be4991848854394161c4161841614416105de0a416084160441600 else 0x427454212d74529221153daf56d8f12aedd424ce002c5798c142cba0609d65e993f876430720f86e4946a0ea6646c628c049856394281c4281842814428105ae0e4280c428084280442800)) else (if i < 3516 then (if i < 3515 then 0x42b05222dd2b0ad0629d432728c249858390b81a42e181681642e144221242e104280f71e0e42e0c7f40a42e0880e0642e048c40242e00 else 0x4514544b2d725292251543ef56d6f12b2dd44cce44ecc196c5456c274ac17eec0454ba0029d798993dc7647a7234c6e4926a1f466460628cc4985a394521c4521845214452105480e4520c452084520445200) else (if i < 3517 then 0x45905226dd2b4ad45e9a45c928ce4985c390ba1a45a1816a1645a144221245a104520f71e0e45a0c7f60a45a088100645a048d00245a00 else 0x475454632d75f2922b1591f11440f56e0f12b8dd90cd9472ce1f0c5762c1478ba1b2ad8f8a90a29d76099054858fa81416764767571e744767234e6e4966a33c664766571e64476628dc6191860110560384d8dc491d03d85e394761c4761847614476104c40e4760c47608476049040247600)))) else (if i < 3525 then (if i < 3521 then (if i < 3519 then 0x48b4547f2d7872922d1543cf5774f12badd488ce368c5716c148eba1569d714994167648c7571e7448c7239c6e48c6d71e6c48c6a1d266496629326193460112568de498603948c1c48c1848c1448c104b00e48c0c48c0848c0448c00 else (if i < 3520 then 0x4a7454a32d7312922f154a8f54a8f26b2f171ef02bcdd4a4ce49cc55b6c14aaba4a89d4a89a5489971e981368e05a766347203c6e6106a04466572628e249864394a81c4a8184a8144a8104900e4a80c4a8084a8044a800 else 0x4b9454bb2d4bb2a7212971f28231154a2f56e8f12bedd4b6ce4b4c55b4c14bcba4ba9d4ba9a5489971e981388e05876642721246e6146a018665da628e449866394ba1c4ba184ba144ba1047c0e4ba0c4ba084ba044ba00)) else (if i < 3523 then (if i < 3522 then 0x4d1454cf3d50939513314b52d74d29233154cd054f90149cf56f4f12c0dd4c8ce4d4ca4c8c64d2c54fec44d2c25aec171ec006ebe4fcba358b64e0b21a8ae4daaa4d29d4d29a5489971e9808c9613c8e06876644727f8718047012c6e6066a01c665e4629386193e608e849868394d21c4d218424164d2144d2104680e4d20c4d2084d2044d200 else 0x4ed074ef05503034b6ff50efb514f94b2f7506f33e0ef50aeb37ae7510e3208df234dd504db4a4cf4facb49ac74f6c33c6bf4f4bb1e0b750cb3296af2c2ad4f2ab4c89f4fe9d4ca9b4fe9a08a9708e964e89313a8f13e8e4e28b04a874dc83066774e6737b4727fc7180a7012a6f4de6b01a674d86393a61104574885302c4f4724b8ea491c63f3b83b86a390be1b0bc1a500194fe1816c1716e164f0154fe1444c1344e124ca114fe104660f46a0e4c80d4fe0c4d60b7fa0a412094fe084e40781206398054fe044ea0393c02338014fe00) else (if i < 3524 then 0x547454bb2d77b29237154a8f5700f12c4dd4cac64d2c54fec45ccc154aba5487e5487d71e7c5487a5487971e780927664a721426e6186a04e665f6628ec4986c395481c54818548144520e5480c548085480454800 else 0x55b4555935727312391555cfd55cfa6b2f971ef82c6dd55ccd55cca5aec971ec84ccc655eba35ab649c9e5c29a00c966ca9219e8e6088a1a28656c828ee4986e3955c1c55c1855c1443a1255c1055c0c55c0855c0455c00))) else (if i < 3528 then (if i < 3526 then 0x5754557735577327213171f3023b15558fd6eaf92c8dd576cd576ca5aec971ec84cec6578ba35cb64b49e5c89a0149670a923548e60a8a19a865d4828f049870395761c576185761443412576105760c576085760457600 else (if i < 3527 then 0x5ad45577357513123d1555cfd6f8f92cadd5aea65aea571ea45aea25aea171ea04d29e5cc9a0729670c923608e60e8a1ac865ea828f249872395ae1c5ae18428125ae105ae0c5ae085ae045ae00 else 0x5cb4557f3d77d3923f1556305705012ccdd5aece5cccd71ecc5ccca548c65ccc571ec45ccc20a0be70eba370b661ab21b8ae5f8aa4d49e7a4928f449874395cc1c5cc1841e165cc145cc105cc0c5cc085cc045cc00)) else (if i < 3530 then (if i < 3529 then 0x5dd455d73d743392411556f056ef012cedd580ce582cd584cc5ecca4c2c65fac2002be798ba356b661eb2280ae282ad284ac5e0aa4d69e7a692808908f64995648876395de1c5de18416165de145de105de0c5de085de045de00 else 0x5e9455d33d755392451556b056fb012d2dd5aece5eacd71ecc5eaca51cc65f8c207cbe762ba36cb6620b233cae5eaad71eac5eaaa4da9e7a8923628e940618f849878395ea1c5ea183fa165ea145ea105ea0c5ea085ea045ea00) else (if i < 3531 then 0x5f5455d93d77f392491557105703012d6dd588ce58acd58ccc5f8ca548c65f6c571ec45f6c209ebe760ba372b6622b233cae5f6ad71eac5f6aa4dc9e7aa92940811466e8fa4987a395f61c5f6183de165f6145f6105f60c5f6085f6045f600 else 0x60d455fd3d7893924b1556505793012d8dd5aece60ecd71ecc60eca524c6526c5528c461ac2120be716ba39cb660eb571eb460eb21d6ae620aa4e09e7ae923648e8fc4987c3960e1c60e183d81660e1460e1060e0c60e0860e0460e00))))) else (if i < 3546 then (if i < 3539 then (if i < 3535 then (if i < 3533 then 0x617455ff3d78b3924d1556705797012dadd594ce596cd598cc61aca548c6618c571ec4618c2122be714ba39cb6618b571eb4618b21d4ae622aa4e29e7b0921486e8fe4987e396181c618183d61661814618106180c618086180461800 else (if i < 3534 then 0x62f4562d3d7233924f1562b056b5012dcdd498ce6f0ca49ec663cc23c4be638ba002b6798b20e2ae0e4ad0e6ac662aa4e49e7b292900498863995a386301c6301839c1663014630106300c630086300463000 else 0x6494563f3d783397f3292511562705777012dedd516ce518cd51acc70eca548c664ac571ec464ac2416be64abd71ebc64aba192b6714b2056ae760aa4e89e7b6928069180c9014a6e902498883964a1c64a183401664a1464a1064a0c64a0864a0464a00)) else (if i < 3537 then (if i < 3536 then 0x64d456413d76739253156290576d012e0dd4c6ce710ca52ac6656c23febe652ba194b6712b2002ae798aa4ea9e7b8929044988a3964e1c64e1833c1664e1464e1064e0c64e0864e0464e00 else 0x66545681416673d6673a7213971f386692a3e52637f1e25715665066670567d04667026b30171f0055afe674fa4a6f6678f23c8ee670ea1e2e668ae2298de2e4dd2e6dc66cda558ce6f2ca4a2c66fec23c2be6daba1dab676eb21fcae1fead202ac6beaa4ec9e7bc929064988c396661c1701a6661818e1666614666106660c666086660466600) else (if i < 3538 then 0x6650767d0567f0367d02574ff684fb4b8f768cf3690f23e6ef3e2ee686eb380e737ce668ee320adf258dd682db556cf672cb4a0c7676c33c0bf66ebb1d8b7688b31faaf200ad66aab4d09f4ee9e5ca9b0709767a937be9235e8f60c8b1aa875e88309077648731406f6166b04c675f4631065748a5302e4f4744b908491c83f3ba3b88e390c21b0c01a67e1967c1818c17190166641567c144261342a125ac1167c104500f4580e5460d67c0c5dc0b8000a4140967c0862e078140639a0567c0464c039480233a0167c00 else 0x6673d7373925b156b2d66b2d571ed46b2d26b2d171ed055cce6f8ca4a8c6700c23cabe6deba1e4b6770b229aae2e8ad2f4ac6c2aa4f09e7c09290a49890396b21c172166b2146b2106b20c6b2086b2046b200))) else (if i < 3542 then (if i < 3540 then 0x6934573f4166d3d25f156b3066c30571f046c302560fe6fafa4acf6702f23d0ee6e0ea1eee6772e233cde6c2dd71edc6c2da2eaad4f29e7c29290c49892396c21c15c1a6c2186c2146c2106c20c6c2086c2046c200 else (if i < 3541 then 0x6d1466d3456cf4475d416713d261156b3066df0571f046df02568fe78efa4aef6776f2416ee6deed71eec6deea350e6774e2314de316dd318dc6e0da79eb22ecad4f49e7c49290e49894396de1c1261a6de186de146de106de0c6de086de046de00 else 0x6e745753416753d263156b3066f90571f046f9025aefe6f8fd71efc6f8fa520f6704f23d2ee78eea36ee6792e2320de322dd324dc6fada2eead4f89e7c89291249896396f81c0f61a6f8186f8146f8106f80c6f8086f8046f800)) else (if i < 3544 then (if i < 3543 then 0x6e54578d416793d265156b3067010571f047010258efe590fd592fc704fa548f6700f571ef4700f23d4ee776ea374e6796e230ede310dd312dc702da2f0ad4fa9e7ca9291449898397001c0f41a7001870014700107000c700087000470000 else 0x707457814167b3d579357df313f125267156610678f025aefe70cfd71efc70cfa7d0f97d6f852cf6532f5534f470ef2416ee70ced71eec70cea38ee6716e21b4de762da55ecd7c8c92f2ad4fc9e7a49a074967d0923668e7ae8a1ae867a882806719164989a3970c1c0ec1a70c1870c1442c1270c1070c0c70c0870c0470c00) else (if i < 3545 then 0x6670767d0573703576ff750fb4baf777af33e8ef75aeb382e7784e320cdf268dd73cdb55ccf6f8cb4a8c7700c33cabf6debb1e4b7770b329aaf2f4ad6c2ab4d29f4fe9e5cc9b0729770c937d6923608f60e8b1ac875ea830927764a731426f6186b04e675f6631085748c530304f4764b918491ca3f3bc3b89c390c61b0c41a7201971e1817217174166b21571e144281342e125ae1171e104520f45a0e5480d71e0c5de0b8020a4160971e08630078160639c0571e0464e0394a0233c0171e00 else 0x7210e7210d71f0c7210a7210971f086670667f0567d0473702576fe750fa4baf677af23e8ee75aea382e6784e220cde26add268dc73cda2f6ad5009e7d89291a4989e390c61a7201872014720107200c720087200472000)))) else (if i < 3553 then (if i < 3549 then (if i < 3547 then 0x721467374571f44737426b33e7373d71f3c7373a57b36753324bf2e78d2a3f52675d223871e7951a31b1631f1531d1473f126810526cdd2faad5029e7da9291c498a0390a81e7361c7361873614736107360c736087360473600 else (if i < 3548 then 0x7214673d4571f4473d426a73e6ab3d6a93c73f3a57d36755324c12e77f2a3f72675f223891e7911a33d1673d1571f1473d126830526edd2fcad5049e7dc9291e498a2390a61e73c1c73c1873c1473c1073c0c73c0873c0473c00 else 0x721467514571f44751426953e6993d6973c7533a5af367513571f347513251f2e77d2a3fd267812238b1e7891a2891628d1528b147551268505270dd2fead5089e7de92920498a43905e1e7501c7501875014750107500c750087500475000)) else (if i < 3551 then (if i < 3550 then 0x7214675b4571f4475b4269b3e69f3d69d3c75d3a58736781325232e7832a4172675b2571f2475b2238d1e7871a28f16293152911475f1268705272dd300ad50a9e7e092922498a63905c1e75a1c75a1875a1475a1075a0c75a0875a0475a00 else 0x71b4671d4571944795426b33e7713d71f3c7713a59b3659f3559d347933253b2e53f2d53d2c7972a4072640b25409247752239d1e7711d71f1c7711a3331633715335147731268b05274dd79eba302ad50c9e7e49292a498a8390081e7701c7701877014770107700c770087700477000) else (if i < 3552 then 0x7214677b4571f4477b426a13e6a53d6a33c78d3a5a1365a5355a33477d325492e77b2d71f2c77b2a401264052540324783223931e3971d3951c78b1a32d163311532f1477f126690668d0569104276dd304ad50e9e5129d5149c7e6927f27292c498ac390061e77a1c77a1877a1477a1077a0c77a0877a0477a00 else 0x721467854571f44785426ad3e6b13d6af3c7953a5a7365ab355a934789325412e5452d5432c78b2a40d264112540f247872239d1e7851d71f1c7851a3271632b15329147911268f05278dd306ad5109e7ea9292e498ae390041e7841c7841878414784107840c784087840478400))) else (if i < 3556 then (if i < 3554 then 0x7cd077e9037bcff7befd7dafb4bcf77e6f33ecef3f2ed7e0eb384e77eae320edf27add7dcdb7bacf7eccb52ec7530c6536c5538c47d2c3418bf7d6bd7d0bb7d6ba390b77d4b31b6af7e2ab4aa9f7ca9b3ce977c4931e68f7e48b29c87308857c283096777b67380c711446f7b06b050677aa6310e5748e530344f4784b930491cc3f3be3b8b2390ce1b0cc1a7d8197d6180ee170f0167d0157d61417613178127c0117d6104540f45c0e54a0d7d60c7a60b8080a418097d6087b2078180639e057d6047b8039540233e017d600 else (if i < 3555 then 0x8010527cdd30aad7fe9d286857fa768b4390d01a8021817a16802145de1371e12802107f40e8020c7f60a8020881a06802049580280200 else 0x8150527edd30cad0e885812768186a95c390d21a8161817c16816146301371e128161080e0e8160c8100a8160881a068160495e0281600)) else (if i < 3558 then (if i < 3557 then 0x88d0788f058a103870ff8a4fb866f78acf3852ef8a6eb842e7844e58b0e383adf8aedb86ecf896cb864c7898c3850bf894bb81cb781eb58aab31eaaf8a8ab8689f86a9e8749b0789789a938b2928328f8808b82e8787c8309a77888731546f8826b14e6787e6311e5786253934511164f8604b83e3f89c3d84e3b89c3a0da1b0d81a89e1989c1818217184168901589c1485613858128721189c1085a0f85c0e86c0d89c0c8760b8b40a8540989c08884079420684e0589c048860395a0283e0189c00 else 0x907079090591d038f0ff920fb8e4f792cf38d2ef8d4ed924eb8bce7922e383cdf92edb8eecf912cb8e2c7914c38c6bf8c8bd910bb8b8b790eb31ecaf92aab8e89f8ea9e8f49b1f2979289307a8f9168b9308a830878fc830a4779267309c6f9026b150678fe638be57918558dc53918528284f8e04b9344a1183f11a3e8de3b0de1b0dc1a91a1991818186171881690a15918148c0138c2128f211918108cc0f8ce0e8ec0d9180c8e60b9360a8dc09918088f607956068be05918049000395c028400191800) else (if i < 3559 then 0x94905946fd944cd94e8a9528293c769546a0e01a94a1818a1694a1464e1371e1294a108c40e94a0c8d00a94a089580694a0495e0294a00 else 0x6307065050770304cff07afb042f7080f3030ef07ceb028e7082e301cdf01edd078db04acf06ccb040c706ec302ebf06abb01ab707eb3020af022ad068ab0449f0469e0509b0069707093084920268f0588b01687054830087705e730106f05a6b004670566300e5703e530024f03c4b08c490183f02c3b08a3900c1b00a1a074190721801217014160661507214034130361204e11072100380f03a0e0480d0720c0520b0860a032090720805c070880602a05072040600308e020240107200))))))))))))

def nsE : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 4
  | 3 => 48
  | 4 => 177
  | 5 => 560
  | 6 => 1500
  | 7 => 1199
  | 8 => 71
  | 9 => 1
  | _ => 0
def offE : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 4
  | 4 => 52
  | 5 => 229
  | 6 => 789
  | 7 => 2289
  | 8 => 3488
  | 9 => 3559
  | _ => 0

def stateE (s i : Nat) : List Nat := unpackWords wordE 11 10 (stateWordE (offE s+i))

def actionLookup (h : Nat) : Nat → Nat → Nat
  | 0, _ => 1000000
  | t+1, w => if w = 0 then 1000000 else
      if (w &&& 511) = h then ((w >>> 9) &&& 0x7ff) - 1
      else actionLookup h t (w >>> 20)

def actionE (s i h : Nat) : Nat := actionLookup h 84 (actionWordE (offE s+i))

def checkE := barrier 76 stateE nsE actionE

theorem rootPerm : inputs.Perm (stateE 9 0) := List.isPerm_iff.1 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c2_0 : span (checkE 2) 4 0 = true := by decide +kernel
theorem cs2 : span (checkE 2) 4 0 = true := c2_0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c3_0 : span (checkE 3) 8 0 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c3_8 : span (checkE 3) 8 8 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c3_16 : span (checkE 3) 8 16 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c3_24 : span (checkE 3) 8 24 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c3_32 : span (checkE 3) 8 32 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c3_40 : span (checkE 3) 8 40 = true := by decide +kernel
theorem cs3 : span (checkE 3) 48 0 = true := (@span_join (checkE 3) 24 0 24 (@span_join (checkE 3) 8 0 16 c3_0 (@span_join (checkE 3) 8 8 8 c3_8 c3_16)) (@span_join (checkE 3) 8 24 16 c3_24 (@span_join (checkE 3) 8 32 8 c3_32 c3_40)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_0 : span (checkE 4) 8 0 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_8 : span (checkE 4) 8 8 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_16 : span (checkE 4) 8 16 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_24 : span (checkE 4) 8 24 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_32 : span (checkE 4) 8 32 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_40 : span (checkE 4) 8 40 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_48 : span (checkE 4) 8 48 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_56 : span (checkE 4) 8 56 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_64 : span (checkE 4) 8 64 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_72 : span (checkE 4) 8 72 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_80 : span (checkE 4) 8 80 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_88 : span (checkE 4) 8 88 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_96 : span (checkE 4) 8 96 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_104 : span (checkE 4) 8 104 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_112 : span (checkE 4) 8 112 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_120 : span (checkE 4) 8 120 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_128 : span (checkE 4) 8 128 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_136 : span (checkE 4) 8 136 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_144 : span (checkE 4) 8 144 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_152 : span (checkE 4) 8 152 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_160 : span (checkE 4) 8 160 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_168 : span (checkE 4) 8 168 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c4_176 : span (checkE 4) 1 176 = true := by decide +kernel
theorem cs4 : span (checkE 4) 177 0 = true := (@span_join (checkE 4) 88 0 89 (@span_join (checkE 4) 40 0 48 (@span_join (checkE 4) 16 0 24 (@span_join (checkE 4) 8 0 8 c4_0 c4_8) (@span_join (checkE 4) 8 16 16 c4_16 (@span_join (checkE 4) 8 24 8 c4_24 c4_32))) (@span_join (checkE 4) 24 40 24 (@span_join (checkE 4) 8 40 16 c4_40 (@span_join (checkE 4) 8 48 8 c4_48 c4_56)) (@span_join (checkE 4) 8 64 16 c4_64 (@span_join (checkE 4) 8 72 8 c4_72 c4_80)))) (@span_join (checkE 4) 48 88 41 (@span_join (checkE 4) 24 88 24 (@span_join (checkE 4) 8 88 16 c4_88 (@span_join (checkE 4) 8 96 8 c4_96 c4_104)) (@span_join (checkE 4) 8 112 16 c4_112 (@span_join (checkE 4) 8 120 8 c4_120 c4_128))) (@span_join (checkE 4) 24 136 17 (@span_join (checkE 4) 8 136 16 c4_136 (@span_join (checkE 4) 8 144 8 c4_144 c4_152)) (@span_join (checkE 4) 8 160 9 c4_160 (@span_join (checkE 4) 8 168 1 c4_168 c4_176)))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_0 : span (checkE 5) 8 0 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_8 : span (checkE 5) 8 8 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_16 : span (checkE 5) 8 16 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_24 : span (checkE 5) 8 24 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_32 : span (checkE 5) 8 32 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_40 : span (checkE 5) 8 40 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_48 : span (checkE 5) 8 48 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_56 : span (checkE 5) 8 56 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_64 : span (checkE 5) 8 64 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_72 : span (checkE 5) 8 72 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_80 : span (checkE 5) 8 80 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_88 : span (checkE 5) 8 88 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_96 : span (checkE 5) 8 96 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_104 : span (checkE 5) 8 104 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_112 : span (checkE 5) 8 112 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_120 : span (checkE 5) 8 120 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_128 : span (checkE 5) 8 128 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_136 : span (checkE 5) 8 136 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_144 : span (checkE 5) 8 144 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_152 : span (checkE 5) 8 152 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_160 : span (checkE 5) 8 160 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_168 : span (checkE 5) 8 168 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_176 : span (checkE 5) 8 176 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_184 : span (checkE 5) 8 184 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_192 : span (checkE 5) 8 192 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_200 : span (checkE 5) 8 200 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_208 : span (checkE 5) 8 208 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_216 : span (checkE 5) 8 216 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_224 : span (checkE 5) 8 224 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_232 : span (checkE 5) 8 232 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_240 : span (checkE 5) 8 240 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_248 : span (checkE 5) 8 248 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_256 : span (checkE 5) 8 256 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_264 : span (checkE 5) 8 264 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_272 : span (checkE 5) 8 272 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_280 : span (checkE 5) 8 280 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_288 : span (checkE 5) 8 288 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_296 : span (checkE 5) 8 296 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_304 : span (checkE 5) 8 304 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_312 : span (checkE 5) 8 312 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_320 : span (checkE 5) 8 320 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_328 : span (checkE 5) 8 328 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_336 : span (checkE 5) 8 336 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_344 : span (checkE 5) 8 344 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_352 : span (checkE 5) 8 352 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_360 : span (checkE 5) 8 360 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_368 : span (checkE 5) 8 368 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_376 : span (checkE 5) 8 376 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_384 : span (checkE 5) 8 384 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_392 : span (checkE 5) 8 392 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_400 : span (checkE 5) 8 400 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_408 : span (checkE 5) 8 408 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_416 : span (checkE 5) 8 416 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_424 : span (checkE 5) 8 424 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_432 : span (checkE 5) 8 432 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_440 : span (checkE 5) 8 440 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_448 : span (checkE 5) 8 448 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_456 : span (checkE 5) 8 456 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_464 : span (checkE 5) 8 464 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_472 : span (checkE 5) 8 472 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_480 : span (checkE 5) 8 480 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_488 : span (checkE 5) 8 488 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_496 : span (checkE 5) 8 496 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_504 : span (checkE 5) 8 504 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_512 : span (checkE 5) 8 512 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_520 : span (checkE 5) 8 520 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_528 : span (checkE 5) 8 528 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_536 : span (checkE 5) 8 536 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_544 : span (checkE 5) 8 544 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c5_552 : span (checkE 5) 8 552 = true := by decide +kernel
theorem cs5 : span (checkE 5) 560 0 = true := (@span_join (checkE 5) 280 0 280 (@span_join (checkE 5) 136 0 144 (@span_join (checkE 5) 64 0 72 (@span_join (checkE 5) 32 0 32 (@span_join (checkE 5) 16 0 16 (@span_join (checkE 5) 8 0 8 c5_0 c5_8) (@span_join (checkE 5) 8 16 8 c5_16 c5_24)) (@span_join (checkE 5) 16 32 16 (@span_join (checkE 5) 8 32 8 c5_32 c5_40) (@span_join (checkE 5) 8 48 8 c5_48 c5_56))) (@span_join (checkE 5) 32 64 40 (@span_join (checkE 5) 16 64 16 (@span_join (checkE 5) 8 64 8 c5_64 c5_72) (@span_join (checkE 5) 8 80 8 c5_80 c5_88)) (@span_join (checkE 5) 16 96 24 (@span_join (checkE 5) 8 96 8 c5_96 c5_104) (@span_join (checkE 5) 8 112 16 c5_112 (@span_join (checkE 5) 8 120 8 c5_120 c5_128))))) (@span_join (checkE 5) 72 136 72 (@span_join (checkE 5) 32 136 40 (@span_join (checkE 5) 16 136 16 (@span_join (checkE 5) 8 136 8 c5_136 c5_144) (@span_join (checkE 5) 8 152 8 c5_152 c5_160)) (@span_join (checkE 5) 16 168 24 (@span_join (checkE 5) 8 168 8 c5_168 c5_176) (@span_join (checkE 5) 8 184 16 c5_184 (@span_join (checkE 5) 8 192 8 c5_192 c5_200)))) (@span_join (checkE 5) 32 208 40 (@span_join (checkE 5) 16 208 16 (@span_join (checkE 5) 8 208 8 c5_208 c5_216) (@span_join (checkE 5) 8 224 8 c5_224 c5_232)) (@span_join (checkE 5) 16 240 24 (@span_join (checkE 5) 8 240 8 c5_240 c5_248) (@span_join (checkE 5) 8 256 16 c5_256 (@span_join (checkE 5) 8 264 8 c5_264 c5_272)))))) (@span_join (checkE 5) 136 280 144 (@span_join (checkE 5) 64 280 72 (@span_join (checkE 5) 32 280 32 (@span_join (checkE 5) 16 280 16 (@span_join (checkE 5) 8 280 8 c5_280 c5_288) (@span_join (checkE 5) 8 296 8 c5_296 c5_304)) (@span_join (checkE 5) 16 312 16 (@span_join (checkE 5) 8 312 8 c5_312 c5_320) (@span_join (checkE 5) 8 328 8 c5_328 c5_336))) (@span_join (checkE 5) 32 344 40 (@span_join (checkE 5) 16 344 16 (@span_join (checkE 5) 8 344 8 c5_344 c5_352) (@span_join (checkE 5) 8 360 8 c5_360 c5_368)) (@span_join (checkE 5) 16 376 24 (@span_join (checkE 5) 8 376 8 c5_376 c5_384) (@span_join (checkE 5) 8 392 16 c5_392 (@span_join (checkE 5) 8 400 8 c5_400 c5_408))))) (@span_join (checkE 5) 72 416 72 (@span_join (checkE 5) 32 416 40 (@span_join (checkE 5) 16 416 16 (@span_join (checkE 5) 8 416 8 c5_416 c5_424) (@span_join (checkE 5) 8 432 8 c5_432 c5_440)) (@span_join (checkE 5) 16 448 24 (@span_join (checkE 5) 8 448 8 c5_448 c5_456) (@span_join (checkE 5) 8 464 16 c5_464 (@span_join (checkE 5) 8 472 8 c5_472 c5_480)))) (@span_join (checkE 5) 32 488 40 (@span_join (checkE 5) 16 488 16 (@span_join (checkE 5) 8 488 8 c5_488 c5_496) (@span_join (checkE 5) 8 504 8 c5_504 c5_512)) (@span_join (checkE 5) 16 520 24 (@span_join (checkE 5) 8 520 8 c5_520 c5_528) (@span_join (checkE 5) 8 536 16 c5_536 (@span_join (checkE 5) 8 544 8 c5_544 c5_552)))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_0 : span (checkE 6) 8 0 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_8 : span (checkE 6) 8 8 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_16 : span (checkE 6) 8 16 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_24 : span (checkE 6) 8 24 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_32 : span (checkE 6) 8 32 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_40 : span (checkE 6) 8 40 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_48 : span (checkE 6) 8 48 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_56 : span (checkE 6) 8 56 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_64 : span (checkE 6) 8 64 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_72 : span (checkE 6) 8 72 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_80 : span (checkE 6) 8 80 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_88 : span (checkE 6) 8 88 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_96 : span (checkE 6) 8 96 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_104 : span (checkE 6) 8 104 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_112 : span (checkE 6) 8 112 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_120 : span (checkE 6) 8 120 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_128 : span (checkE 6) 8 128 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_136 : span (checkE 6) 8 136 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_144 : span (checkE 6) 8 144 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_152 : span (checkE 6) 8 152 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_160 : span (checkE 6) 8 160 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_168 : span (checkE 6) 8 168 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_176 : span (checkE 6) 8 176 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_184 : span (checkE 6) 8 184 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_192 : span (checkE 6) 8 192 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_200 : span (checkE 6) 8 200 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_208 : span (checkE 6) 8 208 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_216 : span (checkE 6) 8 216 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_224 : span (checkE 6) 8 224 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_232 : span (checkE 6) 8 232 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_240 : span (checkE 6) 8 240 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_248 : span (checkE 6) 8 248 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_256 : span (checkE 6) 8 256 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_264 : span (checkE 6) 8 264 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_272 : span (checkE 6) 8 272 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_280 : span (checkE 6) 8 280 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_288 : span (checkE 6) 8 288 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_296 : span (checkE 6) 8 296 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_304 : span (checkE 6) 8 304 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_312 : span (checkE 6) 8 312 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_320 : span (checkE 6) 8 320 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_328 : span (checkE 6) 8 328 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_336 : span (checkE 6) 8 336 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_344 : span (checkE 6) 8 344 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_352 : span (checkE 6) 8 352 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_360 : span (checkE 6) 8 360 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_368 : span (checkE 6) 8 368 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_376 : span (checkE 6) 8 376 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_384 : span (checkE 6) 8 384 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_392 : span (checkE 6) 8 392 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_400 : span (checkE 6) 8 400 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_408 : span (checkE 6) 8 408 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_416 : span (checkE 6) 8 416 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_424 : span (checkE 6) 8 424 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_432 : span (checkE 6) 8 432 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_440 : span (checkE 6) 8 440 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_448 : span (checkE 6) 8 448 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_456 : span (checkE 6) 8 456 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_464 : span (checkE 6) 8 464 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_472 : span (checkE 6) 8 472 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_480 : span (checkE 6) 8 480 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_488 : span (checkE 6) 8 488 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_496 : span (checkE 6) 8 496 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_504 : span (checkE 6) 8 504 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_512 : span (checkE 6) 8 512 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_520 : span (checkE 6) 8 520 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_528 : span (checkE 6) 8 528 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_536 : span (checkE 6) 8 536 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_544 : span (checkE 6) 8 544 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_552 : span (checkE 6) 8 552 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_560 : span (checkE 6) 8 560 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_568 : span (checkE 6) 8 568 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_576 : span (checkE 6) 8 576 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_584 : span (checkE 6) 8 584 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_592 : span (checkE 6) 8 592 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_600 : span (checkE 6) 8 600 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_608 : span (checkE 6) 8 608 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_616 : span (checkE 6) 8 616 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_624 : span (checkE 6) 8 624 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_632 : span (checkE 6) 8 632 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_640 : span (checkE 6) 8 640 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_648 : span (checkE 6) 8 648 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_656 : span (checkE 6) 8 656 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_664 : span (checkE 6) 8 664 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_672 : span (checkE 6) 8 672 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_680 : span (checkE 6) 8 680 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_688 : span (checkE 6) 8 688 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_696 : span (checkE 6) 8 696 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_704 : span (checkE 6) 8 704 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_712 : span (checkE 6) 8 712 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_720 : span (checkE 6) 8 720 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_728 : span (checkE 6) 8 728 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_736 : span (checkE 6) 8 736 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_744 : span (checkE 6) 8 744 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_752 : span (checkE 6) 8 752 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_760 : span (checkE 6) 8 760 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_768 : span (checkE 6) 8 768 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_776 : span (checkE 6) 8 776 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_784 : span (checkE 6) 8 784 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_792 : span (checkE 6) 8 792 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_800 : span (checkE 6) 8 800 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_808 : span (checkE 6) 8 808 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_816 : span (checkE 6) 8 816 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_824 : span (checkE 6) 8 824 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_832 : span (checkE 6) 8 832 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_840 : span (checkE 6) 8 840 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_848 : span (checkE 6) 8 848 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_856 : span (checkE 6) 8 856 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_864 : span (checkE 6) 8 864 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_872 : span (checkE 6) 8 872 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_880 : span (checkE 6) 8 880 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_888 : span (checkE 6) 8 888 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_896 : span (checkE 6) 8 896 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_904 : span (checkE 6) 8 904 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_912 : span (checkE 6) 8 912 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_920 : span (checkE 6) 8 920 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_928 : span (checkE 6) 8 928 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_936 : span (checkE 6) 8 936 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_944 : span (checkE 6) 8 944 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_952 : span (checkE 6) 8 952 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_960 : span (checkE 6) 8 960 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_968 : span (checkE 6) 8 968 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_976 : span (checkE 6) 8 976 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_984 : span (checkE 6) 8 984 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_992 : span (checkE 6) 8 992 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1000 : span (checkE 6) 8 1000 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1008 : span (checkE 6) 8 1008 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1016 : span (checkE 6) 8 1016 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1024 : span (checkE 6) 8 1024 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1032 : span (checkE 6) 8 1032 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1040 : span (checkE 6) 8 1040 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1048 : span (checkE 6) 8 1048 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1056 : span (checkE 6) 8 1056 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1064 : span (checkE 6) 8 1064 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1072 : span (checkE 6) 8 1072 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1080 : span (checkE 6) 8 1080 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1088 : span (checkE 6) 8 1088 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1096 : span (checkE 6) 8 1096 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1104 : span (checkE 6) 8 1104 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1112 : span (checkE 6) 8 1112 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1120 : span (checkE 6) 8 1120 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1128 : span (checkE 6) 8 1128 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1136 : span (checkE 6) 8 1136 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1144 : span (checkE 6) 8 1144 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1152 : span (checkE 6) 8 1152 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1160 : span (checkE 6) 8 1160 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1168 : span (checkE 6) 8 1168 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1176 : span (checkE 6) 8 1176 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1184 : span (checkE 6) 8 1184 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1192 : span (checkE 6) 8 1192 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1200 : span (checkE 6) 8 1200 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1208 : span (checkE 6) 8 1208 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1216 : span (checkE 6) 8 1216 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1224 : span (checkE 6) 8 1224 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1232 : span (checkE 6) 8 1232 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1240 : span (checkE 6) 8 1240 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1248 : span (checkE 6) 8 1248 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1256 : span (checkE 6) 8 1256 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1264 : span (checkE 6) 8 1264 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1272 : span (checkE 6) 8 1272 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1280 : span (checkE 6) 8 1280 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1288 : span (checkE 6) 8 1288 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1296 : span (checkE 6) 8 1296 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1304 : span (checkE 6) 8 1304 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1312 : span (checkE 6) 8 1312 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1320 : span (checkE 6) 8 1320 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1328 : span (checkE 6) 8 1328 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1336 : span (checkE 6) 8 1336 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1344 : span (checkE 6) 8 1344 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1352 : span (checkE 6) 8 1352 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1360 : span (checkE 6) 8 1360 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1368 : span (checkE 6) 8 1368 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1376 : span (checkE 6) 8 1376 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1384 : span (checkE 6) 8 1384 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1392 : span (checkE 6) 8 1392 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1400 : span (checkE 6) 8 1400 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1408 : span (checkE 6) 8 1408 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1416 : span (checkE 6) 8 1416 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1424 : span (checkE 6) 8 1424 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1432 : span (checkE 6) 8 1432 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1440 : span (checkE 6) 8 1440 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1448 : span (checkE 6) 8 1448 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1456 : span (checkE 6) 8 1456 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1464 : span (checkE 6) 8 1464 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1472 : span (checkE 6) 8 1472 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1480 : span (checkE 6) 8 1480 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1488 : span (checkE 6) 8 1488 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c6_1496 : span (checkE 6) 4 1496 = true := by decide +kernel
theorem cs6 : span (checkE 6) 1500 0 = true := (@span_join (checkE 6) 752 0 748 (@span_join (checkE 6) 376 0 376 (@span_join (checkE 6) 184 0 192 (@span_join (checkE 6) 88 0 96 (@span_join (checkE 6) 40 0 48 (@span_join (checkE 6) 16 0 24 (@span_join (checkE 6) 8 0 8 c6_0 c6_8) (@span_join (checkE 6) 8 16 16 c6_16 (@span_join (checkE 6) 8 24 8 c6_24 c6_32))) (@span_join (checkE 6) 24 40 24 (@span_join (checkE 6) 8 40 16 c6_40 (@span_join (checkE 6) 8 48 8 c6_48 c6_56)) (@span_join (checkE 6) 8 64 16 c6_64 (@span_join (checkE 6) 8 72 8 c6_72 c6_80)))) (@span_join (checkE 6) 48 88 48 (@span_join (checkE 6) 24 88 24 (@span_join (checkE 6) 8 88 16 c6_88 (@span_join (checkE 6) 8 96 8 c6_96 c6_104)) (@span_join (checkE 6) 8 112 16 c6_112 (@span_join (checkE 6) 8 120 8 c6_120 c6_128))) (@span_join (checkE 6) 24 136 24 (@span_join (checkE 6) 8 136 16 c6_136 (@span_join (checkE 6) 8 144 8 c6_144 c6_152)) (@span_join (checkE 6) 8 160 16 c6_160 (@span_join (checkE 6) 8 168 8 c6_168 c6_176))))) (@span_join (checkE 6) 96 184 96 (@span_join (checkE 6) 48 184 48 (@span_join (checkE 6) 24 184 24 (@span_join (checkE 6) 8 184 16 c6_184 (@span_join (checkE 6) 8 192 8 c6_192 c6_200)) (@span_join (checkE 6) 8 208 16 c6_208 (@span_join (checkE 6) 8 216 8 c6_216 c6_224))) (@span_join (checkE 6) 24 232 24 (@span_join (checkE 6) 8 232 16 c6_232 (@span_join (checkE 6) 8 240 8 c6_240 c6_248)) (@span_join (checkE 6) 8 256 16 c6_256 (@span_join (checkE 6) 8 264 8 c6_264 c6_272)))) (@span_join (checkE 6) 48 280 48 (@span_join (checkE 6) 24 280 24 (@span_join (checkE 6) 8 280 16 c6_280 (@span_join (checkE 6) 8 288 8 c6_288 c6_296)) (@span_join (checkE 6) 8 304 16 c6_304 (@span_join (checkE 6) 8 312 8 c6_312 c6_320))) (@span_join (checkE 6) 24 328 24 (@span_join (checkE 6) 8 328 16 c6_328 (@span_join (checkE 6) 8 336 8 c6_336 c6_344)) (@span_join (checkE 6) 8 352 16 c6_352 (@span_join (checkE 6) 8 360 8 c6_360 c6_368)))))) (@span_join (checkE 6) 184 376 192 (@span_join (checkE 6) 88 376 96 (@span_join (checkE 6) 40 376 48 (@span_join (checkE 6) 16 376 24 (@span_join (checkE 6) 8 376 8 c6_376 c6_384) (@span_join (checkE 6) 8 392 16 c6_392 (@span_join (checkE 6) 8 400 8 c6_400 c6_408))) (@span_join (checkE 6) 24 416 24 (@span_join (checkE 6) 8 416 16 c6_416 (@span_join (checkE 6) 8 424 8 c6_424 c6_432)) (@span_join (checkE 6) 8 440 16 c6_440 (@span_join (checkE 6) 8 448 8 c6_448 c6_456)))) (@span_join (checkE 6) 48 464 48 (@span_join (checkE 6) 24 464 24 (@span_join (checkE 6) 8 464 16 c6_464 (@span_join (checkE 6) 8 472 8 c6_472 c6_480)) (@span_join (checkE 6) 8 488 16 c6_488 (@span_join (checkE 6) 8 496 8 c6_496 c6_504))) (@span_join (checkE 6) 24 512 24 (@span_join (checkE 6) 8 512 16 c6_512 (@span_join (checkE 6) 8 520 8 c6_520 c6_528)) (@span_join (checkE 6) 8 536 16 c6_536 (@span_join (checkE 6) 8 544 8 c6_544 c6_552))))) (@span_join (checkE 6) 96 560 96 (@span_join (checkE 6) 48 560 48 (@span_join (checkE 6) 24 560 24 (@span_join (checkE 6) 8 560 16 c6_560 (@span_join (checkE 6) 8 568 8 c6_568 c6_576)) (@span_join (checkE 6) 8 584 16 c6_584 (@span_join (checkE 6) 8 592 8 c6_592 c6_600))) (@span_join (checkE 6) 24 608 24 (@span_join (checkE 6) 8 608 16 c6_608 (@span_join (checkE 6) 8 616 8 c6_616 c6_624)) (@span_join (checkE 6) 8 632 16 c6_632 (@span_join (checkE 6) 8 640 8 c6_640 c6_648)))) (@span_join (checkE 6) 48 656 48 (@span_join (checkE 6) 24 656 24 (@span_join (checkE 6) 8 656 16 c6_656 (@span_join (checkE 6) 8 664 8 c6_664 c6_672)) (@span_join (checkE 6) 8 680 16 c6_680 (@span_join (checkE 6) 8 688 8 c6_688 c6_696))) (@span_join (checkE 6) 24 704 24 (@span_join (checkE 6) 8 704 16 c6_704 (@span_join (checkE 6) 8 712 8 c6_712 c6_720)) (@span_join (checkE 6) 8 728 16 c6_728 (@span_join (checkE 6) 8 736 8 c6_736 c6_744))))))) (@span_join (checkE 6) 376 752 372 (@span_join (checkE 6) 184 752 192 (@span_join (checkE 6) 88 752 96 (@span_join (checkE 6) 40 752 48 (@span_join (checkE 6) 16 752 24 (@span_join (checkE 6) 8 752 8 c6_752 c6_760) (@span_join (checkE 6) 8 768 16 c6_768 (@span_join (checkE 6) 8 776 8 c6_776 c6_784))) (@span_join (checkE 6) 24 792 24 (@span_join (checkE 6) 8 792 16 c6_792 (@span_join (checkE 6) 8 800 8 c6_800 c6_808)) (@span_join (checkE 6) 8 816 16 c6_816 (@span_join (checkE 6) 8 824 8 c6_824 c6_832)))) (@span_join (checkE 6) 48 840 48 (@span_join (checkE 6) 24 840 24 (@span_join (checkE 6) 8 840 16 c6_840 (@span_join (checkE 6) 8 848 8 c6_848 c6_856)) (@span_join (checkE 6) 8 864 16 c6_864 (@span_join (checkE 6) 8 872 8 c6_872 c6_880))) (@span_join (checkE 6) 24 888 24 (@span_join (checkE 6) 8 888 16 c6_888 (@span_join (checkE 6) 8 896 8 c6_896 c6_904)) (@span_join (checkE 6) 8 912 16 c6_912 (@span_join (checkE 6) 8 920 8 c6_920 c6_928))))) (@span_join (checkE 6) 96 936 96 (@span_join (checkE 6) 48 936 48 (@span_join (checkE 6) 24 936 24 (@span_join (checkE 6) 8 936 16 c6_936 (@span_join (checkE 6) 8 944 8 c6_944 c6_952)) (@span_join (checkE 6) 8 960 16 c6_960 (@span_join (checkE 6) 8 968 8 c6_968 c6_976))) (@span_join (checkE 6) 24 984 24 (@span_join (checkE 6) 8 984 16 c6_984 (@span_join (checkE 6) 8 992 8 c6_992 c6_1000)) (@span_join (checkE 6) 8 1008 16 c6_1008 (@span_join (checkE 6) 8 1016 8 c6_1016 c6_1024)))) (@span_join (checkE 6) 48 1032 48 (@span_join (checkE 6) 24 1032 24 (@span_join (checkE 6) 8 1032 16 c6_1032 (@span_join (checkE 6) 8 1040 8 c6_1040 c6_1048)) (@span_join (checkE 6) 8 1056 16 c6_1056 (@span_join (checkE 6) 8 1064 8 c6_1064 c6_1072))) (@span_join (checkE 6) 24 1080 24 (@span_join (checkE 6) 8 1080 16 c6_1080 (@span_join (checkE 6) 8 1088 8 c6_1088 c6_1096)) (@span_join (checkE 6) 8 1104 16 c6_1104 (@span_join (checkE 6) 8 1112 8 c6_1112 c6_1120)))))) (@span_join (checkE 6) 184 1128 188 (@span_join (checkE 6) 88 1128 96 (@span_join (checkE 6) 40 1128 48 (@span_join (checkE 6) 16 1128 24 (@span_join (checkE 6) 8 1128 8 c6_1128 c6_1136) (@span_join (checkE 6) 8 1144 16 c6_1144 (@span_join (checkE 6) 8 1152 8 c6_1152 c6_1160))) (@span_join (checkE 6) 24 1168 24 (@span_join (checkE 6) 8 1168 16 c6_1168 (@span_join (checkE 6) 8 1176 8 c6_1176 c6_1184)) (@span_join (checkE 6) 8 1192 16 c6_1192 (@span_join (checkE 6) 8 1200 8 c6_1200 c6_1208)))) (@span_join (checkE 6) 48 1216 48 (@span_join (checkE 6) 24 1216 24 (@span_join (checkE 6) 8 1216 16 c6_1216 (@span_join (checkE 6) 8 1224 8 c6_1224 c6_1232)) (@span_join (checkE 6) 8 1240 16 c6_1240 (@span_join (checkE 6) 8 1248 8 c6_1248 c6_1256))) (@span_join (checkE 6) 24 1264 24 (@span_join (checkE 6) 8 1264 16 c6_1264 (@span_join (checkE 6) 8 1272 8 c6_1272 c6_1280)) (@span_join (checkE 6) 8 1288 16 c6_1288 (@span_join (checkE 6) 8 1296 8 c6_1296 c6_1304))))) (@span_join (checkE 6) 96 1312 92 (@span_join (checkE 6) 48 1312 48 (@span_join (checkE 6) 24 1312 24 (@span_join (checkE 6) 8 1312 16 c6_1312 (@span_join (checkE 6) 8 1320 8 c6_1320 c6_1328)) (@span_join (checkE 6) 8 1336 16 c6_1336 (@span_join (checkE 6) 8 1344 8 c6_1344 c6_1352))) (@span_join (checkE 6) 24 1360 24 (@span_join (checkE 6) 8 1360 16 c6_1360 (@span_join (checkE 6) 8 1368 8 c6_1368 c6_1376)) (@span_join (checkE 6) 8 1384 16 c6_1384 (@span_join (checkE 6) 8 1392 8 c6_1392 c6_1400)))) (@span_join (checkE 6) 48 1408 44 (@span_join (checkE 6) 24 1408 24 (@span_join (checkE 6) 8 1408 16 c6_1408 (@span_join (checkE 6) 8 1416 8 c6_1416 c6_1424)) (@span_join (checkE 6) 8 1432 16 c6_1432 (@span_join (checkE 6) 8 1440 8 c6_1440 c6_1448))) (@span_join (checkE 6) 24 1456 20 (@span_join (checkE 6) 8 1456 16 c6_1456 (@span_join (checkE 6) 8 1464 8 c6_1464 c6_1472)) (@span_join (checkE 6) 8 1480 12 c6_1480 (@span_join (checkE 6) 8 1488 4 c6_1488 c6_1496))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_0 : span (checkE 7) 8 0 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_8 : span (checkE 7) 8 8 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_16 : span (checkE 7) 8 16 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_24 : span (checkE 7) 8 24 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_32 : span (checkE 7) 8 32 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_40 : span (checkE 7) 8 40 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_48 : span (checkE 7) 8 48 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_56 : span (checkE 7) 8 56 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_64 : span (checkE 7) 8 64 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_72 : span (checkE 7) 8 72 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_80 : span (checkE 7) 8 80 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_88 : span (checkE 7) 8 88 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_96 : span (checkE 7) 8 96 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_104 : span (checkE 7) 8 104 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_112 : span (checkE 7) 8 112 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_120 : span (checkE 7) 8 120 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_128 : span (checkE 7) 8 128 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_136 : span (checkE 7) 8 136 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_144 : span (checkE 7) 8 144 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_152 : span (checkE 7) 8 152 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_160 : span (checkE 7) 8 160 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_168 : span (checkE 7) 8 168 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_176 : span (checkE 7) 8 176 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_184 : span (checkE 7) 8 184 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_192 : span (checkE 7) 8 192 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_200 : span (checkE 7) 8 200 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_208 : span (checkE 7) 8 208 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_216 : span (checkE 7) 8 216 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_224 : span (checkE 7) 8 224 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_232 : span (checkE 7) 8 232 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_240 : span (checkE 7) 8 240 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_248 : span (checkE 7) 8 248 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_256 : span (checkE 7) 8 256 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_264 : span (checkE 7) 8 264 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_272 : span (checkE 7) 8 272 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_280 : span (checkE 7) 8 280 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_288 : span (checkE 7) 8 288 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_296 : span (checkE 7) 8 296 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_304 : span (checkE 7) 8 304 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_312 : span (checkE 7) 8 312 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_320 : span (checkE 7) 8 320 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_328 : span (checkE 7) 8 328 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_336 : span (checkE 7) 8 336 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_344 : span (checkE 7) 8 344 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_352 : span (checkE 7) 8 352 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_360 : span (checkE 7) 8 360 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_368 : span (checkE 7) 8 368 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_376 : span (checkE 7) 8 376 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_384 : span (checkE 7) 8 384 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_392 : span (checkE 7) 8 392 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_400 : span (checkE 7) 8 400 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_408 : span (checkE 7) 8 408 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_416 : span (checkE 7) 8 416 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_424 : span (checkE 7) 8 424 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_432 : span (checkE 7) 8 432 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_440 : span (checkE 7) 8 440 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_448 : span (checkE 7) 8 448 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_456 : span (checkE 7) 8 456 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_464 : span (checkE 7) 8 464 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_472 : span (checkE 7) 8 472 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_480 : span (checkE 7) 8 480 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_488 : span (checkE 7) 8 488 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_496 : span (checkE 7) 8 496 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_504 : span (checkE 7) 8 504 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_512 : span (checkE 7) 8 512 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_520 : span (checkE 7) 8 520 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_528 : span (checkE 7) 8 528 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_536 : span (checkE 7) 8 536 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_544 : span (checkE 7) 8 544 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_552 : span (checkE 7) 8 552 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_560 : span (checkE 7) 8 560 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_568 : span (checkE 7) 8 568 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_576 : span (checkE 7) 8 576 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_584 : span (checkE 7) 8 584 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_592 : span (checkE 7) 8 592 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_600 : span (checkE 7) 8 600 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_608 : span (checkE 7) 8 608 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_616 : span (checkE 7) 8 616 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_624 : span (checkE 7) 8 624 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_632 : span (checkE 7) 8 632 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_640 : span (checkE 7) 8 640 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_648 : span (checkE 7) 8 648 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_656 : span (checkE 7) 8 656 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_664 : span (checkE 7) 8 664 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_672 : span (checkE 7) 8 672 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_680 : span (checkE 7) 8 680 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_688 : span (checkE 7) 8 688 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_696 : span (checkE 7) 8 696 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_704 : span (checkE 7) 8 704 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_712 : span (checkE 7) 8 712 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_720 : span (checkE 7) 8 720 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_728 : span (checkE 7) 8 728 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_736 : span (checkE 7) 8 736 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_744 : span (checkE 7) 8 744 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_752 : span (checkE 7) 8 752 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_760 : span (checkE 7) 8 760 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_768 : span (checkE 7) 8 768 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_776 : span (checkE 7) 8 776 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_784 : span (checkE 7) 8 784 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_792 : span (checkE 7) 8 792 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_800 : span (checkE 7) 8 800 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_808 : span (checkE 7) 8 808 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_816 : span (checkE 7) 8 816 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_824 : span (checkE 7) 8 824 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_832 : span (checkE 7) 8 832 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_840 : span (checkE 7) 8 840 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_848 : span (checkE 7) 8 848 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_856 : span (checkE 7) 8 856 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_864 : span (checkE 7) 8 864 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_872 : span (checkE 7) 8 872 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_880 : span (checkE 7) 8 880 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_888 : span (checkE 7) 8 888 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_896 : span (checkE 7) 8 896 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_904 : span (checkE 7) 8 904 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_912 : span (checkE 7) 8 912 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_920 : span (checkE 7) 8 920 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_928 : span (checkE 7) 8 928 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_936 : span (checkE 7) 8 936 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_944 : span (checkE 7) 8 944 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_952 : span (checkE 7) 8 952 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_960 : span (checkE 7) 8 960 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_968 : span (checkE 7) 8 968 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_976 : span (checkE 7) 8 976 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_984 : span (checkE 7) 8 984 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_992 : span (checkE 7) 8 992 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1000 : span (checkE 7) 8 1000 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1008 : span (checkE 7) 8 1008 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1016 : span (checkE 7) 8 1016 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1024 : span (checkE 7) 8 1024 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1032 : span (checkE 7) 8 1032 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1040 : span (checkE 7) 8 1040 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1048 : span (checkE 7) 8 1048 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1056 : span (checkE 7) 8 1056 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1064 : span (checkE 7) 8 1064 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1072 : span (checkE 7) 8 1072 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1080 : span (checkE 7) 8 1080 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1088 : span (checkE 7) 8 1088 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1096 : span (checkE 7) 8 1096 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1104 : span (checkE 7) 8 1104 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1112 : span (checkE 7) 8 1112 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1120 : span (checkE 7) 8 1120 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1128 : span (checkE 7) 8 1128 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1136 : span (checkE 7) 8 1136 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1144 : span (checkE 7) 8 1144 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1152 : span (checkE 7) 8 1152 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1160 : span (checkE 7) 8 1160 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1168 : span (checkE 7) 8 1168 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1176 : span (checkE 7) 8 1176 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1184 : span (checkE 7) 8 1184 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c7_1192 : span (checkE 7) 7 1192 = true := by decide +kernel
theorem cs7 : span (checkE 7) 1199 0 = true := (@span_join (checkE 7) 600 0 599 (@span_join (checkE 7) 296 0 304 (@span_join (checkE 7) 144 0 152 (@span_join (checkE 7) 72 0 72 (@span_join (checkE 7) 32 0 40 (@span_join (checkE 7) 16 0 16 (@span_join (checkE 7) 8 0 8 c7_0 c7_8) (@span_join (checkE 7) 8 16 8 c7_16 c7_24)) (@span_join (checkE 7) 16 32 24 (@span_join (checkE 7) 8 32 8 c7_32 c7_40) (@span_join (checkE 7) 8 48 16 c7_48 (@span_join (checkE 7) 8 56 8 c7_56 c7_64)))) (@span_join (checkE 7) 32 72 40 (@span_join (checkE 7) 16 72 16 (@span_join (checkE 7) 8 72 8 c7_72 c7_80) (@span_join (checkE 7) 8 88 8 c7_88 c7_96)) (@span_join (checkE 7) 16 104 24 (@span_join (checkE 7) 8 104 8 c7_104 c7_112) (@span_join (checkE 7) 8 120 16 c7_120 (@span_join (checkE 7) 8 128 8 c7_128 c7_136))))) (@span_join (checkE 7) 72 144 80 (@span_join (checkE 7) 32 144 40 (@span_join (checkE 7) 16 144 16 (@span_join (checkE 7) 8 144 8 c7_144 c7_152) (@span_join (checkE 7) 8 160 8 c7_160 c7_168)) (@span_join (checkE 7) 16 176 24 (@span_join (checkE 7) 8 176 8 c7_176 c7_184) (@span_join (checkE 7) 8 192 16 c7_192 (@span_join (checkE 7) 8 200 8 c7_200 c7_208)))) (@span_join (checkE 7) 40 216 40 (@span_join (checkE 7) 16 216 24 (@span_join (checkE 7) 8 216 8 c7_216 c7_224) (@span_join (checkE 7) 8 232 16 c7_232 (@span_join (checkE 7) 8 240 8 c7_240 c7_248))) (@span_join (checkE 7) 16 256 24 (@span_join (checkE 7) 8 256 8 c7_256 c7_264) (@span_join (checkE 7) 8 272 16 c7_272 (@span_join (checkE 7) 8 280 8 c7_280 c7_288)))))) (@span_join (checkE 7) 152 296 152 (@span_join (checkE 7) 72 296 80 (@span_join (checkE 7) 32 296 40 (@span_join (checkE 7) 16 296 16 (@span_join (checkE 7) 8 296 8 c7_296 c7_304) (@span_join (checkE 7) 8 312 8 c7_312 c7_320)) (@span_join (checkE 7) 16 328 24 (@span_join (checkE 7) 8 328 8 c7_328 c7_336) (@span_join (checkE 7) 8 344 16 c7_344 (@span_join (checkE 7) 8 352 8 c7_352 c7_360)))) (@span_join (checkE 7) 40 368 40 (@span_join (checkE 7) 16 368 24 (@span_join (checkE 7) 8 368 8 c7_368 c7_376) (@span_join (checkE 7) 8 384 16 c7_384 (@span_join (checkE 7) 8 392 8 c7_392 c7_400))) (@span_join (checkE 7) 16 408 24 (@span_join (checkE 7) 8 408 8 c7_408 c7_416) (@span_join (checkE 7) 8 424 16 c7_424 (@span_join (checkE 7) 8 432 8 c7_432 c7_440))))) (@span_join (checkE 7) 72 448 80 (@span_join (checkE 7) 32 448 40 (@span_join (checkE 7) 16 448 16 (@span_join (checkE 7) 8 448 8 c7_448 c7_456) (@span_join (checkE 7) 8 464 8 c7_464 c7_472)) (@span_join (checkE 7) 16 480 24 (@span_join (checkE 7) 8 480 8 c7_480 c7_488) (@span_join (checkE 7) 8 496 16 c7_496 (@span_join (checkE 7) 8 504 8 c7_504 c7_512)))) (@span_join (checkE 7) 40 520 40 (@span_join (checkE 7) 16 520 24 (@span_join (checkE 7) 8 520 8 c7_520 c7_528) (@span_join (checkE 7) 8 536 16 c7_536 (@span_join (checkE 7) 8 544 8 c7_544 c7_552))) (@span_join (checkE 7) 16 560 24 (@span_join (checkE 7) 8 560 8 c7_560 c7_568) (@span_join (checkE 7) 8 576 16 c7_576 (@span_join (checkE 7) 8 584 8 c7_584 c7_592))))))) (@span_join (checkE 7) 296 600 303 (@span_join (checkE 7) 144 600 152 (@span_join (checkE 7) 72 600 72 (@span_join (checkE 7) 32 600 40 (@span_join (checkE 7) 16 600 16 (@span_join (checkE 7) 8 600 8 c7_600 c7_608) (@span_join (checkE 7) 8 616 8 c7_616 c7_624)) (@span_join (checkE 7) 16 632 24 (@span_join (checkE 7) 8 632 8 c7_632 c7_640) (@span_join (checkE 7) 8 648 16 c7_648 (@span_join (checkE 7) 8 656 8 c7_656 c7_664)))) (@span_join (checkE 7) 32 672 40 (@span_join (checkE 7) 16 672 16 (@span_join (checkE 7) 8 672 8 c7_672 c7_680) (@span_join (checkE 7) 8 688 8 c7_688 c7_696)) (@span_join (checkE 7) 16 704 24 (@span_join (checkE 7) 8 704 8 c7_704 c7_712) (@span_join (checkE 7) 8 720 16 c7_720 (@span_join (checkE 7) 8 728 8 c7_728 c7_736))))) (@span_join (checkE 7) 72 744 80 (@span_join (checkE 7) 32 744 40 (@span_join (checkE 7) 16 744 16 (@span_join (checkE 7) 8 744 8 c7_744 c7_752) (@span_join (checkE 7) 8 760 8 c7_760 c7_768)) (@span_join (checkE 7) 16 776 24 (@span_join (checkE 7) 8 776 8 c7_776 c7_784) (@span_join (checkE 7) 8 792 16 c7_792 (@span_join (checkE 7) 8 800 8 c7_800 c7_808)))) (@span_join (checkE 7) 40 816 40 (@span_join (checkE 7) 16 816 24 (@span_join (checkE 7) 8 816 8 c7_816 c7_824) (@span_join (checkE 7) 8 832 16 c7_832 (@span_join (checkE 7) 8 840 8 c7_840 c7_848))) (@span_join (checkE 7) 16 856 24 (@span_join (checkE 7) 8 856 8 c7_856 c7_864) (@span_join (checkE 7) 8 872 16 c7_872 (@span_join (checkE 7) 8 880 8 c7_880 c7_888)))))) (@span_join (checkE 7) 152 896 151 (@span_join (checkE 7) 72 896 80 (@span_join (checkE 7) 32 896 40 (@span_join (checkE 7) 16 896 16 (@span_join (checkE 7) 8 896 8 c7_896 c7_904) (@span_join (checkE 7) 8 912 8 c7_912 c7_920)) (@span_join (checkE 7) 16 928 24 (@span_join (checkE 7) 8 928 8 c7_928 c7_936) (@span_join (checkE 7) 8 944 16 c7_944 (@span_join (checkE 7) 8 952 8 c7_952 c7_960)))) (@span_join (checkE 7) 40 968 40 (@span_join (checkE 7) 16 968 24 (@span_join (checkE 7) 8 968 8 c7_968 c7_976) (@span_join (checkE 7) 8 984 16 c7_984 (@span_join (checkE 7) 8 992 8 c7_992 c7_1000))) (@span_join (checkE 7) 16 1008 24 (@span_join (checkE 7) 8 1008 8 c7_1008 c7_1016) (@span_join (checkE 7) 8 1024 16 c7_1024 (@span_join (checkE 7) 8 1032 8 c7_1032 c7_1040))))) (@span_join (checkE 7) 72 1048 79 (@span_join (checkE 7) 32 1048 40 (@span_join (checkE 7) 16 1048 16 (@span_join (checkE 7) 8 1048 8 c7_1048 c7_1056) (@span_join (checkE 7) 8 1064 8 c7_1064 c7_1072)) (@span_join (checkE 7) 16 1080 24 (@span_join (checkE 7) 8 1080 8 c7_1080 c7_1088) (@span_join (checkE 7) 8 1096 16 c7_1096 (@span_join (checkE 7) 8 1104 8 c7_1104 c7_1112)))) (@span_join (checkE 7) 40 1120 39 (@span_join (checkE 7) 16 1120 24 (@span_join (checkE 7) 8 1120 8 c7_1120 c7_1128) (@span_join (checkE 7) 8 1136 16 c7_1136 (@span_join (checkE 7) 8 1144 8 c7_1144 c7_1152))) (@span_join (checkE 7) 16 1160 23 (@span_join (checkE 7) 8 1160 8 c7_1160 c7_1168) (@span_join (checkE 7) 8 1176 15 c7_1176 (@span_join (checkE 7) 8 1184 7 c7_1184 c7_1192))))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_0 : span (checkE 8) 8 0 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_8 : span (checkE 8) 8 8 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_16 : span (checkE 8) 8 16 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_24 : span (checkE 8) 8 24 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_32 : span (checkE 8) 8 32 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_40 : span (checkE 8) 8 40 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_48 : span (checkE 8) 8 48 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_56 : span (checkE 8) 8 56 = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c8_64 : span (checkE 8) 7 64 = true := by decide +kernel
theorem cs8 : span (checkE 8) 71 0 = true := (@span_join (checkE 8) 32 0 39 (@span_join (checkE 8) 16 0 16 (@span_join (checkE 8) 8 0 8 c8_0 c8_8) (@span_join (checkE 8) 8 16 8 c8_16 c8_24)) (@span_join (checkE 8) 16 32 23 (@span_join (checkE 8) 8 32 8 c8_32 c8_40) (@span_join (checkE 8) 8 48 15 c8_48 (@span_join (checkE 8) 8 56 7 c8_56 c8_64))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem c9_0 : span (checkE 9) 1 0 = true := by decide +kernel
theorem cs9 : span (checkE 9) 1 0 = true := c9_0

theorem checked : ∀ s ≤ 9, ∀ i < nsE s, checkE s i = true := by
  intro s hs i hi
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := by omega
  · simp [nsE] at hi
  · simp [nsE] at hi
  · exact span_ok cs2 i (by omega) (by simpa [nsE] using hi)
  · exact span_ok cs3 i (by omega) (by simpa [nsE] using hi)
  · exact span_ok cs4 i (by omega) (by simpa [nsE] using hi)
  · exact span_ok cs5 i (by omega) (by simpa [nsE] using hi)
  · exact span_ok cs6 i (by omega) (by simpa [nsE] using hi)
  · exact span_ok cs7 i (by omega) (by simpa [nsE] using hi)
  · exact span_ok cs8 i (by omega) (by simpa [nsE] using hi)
  · exact span_ok cs9 i (by omega) (by simpa [nsE] using hi)

private theorem lower : ∀ t : ℕ, HasCircuitSize 7 f t → 10 ≤ t := by
  intro t ht
  by_contra hlt
  obtain ⟨s, hs, ws, hsub, hrun⟩ :=
    exists_run f ⟨fun _ => false, fun _ => true, by decide⟩ t ht
  have hr : NatRun (mask 76) (encL f rows) s (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn 7 => encL a rows)
      (fun a => by rw [mask_rows]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [enc_goal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist inputs := by
    rw [← enc_inputs]
    exact hsub.map _
  have hfull : (ws.map fun a => encL a rows) = inputs := by
    by_contra hn
    exact proper_fail _ (List.mem_sublists.2 hsub') hn (required hr)
  rw [hfull] at hr
  have hp : NatRun (mask 76) (goal 76) 9 inputs := extend_run hr (by omega)
  have h := Run.perm rootPerm hp
  exact barrier_all (cap := 9) checked 9 (by decide) 0 (by decide) h

end PEqualNP.Outside.V_meta_107865__k10

theorem PEqualNP.Outside.V_meta_107865__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884970476247818029617570119680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
      ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884970476247818029617570119680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  exact ⟨PEqualNP.Outside.V_meta_107865__k10.upper, PEqualNP.Outside.V_meta_107865__k10.lower⟩
