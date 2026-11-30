import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_94452__k9_aux

namespace Donor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

lemma length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

lemma getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

lemma getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def depGate {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

lemma mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

lemma mem_depGate {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ depGate L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def depsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [depGate L g]) L

lemma depsFrom_append {n : ℕ} (gs gs' : List Gate) (L : List (Finset (Fin n))) :
    depsFrom (gs ++ gs') L = depsFrom gs' (depsFrom gs L) := by
  simp [depsFrom, List.foldl_append]

lemma length_depsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (depsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; simp [depsFrom]
  | cons g gs ih =>
    intro L
    have : depsFrom (g :: gs) L = depsFrom gs (L ++ [depGate L g]) := rfl
    rw [this, ih]; simp; omega

def initDeps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

lemma agree_step {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (depsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [depGate L g])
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
      exact h3 a (fun i hi => hj i ((mem_depGate L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

lemma agree_init {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (initDeps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [initDeps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [initDeps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

lemma normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

lemma normGate_ok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]

lemma wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w =
        wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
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

def simpGate (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

lemma simpGate_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simpGate op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simpGate] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpAnd, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpOr, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp_all [simpNot, Ok]
    subst g; simp
  · simp at hg
  · simp at hg

lemma simpGate_const_none (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simpGate op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simpGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simpGate, simpNot]

def isOr : GateOp → Bool
  | GateOp.or => true
  | _ => false

lemma simpGate_kill_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : Sum.inl (isOr op) ∈ ins) :
    (simpGate op m ins).1 = none ∧ ∃ c, (simpGate op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [isOr, simpGate, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [isOr, simpGate, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [isOr, simpGate, simpNot]

lemma simpGate_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simpGate op w.length ins).1.toList.length) (simpGate op w.length ins).2 ∧
    statVal (wiresFrom (simpGate op w.length ins).1.toList w) (simpGate op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simpGate, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simpGate, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simpGate, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simpGate, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpGate, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simpGate, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simpGate g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simpGate g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

lemma elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

lemma elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

lemma elim_len1 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma elim_getD_lt (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

lemma opt_toList_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

lemma elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simpGate_ok _ _ _ g' (by simpa using h1)

lemma elim_len_le (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := opt_toList_le (simpGate g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

lemma elim_drops_one (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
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
      have hnone : (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simpGate_const_none
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len_le n gs (elimStep n acc g)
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
        have := opt_toList_le (simpGate g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

lemma statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

lemma statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

lemma elim_inv (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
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
    have hs := simpGate_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simpGate g.op (n + acc.2.length) ins with hr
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

def initStat (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

lemma inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStat n b, []) := by
  refine ⟨by simp [initStat], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStat]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStat]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

lemma ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

lemma deps_avoid_set (n : ℕ) (S : Finset ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ S, a ∉ g.inputs) → (∀ j : ℕ, j ∉ S → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ∉ S → Fin.last n ∉ (depsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [depGate L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_depGate L g _).1 hmem
      exact h a (fun haS => hno g List.mem_cons_self a haS ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

lemma initDeps_getD (m j : ℕ) (h : j < m) : (initDeps m).getD j ∅ = {⟨j, h⟩} := by
  simp [initDeps, h]

lemma initDeps_last (n : ℕ) : ∀ j : ℕ, j ≠ n → Fin.last n ∉ (initDeps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (initDeps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := initDeps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [initDeps]; omega)]; simp

lemma split_first_mem {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α, (∃ x ∈ l, P x) → ∃ pre x post, l = pre ++ x :: post ∧ (∀ y ∈ pre, ¬ P y) ∧ P x
  | [], h => by obtain ⟨_, hx, _⟩ := h; simp at hx
  | a :: l, h => by
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, fun _ hy => by simp at hy, ha⟩
    · have h' : ∃ x ∈ l, P x := by
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hpx ha
        · exact ⟨x, hx, hpx⟩
      obtain ⟨pre, x, post, heq, hpre, hpx⟩ := split_first_mem P l h'
      exact ⟨a :: pre, x, post, by simp [heq], fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha
        · exact hpre y hy, hpx⟩

lemma elim1_last (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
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
    exact normGate_ok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStat n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact elim_inv n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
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
      · have := elim_drops_one n n gs (initStat n b, []) hnok (by simp [initStat])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD_lt n n _ gs _ (by simp [initStat])] at hst
          have hb : (initStat n b).getD n (Sum.inl false) = Sum.inl b := getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStat n b, ([] : List Gate))).1 = initStat n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := deps_avoid_set n {n} gs (initDeps (n + 1))
          (fun g hg a ha => by rw [Finset.mem_singleton.1 ha]; exact hread g hg)
          (fun j hj => initDeps_last n j (by simpa using hj)) C.output (by simpa using hout)
        have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_init _ _)).2.2 C.output (by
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

lemma elim2_last (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc0 : ∃ y y' : Fin n → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false))
    (hnc1 : ∃ y y' : Fin n → Bool, f (Fin.snoc y true) ≠ f (Fin.snoc y' true))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ b : Bool, ∃ s' : ℕ, s' + 2 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_ok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hread : ∃ g ∈ gs, n ∈ g.inputs := by
    by_contra hno
    push Not at hno
    by_cases hout : C.output = n
    · obtain ⟨y, y', hne⟩ := hnc0
      apply hne
      rw [← hevg, ← hevg, hout, ofFn_snoc, ofFn_snoc]
      obtain ⟨t1, ht1, _⟩ := wiresFrom_prefix gs (List.ofFn y ++ [false])
      obtain ⟨t2, ht2, _⟩ := wiresFrom_prefix gs (List.ofFn y' ++ [false])
      have h1 : (List.ofFn y ++ [false] ++ t1).getD n false = false := by
        rw [List.getD_append _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp)]
      have h2 : (List.ofFn y' ++ [false] ++ t2).getD n false = false := by
        rw [List.getD_append _ _ _ _ (by simp), getD_snoc_len _ _ _ _ (by simp)]
      rw [ht1, ht2, h1, h2]
    · obtain ⟨x, hx⟩ := hdep
      apply hx
      have hns := deps_avoid_set n {n} gs (initDeps (n + 1))
        (fun g hg a ha => by rw [Finset.mem_singleton.1 ha]; exact hno g hg)
        (fun j hj => initDeps_last n j (by simpa using hj)) C.output (by simpa using hout)
      have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
        (agree_init _ _)).2.2 C.output (by
          intro k hk
          have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
          simp [Function.update_of_ne this])
      rw [← hevg, ← hevg]
      exact hag
  obtain ⟨pre, g, post, hsplit, hpre_no, hg_in⟩ := split_first_mem (fun g : Gate => n ∈ g.inputs) gs hread
  have hnok_pre : ∀ g' ∈ pre, NOk g' := fun g' hg' => hnok g' (by rw [hsplit]; simp [hg'])
  have hnok_g : NOk g := hnok g (by rw [hsplit]; simp)
  have hnok_post : ∀ g' ∈ post, NOk g' := fun g' hg' => hnok g' (by rw [hsplit]; simp [hg'])
  let b : Bool := isOr g.op
  set acc := elim n gs (initStat n b, []) with hacc
  set acc1 := elim n pre (initStat n b, []) with hacc1
  set acc2 := elimStep n acc1 g with hacc2
  have hacc_eq : acc = elim n post acc2 := by
    rw [hacc, hsplit, elim_append, elim_cons, ← hacc1, ← hacc2]
  have hn_lt1 : n < acc1.1.length := by
    rw [hacc1, elim_len1]; simp [initStat]; omega
  have hn_val1 : acc1.1.getD n (Sum.inl false) = Sum.inl b := by
    rw [hacc1, elim_getD_lt n n _ pre _ (by simp [initStat])]
    exact getD_snoc_len _ _ _ _ (by simp)
  have hkill : (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).1 = none ∧
      ∃ c, (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).2 = Sum.inl c := by
    apply simpGate_kill_const
    · exact hnok_g.1.1
    · simpa using hnok_g.1.2
    · intro h; simpa using hnok_g.2 h
    · exact List.mem_map.2 ⟨n, hg_in, hn_val1⟩
  have hacc2_len2 : acc2.2.length = acc1.2.length := by
    show (acc1.2 ++ (simpGate g.op (n + acc1.2.length)
      (g.inputs.map fun i => acc1.1.getD i (Sum.inl false))).1.toList).length = _
    rw [hkill.1]; simp
  have hacc1_le : acc1.2.length ≤ pre.length := by
    have := elim_len_le n pre (initStat n b, [])
    simpa [hacc1] using this
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact elim_inv n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hnc_b : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b) := by
    cases hb : b
    · exact hnc0
    · exact hnc1
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc_b
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 2 ≤ s := by
      have hglen : pre.length + 1 + post.length = C.gates.length := by
        have h1 : gs.length = C.gates.length := by simp [hgs]
        rw [hsplit, List.length_append, List.length_cons] at h1
        omega
      by_cases hpost_n : ∃ g' ∈ post, n ∈ g'.inputs
      · have hn_lt2 : n < acc2.1.length := by simp [hacc2, elimStep]; omega
        have hn_val2 : acc2.1.getD n (Sum.inl false) = Sum.inl b := by
          simp only [hacc2, elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega), hn_val1]
        have hdrop := elim_drops_one n n post acc2 hnok_post hn_lt2 ⟨b, hn_val2⟩ hpost_n
        rw [← hacc_eq, hacc2_len2] at hdrop
        omega
      · push Not at hpost_n
        set k := acc1.1.length with hk_def
        have hk_val : k = n + 1 + pre.length := by
          rw [hk_def, hacc1, elim_len1]; simp [initStat]
        have hk_lt2 : k < acc2.1.length := by simp [hacc2, elimStep, hk_def]
        have hk_const : ∃ c, acc2.1.getD k (Sum.inl false) = Sum.inl c := by
          obtain ⟨c, hc⟩ := hkill.2
          refine ⟨c, ?_⟩
          simp only [hacc2, elimStep, hk_def]
          rw [getD_snoc_eq, hc]
        have hpost_k : ∃ g' ∈ post, k ∈ g'.inputs := by
          by_contra hno_k
          push Not at hno_k
          have hout_n : C.output ≠ n := by
            intro e
            rw [e, hacc, elim_getD_lt n n _ gs _ (by simp [initStat])] at hst
            have hb : (initStat n b).getD n (Sum.inl false) = Sum.inl b := getD_snoc_len _ _ _ _ (by simp)
            rw [show ((initStat n b, ([] : List Gate))).1 = initStat n b from rfl, hb] at hst
            cases hst
          have hout_k : C.output ≠ k := by
            intro e
            rw [e, hacc_eq, elim_getD_lt n k _ post acc2 hk_lt2] at hst
            obtain ⟨c, hc⟩ := hk_const
            rw [hc] at hst
            cases hst
          obtain ⟨x, hx⟩ := hdep
          apply hx
          have hL1 : ∀ j : ℕ, j ≠ n → Fin.last n ∉ (depsFrom pre (initDeps (n + 1))).getD j ∅ :=
            fun j hj => deps_avoid_set n {n} pre (initDeps (n + 1))
              (fun g' hg' a ha => by rw [Finset.mem_singleton.1 ha]; exact hpre_no g' hg')
              (fun j' hj' => initDeps_last n j' (by simpa using hj')) j (by simpa using hj)
          have hL1_len : (depsFrom pre (initDeps (n + 1))).length = k := by
            rw [length_depsFrom, hk_val]; simp [initDeps]
          have hL2 : ∀ j : ℕ, j ∉ ({n, k} : Finset ℕ) →
              Fin.last n ∉ (depsFrom (pre ++ [g]) (initDeps (n + 1))).getD j ∅ := by
            intro j hj
            rw [depsFrom_append]
            have hj1 : j ≠ n := fun e => hj (by simp [e])
            have hj2 : j ≠ k := fun e => hj (by simp [e])
            have : depsFrom [g] (depsFrom pre (initDeps (n + 1))) =
                depsFrom pre (initDeps (n + 1)) ++ [depGate (depsFrom pre (initDeps (n + 1))) g] := rfl
            rw [this, getD_snoc_ne _ _ _ _ (by omega)]
            exact hL1 j hj1
          have hL3 : Fin.last n ∉ (depsFrom gs (initDeps (n + 1))).getD C.output ∅ := by
            have hgs2 : gs = (pre ++ [g]) ++ post := by rw [hsplit]; simp
            rw [hgs2, depsFrom_append]
            apply deps_avoid_set n {n, k} post _ _ hL2 C.output
            · simp [hout_n, hout_k]
            · intro g' hg' a ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact hpost_n g' hg'
              · exact hno_k g' hg'
          have hag := (agree_step (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
            (agree_init _ _)).2.2 C.output (by
              intro i hi
              have : i ≠ Fin.last n := fun e => hL3 (e ▸ hi)
              simp [Function.update_of_ne this])
          rw [← hevg, ← hevg]
          exact hag
        have hdrop := elim_drops_one n k post acc2 hnok_post hk_lt2 hk_const hpost_k
        rw [← hacc_eq, hacc2_len2] at hdrop
        omega
    refine ⟨b, acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def rstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (rstep W g) (rstep W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [rstep]; omega, by simp [rstep]; omega, ?_⟩
  intro w
  simp only [rstep, hv]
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

lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl rstep W) ((gs.map (relGate n m π)).foldl rstep W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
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

lemma relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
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
    exact (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output

def gateTT (op : GateOp) (ins : List ℕ) : ℕ :=
  match op with
  | GateOp.and => ins.foldr Nat.land 255
  | GateOp.or => ins.foldr Nat.lor 0
  | GateOp.not => Nat.xor 255 (ins.headD 0)
  | _ => 0

lemma testBit_land_255 (r : ℕ) (hr : r < 8) : (255 : ℕ).testBit r = true := by
  interval_cases r <;> decide

lemma testBit_gateTT (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (ins : List ℕ) (r : ℕ) (hr : r < 8) :
    (gateTT op ins).testBit r = op.eval (ins.map fun a => a.testBit r) := by
  rcases hop with rfl | rfl | rfl
  · induction ins with
    | nil => simp [gateTT, GateOp.eval, testBit_land_255 r hr]
    | cons a l ih =>
      simp only [gateTT, List.foldr_cons, List.map_cons, GateOp.eval, List.all_cons, id_eq]
      change (a &&& List.foldr Nat.land 255 l).testBit r = _
      rw [Nat.testBit_and]
      exact congrArg (a.testBit r && ·) ih
  · induction ins with
    | nil => simp [gateTT, GateOp.eval]
    | cons a l ih =>
      simp only [gateTT, List.foldr_cons, List.map_cons, GateOp.eval, List.any_cons, id_eq]
      change (a ||| List.foldr Nat.lor 0 l).testBit r = _
      rw [Nat.testBit_or]
      exact congrArg (a.testBit r || ·) ih
  · cases ins with
    | nil => simp [gateTT, GateOp.eval, testBit_land_255 r hr]
    | cons a l =>
      simp only [gateTT, List.headD_cons, List.map_cons, GateOp.eval]
      change (255 ^^^ a).testBit r = _
      rw [Nat.testBit_xor, testBit_land_255 r hr]
      cases a.testBit r <;> rfl

def evalTT (gs : List Gate) (ws : List ℕ) : List ℕ :=
  gs.foldl (fun ws g => ws ++ [gateTT g.op (g.inputs.map fun i => ws.getD i 0)]) ws

lemma evalTT_sound (x : Fin 3 → Bool) (gs : List Gate) :
    ∀ (ws : List ℕ) (wb : List Bool), (∀ g ∈ gs, Ok g) →
      ws.length = wb.length → (∀ i, (ws.getD i 0).testBit (tableIndex x) = wb.getD i false) →
      (evalTT gs ws).length = (wiresFrom gs wb).length ∧
      ∀ i, ((evalTT gs ws).getD i 0).testBit (tableIndex x) = (wiresFrom gs wb).getD i false := by
  induction gs with
  | nil => intro ws wb _ hl h; exact ⟨hl, h⟩
  | cons g gs ih =>
    intro ws wb hok hl h
    have hr : tableIndex x < 8 := by
      have h3 : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
      rw [h3]; generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
      cases a <;> cases b <;> cases c <;> decide
    have hg := hok g List.mem_cons_self
    apply ih (ws ++ [gateTT g.op (g.inputs.map fun i => ws.getD i 0)])
      (wb ++ [g.op.eval (g.inputs.map fun i => wb.getD i false)])
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [hl])
    intro i
    by_cases hi : i = ws.length
    · subst hi
      rw [getD_snoc_eq, hl, getD_snoc_eq, testBit_gateTT g.op hg.1 _ _ hr, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact h a
    · rw [getD_snoc_ne _ _ _ _ hi, getD_snoc_ne _ _ _ _ (by omega)]
      exact h i

lemma evalTT_init (x : Fin 3 → Bool) :
    ∀ i, (([170, 204, 240] : List ℕ).getD i 0).testBit (tableIndex x) = (List.ofFn x).getD i false := by
  have h3 : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
  rw [h3]
  intro i
  by_cases hi : i < 3
  · interval_cases i <;> generalize x 0 = a <;> generalize x 1 = b <;> generalize x 2 = c <;>
      cases a <;> cases b <;> cases c <;> decide
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp

def insSort (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | a :: l => if v < a then v :: a :: l else if v = a then a :: l else a :: insSort v l

lemma mem_insSort (v x : ℕ) (l : List ℕ) : x ∈ insSort v l ↔ x = v ∨ x ∈ l := by
  induction l with
  | nil => simp [insSort]
  | cons a l ih =>
    unfold insSort
    split
    · simp
    · split
      · subst_vars; simp
      · simp [ih, or_left_comm]

def nextVals (ws : List ℕ) : List ℕ :=
  (ws.map (Nat.xor 255)) ++
  (ws.flatMap fun a => ws.map fun b => Nat.land a b) ++
  (ws.flatMap fun a => ws.map fun b => Nat.lor a b)

lemma mem_nextVals_not (ws : List ℕ) (a : ℕ) (ha : a ∈ ws) : Nat.xor 255 a ∈ nextVals ws := by
  simp only [nextVals, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨a, ha, rfl⟩)

lemma mem_nextVals_and (ws : List ℕ) (a b : ℕ) (ha : a ∈ ws) (hb : b ∈ ws) :
    Nat.land a b ∈ nextVals ws := by
  simp only [nextVals, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩)

lemma mem_nextVals_or (ws : List ℕ) (a b : ℕ) (ha : a ∈ ws) (hb : b ∈ ws) :
    Nat.lor a b ∈ nextVals ws := by
  simp only [nextVals, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨a, ha, b, hb, rfl⟩

lemma land_255_eq (a : ℕ) (ha : a < 256) : Nat.land a 255 = a := by
  interval_cases a <;> decide

lemma lor_0_eq (a : ℕ) : Nat.lor a 0 = a := by
  change a ||| 0 = a
  simp

lemma land_lt256 (a b : ℕ) (ha : a < 256) : Nat.land a b < 256 := by
  change a &&& b < 2 ^ 8
  rw [Nat.and_comm]
  exact Nat.and_lt_two_pow b (show a < 2 ^ 8 from ha)

lemma lor_lt256 (a b : ℕ) (ha : a < 256) (hb : b < 256) : Nat.lor a b < 256 := by
  change a ||| b < 2 ^ 8
  exact Nat.or_lt_two_pow (show a < 2 ^ 8 from ha) (show b < 2 ^ 8 from hb)

lemma xor255_lt256 (a : ℕ) (ha : a < 256) : Nat.xor 255 a < 256 := by
  change 255 ^^^ a < 2 ^ 8
  exact Nat.xor_lt_two_pow (by omega) (show a < 2 ^ 8 from ha)

lemma getD_mem_of_sub {ws w : List ℕ} (hsub : ∀ x ∈ ws, x ∈ w) (h0 : 0 ∈ w) (i : ℕ) :
    ws.getD i 0 ∈ w := by
  by_cases hi : i < ws.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hsub _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact h0

lemma gateTT_mem_next (g : Gate) (hg : Ok g) (ws w : List ℕ)
    (hsub : ∀ x ∈ ws, x ∈ w) (h0 : 0 ∈ w) (h255 : 255 ∈ w) (hb : ∀ x ∈ w, x < 256) :
    gateTT g.op (g.inputs.map fun i => ws.getD i 0) ∈ w ∨
    gateTT g.op (g.inputs.map fun i => ws.getD i 0) ∈ nextVals w := by
  rcases hg with ⟨hop, hlen⟩
  rcases hop with h | h | h
  · have : g.op = GateOp.and := h
    rw [this]
    rcases h_in : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · exact Or.inl h255
    · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      have ha := getD_mem_of_sub hsub h0 a
      rw [land_255_eq _ (hb _ ha)]
      exact Or.inl ha
    · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      have ha := getD_mem_of_sub hsub h0 a
      have hb' := getD_mem_of_sub hsub h0 b
      rw [land_255_eq _ (hb _ hb')]
      exact Or.inr (mem_nextVals_and w _ _ ha hb')
    · rw [h_in] at hlen; simp at hlen
  · have : g.op = GateOp.or := h
    rw [this]
    rcases h_in : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · exact Or.inl h0
    · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, lor_0_eq]
      exact Or.inl (getD_mem_of_sub hsub h0 a)
    · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, lor_0_eq]
      exact Or.inr (mem_nextVals_or w _ _ (getD_mem_of_sub hsub h0 a) (getD_mem_of_sub hsub h0 b))
    · rw [h_in] at hlen; simp at hlen
  · have : g.op = GateOp.not := h
    rw [this]
    cases g.inputs with
    | nil =>
      simp only [gateTT, List.map_nil, List.headD_nil]
      exact Or.inl h255
    | cons a _ =>
      simp only [gateTT, List.map_cons, List.headD_cons]
      exact Or.inr (mem_nextVals_not w _ (getD_mem_of_sub hsub h0 a))

def reach1 (t : ℕ) (w : List ℕ) : Bool :=
  (t ∈ w) || (w.any fun a => Nat.xor 255 a == t) ||
  (w.any fun a => w.any fun b => (Nat.land a b == t) || (Nat.lor a b == t))

lemma reach1_false_ne (t : ℕ) (w : List ℕ) (hr : reach1 t w = false) :
    t ∉ w ∧ t ∉ nextVals w := by
  simp only [reach1, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hr
  refine ⟨h1, ?_⟩
  simp only [nextVals, List.mem_append, List.mem_map, List.mem_flatMap, not_or, not_exists, not_and]
  refine ⟨⟨fun a ha e => h2 a ha (by subst e; simp),
    fun a ha b hb e => h3 a ha (List.any_eq_true.2 ⟨b, hb, by subst e; simp⟩)⟩,
    fun a ha b hb e => h3 a ha (List.any_eq_true.2 ⟨b, hb, by subst e; simp⟩)⟩

def S0 : List (List ℕ) := [[0,170,204,240,255]]

def S1 : List (List ℕ) :=
  [[0,15,170,204,240,255],
  [0,51,170,204,240,255],
  [0,85,170,204,240,255],
  [0,136,170,204,240,255],
  [0,160,170,204,240,255],
  [0,170,192,204,240,255],
  [0,170,204,238,240,255],
  [0,170,204,240,250,255],
  [0,170,204,240,252,255],
  [0,170,204,240,255]]

def S2 : List (List ℕ) :=
  [[0,3,170,204,240,252,255],
  [0,5,170,204,240,250,255],
  [0,10,15,170,204,240,255],
  [0,12,15,170,204,240,255],
  [0,15,51,170,204,240,255],
  [0,15,85,170,204,240,255],
  [0,15,136,170,204,240,255],
  [0,15,160,170,204,240,255],
  [0,15,170,175,204,240,255],
  [0,15,170,192,204,240,255],
  [0,15,170,204,207,240,255],
  [0,15,170,204,238,240,255],
  [0,15,170,204,240,250,255],
  [0,15,170,204,240,252,255],
  [0,15,170,204,240,255],
  [0,17,170,204,238,240,255],
  [0,34,51,170,204,240,255],
  [0,48,51,170,204,240,255],
  [0,51,85,170,204,240,255],
  [0,51,136,170,204,240,255],
  [0,51,160,170,204,240,255],
  [0,51,170,187,204,240,255],
  [0,51,170,192,204,240,255],
  [0,51,170,204,238,240,255],
  [0,51,170,204,240,243,255],
  [0,51,170,204,240,250,255],
  [0,51,170,204,240,252,255],
  [0,51,170,204,240,255],
  [0,63,170,192,204,240,255],
  [0,68,85,170,204,240,255],
  [0,80,85,170,204,240,255],
  [0,85,136,170,204,240,255],
  [0,85,160,170,204,240,255],
  [0,85,170,192,204,240,255],
  [0,85,170,204,221,240,255],
  [0,85,170,204,238,240,255],
  [0,85,170,204,240,245,255],
  [0,85,170,204,240,250,255],
  [0,85,170,204,240,252,255],
  [0,85,170,204,240,255],
  [0,95,160,170,204,240,255],
  [0,119,136,170,204,240,255],
  [0,128,136,170,204,240,255],
  [0,128,160,170,204,240,255],
  [0,128,170,192,204,240,255],
  [0,136,160,170,204,240,255],
  [0,136,170,192,204,240,255],
  [0,136,170,204,238,240,255],
  [0,136,170,204,240,248,255],
  [0,136,170,204,240,250,255],
  [0,136,170,204,240,252,255],
  [0,136,170,204,240,255],
  [0,160,170,192,204,240,255],
  [0,160,170,204,236,240,255],
  [0,160,170,204,238,240,255],
  [0,160,170,204,240,250,255],
  [0,160,170,204,240,252,255],
  [0,160,170,204,240,255],
  [0,168,170,204,240,252,255],
  [0,170,192,204,234,240,255],
  [0,170,192,204,238,240,255],
  [0,170,192,204,240,250,255],
  [0,170,192,204,240,252,255],
  [0,170,192,204,240,255],
  [0,170,200,204,240,250,255],
  [0,170,204,224,238,240,255],
  [0,170,204,238,240,250,255],
  [0,170,204,238,240,252,255],
  [0,170,204,238,240,254,255],
  [0,170,204,238,240,255],
  [0,170,204,240,250,252,255],
  [0,170,204,240,250,254,255],
  [0,170,204,240,250,255],
  [0,170,204,240,252,254,255],
  [0,170,204,240,252,255],
  [0,170,204,240,255]]

lemma h_S0_prop : S0.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true := by
  decide

lemma h_S1_prop : S1.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true := by
  decide

lemma h_S2_prop : S2.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true := by
  decide

lemma h01 : S0.all (fun w => (w ∈ S1) && (nextVals w).all (fun v => insSort v w ∈ S1)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
lemma h12 : S1.all (fun w => (w ∈ S2) && (nextVals w).all (fun v => insSort v w ∈ S2)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma h24 : S2.all (fun w => !reach1 23 w && (nextVals w).all (fun v => !reach1 23 (v :: w))) = true := by
  decide +kernel

lemma list_props {S : List (List ℕ)} (hS : S.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true)
    {w : List ℕ} (hw : w ∈ S) : 0 ∈ w ∧ 255 ∈ w ∧ ∀ x ∈ w, x < 256 := by
  have := List.all_eq_true.1 hS w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

lemma step_closed {S S' : List (List ℕ)}
    (hS : S.all (fun w => (0 ∈ w) && (255 ∈ w) && w.all (fun x => x < 256)) = true)
    (hstep : S.all (fun w => (w ∈ S') && (nextVals w).all (fun v => insSort v w ∈ S')) = true)
    (g : Gate) (hg : Ok g) (ws w : List ℕ) (hw : w ∈ S) (hsub : ∀ x ∈ ws, x ∈ w) :
    ∃ w' ∈ S', ∀ x ∈ ws ++ [gateTT g.op (g.inputs.map fun i => ws.getD i 0)], x ∈ w' := by
  obtain ⟨h0, h255, hb⟩ := list_props hS hw
  have hst := List.all_eq_true.1 hstep w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hst
  rcases gateTT_mem_next g hg ws w hsub h0 h255 hb with hm | hm
  · refine ⟨w, hst.1, ?_⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hsub x hx
    · simp at hx; subst hx; exact hm
  · refine ⟨insSort (gateTT g.op (g.inputs.map fun i => ws.getD i 0)) w, hst.2 _ hm, ?_⟩
    intro x hx
    rw [mem_insSort]
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inr (hsub x hx)
    · simp at hx; exact Or.inl hx

lemma no_23_of_le2 (gs : List Gate) (hgs : ∀ g ∈ gs, Ok g) (hl : gs.length ≤ 2)
    (ws w : List ℕ) (hw : w ∈ S2) (hsub : ∀ x ∈ ws, x ∈ w) :
    23 ∉ evalTT gs ws := by
  obtain ⟨h0, h255, hb⟩ := list_props h_S2_prop hw
  have h2 := List.all_eq_true.1 h24 w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h2
  rcases gs with _ | ⟨g1, _ | ⟨g2, _ | ⟨g3, l⟩⟩⟩
  · intro hm
    exact (reach1_false_ne 23 w h2.1).1 (hsub 23 hm)
  · intro hm
    simp only [evalTT, List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact (reach1_false_ne 23 w h2.1).1 (hsub 23 hm)
    · rcases gateTT_mem_next g1 (hgs g1 List.mem_cons_self) ws w hsub h0 h255 hb with h1 | h1
      · exact (reach1_false_ne 23 w h2.1).1 (hm ▸ h1)
      · exact (reach1_false_ne 23 w h2.1).2 (hm ▸ h1)
  · intro hm
    simp only [evalTT, List.foldl_cons, List.foldl_nil] at hm
    set v1 := gateTT g1.op (g1.inputs.map fun i => ws.getD i 0) with hv1
    set ws1 := ws ++ [v1] with hws1
    have hg1 := hgs g1 List.mem_cons_self
    have hg2 := hgs g2 (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases gateTT_mem_next g1 hg1 ws w hsub h0 h255 hb with h1 | h1
    · have hsub1 : ∀ x ∈ ws1, x ∈ w := by
        intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact hsub x hx
        · simp at hx; exact hx ▸ h1
      rcases List.mem_append.1 hm with hm | hm
      · exact (reach1_false_ne 23 w h2.1).1 (hsub1 23 hm)
      · simp at hm
        rcases gateTT_mem_next g2 hg2 ws1 w hsub1 h0 h255 hb with h2' | h2'
        · exact (reach1_false_ne 23 w h2.1).1 (hm ▸ h2')
        · exact (reach1_false_ne 23 w h2.1).2 (hm ▸ h2')
    · have hsub1 : ∀ x ∈ ws1, x ∈ v1 :: w := by
        intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_cons_of_mem _ (hsub x hx)
        · simp at hx; exact hx ▸ List.mem_cons_self
      have h0' : 0 ∈ v1 :: w := List.mem_cons_of_mem _ h0
      have h255' : 255 ∈ v1 :: w := List.mem_cons_of_mem _ h255
      have hv1_lt : v1 < 256 := by
        have hnv : ∀ y ∈ nextVals w, y < 256 := by
          intro y hy
          simp only [nextVals, List.mem_append, List.mem_map, List.mem_flatMap] at hy
          rcases hy with (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb', rfl⟩) | ⟨a, ha, b, hb', rfl⟩
          · exact xor255_lt256 a (hb a ha)
          · exact land_lt256 a b (hb a ha)
          · exact lor_lt256 a b (hb a ha) (hb b hb')
        exact hnv v1 h1
      have hb' : ∀ x ∈ v1 :: w, x < 256 := by
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact hv1_lt
        · exact hb x hx
      have hr := h2.2 v1 h1
      rcases List.mem_append.1 hm with hm | hm
      · exact (reach1_false_ne 23 (v1 :: w) hr).1 (hsub1 23 hm)
      · simp at hm
        rcases gateTT_mem_next g2 hg2 ws1 (v1 :: w) hsub1 h0' h255' hb' with h2' | h2'
        · exact (reach1_false_ne 23 (v1 :: w) hr).1 (hm ▸ h2')
        · exact (reach1_false_ne 23 (v1 :: w) hr).2 (hm ▸ h2')
  · simp at hl

lemma no_23_of_le4 (gs : List Gate) (hgs : ∀ g ∈ gs, Ok g) (hl : gs.length ≤ 4) :
    23 ∉ evalTT gs [170, 204, 240] := by
  have hsub0 : ∀ x ∈ ([170, 204, 240] : List ℕ), x ∈ ([0, 170, 204, 240, 255] : List ℕ) := by decide
  have hw0 : ([0, 170, 204, 240, 255] : List ℕ) ∈ S0 := List.mem_cons_self
  rcases gs with _ | ⟨g1, rest1⟩
  · have h1 : ([0, 170, 204, 240, 255] : List ℕ) ∈ S2 := by decide
    exact no_23_of_le2 [] hgs (by simp) _ _ h1 hsub0
  · obtain ⟨w1, hw1, hsub1⟩ := step_closed h_S0_prop h01 g1 (hgs g1 List.mem_cons_self) _ _ hw0 hsub0
    have hrest1 : ∀ g ∈ rest1, Ok g := fun g hg => hgs g (List.mem_cons_of_mem _ hg)
    rcases rest1 with _ | ⟨g2, rest2⟩
    · have hw1' : w1 ∈ S2 := by
        have := List.all_eq_true.1 h12 w1 hw1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      exact no_23_of_le2 [] hrest1 (by simp) _ _ hw1' hsub1
    · obtain ⟨w2, hw2, hsub2⟩ := step_closed h_S1_prop h12 g2 (hrest1 g2 List.mem_cons_self) _ _ hw1 hsub1
      have hrest2 : ∀ g ∈ rest2, Ok g := fun g hg => hrest1 g (List.mem_cons_of_mem _ hg)
      have hl2 : rest2.length ≤ 2 := by simp at hl; omega
      exact no_23_of_le2 rest2 hrest2 hl2 _ _ hw2 hsub2

def fn23 (x : Fin 3 → Bool) : Bool := (23 : ℕ).testBit (tableIndex x)

lemma leaf23_lb : ∀ t : ℕ, HasCircuitSize 3 fn23 t → 5 ≤ t := by
  intro t ⟨C, hok, hsz, hev⟩
  by_contra hlt
  have hle : C.gates.length ≤ 4 := by
    have : C.gates.length ≤ t := hsz
    omega
  have hnot := no_23_of_le4 C.gates hok hle
  set ws := evalTT C.gates [170, 204, 240] with hws
  have hbits : ∀ x : Fin 3 → Bool, (ws.getD C.output 0).testBit (tableIndex x) = fn23 x := by
    intro x
    have := (evalTT_sound x C.gates [170, 204, 240] (List.ofFn x) hok (by simp) (evalTT_init x)).2 C.output
    rw [← hws] at this
    rw [this]
    exact hev x
  have hlt256 : ws.getD C.output 0 < 256 := by
    by_cases ho : C.output < ws.length
    · rw [List.getD_eq_getElem _ _ ho]
      have hbound : ∀ (gs : List Gate) (w : List ℕ), (∀ g ∈ gs, Ok g) → (∀ a ∈ w, a < 256) →
          ∀ a ∈ evalTT gs w, a < 256 := by
        intro gs
        induction gs with
        | nil => intro w _ hb; exact hb
        | cons g gs ih =>
          intro w hok' hb
          apply ih _ (fun g' hg' => hok' g' (List.mem_cons_of_mem _ hg'))
          intro a ha
          rcases List.mem_append.1 ha with ha | ha
          · exact hb a ha
          · rw [List.mem_singleton.1 ha]
            have hg := hok' g List.mem_cons_self
            have hget : ∀ i, w.getD i 0 < 256 := fun i => by
              by_cases hi : i < w.length
              · rw [List.getD_eq_getElem _ _ hi]; exact hb _ (List.getElem_mem hi)
              · rw [List.getD_eq_default _ _ (by omega)]; omega
            rcases hg with ⟨hop, hlen⟩
            rcases hop with h | h | h
            · rw [h]
              rcases h_in : g.inputs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, l⟩⟩⟩
              · simp [gateTT]
              · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
                exact land_lt256 _ _ (hget x1)
              · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
                exact land_lt256 _ _ (hget x1)
              · rw [h_in] at hlen; simp at hlen
            · rw [h]
              rcases h_in : g.inputs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, l⟩⟩⟩
              · simp [gateTT]
              · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, lor_0_eq]
                exact hget x1
              · simp only [gateTT, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, lor_0_eq]
                exact lor_lt256 _ _ (hget x1) (hget x2)
              · rw [h_in] at hlen; simp at hlen
            · rw [h]
              cases g.inputs with
              | nil => simp [gateTT]
              | cons x1 _ =>
                simp only [gateTT, List.map_cons, List.headD_cons]
                exact xor255_lt256 _ (hget x1)
      exact hbound C.gates [170, 204, 240] hok (by decide) _ (List.getElem_mem ho)
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have heq23 : ws.getD C.output 0 = 23 := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < 8
    · have hrb : ∃ x : Fin 3 → Bool, tableIndex x = r := by
        refine ⟨fun i => r.testBit i.val, ?_⟩
        interval_cases r <;> decide
      obtain ⟨x, hx⟩ := hrb
      rw [← hx, hbits x, fn23]
    · have h2r : 2 ^ 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ r)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show ws.getD C.output 0 < 2 ^ 8 from hlt256) h2r),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 23 < 2 ^ 8) h2r)]
  by_cases ho : C.output < ws.length
  · rw [List.getD_eq_getElem _ _ ho] at heq23
    exact hnot (heq23 ▸ List.getElem_mem ho)
  · rw [List.getD_eq_default _ _ (by omega)] at heq23
    omega

def pt (n a : ℕ) (i : Fin n) : Bool := a.testBit i.val

lemma vec3 (x : Fin 3 → Bool) : x = ![x 0, x 1, x 2] := by
  funext i; fin_cases i <;> rfl

lemma eq3 {f g : BFn 3} (h : ∀ a b c : Bool, f ![a, b, c] = g ![a, b, c]) : f = g := by
  funext x; rw [vec3 x]; exact h (x 0) (x 1) (x 2)

lemma vec6 (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i; fin_cases i <;> rfl

lemma eq6 {f g : BFn 6}
    (h : ∀ a b c d e v : Bool, f ![a, b, c, d, e, v] = g ![a, b, c, d, e, v]) : f = g := by
  funext x; rw [vec6 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

def f6 (x : Fin 6 → Bool) : Bool := (4394009432063 : ℕ).testBit (tableIndex x)

def pi0 : Fin 6 → Fin 6 := ![5, 4, 0, 1, 2, 3]

def g6 (y : Fin 6 → Bool) : Bool := f6 (y ∘ pi0)

def piK0 : Fin 4 → Fin 3 := ![0, 1, 0, 2]

def piK1 : Fin 4 → Fin 3 := ![0, 1, 2, 1]

lemma g6_dep : ∃ y : Fin 6 → Bool, g6 (Function.update y (Fin.last 5) (!y (Fin.last 5))) ≠ g6 y :=
  ⟨pt 6 5, by decide⟩

lemma g6_nc0 : ∃ y y' : Fin 5 → Bool, g6 (Fin.snoc y false) ≠ g6 (Fin.snoc y' false) :=
  ⟨pt 5 0, pt 5 3, by decide⟩

lemma g6_nc1 : ∃ y y' : Fin 5 → Bool, g6 (Fin.snoc y true) ≠ g6 (Fin.snoc y' true) :=
  ⟨pt 5 0, pt 5 3, by decide⟩

lemma h0_dep : ∃ y : Fin 5 → Bool,
    g6 (Fin.snoc (Function.update y (Fin.last 4) (!y (Fin.last 4))) false) ≠ g6 (Fin.snoc y false) :=
  ⟨pt 5 10, by decide⟩

lemma h1_dep : ∃ y : Fin 5 → Bool,
    g6 (Fin.snoc (Function.update y (Fin.last 4) (!y (Fin.last 4))) true) ≠ g6 (Fin.snoc y true) :=
  ⟨pt 5 10, by decide⟩

lemma k0_nc : ∃ y y' : Fin 4 → Bool,
    g6 (Fin.snoc (Fin.snoc y true) false) ≠ g6 (Fin.snoc (Fin.snoc y' true) false) :=
  ⟨pt 4 0, pt 4 3, by decide⟩

lemma k1_nc : ∃ y y' : Fin 4 → Bool,
    g6 (Fin.snoc (Fin.snoc y false) true) ≠ g6 (Fin.snoc (Fin.snoc y' false) true) :=
  ⟨pt 4 0, pt 4 3, by decide⟩

lemma l0_eq : (fun w : Fin 3 → Bool => g6 (Fin.snoc (Fin.snoc (w ∘ piK0) true) false)) = fn23 :=
  eq3 (by decide)

lemma l1_eq : (fun w : Fin 3 → Bool => g6 (Fin.snoc (Fin.snoc (w ∘ piK1) false) true)) = fn23 :=
  eq3 (by decide)

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f6 t → 8 ≤ t := by
  intro t ht
  have hg6 : HasCircuitSize 6 g6 t := relabel_size pi0 f6 t ht
  obtain ⟨b, s1, hs1, hb⟩ := elim2_last 5 g6 t g6_dep g6_nc0 g6_nc1 hg6
  cases b
  · obtain ⟨s2, hs2, hk0⟩ := elim1_last 4 (fun z => g6 (Fin.snoc z false)) true s1 h0_dep k0_nc hb
    have hleaf : HasCircuitSize 3 (fun w : Fin 3 → Bool => g6 (Fin.snoc (Fin.snoc (w ∘ piK0) true) false)) s2 :=
      relabel_size piK0 _ s2 hk0
    rw [l0_eq] at hleaf
    have h5 := leaf23_lb s2 hleaf
    omega
  · obtain ⟨s2, hs2, hk1⟩ := elim1_last 4 (fun z => g6 (Fin.snoc z true)) false s1 h1_dep k1_nc hb
    have hleaf : HasCircuitSize 3 (fun w : Fin 3 → Bool => g6 (Fin.snoc (Fin.snoc (w ∘ piK1) false) true)) s2 :=
      relabel_size piK1 _ s2 hk1
    rw [l1_eq] at hleaf
    have h5 := leaf23_lb s2 hleaf
    omega

def witnessCirc : Circuit :=
  ⟨[⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.not, [12]⟩], 13⟩

theorem upper : HasCircuitSize 6 f6 8 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = f6 := eq6 (by decide)
  exact congrFun eq

end Donor

open Donor in
theorem Donor : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4394009432063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4394009432063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨upper, lower⟩
end PEqualNP.Outside.V_meta_94452__k9_aux
namespace PEqualNP.Outside.V_meta_94452__k9_aux

namespace ValueRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool ℕ

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, Stat.Valid m s → Stat.Valid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, Stat.Valid w.length s →
    Stat.val (w ++ t) s = Stat.val w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    Stat.Valid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    Stat.val (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Sum.inr i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

end CircuitProof
namespace Restrict

open CircuitProof

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_snoc (n : ℕ) (A : List Gate) (g : Gate) (acc : List Stat × List Gate) :
    elim n (A ++ [g]) acc = elimStep n (elim n A acc) g := by
  simp [elim, List.foldl_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_fan (n : ℕ) (gs : List Gate) (o : ℕ) (h : CleanL n gs) : FanInTwo ⟨gs, o⟩ := by
  intro g hg
  exact (clean_nok n gs h g hg).1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_binary_some (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (m : ℕ)
    (ins : List Stat) (h : (simplify op m ins).1 ≠ none) :
    ∃ a b, ins = [Sum.inr a, Sum.inr b] := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd] at h ⊢
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr] at h ⊢

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_not_inr (m : ℕ) (ins : List Stat) (k : ℕ)
    (h : (simplify GateOp.not m ins).2 = Sum.inr k) : ∃ a rest, ins = Sum.inr a :: rest := by
  rcases ins with _ | ⟨a, l⟩
  · simp [simplify, simpNot] at h
  · cases a with
    | inl c => simp [simplify, simpNot] at h
    | inr a => exact ⟨a, l, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partition_count (gs : List Gate) :
    opCount isNotGate gs + nonNotCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : isNotGate g.op <;>
      simp [opCount, nonNotCount, List.countP_cons, h] at ih ⊢ <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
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
end PEqualNP.Outside.V_meta_94452__k9_aux

namespace PEqualNP.Outside.V_meta_94452__k9_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ValueRestriction.CircuitProof

def f7 (x : Fin 7 → Bool) := (240757136319534967 * 2^64 + 528987512538355575 : ℕ).testBit (tableIndex x)
def f6 (x : Fin 6 → Bool) := (4394009432063 : ℕ).testBit (tableIndex x)
def pin : Fin 7 → Stat := ![Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inl true, Sum.inr 0, Sum.inr 1]
theorem lower (t : ℕ) (h : HasCircuitSize 7 f7 t) : 9 ≤ t := by
  have dep : ∃ x : Fin 7 → Bool, f7 (Function.update x 4 true) ≠ f7 (Function.update x 4 false) :=
    ⟨fun j => (12 : ℕ).testBit j.val, by decide⟩
  have valid : ∀ j, Stat.Valid 6 (pin j) := by
    intro j
    fin_cases j <;> norm_num [pin,Stat.Valid]
  have cofactor : ∀ y : Fin 6 → Bool,
      f7 (Function.update (fun j => Stat.val (List.ofFn y) (pin j)) 4 true) = f6 y := by
    decide +kernel
  have nc : ∃ x y : Fin 6 → Bool, f6 x ≠ f6 y :=
    ⟨fun _ => true, fun _ => false, by decide⟩
  obtain ⟨u,hu,hs⟩ := ValueRestriction.hasCircuitSize_restrict h 4 true dep pin valid _ cofactor nc
  have floor := PEqualNP.Outside.V_meta_94452__k9_aux.Donor.2 u hs
  omega

def upperCircuit : Circuit := ⟨[
  ⟨.or,[3,5]⟩,
  ⟨.and,[2,7]⟩,
  ⟨.or,[1,8]⟩,
  ⟨.and,[3,4]⟩,
  ⟨.or,[2,6]⟩,
  ⟨.and,[10,11]⟩,
  ⟨.or,[0,12]⟩,
  ⟨.and,[9,13]⟩,
  ⟨.not,[14]⟩],15⟩
theorem upper : HasCircuitSize 7 f7 9 := by
  refine ⟨upperCircuit, ?_, by decide, by decide +kernel⟩
  simp [upperCircuit,FanInTwo]
end PEqualNP.Outside.V_meta_94452__k9_aux
theorem PEqualNP.Outside.V_meta_94452__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (240757136319534967 * 2^64 + 528987512538355575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (240757136319534967 * 2^64 + 528987512538355575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_94452__k9_aux.upper, PEqualNP.Outside.V_meta_94452__k9_aux.lower⟩
