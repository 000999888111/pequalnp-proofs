import PEqualNP.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.Flatten
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Init
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bits

namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.PM3LeastCore

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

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

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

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
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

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
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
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
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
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
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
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

def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)

theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem clean_ok (m : ℕ) (gs : List Gate) (h : CleanL m gs) :
    ∀ g ∈ gs, Ok g := by
  intro g hg
  obtain ⟨p, atGate⟩ := List.mem_iff_getElem?.mp hg
  rcases h p g atGate with ⟨op, a, _, inputs⟩ | ⟨ops, a, b, _, _, inputs⟩
  · simp [Ok, op, inputs]
  · rcases ops with op | op <;> simp [Ok, op, inputs]

def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x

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
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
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

def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false

theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩

theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => clean_ok _ _ hcl g' hg'
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h

theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => clean_ok _ _ hcl g' (List.mem_append_left _ h)
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]

theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc

structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length

def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs

theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q := by
  obtain ⟨g, hg, hw⟩ := h
  exact (hcl q g hg).lt w hw

theorem reads_len {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1

theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)

theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega

theorem drop_dead (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  have hpos : 0 < k + p := by
    rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
  let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length := by simp [gs']
  have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
  have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs', Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl, 0, 0, hpos, hpos, rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk, vl_input gs y w hwk]
      · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
        have hrp : r ≠ p := fun e => hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega), vl_beyond gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr', vl_gate gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0, GateOp.eval]
  have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
    obtain ⟨y, y', h⟩ := hnc
    exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
  obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩

section

variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}

theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩

theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
    (h : HasCircuitSize m f s) : gs.length ≤ s := by
  obtain ⟨gs', o', hc', hl', he'⟩ := clean_of m f s hnc h
  have := L.hmin gs' o' hc' he'
  omega

theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p) := by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q, hpq, hq⟩
    · have := reads_lt L.hcl hq
      omega
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega

end

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.PM3LeastCore

namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.ReadOnceFormula

open PEqualNP.MetaComplexity

def occurrences {n : ℕ} (i : Fin n) : DMFormula n → ℕ
  | .lit k _ => if k = i then 1 else 0
  | .and p q => occurrences i p + occurrences i q
  | .or p q => occurrences i p + occurrences i q

private theorem evalAgree {n : ℕ} (p : DMFormula n) {x y : Fin n → Bool}
    (h : ∀ k, 0 < occurrences k p → x k = y k) : p.eval x = p.eval y := by
  induction p with
  | lit k s =>
    have e := h k (by simp [occurrences])
    simp [DMFormula.eval, e]
  | and p q ihp ihq =>
    simp only [DMFormula.eval]
    rw [ihp (fun k hk => h k (by simp only [occurrences]; omega)),
      ihq (fun k hk => h k (by simp only [occurrences]; omega))]
  | or p q ihp ihq =>
    simp only [DMFormula.eval]
    rw [ihp (fun k hk => h k (by simp only [occurrences]; omega)),
      ihq (fun k hk => h k (by simp only [occurrences]; omega))]

abbrev Orient (s a b : Bool) : Prop := if s then a = true → b = true else b = true → a = true

def Unate {n : ℕ} (F : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ s, ∀ x y, (∀ j, j ≠ i → x j = y j) → x i = false → y i = true → Orient s (F x) (F y)

private theorem orientKeep : ∀ s a b c d : Bool, Orient s a b → Orient s c d →
    Orient s (a && c) (b && d) ∧ Orient s (a || c) (b || d) := by decide

private theorem orientRefl (s a : Bool) : Orient s a a := by cases s <;> simp [Orient]

theorem formulaUnate {n : ℕ} (i : Fin n) (p : DMFormula n) :
    occurrences i p ≤ 1 → Unate p.eval i := by
  induction p with
  | lit k s =>
    intro _
    by_cases hk : k = i
    · subst k
      refine ⟨s, fun x y _ hx hy => ?_⟩
      cases s <;> simp [DMFormula.eval, Orient, hx, hy]
    · refine ⟨true, fun x y h _ _ => ?_⟩
      rw [show (DMFormula.lit k s).eval x = (DMFormula.lit k s).eval y by
        simp [DMFormula.eval, h k hk]]
      exact orientRefl _ _
  | and p q ihp ihq | or p q ihp ihq =>
    intro h
    change occurrences i p + occurrences i q ≤ 1 at h
    have absent (r : DMFormula n) (hr : occurrences i r = 0)
        (x y : Fin n → Bool) (hxy : ∀ j, j ≠ i → x j = y j) : r.eval x = r.eval y := by
      apply evalAgree
      intro j hj
      exact hxy j (by rintro rfl; omega)
    by_cases hp : occurrences i p = 0
    · obtain ⟨s, hs⟩ := ihq (by omega)
      refine ⟨s, fun x y hxy hx hy => ?_⟩
      have h₁ : Orient s (p.eval x) (p.eval y) := by
        rw [absent p hp x y hxy]
        exact orientRefl _ _
      first
      | exact (orientKeep s _ _ _ _ h₁ (hs x y hxy hx hy)).1
      | exact (orientKeep s _ _ _ _ h₁ (hs x y hxy hx hy)).2
    · obtain ⟨s, hs⟩ := ihp (by omega)
      refine ⟨s, fun x y hxy hx hy => ?_⟩
      have h₂ : Orient s (q.eval x) (q.eval y) := by
        rw [absent q (by omega) x y hxy]
        exact orientRefl _ _
      first
      | exact (orientKeep s _ _ _ _ (hs x y hxy hx hy) h₂).1
      | exact (orientKeep s _ _ _ _ (hs x y hxy hx hy) h₂).2

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.ReadOnceFormula

namespace PEqualNP.Outside.V_meta_95667__k8_aux.Helpers

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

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

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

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

def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false

theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩

theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm

end PEqualNP.Outside.V_meta_95667__k8_aux.Helpers

namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.ReadOnceFormula

open PEqualNP.MetaComplexity

def complement {n : Nat} : DMFormula n → DMFormula n
  | .lit i s => .lit i (!s)
  | .and a b => .or (complement a) (complement b)
  | .or a b => .and (complement a) (complement b)

theorem complement_eval {n : Nat} (p : DMFormula n) (x : Fin n → Bool) :
    (complement p).eval x = !(p.eval x) := by
  induction p with
  | lit i s => cases s <;> cases h : x i <;> simp [complement, DMFormula.eval, h]
  | and a b ha hb | or a b ha hb =>
    simp only [complement, DMFormula.eval, ha, hb]
    cases a.eval x <;> cases b.eval x <;> rfl

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.ReadOnceFormula

namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedUniqueRead

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_95667__k8_aux.Helpers
open PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.ReadOnceFormula

def propagateDirection (op : GateOp) (direction : Bool) : Bool :=
  match op with
  | .not => !direction
  | _ => direction

def SignedRead (n : Nat) (gs : List Gate) (source target : Nat × Bool) : Prop :=
  ∃ p g, gs[p]? = some g ∧ source.1 ∈ g.inputs ∧
    target = (n + p, propagateDirection g.op source.2)

abbrev SignedPath (n : Nat) (gs : List Gate) := Relation.ReflTransGen (SignedRead n gs)

theorem signed_read_address_lt {n : Nat} {gs : List Gate} (clean : CleanL n gs)
    {source target : Nat × Bool} (edge : SignedRead n gs source target) : source.1 < target.1 := by
  obtain ⟨p, g, atGate, reads, rfl⟩ := edge
  exact (clean p g atGate).lt _ reads

private theorem complement_preserves_occurrence {n : Nat} (i : Fin n) (p : DMFormula n) :
    occurrences i (complement p) = occurrences i p := by
  induction p <;> simp_all [complement, occurrences]

def wireFormula {n : Nat} (fallback : Fin n) (gs : List Gate) (w : Nat) : DMFormula n :=
  if hw : w < n then
    .lit ⟨w, hw⟩ true
  else
    match gs[w - n]? with
    | none => .lit fallback true
    | some g =>
      match g.op, g.inputs with
      | .not, [a] =>
        if _ha : a < w then complement (wireFormula fallback gs a) else .lit fallback true
      | .and, [a, b] =>
        if _ha : a < w then
          if _hb : b < w then .and (wireFormula fallback gs a) (wireFormula fallback gs b)
          else .lit fallback true
        else .lit fallback true
      | .or, [a, b] =>
        if _ha : a < w then
          if _hb : b < w then .or (wireFormula fallback gs a) (wireFormula fallback gs b)
          else .lit fallback true
        else .lit fallback true
      | _, _ => .lit fallback true
termination_by w
decreasing_by all_goals assumption

theorem wireFormula_input {n : Nat} (fallback : Fin n) (gs : List Gate) (i : Fin n) :
    wireFormula fallback gs i.val = .lit i true := by
  rw [wireFormula]
  simp [i.isLt]

private theorem wireFormula_not {n : Nat} (fallback : Fin n) {gs : List Gate}
    {p a : Nat} {g : Gate} (hg : gs[p]? = some g) (op : g.op = .not)
    (inputs : g.inputs = [a]) (ha : a < n + p) :
    wireFormula fallback gs (n + p) = complement (wireFormula fallback gs a) := by
  have hn : ¬ n + p < n := by omega
  have hp : n + p - n = p := by omega
  conv_lhs => rw [wireFormula]
  simp [hn, hp, hg, op, inputs, ha]

private theorem wireFormula_and {n : Nat} (fallback : Fin n) {gs : List Gate}
    {p a b : Nat} {g : Gate} (hg : gs[p]? = some g) (op : g.op = .and)
    (inputs : g.inputs = [a, b]) (ha : a < n + p) (hb : b < n + p) :
    wireFormula fallback gs (n + p) = .and (wireFormula fallback gs a) (wireFormula fallback gs b) := by
  have hn : ¬ n + p < n := by omega
  have hp : n + p - n = p := by omega
  conv_lhs => rw [wireFormula]
  simp [hn, hp, hg, op, inputs, ha, hb]

private theorem wireFormula_or {n : Nat} (fallback : Fin n) {gs : List Gate}
    {p a b : Nat} {g : Gate} (hg : gs[p]? = some g) (op : g.op = .or)
    (inputs : g.inputs = [a, b]) (ha : a < n + p) (hb : b < n + p) :
    wireFormula fallback gs (n + p) = .or (wireFormula fallback gs a) (wireFormula fallback gs b) := by
  have hn : ¬ n + p < n := by omega
  have hp : n + p - n = p := by omega
  conv_lhs => rw [wireFormula]
  simp [hn, hp, hg, op, inputs, ha, hb]

theorem wireFormula_eval {n : Nat} (fallback : Fin n) {gs : List Gate} (hcl : CleanL n gs)
    (x : Fin n → Bool) (w : Nat) (hw : w < n + gs.length) :
    (wireFormula fallback gs w).eval x = vl gs x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hi : w < n
    · rw [wireFormula_input fallback gs ⟨w, hi⟩, vl_input gs x w hi]
      rfl
    · obtain ⟨p, rfl⟩ : ∃ p, w = n + p := ⟨w - n, by omega⟩
      have hp : p < gs.length := by omega
      let g := gs[p]
      have hg : gs[p]? = some g := List.getElem?_eq_getElem hp
      rcases hcl p g hg with ⟨op, a, ha, inputs⟩ | ⟨op | op, a, b, ha, hb, inputs⟩
      · rw [wireFormula_not fallback hg op inputs ha, complement_eval, ih a ha (by omega),
          vl_gate gs hcl x p g hg]
        simp [op, inputs, GateOp.eval]
      · rw [wireFormula_and fallback hg op inputs ha hb]
        simp only [DMFormula.eval]
        rw [ih a ha (by omega), ih b hb (by omega), vl_gate gs hcl x p g hg]
        simp [op, inputs, GateOp.eval]
      · rw [wireFormula_or fallback hg op inputs ha hb]
        simp only [DMFormula.eval]
        rw [ih a ha (by omega), ih b hb (by omega), vl_gate gs hcl x p g hg]
        simp [op, inputs, GateOp.eval]

theorem wireFormula_count_input {n : Nat} (fallback : Fin n) (gs : List Gate) (chosen i : Fin n) :
    occurrences chosen (wireFormula fallback gs i.val) = if i = chosen then 1 else 0 := by
  rw [wireFormula_input]
  rfl

theorem wireFormula_count_gate {n : Nat} (fallback : Fin n) {gs : List Gate} (hcl : CleanL n gs)
    (chosen : Fin n) {p : Nat} {g : Gate} (hg : gs[p]? = some g) :
    occurrences chosen (wireFormula fallback gs (n + p)) =
      (g.inputs.map fun a => occurrences chosen (wireFormula fallback gs a)).sum := by
  rcases hcl p g hg with ⟨op, a, ha, inputs⟩ | ⟨op | op, a, b, ha, hb, inputs⟩
  · simp [wireFormula_not fallback hg op inputs ha, inputs, complement_preserves_occurrence]
  · simp [wireFormula_and fallback hg op inputs ha hb, inputs, occurrences]
  · simp [wireFormula_or fallback hg op inputs ha hb, inputs, occurrences]

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedUniqueRead

namespace PEqualNP.Outside.V_meta_95667__k8_aux.ListTwoPositions

private theorem splitLookup {α : Type} (xs : List α) (i : Nat) (a : α)
    (hit : xs[i]? = some a) :
    xs = xs.take i ++ (a :: xs.drop (i + 1)) ∧ (xs.take i).length = i := by
  obtain ⟨available, value⟩ := List.getElem?_eq_some_iff.mp hit
  refine ⟨?_, List.length_take_of_le (Nat.le_of_lt available)⟩
  calc
    xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
    _ = xs.take i ++ (a :: xs.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons available, value]

theorem splitAtTwoLookups {α : Type} (xs : List α) (i j : Nat) (a b : α)
    (order : i < j) (first : xs[i]? = some a) (second : xs[j]? = some b) :
    ∃ pre mid post : List α,
      xs = (pre ++ ([a] ++ mid)) ++ ([b] ++ post) ∧
      pre.length = i ∧ (pre ++ ([a] ++ mid)).length = j ∧
      mid.length = j - (i + 1) := by
  let pre := xs.take i
  let tail := xs.drop (i + 1)
  let offset := j - (i + 1)
  have addr : i + 1 + offset = j := by
    dsimp only [offset]
    omega
  have secondTail : tail[offset]? = some b := by
    change (xs.drop (i + 1))[offset]? = some b
    rw [List.getElem?_drop, addr]
    exact second
  let mid := tail.take offset
  let post := tail.drop (offset + 1)
  have firstSplit : xs = pre ++ (a :: tail) := (splitLookup xs i a first).1
  have secondSplit : tail = mid ++ (b :: post) :=
    (splitLookup tail offset b secondTail).1
  have preLen : pre.length = i := (splitLookup xs i a first).2
  have midLen : mid.length = offset := (splitLookup tail offset b secondTail).2
  have secondPrefixLen : (pre ++ ([a] ++ mid)).length = j := by
    simp only [List.length_append, List.length_cons, List.length_nil, preLen, midLen] <;> omega
  refine ⟨pre, mid, post, ?_, preLen, secondPrefixLen, midLen⟩
  calc
    xs = pre ++ (a :: tail) := firstSplit
    _ = pre ++ (a :: (mid ++ (b :: post))) := congrArg (fun l => pre ++ (a :: l)) secondSplit
    _ = (pre ++ ([a] ++ mid)) ++ ([b] ++ post) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]

end PEqualNP.Outside.V_meta_95667__k8_aux.ListTwoPositions

namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedReadLocal

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_95667__k8_aux.Helpers
open PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.ReadOnceFormula
open PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedUniqueRead
open PEqualNP.Outside.V_meta_95667__k8_aux.ListTwoPositions

abbrev AddressRead (n : Nat) (gs : List Gate) (a b : Nat) : Prop :=
  ∃ s : Bool, SignedRead n gs (a, true) (b, s)

private theorem address_read_lt {n : Nat} {gs : List Gate} (clean : CleanL n gs)
    {a b : Nat} (edge : AddressRead n gs a b) : a < b := by
  obtain ⟨_, step⟩ := edge
  exact signed_read_address_lt clean step

private theorem address_read_target_gate {n : Nat} {gs : List Gate}
    {a b : Nat} (edge : AddressRead n gs a b) : n ≤ b := by
  obtain ⟨_, p, _, _, _, addr⟩ := edge
  have hb : b = n + p := congrArg Prod.fst addr
  omega

private theorem two_reader_positions {gs : List Gate} {p q a : Nat} {g h : Gate}
    (order : p < q) (pg : gs[p]? = some g) (qh : gs[q]? = some h)
    (gm : a ∈ g.inputs) (hm : a ∈ h.inputs) : 2 ≤ (gs.flatMap Gate.inputs).count a := by
  obtain ⟨pre, mid, post, split, _, _, _⟩ := splitAtTwoLookups gs p q g h order pg qh
  have cg := List.count_pos_iff.mpr gm
  have ch := List.count_pos_iff.mpr hm
  rw [split]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
  omega

private theorem address_read_unique {n : Nat} {gs : List Gate} {a b c : Nat}
    (once : (gs.flatMap Gate.inputs).count a ≤ 1)
    (left : AddressRead n gs a b) (right : AddressRead n gs a c) : b = c := by
  obtain ⟨_, p, g, pg, gm, eb⟩ := left
  obtain ⟨_, q, h, qh, hm, ec⟩ := right
  change a ∈ g.inputs at gm
  change a ∈ h.inputs at hm
  have bp : b = n + p := congrArg Prod.fst eb
  have cq : c = n + q := congrArg Prod.fst ec
  rcases lt_trichotomy p q with order | same | reverse
  · have tooMany := two_reader_positions order pg qh gm hm
    omega
  · omega
  · have tooMany := two_reader_positions reverse qh pg hm gm
    omega

private theorem input_edge {n : Nat} {gs : List Gate} {p a : Nat} {g : Gate}
    (atGate : gs[p]? = some g) (member : a ∈ g.inputs) :
    AddressRead n gs a (n + p) := by
  refine ⟨propagateDirection g.op true, ?_⟩
  exact ⟨p, g, atGate, member, rfl⟩

abbrev AddressPath (n : Nat) (gs : List Gate) :=
  Relation.ReflTransGen (AddressRead n gs)

private theorem address_path_le {n : Nat} {gs : List Gate} (clean : CleanL n gs)
    {a b : Nat} (path : AddressPath n gs a b) : a ≤ b := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ edge ih => exact le_trans ih (le_of_lt (address_read_lt clean edge))

private theorem address_path_raw_or_gate {n : Nat} {gs : List Gate} {raw b : Nat}
    (path : AddressPath n gs raw b) : b = raw ∨ n ≤ b := by
  induction path with
  | refl => exact Or.inl rfl
  | tail _ edge _ => exact Or.inr (address_read_target_gate edge)

private theorem predecessor_bounded {n : Nat} {gs : List Gate} (clean : CleanL n gs)
    (pivot cap : Nat)
    (once : ∀ a, AddressPath n gs pivot a → a < cap → (gs.flatMap Gate.inputs).count a ≤ 1)
    (fuel : Nat) :
    ∀ source a b target : Nat, AddressPath n gs pivot source →
      target ≤ cap → target ≤ source + fuel →
      AddressPath n gs source a → AddressRead n gs a target →
      AddressPath n gs source b → AddressRead n gs b target → a = b := by
  induction fuel with
  | zero =>
    intro source a b target _ _ bound pathA edgeA _ _
    have low := address_path_le clean pathA
    have high := address_read_lt clean edgeA
    omega
  | succ fuel ih =>
    intro source a b target fromPivot targetBound bound pathA edgeA pathB edgeB
    have toA := address_path_le clean pathA
    have toTarget := address_read_lt clean edgeA
    have sourceOnce := once source fromPivot (by omega)
    rcases Relation.ReflTransGen.cases_head pathA with sameA | ⟨nextA, firstA, restA⟩
    · subst a
      rcases Relation.ReflTransGen.cases_head pathB with sameB | ⟨nextB, firstB, restB⟩
      · exact sameB
      · have nextEq := address_read_unique sourceOnce edgeA firstB
        have low := address_path_le clean restB
        have high := address_read_lt clean edgeB
        omega
    · have forward := address_read_lt clean firstA
      rcases Relation.ReflTransGen.cases_head pathB with sameB | ⟨nextB, firstB, restB⟩
      · subst b
        have nextEq := address_read_unique sourceOnce firstA edgeB
        have low := address_path_le clean restA
        have high := address_read_lt clean edgeA
        omega
      · have nextEq := address_read_unique sourceOnce firstA firstB
        subst nextB
        exact ih nextA a b target (fromPivot.tail firstA) targetBound (by omega)
          restA edgeA restB edgeB

private theorem unique_predecessor {n : Nat} {gs : List Gate} (clean : CleanL n gs)
    {pivot a b target cap : Nat}
    (once : ∀ w, AddressPath n gs pivot w → w < cap → (gs.flatMap Gate.inputs).count w ≤ 1)
    (targetBound : target ≤ cap)
    (pathA : AddressPath n gs pivot a) (edgeA : AddressRead n gs a target)
    (pathB : AddressPath n gs pivot b) (edgeB : AddressRead n gs b target) : a = b :=
  predecessor_bounded clean pivot cap once target pivot a b target .refl targetBound (by omega)
    pathA edgeA pathB edgeB

private theorem positive_summand (weight : Nat → Nat) (xs : List Nat)
    (positive : 0 < (xs.map weight).sum) :
    ∃ a ∈ xs, 0 < weight a := by
  induction xs with
  | nil => simp at positive
  | cons a rest ih =>
    by_cases h : 0 < weight a
    · exact ⟨a, by simp, h⟩
    · have positiveRest : 0 < (rest.map weight).sum := by
        simp only [List.map_cons, List.sum_cons] at positive
        omega
      obtain ⟨b, member, hb⟩ := ih positiveRest
      exact ⟨b, List.mem_cons_of_mem _ member, hb⟩

private theorem positive_weight_has_path {n : Nat} {gs : List Gate} (clean : CleanL n gs)
    (pivot : Fin n) (weight : Nat → Nat)
    (rawWeight : ∀ w < n, weight w = if w = pivot.val then 1 else 0)
    (gateWeight : ∀ p g, gs[p]? = some g → weight (n + p) = (g.inputs.map weight).sum) :
    ∀ w, w < n + gs.length → 0 < weight w → AddressPath n gs pivot.val w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro valid positive
    by_cases raw : w < n
    · rw [rawWeight w raw] at positive
      by_cases same : w = pivot.val
      · subst w
        exact Relation.ReflTransGen.refl
      · simp [same] at positive
    · obtain ⟨p, rfl⟩ : ∃ p, w = n + p := ⟨w - n, by omega⟩
      have pos : p < gs.length := by omega
      let g := gs[p]
      have atGate : gs[p]? = some g := List.getElem?_eq_getElem pos
      rw [gateWeight p g atGate] at positive
      obtain ⟨a, member, ha⟩ := positive_summand weight g.inputs positive
      have earlier := (clean p g atGate).lt a member
      exact Relation.ReflTransGen.tail (ih a earlier (by omega) ha) (input_edge atGate member)

theorem clean_path_reads_weights_le_one {n : Nat} {gs : List Gate}
    (clean : CleanL n gs) (pivot : Fin n) (cap : Nat)
    (once : ∀ a, AddressPath n gs pivot.val a → a < cap → (gs.flatMap Gate.inputs).count a ≤ 1)
    (weight : Nat → Nat)
    (rawWeight : ∀ w < n, weight w = if w = pivot.val then 1 else 0)
    (gateWeight : ∀ p g, gs[p]? = some g → weight (n + p) = (g.inputs.map weight).sum) :
    ∀ w, w < n + gs.length → w ≤ cap → weight w ≤ 1 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro valid bound
    by_cases raw : w < n
    · rw [rawWeight w raw]
      split <;> omega
    · obtain ⟨p, rfl⟩ : ∃ p, w = n + p := ⟨w - n, by omega⟩
      have pos : p < gs.length := by omega
      let g := gs[p]
      have atGate : gs[p]? = some g := List.getElem?_eq_getElem pos
      rw [gateWeight p g atGate]
      rcases clean p g atGate with ⟨_, a, earlier, inputs⟩ | ⟨_, a, b, ha, hb, inputs⟩
      · simpa [inputs] using ih a earlier (by omega) (by omega)
      · simp only [inputs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have aLe := ih a ha (by omega) (by omega)
        have bLe := ih b hb (by omega) (by omega)
        by_contra! greater
        have aMem : a ∈ g.inputs := by simp [inputs]
        have bMem : b ∈ g.inputs := by simp [inputs]
        have path := positive_weight_has_path clean pivot weight rawWeight gateWeight
        have pathA := path a (by omega) (by omega)
        have pathB := path b (by omega) (by omega)
        have eq : a = b := unique_predecessor clean once bound
          pathA (input_edge atGate aMem) pathB (input_edge atGate bMem)
        have gsMem : g ∈ gs := List.mem_of_getElem? atGate
        have singleton : List.Sublist [g] gs := List.singleton_sublist.mpr gsMem
        have inputsSub : List.Sublist g.inputs (gs.flatMap Gate.inputs) := by
          simpa using singleton.flatMap Gate.inputs
        have readCount := (List.Sublist.count_le a inputsSub).trans (once a pathA (by omega))
        rw [inputs, ← eq] at readCount
        simp at readCount

theorem clean_raw_and_gate_reads_weights_le_one {n : Nat} {gs : List Gate}
    (clean : CleanL n gs) (pivot : Fin n)
    (once : ∀ a, (a = pivot.val ∨ n ≤ a) → (gs.flatMap Gate.inputs).count a ≤ 1)
    (weight : Nat → Nat)
    (rawWeight : ∀ w < n, weight w = if w = pivot.val then 1 else 0)
    (gateWeight : ∀ p g, gs[p]? = some g → weight (n + p) = (g.inputs.map weight).sum) :
    ∀ w, w < n + gs.length → weight w ≤ 1 := by
  intro w valid
  exact clean_path_reads_weights_le_one clean pivot w
    (fun a path _ => once a (address_path_raw_or_gate path)) weight rawWeight gateWeight w valid le_rfl

theorem clean_wireFormula_occurrences_le_one_on_path {n : Nat} {gs : List Gate}
    (clean : CleanL n gs) (fallback chosen : Fin n) (w : Nat) (valid : w < n + gs.length)
    (once : ∀ a, AddressPath n gs chosen.val a → a < w → (gs.flatMap Gate.inputs).count a ≤ 1) :
    occurrences chosen (wireFormula fallback gs w) ≤ 1 := by
  let weight : Nat → Nat := fun addr => occurrences chosen (wireFormula fallback gs addr)
  have rawWeight (addr : Nat) (inside : addr < n) :
      weight addr = if addr = chosen.val then 1 else 0 := by
    change occurrences chosen (wireFormula fallback gs addr) = _
    rw [wireFormula_count_input fallback gs chosen ⟨addr, inside⟩]
    by_cases eq : addr = chosen.val
    · have same : (⟨addr, inside⟩ : Fin n) = chosen := Fin.ext eq
      simp [eq]
    · have different : (⟨addr, inside⟩ : Fin n) ≠ chosen :=
        fun same => eq (congrArg Fin.val same)
      simp [different, eq]
  have gateWeight (p : Nat) (g : Gate) (atGate : gs[p]? = some g) :
      weight (n + p) = (g.inputs.map weight).sum :=
    wireFormula_count_gate fallback clean chosen atGate
  exact clean_path_reads_weights_le_one clean chosen w once weight rawWeight gateWeight w valid le_rfl

theorem clean_wireFormula_occurrences_le_one_of_raw_and_gates {n : Nat} {gs : List Gate}
    (clean : CleanL n gs) (fallback chosen : Fin n)
    (once : ∀ a, (a = chosen.val ∨ n ≤ a) → (gs.flatMap Gate.inputs).count a ≤ 1)
    (w : Nat) (valid : w < n + gs.length) :
    occurrences chosen (wireFormula fallback gs w) ≤ 1 :=
  clean_wireFormula_occurrences_le_one_on_path clean fallback chosen w valid
    (fun a path _ => once a (address_path_raw_or_gate path))

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedReadLocal
namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.DMFixedPair

open PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.ReadOnceFormula

def withPair {n : Nat} (base : Fin n → Bool) (i j : Fin n) (a b : Bool) : Fin n → Bool :=
  fun k => if k = i then a else if k = j then b else base k

def HasProjection {n : Nat} (F : DMFormula n) (i j : Fin n) (op : Bool → Bool → Bool) : Prop :=
  ∃ base : Fin n → Bool, ∀ a b : Bool, F.eval (withPair base i j a b) = op a b

def HasAndProjection {n : Nat} (F : DMFormula n) (i j : Fin n) : Prop :=
  HasProjection F i j (· && ·)

def HasOrProjection {n : Nat} (F : DMFormula n) (i j : Fin n) : Prop :=
  HasProjection F i j (· || ·)

theorem eval_eq_of_agree_on_occurrences {n : Nat} (p : DMFormula n) {x y : Fin n → Bool}
    (h : ∀ k, 0 < occurrences k p → x k = y k) : p.eval x = p.eval y := by
  induction p with
  | lit k s =>
    have e := h k (by simp [occurrences])
    simp [DMFormula.eval, e]
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [DMFormula.eval]
    rw [ihp (fun k hk => h k (by simp only [occurrences]; omega)),
      ihq (fun k hk => h k (by simp only [occurrences]; omega))]

private theorem ignores_first {n : Nat} (F : DMFormula n) (base : Fin n → Bool) (i j : Fin n)
    (missing : occurrences i F = 0) (a a' b : Bool) :
    F.eval (withPair base i j a b) = F.eval (withPair base i j a' b) := by
  apply eval_eq_of_agree_on_occurrences
  intro k hk
  have different : k ≠ i := by rintro rfl; omega
  simp [withPair, different]

private theorem ignores_second {n : Nat} (F : DMFormula n) (base : Fin n → Bool) (i j : Fin n)
    (missing : occurrences j F = 0) (a b b' : Bool) :
    F.eval (withPair base i j a b) = F.eval (withPair base i j a b') := by
  apply eval_eq_of_agree_on_occurrences
  intro k hk
  have different : k ≠ j := by rintro rfl; omega
  simp [withPair, different]

private def gateValue (isAnd a b : Bool) : Bool :=
  if isAnd then a && b else a || b

private theorem gateValue_comm (isAnd a b : Bool) :
    gateValue isAnd a b = gateValue isAnd b a := by
  cases isAnd <;> simp [gateValue, Bool.and_comm, Bool.or_comm]

private theorem and_true_parts (a b : Bool) (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem or_false_parts (a b : Bool) (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a <;> cases b <;> simp_all

private theorem projection_to_left {n : Nat} (F L R : DMFormula n) (isAnd : Bool) (i j : Fin n)
    (evaluates : ∀ x, F.eval x = gateValue isAnd (L.eval x) (R.eval x))
    (hi : occurrences i R = 0) (hj : occurrences j R = 0)
    (op : Bool → Bool → Bool) (lowValue : op false false = false) (highValue : op true true = true)
    (projects : HasProjection F i j op) : HasProjection L i j op := by
  obtain ⟨base, truth⟩ := projects
  have fixed (a b c d : Bool) :
      R.eval (withPair base i j a b) = R.eval (withPair base i j c d) :=
    (ignores_first R base i j hi a c b).trans (ignores_second R base i j hj c b d)
  refine ⟨base, ?_⟩
  intro a b
  cases isAnd
  · have low := truth false false
    rw [evaluates, lowValue] at low
    have neutral := (or_false_parts _ _ (by simpa [gateValue] using low)).2
    simpa [evaluates, gateValue, fixed a b false false, neutral] using truth a b
  · have high := truth true true
    rw [evaluates, highValue] at high
    have neutral := (and_true_parts _ _ (by simpa [gateValue] using high)).2
    simpa [evaluates, gateValue, fixed a b true true, neutral] using truth a b

private theorem no_cross_opposite {n : Nat} (F L R : DMFormula n) (isAnd : Bool) (i j : Fin n)
    (evaluates : ∀ x, F.eval x = gateValue isAnd (L.eval x) (R.eval x))
    (leftMissing : occurrences j L = 0) (rightMissing : occurrences i R = 0)
    (projects : HasProjection F i j (gateValue (!isAnd))) : False := by
  obtain ⟨base, truth⟩ := projects
  cases isAnd
  · have off10 : (L.eval (withPair base i j true false) || R.eval (withPair base i j true false)) = false := by
      simpa [evaluates, gateValue] using truth true false
    have off01 : (L.eval (withPair base i j false true) || R.eval (withPair base i j false true)) = false := by
      simpa [evaluates, gateValue] using truth false true
    have offL := (or_false_parts _ _ off10).1
    have offR := (or_false_parts _ _ off01).2
    have on11 : (L.eval (withPair base i j true true) || R.eval (withPair base i j true true)) = true := by
      simpa [evaluates, gateValue] using truth true true
    rw [ignores_second L base i j leftMissing true true false,
      ignores_first R base i j rightMissing true false true, offL, offR] at on11
    cases on11
  · have on01 : (L.eval (withPair base i j false true) && R.eval (withPair base i j false true)) = true := by
      simpa [evaluates, gateValue] using truth false true
    have on10 : (L.eval (withPair base i j true false) && R.eval (withPair base i j true false)) = true := by
      simpa [evaluates, gateValue] using truth true false
    have onL := (and_true_parts _ _ on01).1
    have onR := (and_true_parts _ _ on10).2
    have off00 : (L.eval (withPair base i j false false) && R.eval (withPair base i j false false)) = false := by
      simpa [evaluates, gateValue] using truth false false
    rw [ignores_second L base i j leftMissing false false true,
      ignores_first R base i j rightMissing false true false, onL, onR] at off00
    cases off00

private theorem both_projections_to_left {n : Nat} (F L R : DMFormula n) (isAnd : Bool) (i j : Fin n)
    (evaluates : ∀ x, F.eval x = gateValue isAnd (L.eval x) (R.eval x))
    (hi : occurrences i R = 0) (hj : occurrences j R = 0)
    (h : HasAndProjection F i j ∧ HasOrProjection F i j) :
    HasAndProjection L i j ∧ HasOrProjection L i j :=
  ⟨projection_to_left F L R isAnd i j evaluates hi hj (· && ·) rfl rfl h.1,
   projection_to_left F L R isAnd i j evaluates hi hj (· || ·) rfl rfl h.2⟩

private theorem opposite_projection {n : Nat} (F : DMFormula n) (i j : Fin n) (isAnd : Bool)
    (h : HasAndProjection F i j ∧ HasOrProjection F i j) :
    HasProjection F i j (gateValue (!isAnd)) := by
  cases isAnd
  · exact h.1
  · exact h.2

private theorem split_one {a b : Nat} (h : a + b = 1) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega

private theorem combine_no_both {n : Nat} (F L R : DMFormula n) (isAnd : Bool) (i j : Fin n)
    (evaluates : ∀ x, F.eval x = gateValue isAnd (L.eval x) (R.eval x))
    (counts : ∀ k, occurrences k F = occurrences k L + occurrences k R)
    (leftIH : occurrences i L = 1 → occurrences j L = 1 → ¬ (HasAndProjection L i j ∧ HasOrProjection L i j))
    (rightIH : occurrences i R = 1 → occurrences j R = 1 → ¬ (HasAndProjection R i j ∧ HasOrProjection R i j))
    (hi : occurrences i F = 1) (hj : occurrences j F = 1) :
    ¬ (HasAndProjection F i j ∧ HasOrProjection F i j) := by
  intro h
  have swapped (x : Fin n → Bool) : F.eval x = gateValue isAnd (R.eval x) (L.eval x) :=
    (evaluates x).trans (gateValue_comm _ _ _)
  rcases split_one ((counts i).symm.trans hi) with ⟨li, ri⟩ | ⟨li, ri⟩ <;>
    rcases split_one ((counts j).symm.trans hj) with ⟨lj, rj⟩ | ⟨lj, rj⟩
  · exact leftIH li lj (both_projections_to_left F L R isAnd i j evaluates ri rj h)
  · exact no_cross_opposite F L R isAnd i j evaluates lj ri (opposite_projection F i j isAnd h)
  · exact no_cross_opposite F R L isAnd i j swapped rj li (opposite_projection F i j isAnd h)
  · exact rightIH ri rj (both_projections_to_left F R L isAnd i j swapped li lj h)

theorem not_and_or_projections_of_single_occurrences {n : Nat} (F : DMFormula n) (i j : Fin n)
    (different : i ≠ j) : occurrences i F = 1 → occurrences j F = 1 →
    ¬ (HasAndProjection F i j ∧ HasOrProjection F i j) := by
  induction F with
  | lit k polarity =>
    intro hi hj _
    have ki : k = i := by
      by_contra h
      simp [occurrences, h] at hi
    have kj : k = j := by
      by_contra h
      simp [occurrences, h] at hj
    exact different (ki.symm.trans kj)
  | and L R ihL ihR =>
    exact combine_no_both (.and L R) L R true i j (fun _ => rfl) (fun _ => rfl) ihL ihR
  | or L R ihL ihR =>
    exact combine_no_both (.or L R) L R false i j (fun _ => rfl) (fun _ => rfl) ihL ihR

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.DMFixedPair
namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.CircuitReadSurplus

open PEqualNP.CircuitLowerBounds

def operandReads (gates : List Gate) : List Nat :=
  gates.flatMap Gate.inputs

def isNot (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

def nonNotCount (gates : List Gate) : Nat :=
  (gates.filter fun g => !(isNot g.op)).length

def usedRawCount (n : Nat) (gates : List Gate) : Nat :=
  ((operandReads gates).toFinset.filter fun w => w < n).card

def excessReads (gates : List Gate) : Nat :=
  (operandReads gates).length - (operandReads gates).toFinset.card

private theorem operandReads_length (gates : List Gate)
    (arity : ∀ g ∈ gates, g.inputs.length = if isNot g.op then 1 else 2) :
    (operandReads gates).length = gates.length + nonNotCount gates := by
  induction gates with
  | nil => simp [operandReads, nonNotCount]
  | cons g tail ih =>
    have hg := arity g (by simp)
    have ht : ∀ a ∈ tail, a.inputs.length = if isNot a.op then 1 else 2 := by
      intro a ha
      exact arity a (by simp [ha])
    have hlen := ih ht
    simp only [operandReads, List.flatMap_cons, List.length_append] at hlen ⊢
    cases hop : g.op <;>
      simp [nonNotCount, isNot, hop] at hg hlen ⊢ <;> omega

theorem excessReads_add_usedRawCount (n : Nat) (C : Circuit)
    (nonempty : C.gates ≠ [])
    (lastOutput : C.output = n + C.gates.length - 1)
    (arity : ∀ g ∈ C.gates, g.inputs.length = if isNot g.op then 1 else 2)
    (backward : ∀ (j : Fin C.gates.length) (w : Nat),
      w ∈ (C.gates.get j).inputs → w < n + j.val)
    (readEarlier : ∀ w : Nat, n ≤ w → w < C.output → w ∈ operandReads C.gates) :
    excessReads C.gates + usedRawCount n C.gates = nonNotCount C.gates + 1 := by
  let reads := (operandReads C.gates).toFinset
  have belowOutput : ∀ w ∈ operandReads C.gates, w < C.output := by
    intro w hw
    rcases List.mem_flatMap.mp hw with ⟨g, hg, hread⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
    have hj := backward j w hread
    have hslot := j.isLt
    omega
  have hInterval : reads.filter (fun w => ¬ w < n) = Finset.Ico n C.output := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hw, hn⟩
      have hm : w ∈ operandReads C.gates := by simpa [reads] using hw
      exact ⟨by omega, belowOutput w hm⟩
    · rintro ⟨hn, ho⟩
      exact ⟨by simpa [reads] using readEarlier w hn ho, by omega⟩
  have hSplit := Finset.card_filter_add_card_filter_not (s := reads) (fun w => w < n)
  rw [hInterval, Nat.card_Ico] at hSplit
  have hLen := operandReads_length C.gates arity
  have hCard : reads.card ≤ (operandReads C.gates).length := List.toFinset_card_le _
  have hPositive : 0 < C.gates.length := List.length_pos_iff.mpr nonempty
  change (operandReads C.gates).length - reads.card +
    (reads.filter fun w => w < n).card = nonNotCount C.gates + 1
  omega

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.CircuitReadSurplus
namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedNormalization
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.CircuitReadSurplus
def liveBank (C : Circuit) (n j : Nat) : Finset Nat :=
  (Finset.range (n + j)).filter fun w => w = C.output ∨ w ∈ operandReads (C.gates.drop j)

@[simp] theorem mem_liveBank {C : Circuit} {n j w : Nat} :
    w ∈ liveBank C n j ↔ w < n + j ∧
      (w = C.output ∨ w ∈ operandReads (C.gates.drop j)) := by
  simp [liveBank]
end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedNormalization
namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedNormalization

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.CircuitReadSurplus

def Essential (n : Nat) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

private def addWire (xs : List Bool) (g : Gate) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]

private theorem getD_append_same {xs ys : List Bool} (len : xs.length = ys.length)
    (b : Bool) (w : Nat) (same : xs.getD w false = ys.getD w false) :
    (xs ++ [b]).getD w false = (ys ++ [b]).getD w false := by
  by_cases before : w < xs.length
  · rw [List.getD_append _ _ _ _ before, List.getD_append _ _ _ _ (by omega), same]
  · rw [List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega), len]

private theorem suffix_agree (gs : List Gate) (out : Nat) (xs ys : List Bool)
    (len : xs.length = ys.length)
    (agree : ∀ w, (w = out ∨ w ∈ operandReads gs) →
      xs.getD w false = ys.getD w false) :
    (gs.foldl addWire xs).getD out false = (gs.foldl addWire ys).getD out false := by
  induction gs generalizing xs ys with
  | nil => exact agree out (Or.inl rfl)
  | cons g rest ih =>
    have readSame :
        g.inputs.map (fun w => xs.getD w false) = g.inputs.map (fun w => ys.getD w false) := by
      apply List.map_congr_left
      intro w hw
      exact agree w (Or.inr (by simp [operandReads, hw]))
    simp only [List.foldl_cons, addWire]
    rw [← readSame]
    apply ih _ _ (by simp [len])
    intro w h
    have same := agree w (h.imp_right (by
      intro h
      change w ∈ g.inputs ++ operandReads rest
      exact List.mem_append.mpr (Or.inr h)))
    exact getD_append_same len _ w same

theorem eval_agree_on_reads (C : Circuit) (xs ys : List Bool)
    (len : xs.length = ys.length)
    (agree : ∀ w, (w = C.output ∨ w ∈ operandReads C.gates) →
      xs.getD w false = ys.getD w false) :
    C.eval xs = C.eval ys :=
  suffix_agree C.gates C.output xs ys len agree

private theorem getD_ofFn_agree_except {n : Nat} {x y : Fin n → Bool} {i : Fin n}
    (agree : ∀ j, j ≠ i → x j = y j) {w : Nat} (different : w ≠ i.val) :
    (List.ofFn x).getD w false = (List.ofFn y).getD w false := by
  by_cases inside : w < n
  · rw [List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa)]
    simp only [List.getElem_ofFn]
    exact agree ⟨w, inside⟩ (fun h => different (congrArg Fin.val h))
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]

theorem raw_live_of_essential (C : Circuit) (n : Nat) (f : (Fin n → Bool) → Bool)
    (essential : Essential n f) (evaluates : ∀ x, C.eval (List.ofFn x) = f x)
    (i : Fin n) : i.val = C.output ∨ i.val ∈ operandReads C.gates := by
  by_contra absent
  obtain ⟨x, y, agree, different⟩ := essential i
  apply different
  rw [← evaluates x, ← evaluates y]
  apply eval_agree_on_reads C _ _ (by simp)
  intro w used
  exact getD_ofFn_agree_except agree (fun eq => absent (eq ▸ used))

theorem liveBank_start_of_essential (C : Circuit) (n : Nat) (f : (Fin n → Bool) → Bool)
    (essential : Essential n f) (evaluates : ∀ x, C.eval (List.ofFn x) = f x) :
    liveBank C n 0 = Finset.range n := by
  ext w
  simp only [mem_liveBank, Nat.add_zero, List.drop_zero, Finset.mem_range]
  exact ⟨And.left, fun h => ⟨h, raw_live_of_essential C n f essential evaluates ⟨w, h⟩⟩⟩

private theorem fold_getD_of_raw (gs : List Gate) (xs : List Bool) (w : Nat)
    (inside : w < xs.length) : (gs.foldl addWire xs).getD w false = xs.getD w false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons, addWire]
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ inside]

theorem eval_eq_raw {C : Circuit} {xs : List Bool} (inside : C.output < xs.length) :
    C.eval xs = xs.getD C.output false :=
  fold_getD_of_raw C.gates xs C.output inside

theorem output_not_raw_of_essential (C : Circuit) (n : Nat) (two : 2 ≤ n)
    (f : (Fin n → Bool) → Bool) (essential : Essential n f)
    (evaluates : ∀ x, C.eval (List.ofFn x) = f x) : n ≤ C.output := by
  by_contra outside
  have inside : C.output < n := Nat.lt_of_not_ge outside
  obtain ⟨i, alternate⟩ : ∃ i : Fin n, i.val ≠ C.output := by
    by_cases zero : C.output = 0
    · exact ⟨⟨1, by omega⟩, by simp [zero]⟩
    · exact ⟨⟨0, by omega⟩, fun eq => zero eq.symm⟩
  obtain ⟨x, y, agree, different⟩ := essential i
  apply different
  rw [← evaluates x, ← evaluates y,
    eval_eq_raw (by simpa using inside), eval_eq_raw (by simpa using inside)]
  exact getD_ofFn_agree_except agree alternate.symm

theorem reads_raw_of_essential (C : Circuit) (n : Nat) (two : 2 ≤ n)
    (f : (Fin n → Bool) → Bool) (essential : Essential n f)
    (evaluates : ∀ x, C.eval (List.ofFn x) = f x) :
    ∀ i : Fin n, i.val ∈ operandReads C.gates := by
  intro i
  have out := output_not_raw_of_essential C n two f essential evaluates
  exact (raw_live_of_essential C n f essential evaluates i).resolve_left (by
    have := i.isLt
    omega)

private theorem fold_length (gs : List Gate) (xs : List Bool) :
    (gs.foldl addWire xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, ih, addWire, List.length_append, List.length_nil,
      List.length_cons]
    omega

theorem wires_length (C : Circuit) (xs : List Bool) :
    (C.wires xs).length = xs.length + C.gates.length :=
  fold_length C.gates xs

theorem output_valid_of_essential (C : Circuit) (n : Nat) (nonzero : 0 < n)
    (f : (Fin n → Bool) → Bool) (essential : Essential n f)
    (evaluates : ∀ x, C.eval (List.ofFn x) = f x) : C.output < n + C.gates.length := by
  by_contra invalid
  obtain ⟨x, y, _, diff⟩ := essential ⟨0, nonzero⟩
  have empty (z : Fin n → Bool) : C.eval (List.ofFn z) = false := by
    unfold Circuit.eval
    apply List.getD_eq_default
    simpa [wires_length] using Nat.le_of_not_gt invalid
  apply diff
  rw [← evaluates x, ← evaluates y, empty x, empty y]

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedNormalization
namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedNormalization
open PEqualNP.CircuitLowerBounds

def isNotOp : GateOp → Bool
  | .not => true
  | _ => false

def isNot (g : Gate) : Bool := isNotOp g.op

def notCount (gs : List Gate) : Nat := gs.countP isNot

@[simp] theorem isNot_true {g : Gate} : isNot g = true ↔ g.op = GateOp.not := by
  cases g with
  | mk op inputs => cases op <;> simp [isNot, isNotOp]

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedNormalization

namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.CircuitReadSurplus

open scoped BigOperators

theorem sum_count_sub_one (reads : List Nat) :
    (∑ w ∈ reads.toFinset, (reads.count w - 1)) =
      reads.length - reads.toFinset.card := by
  have same : (∑ w ∈ reads.toFinset, ((reads.count w - 1) + 1)) =
      ∑ w ∈ reads.toFinset, reads.count w := by
    apply Finset.sum_congr rfl
    intro w hw
    have pos := List.count_pos_iff.mpr (List.mem_toFinset.mp hw)
    omega
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, List.sum_toFinset_count_eq_length] at same
  omega

theorem count_excess_budget (reads : List Nat) (selected : Finset Nat)
    (present : selected ⊆ reads.toFinset) :
    (∑ w ∈ selected, (reads.count w - 1)) ≤ reads.length - reads.toFinset.card := by
  rw [← sum_count_sub_one]
  exact Finset.sum_le_sum_of_subset present

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.CircuitReadSurplus
namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.V_meta_95667__k8_aux.Helpers
open PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.CircuitReadSurplus

private theorem partition_gate_counts (gs : List Gate) :
    nonNotCount gs + notCount gs = gs.length := by
  induction gs with
  | nil => simp [nonNotCount, notCount]
  | cons g rest ih =>
    cases op : g.op <;>
      simp [nonNotCount, CircuitReadSurplus.isNot, notCount,
        SignedNormalization.isNot, isNotOp, op] at ih ⊢ <;> omega

theorem exact_read_not_budget (C : Circuit) (n : Nat)
    (nonempty : C.gates ≠ []) (last : C.output + 1 = n + C.gates.length)
    (shape : ∀ j : Fin C.gates.length, CleanGate (n + j.val) (C.gates.get j))
    (liveRead : ∀ j : Fin C.gates.length, j.val + 1 < C.gates.length →
      ∃ k : Fin C.gates.length, j.val < k.val ∧ n + j.val ∈ (C.gates.get k).inputs)
    (raw : ∀ i : Fin n, i.val ∈ operandReads C.gates) :
    excessReads C.gates + notCount C.gates + n = C.gates.length + 1 := by
  have lastOutput : C.output = n + C.gates.length - 1 := by omega
  have arity (g : Gate) (m : g ∈ C.gates) :
      g.inputs.length = if CircuitReadSurplus.isNot g.op then 1 else 2 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp m
    rcases shape j with ⟨op, a, _, ins⟩ | ⟨op, a, b, _, _, ins⟩
    · rw [ins, op]
      simp [CircuitReadSurplus.isNot]
    · rcases op with op | op <;> rw [ins, op] <;> simp [CircuitReadSurplus.isNot]
  have readEarlier (w : Nat) (rawBound : n ≤ w) (beforeOutput : w < C.output) :
      w ∈ operandReads C.gates := by
    let j : Fin C.gates.length := ⟨w - n, by omega⟩
    have idx : n + j.val = w := by dsimp [j]; omega
    have notLast : j.val + 1 < C.gates.length := by dsimp [j]; omega
    obtain ⟨k, _, uses⟩ := liveRead j notLast
    exact List.mem_flatMap.mpr ⟨C.gates.get k, List.get_mem _ _, by simpa only [idx] using uses⟩
  have usedRaw : usedRawCount n C.gates = n := by
    have support :
        (operandReads C.gates).toFinset.filter (fun w => w < n) = Finset.range n := by
      ext w
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨raw ⟨w, h⟩, h⟩⟩
    simp [usedRawCount, support]
  have count := excessReads_add_usedRawCount n C nonempty lastOutput arity
    (fun j => (shape j).lt) readEarlier
  rw [usedRaw] at count
  have partition := partition_gate_counts C.gates
  omega

theorem positive_not_count (gs : List Gate) {g : Gate} (m : g ∈ gs) (op : g.op = .not) :
    0 < notCount gs :=
  List.countP_pos_iff.mpr ⟨g, m, SignedNormalization.isNot_true.mpr op⟩

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.SignedNormalization
namespace PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.FirstForkBounds

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open CircuitReadSurplus SignedNormalization

theorem normalized_essential_circuit {n s : Nat} {f : (Fin n → Bool) → Bool}
    (two : 2 ≤ n) (essential : Essential n f) (has : HasCircuitSize n f s) :
    ∃ C : Circuit, C.size ≤ s ∧ C.gates ≠ [] ∧
      C.output + 1 = n + C.gates.length ∧ Helpers.CleanL n C.gates ∧
      (∀ j : Fin C.gates.length, j.val + 1 < C.gates.length →
        ∃ k : Fin C.gates.length, j.val < k.val ∧ n + j.val ∈ (C.gates.get k).inputs) ∧
      ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  have nonconstant : ∃ x y, f x ≠ f y := by
    obtain ⟨x, y, _, diff⟩ := essential ⟨0, by omega⟩
    exact ⟨x, y, diff⟩
  obtain ⟨gs, o, least, small⟩ := PM3LeastCore.exists_least n f s nonconstant has
  let C : Circuit := ⟨gs, o⟩
  have computes (x : Fin n → Bool) : C.eval (List.ofFn x) = f x := least.hev x
  have internal : n ≤ o := output_not_raw_of_essential C n two f essential computes
  have valid : o < n + gs.length := output_valid_of_essential C n (by omega) f essential computes
  have last : o + 1 = n + gs.length := by
    by_contra wrong
    let p := gs.length - 1
    have existsLast : p < gs.length := by dsimp [p]; omega
    have different : o ≠ n + p := by dsimp [p]; omega
    obtain ⟨q, later, reads⟩ := least.live nonconstant p existsLast different
    have qBound := PM3LeastCore.reads_len reads
    dsimp [p] at later
    omega
  have nonempty : gs ≠ [] := by
    intro empty
    simp [empty] at valid
    omega
  refine ⟨C, small, nonempty, last, least.hcl, ?_, computes⟩
  intro j earlier
  have before : j.val + 1 < gs.length := earlier
  have different : o ≠ n + j.val := by omega
  obtain ⟨q, later, g, atGate, used⟩ := least.live nonconstant j.val j.isLt different
  obtain ⟨qBound, gateEq⟩ := List.getElem?_eq_some_iff.mp atGate
  refine ⟨⟨q, qBound⟩, later, ?_⟩
  change n + j.val ∈ gs[q].inputs
  rw [gateEq]
  exact used

end PEqualNP.Outside.V_meta_95667__k8_aux.LocalInvestigation.FirstForkBounds

namespace PEqualNP.Outside.V_meta_95667__k8_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Rel (w w' : List Bool) : Prop := w.length = w'.length ∧ ∀ i, w.getD i false = true → w'.getD i false = true

theorem getD_snoc (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false = if i < w.length then w.getD i false else if i = w.length then b else false := by
  rcases Nat.lt_or_ge i w.length with h | h
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; simp [List.getD_eq_getElem?_getD]
    · have h1 : ¬ i < w.length := by omega
      have h2 : i ≠ w.length := by omega
      simp only [h1, h2, if_false]
      rw [List.getD_eq_default]
      simp; omega

theorem eval_mono (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (w w' : List Bool) (h : Rel w w')
    (he : g.op.eval (g.inputs.map fun i => w.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] at he ⊢ <;> simp only [GateOp.eval, List.all_map, List.any_map, List.all_eq_true, List.any_eq_true, Function.comp, id] at he ⊢
  · intro i hi; exact h.2 i (he i hi)
  · obtain ⟨i, hi, hv⟩ := he; exact ⟨i, hi, h.2 i hv⟩

theorem fold_mono : ∀ (gs : List Gate), (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) →
    ∀ w w' : List Bool, Rel w w' →
    Rel (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w)
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w')
  | [], _, w, w', h => h
  | g :: gs, hg, w, w', h => by
    simp only [List.foldl_cons]
    apply fold_mono gs (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [h.1], ?_⟩
    intro i hi
    rw [getD_snoc] at hi ⊢
    rw [← h.1]
    split_ifs at hi ⊢ with h1 h2
    · exact h.2 i hi
    · exact eval_mono g (hg g (List.mem_cons_self ..)) w w' h hi


def ProbeData (truth : (Fin 7 → Bool) → Bool) (probe : Fin 7 → ℕ) : Prop := 
    ∀ i : Fin 7,
      truth (fun j => (probe i).testBit j.val) ≠
        truth (fun j => (probe i - 2 ^ i.val).testBit j.val) ∧
      ∀ j : Fin 7, j ≠ i →
        (probe i).testBit j.val = (probe i - 2 ^ i.val).testBit j.val
open LocalInvestigation
open ReadOnceFormula DMFixedPair SignedNormalization CircuitReadSurplus SignedReadLocal SignedUniqueRead
theorem complement_count (p : DMFormula 7) (i : Fin 7) :
    occurrences i (complement p) = occurrences i p := by
  induction p <;> simp_all [complement, occurrences]

theorem lowerEight (f : (Fin 7 → Bool) → Bool) (probe : Fin 7 → ℕ) (hp : ProbeData f probe)
    (h0 : f (fun _ => false) = true) (h1 : f (fun _ => true) = false)
    (i j : Fin 7) (distinct : i ≠ j)
    (bAnd bOr : Fin 7 → Bool)
    (hAnd : ∀ a b, (!(f (withPair bAnd i j a b))) = (a && b))
    (hOr : ∀ a b, (!(f (withPair bOr i j a b))) = (a || b))
    (s : ℕ) (hs : HasCircuitSize 7 f s) : 8 ≤ s := by
  by_contra! small
  have essential : Essential 7 f := fun k =>
    ⟨fun t => (probe k).testBit t.val, fun t => (probe k - 2 ^ k.val).testBit t.val,
      (hp k).2, (hp k).1⟩
  obtain ⟨C, size, nonempty, last, clean, live, hev⟩ :=
    FirstForkBounds.normalized_essential_circuit (by decide : 2 ≤ 7) essential hs
  obtain ⟨gs,out⟩ := C
  change gs.length ≤ s at size
  have fits := PM3LeastCore.clean_ok 7 gs clean
  have computes : ∀ x : Fin 7 → Bool, (⟨gs,out⟩ : Circuit).eval (List.ofFn x) = f x := hev
  have hasNot : ∃ g ∈ gs, g.op = .not := by
    by_contra hNo
    have hMono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
      intro g hg
      have h := (fits g hg).1
      change g.op = .and ∨ g.op = .or ∨ g.op = .not at h
      rcases h with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact False.elim (hNo ⟨g,hg,e⟩)
    have rel : Rel (List.ofFn (fun _ : Fin 7 => false)) (List.ofFn (fun _ : Fin 7 => true)) := by
      refine ⟨by simp, ?_⟩
      intro i h
      by_cases hi : i < 7
      · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
        rw [List.getElem_ofFn]
      · rw [List.getD_eq_default _ _ (by simp; omega)] at h
        contradiction
    have m := (fold_mono gs hMono _ _ rel).2 out
    change (⟨gs,out⟩ : Circuit).eval (List.ofFn (fun _ : Fin 7 => false)) = true →
      (⟨gs,out⟩ : Circuit).eval (List.ofFn (fun _ : Fin 7 => true)) = true at m
    rw [computes, computes, h0, h1] at m
    exact Bool.noConfusion (m rfl)

  obtain ⟨g, member, op⟩ := hasNot
  have hn := positive_not_count gs member op
  have budget := exact_read_not_budget (⟨gs,out⟩ : Circuit) 7 nonempty last
    (fun j => clean j.val _ (List.getElem?_eq_getElem j.isLt)) live
    (reads_raw_of_essential _ 7 (by decide) f essential computes)
  change excessReads gs + notCount gs + 7 = gs.length + 1 at budget
  have zero : excessReads gs = 0 := by omega
  have once (w : Nat) : (operandReads gs).count w ≤ 1 := by
    by_contra! more
    have mem := List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega : 0 < (operandReads gs).count w))
    have bound := count_excess_budget (operandReads gs) {w} (Finset.singleton_subset_iff.mpr mem)
    simp only [Finset.sum_singleton] at bound
    unfold excessReads at zero
    omega
  have valid : out < 7 + gs.length := by
    change out + 1 = 7 + gs.length at last
    omega
  let F := complement (wireFormula (0 : Fin 7) gs out)
  have evalF (x : Fin 7 → Bool) : F.eval x = !(f x) := by
    rw [show F = _ from rfl, complement_eval, wireFormula_eval _ clean _ _ valid]
    exact congrArg Bool.not (computes x)
  have each (k : Fin 7) : occurrences k F = 1 := by
    have bound := clean_wireFormula_occurrences_le_one_of_raw_and_gates clean (0 : Fin 7) k
      (fun w _ => once w) out valid
    have ub : occurrences k F ≤ 1 := (complement_count _ k).le.trans bound
    by_contra! different
    obtain ⟨x,y,agree,diff⟩ := essential k
    have same : F.eval x = F.eval y := eval_eq_of_agree_on_occurrences F (fun l pos =>
      agree l (by rintro rfl; omega))
    rw [evalF, evalF] at same
    exact diff (by simpa using congrArg Bool.not same)
  apply not_and_or_projections_of_single_occurrences F i j distinct (each i) (each j)
  exact ⟨⟨bAnd, fun a b => (evalF _).trans (hAnd a b)⟩,
    ⟨bOr, fun a b => (evalF _).trans (hOr a b)⟩⟩

def target (x : Fin 7 → Bool) : Bool := ((1229782998376845599 * 2 ^ 64 + 1229782998444217631) : ℕ).testBit (tableIndex x)
def probe (i : Fin 7) : ℕ := [5, 6, 5, 9, 17, 42, 74].getD i.val 0
def row (b : ℕ) (k : Fin 7) : Bool := b.testBit k.val
theorem probe_ok : ProbeData target probe := by unfold ProbeData; decide +kernel
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.not, [13]⟩],14⟩
theorem fits_witness : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
theorem result : HasCircuitSize 7 target 8 ∧ ∀ t, HasCircuitSize 7 target t → 8 ≤ t := by
  refine ⟨⟨witness, fits_witness, by decide, ?_⟩, lowerEight target probe probe_ok (by decide +kernel)
    (by decide +kernel) 0 2 (by decide) (row 96) (row 26) (by decide +kernel) (by decide +kernel)⟩
  decide +kernel
end PEqualNP.Outside.V_meta_95667__k8_aux
theorem PEqualNP.Outside.V_meta_95667__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((1229782998376845599 * 2 ^ 64 + 1229782998444217631) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((1229782998376845599 * 2 ^ 64 + 1229782998444217631) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := PEqualNP.Outside.V_meta_95667__k8_aux.result
