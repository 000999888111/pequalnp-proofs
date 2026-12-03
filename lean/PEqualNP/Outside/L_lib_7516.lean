import Mathlib.Tactic.Tauto
import PEqualNP.Defs

-- Exact weighted quotient for one active input on each side.
-- The representation model follows Jukna and the restriction argument uses gate elimination.
-- The local M-006 proof reuses the project's circuit extension and gate elimination arguments.

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_7516

namespace CircuitTools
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

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_ofFn {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).getD (i : ℕ) false = x i := by simp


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

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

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

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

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

namespace EdgeUpper
open PEqualNP.CircuitLowerBounds

def Bld (n : ℕ) (F : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∀ m, n ≤ m → ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length ≤ s ∧
    out < m + gs.length ∧ ∀ w : List Bool, w.length = m →
      (wiresFrom gs w).getD out false = F (fun i => w.getD i false)

theorem bld_mono {n : ℕ} {F : (Fin n → Bool) → Bool} {s s' : ℕ} (h : Bld n F s) (hs : s ≤ s') :
    Bld n F s' := by
  intro m hm
  obtain ⟨gs, out, ok, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, le_trans len hs, ho, ev⟩

theorem bld_congr {n : ℕ} {F H : (Fin n → Bool) → Bool} {s : ℕ} (h : Bld n F s)
    (e : ∀ x, F x = H x) : Bld n H s := by
  intro m hm
  obtain ⟨gs, out, ok, len, ho, ev⟩ := h m hm
  exact ⟨gs, out, ok, len, ho, fun w hw => by rw [ev w hw, e]⟩

theorem bld_var {n : ℕ} (i : Fin n) : Bld n (fun x => x i) 0 := by
  intro m hm
  refine ⟨[], i, by simp, le_rfl, by simp; omega, ?_⟩
  intro w _
  simp [wiresFrom]

theorem bld_bin {n : ℕ} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (c : Bool → Bool → Bool) (hc : ∀ a b, op.eval [a, b] = c a b)
    {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1) (h2 : Bld n H s2) :
    Bld n (fun x => c (F x) (H x)) (s1 + s2 + 1) := by
  intro m hm
  obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ := h1 m hm
  obtain ⟨gs2, o2, ok2, len2, ho2, ev2⟩ := h2 (m + gs1.length) (by omega)
  refine ⟨gs1 ++ gs2 ++ [⟨op, [o1, o2]⟩], m + gs1.length + gs2.length, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | hg
    · exact ok1 g hg
    · exact ok2 g hg
    · subst hg; rcases hop with h | h <;> simp [Ok, h]
  · simp; omega
  · simp; omega
  · intro w hw
    rw [wiresFrom_append, wiresFrom_append]
    set v := wiresFrom gs1 w with hv
    have lv : v.length = m + gs1.length := by rw [hv, length_wiresFrom, hw]
    set u := wiresFrom gs2 v with hu
    have lu : u.length = m + gs1.length + gs2.length := by rw [hu, length_wiresFrom, lv]
    have step : wiresFrom [⟨op, [o1, o2]⟩] u
        = u ++ [op.eval ([o1, o2].map fun i => u.getD i false)] := rfl
    rw [step, ← lu, getD_snoc_eq]
    simp only [List.map_cons, List.map_nil, hc]
    have e1 : u.getD o1 false = F (fun i => w.getD i false) := by
      rw [hu, getD_wiresFrom _ _ _ (by omega), hv, ev1 w hw]
    have e2 : u.getD o2 false = H (fun i => w.getD i false) := by
      rw [hu, ev2 v lv]
      congr 1
      funext i
      rw [hv, getD_wiresFrom _ _ _ (by have := i.2; omega)]
    rw [e1, e2]

theorem bld_or {n : ℕ} {F H : (Fin n → Bool) → Bool} {s1 s2 : ℕ} (h1 : Bld n F s1)
    (h2 : Bld n H s2) : Bld n (fun x => F x || H x) (s1 + s2 + 1) :=
  bld_bin GateOp.or (Or.inr rfl) (· || ·) (by intro a b; simp [GateOp.eval]) h1 h2

theorem bld_anyList {n : ℕ} (vs : List (Fin n)) : ∀ v : Fin n,
    Bld n (fun x => (v :: vs).any fun j => x j) vs.length := by
  induction vs with
  | nil => intro v; exact bld_congr (bld_var v) (by intro x; simp)
  | cons w ws ih =>
    intro v
    have := bld_or (bld_var v) (ih w)
    refine bld_congr (bld_mono this (by simp)) ?_
    intro x
    simp


theorem bld_anyFinset {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    Bld n (fun x => decide (∃ v ∈ S, x v = true)) (S.card - 1) := by
  obtain ⟨v, vs, hl⟩ : ∃ v vs, S.toList = v :: vs := by
    cases h : S.toList with
    | nil => simp at h; exact absurd h hS.ne_empty
    | cons v vs => exact ⟨v, vs, rfl⟩
  have hc : S.card = vs.length + 1 := by rw [← Finset.length_toList, hl]; rfl
  refine bld_congr (bld_mono (bld_anyList vs v) (by omega)) ?_
  intro x
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hl, List.any_eq_true]
  simp

end EdgeUpper

end CircuitTools

namespace M002
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
variable {n m : ℕ}
def pair {k : ℕ} (p q i : Fin k) := decide (i=p ∨ i=q)
theorem pair_comm {k} (x y : Fin k) : pair x y = pair y x := by funext i; simp [pair, or_comm]
@[local simp] theorem pairLeft (u i : Fin n) (v : Fin m) :
    pair (u.castAdd m) (v.natAdd n) (i.castAdd m) = decide (i=u) := by
  have h : i.castAdd m ≠ v.natAdd n := by intro eq; have := congrArg Fin.val eq; simp at this; omega
  simp [pair,h]
@[local simp] theorem pairRight (u : Fin n) (v j : Fin m) :
    pair (u.castAdd m) (v.natAdd n) (j.natAdd n) = decide (j=v) := by
  have h : j.natAdd n ≠ u.castAdd m := by intro eq; have := congrArg Fin.val eq; simp at this; omega
  simp [pair,h]
theorem pairList (u : Fin n) (v : Fin m) :
    List.ofFn (pair (u.castAdd m) (v.natAdd n)) = oneEach u v := by
  simp [List.ofFn_add,oneEach]
  funext i; exact pairLeft u i v
theorem pair_rep (A : Fin n → Fin m → Bool) (C : Circuit) (h : Represents A C)
    (u : Fin n) (v : Fin m) :
    circuitFun (n+m) C (pair (u.castAdd m) (v.natAdd n)) = A u v := by
  simpa only [circuitFun,pairList] using h u v

end M002

namespace M003
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents M002
local instance : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
def eff (g : Gate) := if g.op = .not then g.inputs.take 1 else g.inputs

def Essential {k} (f : (Fin k → Bool) → Bool) (p : Fin k) :=
  ∃ x y, (∀ i, i ≠ p → x i = y i) ∧ f x ≠ f y

private theorem eqOff {k} {f : (Fin k → Bool) → Bool} {p : Fin k} (h : ¬Essential f p)
    {x y} (he : ∀ i, i ≠ p → x i = y i) : f x = f y := by
  by_contra hh; exact h ⟨x,y,he,hh⟩

private theorem swap_pair {k} (f : (Fin k → Bool) → Bool) (p p' q : Fin k)
    (hp : ¬Essential f p) (hp' : ¬Essential f p') : f (pair p q) = f (pair p' q) := by
  trans f (fun i => decide (i=q))
  · apply eqOff hp; intro i hi; simp [pair,hi]
  · apply eqOff hp'; intro i hi; simp [pair,hi]

variable {n m : ℕ} {A : Fin n → Fin m → Bool} {C : Circuit}
theorem rows_equal (rep : Represents A C) {u z : Fin n}
    (hu : ¬Essential (circuitFun (n+m) C) (u.castAdd m))
    (hz : ¬Essential (circuitFun (n+m) C) (z.castAdd m)) : A u = A z := by
  funext v
  rw [← pair_rep A C rep u v, ← pair_rep A C rep z v]
  exact swap_pair _ _ _ _ hu hz
theorem cols_equal (rep : Represents A C) {v z : Fin m}
    (hv : ¬Essential (circuitFun (n+m) C) (v.natAdd n))
    (hz : ¬Essential (circuitFun (n+m) C) (z.natAdd n)) :
    (fun u => A u v) = (fun u => A u z) := by
  funext u
  rw [← pair_rep A C rep u v, ← pair_rep A C rep u z, pair_comm (u.castAdd m) (v.natAdd n),pair_comm (u.castAdd m) (z.natAdd n)]
  exact swap_pair _ _ _ _ hv hz


def GenSize (A : Fin n → Fin m → Bool) (s : ℕ) := ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ Represents A C
end M003

namespace M005
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity M003
local instance : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq

def parents (n : ℕ) (g : Gate) := (eff g).toFinset.filter (· < n)

structure Cone where
  inputs : Finset ℕ
  negs : ℕ
  excess : ℕ

def cone (out : ℕ) : List Gate → ℕ → Cone
  | [], n => ⟨if out < n then {out} else ∅, 0, 0⟩
  | g::gs, n =>
    let t := cone out gs (n+1)
    if n ∈ t.inputs then
      let rest := t.inputs.erase n
      let ps := parents n g
      ⟨rest ∪ ps, t.negs + (if g.op = .not ∧ ps.Nonempty then 1 else 0),
       t.excess + (rest ∩ ps).card⟩
    else t

theorem parents_card (n) (g : Gate) (ar : g.inputs.length ≤ 2) :
    (parents n g).card + (if g.op = .not ∧ (parents n g).Nonempty then 1 else 0) ≤ 2 := by
  have c := Finset.card_filter_le (s := (eff g).toFinset) (· < n)
  have l := List.toFinset_card_le (l := eff g)
  change (parents n g).card ≤ _ at c
  by_cases hn : g.op = .not
  · have len : (eff g).length ≤ 1 := by simp [eff,hn]
    split <;> omega
  · simp [hn]; have len : (eff g).length ≤ 2 := by simpa [eff,hn] using ar
    omega

theorem cone_count (out n gs) (ar : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    let t := cone out gs n
    t.inputs.card + t.negs + t.excess ≤ gs.length + 1 := by
  induction gs generalizing n with
  | nil => simp [cone]; split <;> simp
  | cons g gs ih =>
    have h := ih (n+1) (fun a ha => ar a (by simp [ha]))
    generalize ht : cone out gs (n+1) = t at h ⊢
    simp only [cone,ht,List.length_cons]
    split
    · rename_i hn
      have := Finset.card_erase_add_one hn
      have := Finset.card_union_add_card_inter (t.inputs.erase n) (parents n g)
      have := parents_card n g (ar g (by simp))
      dsimp at *; omega
    · dsimp at *; omega

def extend (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem old_read {α : Type} (w : List α) (v d : α) {i : ℕ} (h : i ≠ w.length) :
    (w ++ [v]).getD i d = w.getD i d := by
  by_cases hi : i < w.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
  · have hr : w.length ≤ i := by omega
    have hd : i - w.length ≠ 0 := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right hr,List.getElem?_eq_none hr,hd]

theorem eff_eval (g : Gate) (f : ℕ → Bool) :
    g.op.eval (g.inputs.map f) = g.op.eval ((eff g).map f) := by
  cases g with | mk op ins => cases op <;> cases ins <;> simp [eff,GateOp.eval]

theorem cone_agree (out gs n) (x y : List Bool) (hx : x.length=n) (hy : y.length=n)
    (h : ∀ j ∈ (cone out gs n).inputs, x.getD j false = y.getD j false) :
    (gs.foldl extend x).getD out false = (gs.foldl extend y).getD out false := by
  induction gs generalizing n x y with
  | nil =>
    by_cases ho : out < n
    · exact h out (by simp [cone,ho])
    · exact (List.getD_eq_default x false (by omega : x.length ≤ out)).trans (List.getD_eq_default y false (by omega : y.length ≤ out)).symm
  | cons g gs ih =>
    apply ih (n+1) _ _ (by simp [extend,hx]) (by simp [extend,hy])
    intro j hj
    by_cases eq : j=n
    · subst j
      have eqs : (eff g).map (fun i => x.getD i false) = (eff g).map (fun i => y.getD i false) := by
        apply List.map_congr_left
        intro i hi
        by_cases hl : i < n
        · exact h i (by simp [cone,hj,parents,hi,hl])
        · exact (List.getD_eq_default x false (by omega : x.length ≤ i)).trans (List.getD_eq_default y false (by omega : y.length ≤ i)).symm
      have sn (w : List Bool) : (extend w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by simp [extend,List.getD_eq_getElem?_getD]
      rw [←hx,sn,hx,←hy,sn,eff_eval g (fun i => x.getD i false),eff_eval g (fun i => y.getD i false),eqs]
    · rw [extend,extend,old_read _ _ _ (by omega),old_read _ _ _ (by omega)]
      exact h j (by by_cases hn : n ∈ (cone out gs (n+1)).inputs <;> simp [cone,hn,hj,eq])

theorem essential_subset {k} (C : Circuit) (E : Finset (Fin k))
    (he : ∀ p ∈ E, Essential (circuitFun k C) p) :
    E.map Fin.valEmbedding ⊆ (cone C.output C.gates k).inputs := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hi
  by_contra absent
  obtain ⟨x,y,hxy,hd⟩ := he p hp
  apply hd
  apply cone_agree C.output C.gates k _ _ (by simp) (by simp)
  intro j hj
  by_cases h : j < k
  · have ne : (⟨j,h⟩ : Fin k) ≠ p := by rintro rfl; exact absent hj
    simp [List.getD_eq_getElem?_getD,h,hxy _ ne]
  · simp [List.getD_eq_getElem?_getD,h]

end M005

namespace M006
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CircuitTools M003 M005
local instance : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq

def fixed : Stat → Bool | .const _ => true | .wire _ => false
def readS (w : List Stat) (i : ℕ) := w.getD i (.const false)
def fixedSet (w : List Stat) (s : Finset ℕ) := s.filter fun i => fixed (readS w i)

private theorem local_rule (g : Gate) (hg : Ok g) (m) (f : ℕ → Stat) :
    ((eff g).map f).countP fixed + (simplify g.op m (g.inputs.map f)).1.toList.length ≤
    1+(fixed (simplify g.op m (g.inputs.map f)).2).toNat := by
  have small (op : GateOp) (l : List Stat) (hop : op = .and ∨ op = .or ∨ op = .not) (ar : l.length ≤ 2) :
      (if op = .not then l.take 1 else l).countP fixed + (simplify op m l).1.toList.length ≤
      1+(fixed (simplify op m l).2).toNat := by
    rcases hop with rfl|rfl|rfl <;> rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;>
      (try cases a) <;> (try cases b) <;> (repeat' (rename_i v; guard_hyp v : Bool; cases v)) <;> simp_all [simplify,simpAnd,simpOr,simpNot,fixed,List.countP_cons]
  have h := small g.op (g.inputs.map f) (by simpa using hg.1) (by simpa using hg.2)
  unfold eff; split <;> rename_i e <;> simpa [e,List.map_take] using h

private theorem local_count (w : List Stat) (g : Gate) (hg : Ok g) (m) :
    let a := simplify g.op m (g.inputs.map (readS w))
    (fixedSet w (parents w.length g)).card+a.1.toList.length ≤ 1+(fixed a.2).toNat := by
  have h := local_rule g hg m (readS w)
  let xs := (eff g).filter (fun i => fixed (readS w i))
  have sub : fixedSet w (parents w.length g) ⊆ xs.toFinset := by
    intro i hi; simp [fixedSet,parents,xs] at hi ⊢; tauto
  have c := (Finset.card_le_card sub).trans (List.toFinset_card_le (l := xs))
  rw [List.countP_map,List.countP_eq_length_filter] at h
  exact (Nat.add_le_add_right c _).trans h

theorem budget (d out : ℕ) (gs : List Gate) (acc : List Stat × List Gate)
    (fan : ∀ g ∈ gs, Ok g) :
    (fixedSet acc.1 (cone out gs acc.1.length).inputs).card+(elim d gs acc).2.length ≤
    acc.2.length+gs.length+(fixed (readS (elim d gs acc).1 out)).toNat := by
  induction gs generalizing acc with
  | nil =>
    simp only [cone,elim,List.foldl_nil,List.length_nil,Nat.add_zero]
    by_cases ho : out < acc.1.length <;> cases h : fixed (readS acc.1 out) <;> simp [fixedSet,ho,h]
    have := Finset.card_filter_le (s := {out}) (fun i => fixed (readS acc.1 i) = true)
    simp only [Finset.card_singleton] at this; omega
  | cons g gs ih =>
    let v := elimStep d acc g
    let a := simplify g.op (d+acc.2.length) (g.inputs.map (readS acc.1))
    let t := cone out gs v.1.length
    have len : v.1.length = acc.1.length+1 := by simp [v,elimStep]
    have gates : v.2.length = acc.2.length+a.1.toList.length := List.length_append
    have step := ih v (fun g hg => fan g (by simp [hg]))
    change (fixedSet v.1 t.inputs).card + _ ≤ _ at step
    have lc := local_count acc.1 g (fan g (by simp)) (d+acc.2.length)
    change _ + a.1.toList.length ≤ 1+(fixed a.2).toNat at lc
    have old (i) (hi : i ≠ acc.1.length) : readS v.1 i = readS acc.1 i := old_read _ _ _ hi
    have new : readS v.1 acc.1.length = a.2 := getD_snoc_eq _ _ _
    have co : (cone out (g::gs) acc.1.length).inputs =
        if acc.1.length ∈ t.inputs then t.inputs.erase acc.1.length ∪ parents acc.1.length g else t.inputs := by
      simp only [cone,t,len]; split <;> rfl
    rw [co]
    change _+(elim d gs v).2.length ≤ acc.2.length+(gs.length+1)+(fixed (readS (elim d gs v).1 out)).toNat
    by_cases hn : acc.1.length ∈ t.inputs
    · rw [ite_eq_left hn]
      have union : fixedSet acc.1 (t.inputs.erase acc.1.length ∪ parents acc.1.length g) =
          fixedSet acc.1 (t.inputs.erase acc.1.length) ∪ fixedSet acc.1 (parents acc.1.length g) := by
        ext; simp [fixedSet]; tauto
      have rem : fixedSet acc.1 (t.inputs.erase acc.1.length) = (fixedSet v.1 t.inputs).erase acc.1.length := by
        ext i; by_cases e : i = acc.1.length <;> simp [fixedSet,e,old i]
      have cnt : (fixedSet acc.1 (t.inputs.erase acc.1.length)).card + (fixed a.2).toNat =
          (fixedSet v.1 t.inputs).card := by
        rw [rem]
        cases f : fixed a.2
        · simp [Finset.erase_eq_of_notMem (show acc.1.length ∉ fixedSet v.1 t.inputs by simp [fixedSet,new,f])]
        · simpa using Finset.card_erase_add_one (show acc.1.length ∈ fixedSet v.1 t.inputs by simp [fixedSet,hn,new,f])
      rw [union]
      have := Finset.card_union_le (fixedSet acc.1 (t.inputs.erase acc.1.length)) (fixedSet acc.1 (parents acc.1.length g))
      omega
    · rw [ite_eq_right hn]
      have eq : fixedSet acc.1 t.inputs = fixedSet v.1 t.inputs := by
        ext i; by_cases e : i = acc.1.length <;> simp [fixedSet,e,hn,old i]
      rw [eq]
      have := toList_length_le a.1
      omega

def subst {k d} (ρ : Fin k → Stat) (x : Fin d → Bool) (i : Fin k) := (ρ i).val (List.ofFn x)

theorem restrict_circuit {k d : ℕ} (C : Circuit) (fan : FanInTwo C) (ρ : Fin k → Stat)
    (valid : ∀ i, (ρ i).Valid d) (F : Finset (Fin k))
    (essential : ∀ i ∈ F, Essential (circuitFun k C) i) (frozen : ∀ i ∈ F, fixed (ρ i) = true)
    (nonconst : ∃ x y : Fin d → Bool, circuitFun k C (subst ρ x) ≠ circuitFun k C (subst ρ y)) :
    ∃ D : Circuit, FanInTwo D ∧ F.card+D.size ≤ C.size ∧
      ∀ x : Fin d → Bool, circuitFun d D x = circuitFun k C (subst ρ x) := by
  let w := List.ofFn ρ
  let acc := elim d C.gates (w,[])
  have inv (x : Fin d → Bool) : Inv d (List.ofFn x) (List.ofFn (subst ρ x)) (w,[]) := by
    constructor
    · simp [w]
    · intro i
      by_cases hi : i < k
      · simpa [w,List.getD_eq_getElem?_getD,hi,wiresFrom,subst] using
          And.intro (valid ⟨i,hi⟩) (rfl : (ρ ⟨i,hi⟩).val (List.ofFn x) = _)
      · simp [w,List.getD_eq_getElem?_getD,hi,Stat.Valid,Stat.val]
  have ev (x : Fin d → Bool) : (readS acc.1 C.output).val (wiresFrom acc.2 (List.ofFn x)) =
      circuitFun k C (subst ρ x) := ((inv_elim d _ (by simp) C.gates _ _ fan (inv x)).2 C.output).2
  have bound := budget d C.output C.gates (w,[]) fan
  have sub : F.map Fin.valEmbedding ⊆ fixedSet w (cone C.output C.gates w.length).inputs := by
    intro j hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    apply Finset.mem_filter.mpr; constructor
    · have wl : w.length = k := by simp [w]
      rw [wl]
      exact essential_subset C F essential (Finset.mem_map.mpr ⟨_,hi,rfl⟩)
    · simpa [readS,w,List.getD_eq_getElem?_getD] using frozen i hi
  have sc := Finset.card_le_card sub
  rw [Finset.card_map] at sc
  change (fixedSet w (cone C.output C.gates w.length).inputs).card + acc.2.length ≤ 0+C.gates.length+(fixed (readS acc.1 C.output)).toNat at bound
  cases hs : readS acc.1 C.output with
  | const b =>
    obtain ⟨x,y,ne⟩ := nonconst
    exact False.elim (ne (by rw [←ev x,←ev y,hs]; rfl))
  | wire j =>
    refine ⟨⟨acc.2,j⟩,elim_ok d C.gates _ (by simp),?_,?_⟩
    · rw [hs] at bound; change _+_ ≤ 0+C.gates.length+0 at bound
      change _+acc.2.length ≤ C.gates.length; omega
    · intro x; have h := ev x; rw [hs] at h; exact h

end M006

namespace M006
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def AtMost {Ω : Type*} {k : ℕ} (enc : Ω → Fin k → Bool) (f : Ω → Bool) (s : ℕ) :=
  ∃ C : Circuit, FanInTwo C ∧ C.size ≤ s ∧ ∀ a, circuitFun k C (enc a) = f a

def Varies {Ω : Type*} (f : Ω → Bool) := ∃ a b, f a ≠ f b

end M006

namespace M006
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CircuitTools
open CircuitTools.EdgeUpper
def indicators {k d} (B : Fin d → Finset (Fin k)) (x : Fin k → Bool) (j : Fin d) :=
  decide (∃ i ∈ B j, x i = true)

private theorem buildPrefix {k d} (B : Fin d → Finset (Fin k)) (ne : ∀ j, (B j).Nonempty) (S : Finset (Fin d)) :
    ∃ (gs : List Gate) (ix : Fin d → ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length ≤ ∑ j ∈ S, ((B j).card-1) ∧
    ∀ j ∈ S, ix j < k+gs.length ∧ ∀ x : Fin k → Bool,
      (wiresFrom gs (List.ofFn x)).getD (ix j) false = indicators B x j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],fun _ => 0,by simp,by simp,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨pre,ix,hp,hc,ok⟩ := ih
    obtain ⟨post,o,hg,sz,vo,ev⟩ := bld_anyFinset (B j) (ne j) (k+pre.length) (by omega)
    refine ⟨pre++post,Function.update ix j o,?_,?_,?_⟩
    · intro g h; rcases List.mem_append.mp h with h|h; exact hp g h; exact hg g h
    · rw [List.length_append,Finset.sum_insert hj]; omega
    · intro i hi; rcases Finset.mem_insert.mp hi with rfl|old
      · simp only [Function.update_self,List.length_append]
        constructor
        · omega
        · intro x; rw [wiresFrom_append,ev _ (by simp [length_wiresFrom])]
          have read (a : Fin k) : (wiresFrom pre (List.ofFn x)).getD a false = x a := by
            obtain ⟨t,ht,_⟩ := wiresFrom_prefix pre (List.ofFn x)
            rw [ht,List.getD_append _ _ _ _ (by simp),getD_ofFn]
          simp only [read,indicators]
      · have ni : i≠j := fun e => hj (e ▸ old)
        rw [Function.update_of_ne ni]
        obtain ⟨vi,eval⟩ := ok i old
        constructor
        · simp; omega
        · intro x; rw [wiresFrom_append]
          obtain ⟨t,ht,_⟩ := wiresFrom_prefix post (wiresFrom pre (List.ofFn x))
          rw [ht,List.getD_append _ _ _ _ (by simpa [length_wiresFrom] using vi),eval]

theorem expand {Ω : Type*} {k d s} (B : Fin d → Finset (Fin k)) (ne : ∀ j, (B j).Nonempty)
    (enc : Ω → Fin k → Bool) (f : Ω → Bool) (nc : Varies f)
    (h : AtMost (fun a => indicators B (enc a)) f s) :
    AtMost enc f (s+∑ j, ((B j).card-1)) := by
  obtain ⟨C,fan,sz,rep⟩ := h
  obtain ⟨gs,ix,ok,len,valid⟩ := buildPrefix B ne Finset.univ
  let w := List.ofFn (fun j => Stat.wire (ix j))
  let acc := elim k C.gates (w,gs)
  have inv (x : Fin k → Bool) : Inv k (List.ofFn x) (List.ofFn (indicators B x)) (w,gs) := by
    constructor
    · simp [w]
    · intro i
      by_cases h : i<d
      · simpa [w,List.getD_eq_getElem?_getD,h,Stat.Valid,Stat.val] using
          And.intro (valid ⟨i,h⟩ (by simp)).1 ((valid ⟨i,h⟩ (by simp)).2 x)
      · simp [w,List.getD_eq_getElem?_getD,h,Stat.val,Stat.Valid]
  have v (a : Ω) : (readS acc.1 C.output).val (wiresFrom acc.2 (List.ofFn (enc a))) = f a :=
    (((inv_elim k _ (by simp) C.gates _ _ fan (inv (enc a))).2 C.output).2).trans (rep a)
  cases ho : readS acc.1 C.output with
  | const b =>
    obtain ⟨x,y,neq⟩ := nc; exact False.elim (neq (by rw [←v x,←v y,ho]; rfl))
  | wire j =>
    refine ⟨⟨acc.2,j⟩,elim_ok k C.gates _ ok,?_,?_⟩
    · have l := elim_len k C.gates (w,gs)
      change acc.2.length ≤ gs.length+C.gates.length at l
      change C.gates.length ≤ s at sz
      change acc.2.length ≤ _; omega
    · intro a; have e := v a; rw [ho] at e; exact e
end M006

namespace M006
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CircuitTools M002 M003


structure Code {n : ℕ} {α : Type*} (lab : Fin n → α) (d : ℕ) where
  tag : Fin n → Option (Fin d)
  rep : Fin d → Fin n
  hit : ∀ j, tag (rep j) = some j
  classes : ∀ u v, tag u = tag v ↔ lab u = lab v

variable {n m d : ℕ}

structure Bins (k d : ℕ) where
  tag : Fin k → Option (Fin d)
  rep : Fin d → Fin k
  hit : ∀ j, tag (rep j) = some j

def Bins.group {k d} (B : Bins k d) (j : Fin d) := Finset.univ.filter fun i => B.tag i = some j
def Bins.weight {k d} (B : Bins k d) := ∑ j, ((B.group j).card-1)
def Bins.extras {k d} (B : Bins k d) := Finset.univ.biUnion (fun j => (B.group j).erase (B.rep j))

theorem Bins.extra_card {k d} (B : Bins k d) : B.extras.card = B.weight := by
  classical
  have mem (j : Fin d) : B.rep j ∈ B.group j := by simp [Bins.group,B.hit]
  unfold Bins.extras Bins.weight
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => Finset.card_erase_of_mem (mem i))
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have a := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    have b := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    exact ne (Option.some.inj (a.symm.trans b))

def Bins.mapping {k d} (B : Bins k d) (i : Fin k) : Stat :=
  match B.tag i with
  | none => .const false
  | some j => if i=B.rep j then .wire j else .const false

theorem Bins.valid {k d} (B : Bins k d) (i : Fin k) : (B.mapping i).Valid d := by
  cases h : B.tag i with
  | none => simp [Bins.mapping,h,Stat.Valid]
  | some j => by_cases e : i=B.rep j <;> simp [Bins.mapping,h,e,Stat.Valid,B.hit]

theorem Bins.frozen {k d} (B : Bins k d) (i) (hi : i ∈ B.extras) : fixed (B.mapping i) = true := by
  obtain ⟨j,_,mem⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨ne,t⟩ := Finset.mem_erase.mp mem
  simp [Bins.mapping,(Finset.mem_filter.mp t).2,ne,fixed]

theorem Bins.eval {k d} (B : Bins k d) (x : Fin d → Bool) (i : Fin k) :
    subst B.mapping x i = decide (∃ j, B.rep j=i ∧ x j=true) := by
  cases t : B.tag i with
  | none =>
    have h (j) : B.rep j ≠ i := by rintro rfl; simp [B.hit] at t
    simp [subst,Bins.mapping,t,Stat.val,h]
  | some j =>
    have onlyj (u) (h : B.rep u=i) : u=j := Option.some.inj (by rw [←B.hit u,h,t])
    by_cases e : i=B.rep j
    · have iff : (∃ u, B.rep u=i ∧ x u=true) ↔ x j=true := by
        constructor
        · rintro ⟨u,h,hx⟩; rwa [←onlyj u h]
        · exact fun hx => ⟨j,e.symm,hx⟩
      simp only [iff]
      simp [subst,Bins.mapping,e,Stat.val,B.hit,List.getD_eq_getElem?_getD]
    · have no (u) : B.rep u ≠ i := by intro h; exact e ((onlyj u h) ▸ h.symm)
      simp [subst,Bins.mapping,t,e,Stat.val,no]
end M006

namespace M006
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CircuitTools PEqualNP.Represents M002 M003
variable {n m a b : ℕ} {A : Fin n → Fin m → Bool}
abbrev colsOf (A : Fin n → Fin m → Bool) := fun v u => A u v
abbrev LeftCode (A : Fin n → Fin m → Bool) := Code A
abbrev RightCode (A : Fin n → Fin m → Bool) := Code (colsOf A)

def joined (L : LeftCode A a) (R : RightCode A b) : Bins (n+m) (a+b) where
  tag := Fin.addCases (fun i => (L.tag i).map (Fin.castAdd b)) (fun i => (R.tag i).map (Fin.natAdd a))
  rep := Fin.addCases (fun j => (L.rep j).castAdd m) (fun j => (R.rep j).natAdd n)
  hit := by intro j; induction j using Fin.addCases <;> simp [L.hit,R.hit]

def bits (x : Option (Fin n)) (y : Option (Fin m)) : Fin (n+m) → Bool :=
  Fin.addCases (fun i => decide (some i=x)) (fun j => decide (some j=y))

theorem bits_pair (u : Fin n) (v : Fin m) : bits (some u) (some v) = pair (u.castAdd m) (v.natAdd n) := by
  funext i; induction i using Fin.addCases <;> simp [bits, pairLeft, pairRight]

theorem apart {p q} (i : Fin p) (j : Fin q) : i.castAdd q ≠ j.natAdd p := by
  intro e; have := congrArg Fin.val e; simp at this; omega

private theorem apartRev {p q} (i : Fin p) (j : Fin q) : j.natAdd p ≠ i.castAdd q := (apart i j).symm

def qin (L : LeftCode A a) (R : RightCode A b) (uv : Fin n × Fin m) :=
  bits (L.tag uv.1) (R.tag uv.2)

theorem q_or (L : LeftCode A a) (R : RightCode A b) (u : Fin n) (v : Fin m) :
    indicators (joined L R).group (bits (some u) (some v)) = qin L R (u,v) := by
  funext j
  have hit (i : Fin (n+m)) : bits (some u) (some v) i = true ↔ i=u.castAdd m ∨ i=v.natAdd n := by
    rw [bits_pair]; simp [pair]
  simp only [indicators,Bins.group,Finset.mem_filter,Finset.mem_univ,true_and,hit]
  have eval (j : Fin (a+b)) : (∃ i, (joined L R).tag i = some j ∧ (i=u.castAdd m ∨ i=v.natAdd n)) ↔
      (joined L R).tag (u.castAdd m) = some j ∨ (joined L R).tag (v.natAdd n) = some j := by
    constructor
    · rintro ⟨i,hi,rfl|rfl⟩ <;> tauto
    · rintro (h|h); exact ⟨_,h,Or.inl rfl⟩; exact ⟨_,h,Or.inr rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,eval]
  induction j using Fin.addCases <;> cases l : L.tag u <;> cases r : R.tag v <;>
    simp [joined,qin,bits,l,r,eq_comm,apart]

theorem q_subst (L : LeftCode A a) (R : RightCode A b) (u : Fin n) (v : Fin m) :
    subst (joined L R).mapping (qin L R (u,v)) =
      bits ((L.tag u).map L.rep) ((R.tag v).map R.rep) := by
  funext i; rw [Bins.eval]
  have ex (P : Fin (a+b) → Prop) : (∃ j, P j) ↔
      (∃ j : Fin a, P (j.castAdd b)) ∨ (∃ j : Fin b, P (j.natAdd a)) := by
    constructor
    · rintro ⟨j,h⟩; induction j using Fin.addCases with
      | left j => exact Or.inl ⟨j,h⟩
      | right j => exact Or.inr ⟨j,h⟩
    · rintro (⟨j,h⟩|⟨j,h⟩) <;> exact ⟨_,h⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,ex]
  induction i using Fin.addCases <;> cases l : L.tag u <;> cases r : R.tag v <;>
    simp [joined,qin,bits,l,r,eq_comm,apart,apartRev]

private theorem ignore {k} (f : (Fin k → Bool) → Bool) {p} (h : ¬Essential f p)
    (x y) (eq : ∀ i, i≠p → x i=y i) : f x=f y := by
  by_contra ne; exact h ⟨x,y,eq,ne⟩

theorem restored {C : Circuit} (rep : Represents A C) (L : LeftCode A a) (R : RightCode A b)
    (left : ∀ u, L.tag u=none → ∃ z, A z=A u ∧ ¬Essential (circuitFun (n+m) C) (z.castAdd m))
    (right : ∀ v, R.tag v=none → ∃ z, colsOf A z=colsOf A v ∧ ¬Essential (circuitFun (n+m) C) (z.natAdd n))
    (u : Fin n) (v : Fin m) :
    circuitFun (n+m) C (subst (joined L R).mapping (qin L R (u,v))) = A u v := by
  rw [q_subst]
  obtain ⟨i,ei,li⟩ : ∃ i, A i=A u ∧ ∀ t : Option (Fin m),
      circuitFun _ C (bits ((L.tag u).map L.rep) t) = circuitFun _ C (bits (some i) t) := by
    cases h : L.tag u with
    | some j => exact ⟨L.rep j,(L.classes _ _).1 ((L.hit j).trans h.symm),fun _ => rfl⟩
    | none =>
      obtain ⟨z,eq,nz⟩ := left u h
      refine ⟨z,eq,fun t => ignore _ nz _ _ ?_⟩
      intro k; induction k using Fin.addCases <;> simp [bits]
  obtain ⟨j,ej,rj⟩ : ∃ j, colsOf A j=colsOf A v ∧
      circuitFun _ C (bits (some i) ((R.tag v).map R.rep)) = circuitFun _ C (bits (some i) (some j)) := by
    cases h : R.tag v with
    | some j => exact ⟨R.rep j,(R.classes _ _).1 ((R.hit j).trans h.symm),rfl⟩
    | none =>
      obtain ⟨z,eq,nz⟩ := right v h
      refine ⟨z,eq,ignore _ nz _ _ ?_⟩
      intro k; induction k using Fin.addCases <;> simp [bits]
  rw [li,rj,bits_pair,pair_rep A C rep]
  exact (congrFun ej i).trans (congrFun ei v)

end M006

namespace M006
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private theorem group_left {n m a b} {A : Fin n → Fin m → Bool} (L : LeftCode A a) (R : RightCode A b) (j : Fin a) :
    ((joined L R).group (j.castAdd b)).card=(Finset.univ.filter (fun u => L.tag u=some j)).card := by
  let S := Finset.univ.filter (fun u => L.tag u=some j)
  have eq : (joined L R).group (j.castAdd b) = S.image (Fin.castAdd m) := by
    ext i; simp only [Bins.group,Finset.mem_filter,Finset.mem_univ,true_and]
    induction i using Fin.addCases with
    | left u => cases e : L.tag u <;> simp [joined,S,e]
    | right v => cases e : R.tag v <;> simp [joined,S,e,apart,Ne.symm (apart _ _)]
  rw [eq,Finset.card_image_of_injective _ (Fin.castAdd_injective _ _)]

private theorem group_right {n m a b} {A : Fin n → Fin m → Bool} (L : LeftCode A a) (R : RightCode A b) (j : Fin b) :
    ((joined L R).group (j.natAdd a)).card=(Finset.univ.filter (fun u => R.tag u=some j)).card := by
  let S := Finset.univ.filter (fun u => R.tag u=some j)
  have inj {k h} : Function.Injective (Fin.natAdd k : Fin h → Fin (k+h)) := by
    intro x y e; apply Fin.ext; have := congrArg Fin.val e; simpa using this
  have eq : (joined L R).group (j.natAdd a) = S.image (Fin.natAdd n) := by
    ext i; simp only [Bins.group,Finset.mem_filter,Finset.mem_univ,true_and]
    induction i using Fin.addCases with
    | left u => cases e : L.tag u <;> simp [joined,S,e,apart,Ne.symm (apart _ _)]
    | right v => cases e : R.tag v <;> simp [joined,S,e,inj.eq_iff]
  rw [eq,Finset.card_image_of_injective _ inj]

theorem weight_as_sum {n m a b} {A : Fin n → Fin m → Bool}
    (L : LeftCode A a) (R : RightCode A b) :
    (joined L R).weight =
      (∑ j : Fin a, ((Finset.univ.filter fun u => L.tag u = some j).card - 1)) +
      (∑ j : Fin b, ((Finset.univ.filter fun v => R.tag v = some j).card - 1)) := by
  simp only [Bins.weight, Fin.sum_univ_add, group_left, group_right]
end M006

namespace Canonical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents M006 CircuitTools

variable {k : ℕ} {α : Type*}

noncomputable def same (lab : Fin k → α) (u v : Fin k) : Bool :=
  @decide (lab u = lab v) (Classical.propDecidable _)

theorem same_true (lab : Fin k → α) (u v : Fin k) : same lab u v = true ↔ lab u = lab v :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

noncomputable def reps (lab : Fin k → α) : List (Fin k) :=
  (List.finRange k).filter (fun r =>
    !((List.finRange k).any (fun i => decide (i < r) && same lab i r)))

noncomputable def wires (lab : Fin k → α) (d : Option (Fin k)) : List (Fin k) :=
  (reps lab).filter (fun r => !(d.any (fun t => same lab t r)))

private theorem mem_reps (lab : Fin k → α) (r : Fin k) :
    r ∈ reps lab ↔ ∀ i : Fin k, i < r → lab i ≠ lab r := by
  simp [reps, same_true]

private theorem any_same (lab : Fin k → α) (d : Option (Fin k)) (r : Fin k) :
    d.any (fun t => same lab t r) = true ↔ d.map lab = some (lab r) := by
  cases d <;> simp [same_true]

private theorem mem_wires (lab : Fin k → α) (d : Option (Fin k)) (r : Fin k) :
    r ∈ wires lab d ↔ r ∈ reps lab ∧ d.map lab ≠ some (lab r) := by
  rw [wires, List.mem_filter]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun eq => ?_⟩
    have ht := (any_same lab d r).2 eq
    simp [ht] at h
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    cases ht : d.any (fun t => same lab t r) with
    | false => rfl
    | true => exact (h ((any_same lab d r).1 ht)).elim

private theorem rep_exists (lab : Fin k → α) (u : Fin k) :
    ∃ r ∈ reps lab, lab r = lab u := by
  classical
  let S := Finset.univ.filter (fun i => lab i = lab u)
  have hu : u ∈ S := by simp [S]
  let r := S.min' ⟨u, hu⟩
  have hr : r ∈ S := Finset.min'_mem _ _
  have hru : lab r = lab u := by simpa [S] using hr
  refine ⟨r, (mem_reps lab r).2 ?_, hru⟩
  intro i hi e
  have hiS : i ∈ S := by simp [S, e, hru]
  exact (not_le_of_gt hi) (Finset.min'_le _ _ hiS)

private theorem rep_unique (lab : Fin k → α) {u v : Fin k}
    (hu : u ∈ reps lab) (hv : v ∈ reps lab) (e : lab u = lab v) : u = v := by
  rcases lt_trichotomy u v with lt | eq | gt
  · exact False.elim ((mem_reps lab v).1 hv u lt e)
  · exact eq
  · exact False.elim ((mem_reps lab u).1 hu v gt e.symm)

private theorem wire_nodup (lab : Fin k → α) (d : Option (Fin k)) :
    (wires lab d).Nodup :=
  ((List.nodup_finRange k).filter _).filter _

private theorem listed_iff (lab : Fin k → α) (d : Option (Fin k)) (u : Fin k) :
    (∃ j : Fin (wires lab d).length, lab (wires lab d)[j] = lab u) ↔
      d.map lab ≠ some (lab u) := by
  constructor
  · rintro ⟨j, eq⟩
    have h := ((mem_wires lab d _).1 (List.getElem_mem j.isLt)).2
    exact fun e => h (e.trans (congrArg some eq).symm)
  · intro ne
    obtain ⟨r, hr, hru⟩ := rep_exists lab u
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem ((mem_wires lab d r).2 ⟨hr, by rwa [hru]⟩)
    exact ⟨⟨j, hj⟩, (congrArg lab eq).trans hru⟩

noncomputable def tag (lab : Fin k → α) (d : Option (Fin k)) (u : Fin k) :
    Option (Fin (wires lab d).length) := by
  classical
  exact if h : ∃ j : Fin (wires lab d).length, lab (wires lab d)[j] = lab u
    then some h.choose else none

theorem tag_none (lab : Fin k → α) (d : Option (Fin k)) (u : Fin k) :
    tag lab d u = none ↔ d.map lab = some (lab u) := by
  classical
  unfold tag
  split
  · rename_i h
    constructor
    · intro e
      cases e
    · intro e
      exact ((listed_iff lab d u).1 h e).elim
  · rename_i h
    exact ⟨fun _ => Classical.not_not.mp (fun ne => h ((listed_iff lab d u).2 ne)),
      fun _ => rfl⟩

theorem tag_some (lab : Fin k → α) (d : Option (Fin k)) (u : Fin k)
    (j : Fin (wires lab d).length) :
    tag lab d u = some j ↔ lab (wires lab d)[j] = lab u := by
  classical
  unfold tag
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro e
      apply Fin.ext
      have nodup := wire_nodup lab d
      exact (nodup.getElem_inj_iff (i := h.choose.val) (j := j.val)).mp
        (rep_unique lab
          ((mem_wires lab d _).1 (List.getElem_mem h.choose.isLt)).1
          ((mem_wires lab d _).1 (List.getElem_mem j.isLt)).1
          (h.choose_spec.trans e.symm))
  · rename_i h
    constructor
    · intro ne
      cases ne
    · intro e
      exact (h ⟨j, e⟩).elim

noncomputable def code (lab : Fin k → α) (d : Option (Fin k)) :
    Code lab (wires lab d).length where
  tag := tag lab d
  rep := fun j => (wires lab d)[j]
  hit := fun j => (tag_some lab d _ j).2 rfl
  classes := by
    intro u v
    constructor
    · intro e
      cases h : tag lab d u with
      | none =>
        exact Option.some.inj (((tag_none lab d u).mp h).symm.trans
          ((tag_none lab d v).mp (e.symm.trans h)))
      | some j =>
        exact ((tag_some lab d u j).mp h).symm.trans
          ((tag_some lab d v j).mp (e.symm.trans h))
    · intro e
      cases h : tag lab d u with
      | none =>
        exact ((tag_none lab d v).mpr (e ▸ (tag_none lab d u).mp h)).symm
      | some j =>
        exact ((tag_some lab d v j).mpr (e ▸ (tag_some lab d u j).mp h)).symm

theorem code_none (lab : Fin k → α) (d : Option (Fin k)) (u : Fin k) :
    (code lab d).tag u = none ↔ d.map lab = some (lab u) := tag_none lab d u

theorem code_some (lab : Fin k → α) (d : Option (Fin k)) (u : Fin k)
    (j : Fin (wires lab d).length) :
    (code lab d).tag u = some j ↔ lab (wires lab d)[j] = lab u := tag_some lab d u j

end Canonical


namespace StrictGates
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity CircuitTools

def Unary (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.not → g.inputs.length = 1

def unaryGate (g : Gate) : Gate :=
  match g.op, g.inputs with
  | .not, [] => ⟨.and, []⟩
  | .not, h :: _ => ⟨.not, [h]⟩
  | _, _ => g

theorem unaryGate_eval (g : Gate) (f : ℕ → Bool) :
    (unaryGate g).op.eval ((unaryGate g).inputs.map f) = g.op.eval (g.inputs.map f) := by
  obtain ⟨op, xs⟩ := g
  cases op <;> cases xs <;> rfl

theorem unaryGate_ok (g : Gate) (h : Ok g) : Ok (unaryGate g) := by
  obtain ⟨op, xs⟩ := g
  cases op <;> cases xs <;> simp_all [unaryGate, Ok]

theorem unaryGate_unary (g : Gate) : (unaryGate g).op = .not → (unaryGate g).inputs.length = 1 := by
  obtain ⟨op, xs⟩ := g
  cases op <;> cases xs <;> simp [unaryGate]

theorem unary_wires (gs : List Gate) (w : List Bool) :
    wiresFrom (gs.map unaryGate) w = wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change wiresFrom (gs.map unaryGate)
        (w ++ [(unaryGate g).op.eval ((unaryGate g).inputs.map fun i => w.getD i false)]) =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    rw [unaryGate_eval, ih]

theorem unary_version (C : Circuit) (fan : FanInTwo C) :
    ∃ D : Circuit, FanInTwo D ∧ Unary D ∧ D.size = C.size ∧ ∀ x, D.eval x = C.eval x := by
  refine ⟨⟨C.gates.map unaryGate, C.output⟩, ?_, ?_, by simp [Circuit.size], ?_⟩
  · intro g hg
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    exact unaryGate_ok h (fan h hh)
  · intro g hg
    obtain ⟨h, _, rfl⟩ := List.mem_map.mp hg
    exact unaryGate_unary h
  · intro x
    simp only [Circuit.eval, wires_eq, unary_wires]
end StrictGates


namespace Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open M002 M003 M006 Canonical StrictGates

private theorem input_bits {k : ℕ} {α : Type*} (lab : Fin k → α) (d : Option (Fin k))
    (u : Fin k) :
    (List.ofFn fun j : Fin (wires lab d).length => decide (some j = (code lab d).tag u)) =
      (wires lab d).map (same lab u) := by
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext j
  rw [Bool.eq_iff_iff, decide_eq_true_eq, same_true]
  exact (eq_comm.trans (code_some lab d u j)).trans eq_comm

private theorem fiber_size {k : ℕ} {α : Type*} (lab : Fin k → α) (d : Option (Fin k))
    (j : Fin (wires lab d).length) :
    (Finset.univ.filter fun u => (code lab d).tag u = some j).card =
      (List.finRange k).countP (fun i => same lab i (wires lab d)[j]) := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange k).filter _)]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    List.mem_finRange, same_true, code_some]
  exact eq_comm

noncomputable def weight {k : ℕ} {α : Type*} (lab : Fin k → α) (rs : List (Fin k)) :=
  (rs.map (fun r => (List.finRange k).countP (fun i => same lab i r) - 1)).sum

private theorem side_weight {k : ℕ} {α : Type*} (lab : Fin k → α) (d : Option (Fin k)) :
    (∑ j : Fin (wires lab d).length, ((Finset.univ.filter
      (fun u => (code lab d).tag u = some j)).card - 1)) = weight lab (wires lab d) := by
  unfold weight
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun c : ℕ => c - 1) (fiber_size lab d j)

variable {n m : ℕ} {A : Fin n → Fin m → Bool}

private theorem total_weight (dr : Option (Fin n)) (dc : Option (Fin m)) :
    (joined (code A dr) (code (colsOf A) dc)).weight =
      weight A (wires A dr) + weight (colsOf A) (wires (colsOf A) dc) := by
  rw [weight_as_sum, side_weight, side_weight]

private theorem canonical_eval (D : Circuit) (dr : Option (Fin n)) (dc : Option (Fin m))
    (u : Fin n) (v : Fin m) :
    circuitFun ((wires A dr).length + (wires (colsOf A) dc).length) D
      (qin (code A dr) (code (colsOf A) dc) (u,v)) =
      D.eval ((wires A dr).map (same A u) ++ (wires (colsOf A) dc).map (same (colsOf A) v)) := by
  unfold circuitFun qin
  rw [List.ofFn_add]
  apply congrArg D.eval
  congr 1
  · rw [← input_bits A dr u]
    apply List.ofFn_inj.mpr
    funext i
    change bits _ _ (i.castAdd _) = _
    simp [bits]
  · rw [← input_bits (colsOf A) dc v]
    apply List.ofFn_inj.mpr
    funext i
    simp [bits]

private theorem canonical_default {k : ℕ} {α : Type*} (lab : Fin k → α) (P : Fin k → Prop)
    (agree : ∀ x y, P x → P y → lab x = lab y) :
    ∃ d, (∀ i, P i → (code lab d).tag i = none) ∧
      (∀ i, (code lab d).tag i = none → ∃ z, lab z = lab i ∧ P z) := by
  by_cases h : ∃ z, P z
  · obtain ⟨z, hz⟩ := h
    exact ⟨some z, fun i hi => (code_none lab _ i).2 (congrArg some (agree z i hz hi)),
      fun i hi => ⟨z, Option.some.inj ((code_none lab _ i).1 hi), hz⟩⟩
  · refine ⟨none, fun i hi => (h ⟨i, hi⟩).elim, ?_⟩
    intro i hi
    have ne := (code_none lab none i).1 hi
    simp at ne

theorem exact_canonical (A : Fin n → Fin m → Bool) (s : ℕ)
    (nc : Varies (fun uv : Fin n × Fin m => A uv.1 uv.2)) :
    (∃ C : Circuit, (FanInTwo C ∧ Unary C) ∧ C.size ≤ s ∧ Represents A C) ↔
    ∃ (dr : Option (Fin n)) (dc : Option (Fin m)), ∃ D : Circuit,
      (FanInTwo D ∧ Unary D) ∧ D.size + weight A (wires A dr) +
        weight (colsOf A) (wires (colsOf A) dc) ≤ s ∧
      ∀ (u : Fin n) (v : Fin m), D.eval ((wires A dr).map (same A u) ++
        (wires (colsOf A) dc).map (same (colsOf A) v)) = A u v := by
  classical
  constructor
  · rintro ⟨C, ⟨fan, _⟩, sz, rep⟩
    obtain ⟨dr,lo,lr⟩ := canonical_default A (fun i => ¬Essential (circuitFun _ C) (i.castAdd m))
      (fun _ _ hx hy => rows_equal rep hx hy)
    obtain ⟨dc,ro,rr⟩ := canonical_default (colsOf A) (fun j => ¬Essential (circuitFun _ C) (j.natAdd n))
      (fun _ _ hx hy => cols_equal rep hx hy)
    let L := code A dr
    let R := code (colsOf A) dc
    let B := joined L R
    have ess (i) (hi : i ∈ B.extras) : Essential (circuitFun (n+m) C) i := by
      obtain ⟨j,_,mem⟩ := Finset.mem_biUnion.mp hi
      have tag := (Finset.mem_filter.mp (Finset.mem_erase.mp mem).2).2
      by_contra neg
      induction i using Fin.addCases with
      | left i => simp [B,joined,L,lo i neg] at tag
      | right i => simp [B,joined,R,ro i neg] at tag
    have eq (uv : Fin n × Fin m) := restored rep L R lr rr uv.1 uv.2
    obtain ⟨x,y,ne⟩ := nc
    obtain ⟨D,df,bd,ev⟩ := restrict_circuit C fan B.mapping B.valid B.extras ess B.frozen
      ⟨qin L R x,qin L R y,by exact fun same => ne ((eq x).symm.trans (same.trans (eq y)))⟩
    obtain ⟨E,ef,eu,es,ee⟩ := unary_version D df
    refine ⟨dr, dc, E, ⟨ef, eu⟩, ?_, ?_⟩
    · have w : B.weight = _ := total_weight (A := A) dr dc
      rw [B.extra_card, w] at bd
      omega
    · intro u v
      rw [ee, ←canonical_eval]
      exact (ev _).trans (eq (u,v))
  · rintro ⟨dr, dc, D, ⟨fan, _⟩, sz, ev⟩
    let L := code A dr
    let R := code (colsOf A) dc
    let enc (uv : Fin n × Fin m) := bits (some uv.1) (some uv.2)
    have h : AtMost (qin L R) (fun uv => A uv.1 uv.2) D.size :=
      ⟨D, fan, le_rfl, fun uv => (canonical_eval D dr dc uv.1 uv.2).trans (ev uv.1 uv.2)⟩
    have h' : AtMost (fun uv => indicators (joined L R).group (enc uv)) (fun uv => A uv.1 uv.2) D.size := by
      simpa only [enc,q_or] using h
    obtain ⟨C,cf,cs,cr⟩ := expand _ (fun j => ⟨(joined L R).rep j,by simp [Bins.group,Bins.hit]⟩) enc _ nc h'
    obtain ⟨E,ef,eu,es,ee⟩ := unary_version C cf
    refine ⟨E, ⟨ef, eu⟩, ?_, ?_⟩
    · change C.size ≤ D.size + (joined L R).weight at cs
      have w : (joined L R).weight = _ := total_weight (A := A) dr dc
      rw [w] at cs
      omega
    · intro u v
      rw [ee]
      simpa only [enc,bits_pair,circuitFun,pairList] using cr (u,v)

end Bridge

end PEqualNP.Outside.L_lib_7516

open PEqualNP.Outside.L_lib_7516

theorem PEqualNP.Outside.L_lib_7516 :
(∀ (n m : ℕ) (A : Fin n → Fin m → Bool) (s : ℕ),
  (∃ (u : Fin n) (v : Fin m), A u v = false) →
  (∃ (u : Fin n) (v : Fin m), A u v = true) →
  let gates := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
      ∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1
  let sameRow := fun (u r : Fin n) => (List.finRange m).all (fun j => decide (A u j = A r j))
  let sameCol := fun (v c : Fin m) => (List.finRange n).all (fun i => decide (A i v = A i c))
  let rows := (List.finRange n).filter (fun r =>
    !((List.finRange n).any (fun i => decide (i < r) && sameRow i r)))
  let cols := (List.finRange m).filter (fun c =>
    !((List.finRange m).any (fun j => decide (j < c) && sameCol j c)))
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    gates C ∧ C.size ≤ s ∧ PEqualNP.Represents.Represents A C) ↔
  ∃ (defaultRow : Option (Fin n)) (defaultCol : Option (Fin m)),
    let rowWires := rows.filter (fun r => !(defaultRow.any (fun d => sameRow d r)))
    let colWires := cols.filter (fun c => !(defaultCol.any (fun d => sameCol d c)))
    let rowWeight := (rowWires.map (fun r => (List.finRange n).countP (fun i => sameRow i r) - 1)).sum
    let colWeight := (colWires.map (fun c => (List.finRange m).countP (fun j => sameCol j c) - 1)).sum
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      gates D ∧ D.size + rowWeight + colWeight ≤ s ∧
        ∀ (u : Fin n) (v : Fin m),
          D.eval (rowWires.map (fun r => sameRow u r) ++ colWires.map (fun c => sameCol v c)) = A u v) := by
  classical
  intro n m A s hf ht
  obtain ⟨u, v, h₀⟩ := hf
  obtain ⟨r, c, h₁⟩ := ht
  have varies : M006.Varies (fun p : Fin n × Fin m => A p.1 p.2) :=
    ⟨(u,v), (r,c), by simp [h₀, h₁]⟩
  have sameRow : Canonical.same A = fun u r =>
      (List.finRange m).all (fun j => decide (A u j = A r j)) := by
    funext u r
    rw [Bool.eq_iff_iff, Canonical.same_true, List.all_eq_true]
    simp only [List.mem_finRange, decide_eq_true_eq, true_implies]
    exact ⟨fun e j => congrFun e j, funext⟩
  have sameCol : Canonical.same (M006.colsOf A) = fun v c =>
      (List.finRange n).all (fun i => decide (A i v = A i c)) := by
    funext v c
    rw [Bool.eq_iff_iff, Canonical.same_true, List.all_eq_true]
    simp only [List.mem_finRange, decide_eq_true_eq, true_implies]
    exact ⟨fun e i => congrFun e i, funext⟩
  simpa only [StrictGates.Unary, Bridge.weight, Canonical.wires, Canonical.reps, sameRow, sameCol]
    using Bridge.exact_canonical A s varies
