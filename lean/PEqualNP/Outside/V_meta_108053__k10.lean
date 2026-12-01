import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108053__k10
open PEqualNP.MetaComplexity

namespace GateElim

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

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end GateElim

namespace GateElim

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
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
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end GateElim

namespace GateElim

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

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

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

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

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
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
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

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

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end GateElim

namespace Six

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := ((w ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
  let x := ((x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9) &&& 0xffffffffffffffff
  ((x ^^^ (x >>> 32)) &&& 4294967295)

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffff00f8c0c000ffffff00f8c0c000ffffff00f8c0c000ffffff00f8c0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (7, 15), (7, 23), (8, 40), (9, 41), (10, 14), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (26, 58), (32, 40), (32, 48), (33, 41), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55)]
def r1sG : List Nat := [6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 24, 24, 25, 25, 25, 26, 26, 26, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39]
def r2sG : List Nat := [14, 22, 15, 23, 40, 41, 14, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 48, 49, 22, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 28, 56, 27, 29, 57, 27, 30, 58, 40, 48, 41, 49, 42, 50, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 6
  | 3 => 59
  | 4 => 379
  | 5 => 1233
  | 6 => 841
  | 7 => 50
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe8b254f4cdd7200dca56d29dc02fe14a9eb8567c369664d6
  | 3, 0 => 0xf6861c87f4fc782df3c3ad97f1b2a819f19a091fefb27f86ed3406d1e755396ae51a87b4e3c4b96ae3847edbe36787a5df624122d9880469d83add1ecc78f3e2c830aceac125993ebe4fcb6dbda79517b6329416a9a5bba9a850dc8aa63984aba61e845ea4fed418a29a7e8ca0da77c19fd1bd169981672a9675a2ec8826303881c1dcac7f070c227b4c248d75dbebe573e3af5963cefe4a553bc1b75416090e540967c34845333843929a19427f75b93ac3a9e73881b19a2cf1cbc72c00a60428afd375206ead4c157e811e13db56b211e48d1b1125711d0f22fafc05f12056053d4080039821f3002e6b15
  | 4, 0 => 0x2aad74c62a3720ed2a227d5b290f4cae28c4dc2b26d845cd26d2ac7126c515812664c137265f7b2a25a085b32568580024771a76244c3f29244c360921eb3a06215c182921253ea91fbae74f1ecfbf491d52fd2b1c1ff0d41be9c0601b5382df17cf24031792b832174f07aa16711aeb164498fc161d964c15bfb5fe15abe44a13f4964f13c27719130f37bd12df080712c01333123dbcf4118c0ce51100deb610ac9728106dbb970e9df5f90e7930210e132b330d5bdb060cce55720beb89510b78af2b0b54872b0aec2e9e0aa9d6fb09ae829e07f0497707cdb2af074c2095065d0b3305b94eff054bdea203d14c7a02aaf07f02657c6900f5e62700c1b73a
  | 4, 1 => 0x4e3bc8364d981e1b4c88dc384c76d65c4c65d9524c275b484abd48b54ab73cbe4aa0512b48bf80224876ae03475903f4472081d7468768b546513841463af03f46270d6e46024e7745d25375455c551944623d58437cbc25435c7879430e43e642fc855d42632b4641eb404e410f6c00410c7dc64068f72f404895dc3f0a66273ef548d63dc6eb1a3ca3d93e3c292c433b6f09c73b2db05f3ac3a9e73a859b1739d8e02b39217f6b38a0c772384ac93d37c6182f379dc900377687b23675334a3648531c34ca03e334952aa933aef5c03300d09632dcea8632ce634c32b24cd03292f9ac31dace3b31b9002331b30cf42f5860462f222fd22c8c8b412c150b9f
  | 4, 2 => 0x796bce8278cc3223778a990276b877d676141fe8759080af73b51fba72ad7fb37230660b70a6b8ff707734936e85a1d26e56f6a56df224f56c3452aa6bf7c3ce6bbcce896ab7f23969ddd4c4686a1ef3673a7f2766c1c9906681343f664a980a65d6d855650a657f64ce8362636d1fcd635343f0624eb12b61e9020761739dd061136a446031530f601b175b5fca5c625fbfa37b5e64b55a5e5dc1785e3395865d90492b5d493c095c8bb6665c6e49b05a118b9d58c7f30d5835c96b56761afd565cb6b556382a53562b89085620150b56165e2f55aa3b4154384a4253d05420525bea9251d88ff4516b210950ff5a8c5067791d4fee87874fc661674ea0686f
  | 4, 3 => 0xa8b826fda8504a14a72f27eea6fa347aa61e845ea5c8a107a59a053ba4bc9fd1a3660aada2717cada20901a9a0a8fd91a012f9439f81c1ee9eae7e629e8d8b429e784dee9cc165059c8b34919c7adf4d9ba3886f9b0230bc9981672a98e2316d98d59022983dbf5d95789030956b345993f43b0c935ed618932efc879258394691967232917dd338914f40749122a0fe8f8b4ace8e7d33538e6a56438e595efb8d5196268bcc6c4d8b96e5d58a149f2689c8e32b89650a9f89426fdb88ef1dde88ec5a5e881238bc87d89f7886feb39d86e0eb29860b641b8552cd0b85072b358236225d81341d117c89781f7bdc41d87bdbed987b0644d57aaad45f79a37874
  | 4, 4 => 0xccd595e0cc902fabcc242c38cbe4701dcaf2e812c9d4e395c92345d7c65ad1a9c61ce3cfc5dadd17c58fcdc9c573e5c7c48d0857c2ec782cc28d8b43c222749dc1feab25c0b6beb3c097d6e4c06df7cfc05983c3c0527765c017e252bf02c991be598c95be147df3bd5a2a7dbd334e28bcef6661ba9a21e0b98afda2b9525e65b91878cdb891f115b82042b5b7ea1241b7d063b9b726f5eab6d27085b6329416b6100a54b3bf20cbb3b85b74b39f4275b3345298b31d5154b23b7655b1e41d79b10e9bc3b0e96094b05e1780b0034c70affce69aaf7dfd12af6c00d1ad461ac5ad27ea52acffd483acffb55bacf222b3ace4f142ac1a23c3a9f7ee37a8e734cc
  | 4, 5 => 0xfda2e5cafd96447ffc6968fcfc29537ffb1c0ce7fb0c01c9faa535b9fa9aef6df9bfedfff8c19f86f74ad7c7f725e048f6794261f1a36c00f19a091ff138caf9f0ada782f06d8c93ef56050aeee871b8ee022a98ed711a38ec0c5275ead56fb0ea80d5c6e92e39aee766a6ebe752269de6a714b8e65f497ae6060093e5a48015e4cced37e4782587e4108a4ee3200e26e2f1fa9de1f01e6edfc3b8dede4d8f89ddaefc40dd8e3d23dd57ec36dca2ee36dc836ba5dc38efd7daf8ec08daa77400da8e11bed526f9bfd4394036d3a66741d36fd040d29ac4acd106fcefd0da7f21d09ac461cf3166fccf0486ce
  | 5, 0 => 0xcc9d8350c8129690c6a680a0c4e1af20c3031440c1b642b0be385490bdb8de70bb5193e0b9d7da70afd1af30aa819660a9ed4870a52c01809c19edd09b87a770982a50a094735c20935e1c208e4bec508d010fd08aec0ce088fc13e0861316d084de90c084b23b007f238ae07958bad076544d3074f1fde07317183071e49400705ff0506fc084b06b19df906aa428206a973f7065d3d590572e7a90565cf3d053de0eb052083e704eab53c04b3954304acf974045dd3cc03f7a40b03c84656032bb4cc02de112f0268e32c02620266025e508401d7fe9c01b369de01b0da2c0170127f015e2b91015474d60120f50d00f0f7d200cf1e8e0081e95100151d28
  | 5, 1 => 0x1768039c172c9edc1727de7d16e00b6316c82cb9169c41ef1692fa08168abb4f16827204163e4287160dc9d815ffe28815fe683415c7d8c5152782b814d9ca7014beaaf214a4b200147ca21714732e6c14390a691419d614141710ed1412610513f3a2301388ab8e13252d4a129149cc125b452f123d766411fac7d011e3c7fe11e323be116d3044114cacdb10db8f9d10ce1ec310b44504107ccc2b105afeac10306e62102c0afa100308eb100048160fe1a8740f4cb4460f3e842d0f3882430f25242b0eb3078d0e8bff0b0e892fc40e696beb0e62efad0dfd394e0dd5ef0e0dd09ea60dbc86a40da72ba50d9470d50d2b58b30d28bfdc0d024bcf0ce0e782
  | 5, 2 => 0x235339c522f4695d227d76022251ff68223159e9222d90072219ec7622094a8b220256a921971085215bed4a215529a22117784220fcad2520f75b5a20f4f61620cce04720ac7ea42079e93120232cb22012dee11ffca32d1fec9ea41fbae74f1f7949a41f4400ec1f1d5d6b1ea91a451ea71a591e702fe71e46412c1e3f4d4a1e358a651e2b10ba1e0adffc1dd8f9c31d9e9a811d9b67cf1d9998ed1d71d4fd1d41fc761cc442fa1c83ec4f1c6d42381c57ee821c4fd5821c4b85811c378d041bba37bb1b2ebe321aea0eee1ac1a00b19c2bfe619aa27221995accb1965cce8195d11de195ba19d18d2fb2318c8c420189f1aee180f632b1791da4217879146
  | 5, 3 => 0x30c4b53a309c702a30843acc3058c0652fd678f22fbb95322f6f14e72f5a073d2f5860462f25560b2f222fd22ef30acf2e672da42e61a2d32e3d29142df5eb342ddc7acf2dd3b0c72d7c113b2d6cede02ca5c51b2c060c842befc6e02bc607db2b7aafee2afc329d2a43abb729d6dfe129bf609629b13d0629acad44295e1a1f292639f42916d25828fcdfcd28d0247728c9695b2856925a281b3e4727e70f5a27717422277100c2276a4e4d2761067a2747b56f274262f9271c0af9266f7969262f3b9c262c23dc25ef2e3425dd836025b26c9c25a9f5f8254d6443254a09ad24eaf54e247d35e924771a762468e730244ca1a4239759de23910424238ec11c
  | 5, 4 => 0x3e34a48a3e13f52c3dcee1bd3d1fcb703cebb2d43ca52f1e3c7776ac3c5ea9663c432c1c3bbd796a3b1828e53ae911df3ae7d0a73ae393553abdcf323aa243643a78491839f1db9939e56b5339a7e8db397c2e233974e3e6396315143958205138ee7f1a38c5fb8638b165053882791f3823fe853804c23c37fbe8b637e0ef8137aa5eb1379313b737866f113758db6636eb192b36a75b37369a03a8367ff6ad3649c63935a90238359e8841358cfa84356c8890356492d4355c5a4933e4ee1633d6f3c633bb8756336a6476331d4d4f328f0b853279df4b32450b8c3236c2c831e189b731df89cb31c3924f319c0e4f3144511731066b1730d3dabe30cbe07c
  | 5, 5 => 0x4cc978274c0777b84bd252364b736d774b3cfb964b3556a24b13f6854af9f4564ae1a1674a5d6e934a241bc449dbb85049aa6efd497b25394910922648cbcb9048bf802248bda7f9489bf1164837026748327acf481a67fe48055a2148052aaa47abf32c472d29ea4712f20746ddfe9346c276fb4684d0d5466710ac4656d1594618114d46073f5146024e7745ecefed4596361345846c29455665ca452dd6fb44f15a014478554b43b5700a438696ef430e43e642fc855d42ed864242cfde7242cb120c41eccbc241ccbdbf41ac7d96417f879241676f02414fe1d6414f5b9b4122f7844114ea41410f6c0041006ce540174a3b3f658c073eb96c723e92487b
  | 5, 6 => 0x5a82c9205a4a35135a0242a659deb6dd59d783b55992ad1d5990292c598f40cb592e034458c3bd3f58b71bf45843f2b0581f4b2f581edb6c58040cce574635625722f9d856bf06615694a492567eff6f565d01215645c51a55fa001055f3d46d555a0b965545d1d354dbb4e454da6335546fa0ed540ce6b353639fec535b9afd5346aa80533a63bf52d83cd952916cdf5205b3f851b63498518c9852515c790d5147d57b51042cd050ff354a50d6f14a50cd2aad50abe2295082ca554ffd24aa4fe716894fe0b0b34fbb12c84fb1818e4f6cd6a04f577c8a4eaf5a494ea3d3374e6a39784e3aeacd4de7ae424d9404604d6a632d4d4e38404d4d36414cd0e2f1
  | 5, 7 => 0x6899b2cf687cb27b6862c99c6834c420681424566806c501679aee0e6710b3c066f36f7966dbc04c65d63a9a65ce415265a6801c658f5e276578e117652362f064e44168645746f16453d40e644cb1436403955063e127f56395e01763767e4c6361f67662d0424562c92c53626a2d9462697a54624a6bf461e9020761e2753e61aaf3376176eefd60fe384b60e2e2a260d32b00607ba0fd605f4d416051c1e8604e749d603d4ddc5ffbac6b5fc7ce9d5f634dc05f5887305f23304a5eeb704f5e3d56ae5dc0b3195dbbef845d6b6dd35d69a1635d4538305c8091a95c6e49b05c67da545c5f4a955c52ff2c5c1c1f025bef5c035b8cab0a5b43d9fb5b2f8bbf
  | 5, 8 => 0x75f1962675db4fb375d10a4a756cde6375612056752b52667519bb5c750ac3d874fb71a574b3d2c874650d0a7461430f73ee583173ae345873abece173aa2f2d738a315a737be103727e8ec571f8f1c771f2036e7196a4a571056b2b70e8ab1970caec6670c6309b70be493a7094df4c701596f96fe7ae656fde726c6f9c06236f7dafcd6f6bc4636f67b9d36f063d9a6ed9173e6eba0fb56eab58dc6ea7c7856e9c42ba6e67fb316e3fd4996e0726606df224f56d4c658e6cccf6586c81ad396c73f9c46bda00cd6b4ecdfd6ae6f6f26ab5ad066a81d0996a5b304c6a21dd7d69ed79d169ddd4c469d97a09696691be68d60ea468d4e05b68c940dd68b3decd
  | 5, 9 => 0x842b52f383bd106a83b10e86839946f28393a1d0833ccb0882d5c4b681e036f7818a373c81831c8580fb55b980edf370807962b6804f83a1803eebfd8011cfdf7ff96e247f8d50a47f8677f87f432cc57f4005a57ecf02567e7cbed17e598b9a7e35fc2a7e3159a27e2239197dc90b447dc42c327d92c6597d820ed57d72073c7cd2d2eb7c89781f7c6735be7c21a4f87c0f114a7be87e4e7bd301f67b8c3a637b5da2627b49ab467ae098ff7a3223ef7a2ec53579e7836a79b152f6798902d4798142b278ca4b8378ba452978a1752078926094789079297875334a7810c3237801950377c33c61776f8041771adf507713dfa77658c02e7652266776141fe8
  | 5, 10 => 0x8fc3eaba8f96e71b8f867e048f60b6a78f4780bc8ef934e88ee7445a8e5fd7478e35e5068e2fcaea8e03bf888de5f4b18d9d670a8d8ba8818d839d798d7d9de38d6ff02a8d1134728cd3e4698c252c538bcca44d8bb440378b9e8f248b4211188ad473e48ab939c98a37f4ee89dbd3418950959a8921a23c88ebcae788bfcbb188a54dd58884cad28838c264882bd4088810ac9587fd623e87613c028756ab2f874a710487406f7b8735f0b68719c60586feb39d86feb18a86f4177c86d24f40868aded1864adbad8649fc988643139385e9caac85b2a79685a6dfa285972e5d859703a0858a0d7a8587a68e8583199884d4a58184b5a14b84473ed18441b93e
  | 5, 11 => 0x9dc023059dbd4bc09d6fc8f59d098c519d07c8ca9cc062379cbba6b79ca689659c974a639c79d4429c79a0d59c64f7779c4d33159bd032639bba55379bb8ef629b8b010e9b6f75cd9b3daacc9b0878569aefcbe29ae784289a6f9d909a5e15a89a2c86ee9a0a3a4a9970388c9941429c990f3f6698e562ff98da40c3986c52a6980facca979c8cb396ef79b796c06c69969ade58965d0c7a9601fc7395b645de95aaf9f2959b5f1c9592d640952d84f895177d15950a723794d22807949861fc945f04c89387f31393515c1292f8097f92c49f5a924d9c7591d02bb991c45f66919d30bc9193c3f3917dd33891032ce4907c50339067e28e9022fe638fd048e2
  | 5, 12 => 0xad30bc3bacf762b0acf558c4accb79afac78252bac37cd3bab455871aae738dcaac1c22eaab6fb82a994c2b6a8fe06f7a88a08e4a8860ce2a858b68fa80b6768a7d8973ba7b51e29a76625afa74832bda7402b2ea710ed9aa70a29ada6fd6cd4a6f23cd6a6d91a4fa6cf8c91a6a9c46ca6927e36a688a08aa676892ba640d54ca619ddb3a5eb7ddea5e78c65a5a348c3a58a7978a5860be7a4105ff6a34ccabba33b0c32a30145b8a2f7c798a2845312a2822732a26fb27aa25d8f3aa2494682a22b9cf5a14df2d5a137a7d3a113e600a0ebb529a0c89a53a07a0ca79fd456449fc6456d9f9f510f9f900f289f5d440c9f4a8e769eb5cfe19e7a808a9e2f1b5b
  | 5, 13 => 0xba419902ba07fc03b9043f25b8d98466b8c2e8eab8b723fbb8ad7f39b8814819b8749894b86f268ab8139d58b7b2ee1cb7634e0bb755253db72f1013b72c6399b65ace33b645556bb5c37e8eb5a988f9b5a724e5b58fae63b57eb71bb5058be7b4ff49ecb4e96069b47a33c7b46cf7e8b46aa33fb399a66db34b8815b30c88fab2f301d6b2d771ebb2cad819b2ac420db2a3dd4cb23e9c82b22aedb1b2256db5b184f7d2b16fd6feb15b8f5db0ee3b4bb08a62bfb075012cb06b085db05185b0b043c4f8aff18c23afbdf924af51d5a9af3504c1aeed0c4faebf4213ae7def00ae761a3eae5f5ab6ae5cfa3aae064349adf117d8adf0db2aade3b66aad3d4463
  | 5, 14 => 0xc71c2625c7189b43c709aed7c6f8458ac6b6768ac6a71a0ec68af379c5ebaa19c5938cacc5769d1cc573e5c7c56ca22bc54c2219c4f8b4ddc4bce472c4573584c4300942c3a8b046c26fcb4ac26d7433c183ea12c14a5b8ec0dbe466c0d771f9c0d30d19c07d2ccfc075be13c06df7cfc06ca95bc05ef8b4c007898dc003e921c0039cb5c002d83fbffae842bfd3961bbfd040cabfcef5f8bf63177dbf2582a5beb38962bde87088bdab24b3bd334e28bd1e8435bcf785dabcdb4307bcb6816ebcb51456bcacd085bca2df68bc82cd3abc4af4cebc2a1707bc03baedbbdb6806bbca9038bbaeac0dbbac1ad8baed8d9bbae1668cbaca3eaabaa96c26ba98ebcc
  | 5, 15 => 0xd503671cd4e82d17d49a26f2d3bb1c89d3b30d2cd3a66741d3988779d3976826d36b7282d3011eefd2e49aafd2ce36d3d2b22d65d2a19f05d276c3c5d2534c70d229e40ed21c960ad18dd6c1d16d98b7d15bca1bd1370472d11d4657d07dd17dd04f4769cfdd7f1dcfc5b973cfadc700cf57f0a4cf3c2a5fcf257720cedeba5ccedb11a2ce5abbf3ce54800ece30abcace1f8c9ace1e4839cde81a04cdd912c5cdd72715cd9eb74acd4d26edccefe047ccc8eefccc9b7c2ecc679555cbf8d5b8cb7d5a34cb72cf32cb47619ecb135e6fca9bbd7dca1c5b99ca1aeb06c9dcccb0c8e55ee7c8d6c0e0c8aeb713c847f7b8c7af3e81c7958e36c7751f6ac7261422
  | 5, 16 => 0xe47faa4ae40ff553e3cd2715e37804bce33fb3c4e2e04f76e257233ae1cac5ece1c8b963e16d968be16589fde11ef245e0f33619e0c609b9e0a530d7e077b685e0580566e04e7595e03dd0ede0015e6edfb2d70adf662fe0df0b5072de9978adde8dd9a3ddbe194dddaab533dd57ec36dcc9f9a2dc432733dc38efd7dbd0fff0db8c67d2dae18d5ddad72bfcdacdfda8daab27dcda85435ada80909dda696530d9fc28ebd9c07d25d9bcaa44d99fdf10d99c7ca2d960ce75d8af0c8ed884918bd859518dd833f3e3d80eb8b4d7b0afd5d7766248d75a51cbd732f190d7223ebad6ae20bad63f1363d62dfe99d5c70b38d5abc77fd5620d4dd542e5c5d5218509
  | 5, 17 => 0xf0e324a5f0c0b67ef0a6e3aaf054d6b3f0026914efe91a23efde14fdefcc3f19ef924ed6ef493bb6ef492c0bef265ff7ef102f1cef102adceee96a41ee679ff3ee37a30dedef1a14eddd5b8bed6e989ded28660eecf0a546ec993de7ec6ca651ec696376ec2b8227ebf69771ebf0422eebdac57beb735b7fead6991dead56fb0ead0603ceac67095eaa112ceea18acbfea04092de9f4eed3e9d57298e9580882e939e943e9240345e8d026c5e8b1101ce8ac5fd4e8726d9be7dc16d3e7bd2f04e7934fefe788c630e76b1472e73d3a72e6fe4692e6ac2085e6a3e1f4e66b32cee5c296c6e5b07890e5a50fd1e5401f32e52e107de4d0671ae4c5bc9de4953cd9
  | 5, 18 => 0xfc9d3e49fc7258b5fc6f807ffc5213c9fc29537ffc0b8b9efbb00253fb7326b3fb33d0b8faff73f6facbbf61fac1ce00faa535b9fa952860fa6726e9fa3df938f9f555b6f9f455d9f9ebca0af9ba6bfdf997eb12f97d1e85f971c79ef945d08bf90b500df8abbd26f88ed988f7fb6bf1f7e8d76ff7c01c81f7a7a401f7517551f73066ddf72fdda0f6d32e34f69be126f68b4d0af6782336f6561caff64080cef60e5294f55a79e4f503743ff50128d5f486daccf3dafe7ff3c398d9f3a05650f3521ca4f305966ef2ef1263f2ecd598f24c5cdef23fb4abf23e30a0f2184032f1fd0617f1bc5a0df19d343af1623399f14eeb22f1365513f126c3acf0e5e0b0
  | 5, 19 => 0xffe65423ffacf1c7ffa4f0bfff63f199fee8feb7fe9d9ed8fe4b91d9fe487f73fe418b91fe0fd99afe08e54afdd331f3fdd2ea63fd465ce9fd1cb711fcb17198fcb0857b
  | 6, 0 => 0x13b45aae137a88fd1318f67213159a4e12518a1a123d766411fbf13d11fac7d011f189ee11ce637311bc967a117a6ebe1162bb26114cacdb110e5d16108d6dfb107e9cd9107d60a21073d4a3106456270ff961120f1d4f220ee46b7e0e9dd9ce0e239eb20dd5ef0e0d8bff020cfc97570cee109c0cb26ec30cb0c0710c9536490c6db15d0c6a680a0c1f0e000bbdcae60b3298160a4423ee09559fcd0916179c08b8aa74089f33cb07ca88f70758a4b006fc084b068b8800065beee505fd5b98053de0eb0516515404971f27041fd705040f9ee503b6595c02de112f0232bda801fc841c0170127f0143c50100f0f7d200d2cec200c6acbb00bf5a2e00276699
  | 6, 1 => 0x24de895924b442f7246bb5092458c7552427675d241d4e5323e17732237d110b23625cbf233e2fb222847708216e0155216351582151742e20cce04720c46e7420bdcc17209774912061d50f20426ff6203d2ca42012dee11fe5ed231fd30aa21fce3c3a1fcdac661fbae74f1face0891f6655fc1e46412c1e3fc1051e3f4d4a1e358a651e268b4a1e19c6431dc4750a1d96888e1d919b581d793c9f1cbeb3591c6d42381c4fd5821babc2941b27ec1c1abf489a1ab8ea191a8c5d501a0e430b1995accb19421b8b188fb270182129ae17a1d4e016be2ba416a993be16a29913163e428715ca6508157dfcbb1502b3ab14ba50371426c87513d2224a13bcccb0
  | 6, 2 => 0x3686c9cc359a0ff73542839334ee3c503499b06f34225f2a33e4ee1633cfe40333ab47e93380075e337bd49d32dbd398328c7aad3237c454323545cd32227313320176c331e189b731c97665317830773155c7bc30cbe07c305e65283058c06530426352302f7f702ff722cb2f7ab1342e7477fe2e672da42e5ce8c32e33539c2dd41b8d2dd3b0c72d15b2c82c7a8afd2c100d5c2c08f66c2be958a62b832bec2b60b1d12b5a38e42b3059cf2ae931522ada44522aac4f872a9081922a70021029bf609629a703d029999734299687c8293ab39028f9ea3a28b66c2d2844556e280f9e2127f476ae27bc766a27a2dd1227935e962783a867271c0af9255d20cc
  | 6, 3 => 0x4a1f669f4a13515249f6935349f314bd49aa6efd49a63be64964c3174926913c490ff18948f3301948a738e648509f2348476cbe47cd49bb478290824769b00847262b3a46e268c9468a39f045ecefed455ae28544fe51e344f565784421c37643839dd5437ad2c4431ed64b4318d0d442d74538425f623e41b38e97416bc30e4131bcee4114ea4140f7b01940cf7f423fe5749c3faa0f863f904bf93f3fdaf63f08f0b43e3740d13e1787fc3e0563833dc3e2e03c9f70d03c87552c3be403123bca0a203bb48dc83b4b41b53b0c847d3ae7d0a73aca590b39a7e8db38ed936338d81a4f3882791f3800e7bd37f376e33728610b3726a6e33702131136a43682
  | 6, 4 => 0x605073746013d73a5fa7d13f5f8f9c1d5f634dc05ea5d7675e98b8775e3d3ec55e099f4d5d1606c25cf912485c9d32895c909a9e5c89eaf45c5e339a5c49674a5bdd6f095acdc93c5aa9db335a9fccc95a2630c359f055ac598f40cb596a63ac595c1ae8592ec8b758f343c758e8093e58c48c98589acb7d584e7c4656b6aa0b56a42bcf566162e955a748a75597d1b055152d4e54ebfe0954d31b0053d9c15753cb1d3b532813f1528ae3b351940cc751554ac750c8629350b4682e509dca56507949fc5040efe9503c2a784e3aeacd4e0334ef4dbd02604d94237d4d10a3b14d02db804c6f61cd4c2c42b44c06b8254b238a544afeec724a7891e54a3abaf4
  | 6, 5 => 0x77161f9976d6d9ae7608388a75a50a60758f9198754f335c74cc0a5b74cbf73073f63b1173cc3af8738a315a72b5b2607298c597720dae277202970771c040997147ddb070caec667094e4687051442e6fe300196fde726c6efccbdb6e86f1a16e67fb316e1475e36d2c97716d15c5bb6c1b06786bfca8066bd916aa6b61244d6af728886a7a24be6a21dd7d69f5792069d97a0969312ed56899b2cf6834c42068085fc3672bcafc6710b3c066dbc04c66c32836668268046645b3a565b5203965440bea648dba396424cfef6403955063cf9221626c9aee6244243961e3275261ae9954617cb57a613ba46160f571d2608d6d446059882c6058469f6051c1e8
  | 6, 6 => 0x88a54dd588083ac2879233e58756ee26871e73af868fea9e8663ed938654e0008533794e851cbea084b43a9184a986b684941f58843804988402cd1183cd53da8393a1d083673d73831d3b798285997581e3a36a81e036f7819149778115ff0680b8d942807962b6804f83a1804e352d800c08e37ff96e247fe38c177fc9e4ab7fba74437f49f9f97ed86a567e74113a7df672ba7df19bd27dcd5ae67d483bb77c70acdb7c4e6ee57c26f14c7c12c6ab7c088cdf7bbcc2a87b3afd9f7b301d977aee79cd7ae1cc027a3e34e07a1b738279a4473e793b922178ed8fab78e5caf77826769478247a4177f551e777d13a4977c869c377bc7acf77a8227577334466
  | 6, 7 => 0x9a2c86ee9a14481b99a208f79955506a9949cbf999330d2b992c389698c33da398c0fff498bbfcc598995e8e98758bd3980c8a49978f8c23977fb57d977d3d9c973aef1996d76d9f96a2744c961f70ec960124e295fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df019274261d91a67efe918653129167163a91032ce4901a8c909014d36690127627900c538b8ffa387b8f8821bc8f4780bc8ee8e5178e2d73338dc125a48cd412cf8c2ce74c8c2983ba8c0f4c408bd40c478b5ee6068b5e8acf8af4ea418aba63368ab939c989b7e9ab899b077d89917c1f896d46be8954bb5f893bd29b
  | 6, 8 => 0xb17e4e9cb1679528b0e3d783b0c1e12ab01eb719b01037e0afa94676aed4c7cdade3b66aadbee75dabf8c158abd1ce00abadfb45aaca9169aabe9f12aab824efaab6fb82a98c50e3a9578f43a9399454a9050f13a8af8f5ca732e9f7a66b02e7a5e78c65a55b544aa5499956a547fd17a4ce7f55a49b422ba33b3f73a326021fa30dd66ea2f85a16a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1537116a138e8c2a0ce4e93a0ca0feca05598a79fa82ea49f58456f9f4d40e79f47bbb29ee135369e7a808a9e2f1b5b9dcdfd5f9d6fc8f59d60278a9d2d330c9cd7c86e9cc9eb919be0d8e19b13b0519afc5c499ab8b7ce9ab057009a8677eb9a8478e9
  | 6, 9 => 0xc4edefccc4cc410ec4421c25c3e0fed7c3dcc8edc39557abc33703dec300d66fc26d7433c25502c8c216fef1c200fca8c1e72d5ec167c752c11f18b5c0913df2c09048bdc0689cc3c021465fc003e921bf8b44f0bf1e0518bdc03678bdbcc3dcbdb3e450bd27e8bbbd1e4c92bd158983bcdb9dfebc97c672bc770586bc67b668bc4af4cebc2fca57bc2f4f9abc2d8309bc1b571dbb8024b6bb1d02e4baed8d9bba4012e6ba07fc03b9cdc7a0b990d910b9586fefb917a88ab8bf053ab8b91c13b8b6c53cb8660fa5b7f033fdb7634e0bb74b3e38b74203acb676c421b65ace33b5eea7e8b4b100a1b4368c92b3f83c3eb34a8473b2d0f0e0b2c3e744b193d19c
  | 6, 10 => 0xdaa1994bd94ee17bd8e0665fd8d80e0bd8d3399bd8b486f5d8af0c8ed78e28cad62ae13dd5bfeeb8d541c232d5067746d4a036c4d3e3d855d3c8b82fd3a66741d3976826d2af5e8dd2869fc0d228d5a5d1fce127d1f6bef8d16d98b7d14559c6d0bfbff8d04f4769d04b8feecffc5625cfab6502cf3c2a5fcf14380ccefdef5bce5e7691ce5abbf3ce22c4f4ce0cb97dcd974070cd10d5fecc898f34cc576b08cc42b533cc35c40ccbf350a5cbd18687cb045f54caf3b50fcadffcb6caae8294ca9bbd7dca821623ca33a57dca063748c927175ac9202378c8fa9c71c8393e20c74e1866c73f404fc730abb0c71353fdc6eb9d8dc5c14d79c54f379bc5475b0f
  | 6, 11 => 0xeb112028eaf7c09eeaddbe6feadcbe92ea18acbfe9bd5441e97bcb6ae920290ee909a3aee8f85e2ae8e3d4aae8a17212e8937318e86fb3aee7934fefe792017be766eb92e74409ade6cbbc2ce6a496e0e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4fb287ce4bbaa12e4716d0fe36a6108e3638e9fe334c597e30e0f1fe2e04f76e27d7739e1c42e7fe1933521e1077c27e0f33619e09dfbcce04f2be7e0015e6edeee27ecdeba314fde5fb41fde00f521dde2ecacddba8595ddb835e9ddb3e078dd53a166dce8d6aedcaa4c93dc657821dc3bf838dc2d1153dbfb497ddbacb6aadb925008db7409d2db399693dafbf2fedacdfda8dab80af6
  | 6, 12 => 0xfc5213c9fc0d8537fbdf5e92fb579f69facbbf61fab50422fa9f5b04fa6726e9fa63ce06fa4b085dfa0265aef9ba6bfdf979ff51f91bc0fbf8dd09adf8d00aecf8c7eac5f85def00f7d55f41f78bea83f76d0a1af6a2d07af6782336f62e76c6f5aafe1cf566c459f5013eedf50128d5f4e98e04f48b452bf365d986f32371f6f2efe03bf2bf0bd8f2a2b254f24c5cdef238b68ff226975ef2184e9af1b57346f1365899f101ad9ef0e60ae7f0cdc61bf08fac42f066946ef002dfd9f0026914efee9e34efa6e514efa45349ef860791ee4d150fee2bd2d8edb739eced80b709ed750da2ed559ca8ecb4ad0aec993de7ec8750edebf69771ebcf3f33eba48d01
  | 6, 13 => 0xfffb26d5ffd2a1d6ff63f199fe6ceccffd55c5cafd54fe89fd2be6b5fcf7cf8afcee17a1
  | 7, 0 => 0xfacbbf61fa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb02de112f00f0f7d2
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00000000000000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000a0a0a0a0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000c8c8c8c800000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaa0000
  | 0, 2 => 0xcccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff
  | 0, 3 => 0xffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccc
  | 0, 4 => 0xf000f000f000f000000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f
  | 0, 5 => 0x30303030303030300000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f0f0f0f0f0
  | 0, 6 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008080808080808080000000000000000000000000000000000000000000000000505050505050505
  | 0, 7 => 0xf0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c
  | 0, 8 => 0x30303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022222222aaaaaaaa000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff
  | 0, 9 => 0x373737373737373700000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003300330033003300
  | 0, 10 => 0x5555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050505050f0f0f0f0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000044444444cccccccc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f0000000000000000000000000000000000000000000000003f3f3f3f00000000
  | 0, 11 => 0x808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff00000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000005555555500000000
  | 0, 12 => 0x88888888880088000000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000888888008888880000000000000000000000000000000000000000000000000088888080888880800000000000000000000000000000000000000000000000008888000088880000000000000000000000000000000000000000000000000000888088808880888000000000000000000000000000000000000000000000000088008800880088000000000000000000000000000000000000000000000000008800000088000000
  | 0, 13 => 0x8888ffff8888ffff0000000000000000000000000000000000000000000000008888cccc8888cccc0000000000000000000000000000000000000000000000008888aaaa8888aaaa00000000000000000000000000000000000000000000000088888888cccccccc00000000000000000000000000000000000000000000000088888888c8c8c8c800000000000000000000000000000000000000000000000088888888aaaaaaaa00000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000008888888888880000
  | 0, 14 => 0xa0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088ff88ff88ff88ff00000000000000000000000000000000000000000000000088cccccc88cccccc00000000000000000000000000000000000000000000000088cc88cc88cc88cc00000000000000000000000000000000000000000000000088aa88aa88aa88aa
  | 0, 15 => 0xa8a88888a8a88888000000000000000000000000000000000000000000000000a8a80000a8a80000000000000000000000000000000000000000000000000000a8a0a8a0a8a0a8a0000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000a800a800a800a800000000000000000000000000000000000000000000000000a0a0a0a0f0f0f0f0000000000000000000000000000000000000000000000000a0a0a0a0aaaaaaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | 1, 0 => 0xaa00aa0088008800000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa00a000aa00a000000000000000000000000000000000000000000000000000aa008800aa008800000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000a8a8a0a0a8a8a0a0
  | 1, 1 => 0xaa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00ffffaa00ffff000000000000000000000000000000000000000000000000aa00ff00aa00ff00000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00aa000000
  | 1, 2 => 0xaaa00000aaa00000000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa88aa88aa00aa00000000000000000000000000000000000000000000000000aa88aa8888888888000000000000000000000000000000000000000000000000aa88aa00aa88aa00000000000000000000000000000000000000000000000000aa888888aa888888000000000000000000000000000000000000000000000000aa880000aa880000000000000000000000000000000000000000000000000000aa80aa80aa80aa80
  | 1, 3 => 0xaaaa0000aa000000000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaa0aaa0aa00aa00000000000000000000000000000000000000000000000000aaa0aa00aaa0aa00000000000000000000000000000000000000000000000000aaa0a0a0aaa0a0a0
  | 1, 4 => 0xaaaa888888888888000000000000000000000000000000000000000000000000aaaa8800aaaa8800000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 1, 5 => 0xaaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8888aaaa0000
  | 1, 6 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00
  | 1, 7 => 0xaaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0
  | 1, 8 => 0xaaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0
  | 1, 9 => 0xaaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb000000000000000000000000000000000000000000000000aaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff
  | 1, 10 => 0xaaffaaffaaaaaaaa000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aaff00ffaaff00ff000000000000000000000000000000000000000000000000aaff0000aaff0000000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000aaafaaafaaafaaaf
  | 1, 11 => 0xbb00ff00bb00ff00000000000000000000000000000000000000000000000000bb00bb00bb00bb00000000000000000000000000000000000000000000000000babababababababa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afafafafaaaaaaaa000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000aaffffffaaffffff000000000000000000000000000000000000000000000000aaffaaffaaffaaff
  | 1, 12 => 0xbbbbffffbbbbffff000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbbbbbbbaaaaaaaa000000000000000000000000000000000000000000000000bbbbaaaabbbbaaaa000000000000000000000000000000000000000000000000bbbb3333bbbb3333000000000000000000000000000000000000000000000000bbbb0000bbbb0000000000000000000000000000000000000000000000000000bbaabbaabbaabbaa000000000000000000000000000000000000000000000000bb33bb33bb33bb33
  | 1, 13 => 0xc0c0c0c0cccccccc000000000000000000000000000000000000000000000000c0c0c0c0c8c8c8c8000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbffbbffbbffbbff000000000000000000000000000000000000000000000000bbff0000bbff0000
  | 1, 14 => 0xc8c8c0c0c8c8c0c0000000000000000000000000000000000000000000000000c8c88888c8c88888000000000000000000000000000000000000000000000000c8c80000c8c80000000000000000000000000000000000000000000000000000c8c0c8c0c8c0c8c0000000000000000000000000000000000000000000000000c8c0c0c0c8c0c0c0000000000000000000000000000000000000000000000000c888c888c888c888000000000000000000000000000000000000000000000000c800c800c800c800000000000000000000000000000000000000000000000000c0c0c0c0f0f0f0f0
  | 1, 15 => 0xc8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c8c8c8c0c0000000000000000000000000000000000000000000000000c8c8c8c8c8c0c8c0000000000000000000000000000000000000000000000000c8c8c8c888888888000000000000000000000000000000000000000000000000c8c8c8c800000000000000000000000000000000000000000000000000000000c8c8c8c0c8c8c8c0000000000000000000000000000000000000000000000000c8c8c888c8c8c888000000000000000000000000000000000000000000000000c8c8c800c8c8c800
  | 2, 0 => 0xcc88cc8888888888000000000000000000000000000000000000000000000000cc00cc00cccccccc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0088008800000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8ccc8ccc8ccc8cc000000000000000000000000000000000000000000000000c8c8ccccc8c8cccc
  | 2, 1 => 0xcccc000000000000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ccc8ccc8c8c8c8c8000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000ccc0ccc0c8c0c8c0000000000000000000000000000000000000000000000000ccc0cc00ccc0cc00000000000000000000000000000000000000000000000000ccc0c0c0ccc0c0c0000000000000000000000000000000000000000000000000cc88cc88cc88cc88
  | 2, 2 => 0xccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0c8c8c0c0000000000000000000000000000000000000000000000000ccccc000ccccc000000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc888888888888000000000000000000000000000000000000000000000000cccc0000cccccccc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000088880000
  | 2, 3 => 0xcccccccc88880000000000000000000000000000000000000000000000000000cccccccc88008800000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8000000000000000000000000000000000000000000000000ccccc8c8c8c8c8c8
  | 2, 4 => 0xcccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ccccccccc8c8c0c0000000000000000000000000000000000000000000000000ccccccccc8c0c8c0000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000cccccccc88888888
  | 2, 5 => 0xccccffffccccffff000000000000000000000000000000000000000000000000ccccffffcccccccc000000000000000000000000000000000000000000000000cccccfcfcccccfcf000000000000000000000000000000000000000000000000ccccccffccccccff000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0
  | 2, 6 => 0xdddddddddddddddd000000000000000000000000000000000000000000000000ddddddddcccccccc000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcfcfcfcccccccc000000000000000000000000000000000000000000000000cdcdcdcdcdcdcdcd000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccffccffcccccccc000000000000000000000000000000000000000000000000cccfcccfcccfcccf
  | 2, 7 => 0xeaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeac0c0eaeac0c0000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000eac0eac0eac0eac0000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 2, 8 => 0xeeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee00aa00aa00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeac8c8c8c8
  | 2, 9 => 0xeeeeccccaaaa0000000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee0000aaaa0000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc000000000000000000000000000000000000000000000000eecceeccaa00aa00
  | 2, 10 => 0xf0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc
  | 2, 11 => 0xf0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0c0f000f0c0f000000000000000000000000000000000000000000000000000f0c0c0c0f0c0c0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f0f0f0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000
  | 2, 12 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0c000f0f0c000000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f00000f0f0f0f0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000
  | 2, 13 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0
  | 2, 14 => 0xf0f0fffff0f0f0f0000000000000000000000000000000000000000000000000f0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0fafafafa000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0
  | 2, 15 => 0xf5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f5f5f5f5f0f0f0f0000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f3f3f3f3f0f0f0f0000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0fff0fff0f0f0f0000000000000000000000000000000000000000000000000f0f3f0f3f0f3f0f3000000000000000000000000000000000000000000000000f0f0fffff0f0ffff
  | 3, 0 => 0xf8f8f8f888888888000000000000000000000000000000000000000000000000f8f8f0f0f8f8f0f0000000000000000000000000000000000000000000000000f8f88888f8f88888000000000000000000000000000000000000000000000000f8f80000f8f80000000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f8f0f0f0f8f0f0f0000000000000000000000000000000000000000000000000f888f888f888f888000000000000000000000000000000000000000000000000f800f800f800f800
  | 3, 1 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000fa00fa00aa00aa00000000000000000000000000000000000000000000000000fa00f000fa00f000000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000fa000000fa000000000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f8f8f8f8c8c8c8c8
  | 3, 2 => 0xfac8fac8fac8fac8000000000000000000000000000000000000000000000000fac8fac8c8c8c8c8000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaf000faaaf000000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000faaa0000faaa0000000000000000000000000000000000000000000000000000fa00ff00fa00ff00
  | 3, 3 => 0xfaf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0faf0c8c0c8c0000000000000000000000000000000000000000000000000faf0faf0aa00aa00000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0000000000000000000000000000000000000000000000000faf0aa00faf0aa00000000000000000000000000000000000000000000000000faf00000faf00000000000000000000000000000000000000000000000000000faeafaeafaeafaea
  | 3, 4 => 0xfafaeaeafafaeaea000000000000000000000000000000000000000000000000fafac8c8fafac8c8000000000000000000000000000000000000000000000000fafac8c8c8c8c8c8000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000faf8faf8faf8faf8
  | 3, 5 => 0xfafafaf0fafafaf0000000000000000000000000000000000000000000000000fafafaaafafafaaa000000000000000000000000000000000000000000000000fafafa00fafafa00000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaf0f0c8c8c0c0000000000000000000000000000000000000000000000000fafaf0f0aaaa0000
  | 3, 6 => 0xfafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000
  | 3, 7 => 0xfafffafffafffaff000000000000000000000000000000000000000000000000faff0000faff0000000000000000000000000000000000000000000000000000fafafffffafaffff000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaf0faf0
  | 3, 8 => 0xfcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fbfbfbfbfbfbfbfb
  | 3, 9 => 0xfcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfcc8c8c8c8000000000000000000000000000000000000000000000000fcfcfcfca8a8a8a8000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc
  | 3, 10 => 0xfefefefefefefefe000000000000000000000000000000000000000000000000fefefefefafafafa000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcf8f8f8f8000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0
  | 3, 11 => 0xff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff00aa00aa00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff000000aa000000000000000000000000000000000000000000000000000000ff00000000000000
  | 3, 12 => 0xff00ff00fa00fa00000000000000000000000000000000000000000000000000ff00ff00fa00f000000000000000000000000000000000000000000000000000ff00ff00f800f800000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff00aa000000000000000000000000000000000000000000000000000000ff00ff0088008800
  | 3, 13 => 0xff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fc00fc00
  | 3, 14 => 0xffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa0000aaaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff8888888888000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33
  | 3, 15 => 0xffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaafaaafaaa000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaff00aaaa0000000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa
  | 4, 0 => 0xffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc8ffc8ffc8ffc8000000000000000000000000000000000000000000000000ffc8ffc8c8c8c8c8000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa
  | 4, 1 => 0xffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffccf0c0f0c0000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffccaa88aa88000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00
  | 4, 2 => 0xfff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeecccccccc000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa
  | 4, 3 => 0xfffafffaaaaaaaaa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0faf0faf0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0ccc0ccc0000000000000000000000000000000000000000000000000fff0fff0aaa0aaa0000000000000000000000000000000000000000000000000fff0fff000000000
  | 4, 4 => 0xffff000088880000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffafafafafa000000000000000000000000000000000000000000000000fffafffaf0f0f0f0
  | 4, 5 => 0xffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ffff0000faf00000000000000000000000000000000000000000000000000000ffff0000f8f80000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff0000aa000000
  | 4, 6 => 0xffff3333ffff3333000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ff000000
  | 4, 7 => 0xffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffaa00aa00aa00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff888888888888000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 4, 8 => 0xffffc8c8ffffc8c8000000000000000000000000000000000000000000000000ffffc8c8c8c8c8c8000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc000ffffc000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaafafaaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa
  | 4, 9 => 0xffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffccccf0f0c0c0000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffccccaaaa8888000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000
  | 4, 10 => 0xfffff0f0ccccc0c0000000000000000000000000000000000000000000000000fffff0f0aaaaa0a0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000ffffeeeeaaaaaaaa
  | 4, 11 => 0xfffffafafffffafa000000000000000000000000000000000000000000000000fffffafafafafafa000000000000000000000000000000000000000000000000fffffafaf0f0f0f0000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0fafaf0f0000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0
  | 4, 12 => 0xffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff00f0f0f000000000000000000000000000000000000000000000000000ffffff00cccccc00000000000000000000000000000000000000000000000000ffffff00aaaaaa00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcf0f0f0f0000000000000000000000000000000000000000000000000fffffcfccccccccc
  | 4, 13 => 0xffffffccffffffcc000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000
  | 4, 14 => 0xffffffff0a0a0a0a000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0f0f0f0f0000000000000000000000000000000000000000000000000fffffff000000000
  | 4, 15 => 0xffffffff88888888000000000000000000000000000000000000000000000000ffffffff88880000000000000000000000000000000000000000000000000000ffffffff88008800000000000000000000000000000000000000000000000000ffffffff88000000000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f
  | 5, 0 => 0xffffffffaaaa8888000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaaa0aaa0000000000000000000000000000000000000000000000000ffffffffaa88aa88000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa8a8a8a8000000000000000000000000000000000000000000000000ffffffffa0a0a0a0
  | 5, 1 => 0xffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffc000c000000000000000000000000000000000000000000000000000ffffffffbbbbbbbb000000000000000000000000000000000000000000000000ffffffffaaffaaff000000000000000000000000000000000000000000000000ffffffffaaaaffff000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaaaa00000000000000000000000000000000000000000000000000ffffffffaaaaa0a0
  | 5, 2 => 0xffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffccc0ccc0000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffc8c8c8c8000000000000000000000000000000000000000000000000ffffffffc8c8c0c0000000000000000000000000000000000000000000000000ffffffffc8c0c8c0000000000000000000000000000000000000000000000000ffffffffc8c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 5, 3 => 0xfffffffff0c0c0c0000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeaeaeaea000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccccc00000000000000000000000000000000000000000000000000ffffffffccccc0c0
  | 5, 4 => 0xfffffffffaaafaaa000000000000000000000000000000000000000000000000fffffffffa00fa00000000000000000000000000000000000000000000000000fffffffff8f8f8f8000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f0f000000000000000000000000000000000000000000000000000fffffffff0f0c0c0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff0c0f0c0
  | 5, 5 => 0xffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffffafaf0f0000000000000000000000000000000000000000000000000fffffffffafaaaaa000000000000000000000000000000000000000000000000fffffffffafa0000000000000000000000000000000000000000000000000000fffffffffaf0faf0
  | 5, 6 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xa4a33790e9a8b5e43a422c7b0e9a8ade63a4233794e938adec3
  | 3, 0, 0 => 0xa42337b1854a929a8cde74a823378cc24a92337b1a94a92928cdec4a52337b1b44a922a7a8c24aae9a8adec4a92337b19d4a922e7b1cf4a929a8b5ec4a929a8b1ec4a42337b1b54a622b7b0c24a92948cde749ce33790f44
  | 3, 0, 1 => 0x9ce337952149ce33791224a42337b18a4a923379dcf4a42337b1814a6a66768c24a92948b9ec4a929a8cde64a9265768c249ce2c7b0ed4a42337b1834aba664a8c24a42337a0c24a96908cdec49ce33794ed4a6a32790c24
  | 3, 0, 2 => 0xa52337b1d04a42337b1d14a92337b1884a7e337b06949ce2c7b1214a929a8b9e74a92337b1ce4a923178cc24aa29a8cde44a929a8b9ec4a52337b18949ce2b7b0f74a42337b1864a92337b1b24a6a2b7acc24a422f7b0c24
  | 3, 0, 3 => 0xa42337b18049ce2d7912a4a8a2a7b0c24a92938cdec4a92948cdec4a5a33790c249ce2b7b12349ce2b7992a4a46337b1724a42337b1844a929a8cde54
  | 4, 0, 0 => 0xa42337b1d25056a0a6a337b0c259ce337b1721c96a49ce337952a5a6a4d8cdec30968a8cdec6d1545a929a8cdec3016a9899ec5c92a5a92337b1b24a96738cdec5c90059ce337a16c3096738cdec584f75a42337b1d22096a495e337b0c25aa2a4a6a337b16a4a6a2e7b1725
  | 4, 0, 1 => 0x9ce33835053096738adec4a0c25a929c8cdec2dd6638cd8f5c92a5a929a8cdec2e569a986337b0c25a929a8cdec1856738ce1b7b10d5a9a3377d724a96a4a6a337b09659ce337b1723e16a4a6a868cdec59ce69769723fd6738cdec60ced59ce2a7b16530967395dec584c25
  | 4, 0, 2 => 0x9ce337b1723f96738ce1b79d2a59ce337b1723fd6a48ce1a7b0c25ab29a8cdec2e16a48cdec73dbc5a42337b1d26f16738cdec5c8ee5a929a8cdec3156948cdec5c8b35a42337b1721856a4a6a2e7b12a59ce337b1d04916738cdec5706959ce65769723096a4a0a337b12a5
  | 4, 0, 3 => 0x9ce33879593fd6a4a6a337b0be5a929a8cdfe7b16a48cdec5a92459ce337b1a55c96738cdec564f45a92998cdec3096738cde3578c25a92948cdec4916738cdec59cff59ce337b1723e96a48cdec751bc5a92738cdec4916a48ce237b0c25a42337b1c730969aa2a337b1b45
  | 4, 0, 4 => 0xa92738b1ec4a969a8cdec7406959fe337b1894a96738cdec5c80a5a92968cdec30969a8cdec740a05a927e8cdec4a96aca92948cdec5ac6a48cde33096a4a6a948cdec59ce3379d723fd6738cdec604ed5a92337b1cf3096908cdec748c259ce6962d724a96a4a6a337b0095
  | 4, 0, 5 => 0x9ce33811723c56a48cdec6f1b25aae738adec4a96a4a52337b17259ce2b7b1173096738cde65c92a5002a4a6a3379d2a4a6a337b1205a929a8cdec65567391a337b1725a92337b1d43096a49ce2d7b12a5a929a8adec281694a42337b1725a92658cdec3096a49ce3379d245
  | 4, 0, 6 => 0xa8e9a8cdec3096738cdec6c97259c66e8cdec3096a4a6a337b09b5a42337b18a3096a49ce337b0f45a6a668cdec3096738cdec628ed5a929a8cdec1a56738cdec56cff5a929a9ce3379d6a4a6a337b0a059ce337b17248d67c8cdec5c92a5a42337b1724816738cdec624ff5
  | 4, 0, 7 => 0xa6a337b1d02256738cdec5c9405a929a8cdec6ad6738cdec5c91659ce337b1723cd6738bdec3b4c25a929a8cdec6d56738cdec6296c59ce2e7b1724916908cdec5c8695a6a337b1d67416ada42337b0c259ce687b1723fd6a4a2a337b1cf5a428a8cdec7496738ce1b7b0ff5
  | 4, 0, 8 => 0xa929a8cdec3996738cde8484c25a96738cdec4856908cdec718c25a6a738b9ec5c96738cdec659725a929a8ce2e7b16738bdec5b0c25a929a8cdec2a56a4a52337b12a5a929a8cdec20d6a48cdec6c8c25a42337b1611a569a8cdec754c259ce337b1863b56738cdec594ff5
  | 4, 0, 9 => 0xa929a8b9ec3096a4a6a33800895a929a8cdeb3096738cdec3fc0c5a6a337b1d02dd6a4a6a337b18f5a929a8cdec7896738c5e35c8c25a929a8cdec49167f8cdec5c9215a929a9fe337b16a4a6a337b0895a92337b16c1a56a48cdec73c8159ce337b1824a96948cdec5c91d5
  | 4, 0, 10 => 0x9ce2a7b1703096738c9e44a8c25ab2a4a6a337b16a49ba337b0c25a929a8cdec6c567b8cdec6292a5a923379d6a4a96a4a6a337b0bd598dda59d2a3096738cde4430c259ce587b1a24a96a49ce337b0f75a42337b1724916909fe337b1725a92738cde74a96a4a6e9a8cdec5
  | 4, 0, 11 => 0x9ce337b1885c96738cdec740ff59ce3378d6e3096a4a6a337b09e59ce2e7b1724a96908cdec710c25a42337b1722dd6a4a6a337b08759ce337919f4a96738ce1a564c25a929a90dec2816a4a6a678ccc259fe337b1d04a96a4a6a337b0b759ce588cdec3fd6a49fe337b0ed5
  | 4, 0, 12 => 0xa92948cdec3fd6738b9e75c92a59ce337b1723e56a49ce337b0ff5a929a8c9ec3096a4a6a337b0ac5a929a8cde75c96a48cdec5b0b75a92337b1874a967396dec584ff5a927f8cdec4a96738cdec5c9225ab2a4a6a3379d6a4a6a408cdec59ce33641724a96738cdec5c9185
  | 4, 0, 13 => 0xa4e738cdec5c96949ce337b1725a6a337b1d054d6a4a6a317b0c25a929a8cdec2f16738cdec59cf95a6a828cdec5c96a4a6a337b19f59ce337b1843b56af9a21b4a8c25a92337b16a3fd6948cdec5c8fb5a929a8cdec2ed6a2a6a337b0c25a92948cdec6f16738cdec744ed5
  | 4, 0, 14 => 0xa42337b1d21a56a48cdec73ca05a42337b1d22816a4a52337b0c259ce337b18a4856a4a6a3379d2a5002908cdec6292a4a6a337a0c25a96a4a6a337b16a4a6a337b0025abaa49a52a3096738ce1c5652a59ce337b1724056908cdec564695abe3377d723fd6738cdec58cff5
  | 4, 0, 15 => 0xa929a8cdec33d6a49ce337b1235a929a8cdec2096a4a6a838cdec5002a48cdec6c92738cdec578ff598dec689724a96738bdec484c259ce33795724a96a49ce337992a5ad6a48a9ec3096909ce337b18a59ce337b1803b56a4a6a337b1535a92337b1cf1a56908cdec704c25
  | 4, 1, 0 => 0xa6a718cdec3096a4a6a337b0b059ce337b1721ad6a4a42337b0695a929a8cdec5056738cdec6d4ed59ce4d7b1113096a49ce337b1b259ce2e7b1723fd6638cdec5c8ff59ce6863d724a96908cdec5c88259ce335c92a37d6738ce1b63d2a5a929a8ce297b1673999da4a8c25
  | 4, 1, 1 => 0xa6a808cdec6f16738adec6ad2a5a92337b1cf2256908cdec748895ace679612a3096738cdec6d56c5a42337b1c9309400a929a8b9ec4a929a8cdea3096738cdec675725a42337b18a1a567f8cdec6d12a59ce67689724a96738ce037b1725a6a337b1d06f16a49ce2e7b1245
  | 4, 1, 2 => 0xa929a9a5da3096b6a6a2b7b0c25a929a8cdec18d6a4a6a337b1bc5a92988cdec3096738a9ea5c8c25a929a8cdec3fd67391dec5c8f55a927d8cdec4a96738cdec6d0ff5a929a9ce2e7b16738cdec5c9245a6e908cdec74967399e335c8ff59ce337b1723f569a8ce247b0c25
  | 4, 1, 3 => 0x9ce337b1a95c96afa92684a8c259ce2b7ad2a3096929ce337b1725a929a8cde42256737b1724a8e85a7e337b12a3096908cdec5c86359ce588cdec4616908cdec5c8ff5ab2a48cdec73d69a8cdec740c25a927f8cdec4856a48cdec73db159ce588b9ec4a966376972468c25
  | 4, 1, 4 => 0xa6a8a8cdec7416a4a6a337b0bf59ce337b1723d16a4a42337b0b75a6a738cde75c96a4a6a337b1555a92608cdec3096738cde4498c25a929a8cdec3096a4a6a337b1e75acea499d2a3096738b5ec5c92a5a928a8cdec5516aba929a8cdec59ce3379d724916738b1ec5c92a5
  | 4, 1, 5 => 0xa92778cdec4a96a4a6a337b1b35a929a8cdec6c96a4a6a337f5ec5a929a8cde73096a89ce337912a5a6a33835ec3096908cdec629725a92738cdec4896a48cdec6c0ff5a922e7b16a4a96908cdec72cc25a929a8cdec6296a49fe337b1565a929a8cdec6916a49ce2e7b12a5
  | 4, 1, 6 => 0x9ce597b1614a96a4a6a337b1a25a929a906337b1400a92948cdec49ce337b17242d6a48cdec6c97259ce337b06b0316a49ce2e79d2a5aca9a8cde43096a4a6a337b0d85a52337b1b05c96738cdec614ed5a929aa2a337b16738cdec5c90d5a42337b18a3b56a4a6a2f7b0c25
  | 4, 1, 7 => 0x2738cde83b4c25a96738cdec3b56a4a6a337b03459ce337b1723dd6737b1be5c92a5a929a9a1ec3096738cde75c92a5ace267b1723fd6908cdec6292a5a92949ce337b16aca929a8b9ec5
  | 5, 0, 0 => 0x9ce4b8cdec5c92a69ce337b1724a86969ce337b1724a8b669ce33831fd7b1726a92558cdec4a8c26ace738cdec5c8ff6a92738cdec5552a69ce337b1724a89a69ce337b1723080b6a6a738cdec5c0c269ce337b1bd5c92a69ce337b1995c92a69ce337b1724a8a06a6a638cdec5c8c269ce337b12a3087a6a6a738ce005c8896
  | 5, 0, 1 => 0x9ce337b15c4a8c26abe3377d724a8c269ce337b15f4a8c26a2a337b1b05c92a69ce337b1723083969ce337b1bc5792a6a92738cdec6292a6ac6a4a6a337b0c269ce337b1724a89b69ce337b1723fc306a929a8cdec3084b6a92738cdec6912a69ce33879955652a6a6a337b17254d1d69ce337b1724a8dd6a2a738cdec7412a6
  | 5, 0, 2 => 0x9ce337b1674a8696ace67899724a8c269ce337ed724a88369ce338a1ec5c92a69ce337b1724a8d669ce337b1724a80869ce337b1c35c8c269ce337b1724a8d469ce6e8cdec5c8c269ce337b1724b8c269ce337b1724a87e69ce337b1674a8a069ce337b1724a8d26a929a8cdec308896a2a738ce0c7b1726a6a738cdec6c5726
  | 5, 0, 3 => 0xa92738cde74a8c269ce3383dec5c8ff69ce337b1ab5c92a6a22738cdec5c92a6a2a7396dec5852a69ce337b1644a8c269ce33879594a8a069fe738cdec5c8ed6a26738cdec5c92a69ce33835ec4a8c26a929a8cdec6f17269ce69769724a88969ce337b1b55c92a69ce337b18a4a85f6ab29a9ce337b17269ce337b17252d2a6
  | 5, 0, 4 => 0x9a663769724a8c269ce3383d5e414c26a92738bdec4a8c26aa6738cdec5c92a6a6a7399e335c8c269ce33851ec4a8c269ce337b1724a8f26a6a738cdec5c8b769ce33879594a86969ce2e7b1bc5c92a6a2a738cdec5c91a698e337b1bc5c92a6a92738cdfd7b12a69ce337b1af5c92a69ce337b15a4a8c269ce337b1725352a6
  | 5, 0, 5 => 0x9ce337b1724a8cd69ce3383d724148969ce337b1724a8836a6a33829ec5c8c26a6a8a8cdec5c8b369ce337b1724f52a69ce33879e44a8c26a6a7390dec5c8a069ce33879594a89b69ce5b7b1a25c92a6a6a337b1d05c8c26002337b1723fc1059ce337b1723d08969ce337b1724a8d169ce698c1724a8c269ce337b172544636
  | 5, 0, 6 => 0xab2a4a6a337b0c26a6a337b172484c269ce337b1724a83669ce337b1723dca069ce337ed724a88969ce338b9ec5c92a6a2a7a8cdec5c92a69ce337b1ab5852a69ce337b1c05c92a69ce497b172444c269ce337b15d4a8c26a6a738cdec5c88769ce337b1724a8ca69ce337b1724a8a96a928a9ce337b12a6a6a738cdec6d0c26
  | 5, 0, 7 => 0x9ce68831ec5c8c269ce337b1724a86d69ce337b1723fc106a6a808cdec5c8c269ce3d7b1724a8c26a6a738cdec5c89e6a928a8cdec5a92a69ce337b1d65c92a69ce3386e0c7b0c269ce337b1724a8e66aca738cde44a8c269ee337b1724a8696a42337b1725052a6ace40899ec5c92a6a92738cdec4a8d869ce337b1985c92a6
  | 5, 0, 8 => 0x2738cdec5c84f59ce678cdbc5c92a6a6a73902337b17269ce33789725652a69ce337d1724a8896a6a908cdec5c8c269ce337b15e4a8c269ce337b1724a80d69ce337b1724a8ad6abe337f5df5c92a6a929a8cdec308b76a9273906337b12a6a2a738cdec5c80b69ce337b17245c8969ce5b8cdec5c8ff6a92738cdec498c26
  | 5, 0, 9 => 0xa929a8cdec5c8c26abe8a8cddf5c92a69ce297b1725852a6abea4a6a337b0c26a92738cdec6892a69ce337b1724a8c969ce337b172448c269ce337b1724a92469ce337b1723b4b769ce337b1723fcf56a929a8cdec3080469fe738cdec5c92a69ce337b1724a89769ce337b1724a8896a929a8ce2a7b0c26abaa48cdec4a8c26
  | 5, 0, 10 => 0x98e337b1724a8c26a929a8cdec6f12a69ce337b1ab4a87869ce337b1664a8c269ce33801724a88969ce337ad724a8c269ce337b1ab5c8f76002738cdec5c8ff59ce337b1723fcfb69ce337b1724a88569ce337b1c43b4c269ce337b1bc6d12a6a92738cdec6f0ff6ab2a49ce2e7b12a69ce337b18f5c92a69ce337b1e25c92a6
  | 5, 0, 11 => 0xa929a8cdec3b4c269ce337b1674a88969ce337b19e4a8c269ce337b12a308286a92739a1ec4a8c269ce337b1894a86969ce337b1875c92a69ce338018f5c92a69ce33801e25c92a69ce5f7b1a25c92a69ce337b1704a8c26a6e738cdec5c92a69ce337b1724a8f669ce337b172414ff69ce427b1724a8a069ce2e7b1724a8c26
  | 5, 0, 12 => 0x9ce337b19a5c92a69ce337b1724a8bd6a6a738cdec5c8ac6a929a8cdec584c26a6a337b1d04a8c269ce337b1a85c92a69ce337b1724a8d76a6a337b1bc5c91d69ce337b1725b0b769ce337b1724a8e46002a49ce337b12459ce337b18e5c92a69ce337b1724a8e069ce337b1724a89469ce337b1724a8e16a92738cdec4a8346
  | 5, 0, 13 => 0xa52738cdec6f1726a929a8cdec3085969ce5f8cdec5c8ff6a52738cdec5c8ff6a0e337b1df5c92a69ce687b1724a8a06aa2a49ce337b12a6a92738b9ec5c92a698e337b1674a8c269ce3386dec4a8a06a927f8cdec4a8c269ce337b1db5c92a6a927393dec444c269ce33879594a88969ce337b1b15c92a6a42337b1bc5c92a6
  | 5, 0, 14 => 0x9ce337b1bc5c90c69ce337b1724a8b76abe3386ddf4a8c269ce4f7b172444a06a929a8ce1e7b0c269ce337b12a0300969ce337b1724a86e69ce33805724a8c269ce337b1725a8ff6a929a8cdec5b0c269ce687b1724a86969ce337b172504696ab2738cdec5c92a69ce337b1724a8a46a6a738cdec5c8bb69ce3386dec4a8696
  | 5, 0, 15 => 0xa2a738cdec5792a69ce337b1724a8a269ce337b1b75c92a69ce437b1724a8a069ce337b1654a8a069ce3e7b1724a8a06a6a738cdec5c8bc69ce4f7b172444696002a48cdec73cc259ce337b1bf5c92a6002908cdec748c25a92738cdec4a8c069ce678cd724a8c26abe6877d724a8c26a6a738cdec67d726a3e337b1724a8c26
  | 5, 1, 0 => 0x9ce337b1724306269ce3387dec5c92a69ce4c8cdec5c8a769ce58932337b0c269ce337b1724a8876a82738cdec4a8c26a929a8cdec308786acaa4a6a337b0c269ce337b1b44a8c26a92738cdec3fcc269ce337b1654a86969ce337b1724e06969ce337b1d2484c26a6a738c5ec5c8c269ce4d8cdec4a8c26a2a337b1724a8b36
  | 5, 1, 1 => 0xad6a4a6a337b0c26a92738cdec4a89669ce5b8adec4a8c269ce678cd724a8ae69ce337b1723fc1e69ce337b172540c269ce337b1724a89e6a92738cdec73cc26a42738cdec748c269ce3b7b1724a8a06a92869ce337b12a69ce698cd8f5c92a69ce337b1723fc2c6a929aa2a337b1726aba739a5724a8c26a929a8cdec4a8c26
  | 5, 1, 2 => 0x9ce337b17250c6969ce337b1723fc696a92738cdec4a8b96a42337b1724a8c269ce337b1724a87f6ac2738cde25c92a69ce618cdec4a8c269ce3c8cdec5c92a6a929a8cdec308b86a6a738cde85c8c26a92738cdec4a8616a6a337b172474c26a2a738b9ec5c92a69ce337b1723fca06a2a638cdec5c92a69ce33889ec5c8ff6
  | 5, 1, 3 => 0x9d2337b1724a8c269ce337b1724a8936ab2738cdec4a87869ce337b1735c92a69ce337b1593b46969ce337b1cf5c8a069ce337b1724a8f46a52738cdec5c8c26002738cdec3fc3e5ab2738cde75c92a6a92337b1cf5a8c269ce337ddec5c92a69ce408cdec5c92a69ce3380972414c26a929a8cdec3083e69ce337b1bb5c92a6
  | 5, 1, 4 => 0x9ce337b1aa4a8a06ad6738a9ec5c8c269ce337b19f5c8f469ce337b17245cac69ce337b0c20300b69aa337b1724a8c26a42337b1614a8c269ce337b1721a45269ce337b1654a8a969ce337b172430c26002a4a6a337b0a059ce337b12a2800c69ce3e7b1724a8836a6a738cdec5c95369ce4f7b172444a969ce337b1cf5c8696
  | 5, 1, 5 => 0x9ce337b1d23b4a06a6a798cdec5c8c26002738cdec6c97259ce337b1724a8ac6a2a7399e335c92a69ce337b12a3c0c269ce337b172524c269ce337b1724a8a569ce337b1724a8676ab2738cdec4a8b869ce687b1724a8896a92337b1bc6c12a6002738cdec628ed5002a4a6a337b06959ce337b12a1a40c69ce3386dec4a8896
  | 5, 1, 6 => 0x2908cdec5c8695a929a8cdec768c26a6a738cdec5c8cf6a929a9ce337b0a069a2637b1724a8c269ce337b1c13b4c26a12738cdec5c92a69ce337b1d23b46969ce33841ec5c92a69ce337b1855c92a6a6a738cdec5c8826a6a839ce337b17269ce327b1724a8c269ce337b1724a89f6a92337b1cc4a8c269ce337b1bc5c9546
  | 5, 1, 7 => 0x9b6337b1724a8c269ce3387959430c269ce337e5ec5c92a60029a8cdec3080359ce3385d594a8c269ce337b1654a8896a929aa2a337b12a6a92337b16c4a8c269ce337b172484696a6a738cdec5b8c26a929a9ce337b0696a6a738ce297b17269ce337b1724a8bb6ab6738cdec484c26a2a738cdec6d12a69ce4f7b172444896
  | 5, 1, 8 => 0xa42738cdec5c8696a6a738cdec5c94169ce337b1724a8d06a6a8a8cdec5c91d69ce337b1724a8bc69ce588cdec4a86969ce3377d8f5c92a69ce337b1724a8906ace9a899ec5c8c269ce337b19f5c92a6a9273932337b0c269ce337b1724a83769ce588cdec4a8a069ce337b1724a8af69ce337b1724a9136002a4a69ec3081e5
  | 5, 1, 9 => 0x9ce337b1694a8c26a92738cdec4a8096a76337b1724a8c269ce337b1975c92a69ce337b1724a8b569a2267b1724a8c269ce337b1724a8456a92738cdec4a8be6a92738cdfe7b12a69ce317b1724a8c269ce337b1723fc4b6a428a8cdec5c92a6a6a738cdec5c8b06002a4a6a333082c5a929a8cdec444c269ce337b1cd5c92a6
  | 5, 1, 10 => 0x9ce547b1614a8c26a92337b1b04a8c269ce697a5724a8c269ce337b1723b48269ce337b15e4a8966a42337b172444c269ce4c8cdec5c8696a6a738cdea5c8c269ce337b18f5c8ff69ce337b1a75c92a69ce337b1bc5c92469ce337b172528616a1a337b1724a8b369ce4c8cdec5c8a069ce337b1723fc8969ce337b19c5c92a6
  | 5, 1, 11 => 0x9ce337b1724a8d369ce337b17246cc269ce337b1d04a8a069ce337b17202c0969ce337b1724a8e569ce337b1724a83d6a92738cdec3b46969ce337b172550c26a2a337f1ec5c92a69ce337a1724a8c26a96738cdec5c92a6a2a738cdec5c90c69ce337b1724a8026ad2738a5ec5c92a69ce337b1cf5c8896a92738ce0c7b0c26
  | 5, 1, 12 => 0x9f6738cdec5c92a69ce337b1925c92a6a92738cdec468c269ce33831ec5c8a069ce337b17253d2a69ce337b18a3b46969ce337b1724a8aa6002a4a6a337b08959ce337b1724a8f769ce337b12a2240c69ce337b1a65c92a6ab2738cdec5ad2a69ce337b1d04a86969ce337b1725592069ce3381dec5c8696ace267b1bc5c92a6
  | 5, 1, 13 => 0xa92738cdec4a92069ce337b1d23b4896a92738cdec6552a6a929a8cdec308b36ab2738cdec5c8ff6a6a738cdec5c86369ce337b1c93b4c26a6a738cdec6f17269ce3a7b1724a8636a62738cdec5c8c26a6a738cdec5c8ff69ce337b1724a86069ce337b17254d2a69ce33831ec5c86969ce69769724a8b06a92738adec4a8a06
  | 5, 1, 14 => 0xace637b1724a8c269ce5b7b1614a86969ce497b1724a8a069ce337b1724a8ab69ce337b1725586969ce337b172468a06a929a9ce337b0896abe33831df5c8c269ce6b8cdec5c92a69ce337b1cf6c57269ce337b172424c269ce5b7b1614a8a069ce518cdec5c8c269ce337b19f4a8786002a49ce3379d2a5a6a739a5da5c8c26
  | 5, 1, 15 => 0x9ce337b1724a8cf69ce337b1835c92a6a929a8ce2b7b0c26a92738cdec4a8a069ce337b172490c269ce337b1ae5c92a69ce337b1724a0c269ce337b1724a88269ce337b17202c066a0e738cdec5c92a69ce337b17e4a8c269ce337b172468696a3a337b1724a8c26ab2a49ce337b12469c6638cdec4a8c26a1a33899ec5c92a6
  | 5, 2, 0 => 0xabe739a1724a8c26a92958cdec4a8c26a929a8cdec6f0c269ce337b1724a86569ce337b1e15c92a69ce668cdec4a8c269ce337b16e4a8c26a92738cdec4a8696abe738cdec5c8ff6002aca929a8cdec59ce338a5ec5c92a69ce337b1ac5c92a69ce337e9724a8c26a929a8cdec564c269ce588cdec4a8896a92738cdec3080b6
  | 5, 2, 1 => 0x9ce33865ec5c92a69ce4c8cdec5c88969ce337b1723fced6a92738cdec5c92469ce337b1722800b6a92337b16a4a86969ce337b1ae59d2a69ce69769bc5c92a69ce337b1724a8796ace267b1724a8c26abea48cddf4a8c269ce337b1724a8ce6002a4a6a337b0b75a8e738cdec4a8c26a92337b16a4a8a06a92738cdec4a89b6
  | 5, 2, 2 => 0xa6a738cdec5c8c269ce508cdec5c92a6ace7399d724a8c26a16738cdec5c92a69ce337b172584ff6a929a8ce267b0c26ab2a4a6a738cdec69ce337b1724a89c69ce337b1724a8b069ce337b1721a40b6a2a738cdec5c9546a2a3f8cdec5c92a6a929a8ce007b0c269ce337b1723b46369ce337b1725052a69ce337b1d67412a6
  | 5, 2, 3 => 0x9ce337a9724a8c269ce337b1724a8a66a32738cdec5c92a69ce3383dbc5c90569ce337b1d04a88969ce337b1723fc596a929a9ce337b0b769ce608cdec5c8c269ce337b1724a8db69ce687b1724a8af6abe3377d724a8a06a6a738cdec6f0786a929a8cdec748c26a92738cdec6ad2a69ce337c9ec5c92a69ce337b1724c4c26
  | 5, 2, 4 => 0xa92738cdec4a8a969ce33831ec5c88969ce33879ec5c8ff69ce337b1724a8e969ce337b17245c646a92738cdec4a88369ce337b12a3084769ce337b1b65c92a69ce337b1724a8a169ce337b1724a8ba69ce337b1674a8b069ce337b1724a8a369ce337b1d54a8c269ce337b1724a91e6abe3377d724a8696002738b9ec5c92a5
  | 5, 2, 5 => 0x9ce337b1724a8646002a49fe337b12a5a6a738cdec5c8bf69ce337b1724a8d969ce337b1bc5c9176a929a8cdec484c26adaa4a6a337b0c269ce337b1724a8736a92738ce2e7b12a68cdec5c92a3085069ce67962334a8c269ce337b1724a8c66a6a738cdec59cc26a92337b1cf5c8c26a42337b1d25c8c269ce33825724a8896
  | 5, 2, 6 => 0x9ce337b1724a8ff69ce337b1724a8886a72738cdec5c9206a2a738cdec5c92469ce337b172468896a42337b1d23b4c26a6a738ce1e564c269ce337b1723fc786002a4a6a337b0595a6a738cdec6297269ce337b1724a89269ce5b7b1614a88969ce337b1724b4c269fe738cdec5c9566a92738cdec4a8e66a6a738cdec691726
  | 5, 2, 7 => 0x9ce337b1a75952a698e337b172468c26a927f9ce337b12a6a929a9a6337b0c26a92738cdec4a88969ce337b19f4a87569ce337b1b05c8ff69ce69769724a8c26a929a93e337b0c269ce67932335c8c269ce648cdec5c92a6a929aa42337b0c269ce337b1724a86369ce337b1bc5c92a69ce337b1724a83269ce33831ec5c8946
  | 5, 2, 8 => 0xa6a738cdec6cd7269ce337b1725286969ce337b1724a8626a6a738cdec6c9726a6a738cdfd7b1726ab2337b1b05c92a69ce337b1a35c92a69ce337b1725192a6ace8a899ec5c92a6a92738cdec63d2a69ce337b1c85c8c26a92738cdec7892a69ce337b1724a8cb6a92738cdec4a9246a42337b1594a8c269ce33885ec5c92a6
  | 5, 2, 9 => 0x9ce3383d72414c269ce69769674a8c26a92738b9ec4a8c26a92337b16a4a8896a92638cdec4a8c26a72738cdec5c86969ce58902337b12a6a92738ce004a8896a6a738bdec5c8c26a92738cdeb4a8c269de738cdec5c92a69ce337b1723d0c26002a49ce337b0ff59ce337b15e4a8a069ce337b1bc59d2a69ce337b1723fc3e6
  | 5, 2, 10 => 0xa92738cdec4a8bd6a7a9a8cdec5c8c269ce337b1815c92a6ab6a4a6a337b0c269ce4f8a9ec5c8c269ce337b159430c26a929a8cdec5c8a069ce33879bc5652a69ce33791724a8896a6a8a9ce337b17269ce337b1722240b69ce337b1ad5c92a69ce337b1cb3b4c269ce337b1724a8c469ce337b15e4a86969ce337b1724a8f16
  | 5, 2, 11 => 0xabe3377d724a8896a92337b1cf4a8c269ce337b1724d0c26a42337b1d24a8c269ce337b17245cc269ce337b172558b769ce537b1724a8c26a92738cdec6c52a698e337b1724a8a069ce337b1724a83169ce4c902337b1726a6a738cdec5c8d869ce337b18a5c8ed6a929a8cdec5c86969ce598cdec5c92a69ce3383de35c8c26
  | 5, 2, 12 => 0x9ce337b1bc4a87869ce337b1724a8c269ce337b1e75c92a6a92337b1b15a92a69ce337b1725212a69ce3379dbc5c92a69ce335c92a3081c69ce3382572414c269ce337b172544696a6a337b1d0474c26002949ce337b1725ab2a49ce337b12a6aae738cdec5c92a69ce337b1794a8c2698e337b1724a86969ce337b1b85c92a6
  | 5, 2, 13 => 0xa928a8cdec4a8b36a927390dec4a8a069ce337b16145cc26a927f8cdec4a8696a6a4a8cdec5c8c26a6a738cdec6897269ce337b1724b0c26a929aa2a337b0c26a927399e334a8c26ab2a48cdec5a92a69ba638cdec5c8c269ce337b1945c92a6a92738cdec4a8b76a929a8cdec558c269ce337b1da5c8ff69ce33819ec5c8c26
  | 5, 2, 14 => 0x9ce337b1724a83369ce337b172428c269ce337b1bc5c91969ce337b1bc4a8b86a6a739a1ec5c8c269ce337b1985792a69ce337b1725552a69ce337b1724a87169ce337b1674a8c26a6a738ce1b7b0c269ce337b1724a82469ce438a5ec5c92a6a2a739a5da5c92a6002737b1723fc1e59ce337b19f5652a6a42337b1723b4696
  | 5, 2, 15 => 0x9ce338898f5c92a69ce678cd724a86969ce337b1a45c92a69ce337b1915c92a69ce337b1724a8996002738cd723fc2c5a929a8cdec77cc269ce337cd724a86169ce337b172444ff69ce3382dec5c92a69ce337b1724a8ae69ce337b1724a8bf6a6a738cdec5c83469ce678cd724a8a069ce337b1724a91f69ce337b1724a8e36
  | 5, 3, 0 => 0xa9273902337b12a6a929a8cdec4a8a069ce337b1b44a8696a929a90e337b0c26a92908cdec4a8c269ce337b1724a8b469ce337b1724a8806a2a738ce0f5c9056a929a8cdec474c269ce337b1724a8e269ce3d7b1724a88969ce33821724a8c269ce337b1b44a8a069ce337b1724a88f69ce33879594a8c269ce337b18a5c92a6
  | 5, 3, 1 => 0x9ce337b1e05c92a6a6a337b172474a069ce337f5ec5c92a69ce337b17a4a8c269ce337b1bc5c93369ce3379d724a8c269ce337b172540a069ce337b18a4a8ed6a929a8cdec4a8696ab2a49ce3379d2a69ce337b1bc56d2a69ce337b1723082669fe337b1724a8b36a6a738cdec594c269ce337b15e4a88969ce578cdec5c8c26
  | 5, 3, 2 => 0xa6a337b1724746969ce687b1bc5c92a69ce5b7b1614a8ac69ce2f7b1724a8c269ce337b1ca4a8c26a42337b1724a8a069ce337b1723dcc26a929a8cdec5c88969ce337b172504ff69ce337b1724fd2a69ce3386dec6f12a69ee337b1724a8c269ce337b1724a89169ce337b1b35c92a6a2a738cdec5c91769ce337b1b25c92a6
  | 5, 3, 3 => 0xa92738cdec4a8ac69ce337b1723fcb369ce4f7b1724446369ce4f7b1bc5c9116a92738cde75c92a69ce337b1d23b48269ce337b19e4a88969ce337b1865c92a69ce338861b7b12a6a2a738cdec5c92a698e337b1724a8896a42337b1724a86969ce5e8cdec5c92a6a6a337b172548c26a92738cdec430c269ce337b1724a88d6
  | 5, 3, 4 => 0x9ce337b172498c269ce337b1724a8da6a1a337b1724a89d69ce337b1724a80769ce337b1bc5952a69ce337b1d95c92a69ce337b1ba5c92a69ce337b172430a069ce337b172464c269ce337b1ab4a8766a6a869ce337b1726a92738c9ec4a8c269ce337b1724a86f6ace738a5ec5c92a69ce337b1724a8d86a9e738cdec5c92a6
  | 5, 3, 5 => 0xa72738cdec5c8b769ce337b1894a8c269ce337b1724309b69ce337b1bc5ad2a6a6a738cdec5c8b969ce337b18a4a87869ce337b18c5c92a6a92738cdec4846969ce418cdec5c92a6a6a738cdec5c8616a2a738cdec59d2a6a92738cdec4a8bb6a8a738cdec4a8c269ce337b1684a8c269ce337b172430696a6a738cdec5c8966
  | 5, 3, 6 => 0x9ce337b1a25c92a69ce267b1a25c92a6acea4a6a337b0c26a2a738ce1e5652a69c2337b1724a8c26a0a738cdec5c92a6a92738cdec67d2a69ce337b1d2504ed69ce568cdec5c92a69ce337b172564ff69ce337b1754a8c26ab2a4a6a337b17269ce337b1724d8c26a6a738cdec3080c69ce337b18b5c92a69ce337b1723fc4f6
  | 5, 3, 7 => 0x9ce337b12a3180c69ce3386dec4a8c26a929ca6a337b0c269ce337b1723081869ce337b1724ccc269cdec5c92a3082a69ce337b1d75c8ff6a929a8cdec5c8b769ce337b1d054d2a69ce337b1724d4696a2e738cdec5c92a6a6a738cdec5c8c569ce337b1bc5c8ff69ce337b1724a87469ce678cd724a8896ab2738b9ec5c92a6
  | 5, 3, 8 => 0xa2a738cde75c92a6a929a8cdec4a88969ce337b1724a8b269ce337b1724a89869ce337b1724a83469ce33801ec5c8ff69ce337b1cf6f1726a1e738cdec5c92a69ce337b1724e52a69ce337b1a05c92a699e638cd724a8c269ce687b1724a8c26ace58899ec4a8c269ce335c92a2245669ce337b1b44a88969ce337b15e414c26
  | 5, 3, 9 => 0xa6a73962337b0c269ce337b1d25c8ff6a96a49ce337b12a69ce337b1723fcf169ce337b1723085369ce337b1bc5fd2a6a92738cdec4a8026a6a337b1cc5c8c269ce33869ec5c8c269ce337b1724a89569ce33899ec5c8ff6002738cdec5c9245abe3377d724a8bb69ce337b1724a88169ce337b1724a90769ce337b1724f92a6
  | 5, 3, 10 => 0x9ce3388dec5c8c269ce337b1724a8e76a42337b1724a88969ce337b1654a8c26ace4c899ec5c8c26a6a337b1724748969ce337b1723b4616aa2738cdec5c92a6a92738cdec550c269ce337b1724a88a6a92788cdec4a8c26002a4a6a337b1bc5a929a8ce0f7b0c269ce337b1bc4a80c6a92738cde84a8c269ce4f7b172444c26
  | 5, 3, 11 => 0x9ce337b1c25c8c26a927f8cdec5c92a69ce447b1724a8c269ce337b172550a06a66738cdec5c8c26a92738cdec54d2a69ce3383d724146169ce457b1614a8c269ce337b1724a81669ce337b1d26f0ed60029a8cdec740c259ce3383d724149669ce337b1d46f1726ace267b1724a8be69ce337b1bc4e12a69ce337b1724a8c16
  | 5, 3, 12 => 0xa929a96e337b0c269ce337b1bc3fc786a92738cdec558696a929a8cdec3081069ce337b1723fcc26ab2a4a6a337b12a6a6a738cdec5c8be69ce337b1724308969ce337b1725506969ce337b172508c269ce337b1724a87b69ce697b1a25c92a69ce337b1724a8c06a929a9ce337b1bc6a6e908cdec5c92a6a06738cdec5c92a6
  | 5, 3, 13 => 0x9ce33811ec5c8ff6a1a738cdec5c92a6a92738cdec4a8826a929a8cdec4a8b76a92839ce337b12a69ce337b1725248969ce337b1724a86869ce337b1c73b4c269ce337b1724686569ce4f8cdec5c8ff69ce687f5ec5c92a69ce337b1724a87c69ce588cdec6f12a6a6a738cdec740c269ce3386dfd7b12a6a6a738cdec5c8096
  | 5, 3, 14 => 0xa92978cdec4a8c26a2a739a1ec5c92a6a92738cdec5c8ff69ce337b1724a86169ce337b1724a8b16a2a738ce1b7b12a6a92738ce297b12a69ce337b19b5c92a69ce337b1724a8966a92738cdec4a8cf6abe738cde25c92a69ce698cdec5c8ff6a92738cdec490c269ce337b1cf5c8c26a2a337b1b44a8b36a92738cdec4a0c26
  | 5, 3, 15 => 0xa6a7396dec584c26a929a8cdec414c269ce337b1724a87d69ce337b172468b069ce5c8cdec5c92a6002a4a6a337b0c259ce337b1c54a8c269ce337b12a3080c69ce4c8cdec6f17269ce337b1714a8c26a5a738cdec5c8c26a6a337b172474b769fa738cdec5c92a69ce337b1724a8b96ac6738cde35c8c26abe638cd724a8c26
  | 5, 4, 0 => 0x9ce337b1724a8d569ce718cdec4a8c26a92738cdec4a8b069ce337b1724a8c569ce337b1b95c92a69ce658cdec5c8c26a2a7393dec5c9116a92738cdec5052a69ce337b1a15c92a69ce337e9724a8a069ce337b1724a84469ce67902335c92a6acea4899ec4a8c269ce337b1aa4a8c269ce337b18a5c8ff69ce337b1724a8356
  | 5, 4, 1 => 0x9ce33845ec5c8c269ce457b172444c26a929a8cdec790c26a929a9ce337b0c26a42337b172414c269ce337b1724a87069ce337b1724c0c26a6a738cdec5c92069ce337b1724a88e6a929a8cdec78cc26a6a738cdec6557269ce337b1723086c6a2a738cdec5952a69ce337b1d06f12a69ce337b1d23b4c269ce337b1d45c8c26
  | 5, 4, 2 => 0x9ce337b1d25b0c269ce337b1724a8a76a02738cdec6f12a69ce588cdec4a8c26a2a337b1725492a6a929a8cdec5a8c269ce337b165444c269ce338798f5c92a69ce337b1724a9046ace267b1724a86969ce337b1bc6c9726002a49ce2e7b12a59ce33831ec6f1726002a48cdec308045002738cdec5c8f45ace267b1724a8a06
  | 5, 4, 3 => 0x9ce33809594a8c269ce337b1d15c92a69ce337b1935c92a69ce33871ec5c92a69ce337b1bc5c91a6a6a738cdec5c86969ce337b172550896a2a738cdec5c8ff69ce5b7b1bc5852a69ce6886dec4a8c269fe337b1724a91d69ce337b172558ff6a6a738cdec5c8a069ce3a7b1724a8a06a6a337b1723083c69ce33891ec4a8c26
  | 5, 4, 4 => 0xa92738cdec6f12a69ce337cd724a8896a9a738cdec5c92a6a92738cdec4a8ff6abe9a8cddf5c8c26a92337b12a3084a69ce4c8cdec5c8c26a2a738cdec73d7269ce437b1a25c92a69ce337b1724a8f569ce398cdec5c92a6a6a738cdec5c89b69ce337b1724a8fc69ce6976972468c26a9233861ec4a8c269ce337b1724ed2a6
  | 5, 4, 5 => 0x9ce337b1723bcc26a2a738cdec4a80c6a6a738cdec6d57269ce337b1724a8be69ce337f9ec5c92a69ce337b1724f12a69ce337b172480ed6a929a8cdec3082c69ce337b1bc5c90e6a92739a5da4a8c269ce337b1df5c8ff69ce337b172454c269ce5d8cdec4a8c269ce337b1845c92a6ada738adec4a8c26a92738cdec4a8636
  | 5, 4, 6 => 0x9ce337b1bc5c80b69ce337b18a3b4c26a929a8cdec3086969ce337b1a25c8ff69ce438cdec5c8ff6a0e337b1724a8b369ce337b1d04a8c26a6a738cdec6ad726a0e337b1724a8866a92337b1bc5a92a69ce337b1724a8096a929a8cdec308a069ce337b172474ff69ce337fd724a8896a929a8cdec3081e6002a4a6a8a8cdec5
  | 5, 4, 7 => 0x9ce337b1b25c8c269ce5b7b16145cc269ae638cdec5c92a699e3377d724a8c269ce33831ec5c8c26a92738ce0f414c26a2a738cdec748ed69ce337b12a3085569ce337b1724e92a69ce69769724a8a069ce337b1764a8c26a36738cdec5c92a69cdec5c92a2805769ce337b1724a8a869ce4f7b165444c269ce337b1724a88c6
  | 5, 4, 8 => 0x9ce337b172470c269fe337b1724a86669ce33859724a8c269ce337b1bc58d2a69ce337b1723b4696a6a738cdec5c8a969ce3389dec5c92a6a92738cde44a8896a929aa2a738cdec6a52738cdec5c92a69ce337b1724a8c869ce337b1724a9106a6a738cdec5c88369ce69769724a8696aaa738cdec5c92a6ab6738cdec3b4c26
  | 5, 4, 9 => 0xa2a73962337b12a6ace267b1724a8896a2a337b172550b369ce337d5ec5c92a6a92738cdec45cc269ce337b172468c269ce337b12a3081a6a6a738cdec5c8e669ce3383d72414a069ce487b1724a8c269ce5e962337b12a69ce5b7b1614a8c269ce337b1724a8cc69ce337b172550b76abe3377dbc5c92a6a42337b172308696
  | 5, 4, 10 => 0x9ce337b1725b06969ce337b1613b46969ce337b18d5c92a69ce337b1955c92a6a6a738cdec578c269ce33881ec4a8c269ce337b1774a8c269ce337b17c4a8c269ce337b1724a80669ce337b1cf5c8816ab6738cdec5b0c269ce3383d724146969ce337b1b4550c26aaea49ce337b12a69ce2b7b1724a8a069ce478cdec5c8ff6
  | 5, 4, 11 => 0x9ce337b1d35c92a69ce337b172438c26a6a7f9ce337b1726a6a738cdec5c8896002738cdec5c8f759ce337b1724a8de69ce337b172418c269ce337b1724a88b69ce337b1805c92a69ce337b1624a8c26a92738cdec4a8c269ce337b1724a8c36002738cde75c92a5a92738cdec79d2a69ce337b1724a9206a869a8cdec5c8c26
  | 5, 4, 12 => 0x9ce337b1c63b4c269ce69769724a8836a92337b16a4a8c269ce5b7b1a45852a69ce337b17245c696ab2738cdec5c9246a6a738cdec63d726a6a738cdec78972698e337b1724a8b069ce337b1724a4c269ce337b1724a86a6a2a73932337b1726a929a8cdec3080369ce337b167468c269ce337b1724a88469ce337b17245ca06
  | 5, 4, 13 => 0x9ce337b1725112a6
  | 6, 0, 0 => 0x2738cdec5c92a26da738cdec5c92a2246179ce3386dec5c92a309e738cdec5c92a4146979ea738cdec5c92a309e8a9ce33879ec5c92a7002738cdec5c92a1a5a738cdec5c92a414a07a92738cdec7912a309c009ce337b1723080b69ce337b1724a8c20fdc009ce337b1724a8a06002335c92a3082c041a9a9ce337b172308b379ce337b17256d2a309e8a9ce337b1724a8597
  | 6, 0, 1 => 0xace33899ec5c92a309c009ce337b1ab5c92a69ce337b1724a8c20ede959ce337b1724a8c27a6a738cdec6f172309e738cdec5c9534a8c27a2a738cdec5c92a1e1e738ce0f7b1724a8897a6a738cdec5c959309e738cdec769724a8c279ce337b1724a8c20f1e738cdec749724a8827002af8cddf5c92a309aa49ce337b16a4a8c279ce3383dec5792a309e738cdec5c92a308437
  | 6, 0, 2 => 0x9ce337b1dd5c92a309ea49ce337b12a3082c79ce337b1725ad2a309e738cdec5c92a444c27a6a738ce007b172309c009ce337b1721644b69ce337b172558c21a5e738cdec5c96a4a8697abe738cddf5c92a309c00a6a738cdec5c8b769ce337b1bc5c92a2cde738cdec5c9654a8c27002799ce337b1723098009cdec5c92a3081e69ce337b1725a92a281c008cdec5c92a224106
  | 6, 0, 3 => 0x9ce337b17251d2a309e738cdec5c92a33cc279ce337b1724a8c21d5ea49ce337b12a308a079ce337b1724a8c2081c009ce337b1724a8a96a92738cdec4a8c2079c00a928a9ce337b12a69ce337b1724a8c2209e8a9ce337b1724a83e7a0e738cdec5c92a309e9a9ce33899ec5c8c279ce3a8cdec5c92a309c009ce337b1724a88369ce337e1ec5c92a309c009ce335c92a3082c6
  | 6, 0, 4 => 0x2738cdec5792a309a738cdec75dbc5c92a79ce337b1724a8690b1e738cdec5c92a2801e79ce337b1bc5c92a3fde738cdec5c94e4a8c279ce337b1724a90f309e738cdec5c92a2802c7002738cdec5c92a3998009e2738cdec4a8c269ce337b1bc5c9594a9ea49ce337b12a3086979ce338a5ec5c92a309e7396e337b1724a8897a6a738cdec74972309e738cdec5c92a224107
  | 6, 0, 5 => 0x2a4a6a337b172309a738cdec5c92a3080c70029a9ce337b172165a738cdec5c92a3084179ce337b17f5c92a309e738cdec5c92a414897002738cdec4a8a00f9a738ce007b1bc5c92a70027f9ce337b1724a98009ce337b1724a88969ce337b1724a8c22c1e738cdec5c92a2806979ce337b1725052a309e738cdec761724a8c279ce697b1da5c92a309e738cdec5c92a1a41e7
  | 6, 0, 6 => 0x9ce698cdec5c92a2c1e738cdec749bc5c92a79ce337b5ec5c92a309e7393dec5c92a444c279ce337b1724a8c2219c009ce33801724a88969ce698cdda5c92a309eb49ce337b1724a8c27a2a738cdec769724a9c009ce337b1724a8566000009ce337b1723fd6738cdec5c92a308577002738cdec4a8690f98009ce337b18f5c92a69ce33899ec6f1724a9c009ce337b1e25c92a6
  | 6, 0, 7 => 0x9ce337b9ec5c92a309e738cdec6ad724a8a07a92738cdec4a8c200de738cdec5c96f4a8c279ce33855ec5c92a309e738cdfb7b1724a8c270028a9cdec5c92a079a9a9ce698cdec5c8c279ce337b1724a83e0d1e738cdec749723b4c279ce337b1724e12a309e9a9ce4f8cdec5c8c27a86738cdec5c92a309e738ce0f7b172414c27002638cdec5c92a309a738cdec5c92a308b37
  | 6, 0, 8 => 0x2ac9ce337b1724a9a738cdf47b1724a8c279d6738cdec5c92a309e738cdec5c92a280837002737b12a3083e079a738cdec71d724a8c279ce337b1725652a309e738ce2b7b1724a8c279ce337b1725a92a225e7398e337b1724a8c270028a9ce335c92a0b1a8a9ce337b1725ad2a7a2a738cdec5c92a445e739ca337b1724a8c27002738cdec6c5724a9aa4a6a738cdec5c8c27
  | 6, 0, 9 => 0x9ce337b1594a8ed309c009ce337b1724a8b76002738cd2a3083e0b1a738cdec75d724a8c27a92738cdec4a8c212deada6a738cdec5c8c27a2a738ce297b1724a9e738cdec5c9534a91d79ce337b17250d2a309e738cdec5c92a3086379ce337b1bc5c92a309c009ce335c92a3602c69ce337b1724a8ff309e738cdf07b1724a8c279ce588cdec5c92a309e738cdec5f5724a8c27
  | 6, 0, 10 => 0x9ce337b1724a8890b1c009ce337b1b44a8c26002738cdec5c92a16da738ce267b1724a8c279ce337b1725b52a309c00a2a337b1724a8b369ce337b1615652a309c009ce437b1724a8a069ce698cdec6f1724a9e738cdec5c92a420c279ce33801ec5c92a309e738cdec73d724a8c27a92738cdec4a8c2225c009ce678cd724a8c26002337b1724a859041a7393e337b1bc5c92a7
  | 6, 0, 11 => 0x9ce337b1724a8891a5e9aa2a738cdec5c8c279ce337b1725152a309e9a9ce337b172558c279ce337b1724a8a0225e738cdec5c92a1a44b7002a4a6a337b12a309a738cdec749724a8c279ce337b1724a914309e738cdec5c92a2241e79ce337bdec5c92a309e738cdec6c5725a92a79ce33809ec5c92a309e738cdec5c92a3085279ce337b1724a8a012dea49ce337b1bc5c92a7
  | 6, 0, 12 => 0x9ce337b1724a921309eb69ce337b1724a8c279ce378cdec5c92a309ea4a6a738cdec4a8c2700273902337b1724a9a738cdec5c92a40cc27002908cdec5c92a309a738cdec7492a3b4c27002738cdec4a8890f9800a6a337b172474c269ce33829ec5c92a309e8a9ce337b1724a8b379ce337b1d05c92a309e738ce1e7b1594a8c27ad28a9ce337b1724a9e7f9ce337b1724a8697
  | 6, 0, 13 => 0xa6a738cdec5c92a281c009ce337b172430c26a6a7390e337b172309e909ce337b1724a8c27a2a738cdec5c9594a9e9a9ce337b172474c279ce5b7b1725852a309e738cdec6f12a3087879ce337b1dc5c92a309e738cdec5c92a308427002738cdec5c92a165a809ce337b1724a8c279ce5b8cdec5c92a2b1e9a9ce337b1df5c8c279ce337b1724a8c2171eaca92738cdec4a8c27
  | 6, 0, 14 => 0xa2a738ce007b1724a9e73932337b1724a8c279ce337b1724a8c2001c009ce337b1724a8ac6a92738cdec5c92a309eafa92738cdec4a8c279ce337b1724a88920de738cdec779724a8c279ce337b1724a927309e739a6337b1724a8c27a6a738cdec5c92a1a5e738cdec5c92f4a8c279ce337b1724a8c2151e8a9ce337b1bc5c92a79ce337b1bc5c9564a9e7393e337b1724a8c27
  | 6, 0, 15 => 0x9ce698cdec59d2a309e738cdec5c92a2805b79ce337b1724a8c2055ea48cdec5c96a4a8c27002738cdec5c92a2eda7396a337b1724a8c279ce337b1df6f1724a9e738cdfc7b1724a8c279ce337b18a5c92a309e738ce127b1724a8c27a2a738ce267b1724a9e738cdec691724a8c279ce337b1724a8c20ade738cdec5c92a3081f79ce337b1724a8e612deb09ce337b1724a8c27
  | 6, 1, 0 => 0x9ce337b1724a8c2005e738ce0c7b1724a8c27a92738cdec4a8c2165c009ce337b19f5c92a69ce337b1bc689724a9e7390e337b1bc5c92a79ce337b1724a88912deaf9ce337b1724a8697a92738cdec5852a309e738cdec6f1724a91d79ce3381dec5c92a309ead9ce337b1724a8c27abe738cdec5c92a281e8a9ce337b1d25c92a7a92738cdec4a8ed309e738cdec5c92a3085f7
  | 6, 1, 1 => 0x9ce337b1724a8c2065e738cdec5c92a280597ace9a9ce337b172309e8a9ce337b1724a8c279ce337b1725852a1a5e738cdec5c9564a8c27002337b1723084b041a738cdec5c92a308777a92738ce1e7b12a309e738cdec5c9614a8a079ce337b1724a8ed1a5e7390a337b1724a8c27002738cdec6f17212da738cdfd7b1724a8c279ce337b17258d2a309e738cdec5c92a3b4a07
  | 6, 1, 2 => 0x9ce33879ec5c92a1a5e738cdec719724a8c27a2a739a6337b1724a9c009ce337b12a1643e69ce337b1724a8c2161e738ce1e7b1724a8a07002738cdec5c954309aa49ce337b12a308787acaa49ce337b12a309c009ea738cdec5c92a69ce688cdec5c92a309e9ca6a738cdec5c8c279ce337b1724a8d8309e8a9ce4f8cdec5c92a79ce337b1724a869165e738cdec5c92a468c27
  | 6, 1, 3 => 0xa6a738ce0f7b172309ea49ce337b12a308b879ce337b1724a91d309e738cdec5c92a280787002738cdec5c9534a9a738cdec5c92a308257ac28a9ce337b1724a9e738ce1e7b1724a89b79ce4f8cdec5c911309e738cdec5c92a494c27ade738cdec5c92a309e738cdec77d724a8c27a6a738cdec5c92a225ea4a2a738cdec5c92a79ce337b1724dd2a309e73916337b1724a8c27
  | 6, 1, 4 => 0x9ce6c8cdec5c92a309c009ce337b1723084b69ce337b1725792a309c009ce337b1725586960029a8cdec5c8c2041ab39ce337b1bc5c92a79ce337b1bc5c8ff309ea49ce337b12a3083e79ce337b1724a8c202de738cdec5c92a1e06979ce337b1a25c92a309e7390e337b1724a8c279ce3f8cdec5c92a309e789ce337b1724a8c279ce3e8cdec5c92a309c00a6a738cdec6f1726
  | 6, 1, 5 => 0xa6a738cdec5c8c2041e738cdec5c92a308517002a49ce337b12a1a5a738cdec5c92a1a43e7002738ce297b1724a9a7394a337b1724a8c27002738cdec5c92a33d800a92738cdec4a8a069ce337b1724a8a00f9e738cdec5c92a308347002738cdec5c92a209800a0e738cdec5c92a69ce337cdec5c92a1a5eaf9ce337b1724a88979ce3b8cdec5c92a309e738cdec6f1724a8307
  | 6, 1, 6 => 0x9ce337b1724a8c2199c009ce337b1724a8b06002337b1bc5c92a041a7393e337b1654a8c27a92738cdec7692a309c009ce337b1725052a69ce337f5ec77d724a9e738cdec5c9614a8897002b3899ec5c92a309a9a9ce337b1724a8b779e6738cdec5c92a309e738ce0f7b1bc5c92a7a2a738cdec5c9564a9e738cdec5c92a3b48979ce337b1724a8c2139e9a9ce5b8cdec5c8c27
  | 6, 1, 7 => 0x9ce337b1724a8ea309e8a9ce337b1724a91d79ce337b1da5c92a281eb39ce337b1724a8c27ace73899ec5c92a309e738ce1e7b1724a8897002738cdec5c92a15da9a9ce337b172414c27002a49cdec4a8c2079a8a9ce337b1df5c92a70029a9ce337b1723098009ce337b17f5c92a6002738cdec4a8c200da979ce337b1724a8c279da738cdec5c92a309e738cdec5c92a224597
  | 6, 1, 8 => 0x9ce337b1724a8891e1e738ce1d7b1724a8c279ce337b1c45c92a309c009cdec5c92a2801e6a6a738cdec78d72309e869ce337b1724a8c279ce337b1724a8c20c1e9c9ce337b1724a8c279ce5b8cdec6f1724a9e8a9ce438cdec5c92a79ce337b1da5c92a1a5c00a92738cd2a3082c69ce337b1724a902309e738cdec6f1724a8107a92738cdec4a911309e738cdec5c94a4a8c27
  | 6, 1, 9 => 0x9ce337b1724a9111a5e9a9ce337b1725a8c279ce337b1724ad2a309ea4a6a337b1724a8c27002738cd724a8a00b1a7396233899ec4a8c279ce337b1724a911281e738cdec5c92a3081b79ce337b1b45c92a309e738cdec5c92a308617002738cdec5c8c2011a738cdec5c92a3089d7002737b1724a869079800a2a738cdec5c84b69ce337b1724a8c2131e738cdec5c92a308967
  | 6, 1, 10 => 0x2a49ce337b12a225a738cdec5c92a2243e79ce3386dec77d2a309e738cdec5c9514a8c279ce337b19f5c92a225c009ce69769724a8c269ce337b1bc5c92a415c009ce337b0c212c3e69ce3a8cdec5c92a1a5c009ce337b1724a8636002738cdec6f1724a9a738ce0f7b1724a8c279ce337b1724a8c21d9c009ce337b1724a8ff6002738cd724a8690b1a738cdec5c92a33c1e7
  | 6, 1, 11 => 0x2738ce0f5c905309aa49ce337b12a308b37ace739a5ec5c92a309c009ce337b1724a85269ce5b8cdec5c917309e738cdec5c92a3084a79ce337b1da5c92a20de738cdec5c92a3085e79ce628cdec5c92a309e738cdec5c92a3084079ce368cdec5c92a309e738ce187b1724a8c279ce4c8ce267b172309e738cdec5c9053b4c279ce687b1df5c92a309c008cdec5c92a308106
  | 6, 1, 12 => 0xace8a9ce337b1724a9e738cdec5c9584a8c279ce337b1724a8c208de738cdec6f1725a92a7a6a738cdec5c8c2281e7396e337b1724a8c279ce337b1724a8c20b5e738cdec5c92a308107a6a738cdec5c8c2079c00a6a8a9ce337b1726002735c92a3082c079a738cdec5c92a3080579ce5f8cdec6f1724a9e738ce097b1724a8c27a42337b1724a8ed309e9a9ce337b1723082c7
  | 6, 1, 13 => 0x9ce5b8cdec5852a309ea49ce337b1bc4a8c27002738cdec5c92a171a738cdfb7b1724a8a079ce337b1da5c92a225c00ab2a49ce337b12a69ce337b1724a8b31a5e9ca2a738cdec5c92a70029a9ce337b0c20f9a738cdec5c9604a8c27a92738cdec5652a309ea49ce338adec4a8c27002738cdec5c917309a738cdec655725652a79ce337b1724a8b3281e9a9ce337b172308697
  | 6, 1, 14 => 0xa92738ce007b12a309e738cdec5c92a3080979ce33895ec5c92a309e738cdec5c9594a8a079ce337b1bc5c92a0b1e738ce307b1724a8c27002737b1724a889079a738d2337b1724a8c279ce337b1724a8c22f9e738cdec5c92a3082e79ce498cdec5c92a309e738cdec5c92a414c27002738cdec6f12a1e1aaf9ce337b1724a8bb79ce337b1724a8c2121c009ce337b1724a8c26
  | 6, 1, 15 => 0x2738cdec59d2a309a738ce1e7b172430c279ce337b1e35c92a309c009ce335c92a2242c69ce3385dec5c92a309e738cdec5c92a3b0c279ce337b1724a911225e738cdec5c92a280637a6a337b1724a91d309ea49ce33899ec4a8c279ce337b1bc5c92a281e738ce227b1bc5c92a79ce337b1725652a1a5e738cdec5c92a3081779ce337b1bc5c92a079e8a9ce3383dec5c92a7
  | 6, 2, 0 => 0x9ce33899ec5c92a281c009ce33879594a8c26002738cdec629724a9a739be337b1724a8c27002738cdec691724a9a738ce007b1724a8a079ce337b1723b4c21a5c009ce337b1bc4a83e69ce5f8cdec5c92a309e738cdec5c92a224757a92738cdec7492a309c00a2a337b1724a81069ce337b1e45c92a309e738cdec5c92a1a46379ce337b1bc5c92a1a5e839ce337b1724a8897
  | 6, 2, 1 => 0xa92738cdec4a921309eb6a92738cdec4a8c27a2a7396e337b1724a9e738cdec5c92a3082179ce558cdec5c92a309e738ce057b1724a8c27a2a738cdec5c92a041e738cdec5c92a430c279ce337b1d25c92a281e738ce267b1724a8697a2a738cdec5c92a015c008cdec4a8c20f8106abe337b1df5c92a309e738ce0e7b1724a8c279ce33801ec5c92a1a5e738cdec5c96a4a8c27
  | 6, 2, 2 => 0x28a9ce337b1724a9a738cdec5c92a2cc8979ce337b1724d52a309e738cdec5c92a3082c79ce337b1724a889219ea49ce4f8cdec4a8c27a6a738cdec5c8c2225e739a6337b172468c27002738cdfd7b1724a9800a92738cdec4a8596ac69a9ce337b172309e738cdec5c92a480c27a6a738cdec5c8c212de738cdec655724a8c279ce337b1c15c92a309e738cdec749724a8697
  | 6, 2, 3 => 0x9ce337b1725652a225e738cdec5c911414c279ce698cdec5c92a281e7393e337b1724a86979ce337b1724a8c226dc009ce337b12a3083e69ce337d9ec5c92a309e7393e337b1724a8a07002738cdec5c92a361a738cdec5c92a308697a2a738cdec5c92a415e738cdec5c92a308a079ce33889ec5c92a309e738cdec5c92a308147a92739a6337b12a309e738cdec5c92a3081e7
  | 6, 2, 4 => 0xa6a738cdec5c8c22dde738cdec629724a86979ce337b17255d2a309c009ce337b1bc5c8ff69ce337b1ab5c92a309c009cdec5c92a1641e6a2a738cdec5c96a4a9c009ce337b1a25c92a69ce337b1bc63d724a9ea49ce337b1724a8697a7a738cdec5c92a309e738cdec6f1724a8897ab6a49ce337b12a309e739a6337b1724a8697a92738cdec5c92a281e738cdec6f1724a84b7
  | 6, 2, 5 => 0x2738cdec5c92a0d1aa49ce337b1564a8c27a6a738ce2a7b172309e738cdec5c92a308837aba738cdec5c92a309e738cdec725724a8c27002738cd724a8590b18009ce687b1724a8c269ce33899ec5c92a225c009ce3386dec4a8c269ce337b1725512a309e738cdec5c92a1a45f79ce337c5ec5c92a309e738ce0c7b1df5c8c279ce33801ec5c92a225e738cdec7412a474c27
  | 6, 2, 6 => 0xa6a738cdec6f1724a9e8a9ce337b1724a82c79ce4f8cdec5c92a2a5c009ce4f7b172444c269ce337b1725052a3b5e738cdec6d12a308b379ce4a8cdec5c92a309eafa6a738cdec5c8c279ce337b1724a8c2045e738cdec5c92a3080379ce337b1724a8c22a5e738ce0f7b1724a8967a928a9ce337b12a309e738cdec749724a8897a2a738cdec5c92a481e9a9ce337b172308047
  | 6, 2, 7 => 0xa2a738cdec5c92a1a5e738cdec5c92a3084b79ce337b1725592a1a5ea49ce337b1df4a8c27002337b12a30810031a738cdec5c92a3602c7a6a738cdec5c8ed309e8a9ce337b1724a8a07002738cdec5952a309a738cdec5c9564a8a079ce4e8cdec5c92a309e738cdec5c92a3081d7a2a738cdec5c92a079eac9ce337b1bc5c92a79ce337b1724a8e6309e738cdec5c92a308277
  | 6, 2, 8 => 0x2738cdec5c8ff309aaf9ce337b1bc5c92a79ce4f8cdec5c92a225e738cdec77d724a8a079ce337b18f5c92a309e738cdec789724a8c27a6a738cdec5c8c2165ea49ce438cdec4a8c279fe738cdec5c92a309c00a2a738cdec4a83e69ce337b1724a8c2225e7399e337b1724a8c27a92738cdec4a91d309e9a9ce337b172584c279ce337b1724a889171eb19ce337b1724a8c27
  | 6, 2, 9 => 0x9ce438cdec5c92a281c00a1a738cdec5c92a6a92738cdec5c92a225c009ce337b1724a83069ce337b1724a8c2135e738cdec5c92a474a07a6a738ce1e7b172309e7399e33899724a8c279ce698cdec5c92a225eb39ce337b1724a8be79ce337b1df5c92a1a5c00a92738cdec3084b69ce337b12a30810031e738ce005c92a308897a6a738cdec5c96c309e738cdec5c92a308567
  | 6, 2, 10 => 0x2738cdec4a8c2031a738cdec5c92a4146179ce337b1bc5c9614a9e9a9ce337b1723087879ce337b1b15c92a309c009ce337b1722804b6002738cdec5c92a185a738cdec5c92a3080e79a6638cdec5c92a309c009ce337b1724a89669ce438cdec5c92a1a5e738cdec6f1724a8ed79ce337b1725492a309c009ce337b1cf5c8c269ce388cdec5c92a309e738cdec5c92a474697
  | 6, 2, 11 => 0xa6a738cdec5c8c20f9e738ce1e7b1bc5c92a79ce337b1724a8c20a5e7390233899ec5c92a7002738cdec4a83e0d1a738cdec5c92a308b77002738cdec748ed309ab5a6a738cdec5c8c279ce337b1724a8c20e9e738cdec6f1724a85979ce337b1724a8c204de738cdec5c92a31cc27ab2738cdec5c92a309c009ce337b1721a44b6a6a738cdec5c92a309c00002a4a6a337b0c25
  | 6, 2, 12 => 0x2737b1723084b079a738cdec5c9564a88979ce337b1e95c92a309eb3a92738cdec4a8c279ce337b1724a8c216de738cdec5c92a308047002337b1724a810025a738ce2a7b1724a8c27a2a738cdec5c92a12de8a8cdec5c92a308b37ab2a49ce337b1724a9c009ce337b1724a85e69ce437b1724a8c2281e738cdec73d725a8c27002a4a6a738cdec309a738cdec5c92a3080f7
  | 6, 2, 13 => 0xace738cdec5c92a281c00a6a738cdec5c86969ce337b1724a8c20bdc009cdec5c92a33c1e6002738cd723084b0b1a738cdec5c92a3082270029a9ce337b172281a738cdec5c92a1a4667a2a738cdec789724a9c009ce588cdec4a8c269ce337b1bc5c92a1e1c009ce337b1724a8056a2a738cdec5c92a225e738cdec5c92a3085a79ce337b1725312a309eaf9ce337b1724a8c27
  | 6, 2, 14 => 0x9ce337b1bc5c92a0f9c009ce337b1723984b69ce337b172550c22cde869ce337b1724a8a0700273932337b172309a738cdec731724a8c279ce358cdec5c92a309e73902337b1724a8c279ce337b1725852a309e738cdec77d724a8897ace738cdec5c92a1a5e738cdec5c9674a8c279ce337b1cb5c92a309e738cdec6f1b05c92a79ce337b1724a810025e738cdec5c92a3b4c27
  | 6, 2, 15 => 0x2a48cdec4a8c2041a9aa2a738cdec5c92a79ce337b1725b12a309e738cdec5852a3b4c27002738cdec5c92a2f9a7390e337b1724a88979ce337b1724a8a0275e738fa337b1724a88979ce33879725652a309e738cdec5c92a3085979ce3383d724a905309e9a9ce337b1da5c8c279ce337b1724a8eb309e738cdec5c92a474897002a49ce337b1bc4a9aa49ce3383dec4a8c27
  | 6, 3, 0 => 0x9ce337b1725452a281e738cdec691725852a79ce3383dec5c92a1a5e738cdec5c92a45cc279ce337b17b5c92a309e738cdec5c92a370c279ce3383dec5c92a281e73952337b1724a8c279ce337b1724a8a01d9c009ce337b1722244b60029a9cdec5c8c20798009ce337b1d04a8c269ce33879ec5c92a309c009ce337b1724a8096ab28a9ce337b1724a9e738cdec5c92a1a4617
  | 6, 3, 1 => 0x9ce337b1724a8c2119e738cdec5c92a308497a927396e337b12a309c009ce337b1723b4696a92738cdec4a8c2041e738cdec5c92a308787aca738cdec5c92a309c008cdec5c8c20400b6002337b1724a8a0041a738cdec5d1724a8c279ce337b1785c92a309e738cdec5c92a308ac70029a9ce335c8c20b1a9a9ce337b172444c279ce337b1724a8c2175c009ce33831ec5c8c26
  | 6, 3, 2 => 0x9ce5b8cdec5c92a281e738cdec5c92a2801079ce337b1724a8c20e1eb59ce337b1724a8c279ce337cdec5c92a309e738cdec6c1724a8c27002738cdec5c91a309a738cdec5c9324a8c279ce337b1724a869179e738cdec769bc5c92a7abe739a6335c92a309c009ce5b7b1614a8c26abe8a9ce337b1724a9e738cdec5c92a308bb78ce267b1df5c92a309c008cdec5c92a1a4106
  | 6, 3, 3 => 0x29a9ce337b172225aa49ce337b12a414c279ce337b1724a8c2049e738cdff7b1724a8c27002a49ce337b12a309a7396e337b1724a86979ce337b1724a8c20f9c009ce337b1724a9206a2a738cdec5c92a3b5e738cdec5c92a1a41079ce3384dec5c92a309c009ce337b1955c92a6002737b1bc5c92a079a738cdec67d724a8c279ce337b1723081002de738cdec5c92a308b87
  | 6, 3, 4 => 0x2738cdec5c94a4a88979ce337b172444ed309c00a92337b16a4a8c26ace738cdec5c92a225e738cdec5c92a444637002738cdbc5c92a0b1a738cdec6f1724a9117001ec5c92a3081e041a8a9ce337b1725852a7
  | 7, 0, 0 => 0x9ce698cdec5c92a309e7393e337b1724a8c27002738cdec5c92a165a738cdec749724a8c279ce33899ec5c92a309e738ce007b1724a8c279ce337b1bc5c92a309e738cdec5c9594a8c279ce337b1724a8c22cdc009ce337b1724a8896002738cd724a8c20b1a738cdec5c92a444c27002737b1724a8c2079a738cdec769724a8c27002738cdec5c92a1a58009ce337b1724a8a06
  | 7, 0, 1 => 0x9ce337b1724a905309c009ce337b1724a8c269ce5b8cdec5c92a309e738cdec5c92a308107002337b1724a8c20418009ce337b1bc5c92a69ce3383dec5c92a309eb39ce337b1724a8c270029a9ce337b1723098009ce337b1723084b69ce438cdec5c92a309e738cdec5c92a474c279ce337b1df5c92a309e8a9ce337b1724a8c279ce337b1725592a309ea49ce337b1724a8c27
  | 7, 0, 2 => 0x9ce337b1724a8c21e1e738ce1e7b1724a8c279ce337b1724a8c2165e738cdec5c9614a8c279ce337b1724a8ed309eaf9ce337b1724a8c27a6a738cdec5c92a309e738cdec5c92a3088979ce337b1724a8c212dc009ce337b12a3083e69ce337b1724a8c21a5e738cdec5c92a308a079ce337b1724a8c2079c00a2a738cdec5c92a69ce337b1724a8c20b1e738cdec5c96a4a8c27
  | 7, 0, 3 => 0x2a49ce337b12a309a738cdec5c92a3083e7
  | 8, 0, 0 => 0x9ce337b1724a8c26
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 34
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 74
  | 8 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c00071c800000000e0070c0000e31c68e34c00007ff07f8300000ff03f81fc00000700e40720000000fff8003c000000001ffff
  | 0, 1 => 0xfffff800000003fc001fff000001cff97fcbc000003f01f80f0000e003e01f3c0000000e0070f00001ce3971cb00000738e40000
  | 0, 2 => 0xf0f00000001f3f3330738e5c72ccccc0000071cb0cccc0000038d30f0f000007e0c003fc0000007f0ffff000000003c0003fffffffff
  | 0, 3 => 0xfffffffffffffffffc00001ffffffff00000000000003fc001fff00000000007ffc3fc0003f01f80fff00000007e03fc3c3800f807cf
  | 0, 4 => 0xff0000fc00003fc3c3800f807cff0f00003e0003f3330738e5c72ccccc00e3900030cccc0071a00030f0f00fc18000003fc000fe0000
  | 0, 5 => 0xf1f001800c3fffc03ffffffffffffffffffffffffc03ffe000fffff00000000000003ffffe0000000000fff80003fc0003f01f80f
  | 0, 6 => 0xcccc1ce3901cb33330700e5c72c00cc1ce3971cb00330700e4072000001c03900000000070000072000c00003801c0000cf8c01a00d0
  | 0, 7 => 0xfffffffffffc03fffc0fe07f000ff1c03901c8003fc0000000000000ff03f800000003fc00007f000f0e003e01f3c03c3800f807c0
  | 0, 8 => 0xf0000fc07e03c3c0003f01f8000ccc1ce3971c803030738e5c72c0c0c1ce01700800c0c0c7023810fffffffff81ffffffffc0ffffff
  | 0, 9 => 0xf3ffffc7fe3c3fffc7fffff83fffff1ffc1ffffc3c3ffffffffff0f0f1ffc1fe0c03c3c00000000000001ffc18000000007c001f830
  | 0, 10 => 0xe31c68000000038c00038d0330000fc07e03ccc000070038033030e003e01f3cc0c38001800c30fffffffffffc03ffc000000000
  | 0, 11 => 0xc0000000000030fcfffff1ff8f333ffff1ff8ffcfffff8fffe38dfffffe31c6ffffccccffffffffff3333e31c68e34ccccc000000000
  | 0, 12 => 0xc0c00000001c03030000000000000000003801c030000000e0000c00000003800003000000000070c00000000001c000000000000000
  | 0, 13 => 0xffff000387ffffc3c0000e007cfcccc0003871cb30303800f807cfc0c00003801c3f0300738e5c72cc0c00003801c330300000e00000
  | 0, 14 => 0xcc0000000000000000038000000000000000700030330700e4072cffff00fff81c3fc3c0000f807cff0f00003e01c3f3330038e4070c
  | 0, 15 => 0xc0c000e3801c300000038e00000cc0000e0071c330300000e1c70c00000000071c03300003f01f80fcc001ce3971cb3300003801c00c
  | 1, 0 => 0x1c00000000000000000001c00070000000070000070000001c000000033300038e1c70cccc00003801c333000038e1c00c
  | 1, 1 => 0xc0c1ce0171c800330700e5c720ffff1c0007fffc000070001fff0cccc1c00071cb00000738e5c72c00001c00071c800000700000000
  | 1, 2 => 0x1ce00000030300700e1c72cc0c01c00071c830300000e0070c00001c03871c830300700e0070c00001c03800003000070001c72c
  | 1, 3 => 0x1c000000000000000e00000000000000000033300738e1c72ccc001ce0071cb3300070001c72000001ce0071c83300073801c00c
  | 1, 4 => 0xc0c00003801c300000738e40700c0001ce39000303030738e5c02000cc1ce3901c833330738e4000c00001ce3971cb00000738e40000
  | 1, 5 => 0x1ce3900000000070001c720ccc01ce3971c333000738e5c00ccc001ce39000000000738e5c000c0c01ce3901c330300738e40000
  | 1, 6 => 0xcccc0003801c333330000e00000cccc0000001c033330700e40720cccc00000000033000738e5c72cc0c01ce3971cb00000738e5c720
  | 1, 7 => 0xcccc1ce3901c333330738e40000cccc1ce0071cb33330700e1c72ccccc1c00071c833330700000000cccc00e3871c33333003801c00c
  | 1, 8 => 0xccccffffffffff333073fe5ff2fcccc1fff9ffcf3333073fffc72fcccc1ce397ffff3330738e5c72ccccc1ce3971c833330738e5c00c
  | 1, 9 => 0xffff1ce397fffffffc738e5c72ccccc1ce397fff3ff30738e5ff2ffcfc1ce3971fbf3f3c738e5ff3cccff1ce3971ff3fffc738e5c72f
  | 1, 10 => 0xffff1ce3971cb3333073fffc72cffff1cfff8003c000073ffe0000ffcc1cff971cbff3f0738fdc72fcfcf1cff9f1cb333fc738ffc72c
  | 1, 11 => 0x1f0007ffc000007c001ff30cfcc1cff97fcb333ffff8ffc7fcccff1ce3971cb3333c7f8e7c73cffff1cfffffffffffc73fffc72f
  | 1, 12 => 0xffff1fff9fffff3f3c7ffe7ff3ccfcf1ce3971cb333307ffe7c72c0f0f1fff9fe0c000007ffe60000cccc1fe397fcf03c3c7ff07ff30
  | 1, 13 => 0xf000e003e01f3fc000000e0070ff000000000003fc000000000000000000000000000000000000000ffff1ffffffcfc00007fffe0000
  | 1, 14 => 0xf000000380003f0300000e0070c00000003800003c00000000070ff000000000003f0300000e0070c00000000001c03c00003f01f80f
  | 1, 15 => 0xf0c00003801c3fc300000e0000ff0c00000001c3fc300000e0070cf0c00000000003c000000e0070fc0c00003801c300000000e00700
  | 2, 0 => 0xc0c00003801c300003800f807cf0000e000001f000000000000700000000000000000003800000000f0f00003e01c3fc3c0000e007cf
  | 2, 1 => 0x3c303800e007cff0c00003801c3fc0038000007cff0000000001c3c00038000007c0f000e00000003f0303800e007cc
  | 2, 2 => 0xf000e003e0003fc000000e0000f0000e003e000030303800f8070cc0c00003801c300003800f807cf0000e003e000000000000e00000
  | 2, 3 => 0xf0f00003800003c3c0000000700f0f00000000003c003800f807cfc0c0e003e01f300003800f807c0f0c0e003e01c3fc300000e0070f
  | 2, 4 => 0xf0f0e003e00003c3c38000007cff0f0e000001f03c3c0000e0070ff0f0000380003fc3c000000070ff0f0000000003fc3c0000e0070c
  | 2, 5 => 0xffffe003e7ffffffff800f807cff0ffe003e01fffffff800f807cff0f0ffffffffffc3c3800f807cff0f0e003e01f03c3c3800f8000f
  | 2, 6 => 0xf3f3e31fe8ff7fcfcf800f807cff0ffff03f81fffc3ff800f807cff0f3e303e81f7fffff83ffe07cfffffe003e01f3fc3ff800fe07cf
  | 2, 7 => 0xfccc1ce3971cb3c000738e4000fcccc1ce3971cb00000738e40000f0001c00071cbf3330738e5c72c00001c00071c83f00003801c00f
  | 2, 8 => 0xccccfce3971fb33330738e5c72c0000fc00071f80000070001c720fcf0e0e3e71f3ff3c3800f807cffccc1ce3971cbff330000e0070f
  | 2, 9 => 0xf0f01ce39000033333f38fdc72ccccc1ce3971cb00003f38fc000000001ce3900003c3c3f00f9c7eff0f0e003e01f3fc3c070001c720
  | 2, 10 => 0x3f3f3f38fdc7effcfc1ce3971cbff3f3800f807cffcfc1ce3971cb3f3f0000000000f0f0fce3f01f3fc3c3800f807cf
  | 2, 11 => 0xfc0000e007e03fc00000001f80f0000000007e003c00000000000fcc0000e007e030000003f01f80f0000000007e0000000000000000
  | 2, 12 => 0xfc07e003f00003f01c00ff00000fc00003c000003f000000cc0000fc070030000003f01f80f000000fc0000000000000000000
  | 2, 13 => 0xff0000fc000003fc0000001f80fff00000007e003fc0000000000fff0000e0070033fc00000000000f00000fc07e03f300003f01f80c
  | 2, 14 => 0xffff00fc07e03ffc3c03f01f83fffff00fc07e03ffc03fffffffffff001cff97fcbffc0003f01f80fff0000fc07e003fc0003f00000f
  | 2, 15 => 0xff33e3fc6fe37ffccc03f01f80fff0f1ffc1fe0fffc3c03f01f80fffff00ffffe03ffffc03f01f80fff0f00fc1fe03ffffc03f01ffff
  | 3, 0 => 0xffc00003801c33fc0003fe1f80fc0c000ff801c30000003fe00000ff0000fc07fc3ffc0003f01f80fc0c0000387fc30000000001ff00
  | 3, 1 => 0x1c0007fc80000070001c72000001c0007e000000070001c72000001c00000003ff0003fe1ff0fffc000fc07e03fff00000e0070f
  | 3, 2 => 0xf0c01c0387fcbfc300000e0070fcccc1ce397fcb33330738e5c72c00001ce397e0033330738e5c72c00001ce3900000000070001fff0
  | 3, 3 => 0xff001cfc07fcbffc0003f01f80fff000000001c3ffc0070001c720ff001cfc07e03c000073f01c72000001cfc000003f330738e5ff2f
  | 3, 4 => 0xfccc1cff971cbfc30073fe4070ff0c00003801c3f333073fe5c72ccccc1ce3971cb0000073fe4000000001ce3900003ff0073fe1ff2f
  | 3, 5 => 0xff001cff97fcbf333073fe5ff2c00001cff97fc83ff0073fe5ff0fff001cff97e03ffc0003f01f80fff00000380003ffc00738e40000
  | 3, 6 => 0xffcc1ce397fcb3ff3070001ff20ffcc00ff87fc3fff3003f01f80fffcc1ce3971cbfff30000e0070fffcc1ce3971cb3ff30000000000
  | 3, 7 => 0xffff1cfffffcbc000073ffe0000ffff1cff97ffffff3073fe5ff2fffcc1cff97e03fff3073fe5c72cffcc1cff900003ff3073f01ff2f
  | 3, 8 => 0xe0ffe00003fc0383f01ffcfff0000fc07e03fc3c3800f9ffcff0f0e003e01f3fc3c3800f807cf0000e00007ff03ff3c7ffe7ff3f
  | 3, 9 => 0xfff0e003e01f3fffc0000e0070ffff000e3871c33ffc0000000000ff00e0ffe7e03ffc0003f01f80ff0f0e0ffe01f3fc3c3800f807cf
  | 3, 10 => 0xfffcfcfff7ffbffff073fe5ff2ffffc00fc07e03ffff3800f807cffffc1ce3971cb3ffc383ff9ffcffff000ff87fc3fffc003f01f80f
  | 3, 11 => 0x3fc001f8000000ff00001f000003fc001c72000001c00071c800003fc000000000001c000000000000000000000
  | 3, 12 => 0x1c0007fc80000070001f8000000000007fc00000000001f8000000e000001f00000070001c72000001c000000000000000000700
  | 3, 13 => 0xffff03ffffc3fffffc001ffff0000fffffffffc0003fc001fff00000ff0007e0000003fc00007c00000ff00000000000380001ffc0
  | 3, 14 => 0xcccc1ce3971cb00003ff8e4000000001ce39000033003ff801fffcc0c0ff0387fff30300000e0070c3333ff1c6fffcc3c3ffff07fff0
  | 3, 15 => 0xccccff0007ffc33330738e5ff2ccccc1ce3971cb333300000000000000ffe397ffc00003fc001fff000001ce39000033333ff8e5c72c
  | 4, 0 => 0xf0f0ff03e01f3fc3c3800f807cf0000ff03e00003c303fc0e1fffff0c00003801c3fc003fc001ffff0000ff0007ffc33333ff8e5fffc
  | 4, 1 => 0xf0f0ff03e7ffffc3c3fc001fff0f0f0000007e03fc3c3800f807cff0f01c03871cb3c3c00000000000000ff03e7ffc00003fc001fff0
  | 4, 2 => 0xfffc07ffc00003fc001fff0ff00fffc07e03ffc0003f01f80f0000fffc000003f3f3ff8fdfffffcfce003e01f3ff3f0738e5c72c
  | 4, 3 => 0xffcc1ce3971cb3fc03fff01ffffff00ff0007ffc3fc0073f01ff2fff0000fc07e03ffc038000007cfff001ce0071cb3fc00000000000
  | 4, 4 => 0x38000000000000000000fff0ffffe7ffffffc003f01f80ffff0e003e01f3fff33fffe5ffffffcc1cff97fcbfff3003f01f80f
  | 4, 5 => 0xe0ffe00000000073fe4000000001cfc000000000003fe00000000000fc0000000003800f8000000001ce39000000000700000000
  | 4, 6 => 0xf0fffffffe0c003ffffffe07f0fffffffff8003c0003fffffffff0000fffff800000003fff0000000000ff03e000000003fc0000000
  | 4, 7 => 0xcccc00000000000003fffffc7200000fffff80000000070001c720cc00ffffff00330303ffffe070cc0c00003801c30cccfffffe38d3
  | 4, 8 => 0xf0c0fffff81c3fc300000e0070ff000fffff8003c0003ffffe0000ccccffffff1cb33333ffffe0000cccc1cff971cb33330738e5c72c
  | 4, 9 => 0xf0f0fffff81f3fc3c3ffffe0000f0f000fc00003fc3c3800f807cff0f01ce3901c33c3c00000000000000fffff81f000003ffffe0000
  | 4, 10 => 0xff00e003e0003ffc00738e5c00cff0000000000000003ffffff8000000fffff80003f3f3fffffc7effcfce003e01f3ff3f0738e5c72c
  | 4, 11 => 0xffccfffffffcbfff3073fe5ff2fffcc00fc07e03fff30738e5c72cff00ffffffe03ffc03ffffe0000ff001cff97e03ffc0003f01f80f
  | 4, 12 => 0xff0007ffc0000003f01f8000000e003e01f000000738e5c72000000000000003ffc3fffffffcffff000fc07e03fffc3800f807cf
  | 4, 13 => 0xf0f0ffffffffffc3c3800f807cff0f000000000033333ffffffffccccc1ce3971cb333300000000000000ffffffffc00003ffffe0000
  | 4, 14 => 0xffff1c03901c83fffc03ffe000fffff000007fffffffc00000000fffff0000000003fc03fffffffffff0000fc07e03ffc00000000000
  | 4, 15 => 0xffff0003801c33fffc000e00000ffff0000001c03fffc000000000ffff0000000033ffff8c71a38d3ffff1ffc1fe0c3fffffc0fe07f0
  | 5, 0 => 0xffff1ce3901c33fffc738e40000ffff1ce0071cb3fffc700e1c72cffff1c00071c83fffc700000000ffff00e3871c33fffc03801c00c
  | 5, 1 => 0xffff0000000003fffc000000000ffff1fff9ffcf3fffc73fffc72fffff1ce397fffffffc738e5c72cffff1ce3971c83fffc738e5c00c
  | 5, 2 => 0xffffe003e00003ffff8000007cfffffe000001f03fffc000e0070fffff000380003ffffc00000070fffff000000003ffffc00000000f
  | 5, 3 => 0xffff000000003ffffc00001f800ffff0000000003fffff38fdc7efffff1ce3971cbfffff800f807cfffffe003e01f03ffff800f8000f
  | 5, 4 => 0xffff1ce397fcb3fffc70001ff20ffff00ff87fc3ffffc03f01f80fffff00fc07e003fffc03f00000fffff00fc000003fffc00001f80f
  | 5, 5 => 0xffffff0007ffc3fffffc0000000ffffe0ffe7ff3ffffc73fe5ff2fffff1cff97e03ffffc73fe5c72cffff1cff900003fffc73f01ff2f
  | 5, 6 => 0xffffffffffffc3ffffffffff80ffffffffff81f3ffffffffffc72cfffffffff80003fffffff01ffffffffff03e7ffffffffff8e5fffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2c41030c10000090860430c0000410c20610c000025200900000002401000800000090040020000000024a000280000000004945
  | 0, 1 => 0x6d6da248280001b5240db4500006d6da36d3c000125b28d94f00006425a12d3c0001909684b4f00002c61830c300000b18608208
  | 0, 2 => 0x505000000137151110b1861c72c4444000005149044440000028d1050500000480c001540000004b0000000000000000001b5b68db4f
  | 0, 3 => 0x55556d6da7fffd5554000016df5555500000492c15555b5241fff55555000005b7d5540125b29f94f5500000005a5154141909684fcf
  | 0, 4 => 0xaa0000b4a0002a8281909f84b4fa0a00026e0002a2220b38e4c30c888800a290002088880051a00020a0a009018000002a8000960000
  | 0, 5 => 0xf12001800c3fffc02dbf6dffaaaa6dfffb6d3eaaa802dbe000aaaaa0092580002aaa9b7ffe920aaaaa00b6f8002aa80127f28d94f
  | 0, 6 => 0x88cc34a39018a11330d00c5472400cc3c63931cb00330d00c40620008834031008000110d0040062000c0240300180000ce080120090
  | 0, 7 => 0xffff6ffb7ffc03fed80d606b000ffb603581ac003fe4809604b000aab6035808000156d804006b000f0e427e13f3c03c2900d00680
  | 0, 8 => 0xf0049fca7e53c3c0027601b0000ccc3cc31618803030f3865c32c0c0c18c01600800c0c0c6023010aaffb6b7f81ae957fed80d76ff5
  | 0, 9 => 0xf3f9bd85ec2c2bebc6ffbfb03a5f5f1bd81ff7d43c3dfff6ffb7f0f0f1bd81ec0c03c3c4a40720300a0a1bd81a400014146d201b030
  | 0, 10 => 0x2222c31c68400844470c20038d13300497ca3e53ccc010470838433030e425e12f3cc0c30011808c30fffbfdb5edac03ffe4a49724b0
  | 0, 11 => 0xc0000020810430fcff6f71fb8f333fff71f78fbceeeef0efbe38db7777c31c6df7dccccfbdf7afbdf3333c31c68e34cccce084122090
  | 0, 12 => 0xc0c02403011c130300000800400c0c02423811c330200908e0430c80802423800823010090860470c40402401011c100000900400200
  | 0, 13 => 0xd5d5242385bff74340908e04fcdc4c42423851cb30301909e84f4fc0c06427a13d3f0300b18e0c70cc0c02423811c330300908e00608
  | 0, 14 => 0xcc0000800400022000238208008440008400704130330d08e4472ceaea24b7f91c3bc3c0909f84fcfe0e02427e11c3b2320928e4470c
  | 0, 15 => 0xc8c02ce3831c322200b38e08208cc402ce1871c331300b18e1c70c44402c41071c13300127b29d94fcc002ce1870c33300023821c10c
  | 1, 0 => 0x44443401051c91111040001042044003c41070c110100f1040c70400003c410208033300b38e1c70cccc024a3851c333200b38e1c30c
  | 1, 1 => 0x4c4c3cc1171c911330f10c5c72455553c4107bfd55554f1041eff544443c41071c911110f1861c72c44443c41071c911110f10418620
  | 1, 2 => 0x88003ce18208231310f18e1c72cc4c43c43071c931310d08e1472cc4c43c63871cb30300f18e0c70c80803c638208231110f1861c72c
  | 1, 3 => 0x88883cc31208022220d28e40208888810821000033310f38e1c72ccc443ce1871cb33110f3041c724cc443ce1871cb33000f3861c30c
  | 1, 4 => 0xc8c834a3911c332320f38e4c70cc8883ce3930c323230f38e5822888cc3ce39218a22220f38e4820888883ce3930c322220f38e48208
  | 1, 5 => 0xcccc3ce39618a33330f30c5c724ccc83ce3971c333220f38e5c30ccc883ce39608233220f38e5c30cc8c83ce3931c332320f38e48608
  | 1, 6 => 0xcccc34a3951cb33330d28e50628cccc3483151c933330d20c50620cccc10821410833330f38e5c72ccccc3ce3971cb33330f38e5c72c
  | 1, 7 => 0xcccc3ce3971cb33330f38e58628cccc3ce3971cb33330f38e5c72ccccc3cc3171c933330f30c58620cccc3ce3971cb33330638a5c52c
  | 1, 8 => 0xcccc7defb77dbf3331f7beddf6fcccc3deb975cb33330f39edc72ecccc3ce3973db73330f38e5c72ccccc3ce3971cb33330f38e5c72c
  | 1, 9 => 0xdddd3ce397bff77774f38e5e7bcdddd3ce397bff77730f38e5ef6ddcdc3ce3973fb73734f38e5e73cccdd3ce3971ef33330f38e5c72c
  | 1, 10 => 0xeeee3cf3df1cb3bbb8f3dffc72eaaaa3cf7fa082aaaa8f3dfe820aeecc3cf7b71cbbb3b0f39fdc72ecece3cf39f1cb333b8f38f7c72c
  | 1, 11 => 0x55553f4907ffd51514fd241f734cfcc3dfb97dcb333fefb8f7c7bcccffbee3df1ef3333cfb8e7c73cffff3cf7ffbfffbbb8f3dffc72e
  | 1, 12 => 0xdfdf3ffb9ffff73f3cffee7f73ccfcf3ef39f9cf33b38ffee7d72c8f8f3ffb9ec8e22a28ffee69208cdcd3feb97dcf13d3cff647f734
  | 1, 13 => 0xf0006425a12d3fc001909684b4ff0004024a1253fc000000000000a0004024a000294001000004945efef3fffffdcfaaaa8ffffe920a
  | 1, 14 => 0xf0806427a12d3f8301909e8470ea0806427a0082bc101909684f4ff0006425a12d3f4301908e04f4d50406401013d17c00125b28d94f
  | 1, 15 => 0xf0c06427a13d3fc301909e84f4ff0c06427a13d3fc300908e0470cf0c00002001003c301909e84f4ff0c06427a13d3fc301909e84f4f
  | 2, 0 => 0xd0d0a423811e314143909684fcf5050e401013f154142900404784505080000012000003900400200f0e06427e13d3fc341909e84fcf
  | 2, 1 => 0xa0a08002400003c343909e84fcff0d0e427a13f3fc143909684fcff050e425a13f3fc143909684fcff000e425a12d3f4343908e04fcd
  | 2, 2 => 0xf0a0e427e12d3fc283909f84b4ff0a0e427e12d3f8383909f8470ee0e0a423c11c328283909f84b4fa0a0e427e0082a8282908f00208
  | 2, 3 => 0xf0f0a423c01a23c3c2900d04784f0f08002401203c3c3909f84fcff0f0e427e13f3fc3c3909f84fcff0e0e427e13d3fc383909f84f4f
  | 2, 4 => 0xf0f0e427e01a2bc3c3909f84fcff0f0e403413f17c3c3909f84fcff0f0e427e13f3fc3c3909f84fcff0f0c026e1373fc3c2908f0478c
  | 2, 5 => 0xf5f5e427e5bfffd7d7909f96ffff0f5e427e13fffc3c3909f84fcff0f0ed6fe37f3fc3c3909f84fcff0f0e427e13f3fc3c3909f84fcf
  | 2, 6 => 0xf3f3e73fe9ff7fcfcf98dfa6fdff0fff627f93fffc3ffd89fe4ffff0f3e627e93f7febeb92dfe4fcffafae4b7f93f3fc3eb909fe4fcf
  | 2, 7 => 0xfccc3ce3971cb3e221f39eccb4feccc7ce7b71cbaa221f39ec820af4447c65a73dbf7331f38e5cf6d54447c41073d97f00123929c94f
  | 2, 8 => 0xdcdcfce3973fb77372f38e5c7ac5454fc41073f955152f1041c7a4fcf0ece7e73f3ff3c3929f94fcffccc7ce7b73dbff331d29ed4f6f
  | 2, 9 => 0xf8f8bce3d21a23b3b3f39fdc72eececbce3d71cb2a2a3f39fc820aa8a8bce3d20823d3d3f19f9cfeff4f4f427e53fbfd3d2f10d1c7a4
  | 2, 10 => 0x4948024003f3f3f39fdcfeffcfcfce7f73fbff3f3d29fd4feffcfcbce3d71eb3f3f24209504a0f8f8fce7f33f3fe3e3d29fc4fcf
  | 2, 11 => 0xfd0049eca7e53fd40125b29f94ff500496ca7e53fc00125b28d94fdd0049e887e535540125b29f94f5500494807e5155400000012000
  | 2, 12 => 0xff0049fca7e53ff80127f29d94ffa0049fca3653fe80127f28d94fee0049fca7443aa80127f28d94faa0049fca2402aa800024000000
  | 2, 13 => 0xff0049fca6c02bfc0127f29f94fff0049d807e517fc0102d29694fff0008f0878433fc00024012000ff0049fca7e53ffc0127f29f94f
  | 2, 14 => 0xff5549fca7f7fffc1527f29f97fff0049fca7e53ffc01b7f69fb4fff006dfda7ed3ffc0127f29f94fff0049fca7e53ffc0127f29f94f
  | 2, 15 => 0xff33cbfcefe77ffccf2ff3bf9dfff0f5bfcbfe5fffc3d6ff2ff97fffaa49feffe53ffea927fbff94fff0a49fcbfe53ffd5527f29fdff
  | 3, 0 => 0xffc024b3859c33fe01b7fe9fb4feac06dffa35c3aaa01b7fe8920aff406dfda7fd3ffc01b7f69fb4fd5c06d6b87fd355501b5241ff45
  | 3, 1 => 0x55447d4907fd955510f1041e72455007d4907ed151111f5241d72400007d49024803ff01b7fe9ff4fffc049fea7f53fff0192de96f4f
  | 3, 2 => 0xf5c47d6fa7fdbfd711d09e96f6fddcc7deb97fdb77730f38e5e72cdd887deb97ed373331f7ae5d72c88887deb9248215555f5241fff5
  | 3, 3 => 0xff447dfda7fdbffd1167f29fd6fff4474b5a5bdbffd10f3441e724ff007dfda7ed3fb911f7f69d72eaa007dfda2482bf731f7bedff6f
  | 3, 4 => 0xfecc7dffb77dbfeb21f7fecdf4ffac874b7b13d3fbb31f7fedd72eeecc3cf3971cb2aa21f7fec920aaa883cf3920823ff11f7fe9ff6f
  | 3, 5 => 0xffcc7dffb7fdbfff31f7fedff6fffcc7dffb7fdbfff21f7fedff4fff887dffb7ed3ffe2167fadf94fff8874b7b5ad3ffe20f3ce5a208
  | 3, 6 => 0xffcc7dfb97fdb7ff31f76c5ff65ffcc7dffb7fdbfff3167fadfd6fffcc7cf7b7bdbfff31d2ded6f6fffcc3cf3979cb3ff30424852420
  | 3, 7 => 0xffee7dfffffdbeaaa9f7ffe920affdd7dffb7ffffff31f7fedff6fffcc7dffb7fdbfff31f7fedf72effcc7dffb6d8abff31f7fedff6f
  | 3, 8 => 0xaaa0edffe2482bfd43b7f69ffcfff50c9fca7f73fd7c3b5bf9ffcff5f0e427e5bf3fc3c3b5bf8dfcf5550ed4907ff17ff3dfffefff7f
  | 3, 9 => 0xfff0e4b7e5bf3fffc392df96fcffff0acf3c79e33ffc2024912480ffa0edffe7ed3ffe8327fb9f94ffaf0edffe37f3febc392df84fcf
  | 3, 10 => 0xfffcfdfff7ffbffff3f7ffdffeffffcd9fef7f7bffff3d2dfd6feffffcbcf3d79eb3ffc3b7ff9ffcffff0edffe7ff3fffc327fb9fdcf
  | 3, 11 => 0x555592000492c15403fd241fb455050ff49037f151113fd241d7244444be41071c900003fd24092000000be410208000002480000000
  | 3, 12 => 0x5555ff4907ffd55557fd241fff55555ff4907ffd555576d201fdf55555f60105bfd55556f9041e7b45555be41069ac15556d804167b4
  | 3, 13 => 0x55ffff4b5fffd55557fd241fff55555ff6da7fffd5557fd241fff55555ff4907ffd55557fd241fff55555ff4906dac15557fd241fff5
  | 3, 14 => 0xccccbee3971cb22223ffae492088888bee39208237557ffa61fffdd5d5ff6b87fff75756d88e167bc7777ff5d6fffdd7d7fff647fff5
  | 3, 15 => 0xddddffcb17ffd77777ffae5fffdddddbee3979ef377764a08524b0ddddffeb97fff77777ff2c5fff5ddddbee3969ae33333ffae5d72c
  | 4, 0 => 0xf0f0ff6fe37f3fc3c3d89f84fcfa0a0ff6fe2482bd757fdbe9fffff5d5f627a5bfffd557fdb69fffff555ff6da7ffff7777ffae5fffd
  | 4, 1 => 0xf5f5ff6fe7ffffd7d7fd2d1fff5f5f5db6ee7f7ffd7d7d89f96ffff5f5be63c79ef3d7d64809124b0f5f5ff6fe7ffffd7d7fd2d1fff5
  | 4, 2 => 0xff55fffda7fffffd57ff641fff5ff00fffda7ed3ffc036ff29f94faa00fffda2482bf7f7ffbfdfffffdfdf6a7f5bffff7f6fb8f5e7bc
  | 4, 3 => 0xffddbef3979ef3fd57fff69ffffff55ffd907ffd7fd57fff69ffffff55dbfca7f7fffd57dad696fffff55bef1879ef3fd564a40124b0
  | 4, 4 => 0xaaaab6b3d80822aaaa4a4960000fff5ffffe7ffffffd76ffb9fdfffff5f6b7e5bfffff77fffedffffffddffffb7ffffff776ffadfdff
  | 4, 5 => 0xaaaafffffa482aaaabffffe920aaaaafffffa482aaaabffffe920aaaaadbfefa402aaaabdadfe020aaaaabef3da0822aaaafb4d68200
  | 4, 6 => 0xafaffffffec8eaabffffffe96baaaaafffffa482aaaabffffedb4faaaafffffa482aaaabffffe920aaaaafffffa482aaaabff6d69200
  | 4, 7 => 0xeeee92925c1083bbbbfffffd72eeeeefffffe58abbbbafb4d7c724eeaaffffff4c3bababffffed70eeaeab6b3d91c32eeefffffebadb
  | 4, 8 => 0xfaeafffffb7d3febabdadfe4f4ffaaafffffb6d3feaabffffedb4feeeeffffff5cbbbbbbfffff962aeeeeffffff5cbbbbbafbcf7c72c
  | 4, 9 => 0xfafafffffb7f3febebffffe968afafadbfefb773febebdadfe4fcffafabef3db1e33ebea4a4960480fafafffffb7f3febebffffe968a
  | 4, 10 => 0xffaaf6b7fdad3ffeaafbcf7e30cffaa92925c8003feabffffffb4fffaafffffec82bfbfbfffffdfeffefef6b7fd3fbffbfafbcf7c7ac
  | 4, 11 => 0xffeefffffffdbfffbbfffffff6fffeedbfefff5bfffbafbcf7e72cffaaffffffed3ffeabfffffb20affaaffffffed3ffeab6ffbff94f
  | 4, 12 => 0xffffffdb5fffd7ffff6ffbffdfffffff6b7fdbffffffefbcf7e7bcffff92925c92c3ffebfffffffcffffadbfefff73fffebdadff6fcf
  | 4, 13 => 0xffffffffffffffffffdadff6fffffff92925c92c3fffffffffffffffffbef3df9ef3fffe4a49724b0fffffffffffffffffffffffb6ba
  | 4, 14 => 0xffffb6935c9ac3fffe4adbf24baffff92925db7d7fffe4a49724b0ffff92925c92c3fffffffffffffffffdbfefff7fffffe4a49724b0
  | 4, 15 => 0xffffb6b3dd9ef3fffedacf726b8ffffb6935d9ed3fffeda4d726b0ffff92b2dd96f3ffff4e79f3cf3ffff9bda5ed2c3fffeda4d726b0
  | 5, 0 => 0xffffbef3df9ef3fffefbcf7a6b8ffffbef3df9ef3fffefbcf7e7bcffffbed35f9ed3fffefb4d7a6b0ffffbef3df9ef3fffe6bcb7e5bc
  | 5, 1 => 0xffffd2b6fc92ebffff4a4976df5ffffbffbdfdef3fffefbdffe7beffffbef3dfbff7fffefbcf7e7bcffffbef3df9ef3fffefbcf7e7bc
  | 5, 2 => 0xfffff6b7fc9aebffffdadff6ffffffff6935dbfd7ffffdadff6ffffffff6b7fdbfffffffdadff6ffffffff6b7fdbfffffff4adbf6dff
  | 5, 3 => 0xffffdbfefff7ffffff6f697fdf5ffffdbda5ed2c3fffffbdffeffffffffef7ffbfffffffdadff6ffffffff6b7fdbfffffffdadff6fff
  | 5, 4 => 0xfffffffbdffff7ffffff6d7fff5ffffffffffffffffff6ffbffdffffffdbfefff7ffffff6ffbffdffffffdbfefed2ebffff6ffbffdff
  | 5, 5 => 0xffffffdb5fffd7ffffff6d7b6b0fffffffffffffffffffffffffffffffffffffffffffffffffff7befffffffffedaebfffffffffffff
  | 5, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffff7befffffffffedaebfffffffffffffffffffffffffffffffffef7fffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 696 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 696 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 696 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 696 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_c0 : span (Z 2) 6 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := z2_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 32 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok z3_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c1 : span (Z 3) 27 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 59 → Z 3 i = true := span_ok z3_c1
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 59 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3 : ∀ i, 0 ≤ i → i < 59 → Z 3 i = true := z3_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 32 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := span_ok z4_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c1 : span (Z 4) 32 32 = true := by decide +kernel
private theorem z4_b1 : ∀ i, 32 ≤ i → i < 64 → Z 4 i = true := span_ok z4_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c2 : span (Z 4) 32 64 = true := by decide +kernel
private theorem z4_b2 : ∀ i, 64 ≤ i → i < 96 → Z 4 i = true := span_ok z4_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c3 : span (Z 4) 32 96 = true := by decide +kernel
private theorem z4_b3 : ∀ i, 96 ≤ i → i < 128 → Z 4 i = true := span_ok z4_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c4 : span (Z 4) 32 128 = true := by decide +kernel
private theorem z4_b4 : ∀ i, 128 ≤ i → i < 160 → Z 4 i = true := span_ok z4_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c5 : span (Z 4) 32 160 = true := by decide +kernel
private theorem z4_b5 : ∀ i, 160 ≤ i → i < 192 → Z 4 i = true := span_ok z4_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c6 : span (Z 4) 32 192 = true := by decide +kernel
private theorem z4_b6 : ∀ i, 192 ≤ i → i < 224 → Z 4 i = true := span_ok z4_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c7 : span (Z 4) 32 224 = true := by decide +kernel
private theorem z4_b7 : ∀ i, 224 ≤ i → i < 256 → Z 4 i = true := span_ok z4_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c8 : span (Z 4) 32 256 = true := by decide +kernel
private theorem z4_b8 : ∀ i, 256 ≤ i → i < 288 → Z 4 i = true := span_ok z4_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c9 : span (Z 4) 32 288 = true := by decide +kernel
private theorem z4_b9 : ∀ i, 288 ≤ i → i < 320 → Z 4 i = true := span_ok z4_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c10 : span (Z 4) 32 320 = true := by decide +kernel
private theorem z4_b10 : ∀ i, 320 ≤ i → i < 352 → Z 4 i = true := span_ok z4_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c11 : span (Z 4) 27 352 = true := by decide +kernel
private theorem z4_b11 : ∀ i, 352 ≤ i → i < 379 → Z 4 i = true := span_ok z4_c11
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 379 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 379 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 379 → Z 4 i = true := range_split z4_m2_0 z4_m1_2
private theorem z4 : ∀ i, 0 ≤ i → i < 379 → Z 4 i = true := z4_m3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c0 : span (Z 5) 32 0 = true := by decide +kernel
private theorem z5_b0 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := span_ok z5_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c1 : span (Z 5) 32 32 = true := by decide +kernel
private theorem z5_b1 : ∀ i, 32 ≤ i → i < 64 → Z 5 i = true := span_ok z5_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c2 : span (Z 5) 32 64 = true := by decide +kernel
private theorem z5_b2 : ∀ i, 64 ≤ i → i < 96 → Z 5 i = true := span_ok z5_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c3 : span (Z 5) 32 96 = true := by decide +kernel
private theorem z5_b3 : ∀ i, 96 ≤ i → i < 128 → Z 5 i = true := span_ok z5_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c4 : span (Z 5) 32 128 = true := by decide +kernel
private theorem z5_b4 : ∀ i, 128 ≤ i → i < 160 → Z 5 i = true := span_ok z5_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c5 : span (Z 5) 32 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 192 → Z 5 i = true := span_ok z5_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c6 : span (Z 5) 32 192 = true := by decide +kernel
private theorem z5_b6 : ∀ i, 192 ≤ i → i < 224 → Z 5 i = true := span_ok z5_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c7 : span (Z 5) 32 224 = true := by decide +kernel
private theorem z5_b7 : ∀ i, 224 ≤ i → i < 256 → Z 5 i = true := span_ok z5_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c8 : span (Z 5) 32 256 = true := by decide +kernel
private theorem z5_b8 : ∀ i, 256 ≤ i → i < 288 → Z 5 i = true := span_ok z5_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c9 : span (Z 5) 32 288 = true := by decide +kernel
private theorem z5_b9 : ∀ i, 288 ≤ i → i < 320 → Z 5 i = true := span_ok z5_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c10 : span (Z 5) 32 320 = true := by decide +kernel
private theorem z5_b10 : ∀ i, 320 ≤ i → i < 352 → Z 5 i = true := span_ok z5_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c11 : span (Z 5) 32 352 = true := by decide +kernel
private theorem z5_b11 : ∀ i, 352 ≤ i → i < 384 → Z 5 i = true := span_ok z5_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c12 : span (Z 5) 32 384 = true := by decide +kernel
private theorem z5_b12 : ∀ i, 384 ≤ i → i < 416 → Z 5 i = true := span_ok z5_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c13 : span (Z 5) 32 416 = true := by decide +kernel
private theorem z5_b13 : ∀ i, 416 ≤ i → i < 448 → Z 5 i = true := span_ok z5_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c14 : span (Z 5) 32 448 = true := by decide +kernel
private theorem z5_b14 : ∀ i, 448 ≤ i → i < 480 → Z 5 i = true := span_ok z5_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c15 : span (Z 5) 32 480 = true := by decide +kernel
private theorem z5_b15 : ∀ i, 480 ≤ i → i < 512 → Z 5 i = true := span_ok z5_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c16 : span (Z 5) 32 512 = true := by decide +kernel
private theorem z5_b16 : ∀ i, 512 ≤ i → i < 544 → Z 5 i = true := span_ok z5_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c17 : span (Z 5) 32 544 = true := by decide +kernel
private theorem z5_b17 : ∀ i, 544 ≤ i → i < 576 → Z 5 i = true := span_ok z5_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c18 : span (Z 5) 32 576 = true := by decide +kernel
private theorem z5_b18 : ∀ i, 576 ≤ i → i < 608 → Z 5 i = true := span_ok z5_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c19 : span (Z 5) 32 608 = true := by decide +kernel
private theorem z5_b19 : ∀ i, 608 ≤ i → i < 640 → Z 5 i = true := span_ok z5_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c20 : span (Z 5) 32 640 = true := by decide +kernel
private theorem z5_b20 : ∀ i, 640 ≤ i → i < 672 → Z 5 i = true := span_ok z5_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c21 : span (Z 5) 32 672 = true := by decide +kernel
private theorem z5_b21 : ∀ i, 672 ≤ i → i < 704 → Z 5 i = true := span_ok z5_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c22 : span (Z 5) 32 704 = true := by decide +kernel
private theorem z5_b22 : ∀ i, 704 ≤ i → i < 736 → Z 5 i = true := span_ok z5_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c23 : span (Z 5) 32 736 = true := by decide +kernel
private theorem z5_b23 : ∀ i, 736 ≤ i → i < 768 → Z 5 i = true := span_ok z5_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c24 : span (Z 5) 32 768 = true := by decide +kernel
private theorem z5_b24 : ∀ i, 768 ≤ i → i < 800 → Z 5 i = true := span_ok z5_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c25 : span (Z 5) 32 800 = true := by decide +kernel
private theorem z5_b25 : ∀ i, 800 ≤ i → i < 832 → Z 5 i = true := span_ok z5_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c26 : span (Z 5) 32 832 = true := by decide +kernel
private theorem z5_b26 : ∀ i, 832 ≤ i → i < 864 → Z 5 i = true := span_ok z5_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c27 : span (Z 5) 32 864 = true := by decide +kernel
private theorem z5_b27 : ∀ i, 864 ≤ i → i < 896 → Z 5 i = true := span_ok z5_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c28 : span (Z 5) 32 896 = true := by decide +kernel
private theorem z5_b28 : ∀ i, 896 ≤ i → i < 928 → Z 5 i = true := span_ok z5_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c29 : span (Z 5) 32 928 = true := by decide +kernel
private theorem z5_b29 : ∀ i, 928 ≤ i → i < 960 → Z 5 i = true := span_ok z5_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c30 : span (Z 5) 32 960 = true := by decide +kernel
private theorem z5_b30 : ∀ i, 960 ≤ i → i < 992 → Z 5 i = true := span_ok z5_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c31 : span (Z 5) 32 992 = true := by decide +kernel
private theorem z5_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 5 i = true := span_ok z5_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c32 : span (Z 5) 32 1024 = true := by decide +kernel
private theorem z5_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 5 i = true := span_ok z5_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c33 : span (Z 5) 32 1056 = true := by decide +kernel
private theorem z5_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 5 i = true := span_ok z5_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c34 : span (Z 5) 32 1088 = true := by decide +kernel
private theorem z5_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 5 i = true := span_ok z5_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c35 : span (Z 5) 32 1120 = true := by decide +kernel
private theorem z5_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 5 i = true := span_ok z5_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c36 : span (Z 5) 32 1152 = true := by decide +kernel
private theorem z5_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 5 i = true := span_ok z5_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c37 : span (Z 5) 32 1184 = true := by decide +kernel
private theorem z5_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 5 i = true := span_ok z5_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c38 : span (Z 5) 17 1216 = true := by decide +kernel
private theorem z5_b38 : ∀ i, 1216 ≤ i → i < 1233 → Z 5 i = true := span_ok z5_c38
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 5 i = true := range_split z5_b14 z5_b15
private theorem z5_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 5 i = true := range_split z5_b16 z5_b17
private theorem z5_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 5 i = true := range_split z5_b18 z5_b19
private theorem z5_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 5 i = true := range_split z5_b20 z5_b21
private theorem z5_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 5 i = true := range_split z5_b22 z5_b23
private theorem z5_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 5 i = true := range_split z5_b24 z5_b25
private theorem z5_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 5 i = true := range_split z5_b26 z5_b27
private theorem z5_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 5 i = true := range_split z5_b28 z5_b29
private theorem z5_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 5 i = true := range_split z5_b30 z5_b31
private theorem z5_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 5 i = true := range_split z5_b32 z5_b33
private theorem z5_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 5 i = true := range_split z5_b34 z5_b35
private theorem z5_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 5 i = true := range_split z5_b36 z5_b37
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m0_14 z5_m0_15
private theorem z5_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 5 i = true := range_split z5_m0_16 z5_m0_17
private theorem z5_m1_9 : ∀ i, 1152 ≤ i → i < 1233 → Z 5 i = true := range_split z5_m0_18 z5_b38
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1233 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1233 → Z 5 i = true := range_split z5_m4_0 z5_m2_4
private theorem z5 : ∀ i, 0 ≤ i → i < 1233 → Z 5 i = true := z5_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c0 : span (Z 6) 32 0 = true := by decide +kernel
private theorem z6_b0 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := span_ok z6_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c1 : span (Z 6) 32 32 = true := by decide +kernel
private theorem z6_b1 : ∀ i, 32 ≤ i → i < 64 → Z 6 i = true := span_ok z6_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c2 : span (Z 6) 32 64 = true := by decide +kernel
private theorem z6_b2 : ∀ i, 64 ≤ i → i < 96 → Z 6 i = true := span_ok z6_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c3 : span (Z 6) 32 96 = true := by decide +kernel
private theorem z6_b3 : ∀ i, 96 ≤ i → i < 128 → Z 6 i = true := span_ok z6_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c4 : span (Z 6) 32 128 = true := by decide +kernel
private theorem z6_b4 : ∀ i, 128 ≤ i → i < 160 → Z 6 i = true := span_ok z6_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c5 : span (Z 6) 32 160 = true := by decide +kernel
private theorem z6_b5 : ∀ i, 160 ≤ i → i < 192 → Z 6 i = true := span_ok z6_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c6 : span (Z 6) 32 192 = true := by decide +kernel
private theorem z6_b6 : ∀ i, 192 ≤ i → i < 224 → Z 6 i = true := span_ok z6_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c7 : span (Z 6) 32 224 = true := by decide +kernel
private theorem z6_b7 : ∀ i, 224 ≤ i → i < 256 → Z 6 i = true := span_ok z6_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c8 : span (Z 6) 32 256 = true := by decide +kernel
private theorem z6_b8 : ∀ i, 256 ≤ i → i < 288 → Z 6 i = true := span_ok z6_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c9 : span (Z 6) 32 288 = true := by decide +kernel
private theorem z6_b9 : ∀ i, 288 ≤ i → i < 320 → Z 6 i = true := span_ok z6_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c10 : span (Z 6) 32 320 = true := by decide +kernel
private theorem z6_b10 : ∀ i, 320 ≤ i → i < 352 → Z 6 i = true := span_ok z6_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c11 : span (Z 6) 32 352 = true := by decide +kernel
private theorem z6_b11 : ∀ i, 352 ≤ i → i < 384 → Z 6 i = true := span_ok z6_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c12 : span (Z 6) 32 384 = true := by decide +kernel
private theorem z6_b12 : ∀ i, 384 ≤ i → i < 416 → Z 6 i = true := span_ok z6_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c13 : span (Z 6) 32 416 = true := by decide +kernel
private theorem z6_b13 : ∀ i, 416 ≤ i → i < 448 → Z 6 i = true := span_ok z6_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c14 : span (Z 6) 32 448 = true := by decide +kernel
private theorem z6_b14 : ∀ i, 448 ≤ i → i < 480 → Z 6 i = true := span_ok z6_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c15 : span (Z 6) 32 480 = true := by decide +kernel
private theorem z6_b15 : ∀ i, 480 ≤ i → i < 512 → Z 6 i = true := span_ok z6_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c16 : span (Z 6) 32 512 = true := by decide +kernel
private theorem z6_b16 : ∀ i, 512 ≤ i → i < 544 → Z 6 i = true := span_ok z6_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c17 : span (Z 6) 32 544 = true := by decide +kernel
private theorem z6_b17 : ∀ i, 544 ≤ i → i < 576 → Z 6 i = true := span_ok z6_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c18 : span (Z 6) 32 576 = true := by decide +kernel
private theorem z6_b18 : ∀ i, 576 ≤ i → i < 608 → Z 6 i = true := span_ok z6_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c19 : span (Z 6) 32 608 = true := by decide +kernel
private theorem z6_b19 : ∀ i, 608 ≤ i → i < 640 → Z 6 i = true := span_ok z6_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c20 : span (Z 6) 32 640 = true := by decide +kernel
private theorem z6_b20 : ∀ i, 640 ≤ i → i < 672 → Z 6 i = true := span_ok z6_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c21 : span (Z 6) 32 672 = true := by decide +kernel
private theorem z6_b21 : ∀ i, 672 ≤ i → i < 704 → Z 6 i = true := span_ok z6_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c22 : span (Z 6) 32 704 = true := by decide +kernel
private theorem z6_b22 : ∀ i, 704 ≤ i → i < 736 → Z 6 i = true := span_ok z6_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c23 : span (Z 6) 32 736 = true := by decide +kernel
private theorem z6_b23 : ∀ i, 736 ≤ i → i < 768 → Z 6 i = true := span_ok z6_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c24 : span (Z 6) 32 768 = true := by decide +kernel
private theorem z6_b24 : ∀ i, 768 ≤ i → i < 800 → Z 6 i = true := span_ok z6_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c25 : span (Z 6) 32 800 = true := by decide +kernel
private theorem z6_b25 : ∀ i, 800 ≤ i → i < 832 → Z 6 i = true := span_ok z6_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c26 : span (Z 6) 9 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 841 → Z 6 i = true := span_ok z6_c26
private theorem z6_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := range_split z6_b0 z6_b1
private theorem z6_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := range_split z6_b2 z6_b3
private theorem z6_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := range_split z6_b4 z6_b5
private theorem z6_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := range_split z6_b6 z6_b7
private theorem z6_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := range_split z6_b8 z6_b9
private theorem z6_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 6 i = true := range_split z6_b10 z6_b11
private theorem z6_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 6 i = true := range_split z6_b12 z6_b13
private theorem z6_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 6 i = true := range_split z6_b14 z6_b15
private theorem z6_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 6 i = true := range_split z6_b16 z6_b17
private theorem z6_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 6 i = true := range_split z6_b18 z6_b19
private theorem z6_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 6 i = true := range_split z6_b20 z6_b21
private theorem z6_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 6 i = true := range_split z6_b22 z6_b23
private theorem z6_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 6 i = true := range_split z6_b24 z6_b25
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 841 → Z 6 i = true := range_split z6_m0_12 z6_b26
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 841 → Z 6 i = true := range_split z6_m2_2 z6_m1_6
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 841 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 841 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 18 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 50 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 50 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 50 → Z 7 i = true := z7_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 1 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok z8_c0
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := z8_b0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_full

theorem low_full : Lower dom_63 roots_63 goal_63 9 := S_full.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_63 T)
    (hlow : Lower dom_63 roots_63 T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = T &&& dom_63 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_63_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_63.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_63 < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446742978371305472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978371305472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446742978371305472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [8, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (14 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (14 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_108053__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446742978371305472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446742978371305472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_108053__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_108053__k10

theorem PEqualNP.Outside.V_meta_108053__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346715514162699128480301687242752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108053__k10.Seven.upper, PEqualNP.Outside.V_meta_108053__k10.Seven.lower⟩
