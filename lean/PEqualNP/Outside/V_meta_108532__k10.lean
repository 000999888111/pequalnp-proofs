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

namespace PEqualNP.Outside.V_meta_108532__k10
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
def goal_63 : Nat := 0xfffffffcfff08000fffffffcfff08000fffffffcfff08000fffffffcfff08000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 20), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 20), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 32, 33, 33, 33, 33]
def r2sG : List Nat := [34, 35, 20, 36, 21, 37, 22, 38, 15, 23, 39, 24, 40, 25, 41, 26, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 20, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 34, 36, 40, 48, 35, 37, 41, 49]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 1
  | 3 => 38
  | 4 => 332
  | 5 => 1208
  | 6 => 803
  | 7 => 49
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9aaecd3c
  | 3, 0 => 0xf676d1e1f3ab7f41d82cd48bcf6fe5c1cf463759ce91ce79b8b4a6b1b3174dc7a7f5b17f9ea1c58294c9dc4a9487395487608f24856a7715813c9bd37ac8d7dd77e769df71f7a55f6bed105e679867205acf5aa0569762104fe8844634d570e3348b0e1a32c15597301e81952d2759882c13bd1b24eab8df2391d6291df7c0d1125d68a20f8df1b80eae936c0e985b9c03de72c4017d1cfd
  | 4, 0 => 0x2e4964322e34c3e22cb8073b2c4363de2ba17dc72ab1f5c629ae17b2297dd494291c58122869e50a26a674c626596267263e7da3260ac01225231b9225110fff2413eafa237f3bf422ebc41022e18eb521fbfd1d20dc67f21f14c67b1db9a1351cf129281c938d911bc3cc5b1b6edf471926fdae190a317a18d872391876fef2185bdf58183952b9175563a2161a395915c3b65d154006371523be9d140db90212b6d5f211b058da10d3b1df0fb795310f8fc4b50d9cb54c0d4ccc170bbcbba10b77bd350b5492b10b103a6309c7987907ca0cae073e52a106049e9a051d7467048e1fd002a8ded90257dec101b867940187d4b100ecf77b00da57b70059c4fc
  | 4, 1 => 0x6531eb0f63b2d05063a0d86961d76a685f72cc6e5f54a8f75ea221495e1e7fa45c217f3e5a6a6e3759916b34598019a6596204c75927943b581441c757f66a2e57da119057d6ff2f57b6b4f457976e9a5789e5d956217bb755fd3b79557ea7f353c04bd9532ed7d350c16c734e7690984d9add3c4d260d7b4cc139bf4cb811154c0a7d2549467a3e49323767487aac5b4770f2ed46d73ee74563cc51453d3e124522514a451c7b34436abe204288454140b955f540acdd033f7dd1b93b609a7f3b5f0c913a2707193a1f8ed338dd87e8387e2cdb3507daa534e1035c34203197341662963365aa763328e00c33234fe932eebf6c32319d22313921e12f52e766
  | 4, 2 => 0x94849e109471d3c991a7e3b4918d6bff8de3a0ef8d2dd9138c4747448c3d17618c3a2ae08bcc6c4d8bae16cf89549f33893e655c8933dc558880e3f888198dde87dcc04687d90bee871ca52d8719c46d869a8cae852e607e846b6490843eaef5828600cd819d35ba8127032880b2bd8480a7cfcf7ead8e2f7e2af9ec7cac68067c7b6bcc7bda0d087b12d9bd79678a2679125e5578bbb23377fe660177abfcaf77231dba76d939307652dfce7647eb0b757b30fc7508a8327448a6207445150873bed048735d018371440fec70101ca8700d18096fac8aa66ed501316e7598926b56f85e6a96724e6a42492c69f2b7b8699d29ce67aa45956557d71f654c635d
  | 4, 3 => 0xc0584e7abf98a2e1bf8162d3bf7a89bebf7a3732be72e73fbdf3d400bb946db7bb422433ba376d64b9154098b8fc4184b882969eb86e8c44b7e79252b7d063b9b766f0a8b6fca651b2f1ac83b245b703b24132bbb23f89f4b13d96a6b0b13c70b0a6e20eb075f029aff29e9aae429ad5ae15097dac1a0a43ab4943f9a9f22172a9646c5aa8f8b53da8b702b8a76999e7a6fef494a64d0c0fa5ddd781a5b90b97a579d938a51b2d8ba4c5f1d2a4158995a412ef29a2ed2df7a257c512a1b7a32f9f50d3879f134f2a9e1a87e49d9d26009d8ae1fe9ccb74169bb016e99b4026629a28a014991c4b7c98d3f2b0982ca8c596f8a62896ccb3d59693872195081549
  | 4, 4 => 0xf339eae8f2ece5d2f1d452c3f17754c6f170d42cf1377f62f0378eceef8f4dccee1445ccebeb8a70e8d652aae7bf37cae7048f18e6a20b6fe55a46cee4533de5e2f47419e2f4638be22d50ace1fd4f8ae1f291ffe107f617e0d34db3e038f13ae01c070edf3f6861ddfc34a1dde1df93dd3ba2b1dd32b55cdbe2d16edaad167ada384dfcda177a17d66d70dad5c693c4d4a28179d2573a2cd244a606d23ea80cd1a890e2d0aef745cfa4b3a3cea2b391ce9bf037cdb4fa8eccda2aa9cbef476ccba37817ca405cb6c8e62669c891423fc7ce1594c623fd4cc45106bcc3f828f4c3e58e73c35075e9c3207a22c2f7179ec1c6d95ec18e3a9cc0d392ccc0a8a904
  | 4, 5 => 0xff80c455ff4eaf95fe5b6a89fe0c006bfbfef373fbb0d52efba1d5d6f95ef559f82bbc1af777320ef44b2f2bf41edacd
  | 5, 0 => 0xae3bb720aa819660a857b820a5e22ef0a52c0180a1d7b5709fda67e09e33d1b0980b12c095cae8a094735c209447f5109308a85090a269d08d010fd0892d6c1088fc13e084de90c07ad4529076544d3074d1caf073c680f0731718306fc084b06ecf68806aedebb06ac1f1606aa83e806aa428206a973f7053de0eb04c24e3a045dd3cc045a31c50413870c04031eb703f7a40b03c8465603b9e4ca03b633bb03521989033d4fa7032bb4cc031cc44e031cb99702f084a502ee6f8502de112f029909dc02931e60028e06ff0276de4e02620266025e508401bb348101b0da2c014008050135d8f101339fc1011524d3009da5a0006e7ed50059c4fc001d606f
  | 5, 1 => 0x172e1afc172c9edc171481a41705032816c82cb91692fa0816827204163e4287161a395915f978b815c7d8c515c3b65d156585c315522d0015231f5a14dca63e147ca217144353ac14390a69141710ed1406885c137f947413531bc4133622cf12e4520812d776c1128f11a5128d22c3125b452f12572066123d766411a4ed3e118661c7117c6c9f117702d2116d30441152866210e4d0ef10db8f9d10b44504107ccc2b1045747f103642c110306e620f4cb4460f3fe0cc0f3e842d0f25e6780eff6bfe0ec96f1a0e7c49d50e7a64700e62efad0e2757550dd09ea60d5989820ce0e7820c4e1af20c3031440bcb2eff0bbcbba10bb5193e0b72b0840b3b3c1d
  | 5, 2 => 0x241148c5239759de23910424232a4e3122ff1e5d22c9969a22a836c3227d76022253b8b02251ff68224712a0222d90072225c94e2219ec76220256a921f09a2a21d9f9f721ad4121215bed4a2117784220ee334f208757682079e931205c072a2012dee12001fb171ffca32d1f64287e1f4400ec1f12e1dd1f01a0ae1f0113411e3f4d4a1e2b10ba1e080dae1df4908f1de9dcf51ddb27851d9b67cf1d6f3fd21cf129281ce209c91c6d42381c4fd5821c37c9811b5afd381b24770d1af6a3d61a3bbaf119c2bfe6195d11de195bbb35195ba19d1943efde1939724f19348110192481a617f2a71617d8dfc617ccae0f17b577ad178dd166177c84401768039c
  | 5, 3 => 0x30cf848730cbe07c30a56afb3058c0653019c3242fdaeecf2fbb95322f927d0e2f5a073d2f57192e2f085c782e672da42e61a2d32e4278472e34c3e22df5eb342dd3b0c72dc80cf12da6a7942d7c113b2c6ac61b2c5227c92c07d9562be1a00b2bc607db2b0586a02ae09e972abb43152a5e4fbe2a4856292a43abb729faa0ef29bfe8eb29ae17b22988b0dc297dd494295e1a1f2938c7a728c9695b288b57c52858e29d27651b752761067a2747c8d4274262f9273d8d5f272ef7cd271c0af926c305962673b7a3262f3b9c262c23dc2583c12225826ef3254d644325449d5a250324b1247d35e92468e730244ca1a42449ded22436caa3242390d32418bf8f
  | 5, 4 => 0x3e13f52c3dbba3253d4ef00e3d192f863cdc011d3cc863823c9ad8ec3c73a5c93c631bf23b9222443b819cd73b4da7f03b4051343b3b6e603b1828e53ae911df3ae7d0a73ad0183e3a7849183a7091043a3ec4f93a3e870d3a1f8ed3399be097397c2e2339761b0f3974e3e639631514395820513882791f3818dd7837afc7eb37866f113758db663751054e36a75b373697cfcc367ff6ad3649c63935a90238359e0514355c5a4935073c9e349cce1f34686829344a0420343038db33bb8756339ae0f8338eee31336a647633292e073328e00c331d4d4f328f0b8531fe0d0531f109a731d106d031a5858a316ac36031445117312fa3cc311e23e7310c9c8b
  | 5, 5 => 0x4d9add3c4d4d36414d2cfd6a4d093abf4c5f60794c4ec5324bfb8f864b6a24814ae1a1674a56babe4a3a347d4a1b7fc549c2f1f649aa6efd497971f74948367349467a3e48ee625548cbcb9048554a58480c700f48055a2148052aaa47d145eb47abf32c476781d1476695b34745c130472d29ea47187f0446c276fb469df1564677a632466710ac465c2a00463ff85245ecefed45963613455891e0455665ca453d3e12452dd6fb4509764244f15a0144d3bb3143e6d95143b5700a434afcaa42e77b4a42decf6042cfde7242a671fb4206553241d14132417e354b4158260c414f5b9b40ec389d403acdaa40174a3b3f349da03eb96c723e92487b3e5889e9
  | 5, 6 => 0x5a7fbe6f59ddaddf59d783b55948ee2a592e0344591381dd581edb6c580ac76058040cce5782090f56fd481656d28a065694a492564bdec555fa001055b5fbe6557ba26154da633554d6aa0e54a151715485cacc547b5207545d2aa35451683c53da7399539b2a71535b9afd531b61cf52e32a1152d83cd9529b351c5295d8ff5246e07f52384ea75205b3f851c85018518bc3c5515e6cf950f3d63550f19bae50d0fdf250835a55505e8cc2502fe9644ffd24aa4fd23c924fd130144fbb12c84fb1818e4f6cd6a04f5a5bb44f577c8a4f4d8fa84f4d4ca74ed554144ea3d3374e800dbd4e42eec64e217a164e11a42f4e0a5d094def34be4ddd40bb4dce0425
  | 5, 7 => 0x67804c4c67712ced6710b3c06704624e6704377b67025b0466dbc04c6681e4f866487e40662d86e865ab0aa86592fe75654c635d65342028652973c364fd0c9464e441686486675a64678459645746f1645365ba6403955063e38bad63767e4c6361f676634c7e7d6344cb66633ddf8a62d0424562c193036269df11626026a8624a6bf46216db6261cb900d6176eefd60984bd1604e749d60008e555fe2bf8a5fbd69ea5f642c385f634dc05f5e53d75f5e014b5f5887305f23304a5e3d56ae5e047cd25df553fc5dc0b3195d3f7c1f5c8091a95c76ac535c5f6f745c387eb15c1c1f025bef5c035b8cab0a5b43d9fb5b419de15b0f21b05afda4c15a82c920
  | 5, 8 => 0x74b59e4e740cf7b87403392b73c1b73e73abece1737be1037362fa85734368da732aadbb72bc693c72b54774727e8ec57270a65071f8f1c771b691eb71571922712cef8170e8ab1970caec667094df4c70778bd6704b95256ffbabf06ff3c3bc6f96436a6f7dafcd6f6bc4636f0136706ebf68866eba0fb56eab5bb86ea524106e9c42ba6e67fb316e1a0e3b6e0726606ddd1ae26dc5ca206dbd6eae6db828076d3af7706cfcb53e6c73f9c46c2d9e096be496706bdd55766b8e682c6b56f85e6afd88186ae6f6f26a42492c6a128b5e69f51ea8692d3cc668d60ea468c940dd68bc4c5e68b18ed3684f9975683820446814245667e10417679aee0e67961ed3
  | 5, 9 => 0x87085e3a86eee22e864adbad8649fc988601ea8a85a6dfa2859f625c85972e5d859703a08587a68e85266f5f847c73408474fd3c83c2499d833ccb0882f9f87c81f8d22381e036f781831c858127032880fb55b98011cfdf7f8677f87f432cc57e7129a27e5c28fa7e2239197e1ecdbb7dfe098b7dce46727dc90b447d2293997cd2d2eb7c948efd7c45b7617c0c76ca7bb4f0b37b8c3a637b78f9ed7ae098ff78ca4b8378c8c11178a175207875334a7848c61c7801950377da8b8a76a85afa769216397658c02e7652266776023d3275f1962675db4fb375d10a4a75caa7f275c9bd8f757b30fc75612056750ac3d8750a9f4874fb71a574f2347474c1541f
  | 5, 10 => 0x946d8184945f04c8944edcc0944b109594281a86940a0bbf93bf2c8b939239139387f313936766e193248d5592f8097f92c49f5a921f6130921916fa920375c991ff930791d02bb991c0d038919d30bc919597429193c3f390f4a3c290f045d0903bb47e900f5cd28fc3eaba8f7401858f65cc748f4ff6308f4951688ee7445a8e03bf888df0019d8d9c7ce88d87724e8d827fa68d7d9de38d5612568c88fafd8c6cdaab8bcca44d8a6e00db8a579df089ec9e8789eadcd289e2b3178991d90d8965880f8955cc278921a23c88dd0acf88ca71bb88a54dd5888d19cd884e998f882bd40887fc13f087b2772887a82b518799548b87613c028759805b87516d7e
  | 5, 11 => 0xa2b20ddea2845312a2822732a258083ca194c80ba1914f45a188d53da0fc95f1a07a0ca7a0570c049fd456449fab89fc9f900f289f5d440c9f59e4c69f15bd259ef98cf49eccec0a9ec531a99eb5cfe19e7a808a9dcfbc789dbd4bc09d6fc8f59d1618869d07c8ca9ca689659c79d4429c79a0d59c64f7779bc9b75b9b947de49b6a65ea9b5df7729b5960639b0c8a479aafbc649a9a17399a61b0119a6137be9a5e15a89a28a0149a11fa2699b5081e9970388c996f2f4d9941429c990f3f6698594b84982a006097eb23e597bcbf8d974fb823973574c8969ade5895f373c695f2c4f69591788295687061952d84f89526b55494eb0a56949abb76949861fc
  | 5, 12 => 0xb00776ebaff18c23afda4155af51d5a9aebf4213ae6fdcb6ae40e6dbae0c7fc9ade5756fade3b66aadca1f7cad0896e6ace594a6acd92b34acb12fb9ac3dd80eac37cd3bac05f031aba6a522aba085baab6ed3deab455871ab3a9b2aab31f666ab0ef50faab6fb82aa994619aa6fb7cdaa2b4798a9c271cda9b615bea9a1f8a8a9850113a8f4fd7da8bef6f2a7e6d61da7e51e89a7d8973ba7af5e17a76625afa7402b2ea719dc19a6d91a4fa6cf7934a6a7236aa691ab5ca68b4f13a619ddb3a5e868b3a5e78c65a5d39200a5ba0b93a5894032a57bc4e7a46cdf88a41c0271a3fa20aba3c03731a3aa75caa35b450ca34c049aa3039d60a2ed2df7a2e3b6c8
  | 5, 13 => 0xbe70358cbe4b9b63bde87088bd2ab76ebd1e8435bcf785dabcdb4307bcbad3a3bca2df68bc82cd3abc44f9dbbc0d4457bbdb6806bbda1b9ebb64dd77baf6df54baed8d9bbae1668cbaca3eaabab9d668ba69ed33ba5e10acba5b6c0cba07fc03b9e5d7d3b9cb3344b99766f6b98710abb9829e9cb8d98466b8b723fbb8749894b7b29f24b755253db72f1013b72509bbb6b0e4e1b6149ba4b5f92f41b5dd696ab5a988f9b5777071b4ff49ecb4f3c0b6b4b5fce6b4810972b45f945eb45b73bdb443ccb6b4272e1eb3d2d00eb338479bb321bfb6b2f9fbd7b2d771ebb2ac420db2727b01b23e9c82b22aedb1b184f7d2b158d1f0b0ae4428b0954e0ab043c4f8
  | 5, 14 => 0xcd380d04ccefe047ccd7cdbfccd6cac3cc9b7c2ecc679555cc3a7a0ecc22c925cbd6fda2cb6cee0fcb386321caa05824ca97bbfdc9d5182dc90bced1c8e55ee7c8d6c0e0c8d3dbd6c8aeb713c857506ec80121c9c7f0881dc7d0b35ac7af48afc7af3e81c7a76919c7838ac0c74b3492c7261422c71c2625c6e0ea3bc6c5dee2c68af379c6469d53c5cbebe2c59c8622c5938cacc56ca22bc51487c6c4e4b0cdc49133a3c462f2bcc4573584c4300942c3fc7435c3d57869c396df4cc2cf8e29c2977d9ac290f99bc183ea12c14a5b8ec1212a29c107291bc0fb0f87c0d9fedcc0a48c8bc07d2ccfc018e7bdc003e921bf2582a5bf17dff2bee49a65be934fb4
  | 5, 15 => 0xda696530da499a3bda45ffc3d9fc28ebd9c87b51d9984439d994495bd92de8d4d9026b77d8e398f2d8af0c8ed8997d34d833f3e3d7cf16e2d7b0afd5d794942dd7806947d732f190d6f41cafd68801e5d66fbae1d62dfe99d604e0bdd5c70b38d5620d4dd5218509d49a26f2d48eede0d3bfc934d3b30d2cd3988779d36e230ad3011eefd2ed4bbbd2ce36d3d2a19f05d28779c3d2633c4fd2534c70d21c960ad16d98b7d15bca1bd1370472d1348cf6d12e9638d1132a8ad0fec72ed04f4769d01f10c1cfeff665cfc5b973cfc0d079cf85801dcf3c2a5fce9abd74ce64c7f7ce2d2e4bce1e4839cdf9890ecdeec567cdd158b1cdc5c0efcd6f5d7ccd4d26ed
  | 5, 16 => 0xe6e6fc24e6dc491ce6ae5d5de6a3e1f4e66b32cee5c9c5e3e5c296c6e5a50fd1e59f57d4e52e107de5006501e4f4c95ee4c5bc9de480fe41e460bd64e45b3296e4098050e2cd9d63e29091b2e25fbd7fe24d63abe235a5a9e224fbc1e210d099e2044deee1f565bfe1e39489e1cd63ace1c0bc63e16d968be16589fde12d3c39e12b4448e0c9d67be0c609b9e0a51358e077b685e0580566e0506808e04e7595e0055f76e0015e6edfb2d70adf634ee1df31e557dec2fc49de9284cbde8dd9a3de32a814de09b63addfc34a1ddecb329ddbe194ddd7a362cdca30d03dc94a494dc9298eddc509933dc3732f4dc078996db8b834bdb40e3c5db0ba4e8da85435a
  | 5, 17 => 0xf5737650f562720cf55a79e4f50128d5f4abc912f4289207f427506cf3c3eaaef38dfe05f38cd58bf378db26f327fdeef32330cff309a03df305966ef2ef1263f2ecd598f2ba8bbaf1c8d2f0f19d343af1365513f126c3acf0fdf4d9f0defd91f0c74ca8f0b28e2af037184ef01e1440f0026914efeca372efde14fdef990b2bef6dd6b2ef265ff7ee484ac1ecff2dececf0a546ecda33f6ecbb064bec993de7ec696376ec5fbc33ec40473cec1fc9b0ebf69771ebedbbdfebbdf64feb735b7feb60b92eeb2b5246eb15121beb0ed36beaead4afea0a409de9fd8954e9fbbe01e9eff5dce9d57298e8ee5800e867989ce8423647e788c630e77744a5e754bd06
  | 5, 18 => 0xffe65423ff995fd2ff7c3e98ff63f199ff5c2858ff48be38fee8feb7fe3526a8fe182bdcfe08e54afdfb2e21fdfabbebfdf889b6fdd331f3fdd2ea63fcd77fedfccb5bb4fcb17198fc9d3e49fc24eccafc0b8b9efbb0d52efb8c5fccfb88ff90fb7ffb8ffb7326b3fb3bb51ffb1e27edfb0411dcfab00132faaa67a9fa6726e9fa4e3850fa0ed644f98ed192f964ae18f945cee0f90b500df8ea9930f8c7445ff8b6e0daf8abbd26f87bb36af85c44a8f7fb6bf1f777320ef7306ae8f73066ddf72fdda0f71b9671f68d60bbf6561caff633852ff61a6ac5f609a54af60545d0
  | 6, 0 => 0x13bcccb013b45aae137a88fd13659f5c1318f67212718a3412518a1a123d766411f189ee11ce637311bc967a1162bb26110e5d16108d6dfb107e9cd91073d4a310645627105b00a60f1d4f220f13f97e0ee46b7e0e9dd9ce0e239eb20cfc97570cb26ec30c9536490c6db15d0c1f0e000bbdcae60b8506bb0b657f9e0ac395b80a4423ee09559fcd0916179c08a9cc26089f33cb084bb7c307ca88f707978f740758a4b0071954df06fc084b06ac1f16068b880005fd5b9805c16e28053de0eb0516515404971f27041fd705040f9ee503ce0a4503b9e4ca03b6595c02de112f0143c50100d2cec200bf5a2e00ab1040009da5a00096d21400472e2600276699
  | 6, 1 => 0x2844556e280f9e2127f476ae27bc766a27a2dd1227935e962783a867271c0af925449d5a24de89592458c755243361de2427675d241d4e53241148c523e17732233e2fb222e70b5822847708224712a0216e0155216351582151742e20c46e7420bdcc172061d50f2050636b20426ff6203d2ca42012dee11fe5ed231fd30aa21fce3c3a1fcdac661face0891f6655fc1e3f4d4a1e268b4a1dc4750a1d96888e1d919b581d2c03951c6d42381c4fd5821babc2941b27ec1c1abf489a1ab8ea191a8c5d501a3bbaf11a0e430b1a0381c219a03eb4188fb270184b8856184038d516be2ba416a993be163e428714d5f4d614ba503714b33fef1426c87513d2224a
  | 6, 2 => 0x3a2c9a1338ed936338d81a4f3882791f3800e7bd37f376e3378b21f73751054e3728610b3726a6e33702131136a43682369da7503686c9cc354283933499b06f34225f2a340c034a33cfe40333c9d70033ab47e93380075e337bd49d33645858331a168c32f0feb832dbd398328c7aad3237c454320176c331d4a156317830773155c7bc30da0ebd30cbe07c3058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72d15b2c82c7a8afd2be958a62b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2ae931522ada44522aac4f872a9081922a7002102a0b016e29a703d0299997342962d87d293ab39028f9ea3a28b66c2d
  | 6, 3 => 0x4c2c42b44c06b8254b4314be4afeec724a3abaf449f6935349f314bd49aa6efd49a63be64926913c490ff18948f3301948a738e64887870648509f2348476cbe4844a42a47cd49bb478290824769b0084745c13047262b3a470a126f46e268c9468a39f045ecefed455ae285453133a9452209ab4509764244f565784421c37643839dd5437ad2c443511705434afcaa431ed64b4318d0d442e77b4a42d74538425fb333425f623e416bc30e40cf7f423fe5749c3fcbe0843faa0f863f904bf93f3fdaf63f1cb4233f08f0b43eb2b85e3e3740d13e1787fc3e0563833dc3e2e03c87552c3bca0a203bb48dc83b4b41b53ae7d0a73aca590b3a90ed8d3a46a2a2
  | 6, 4 => 0x5fa7d13f5f8f9c1d5f634dc05ea5d7675e98b8775e75f30c5e3d3ec55e32b7215e23e5ff5e099f4d5d1606c25cf912485cf762715c9d32895c909a9e5c89eaf45c5e339a5c49674a5c387eb15bdd6f095b419de15acdc93c5aa9db335aa1e07d5a9fccc95a57b7e95a2630c3592ec8b758f343c758c48c98589acb7d584e7c46570f4bc156b6aa0b56a42bcf565c8c9456447cf15637f07a55b5fbe65597d1b0551cf06a55152d4e54ebfe0954d31b005404d90853d9c15753cb1d3b530589cf52d4c1bf528ae3b35283cb5c51940cc750c8629350b4682e50835a55507949fc5040efe94f161cee4eaf84f14e81372a4def34be4dbd02604d94237d4d10a3b1
  | 6, 5 => 0x7778a69a7733446677161f9976d6d9ae765bb55375a50a60758f9198754f335c75033b5d74f2347473cc3af8734110bf720dae277202970771c040997147ddb070caec666fbc80dc6efccbdb6ebf68866e86f1a16e69b79a6e67fb316e1475e36d2c97716c72d7106c1b06786bfca8066bdd55766bd916aa6a7a24be69f5792069f51ea869312ed56838204467e78b16672bcafc6710b3c066dbc04c66c32836668268046681e4f86645b3a5662d86e866077b556592fe7565440bea648dba396424cfef6403955063f86b9f63ce05fd61ae995461959945617cb57a613ba4616104fc9760f571d2608d6d446059882c6058469f605073745fe2bf8a5fd34177
  | 6, 6 => 0x8bbdd7668bbcd1228b5ee6068b5e8acf8af4ea4189b7e9ab899b077d896d46be88ca71bb88a54dd587d0b47b879233e58786864c8783e3318756ee26871a62ca868fea9e8654e0008583242f8533794e851cbea084b43a9184a986b684941f588402cd1183cd53da83673d73831d3b79831a15d582859975823479d081e3a36a81e036f781752d298115ff0680b8d942804e352d800c08e37fe38c177fba74437f29db1a7f1d799d7ed86a567df19bd27d9c6bf17d483bb77c70acdb7c4e6ee57c12c6ab7c088cdf7bbcc2a87b3afd9f7b301d977aee79cd7ae1cc027a3e34e0793b922178ed8fab78e5caf778d5a2f5788a0f2b78247a4177f551e777c869c3
  | 6, 7 => 0x9fa82ea49f59e4c69f58456f9f4d40e79f47bbb29f15bd259e7a808a9e0dbd169dcdfd5f9d6fc8f59cc9eb919cb62c479be0d8e19b13b0519afc5c499ab8b7ce9ab057009a8677eb9a8478e99a28a01499cf20bc99a208f7997cdd4f9955506a9949cbf999330d2b992c389698c0fff49831b2f1980c8a4997f66f0a978f8c23977d3d9c96f293b496d76d9f96a2744c95fd8101957a513295267c5e94f982ed94f7acee94f0857b94eb0a5694c9b8e9945f04c894281a8693dd017f93d864889387f31393248d559306df0193002bab91a67efe917853b29167163a91201bea901a8c909014d366900c538b8f65cc748d5e72bd8cd412cf8c2ce74c8c2983ba
  | 6, 8 => 0xb8660fa5b7f033fdb7604e59b756617ab74b3e38b74203acb6d677fbb676c421b645ef01b6149ba4b5777071b4f3c0b6b4b100a1b4368c92b3f83c3eb2d0f0e0b17e4e9cb0c1e12ab07b80feb01eb719b01037e0afa94676ae9abaf8ae5d2921adeb8e97ade3b66aadbee75dad8192d2ad78ba00ad4d1a65abf8c158abd1ce00abadfb45aba085baaaca9169aab824efaab6fb82aa62649baa427bafa98c50e3a9578f43a9399454a9050f13a659fc6ba5e78c65a5d39200a547fd17a49b422ba3c0adf6a33d1ad6a33b3f73a326021fa2daddbea291472fa28dee75a264a4c8a2421a9da228bd1ea223f2b0a1537116a0ce4e93a0ca0feca05598a7a0451f0a
  | 6, 9 => 0xce5e7691ce22c4f4cdf37e53cd974070cd5739facd44cd80cc576b08cc42b533cbf350a5cbc63ce5caf3b50fcaae8294ca33a57dc927175ac9202378c74e1866c73f404fc730abb0c71353fdc6d6c48fc54f379bc5475b0fc4edefccc4cc410ec44b3c18c4421c25c4222444c39557abc34a5386c300d66fc216fef1c200fca8c1e72d5ec1d46443c11f18b5c0913df2c0703ce0c0689cc3c021465fc003e921bf569422bdc03678bdb3e450bd27e8bbbd1e4c92bd158983bc97c672bc770586bc5d01e8bc2d8309bc1b571dbb8024b6bb64dd77bb1d02e4baed8d9bba4012e6ba07fc03b9cdc7a0b990d910b9586fefb917a88ab8bf053ab8b91c13b8b0067b
  | 6, 10 => 0xe26f020fe235a5a9e1933521e12d3c39e1077c27e09dfbcce04f2be7e0015e6edf1e7feedeee27ecdeba314fde5fb41fde00f521dde2ecacddba8595ddb835e9ddb3e078dd64d1eddd53a166dcaa4c93dca30d03dc743a4adc657821dc3bf838dc2d1153dbfb497ddbacb6aadb8b834bdb7409d2db44c7a0db399693db0cbae0dafbf2fedab80af6d9984439d9042f2cd8e0665fd8d80e0bd8b486f5d8af0c8ed89a3367d62ae13dd541c232d5067746d4d32304d4a036c4d4823c91d3e3d855d3c8b82fd2d8c274d2cbfd42d2af5e8dd29ce071d1fce127d1729d00d16d98b7d14559c6d04f4769d04b8feecfab6502cf764727cf3c2a5fcf14380ccefdef5b
  | 6, 11 => 0xf529912bf5013eedf50128d5f4e98e04f48b452bf32371f6f2efe03bf2bf0bd8f2a2b254f226975ef2184e9af1c331a0f1a5004df101ad9ef0e60ae7f0cdc61bf03126f1f002dfd9f0026914efa6e514efa45349ef860791ef06b74aee4d150fee2bd2d8edf56e48edc85178ed80b709ed559ca8eced04d8ec993de7ec8750edebf69771ebedbbdfebcf3f33eba48d01eb734685eaf7c09eeaddbe6fe9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee78db220e758e99fe74409ade6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e535fe94e4fb287ce4bbaa12e4716d0fe3b4f0e8e3638e9fe334c597e27d7739
  | 6, 12 => 0xfffb26d5ffe9bb3bffc22430ff63f199fe6ceccffdf88911fdb58106fd66995efcf7cf8afcee17a1fcd77fedfbdf5e92fb643083fb579f69fab50422fa9f5b04fa6726e9fa63ce06fa4b085dfa0265aef9771726f91bc0fbf918b0a2f8d00aecf85d6e15f85c44a8f7d55f41f78bea83f76d0a1af738a0e1f6dedd7af6a2d07af65560c0f62e76c6f5aafe1c
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb02de112f
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000000000000000000000000000000000000000000000000000008888888800000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000aaaa
  | 0, 1 => 0xffffffff00000000000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aa00aa00
  | 0, 2 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a0a00000a0a000000000000000000000000000000000000000000000000000008888000088880000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff
  | 0, 3 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000088880000000000000000000000000000000000000000000000000000aaaaaaaaaaaa
  | 0, 4 => 0xaa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff00000000
  | 0, 5 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000f000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa
  | 0, 6 => 0x30303030303030300000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff0000
  | 0, 7 => 0xf000f000f000f000000000000000000000000000000000000000000000000000c0ccccc0c0ccccc0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000505050505050505
  | 0, 8 => 0xf0fffff000000000000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0000ffff00000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f00ff000f00ff000000000000000000000000000000000000000000000000000f000f00ff00ff00
  | 0, 9 => 0x30303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa000000000000000000000000000000000000000000000000222222222222222200000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff
  | 0, 10 => 0x33333333ffffffff00000000000000000000000000000000000000000000000033333333777777770000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000ffff0000000000000000000000000000000000000000000000000000333300003333000000000000000000000000000000000000000000000000000033003300ff00ff000000000000000000000000000000000000000000000000003300330033003300
  | 0, 11 => 0x5555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004444cccc4444cccc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff
  | 0, 12 => 0x800080008000800000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff00000000000000000000000000000000000000000000000055555555555555550000000000000000000000000000000000000000000000005555555500000000
  | 0, 13 => 0x8888880088888800000000000000000000000000000000000000000000000000888880808888808000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008880888088808880000000000000000000000000000000000000000000000000880088008800880000000000000000000000000000000000000000000000000080f080f080f080f000000000000000000000000000000000000000000000000080cc80cc80cc80cc0000000000000000000000000000000000000000000000008080808080808080
  | 0, 14 => 0x8888aaaa8888aaaa00000000000000000000000000000000000000000000000088888c8c88888c8c000000000000000000000000000000000000000000000000888888cc888888cc00000000000000000000000000000000000000000000000088888888aaaaaaaa0000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000888888888800880000000000000000000000000000000000000000000000000088888888808080800000000000000000000000000000000000000000000000008888888800000000
  | 0, 15 => 0x8a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088ff88ff88ff88ff00000000000000000000000000000000000000000000000088cc88cc88cc88cc00000000000000000000000000000000000000000000000088cc88cc8888888800000000000000000000000000000000000000000000000088aa88aa88aa88aa000000000000000000000000000000000000000000000000888c888c888c888c0000000000000000000000000000000000000000000000008888cccc8888cccc0000000000000000000000000000000000000000000000008888cccc88888888
  | 1, 0 => 0xa080a080a080a080000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008f8f8f8f8f8f8f8f0000000000000000000000000000000000000000000000008f008f008f008f000000000000000000000000000000000000000000000000008ccc8ccc8ccc8ccc0000000000000000000000000000000000000000000000008c8c8c8c8c8c8c8c0000000000000000000000000000000000000000000000008c8c8c8c888888880000000000000000000000000000000000000000000000008c0c8c0c8c0c8c0c
  | 1, 1 => 0xa0a0a0a0aaaaaaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a0a000a000000000000000000000000000000000000000000000000000a0a0a0a080808080000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a0a000a0a0a000000000000000000000000000000000000000000000000000a0a08080a0a08080000000000000000000000000000000000000000000000000a0a00000a0a00000
  | 1, 2 => 0xa8a0a8a0a8a0a8a0000000000000000000000000000000000000000000000000a888a888a888a888000000000000000000000000000000000000000000000000a800a800a800a800000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000a0ffa0ffa0ffa0ff000000000000000000000000000000000000000000000000a0f0a0f0a0f0a0f0000000000000000000000000000000000000000000000000a0aaa0aaa0aaa0aa000000000000000000000000000000000000000000000000a0a0aaaaa0a0aaaa
  | 1, 3 => 0xaa00a000aa00a000000000000000000000000000000000000000000000000000aa008800aa008800000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a0000000000000000000000000000000000000000000000000a8a8a8a888888888000000000000000000000000000000000000000000000000a8a8a0a0a8a8a0a0000000000000000000000000000000000000000000000000a8a88888a8a88888
  | 1, 4 => 0xaa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00a000a000000000000000000000000000000000000000000000000000aa00aa0088008800000000000000000000000000000000000000000000000000aa00aa0000000000
  | 1, 5 => 0xaaa0aa00aaa0aa00000000000000000000000000000000000000000000000000aaa0a0a0aaa0a0a0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa88aa88aa00aa00000000000000000000000000000000000000000000000000aa88aa8888888888000000000000000000000000000000000000000000000000aa88aa00aa88aa00000000000000000000000000000000000000000000000000aa888888aa888888000000000000000000000000000000000000000000000000aa80aa80aa80aa80
  | 1, 6 => 0xaaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaa0aaa0aa00aa00000000000000000000000000000000000000000000000000aaa0aaa0a0a0a0a0
  | 1, 7 => 0xaaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa888888888888000000000000000000000000000000000000000000000000aaaa8800aaaa8800
  | 1, 8 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00
  | 1, 9 => 0xaaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaaa000a000
  | 1, 10 => 0xaaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0
  | 1, 11 => 0xaaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000aaafaaafaaafaaaf000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb000000000000000000000000000000000000000000000000aaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff
  | 1, 12 => 0xaf00af00af00af00000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000abababababababab000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaffaaaaaaaa000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aaff88ccaaff88cc000000000000000000000000000000000000000000000000aafaaafaaafaaafa
  | 1, 13 => 0xb0b0b0b0b0b0b0b0000000000000000000000000000000000000000000000000afffafffafffafff000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000afafafafaaaaaaaa000000000000000000000000000000000000000000000000afafaaaaafafaaaa000000000000000000000000000000000000000000000000afaf8c8cafaf8c8c000000000000000000000000000000000000000000000000afaaafaaafaaafaa000000000000000000000000000000000000000000000000af0faf0faf0faf0f
  | 1, 14 => 0xbbbbbbbbaaaaaaaa000000000000000000000000000000000000000000000000bbbbaaaabbbbaaaa000000000000000000000000000000000000000000000000bbaabbaabbaabbaa000000000000000000000000000000000000000000000000bb33bb33bb33bb33000000000000000000000000000000000000000000000000bb00bb00bb00bb00000000000000000000000000000000000000000000000000babababababababa000000000000000000000000000000000000000000000000b3b3b3b3b3b3b3b3000000000000000000000000000000000000000000000000b0f0b0f0b0f0b0f0
  | 1, 15 => 0xc0c0c0c000000000000000000000000000000000000000000000000000000000c0c08080c0c08080000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bfbfbfbfbfbfbfbf000000000000000000000000000000000000000000000000bf00bf00bf00bf00000000000000000000000000000000000000000000000000bbffbbffbbffbbff000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb
  | 2, 0 => 0xc8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c8c8c8c888888888000000000000000000000000000000000000000000000000c8c88888c8c88888000000000000000000000000000000000000000000000000c0f0c0f0c0f0c0f0000000000000000000000000000000000000000000000000c0ccc0ccc0ccc0cc000000000000000000000000000000000000000000000000c0c0ccccc0c0cccc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c080808080
  | 2, 1 => 0xcc888888cc888888000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c000000000000000000000000000000000000000000000000cc00cccccc00cccc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0088008800000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc008800cc008800000000000000000000000000000000000000000000000000cc000000cc000000
  | 2, 2 => 0xcccc8800cccc8800000000000000000000000000000000000000000000000000cccc8080cccc8080000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000088880000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc88cc8888888888
  | 2, 3 => 0xcccccccc00008888000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8c8ccccc8c8c000000000000000000000000000000000000000000000000cccc88cccccc88cc000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc888888888888
  | 2, 4 => 0xcccccccc88888888000000000000000000000000000000000000000000000000cccccccc88888800000000000000000000000000000000000000000000000000cccccccc88888080000000000000000000000000000000000000000000000000cccccccc88808880000000000000000000000000000000000000000000000000cccccccc88008800000000000000000000000000000000000000000000000000cccccccc80808080000000000000000000000000000000000000000000000000cccccccc80008000000000000000000000000000000000000000000000000000cccccccc0000cccc
  | 2, 5 => 0xcccccccccc008800000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ccccccccc8c88888000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c08080000000000000000000000000000000000000000000000000ccccccccc000c000000000000000000000000000000000000000000000000000cccccccc8c8c8c8c000000000000000000000000000000000000000000000000cccccccc88cc88cc
  | 2, 6 => 0xcccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc8800000000000000000000000000000000000000000000000000cccccccccccc8080000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc888888000000000000000000000000000000000000000000000000cccccccccc00cc00
  | 2, 7 => 0xccccccccffffffff000000000000000000000000000000000000000000000000ccccccccffffcccc000000000000000000000000000000000000000000000000ccccccccdddddddd000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0
  | 2, 8 => 0xcfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcfcccccfcfcccc000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000cf00cf00cf00cf00000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccffccccccffcccc000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000ccccffffccccffff
  | 2, 9 => 0xeaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0e0e0a0a0a0a0000000000000000000000000000000000000000000000000e0e0a0a0e0e0a0a0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ddddccccddddcccc000000000000000000000000000000000000000000000000ddccddccddccddcc000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc
  | 2, 10 => 0xee00aa00ee00aa00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000ececececa0a0a0a0000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000ececa0a0ececa0a0000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa
  | 2, 11 => 0xeecceeccaa00aa00000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeccaa00eeccaa00000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee00aa00aa00
  | 2, 12 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeccccaaaa8888000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecceecccccccccc
  | 2, 13 => 0xf000f00000000000000000000000000000000000000000000000000000000000f000a000f000a000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000
  | 2, 14 => 0xf0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f0a0f0a0a0a0a0a0000000000000000000000000000000000000000000000000f0a0a0a0f0a0a0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f000a000a000
  | 2, 15 => 0xf0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0b0b0f0f0b0b0000000000000000000000000000000000000000000000000f0f0a0f0f0f0a0f0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f0a0a0a0a0a0a0000000000000000000000000000000000000000000000000f0f0a000f0f0a000000000000000000000000000000000000000000000000000f0f08080f0f08080
  | 3, 0 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0f0a0f0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f0a000a000000000000000000000000000000000000000000000000000f0f0f0f080808080000000000000000000000000000000000000000000000000f0f0f0f000000000
  | 3, 1 => 0xf0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a000000000000000000000000000000000000000000000000000f0f0f0f0f0f08080
  | 3, 2 => 0xf8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f8f8f8f888888888000000000000000000000000000000000000000000000000f8f88888f8f88888000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f0000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f0000000000000000000000000000000000000000000000000f0fff0fff0fff0ff
  | 3, 3 => 0xfaf0aa00faf0aa00000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000fa00fa00aa00aa00000000000000000000000000000000000000000000000000fa00aa00fa00aa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8
  | 3, 4 => 0xfafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0faf0aa00aa00000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0
  | 3, 5 => 0xfcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0
  | 3, 6 => 0xfcfccccca8a88888000000000000000000000000000000000000000000000000fcfca8a8fcfca8a8000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc
  | 3, 7 => 0xfcfcfcfca8a8a8a8000000000000000000000000000000000000000000000000fcfcfcfc88888888000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfcccccf8f88888000000000000000000000000000000000000000000000000fcfccccccccccccc
  | 3, 8 => 0xfefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefeccccfefecccc000000000000000000000000000000000000000000000000fefeaaaafefeaaaa000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc000000000000000000000000000000000000000000000000fcfcfcfcf8f8f8f8000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc
  | 3, 9 => 0xff00af00ff00af00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff00aa00aa00aa00000000000000000000000000000000000000000000000000ff00a000ff00a000000000000000000000000000000000000000000000000000ff008800ff008800000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe
  | 3, 10 => 0xff00ff00af00af00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff00a000a000000000000000000000000000000000000000000000000000ff00ff0088008800000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00bb00ff00bb00
  | 3, 11 => 0xff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff00a000000000000000000000000000000000000000000000000000ff00ff00ff008800000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00
  | 3, 12 => 0xff55ff55ff55ff55000000000000000000000000000000000000000000000000ff50ff50ff50ff50000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff30ff30ff30ff30000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00
  | 3, 13 => 0xffa0ffa0ff00ff00000000000000000000000000000000000000000000000000ffa0ffa0a0a0a0a0000000000000000000000000000000000000000000000000ffa0ff00ffa0ff00000000000000000000000000000000000000000000000000ffa0a0a0ffa0a0a0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff88ff88ff00ff00000000000000000000000000000000000000000000000000ff88ff8888888888000000000000000000000000000000000000000000000000ff888888ff888888
  | 3, 14 => 0xffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 3, 15 => 0xffccaa88ffccaa88000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaff00ff00
  | 4, 0 => 0xffccffcc88888888000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffccccccff888888000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffccccccaa888888
  | 4, 1 => 0xffeeccccffeecccc000000000000000000000000000000000000000000000000ffeeaaaaffeeaaaa000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000ffccffccff88ff88000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffccaa88aa88
  | 4, 2 => 0xfff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff0aaa0fff0aaa0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeaaaaaaaa
  | 4, 3 => 0xfffaaaaafffaaaaa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0ff00000000000000000000000000000000000000000000000000fff0fff0fff0f0f0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0aaa0aaa0000000000000000000000000000000000000000000000000fff0fff000000000
  | 4, 4 => 0xffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcff00ff00000000000000000000000000000000000000000000000000fffcfffcf0f0f0f0000000000000000000000000000000000000000000000000fffcfffccccccccc000000000000000000000000000000000000000000000000fffcccccfffccccc000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fffafffaaaaaaaaa
  | 4, 5 => 0xffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffffaaaa000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000
  | 4, 6 => 0xffff888888888888000000000000000000000000000000000000000000000000ffff8800ffff8800000000000000000000000000000000000000000000000000ffff8080ffff8080000000000000000000000000000000000000000000000000ffff8000ffff8000000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff
  | 4, 7 => 0xffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffffa0a0ffff0000000000000000000000000000000000000000000000000000ffffa0a0a0a0a0a0000000000000000000000000000000000000000000000000ffffa000ffffa000000000000000000000000000000000000000000000000000ffff8c8cffff8c8c000000000000000000000000000000000000000000000000ffff88ccffff88cc000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff8888ffff0000
  | 4, 8 => 0xffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaaa0ffffaaa0000000000000000000000000000000000000000000000000ffffaa88ffffaa88000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffaa00aa00aa00000000000000000000000000000000000000000000000000ffffa8a8ffffa8a8
  | 4, 9 => 0xffffaaaaffff8888000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaffaaaaaa000000000000000000000000000000000000000000000000ffffaaaaff00aa00000000000000000000000000000000000000000000000000ffffaaaafafaaaaa000000000000000000000000000000000000000000000000ffffaaaaf0f0a0a0000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaacccc8888
  | 4, 10 => 0xffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffbbbbffffbbbb000000000000000000000000000000000000000000000000ffffafafffffafaf000000000000000000000000000000000000000000000000ffffaaffffffaaff000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffffaa00000000000000000000000000000000000000000000000000ffffaaaaffffa0a0
  | 4, 11 => 0xffffcccccccccccc000000000000000000000000000000000000000000000000ffffccccaaaa8888000000000000000000000000000000000000000000000000ffffccccaa008800000000000000000000000000000000000000000000000000ffffcccca0a08080000000000000000000000000000000000000000000000000ffffcccc88888888000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000
  | 4, 12 => 0xffffccccffff8080000000000000000000000000000000000000000000000000ffffccccffff8000000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffccccffcccccc000000000000000000000000000000000000000000000000ffffccccff00cc00000000000000000000000000000000000000000000000000ffffccccfcfccccc000000000000000000000000000000000000000000000000ffffccccf0f0c0c0000000000000000000000000000000000000000000000000ffffcccceeeecccc
  | 4, 13 => 0xffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffffaaaa000000000000000000000000000000000000000000000000ffffeeeeaaaaaaaa000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffffcc00000000000000000000000000000000000000000000000000ffffccccffffc0c0000000000000000000000000000000000000000000000000ffffccccffff8888000000000000000000000000000000000000000000000000ffffccccffff8800
  | 4, 14 => 0xfffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0fff0f0f0000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f0f0f0a0a0000000000000000000000000000000000000000000000000fffff0f0aaaaa0a0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000
  | 4, 15 => 0xfffffcfcffff0000000000000000000000000000000000000000000000000000fffffcfcf0f0f0f0000000000000000000000000000000000000000000000000fffffcfccccccccc000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafaffffaaaa000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffffa0a0
  | 5, 0 => 0xffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00fff0ff00000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff00ff00aa00000000000000000000000000000000000000000000000000ffffff00aaaaaa00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcffffcccc
  | 5, 1 => 0xffffffccffff0000000000000000000000000000000000000000000000000000ffffffccff00ff00000000000000000000000000000000000000000000000000ffffffcccccccccc000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaaffffaaaa000000000000000000000000000000000000000000000000ffffffaaaaaaaaaa000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffffaa00
  | 5, 2 => 0xffffffff0000aaaa000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff0ffff0000000000000000000000000000000000000000000000000000fffffff0ff00ff00000000000000000000000000000000000000000000000000fffffff0f0f0f0f0000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffccffffcccc
  | 5, 3 => 0xffffffff88008800000000000000000000000000000000000000000000000000ffffffff80808080000000000000000000000000000000000000000000000000ffffffff80008000000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff
  | 5, 4 => 0xffffffffaa88aa88000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa8a8a8a8000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffffa0a00000000000000000000000000000000000000000000000000000ffffffffa000a000000000000000000000000000000000000000000000000000ffffffff88888888
  | 5, 5 => 0xffffffffafafafaf000000000000000000000000000000000000000000000000ffffffffaaffaaff000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaaaa00000000000000000000000000000000000000000000000000ffffffffaaaaa0a0000000000000000000000000000000000000000000000000ffffffffaaaa8888000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaaa0aaa0
  | 5, 6 => 0xffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc8888000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffbbbbbbbb
  | 5, 7 => 0xfffffffffafaaaaa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f0a0a0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeeeaaaa
  | 5, 8 => 0xffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffffaaaaaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff00aa00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa
  | 5, 9 => 0xffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffffaa00000000000000000000000000000000000000000000000000ffffffffffffa0a0000000000000000000000000000000000000000000000000ffffffffffff8888000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000fffffffffff00000
  | 5, 10 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x29699a1e3
  | 3, 0, 0 => 0xa7e2d781c14b0a89635274b2a846353a4af2797812d4af279781274b2a5d7818d4a7a657818d4a5a667818d4b2a75781274b2a8e634ba4afa77781274b0e876353a4a7a2d8298d4b2a8e634734b0a886353a4b2a85635374
  | 3, 0, 1 => 0xa82658298d4b2a75781374a5a2d879214a8265781c14b2a7e780ba4b2a5c7818d4a7e657818d4b2a7e780734a822d829c14b0a89635314af2787813a4b2a85635274b1287635274a5a348793a4af6777813a4a762d8793a4
  | 3, 0, 2 => 0xa5a6c8f21e4b2a757753a4b2a747813a4b128f634734b2a856293a4afa7f780734
  | 4, 0, 0 => 0xb0a896353a3016ca8f5e06353a5a5a2d781c12e96ca969e0634735a822d781bd6356968b617635275afa2d7818049d6968b5e0635355b2a277818d4dd6968b61c4e8a35a5a2d8358d425696995e06346b5b0a2d7818d4c56968b5e0711785b0a897cd8d4e96968b5e0634825
  | 4, 0, 1 => 0xb226c7818d3496968e5e0635345a86968b61e4e96968b5e0635235a5a2d8298d1cd6a0a5a2d781c15b2a927813a3496968ee2d7818d5b2a8591d8d4e96a0995e06351e5a9a2d7698d4e96968b5e0634ea5a5a777818a4e96c48b5d3635275a5a2d8298d49d6be9dde04e8d25
  | 4, 0, 2 => 0xa5a697818d4556bc8b5e06352d5afaad9dde04e9696a1dce6353a5a5a2d869ce4e96bc8b5e0635275b2a856353a2396caa8e6c7818d5b2a757813a3496968b61e4a8d25a5a2d7758d49d6c4a1d8d4e8cb5b2a5a7818d2e96c4a1d8d4e88e5a5a678b5e06356a38f9e06353a5
  | 4, 0, 3 => 0xafa77949e04e96c2a258d4e8d25a5a2d7818d2056968b5e0634805a5a6c8b61e219696995e0635275a5a2d7818d4dd6bc9e5e04e8d25a5a2d7418d4e96969a6287818d5a5a2d781c131d6968b61e4c08e5a5a2d7818d4956968b5e05f53a5a5a2d8298d2e9696a3de0634735
  | 4, 0, 4 => 0xa5a2d7818d4ad6968b61e4e88a5a5a2d7818d1f56c290de06353a5a5a2d7818a4dd696a162d635275ad2657818d3496caab6757813a5a5a2d835cb6356bc9e5e06993a5a5a657818d1cd6ca98de0634d25a5a2d81de06356968b5e0635215a5a2d781b96356a0a5a2d8298d5
  | 4, 0, 5 => 0xaf279949e04e96968b5e0635225a5a2d8793a2356969fa2d780735afa77781c03496968f22d8793a5b0aada258d4e96969a62d7818d5b2a277758d4e96969b22d7818a5a5a78781774e9696995e0634ba5a5a2d8298d31d6bcab6797813a5b2a75949e04e96968b61e4e8c85
  | 4, 0, 6 => 0xa5a7e8b5e02e96968b60a634725a5a2d879e04896969722d7818d5a5a887298d4e96be9ee777813a5ade65781c13496be8b5e06f4735afa777812c3496968b5e0634755b0a899498d4e96bd8b5e06013a5a5a2d7813a2496caa3a6c634d25b3acaa158d4e96a0a5a657818d5
  | 4, 0, 7 => 0xa5a2d879794e96ca9d5e04e8bc5a5a3f781874e96bea51e04e8d25a5a2d7818d5956968e62d781c15a5a2d7993a239696995e0634c75a5a2d7818d1e96be9de1b4e8d25b16c2a258d4e96a08b6067818d5afa779b1e03496caa4d8d4e8d25b2a617818d3496968b6097398d5
  | 4, 0, 8 => 0xa5a2d8793a19d6969dde05ed3a5a5a2d8796e4e96b79960a634d25b2a7597de03496968b5e06f98d5a5a2d829c11cd6969fde0634735b2a856353a3496ca9d66c780d25a5a2d7758d4e96b2995e0634d25a5a2d8753a23969e8b5e06351e5a5a5b8b5e06356c4a1d8d4e8d25
  | 4, 0, 9 => 0xb12ada1d8d4e96c2a266c634d25afa777813a1cd6968e62d8298d5a5a2d7758a4e96968b5e0634e15b22797813a3496c4a1df76353a5af2799b1e03496968b61e4e8a25b2a7e7813a3496ca905e06353a5a5a2d6353a39d6ca89de0635275b2a856353a2fd6c2a26154e8d25
  | 4, 0, 10 => 0xa5a2d76d8d4e96c4a1e526353a5afebc9e5e04e96a6a1de06353a5b0a8980d8d3496968ea2d7818d5a5a2d801e06356968b5e0634835b2aada158d4e96968b5e0705195a822d7818d4796969b23c7818d5a5a2d879cc4e96aa96a2d7818d5af22d7818a4e96b68b5e06351e5
  | 4, 0, 11 => 0xafa777813a28d6caa198d4e8d25a5a877758d4e96968b5cf6353a5b2a859498d4e96968b58d39c825b2a757813a1cd6ca9d9e04e8d25a5a65781c11cd6c4a1e1a4e8d25b0a2d7758d4e96caa5a697818d5a5a2d8298d48d6caa5a6c7818a5a5a897298d49d6968b61760d3a5
  | 4, 0, 12 => 0xafa77781aa4e96968b5e02487d5a8a3f7818d4e96968b5e05f13a5b0a896353a1cd6968b5e06352d5a5a2d8298d4656969b22d780925a5a2d7818d49d6968b6027818d5af2797813a1cd6968b5e0704685a5a2d781c05ed696996397818d5af27985d3a3496968b61e4e89f5
  | 4, 0, 13 => 0xafa809dde03496968b5e0629275a5a2d781894e96968b61e5c13a5b0a2d7598d4e96969960a634735a5a2d879824e96ca9d5e04e8a35a5a2d7818d4d96968b61e5c5275a5a2d7818d0656a39dde06353a5af23f7818d4e969697a2d7818d5a5a2d781c14896bc8b5e060d3a5
  | 4, 0, 14 => 0xa5a2d64d3a28d6c2a258d4e8a35b12879b18d3496bc9e5e04e8a35a5a777818d49d6968b60a634685b0e2d74d8d4e96968b5e06351b5a5a2d7818d1d96968b5e0635285a5a697818d4516968b5e0635295b1290a1d8d3496c4a518d4e8d25a5a2d7758d4dd6968b61b5ed3a5
  | 4, 0, 15 => 0xb128f6353a3496968b5e0704715a5a697818d2d56be9dde04e88e5afa7f7813a3496caa165f634d25a5a2d7818d1a56c28b5e0635275a5a2d6353a211696995e0635375a5a657818d4656caa166c634d25a5a2d7818d47d6969a22d7818d5a5a6c8b5dd6356caa16754e8d25
  | 4, 1, 0 => 0xa5a2d855d64e96968b5e07046b5a5a2d7718d4e969690dda6353a5b128ba1d8d4e96be9dde04e8c95b2a7591de04e96ca9fa6c780d25a5a2d879d54e96968b5e0709005a5a6c8b58d39d69f8b5e06351e5b12878258d349696a1de0635275a5a2d7818d4696968b61a781275
  | 4, 1, 1 => 0xa822d781c14796968b61e4b0a35a5a2d8798d48d6969a6657818d5b12876353a1cd6ca89de06293a5a5a2d8793a2ed6a38b5e061d3a5a5a8e8b58d1cd6ca9d5e04e88e5a5a657818d1a16968b58d4e8fa5b1287635303496968b5e06dd8d5a5a2d7813a1a96968b5e06113a5
  | 4, 1, 2 => 0xa5a2d7818d1f16a6909e06353a5a5a2d75d8d4e96c8a258d4e8d25b0a896353a239696a3a2d634ba5a762d7818d4e96968b615781275a5a2d7818d4c56a096a2d7818d5a5a2d8793a2196968b5e0710fe5af2797813a2396a590de06353a5af2797813a2f56caa158d4e8735
  | 4, 1, 3 => 0xa5a2d781c149d6968b5e0635245a5a347818d4e96c48b606634735b2aa69b1e06356bc9e5e06e8d25a5a5d8b5e06356968b624780735b12876353a28d6968b5e06213a5a5a2d86d8d49d6968b5e04e8f05b2a96979e06356969d62d781275a5a2d7818d4bd6968b60a6346b5
  | 4, 1, 4 => 0xb2a8e6353a3496968b625634735b3aca9d5e04e96968b5e0634785b2a969b1dd6356968b5e0704735a5a797817749d6968b5e0635265a5a2d82d8d42d6968b5e06293a5a822d8298d4796caa158d4e8a35
  | 5, 0, 0 => 0xb0a6c8b5e0634d26a5a2d855e04e8ae6a5a7594a2d7813a6a5a2d781c45f8d26a5a2d825f77818d6afa728b5e04e8d26a5a947818d4e8d26a5a2d7818d4e8b16a5a2d7818d49c456a5a2d781ba634986a5a6c939e0634d26a5a2d7818d4e8a26a5a2d85d8d4e8d26a5a2d8758d4e8d26002968b5e0634825ab6968b5e0635326
  | 5, 0, 1 => 0xade2d7818d5a51e6a5a2d835d1634d26ade96995e0634d26b2a857818d4e8d26a5a2d7818d4e8f26ab6968b5e07053a6a5a6c94a2d7818d6a5a90a1de0634d26b12878b58d4e8d26a5a2d831e0634d26a5a5e8b5e06353a6ab6968b6037818d6a5a6c90e2d7818d6a7a968b5e06353a6a5a2d781dd6353a6a5a2d7818d4e8736
  | 5, 0, 2 => 0xa5a2d781b0634d26a5a8d8b5e0634d26a5a6c8b61a780d26a5a2d7818d4e8df6ab6969a62d7818d6b12968b61e4e88e6ab6968b6097818d6b122d74d8d4e8d26a5a2d7818d1cc3c6b3acaa5a6c7818d6a5a2d8298d4e8d26a5a2d7818d4e8e66ab62d781a96353a6a5a2d7818d3483d6a5a2d7818d4e8b26a5a528b61b6353a6
  | 5, 0, 3 => 0xa5a2d781cc6353a6a5a897298d4e8a36a5a2d85da66353a6a5a2d7818d4e8ee6a5a2d781984e8686a5a2d85d8d4e8af6a5a2d8798d4e8cb6a5a3f7818d4e8886aaa969b22d7818d6b2a858b58d4e8d26b2a8589d8d4e8d26a5a79849e04e8d26a5a5f94a2d7818d6a5a6c8fe2d7818d6a5a2d7818d4e8e26a5a879b1e0634d26
  | 5, 0, 4 => 0xa5a2d781ba6348e6a5a2d7818d4b0716a5a2d7818d4e9096a5a528b6037818d6a5a2d851e04e8d26a5a2d7818d4e8e76a5a2d879714e8736b0a2d80de0634d26a5a2d7818d58d3a6aae968b5e06353a6ab6969e5e05dd3a6b2a968b5e0635376002be9dde04e8d25ab2968b5e06353a6a5a2d7818d5e13a6a5a2d7818d478686
  | 5, 0, 5 => 0xa5a2d7a1e06353a6a5a2d7818d4e8946a5a2d781c46346b6a5a2d8358d430a36a5a368b5e06353a6a5a2d7818d5a5276ade2d819e0634d26a5a2d7818d53d3a6a5a2d879d94e8d26a5a4f8b5e06353a6a5a8e9b22d634d26a5a2d879714e8b26a5a2d7818d4e8de6a5a2d781ca635276a5a898ad8d4e8d26a5a528b5e07053a6
  | 5, 0, 6 => 0xa5a2d7818d4e83b6a8a2d7818d4e8d26a5a2d7d58d4e8a36ab69c8b5e06353a6ab6968b5e0635306a5a657818d404d26002967818d49c225a5a448b5e06353a6afa969dde04e8d26a5a2d7813a390926a5a528b6097818d6a5a2d871e04e8d26a5a2d7818d4e8da6a5a2d7818d4ecd26a5a2d7818d4e8ba6a5a2d8793a28c866
  | 5, 0, 7 => 0x2968b58d49c335a5a2d7818d4e8776a5a2d7818d60d276a5a2d7818d49d156a5a427818d4e8d26afaad8b5e06013a6a5a2d86a09780d26a5a2d7818d4e8f86002968b5e0635235a5a8f7818d4e8d26b2a4789de06353a6002968b60a634735a5a2d7818d518d26a5a2d835e0635196a5a2d7758d4e8d26a5a2d885e04e88e6
  | 5, 0, 8 => 0xaf22d7818d4e8d26a5a2d7c18d4e8a36a5a2d7818d4e8be6a5a2d7818d5a4736b122d7ddd36353a6a5a2d7818d4e8876a8e2d7818d4e8c36b2e968b5e06353a6a5a888b5e06353a6ada968b5e06353a6a5a2d7818d6053a6ab6968b6176353a6a5a2d7818d4e8906a5a79949e05dd3a6afa77781804e8d26a5a87825e0634d26
  | 5, 0, 9 => 0xa5a2d781d66353a6b12ad8b5d36353a6a5a2d7818d4e88c6a5a6c8b5e0634ad6a5a2d86dc0634d26ab6968b60a6353a6a5a2d7818d4e8d96a5a8ba1de06353a6002ca9d5e04e8d25002968b5e0208455a82968b5e06353a6a5a2d7818d4e8a36a5a938b58d4e8d26a5a2d8a1e0635276a5a618b5e0634d26a5a777818d4e8736
  | 5, 0, 10 => 0xa5a918b5d1634d26ad6969b1e0634d26a5a2d7818b4e8d26a5a2d7818d4e9056a5a2d7818d578d26a5a2d6353a348406a5a2d781a84e88e6a5a2d6353a39cd26a5a2d7e98d4e8a36a5a3e7818d4e8d26a5a2d77d8d4e8d26a5a528b5e0635306a5a2d7818d4e89f6a5a6c8b5e06346b6a5a567818d4e8d26a5a6c8b5e0634c16
  | 5, 0, 11 => 0xa5a657818d4e8d26a5a2d7818d4e8ab6a5a2d7818d4e8f56a5a528b6176353a6a5a2d7818d4e8c56a5a2d7818d5353a6a5a2d7f58d4e8a36a5a2d781a24e8d26a5a2d7818d504d26a5a2d7813a3482e6a5a2d7818d59cd26a5a2d781974e8736b2a277818d4e88e6a5a2d781966353a6a5a2d7e9d66353a6afa528b5e06013a6
  | 5, 0, 12 => 0xa5a758b5e04e8bc6b3a968b5e0635276a5a2d7819f6353a6a5a2d7818d4e8cd6a5a2d7818d5753a6a5a2d7818d4e8c46a5a2d7818d4e8e36b2a969b1e0634d26a5a2d7818d4e8d46a5a2d7818d4e8f66a5a2d7819a6353a6a5a2d7818d4e8f46b0a2d7818d4e8736a5a2d7818d49d006af22d781a66353a6b2a969d5e04e8d26
  | 5, 0, 13 => 0xa5a2d7813a2382d6002968b5e0635375b12528b5d36353a6002bc9e5e04e8d25a5a2d869e04e8736a5a528b60a6353a6a9a2d781d36353a6a5a2d8798d4e8866a5a2d7918d4e8d26a5a2d7818d49cc36a5a2d781cd6353a6a5a2d7b9e06353a6a5a2d879714e8a36a5a6c8b615780d26a9a968b61e6353a6a5a2d781aa6353a6
  | 5, 0, 14 => 0xa5a2d7818d4e8c76a5a548b5e06353a6a5a759b22d780d26b122d869d34e8d26a5a2d7818d4e8006ab6968b5dd6353a6a822d7818d478d26a5a2d835e0634686a5a2d7ed8d4e8d26a5a2d781c56353a6a5a2d7818d4e8eb6b2a9697de0634d26a5a498b5e06353a6a5a6c8b61e634a36a5a877818d4e8736aee968b61e4e8d26
  | 5, 0, 15 => 0xa5a2d781a04e8d26ab62d7818d4e8c36af2969e5e04e8d26a5a527818d4e8b56a5a2d7818d6093a6a5a6c8b61b634d26a5a437818d4e8b56b2abe9e5e04e8d26a5a6c7818d454736a5a2d7818d5c5276b122d8618d4e8d26a5a858b58d4e8d26b128774d8d4e8d26a5a458b5e06353a6002c2a258d4e8d25ac62d7818d4e8d26
  | 5, 1, 0 => 0xa5a79781874e8d26a5a2d7818d4e8856a5a5f8b5e0634b96a5a2d7bd8d4e8d2600296995e0634735a5a7597e2d780d26a5a2d7818d4e8a16a5a2d85603780d26b2ac4a258d4e8d26a5a2d781ad635276a5a2d7818d5c13a6af2ad8b5e06353a6a5a2d781c44b0d26a5a808b5e0634d26a5a2d8798d4e8c06a5a2d8298d4e8ac6
  | 5, 1, 1 => 0xa5a798a9e04e8d26a5a858b58d4e8bf6a5a2d7818d3481a6a5a2d7818d598d26a5a2d7e9e0635276afa968b5e0700d26aca968b5e0710d26a5a3f7818d4e8b56a5a897298d4e88e6b0a96a258d4e8d26ae2968b5e06353a6a5a2d781c14b0d26a5a777818d4e8a36a5a4c8b5e06353a6a5a527c5e06353a6a5a2d881e06353a6
  | 5, 1, 2 => 0xa5a478b5e06353a6b3a468b5e06353a6a5a2d7818d558736a5a2d781c4635276a5a2d7818d4e84d6a5a6c8b5e0704d26002968b5e06347d5a5a6c8b5e0634096a5a2d7818d4e8986ab6968b5e0635676b1a968b5d66353a6a5a7e8b5e04e8d26a5a418b5e06353a6ade2d7818d478d26a5a2d89de0635276a5a528b5dd6353a6
  | 5, 1, 3 => 0xa5a2d7818d4e8aa6b0a2d7818d4e8a36a5a2d7818d4786b6a5a2d6353a348516a5a2d7818d4e8146af2528b5e06353a6a5a2d8793a238866b2aada5a6c7818d6a5a2d8358d4308e6a5a2d781c8634736a5a2d899e0404d26a5a6e8b5e06353a6ab696995e06353a6a5a2d7818d4e8936afa2d781c0600d26a5a2d7c9e06353a6
  | 5, 1, 4 => 0xa5a2d781c4634736a5a2d7818d068176a5a2d869e04e8a36a5a799b1e05dcd26a5a2d7818d6293a6b2aa68b5e06353a6a59e06353a348436a5a2d7a98d4e8d26a5a2d7818d1cc5b6b12968b60d634736a5a2d781cb6353a6a5a437818d4e89d6a5a77781aa6353a6a5a6c7818d454ba6a5a2d781c0634736a5a2d7818d3483e6
  | 5, 1, 5 => 0xa5a2d7818d5313a6afa2d781bd4e8d26a5a6c8b5e0634896a5a2d781c1634736a5a2d7818d4e8bd6ab696a162d6353a6a5a397818d4e9156a5a2d7818d580d26002969a62d7818d5a5a2d7818d4e8b76a5a2d7818d49cd26a5a2d7818d4e8726a5a528b5e0635676afa968b61e4e8a36a5a877818d4e8a36a5a2d7818d4e8ed6
  | 5, 1, 6 => 0x2968b5e0635225a5a2d855e04e8736a5a6c7818d454a36b2a6c969e0634d26a5a6c8b5e0635276a9e968b5e06353a6a5a2d781c4404736b2a969b2527818d6a5a2d841e06353a6afa2d781804b0d26a5a628b5e0634d26a5a2d7818d4e88e6a5a2d781956353a6a5a2d819e0634736a5a2c7818d4e8d26a5a65949e06353a6
  | 5, 1, 7 => 0x2968b5e04e8925a5a2d7818d4e9186a5a2d7818d54c8e6afa6c8b5e0600d26b2a968b5dd6353a6a8e2d7818d4e88b6afa968b5e0635276a59e06353a348536a5a2d7818d4b0736a5a6c8b5e06349e6a5a2d7818d4e8156a5a898b5e0635276a5a2d7818d48ca36a5a2d7818d4e8cb6afa968b61b4e8d26a5a809dde0634d26
  | 5, 1, 8 => 0xadead8b5e06351e6a5a2d7818d4e8cc6a5a2d7818d514d26a5a758b5e04e8736b36968b5e06353a6a5a768b5e04e8d26a5a2d781c3634d26a5a2d7818d4e8a86ab6968b5e06341a6a5a6c8b617634d26a5a2d781d56353a6afa2d86d804e8d26b1a968b5e0635276a5a2d7818d4e8c96a5a2d7818d55d3a6a5a5e8b5e0634d26
  | 5, 1, 9 => 0xa5a2d781c4634ba6a5a2d879714e88e6a5a2d7818d4e8c66a5a6c7f9e0634d26a5a2d86d8d4e8736a5a2d7818d4e89b6a5a8594a2d6353a6a5a2d8358d4c0d26a5a6c97a2d7818d6a5a6c8b5e0634736a5a2d86d8d4e8b16a5a2d7818d4f0d26a5a2d781bf6353a6b3aca89de06353a6a5a2d7818d1f4336a5a2d7818d4e8dd6
  | 5, 1, 10 => 0xa5a2d7818d4e8296a5a2d7818d5846b6a5a2d7e5e06353a6b126c8b5d3634d26a5a897cdca6353a6a5a2d879ce6353a6a5a2d879e04e8bd6a5a6c8b60a634d26a5a818b5e05f8d26a5a528cde06353a6a5a2d781a16353a6a5a798b5e05ed3a6a5a6c8b5e0634b26aea2d7818d4e8d26a5a2d7818d4d0736a5a2d7818d3482c6
  | 5, 1, 11 => 0xa5a2d8797f4e8d26a5a528b5e06341a6a5a2d7818d4e8f76a962d7818d4e8d26ab62d7d9e06353a6ace2d7818d4e8d26b3a968a1e06353a6a5a2d845e0634736a5a2d781c0634a36a5a868b58d4e8d26a5a698b5e0635276a5a2d7818d5ad3a6a5a897698d4e8d26afa777818d4e8d26a5a5f8b5e0634736a5a2d879e04e88e6
  | 5, 1, 12 => 0xa5a2d7818d5493a6a5a2d835e06346b6a5a2d7819c6353a6a5a2d7818d4e80e6a5a2d7818d4e8bb6a82968b5e07118d6a5a2d879e04e8c96ab6968b5e0635276b02968b5e060d3a6a5a2d781c14e8736a5a2d7818d5b1276a5a2d80de0634736a5a2d781ba634d26ade528b5e06351e6a5a2d7818d3b4826a5a2d7818d4e8e06
  | 5, 1, 13 => 0xa5a2d781a34e88e6a5a7985d774e8d26a5a2d7818d524d26a5a2d781c4404a36a5a2d7818d4e8826a5a397818d4e86d6a5a6c8b5e0634da6a5a6c8b5e0634ba6a5a2d829c14e8d26a5a2d7818d4e8166a5a2d7818d5a53a6a5a777818d4e88e6a5a7f7818d4e8d26a5a2d825e0634736a5a897298d4e8c06a7e968b5e06353a6
  | 5, 1, 14 => 0xb2a827818d4e8d26a5a7c8b5e05ed3a6a5a4d8b5e06353a6a5a79781774e8736a5a2d7818d4b0a36a5a2d7818d5b0736a5a6c8b5e0634f86b122d825d3634d26a5a8a8b5e06353a6a5a2d7813a248336a5a718b61e4e8d26a5a2d781d3635276a5a2d781c06a98d6a5a2d7818d4e90f6a5a527818d5893a6a5a2d855e04e8a36
  | 5, 1, 15 => 0xb2a757818d4e8d26a5a2d7818d208456a5a2d7818d4e89c6a5a2d781914e8d26a5a2d781805ed3a6a5a6c8b5e0634be6a9a968b5e06353a6a5a398b5e06353a6a5a2d7818d49d1e6a5a2d7cde06353a6a5a2d7c18d4e8866a5a2d7818d60d3a6002c4a1d8d4e8d25b2a2a7818d4e8d26a5a2d781ba6998d6ab69697a2d7818d6
  | 5, 2, 0 => 0xa5a2d86d8d4e8a36a5a2d7818d4e86f6002968b5dd6353a5a82969b22d7818d6a5a6c8b5e0634a36a5a2d7818d508d26a5a2d7d18d4e8d26a5a758b5e04e8a36b222d7818d4e8d26b0a2d7818d4e88e6b2ac49b1e0634d26a5a2d7818d4e8866a5a2d7818d4b8d26af26c8b5e0634d26a5a2d7818d4e0d26a5a528b5e0635276
  | 5, 2, 1 => 0xa5a2d7818d4e88f6b2a277818d4e8d26b2aa38b5e06353a6a5a2d7818d4e8db6a5a2d781c4634c76a5a2d869e04e88e6a5a2d7818d1cc2a6a5a6c8b5fa634a36a5a2d781835dd3a6a5a898b61e4e88e6b1296a1d8d4e8d26a5a2d7818d4c0736a5a6c8b5e07598d6a5a2d7818d5913a6b12968b61a4e8d26002caa158d4e8d25
  | 5, 2, 2 => 0xa5a2d635444e8d26a5a2d7818d4e8b36a5a2d7818d4e8c06ab6468b5e06353a6ad22d7818d478d26b122d74d8d4c0d26a5a2d8298d4c0d26a5a2d85d8d4e8736a5a3f7818d5dd3a6a5a2d865e06353a6a5a5f8b5e0634a36a5a6c8b5e062cd26a5a2d7818d478736afa2d781804e8736a5a877818d4e88e6a5a2d839e06353a6
  | 5, 2, 3 => 0xa5a2d80de0634a36af2797818d4e8d26a5a2d879e060d3a6a5a6c7818d4548e6a5a2d7a5e06353a6a5a6d8b5e06353a6a5a2d7818d5b0ba6a5a898498d4e8d26a5a2d879714e8866002968b5e0634565a5a2d7818d4e9006b2a96a158d4e8d26ab6968b5e06e98d6aa2968b5e06353a6a5a6c995e0634d26a5a2d781c6634d26
  | 5, 2, 4 => 0xa5a2d7818d348796a5a2d7818d4e9236b122d74d8d4e8736a5a2d8298d4e8736a5a2d7798d4e8d26a5a2d7818d4e8b86aba968b5e06353a6a5a438b61e6353a6a5a2d86daa6353a6002968b58d4e8e75a5a2d781c14e8a36a5a7d8b5e0634d26a5a387818d4e8d26a5a2d7818d4e8ec6b3a968b5e06353a6a5a6c8b5e06a98d6
  | 5, 2, 5 => 0xa5a2d7818d4e86e6a5a2d7818d5548e6b2a968b5e0635276a5a859b22d634d26af279781774e8d26a5a2d7818d4e87e6a5a6c8b5e0634c76a5a859d62d4e8d26a5a2d825e0634a36a5a2d87de06353a6a5a2d7818d4e8f96a5a2d7813a3484f6a5a6f8b5e0634736a5a2d7818d4e8b66afebc8b5e06353a6a5a2d879e04e8866
  | 5, 2, 6 => 0xa5a2d7818d5693a6a5a897298d4e8d26a5a8597e2d634d26002a08b5e06351e5a5a838b5e06353a6a5a2d825e0634ab6ae6968b5e0635276ab6968b5e06352e6ab66c8b5e0634c36a5a2d7818d480d26a5a2d7818d4e8a96a5a2d7818d478ba6a5a6c949e0634b56a5a528b5e06e98d6a5a79781774e8a36a5a65781c14e8d26
  | 5, 2, 7 => 0xa5a7e9b22d780d26a5a2d835e0635276a5a2d7818d584736a5a2d7818d4e86c6a5e968b5e06353a6a5a2d781a56353a6a5a2d7818d4c0a36a5a2d7818d56d3a6b2aad89de06353a6a5a2d781b8634d26a5a2d7818d3485c6a5a2d7818d49c566afa2d781874e8d26b3a968b5e06293a6a5a2d781a34e8866a5a2d781c06348e6
  | 5, 2, 8 => 0xa5a2d85d8d4e8a36a5a2d781b1634736a5a2d7818d4e8d36a5a2d8793a348866a5a2d7818d4e9196a5a2d8358d430d26a5a6c91e2d7818d6a82968b5e06351e6afa2d781804e8a36b0e968b5e06353a6b122d7698d4e8d26a5a6f8b5e0634ba6b0a2d7cde06353a6a5a7591e2d7813a6a5a2d7818d434d26af22d85d8d4e8d26
  | 5, 2, 9 => 0xa5a5f91e2d7818d6a5a2d7818d4fc736a5a2d781c1430d26a5a2d781874e88e6a5a6c7818d588d26a5a2d835d8634d26a5a2d855e04e88e6a5a43781ca6353a6a5a2d781c44048e6a5a6c8a5e0634d260022d7818d49c0f5a5a6c7818d3480d6a5a2d7818d4e9376a5a798b61e4e8a36a5a2d7f18d4e8d26af22d7818d4e8736
  | 5, 2, 10 => 0xa5a798b5e0635276a5a2d6353a3481f6a5a2d8798d4e86b6a5a2d7818d59c736a5a2d7818d49c0f6ade2d781c1478d26b2a5289de06353a6a5a6c8b5e0634ed6a5a2d7818d49c056a5a2d7818d49d0b6b122d74d8d4e8a36a5a2d8298d4e8a36a5a2d835e0634736a5a2d7818d5cd3a6a5a2d7818d4b08e6a5a707818d4e8d26
  | 5, 2, 11 => 0xaf6968b5e06353a6a5a2d781ad4e88e6a9a968b5e0635236a5a818b5e0634736a5a2d781ce6353a6a5a2d7818d5e93a6a5a758b5e04e88e6a5a6c8b5e0634bd6a5a2d7818d4e8d26a5a657818d4e8736a8e968b5e06353a6afa2d781aa6013a6a5a2d7818d57d3a6a5a2d7818d4e8216a5a2d781b66353a6002968b53a39c455
  | 5, 2, 12 => 0xa5a6c7818d591156a5a2d7818d4e8926a5a2d7e9ce6353a6a8e2d7818d6013a6a5a6c8b5e0634cb6a5a658298d4e8d26ade5a8b5e0634d26a5a2d86d8d4e88e6a5a2d7818d4b0c96a5a2d781c2635276a5a2d7818d4e8d66a5a2d7819d6353a68b5e06353a348476a5a6c8b5e06348e6b2a969b1e0634736a5a2d805e0634d26
  | 5, 2, 13 => 0xa5a2d7818d49d0c6a822d7818d478736a5a2d83de0634d26a5a2d7b1e06353a6a5a2d889e0634d26a5a2d7b58d4e88e6a5a5f8b5e06348e6a5a2d7818d4e8916a5a2d7818d4e87d6002968b5e0635275a5a2d7818d408d26a5a2d7818d478c76a5a2d7818d4e8286a5a2d7818d54cd26a5a528a1e06353a6ab696a25ca6353a6
  | 5, 2, 14 => 0xa5a2d8998d430d26a5a2d7818d4f8d26a5a2d835e0634ba6a5a2d7818d4e8a76a5a2d879714e8d26a5a2d7818d4e8ef6a5a858b58d4e8736a5a2d781a66353a6b32968b5e06353a6a5a2d7818d4e8af6a5a2d7ad8d4e86b6a5a2d821e06353a6a5a2d7818d4e8bf6a5a2d7818d4e8cf6a5a2d8858d4e8a36a5a6c8b5e0634c96
  | 5, 2, 15 => 0xa5a358b5e06353a6a5a2d7818d3482b6a822d7818d4e8c36a5a2d7818a4e8d26a8e968b61e7813a6a86968b5e06353a6b12968b609634d26a5a2d7818d59cba6a5a2d7818d4e8996a5a2d781c14e88e6ab6968b60d6350c6a5a2d80de06348e6a5a427818d4e8a36a5a2d8118d4e8d26a5a2d7818d4e8686a5a2d7818d4e8176
  | 5, 3, 0 => 0xa5a2d7818d601276a5a2d7dde06353a6a5a2d7818d5ed3a6a5a2d899e0634736aca2d7818d478d26a5a698b5e06353a6a5a89949ca6353a6a5a2d7818d4e8e86b2a969b1e0634ba6a5a2d825e06348e6a5a818b5e0634ba6a5a6c8b61e7808e6b0a897298d4e8d26af22d7818d4e8a360029697a2d7818d5a5a2d7818d49d146
  | 5, 3, 1 => 0xa5a2d7818d4e9226a82968b60d7818d6a5a79781774e88e6a5a2d7818d4e8fb6a5a2d7818d4888e6ade2d7818d478736a5a2d8298d430d26a5a79781774e8bd6a5a2d781bb4e8d26a5a2d879864e8d26a5a2d7818d5413a6a5a2d7818d4a8d26a5a2d7818d1cc1a6a5a2d781c1348736a5a398b5e07118d6a5a2d781d46353a6
  | 5, 3, 2 => 0xa5a2d781c44049c6a5a2d7813a2385d6ade2d8298d478d26a5a777818d4e8d26a5a898b5ce6353a6a5a2d781a24e8a36a5a2d7818d348826a5a528b60d6350c6a5a2d7818d59ca36ab6968b5e06353a6b2a968e5e06353a6a5a2d781c14e89b6afa968b5e0710736afa778b5e04e8d26a5a2d7818d578a36a5a6c849e0634d26
  | 5, 3, 3 => 0xa5a2d6353a348416a5a2d7818d4e8e56a5a2d7818d49c336a5a2d7818d4e8086a5a2d781ac6353a6a5a2d829e0634736a5a2d7818d4c0726b2a969b1e0634a36a5a798b6174e8d26a5a2d7818d4e8e46a5a2d879e04e8686a5a6c8b5e0635696a5a918b5e0634736a5a657818d4e8a36a5a2d82de0635276a5a2d855f37813a6
  | 5, 3, 4 => 0xa5a2d879e05ed3a6a5a6c8e62d7818d6a5a6c8b5f37818d6a5a6c8b5e0635836afa2d781804e88e6a5a2d7818d4c0cb6a5a2d781974e8d26a5a2d781ad60d3a6a5a2d7818d49cb56a5a2d781984e88e6a5a2d781996353a6a5a4b8b5e06353a6a5a2d7818d49c226a5a2d7a98d4e8736a5a2d7818d4c08e6a5a2d7818d4ccd26
  | 5, 3, 5 => 0xa5a2d7818d4e8b06a5a2d7818d4e87f6a5a858b58d4e8a36002968b58d1f4335002968b5e049c455a5a528b5e06353a6b3a968b5e0635376a5a6c8b5e0634866ab6968b61e5c53a6a5a438b5e06353a6a5a738b5e06353a6b0a2d7818d4e8d26a5a6c8b5e06349c6a9a969b22d7818d6a5a2d7818d49c736a5a2d85d8d4e88e6
  | 5, 3, 6 => 0xa5a877818d4e8d26b2a7589de04e8d26a5a2d6353a28c5e6b122d74d8d4e88e6a5a2d8298d4e88e6b3e5a8b5e0634d26a5a2d835e0634c76a5a2d869e04e8d26a5a2d879d24e8d26afa2d781804e8c96a5a2d781a04e8a36ab6968b5e06293a6a5a6c8b5e0635646a5a2d7818d3481b6a59e06353a348316a5a2d781c15a53a6
  | 5, 3, 7 => 0xa5a6c8b5e0634c06a5a2d8793a4308e6a5a2d7818d4e8ac6a5a2d8798d4c0d26b122d74d8d4e8cb6a5a2d7818d4e89a6a5a2d7818d4e9106a5a79781ba5dcd26a5a2d7818d4e8c26a5a2d7818d4e8ae6a5a918b5e0634ba6b2a6c89de0634d26aaa968b5e06353a6a5a2d7818d4e9176a5a3f8b5e06353a6b2a758b5e04e8d26
  | 5, 3, 8 => 0xb3a969b22d7818d6a5a8e8b58d4e8d26b2a5f89de0634d26ade2d7818d478a36a5a6d9b22d7818d6a5a528b61e5c53a6a5a2d7818d48cd26a5a2d7818d4e9166a5a2d8298d348736a5a2d7818d4e8a46a5a2d7818d28c1a6a5a6c7818d454d26ade2d781bd634d26a5a527818d59cb56b16968b5e06353a6a5a2d80df37818d6
  | 5, 3, 9 => 0xa5a2d8358d4306b6a5a2d6353a28c3f6a5a2d7818d528d26a5a2d7818d4e8c86a5a2d7818d4e8186a5a2d8358d430ad6a5a657818d430d26a5a528b5e06293a6a5a2d74dce6353a6a5a2d7818d4e88a6a5a2d7818d4e8d16a5a2d88de0634d26a5a2d781b44e88e6a5a518b5e06353a6a5a6c8b5de634d26ab6969dde06353a6
  | 5, 3, 10 => 0xa5a2d7818d554d26a5a2d781c4635196a5a2d7818d4e8956a5a2d85dba634d26a8a2d7818d4e88e6a5a89855ca4e8d26a5a2d781c1478736a5a538b5e06353a6a5a2d7818d4e8d06a5a398b5e06356c6af2798b5e04e8d26a5a2d781934e8d26a92968b5e06353a6a5a2d781af634d26b0a897818d4e8d26a5a2d7818d4e8716
  | 5, 3, 11 => 0xa5a8c8b5ce6353a6a5a2d7818d4e8966a5a5a8b5e0634736afa968b5e060d3a6ade968b5e0704d26a5a2d869f77813a6b0a898b58d4e8d26b0aad8b5e06353a6a5a6e995e06353a6a5a2d7818d49c556a5a488b5e06353a6002968b53a248335a5a2d781ba634736a5a3f8b61e7813a6ade657818d478d26a5a2d7818d5a8736
  | 5, 3, 12 => 0xa5a2d6353a3b4e76b2abe9b1e0634d26b12968b5d66353a6a5a2d781d6635276a5a899b1ca634d26a5a2d781c0634d26a5a608b5e0634d26a5a3d8b5e06353a6a5a77949e06353a6a5a2d7818d580a36af22d7818d4e88e6a82968b5e0635276a5a2d7818d49ca36a5a2d7818d4f4d26a5a2d7698d4e8a36a5a877dde06353a6
  | 5, 3, 13 => 0xa5a2d7818c4e8d26b2a2b7818d4e8d26ade2d7818d478c76a5a2d7818d4e8ca6a5a2d8298d5a53a6a5a398b5e06351e6b12828b58d4e8d26ab696a1de06353a6a5a2d7818d4e86b6a5a2d7818d4e8c16ab6968b61a7813a6a5a648b5e0634d26a5a658b5e0634736a5a3c8b5e06353a6a5a2d781b24e8d26a5a2d7818d4e8ad6
  | 5, 3, 14 => 0xb0a528b5e06353a6ab6969b1e0635156a5a2d7818d558686a5a2d80de0634a96a5a6c8b5e0635196a5a2d7818d4e84c6a5a2d7818d59c8e6a5a8591e2d6353a6a5a2d781a74e8d26a5a2d7818d4e83a6a5a2d7818d4e8976a5a2d7818d4dcd26a5a3e7818d4e88e6a5a7a8b5e06353a6a5a2d781b34e8d26a5a2d7818d4e88d6
  | 5, 3, 15 => 0xade968b5e0635276a5a2d7818d4e8bc6a5a8980dca634d26a5a2d7818d4e8a66a5a788b5e06353a6a5a2d855e04e8d26b2a968b5e06293a6a5a408b5e06353a6b2a969b1e06348e6a5a2d84de06353a6a5a2d781c4404d26a5a6c781b5634d26a5a928b5e04e8d26a5a657818d4e88e6a5a2d7818d4e8d56a5a2d7818d40cd26
  | 5, 4, 0 => 0xa5a2d869e04e8b06a5a657818d348736002968b61e4e8865a5a7b8b5e06353a6b2a277818d4e8736a5a87949e06353a6a5a2d8798d4e8a36a5a528b61a7813a6a5a2d6353a39c456a5a908b5e0634d26a5a5a8b5e0634ba6a5a2d781c1404d26a5a2d7818d4b0d26b02968b5e0635276a5a6b8b5e0634d26a5a2d7818d4e87b6
  | 5, 4, 1 => 0xa5a4a8b5e06353a6a8e969b22d7818d6a5a397818d4e8b56a5a2d7818d068146a5a2d891e04e8d26a5a2d781c4614d26b16c28b5e06353a6a5a2d7818d4e8b96a5a2d7813a410d26a5a758b5e04e8d26ab62d7818d5a13a6a5a2d781c4634686b2a727818d4e8d26a5a2d7818d5a0736a5a2d879d66353a6a5a2d7818d4e90b6
  | 5, 4, 2 => 0xa5a2d781ba634a36a5a2d7fde06353a6a5a6c949e0635156b122d8198d4e8d26ab62d7818d49cc36a5a2d86d8d4e8d26a5a858b58d4e88e6a962d7818d4e8a36a5a6c8b5e06b48e6af22d781ba634d26a5a2d8298d478736a5a6c8b5e07398d6a5a2d8793a404a36a5a87869e04e8d26a822d7818d4e91e6a5a6c8b5e0634d26
  | 5, 4, 3 => 0xa5a2d7bd8d4e88e6a5a2d7b58d4e8d26ade968b60a634d26a5a5f8b5e0634d26ab6968b5e07018d6ab6969822d7818d6a5a52781a46353a6a5a378b5e06353a6a5a2d781ab4e88e6a5a2d7818d4e9066a5a2d7818d3487d6ab6968b5e06353d6afa2d861e04e8d26a5a2d781c4404686a5a387818d4e8736b12968b5e0635276
  | 5, 4, 4 => 0xa5a2d7818d4e8e96abe968b5e06353a6a5a6c8b5e06998d6a5a2d7818d2381a6a5a6c8c9e0634d26a5a6c8b5e0634cf6a5a558b5e06353a6a5a2d879e04b0d26a5a2d7818d5b1196a5a2d7818d49d016a5a2d7818d4c8d26a5a2d7818d4e8fe6a5a2d835ce6353a6a5a2d7ad8d4e8a36a5a2d7818d520d26a5a77781c0634d26
  | 5, 4, 5 => 0xa5a2d7818d5e53a6ac2968b5e06353a6a5a508b5e06353a6a5a6c8b5e0634686a9a2d7818d4e8c36a5a2d8793a3f0d26a5a6c8b5e0634176a5a2d781c14e8d26a9a2d7818d4e8a06a5a2d7818d5dd276ade2d7818d4788e6a5a6c8b61e5c4d26a5a2d7818d4e8096a5a2d80de0634d26ab6968b5e0635376a5a2d7e18d4e8a36
  | 5, 4, 6 => 0xa5a2d781ad5ed3a6ab6968b5e06352c6a5a528b5e07018d6a5a2d7818d4e8d86a5a897298d4e8736afe968b5e06353a6a5a6a8b5e0634d26a5a898b6154e8d26ab6968b6157813a6a5a2d8793a28c8e6a5a2d8958d4e8d26a5a698b5e0634d26a5a2d825e0634d26a5a657818d5a53a6ab6968b5e0711016a5a2d7818d49c616
  | 5, 4, 7 => 0xa5a2d7998d4e8d26a5a2d781bd634736a5a587818d4e8d26a5a79781774e8d26a5a2d7818d479196a5a2d7818d438d26a5a2d7818d488d26a8e968b5e06352268b5e06353a348356a5a6c8b5f77818d6a5a6c8b5e06357b6a5a2d879e0635276a5a6c7818d4d0d26a5a398b60d7818d6a822d7818d4e8706a5a2d8598d4e8d26
  | 5, 4, 8 => 0xa5a2d7818d4e8896a5a2d781c06349a6a5a2d7813a348926ab6969b22d7818d6a5a2d8358d430736002968b5e06293a5a5a2e8b5e06353a6ab6969d62d7813a6b2a277818d4e8a36a5a528b5e0635376b3a968b5dd6353a6a5a2d7813a3481d6a5a638b5e0634d26a5a2d8298d404d26a5a8b8b5e06353a6a5a7b9dde06353a6
  | 5, 4, 9 => 0xa5a2d7818d5b93a6a5a2d7818d4e8a56a5a528b5e0711016a5a2d7818d4e8f16b0a2d855e04e8d26b2a5a7818d4e8d26a5a2d759ca6353a6a5a2d7818d4e9276a5a7786d8d4e8d26a5a2d7818d5513a6b2a9690de06353a6ab6968b61b6353a6a5a779b1e0634d26a5a2d7818d4e8066a5a2d7818d4e8076a5a2d7818d49c8e6
  | 5, 4, 10 => 0xa5a528b5e06352c6a5a2d7818d4e4d26a5a2d7818d5c93a6a5a2d7818d4e8676b12877818d4e8d26a5a2d7818d4e8746ab69697e2d7818d6a5a2d7818d4c0d26a5a2d7813a3482f6a5a2d7818d4e89e6a5a2d781c76353a6a5a528b6157813a6a5a2d7818d4e8f36002968b5e0704735a5a2d781c45ed3a6a5a6c8b5e0634e46
  | 5, 4, 11 => 0xa5a2d7818d5613a6ad2968b60d634d26b2a968fde06353a6afa2d781804e8d26a5a2d7818d3907d6a5a657818d478736a5a79781a65dd3a6a5a6f8b5e0635196
  | 6, 0, 0 => 0xa5a2d7818d4e8a31ade968b61a7818d4e8d27a5a2d7818d4e90c1cde9ca5a2d7818d4e8d27a5a898b61e6353a349c00a5a6c94a2d7818d6ab6968b61e7818d4e9c00a5a2d7818d4e8736a5a2d7818d4e8d2119c008b58d4e8d20cc0f6a5a2d7818d5d13a349e968b5e06351e430d27002968b6176353a349a968b61e7813a3488e7b129694a2d7818d4e9eada5a2d7818d4e8617
  | 6, 0, 1 => 0xa5a2d7818d5a53a349eada5a2d7818d4e88e7a5a2d835e06353a28de968b5e06356c4e88e7a5a2d781ca6353a349e9694a2d7818d5dd3a7a5a2d7818d4e8d2111e968b5e06353a2388b7a5a2d781c46353a271eada5a2d7818d49cd27002c48b5d36353a349800a5a2d8298d4e8d26afa968b5e06013a349e968b5e06353a3484b7a5a528b5e06353a405c00a5a2d7818d4e8b26
  | 6, 0, 2 => 0xa5a2d7818d4e915349e968b5e074d8d4e88e7002968b5e063461155a9694a2d879e06353a7a5a2d7818d5b0d21cde968b5e0635804e8737b12968b5d36353a349e968b5e06357e4e8d27002967818d4e8d20898008b5e06353a28c0f6b2a2d89de06353a349e968b5e06353a348427ad2968b5e06353a349e9694a2d7818d4e8617a5a6c96a2d7818d349e969b22d7818d348ba7
  | 6, 0, 3 => 0xa5a2d7818d4e8a303de968b5e06355c4e8d27a5a2d7818d4e8dc349e968b5e06353a4788e7a5a2d7818d4e8d2219e969b22d7818d348557a5a2d7818d4e8d2091c00a5a2d7818d4e8ba6a5a2d7818d4e8d2271eada5a2d7818d4e8457a9a968b5e06353a349e968e62d7818d4e8d27a5a2d7cde06353a349c00a5a2d6353a348336a5a2d781d16353a349e968b5e0635834e8d27
  | 6, 0, 4 => 0xa5a89781ca6353a349c00af22d7818d4e8d26a5a2d7818d4e873089e968fe2d7818d4e88e7a5a2d7818d478d21cde968b5e06353a1cc337002968b5e06348e155800a59e06353a088176a5a2d7818d5913a349e968b5e06353a44cd27002968b5e06353a3e1a969b22d7818d348a37a5a2d8a1e06353a349e9694a2d7818d4e88e7a5a798b5e06353a28deb7a5a2d781c4634d27
  | 6, 0, 5 => 0xab6968b5e07298d4e9c00a5a2d7818d4e85e6a5a2d7818d4e8d217dc00a5a2d7813a1cc456002968b5e07598d4e9a968b5e06353a3480b7a5a2d7818d4e8d2125e968b5e06518d4e8d27a5a2d7818d4e90c28de9694a2d7818d4e8457002a0a5a2d7818d4e9800a5a2d7818d4e8a36a5a2d7818d4e8d2301e968b5e06353a2d4737a5a2d7818d5453a349e968b5e07258d4e8d27
  | 6, 0, 6 => 0xa5a2d781c463501349e969b22d7818d348127a5a2d7818d5393a349c00a5a2d7818d59cd26ade969b22d7818d349ebca5a2d7818d4e8d27a5a2d835e06350c349e968b5e06353a348c37a5a898b5e06353a301e968b5e17818d4e8d27b2abe8b5e06353a349e969b1e06353a454d27a5a2d7818d4e8d2281c00a5a2d7e98d4e8a36a5a898b5ca6353a349ecea5a2d7818d4e8d27
  | 6, 0, 7 => 0xa5a2d8a9e06353a349e968b5e0635804e8a37a5a828b5e06353a349c00ab6968b58d4e8336ab6968b5e0635834e9eada5a2d7818d4e9157a5a958b5e06353a349c00a5a2d781aa6353a6002caa5a6c7818d349a968b5e27818d4e8d27a5a2d7818d61d3a349c00a5a338b5e06353a6a5a2d855e06353a349e968b5f57818d4e8d2700296995e06353a349800ab6967818d4e8226
  | 6, 0, 8 => 0xb12969b22d7818d349e968b5e06353a3486d7a5a2d781ad6353a349e9694a2d781ca6353a7002968b58d4e8e40cda968b5e06353a41cd27a5a2d795e06353a349e969d62d7818d4e8d27a5a2d781926353a349ec28b5e07298d4e8d27a5a2d7c1e06353a349e98a5a2d7818d4e8d27b2a968b5e06353a239c00a59e04e8d2114226a5a2d781b56353a349e968b5e0635714e8d27
  | 6, 0, 9 => 0xa5a2d7818d6193a349e969b22d7818d404d27002ad8b5e06353a30d800a5a527818d4e8b56a5a2d7818d4e911349e968b5fa7818d4e8d27a5a2d781c06353a349c00a5a527818d4e822600296a162d6353a3498008b5e06353a1840f6002968b5e06353a31d800a5a2d4e8d2114336a5a2d781c86353a349eada5a2d8a1e06353a7a5a2d7818d5a53a479e968b5e0635564e8d27
  | 6, 0, 10 => 0xa5a2d7818d4e873155e968b60d7818d4e88e7a5a2d781c46353a349e968b5e06353a238887a5a2d7818d4e919349e968b5e06353a28c227a5a2d78de06353a349e969b22d7818d5dcd270029694a2d6353a0cda9694a2d7818d4e9157a5a2d781aa635804e9e968b5fd7818d4e8d27a5a2d7818d4e8d216de968b5e06353a28c337b12968b60d6353a349e968b6277818d4e8d27
  | 6, 0, 11 => 0xa5a6c8b61e7818d349e968b5e07113a404d27002968b5e04e8a3115800ade2d7818d478d26a5a2d819e06353a349eada5a2d7818d4e8c370022d7818d4e88e03d800a5a2d7818d3481a6a5a2d781c16353a349e968b61e781714e8d27b3aada5a2d7818d4e9ea0a5a2d7818d4e8737a5a6c8b5e0634d2185e968b5e06353a28c737a5a2d7818d5653a349e968b5e06353a2d4a37
  | 6, 0, 12 => 0xa5a2d781ad4e8d2239e969e62d7818d4e88e7a5a2d781ce6353a349e968b5e06353a2380f7a5a2d7818d4e8d2129c00a5a2d7818d4e8616a8e968b5e06353a349e969e62d7818d4e8bd7a5a2d7818d4e8d2191e968b5e06353a4b0d27b42968b5e06353a349e968ca2d7818d4e8d270029691e2d7818d4e9a968b5e06353a428d27a5a2d7818d59cd22d5e968b60d7818d348737
  | 6, 0, 13 => 0xa5a2d7818d4e934349e96a262d7818d4e8d27a5a528b5e06353a30dc00a5a2d7818d4e8ed6ade968b5e06353a1cde968b5e0635404e8d27002968b5e07118d1cda968b5e06353a3485d7b3a9694a2d7818d4e9eada5a2d781ad6353a7a5a6c8b5e06353a349eb2a5a2d7818d4e8d27ab6968b5e0635714e9e969b22d7818d3488e7ade968b5e06351e349e969e5e0635774e8d27
  | 6, 0, 14 => 0xa5a6c8b5e0634d2115e968b5e06353a348237a5a2d7818d4e8f8155ec6a5a2d7818d4e8d27002968b5e06353a239aada5a2d7e9e06353a7b12968b5e063530349e9697e2d7818d4e8d27a5a2d7818d4e8d2005c00a5a2d7818d4e8bd6afa968b5e06353a349ecfa5a6c8b5e0634d27002968b5e06353a195800a5a2d7818d49cd26a5a2d7818d4e8a3275e968b5e07498d4e8d27
  | 6, 0, 15 => 0xa5a2d80de06353a349ec1a5a2d7818d4e8d27a5a528b5e0635714e9eada5a2d781c46353a7a5a2d7818d4e8d21a1e968b5e06353a348177afa2d7818d6013a349c00a5a2d7818d4e8cb6a5a778b5e06353a349e968b5f67818d4e8d27a5a2d781986353a349e968b6117818d4e8d27ab6968b6277818d4e9e968b5e06353a4308e7a5a2d781a66353a349e968b5e06353a348327
  | 6, 1, 0 => 0xa5a2d85d8d5dd3a349e968b5e06353a404737a5a528b5fa7818d4e9e9693a2d7818d4e8d27a5a2d7dde06353a349e968b5e06357b4e8d27002969b22d7818d1cda968b5e06353a348027a5a2d825e06353a349e968b5e06351e404d27a5a2d855e07293a349e968b5e0634d20881a7002968b5e06353a325a9694a2d781ad6353a7a5a2d7818d4e8a3155ec4a5a2d7818d4e8737
  | 6, 1, 1 => 0xb3acaa5a2d7818d4e9e968b5e06353a474d27a5a2d7818d4e8d2071e9694a2d781c46353a7a5a6c8b5e07298d349e9694a2d7818d4e9197002968b61e7813a239aada5a2d7818d4e8d27a5a2d8798d4e90c349e968b5e0635774e8737a5a2d7818d5b13a349c008b5e0634d21540f6a5a528b6277818d4e9e968b5e06353a3488b7afa968b61e7813a349e968b5e0635804e88e7
  | 6, 1, 2 => 0xa5a2d7818d52d3a349e9695e2d7818d4e8d27002ada5a2d7818d49da968b61e7818d4e8737002968b5e06e98d349a968b5e06d18d4e8d27ab696a262d7818d4e9e969b22d7818d5f8d27002968b5e04e861115800a5a6c7818d348226a5a2d7818d4e8d2181c00a72968b5e06353a6a5a878b5e06353a349e968b5e06353a390d27ab6969b22d7818d4e9e968b5e06353a1cc617
  | 6, 1, 3 => 0xa5a2d7818d4e91e349e968b5e06353a2d48e7002968b5e0635694e9a968b5e06353a3482a7b1aada5a2d7818d4e9e968b5e06353a238227a5a2d879e06353a2c9c00a5a6c8b58d348336a5a6c8b5e07458d349e969b22d7818d454d27a5a2d7818d4e930349ed1a5a2d7818d4e8d27a5a2d7818d4e88e0cde968b5e074d8d4e8d27ade968b5e06353a28debeab6968b5e06353a7
  | 6, 1, 4 => 0xa5a2d7818d5d53a349c00a5a2d7818d5b0736a5a6c94a2d7818d4e9c00a5a2d7813a238456a5a2d7818d4e8d2029e9694a2d781ce6353a7a5a2d7818d4e88e1cde968b5e06918d4e8d27a5a2d80de07298d349e9694a2d7818d4e8d27a5a468b5e06353a349e9aa5a2d7818d4e8d27a5a438b5e06353a349eb7a5a2d835e0634d27002969b22d7818d2e9800a5a2d7813a3b4456
  | 6, 1, 5 => 0x2969b22d7818d28da969be2d7818d4e8d27002968b5e06353a219abea5a528b5e06353a7a5a2d7818d4e8d20e5c00a5a2d7818d4e89c6002a6a5a2d7818d4e9a968b5eb7818d4e8737b12968b5e06353a28dc00a5a398b5e06353a6a5a3f8b5e06353a349c00a5a2d7cde06353a6a5a8994a2d7818d4e9c00a5a2d7818d60d3a6a5a8c8b5e06353a349c00a5a2d7818d348556
  | 6, 1, 6 => 0x2968b5e06353a301a968b60d7818d404d27a5a2d7dde074d8d4e9c00a5a2d7818d478736a5a2d7818d5dd3a28de969b22d7818d348c37002ca89de06353a349ab7a5a2d7818d4e8c77a6e968b5e06353a349ebc8b5e0635774e8d27ab6968b5e06356c4e9e968b5e06353a404a37002968b5e0635644e9a968b5e06353a348597a5a2d7818d4e8d2169e968b5e06353a1cc457
  | 6, 1, 7 => 0xa5a528b5e06356c4e9e968b5e0635614e8d27a5a2d7818d4e8fc349eada5a2d7818d4e91e7a5a6c8b5e063571349ecaa5a2d7818d4e8d27b2a9689de06353a349e968b61e7818d4e8a37002968b5e0634d2049800b3a968b5e06353a6ab6968b5e074d8d4e9e9694a2d7818d5ed3a7ad6968b5e06353a349e99a5a2d7818d4e8d27a5a2d7818d4e8a3185e968b5e06353a348707
  | 6, 1, 8 => 0xa5a2d7818d4e8d22d1c00a59e06353a1cc226002ada5a2d7818d155a968b5e06353a348577a5a2d7818d4e8d22b5e968b5e06353a28c8e7a5a2d86de06353a349e968b5e06c58d4e8d27aa6968b5e06353a349e968b5e06353a348387ae6968b5e06353a349e969b22d781ad634d27a5a2d7818d4e88e155eada5a528b5e06353a7a5a2d781ca6353a1cde968b5e06353a420d27
  | 6, 1, 9 => 0x296a25ca6353a349a969b22d781c4634d27002968b5e034855115a968e62d7818d4e8737a5a2d835e06353a349e968b5e06353a348887002968b58d4e8730cda968b5e06353a454737a5a528b5e074d8d4e9e969b22d89de0634d27a5a2d7818d4fd3a349e969d62d89de04e8d27a5a6c8b5fa7818d349e968b5e06353a3481e7a5a2d781ab6353a349e968b5e06353a3486b7
  | 6, 1, 10 => 0xa5a2d7818d4e8d2151e968b5e06353a348667b2a969b1e06353a349e96a062d7818d4e8d27a5a2d7818d4e8d2121e968c62d7818d4e8d27a5a2d861e06353a349e9697e2d89de0634d27a5a87781d36353a349c008b5e06353a3480f6a5a2d7818d4e8a3115e968b61a781d34e8d27a5a5291a2d7818d4e9e968b5e0635674e8d27a5a528b5e06353a479e968b5e068d8d4e8a37
  | 6, 1, 11 => 0xa5a6f94a2d7818d4e9c00a5a6c8b5e0634616a5a798b5e06353a349e968b5e06353a348347a5a2d7818d4e8d203dc00a598d4e8d20cc226a5a2d7818d4e8d2015e968b6057818d4e8d27002968b5e06353a465800a5a2d8358d430d26a5a8c94a2d7818d4e9ecaa5a897818d4e8d27ade968b5e06353a239e968b61e6353a348a37002968b5e06353a16d800a5a528b5e0634556
  | 6, 1, 12 => 0x2968b5e06353a349800a8e968b5e06353a6a5a798b5e05dd3a349ebea5a6c8b5e0634d27002968b5e06353a191ac4a5a2d7818d4e88e7a5a2d781ca6353a28de96a266c8b5e0634d27a5a2d7818d4e8c31cdeb9ab6968b5e06353a7a5a2d7818d5d93a349c00a5a2d835e0634736afa968b5e06352c349ecaab6968b5e06353a7a5a2d7818d5bd3a349e968b5e06353a348277
  | 6, 1, 13 => 0xab6968b60d7818d4e9e968b5e06353a4048e7a5a2d7818d4e8d2025e968b6267818d4e8d27a5a2d8ade06353a349c00a59e06353a28c226a5a2f8b5e06353a349e968b5e06353a348ce7a5a2d7818d4e8d20d9e969662d7818d4e8d27002969b22d7818d239a968b5e06353a430d27002968b5e06b53a239800a5a2d781ce6353a6b12968b5e06353a32de968b5e06353a348507
  | 6, 1, 14 => 0xa5a2d7818d4e8731b5e968b5e06b58d4e8737a9a968b5e06353a28dc00002968b5e0635275a5a798b61e7813a349e968b5e07618d4e8d27a5a2d7818d5dd3a239c00a5a2d6353a28c336a5a2d85de06353a349e968b5e06353a3fcd27a5a2d7818d4e91528deb78b5e06353a478d27b2a9694a2d7818d4e9e968b5e0635714e8737002968b5e06353a175a968b5e06353a3481a7
  | 6, 1, 15 => 0xb122d781d36353a349c00a5a2d7818d4e8686a5a2d829e06353a349e968b5fa7818d4e8737a5a2d7818d6013a349c00a5a2d7818d4e8176002968b61e5c53a349ac4a5a2d8798d4e8d27a5a918b5e06353a349c00a5a2d781a66353a6a5a7c8b5e06353a349e968b5e06353a238617a5a2d7818d4e8a3219ebea5a2d781c44e8d27002ad8b5e06353a03da968b5e07658d4e8d27
  | 6, 2, 0 => 0xa5a2d7818d4e88e195eada5a6c8b5e0634d27a5a2d781ae6353a349e968b5e07118d4e8737a5a528b60d7818d4e9e969b22d7818d5b0d27ab6969e62d7818d4e9e968b5e06353a348257a5a728b5e06353a349e968b5fe7818d4e8d27ab6968b5e06353a03de968b5e06353a448d27a5a2d89de06353a1cdeada5a2d7818d4e80570022d7813a3484503da968b61e7818d4e88e7
  | 6, 2, 1 => 0xa5a2d885e06353a349c00a5a777818d4e8d26a5a2d7818d4e8d204de968b5e06353a348227002ada5a2d7818d4e9a968b5e06353a3b4457a5a6c8b5e074d8d349e968b5e06353a30ca37a5a2d7818d51d3a349e968b5e06353a348337a5a2d7818d4e8a3281c0094a2d7818d4e80f6002968b5f77818d4e9800a5a2d7818d5ed3a6a5a2d7818d4e927349e968b5e06798d4e8d27
  | 6, 2, 2 => 0xa5a2d7818d5c53a28de969b22d7818d4e8737002967818d34822069a968b5e06353a348b27002968b5e04e8d2115a968b5f17818d4e8d27a5a6c94a2d7818d349e968b5e06353a238457a5a7994a2d7818d4e9c00a5a2d7818d4e8e46a5a2d7818d4e8d21cde9694a2d7818d4e80f7a5a2d781ba63577349e969b22d7818d478d27ab6968b5e06353a431e968b5e06353a348b57
  | 6, 2, 3 => 0xa5a2d781986353a1cde968b5e06356d4e8d27a5a777818d6013a349e9694a2d7818d4e90c7a5a2d781a86353a349c00a59e06353a184226a5a6f9b22d7818d349eada5a2d7818d6013a7a5a2d7818d4e82205dc00a5a528b5e06353a60029690e2d7818d4e9800b0a2d7818d4e8d26afa968b5e06353a1cdebba5a2d7818d4e8d27a5a2d781ad6353a28de96a262d7818d4e8737
  | 6, 2, 4 => 0xa5a2d781ca6353a239e968b5e06353a3489d7b0a968b5e06353a349e968b5e06e98d4e8d27002968fe2d7818d4e9800a5a2d6353a18433600296a1de06353a349a968b6277818d4e8a37002968b61a7813a349a968b5e06356a4e8d27a5a2d7818d4e8731a1e968b5e77818d4e8d27a5a2d825e074d8d349e968b5fa7818d4e8a37a5a2d781c14e91e349ecab122d7818d4e8d27
  | 6, 2, 5 => 0xab6968b5e06353a089e9694a2d7818d6013a7a5a2d7818d4e8f8349e968b5e06353a3482d7002967818d4e88e089aada5a2d7818d4e8337a5a6c8b5e06353a2e9c00a5a6c7818d454d26a5a7c94a2d7818d4e9e9696a2d7818d4e8d27a5a2d7818d4e8d2041e968b5e06353a348037a5a2d7818d4e8d22e9e968b60d7818d4e8ad7a5a2d781c46353a28deada5a2d7818d4e9277
  | 6, 2, 6 => 0x2ada5a2d7813a115a968b5e06353a348a37a5a858b5e06353a349e968b5e06353a238867a5a2d7818d4e8a3191ec7a5a2d7818d4e8d27ab6968b5e06353a1cde968b5e06353a348557002968b58d4e88e0cda968b5e06356c4e8737a5a2d7818d4e915239e968b5e06353a390337b2a969b22d7818d349eada5a2d7818d4e8b57a5a658b5e06353a349e968b5e06353a348207
  | 6, 2, 7 => 0xa5a528b5e06353a2d5ebea5a2d7818d4e8a37a5a6c8b60d7818d349e968b5e06353a348587a5a528b5e06353a04de9694a2d7818d4e8227a5a858b6276353a349e96a262d7818d4e8a37a5a2d781d36353a1cde9694a2d7818d4e8337a5a2d7e98d4e8d228de968b5e06353a3485e7a5a6c8b5e06353a28de968b5e066d8d4e8d27a5a2d781d66353a349ea0a5a2d7818d4e8d27
  | 6, 2, 8 => 0xade968b5e06353a349e96a066c8b5e0634d27a5a2d8298d4e91e349e968b5e06353a4306b70029694a2d7813a115a968b5e06a98d4e8d270026c8b5e0634d203d800a5a2d7818d4e86b6a5a2d7818d4e8d2031c00a5a2d7818d4e8ad6a5a528b5e06353a1cde968b5e0635684e8d27b2a969e5e06353a349c00a5a2d781c0634d26a5a338b5e06353a349e968b5e06353a478737
  | 6, 2, 9 => 0xa5a2d781c063580349e968b5e06353a3480d7002968b6157813a349a969e66c8b5e0634d27a5a2d7818d4e8d20c1e9691e2d89de06353a7a5a2d7818d4e8d231dc00a5a2d781c4404d26a5a6c8b5e0634d203de968b5e06353a3483f7a5a2d7818d4e8d2049e968b5e06353a35cd27a5a2d781c46350c349ec0a5a2d7818d4e8d27a5a2d7818d4e8c3239c00a5a2d7818d1cc556
  | 6, 2, 10 => 0xa5a2d7818d5b13a28de968b5f07818d4e88e7a5a2d781da6353a349e968b5e06353a348637002968b61e6353a28da968b5e0635714e88e7a5a2d7818d4e8d2011c008b5e06353a03c096a5a2d8a5e06353a349eada5a2d7818d4e8557ab62d7818d4e8d230dc00a5a2d7818d4b0d26002968b5e06353a199a968b5f3781ca6353a7a5a527818d4e8d22d5c00a5a328b5e0634d26
  | 6, 2, 11 => 0xa5a6c8b5e06350c349c00a5a2d86d8d4e8d26002968b58d348550cd800a5a6c8b5e0634d26a5a2d7818d4e8d2099e968b5e06353a1cc707ab6968b5e07598d4e9c00a5a758b5e04e8d26a5a2d7818d5593a239e968b5e06b58d4e88e7002968b5e06353a015aada5a2d7818d4e8a37a5a2d7818d4e8d2189e968b5e0635624e8d27b12968b5e06353a349c00a59e0634d2154226
  | 6, 2, 12 => 0xa5a528b5e06353a155c00a5a2d7818d3e05560029697e2d7818d349a968b5e06f58d4e8d27a5a308b5e06353a349e9691e2d7818d4e8d27a5a2d7818d5dd3a349e968b5e074d8d4e8a37a5a2d89de06353a239ecaa5a2d7818d4e8737a5a2d7818d5fd3a349e968b5e06f18d4e8d27a5a2d7e9e06353a239e968b5e06353a03c097a5a2d7818d4e901349e968b5e06353a348377
  | 6, 2, 13 => 0x2968b5e06353a025800a5a2d80de0634d26b02ada5a2d7818d4e9e968b5e06353a1cc6b7a5a919b22d7818d349eb7ab6968b5e06353a7a5a2d7818d6153a349e9694a2d7818d4e8a37a5a438b5e06353a28de968b61e635714e8d27a5a2d7818d4e8d2185e968b60d6353a430d27a5a2d7818d5913a455e968b5e06353a3f4d27a5a2d7818d4e91e28de968b5e07118d4e88e7
  | 6, 2, 14 => 0xa5a657818d4e91e349e968b5e06353a348657002968b6097818d349a968b5e06998d5dd3a7a5a2d835e06353a1cde968b5e06353a470d27a5a2d7818d4e9011a1e968b5e06418d4e8d27a5a2d7818d4e8ed349e968b61b635804e8d27a5a2d781c4634d21cde969c62d7818d4e8d27002968b5e0634a3155a969b22d7818d600d27002968b5e07053a349a968b61e7818d4e8d27
  | 6, 2, 15 => 0xa5a6c8b5e06353a239ec4a5a898b58d4e8d27002969e5e05dd3a349ac4ab6968b5e06353a7a5a2d7818d4e8d232dc008b5e06353a1cc0f6a5a2d7818d4e8d2139e968b5e06353a348527afa969e62d7813a349e968b5e06353a3488e7b26968b5e06353a349ea3a5a2d7818d4e88e7a5a2d879e04e901349e968b5e06398d4e8d27a5a2d7818f6353a349e968b5e06353a348bd7
  | 6, 3, 0 => 0xa5a2d849e06353a349e969b22d7818d348b57a5a2d781a36353a349ebea5a2d7818d4e88e7a5a2d7818d4e8d2325e969b22d7818d348227002ada5a6c8b5e0635a968b5e06353a3483c7b3e968b5e06353a349e968b5eb7818d4e8d27a5a898b5e06353a239e969b22d7818d348337a5a2d781a96353a349eb7a5a528b5e06353a7a5a2d7818d50d3a349e968b5e06353a1cc667
  | 6, 3, 1 => 0x2be8b5e06013a349acaa5a2d7818d4e8a37a5a2d7818d4e88e1a1c00a5a6c8b5e0348456a5a2d7818d5c53a219c007818d4e8d20880f6ab6968b5e0635774e9c00a5a2d7818d4c0d26a5a2d7818d4e8d2045e969b22d7818d348737a5a2d7e1e06353a349e969e62d7818d4e8737a5a2d7818d4e8d2115c00a5a2d7818d4e9276ab6968b5e06353a405e968b5e06353a1cc0f7
  | 6, 3, 2 => 0x2968b5e0635614e8a37002968b5e06353a04dabea5a2d7818d4e8c97
  | 7, 0, 0 => 0xafa968b5e06353a349e96a262d7818d4e8d27a5a6c8b5e06353a349c00a5a2d7818d4e8616a5a2d781c46353a349e968b6277818d4e8d27a5a2d7e9e06353a349e968b5e06b58d4e8d27a5a2d7818d5c53a349e968b5e06353a348c37002968b5e06353a28d800a5a2d6353a348336a5a2d7818d4e915349c00a59e06353a348226a5a2d781ca6353a349c00a5a2d7818d4e8736
  | 7, 0, 1 => 0xa5a2d7818d4e8d20cde968b5e0635804e8d27a5a2d7818d4e90c349c00a5a2d7818d4e8d26a5a798b5e06353a349e968b5e06353a3480f70022d7818d4e8d203da968b60d7818d4e8d27b2a968b5e06353a349c00a5a2d7818d348556a5a528b5e06353a349e968b5e06353a478d27a5a2d781d36353a349eada5a2d7818d4e8d27a5a2d7818d5b13a349c00a5a2d7818d4e88e6
  | 7, 0, 2 => 0xa5a2d7818d4e8d2239e968b61e7818d4e8d27a5a2d7818d4e8d2185e968b5e0635774e8d27a5a2d7818d4e901349c00a5a6c8b5e0634d26b12968b5e06353a349eb7a5a2d7818d4e8d27a5a2d7818d4e8d228de968b5e06353a3485570029694a2d7818d4e9800a5a2d7813a348456a5a2d7818d4e8d21cde968b5e06353a348b57a5a2d7818d4e8d2089c00ab6968b5e06353a6
  | 7, 0, 3 => 0x2968b5e06353a348457
  | 8, 0, 0 => 0xa5a2d7818d4e8d26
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
  | 0, 0 => 0x1c0073000e0000e0702001c7e3198cd0003f1f0783c00fff00ff80300fff00007ff00000fffffff000001ce6732
  | 0, 1 => 0xffffffffff00fff1ce673200fff000000000000ffff80000000ff007fc00fc0e0f87c300e381ce6732000001ce6000
  | 0, 2 => 0xf00001ce6732000001ce6000000001c007300000000e07020f000e3198cdff0001f0783cff00000ff803ff00000007ff
  | 0, 3 => 0xffff80000000ffff80000000ff007fc00000ff007fc00fc0e0f87c300000e0f87c30000000e0702f0e381ce6732
  | 0, 4 => 0xf0e3800007320f1c700000cdff03f000003cfffff0000003ffffffffffffff000fffffffff0001ce6732ff0000000000
  | 0, 5 => 0xff007fc00000ff007fc0000000007fc00fc0e0f87c300fc0e0f87c300fc000007c3f0e381ce6732f0e381ce6732
  | 0, 6 => 0xff03f0007800ffffffffffffff0000000000fffffffffffffffff00007ffff000000000000fff000000000fff0000000
  | 0, 7 => 0xff80000fc0e0f87c300fc0e0f87c300fc000f8003f0e381ce6732f0e381ce6732f0e3800e60020f1c70019801
  | 0, 8 => 0xff0000000000fffffffffffffffff00ff803ff000000000000fff000000000fff000000000000ffff80000000ffff800
  | 0, 9 => 0xff007fc000001f0003cf00381ce6732f0e381ce6732f00381c060300f007030180cfffff00fffffffffffffffff
  | 0, 10 => 0xffffffffffffff1ffff1f8fdff03f1f0783cff000000000000fff00000000003f000000000000ffff800000001f07800
  | 0, 11 => 0x1c7000000000000e31980000000e3000cc001c0e0f87c3001c0e0180c1fffff1fff83ffffff1f07fffff03ffffffff
  | 0, 12 => 0xff1ffff1f8fdfffffe3ff8cffffffe319fffff1c7fffffff0fffffffffff0f1c7e3198cd0f0000000000
  | 0, 13 => 0xe0000e000000e00000070000e0000000000000000e07000000000e00000000000007fc00fc000007c3000000000700
  | 0, 14 => 0xf0e001ce673200e0000f870300e0000e07c300e381ce673200e0000e07020000000e0000000000000700000000000000
  | 0, 15 => 0xf0e3800e6702fffff00e07ff00fc000e07c300e0000e0702f0e3800e073200fc000e070300e00e0f87c300e0000e0702
  | 1, 0 => 0x1c00700000001c00000fffff00fff030000000ff80000fc000f87c300fc000f870300e0000e070200fc000f8003
  | 1, 1 => 0xe381ce6732000001c00730000001c00000000000000700000000000000000001c00000000000000700000000000000
  | 1, 2 => 0x1ce073000e001ce0702000001ce0000f00381c06730fffff1c007ff000001c007fcf0e381c00732f00001ce6732
  | 1, 3 => 0x1c000000000000e000000000000000000e001ce0732000001c0073000e0000e070200e001c0073000e0000e0702
  | 1, 4 => 0xf00381ce6030f0e381ce6002f00001ce673200e381ce6732000001ce6000000001c000000000000e0000000000000000
  | 1, 5 => 0x1ce6000000001c0073000e001ce6702000001ce600000e0000e070200e001ce600000e0000e0702000001ce6700
  | 1, 6 => 0xe38000070000e381ce673200e38000000000000000000000e001ce6732000001ce6730000001ce6000000001c00730
  | 1, 7 => 0x1ce600000e381ce073200e381c00730000001c0073000e381c0000000e3800e070200e0000e070200e3800e0000
  | 1, 8 => 0xf0e0000e0702f000000e0000f00000000700f00001ce6732f0000000000000e381ce673000e381ce670200e381ce6000
  | 1, 9 => 0xf0e3800e0702f0e380000000f00001ce6730f0e001ce6702f00001ce6000f0e001ce0732f00001c00730f00001c00000
  | 1, 10 => 0xf0fffffffffff0fff1ce6732f0e3f1fe7f3ef0fff1cfff33f0fff1ce67fff0e381ce6732f0e381ce6000f0e381c00730
  | 1, 11 => 0xf0ff81ce67f3ffe3f1ce673efffff1ce6733ffe38fffffffffe381ce6732ffe381fe7f3effe381cfff33ffe381ce67ff
  | 1, 12 => 0x1cff800f0ff81cfe733ffe3f1ce7f32fffff1ce67ffffe381ce6732f0fff1ce673200fff00e07c3f0e381ce67fe
  | 1, 13 => 0x1f0073cfffff1cffffffffff1cfff33ffe381ce6732f0fff1ce673200fff00f8703f0e381cfff32fffff1cff803
  | 1, 14 => 0xffe381ce6732f0e3f1ce6732f0e381fe7f32ff03f1fe783c000001fe7800f0e381fe673eff03f1f07f3c000001f007fc
  | 1, 15 => 0x70000000000000000000e000000fffff1ffff3f000001fff800fffff1fe7fffffe3f1fe7f3e
  | 2, 0 => 0xe00e0e07c200e0000e070200e0000e070200000e0007fc00fc0e0007c300000e0f87c300000e0007c0000000000700
  | 2, 1 => 0xe0000e070200fc0e0f800300000e0f87c300000e0f80000000000e00000000000000000000000e0000000000000000
  | 2, 2 => 0xfc000e000000fc0000070000fc0000000000e00000000000000000000000000e0f87c000e00e0f870200e0000e0702
  | 2, 3 => 0xe070200000000000000fc0e0f800000fc0e0007c000fc000f870300fc000e07c300fc000e070200e0000e0702
  | 2, 4 => 0xe0000e070200e0000e000000e0000007000000000e07000000000e000000000000070000000000000000000e0f87c3
  | 2, 5 => 0xe000000e00e0e07c200e0000e070200000e0007c000000000070000000e00000000fc000f870300fc000e07c3
  | 2, 6 => 0xfc000e070200fc000e000000fc0000070000fc0000000000000e0f87c000e00e0f870200e0000e070200000e0f8000
  | 2, 7 => 0xffffffffff00fffe0f87c300fc7e3f9fcf00fffe0fffc300fffe0f87ff00fc0e0f87c300fc0e0f800000fc0e0007c0
  | 2, 8 => 0xfffffe0fffc300fffe0f87c300fc0e0fffc300000e0ff800fffffe0f87ff00fffe0f87c300fc0e0f87fffffc0fffffff
  | 2, 9 => 0xf0e381ce673200000fc007f0000001c00730000001c007300ffc7e3f9fcf00fc7e0f87c300fc0e3f9fc300fc0e3f87cf
  | 2, 10 => 0x1ce600000fc0fcf87f300fc0e0f87c3000001c0073000fc0e0f87c300fc01c00730f0e38fce67f2f0e381ce6732
  | 2, 11 => 0x1ce600000fc0e0f87c300fc01ce6000f0e38fcfe732f0e381ce6732f0e381ce673200000fcfe000000001ce6000
  | 2, 12 => 0xff8e0f87c300fc0e0f87c300e3800e0702f0ff81ce6732f0e381ce673200ff8000000000fc0fcfe7c300fc0e0f87c3
  | 2, 13 => 0x1c00000000000000000f0ff8fcfe7f3f0ff81ce6732f0fc0e0f87c3f0e381ce6732f00000000000
  | 2, 14 => 0xff007c000000ff00730000001c00730000001c0073000000ff00000000001c00000
  | 2, 15 => 0xff0000000000e0007c0000001f0073c000001c007fc000001c00730000001c00730000001c00000000000000700
  | 3, 0 => 0xff0000000000e0007c0000001c007fc000001c00730000001c00000000000000700000000000000
  | 3, 1 => 0xff000fffffff00ffffffffff00000ff007fc00000ff0000000000e0007c0000001c00730000001c00000000000000700
  | 3, 2 => 0xff007fc00e0000e070200e0000e07020f1c7ff19ffd00000ff19ffcff03fff07ffc00000ff07ffcfffffff007ff
  | 3, 3 => 0x1ce6000f0e38ffe6732f0e381ce6732f0e381ce673200000ffe6000000001ce6000000001ce600000e00ffe07fe
  | 3, 4 => 0xff007fcf0e381ce6732f0e381ce673200e38000000000000ffe67fc00000ff007fc000001ce600000000ff007fc
  | 3, 5 => 0xfc0e0f87c300000fff8000f0e38ffe67fef0e381ce6732f0000ff007fcf0e381ce6732f0000000000000e38ff007fc
  | 3, 6 => 0xe0000e070200fc01ce073200fc0000000000000fff87fc00000ff007fc00000ff007fc00fc0fff87c300fc0e0f87c3
  | 3, 7 => 0xe001ce073200e0000e070200000000000000fc0ff007fc00000ff007fc00fc0e0f87c300e0000e070200fc0e0f87c3
  | 3, 8 => 0xf0e381ce673200ff8e0f87c3f0ff81ce673200fc0fff87ff00fc0e0f87c300e00ffe07fe00000ff007fc00fc0e0f87c3
  | 3, 9 => 0x1cff800000001ce6000000001ce6000000001c000000000000e0000000000000000000000000000f0ff8fffe7ff
  | 3, 10 => 0x1cff800000001ce6000000001c000000000000e000000000000000000000ff0000000000e0f8000000001fe7800
  | 3, 11 => 0xff0000000000e0f8000000001ce6000000001c000000000000e000000000000000000000ff0000000000e0f8000
  | 3, 12 => 0xf1c7ffff8cd00000ffff8ccff03fffff83c00000ffff83cfffffffff803ff000fffffff00ffffffffff00000ffff800
  | 3, 13 => 0xffff800000001c0073000000ffff800000001c0073000e00fffff0200000ffff80000e0000e070200e0000e0702
  | 3, 14 => 0xf0e381ce6732f0000000000000e38ffff80000000ffff800f0e381ce6732f0e381ce673200e38000000000000fffff30
  | 3, 15 => 0xfc01ce670200fc0000000000000fffffc000000ffff80000000ffff800f0e38fffff32f0e381ce6732f0000ffff800
  | 4, 0 => 0xe0000e070200000000000000fc0ffff80000000ffff80000fc0e0f87c300e0000e070200fc0e0f87c300e0000e0702
  | 4, 1 => 0xff8e0f87c3f0ff81ce673200fc0fffffc300fc0e0f87c300e00fffff0200000ffff80000fc0e0f87c300e001ce6702
  | 4, 2 => 0xffff80000000ffff80000000ff007fc00000ff007fc000001ce6730000000000000f0ff8ffffff3f0e381ce6732
  | 4, 3 => 0xf0e381ce673200000ffffffc00000ffff80000000ff007fc00000ffff80000000ff007fc000001ce6730000000000000
  | 4, 4 => 0xfc0fffffff00000ffff80000000ff007fc00fc0e0f87c300fc0e0f87c3f0e38ffffffef0e381ce6732
  | 4, 5 => 0xffffffffff00fff1ce673200fff000000000000000000000000000000000000000000000fc0000000000e380000000
  | 4, 6 => 0xe0000e070200fff00e000000fff000070000fff00000000ffffe3198cdfffff1f0783cfffff00ff803fffff00007ff
  | 4, 7 => 0xfff1c0073000fff0000000000001c0073000fff1c0000000fff00f870300fff00e07c300fff00e070200fff0000000
  | 4, 8 => 0xf0e381ce6732f0000000000000fff1ce673000fff1ce670200fff1ce600000fff0000000000001ce600000fff1ce0732
  | 4, 9 => 0xf0fff00e0702f0fff0000000f0e381ce6732f00001ce6000f0e381ce6732f00001c00730f0ff81ce6732f0fc000e0702
  | 4, 10 => 0xfffe0007c000fff0000000fffff1fe7f3efffff1cfff33fffff1ce67fff0fff1ce6732f0fff1ce6000f0fff1c00730
  | 4, 11 => 0xfc0e0f87c300e3800e07020000000e000000000000070000e0000e070200000000000000fffe0f800000fff0000000
  | 4, 12 => 0xfff000070000fff000000000fff000000000fc0e0f87c300000e0f800000fc0e0f87c300000e0007c000ff8e0f87c3
  | 4, 13 => 0xf0ffffcfe7f3f0fff1ce6732f0e381ce673200fffe0f87c300fffe0f800000fffe0007c000fff00e070200fff00e0000
  | 4, 14 => 0xfff000000000000ff007fc00000ff007fc000001c0073000e381c0073000000000000000fffff0000000fff0000000
  | 4, 15 => 0xfff000000000000ff007fc00fc0e0f87c3f0fffffe67fef0fff1ce6732f0e381ce673200fffff007fc00fff1c00730
  | 5, 0 => 0xfff000000000000ffff80000000ffff800000001ce600000e381ce600000000000000000ffffff87ff00fffe0f87c3
  | 5, 1 => 0xfff000000000000ffff80000fc0e0f87c3f0ffffffff32f0fff1ce6732f0e381ce673200fffffff80000fff1ce6000
  | 5, 2 => 0xff0001ce6732ff000000000000fffffffffc00fff000000000000ffff80000000ff007fc00ffffffffc300fffe0f87c3
  | 5, 3 => 0xff00000e0000ff0000000700ff0000000000ff1c7e3198cdff03f1f0783cfffff00ff803fffff00007ffff000fffffff
  | 5, 4 => 0xffe001ce6702ff0001ce6000ff0000000000ffe001ce0732ff0001c00730ff0000000000ff0001c00000ffe0000e0702
  | 5, 5 => 0xfffff1cfff33fffff1ce67ffffe381ce6732ffe381ce6000ffe381c00730ffe3800e0702ffe380000000ff0001ce6730
  | 5, 6 => 0xfffc0e0f87c3fffc000e0702fffc00000000ff000e0f8000ff0000000000ff000e0007c0ff0000000000ffe3f1fe7f3e
  | 5, 7 => 0xffe381ce6732ff000ff007fcff0001c00730ff0000000000ff000ff00000ff0000000000ffff8fcfe7f3ffff81ce6732
  | 5, 8 => 0xfffc0fffffc3ffe38fffff32ffe381ce6732ff000ffff800ff0001ce6000ff0000000000fffc0fff87ffffe38ffe67fe
  | 5, 9 => 0xfffffe0f87c3fffff1ce6732fffff1ce6000fffff1c00730fffff00e0702fffff0000000ff000ffffffcff0000000000
  | 5, 10 => 0xfffffffff800fffffff007fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2082c20310006002460300000c341088440001b090281400492004a800002490000254000002420100000002420100
  | 0, 1 => 0x6db6d6ab54006db6d6ab54006db494aa54004926d6a900002496d20354006c06468340006182c62310004102c62100
  | 0, 2 => 0x7000034a45224000034a41002000034205201000024a05020700082110896600012050285500000950033300000004ab
  | 0, 3 => 0x44492ffff90044000b6b510022249ff207fc22000b6205a8116c0e4f87c311000a4b058311000a4b0583706183ce6732
  | 0, 4 => 0xb0a2800006320b14500000cdaa02d000003c999240000003776dbfffffff77000b6b55ab77000b6b55ab7700092954ab
  | 0, 5 => 0x22249b6207fc222496d207fc2224900006fc11b40a4b07c311fc064687c311b4000006c3f0a2834a4732b0e382c62732
  | 0, 6 => 0xcc0360007800ffb6db6b57ffff92492954abbbfff6d6afffbbb6d00006ffbb92400004ab88fff494aa5488b6d0000254
  | 0, 7 => 0x4449200df80011d80a4f858311fc064f834311d8000d8003f0c3034e6522d0e382ce6312d0c3000c60020d1860019801
  | 0, 8 => 0xff92492954abddfff6dffb57dddb600df803dd924009500388fff494aa5488db6004a80044492b6ff900444926dff900
  | 0, 9 => 0x222497f2037c220091b0003cf00383ca6532e06383c66330e003818060300e007030180cfffff00dfeffffdb6b6ffdab
  | 0, 10 => 0xee6ff7f6fb7cee0ff5b0f87cee03f1b0783cee0241205028886ff494aa548803f0902814444927f6f900440121b07800
  | 0, 11 => 0x81c7410884404082c31980002041c3000cc111c0e4b85c3011c0c0180c1ffdbf1bdf83fffb7f1b07effff03fbfb7dbf
  | 0, 12 => 0x2420100ef1ffdb1f8fddfdf7c3df8cfbfbefc319eff7f1c7f7bddef0f7dfef7bbdd0f1c7c3198cd0f1048211089
  | 0, 13 => 0xe0024e030000e00246070000e0000402000060024e07000040024e01002224924207fc11b4024207c3002002420700
  | 0, 14 => 0x70e0034e472211e0024f070311e0024e078310e182ce271210e0024e070210c0024e050210a0024a0702108000080402
  | 0, 15 => 0xd0e3024e6702bbf6d24e07ff11f4024e07c311f0024e0783b0e2824e073211f0024e070311e00a4f078311e00a4f0783
  | 1, 0 => 0x2003c20700000003c20100ddfb624fff034449224ff90011fc024f87c311f8024f870311f0024f070311d8024f8103
  | 1, 1 => 0x206183c62730202083c20730200003c20520202003420720200001000420002083c20310002082c20710002080800210
  | 1, 2 => 0x206083ce073010e003ce0702004003ce0100e02383c26730bbb6d3c207ff222493c207fcb0a283c20732702083ca4732
  | 1, 3 => 0x4103c62100004102ce210000410084200030e083ce073230a083ca073230e0034e072220e083c6073010e082ce0712
  | 1, 4 => 0xe04383ce6130d0c303ce6102704103ce6522406183ce6310404103ce6100400003ca41004040034e4100400001084000
  | 1, 5 => 0x406183ce6310206183c6273050e103ce670250c103ce650250e0034e470240e103ce630010e102ce2702406103ce6700
  | 1, 6 => 0x80e382c6271080e382c6231080e38084221080820000000070e183ce6732606183ce6730604103ce6520602083ca4730
  | 1, 7 => 0xc0c303ce6100b0e383ce2732a0e383c62730a0a283c2073080e383c6231090e382ce271290e2024e070280e382ce2310
  | 1, 8 => 0xf0e2034e4722f0c2034e4522f0a2034a4722f082034a4522f08201084422e0e383ce6730d0e383ce6712c0e383ce6310
  | 1, 9 => 0xf0e383ce6732f0e3818c6632f0e383ce6732f0e303ce6722f0c303ce6522f0e283ce4732f0a283ca4732f08203ca4522
  | 1, 10 => 0xf0efb7deef76f0efb7deef76f0e3b3de6f36f0eba3ceef32f0e793ce6776f0e383ce6732f0e383ce6732f0e383ce6732
  | 1, 11 => 0xf1f783ce67f3fae3d3ce673ef9f3c3ce6733f7e38bef77bbf7e38bef77bbf6e383ee773af5e383cf7733f3e383ce67bb
  | 1, 12 => 0x444923cff900f1fb83cfe733fce3e3ce7f32fbf7d3ce67fffbf3c3ce67bbf8f7d3ce677699f7d2ce27d7f2e793ce67fe
  | 1, 13 => 0x222093f2073cfffff3cffffffdfbe3cfff33fdf3c3cf7733f8fbe3ceef3299fbe2cfaf13f4eba3cfff32dddb63cff903
  | 1, 14 => 0xfee3c3ee773af8e3f3de6f36f4e3a3fe7f32ee43f3fe793c444123fe7900f2e393fe673eee23f3f27f3c222493f207fc
  | 1, 15 => 0x800048000240642074000240400024000000e420100fffbf3ffff3f444923fff900fff7f3fe7ffffee3f3fe7f3e
  | 2, 0 => 0x10e40e4e07c210e00a4e078210e4064e074222249e4207fc11b40e4207c311240e4b07c300240e4207c000200a420780
  | 2, 1 => 0x10e8064e870211d80e4f810311480e4f858300480e4f810000400a4f01000000080900000048064e8100004804048000
  | 2, 2 => 0xfc064e834000fc0646874000fc0404824000f000040200009000000000006c0e4f87c010e80e4f870210e00a4f0702
  | 2, 3 => 0x11900a4b058311900809048300fc0e4f834000fc0e4687c011fc064f874311fc064e87c310fc064e874210f0024e0702
  | 2, 4 => 0x11f00a4f078311f00a4f078311f00a4f078311f00a4f078311d00a4f058311b00a4b078311900a4b058311900a4b0583
  | 2, 5 => 0x11d80e4f858311f40e4f07c311f40e4f07c311b40e4b07c311b40e4b07c311900e4b058311f80a4f878311f40a4f07c3
  | 2, 6 => 0x11fc0e4f87c311fc0e4f87c311fc0e4f87c311fc0c0d86c311fc0e4f87c311f80e4f878311f80e4f878311d80e4f8583
  | 2, 7 => 0x11fdbedfafd711fdbedfafd711fc3e5f8fc711fd2e4fafc311fc9e4f87d711fc0e4f87c311fc0e4f87c311fc0e4f87c3
  | 2, 8 => 0xddff6e4fffc399ff6e4fafc355fd2e4fffc344492e4ff900bbfede4f87ff99fede4f87d733fc9e4f87ff77fc0f6fd7eb
  | 2, 9 => 0xf0e787ce677220248fc207f020208bc207b0202487c207701ffc7e7f9fcf19fc7e5f8fc715fc2e7f9fc313fc1e7f87cf
  | 2, 10 => 0x404907cee10031fc8fcf87f331fc0f4f87e331b08bcb07b311fc8ecf87d320fc87c68770f0e78fce67f2f0e38bce67b2
  | 2, 11 => 0x51d10bcf658311fd0ecfa7c340fd07cee340f0eb8fcfe732f0e38bcf6732f0eb87cee73240490fcfe10040410bcf6100
  | 2, 12 => 0x91ff8ecfa7d391fe0e4f87c391f38acf2793f0ff87cee772f0f383ce673280ff8484a25051fd0fcfe7c351fc0f4fc7c3
  | 2, 13 => 0x9200000000007d20100000004900000f1ff8fcfe7f3f1ff8fcfe7f3f1fe0f4fc7e3f1f38bcf67b3f192090944a3
  | 2, 14 => 0x249490025400000000000000240ff207c020208ff2073020208be20730202087d2073000000ff2010000000be20100
  | 2, 15 => 0x249ff2035400249ed207d4222497f2077c222497d207fc202497d20774202083c20730002497d20354002496d20754
  | 3, 0 => 0x22249db006fc22000ff205a822240f6207e822249be207fc22208be207b822000be205a822200b6207a82200092004a8
  | 3, 1 => 0x77249ffb57ff226dbff6affc22249ff207fc22249ff207fc22249ff207fc22249ff207fc22249ff207fc22249ff207fc
  | 3, 2 => 0x32a49ffa07fe32e00b6e07aa10e496de07562f3cfff39ffd262cbff39ffcee27fff27ffc6625bff27ffcbbb6dff207ff
  | 3, 3 => 0x406597de6354f0e38ffe6732f0e38bee6732f0e387de673240410ffe610040410bee6100404107de610032e49ffe07fe
  | 3, 4 => 0xa2a69ff207fcf0e797de6776f0e383ce673280e79494225462659ffe67fc62249ffa47fc62410bee65a822659ff627fc
  | 3, 5 => 0x11fc0edf87c300480fff8100f2e79ffe67fef2e79ffe67fef2a69ffa47fef2e38bee67baf282092844aaa2e79ff627fc
  | 3, 6 => 0x11f08acf079330fc97de877600fc94948254226c9fff87fc22249ffb07fc226c9ff687fc11fc0fff87c311fc0f6f87c3
  | 3, 7 => 0x33f08bef07bb33f00b6f07ab3390092904ab22fc9ff687fc22b49ff207fc11fc9edf87d711f49edf07d711fc0e4f87c3
  | 3, 8 => 0xf3f38bef67bb91ff9edfa7d7f0ff97dee77633fc9fff87ff33fc9fff87ff33f49fff07ff33b49ffb07ff33fc0f6f87eb
  | 3, 9 => 0x444927dff900404927dee900404103ce6100004927d6a900004926dea90000492494a800000000000000f3ff9fffe7ff
  | 3, 10 => 0x44492beff90044410bef710044000beb510044400b6f510044000929500000492ff6a90000492edfa900444927fef900
  | 3, 11 => 0x44492ffff90044492ffff90044492ffff90044492ffff90044492ffff90044492dbdf80044000ffb510044480f6fd100
  | 3, 12 => 0x4f5d7ffff9cd464d3ffff9ccee4bfffff93c6649bffff93cdddb6ffff90377492ffffdab446dbffffb5444492ffff900
  | 3, 13 => 0x64492ffffd2064208beb57304469affffb102069a7d6af3054e92fffff0254c92ffffd0254e00b6f570210e926deaf02
  | 3, 14 => 0xf4e38bef7732f48209295422c4ebaffffb10c4cb2ffff900f0eba7deef32f0e383ce673280eba494aa106469afffff30
  | 3, 15 => 0x50fd27deef4200fd2494aa40446d2fffffc044492ffffd80446d2ffffb40f4ebafffff32f4ebafffff32f4cb2ffffd22
  | 4, 0 => 0x55f00b6f578355900929548344fd2ffffb4044d92ffff90011fd2edfafc311f92edfaf8311fc0e4f87c311f10acf2783
  | 4, 1 => 0x91ffaedfafd3f0ffa7deef7255fd2fffffc355fd2fffffc355f92fffff8355d92ffffd8355fc0f6fd7c355f10bef7783
  | 4, 2 => 0x446dbffffb5444492ffff900226dbff6affc22249ff207fc606db7deef74006db494aa54f5ffaffffff3f5f38bef77b3
  | 4, 3 => 0xf0efb7deef76666dbffffffc666dbffffffc666dbffffffc66492ffffda866249ffb57fc66618bef77b86600092954a8
  | 4, 4 => 0x88924000000077fdbfffffff77d92ffffdab77b49ffb57ff77fc0f6fd7eb11fdbedfafd7f6efbffffffef6e38bef77ba
  | 4, 5 => 0x88fff6d6ab5488fff6d6ab5488fff494aa5488fff494aa5488db6494a80088b6d490025488fe4404824088f3c0842210
  | 4, 6 => 0x98f2424e070288fff6deab5488fff6d6af5488fff6d6ab548ffffcb5baddeefff5b4fa7cddfff49dfa57bbfff494aeff
  | 4, 7 => 0xa8fff7d6af74a8fff594ae74a8b2c3c2073088fff7d6ab5499fff6dfaf5799fff6deafd798fff6deaf5698fff49cae56
  | 4, 8 => 0xf8f3c3ce6732f89241084422e8fff7deef74d8fff7deef56c8fff7deeb54c8fff59cea54c8d343ce6100b8fff7deaf76
  | 4, 9 => 0xf8fff7deef76f8fff59cee76f8fbe7deef32f8db67deed22f8f7d7de6776f8b6d7da4776f8ffc7cee772f8fe474ec762
  | 4, 10 => 0x88fffed6afd488fffc94aed4fefff7feff7efdfff7dfff77fbfff7deeffff8fff7deef76f8fff7deef76f8fff7deef76
  | 4, 11 => 0x99fe4e4f87c399f3cacf279399d34acf258399b2cacb079399f24a4f078399924809048388fffedfab5488fffc9daa54
  | 4, 12 => 0x99fffedfafd799fffedfafd799fffc9daed799ff6edfafc399db6edfad8399fededf87d799b6dedb07d799ffcecfa7d3
  | 4, 13 => 0xf9ffffdfeff7f9ffffdfeff7f9f3cbcf67b399fffedfafd799fffedfafd799fffedfafd799fffedfafd799fffedfafd7
  | 4, 14 => 0xaafffdb4aefcaafffff6affcaab6dff207fcaab6dff207fcaaf3cbe627b8aa92492004a888fffff6ab5488fffdb4aa54
  | 4, 15 => 0xbbfffdbdaeffbbb6dffb07ffbbfe4f6f87ebfafffffeeffefafffffeeffefaf3cbee67baaafffff6affcaafffff6affc
  | 5, 0 => 0xccfffdbdfa54ccfffffffb54ccdb6ffff900ccdb6ffff900ccf3cbef7310cc9249295000bbffffffafffbbffffffafff
  | 5, 1 => 0xddfffdbdfed7dddb6ffffd83ddfe4f6fd7c3fcffffffff76fcffffffff76fcf3cbef7732ccfffffffb54ccfffffffb54
  | 5, 2 => 0xff924b6b55abff92492954abeefffffffffceefffdbdfefceedb6ffffda8eeb6dffb57fcddffffffffd7ddffffffffd7
  | 5, 3 => 0xffd24b6f55abffb24b6b57abff924b6b55abff9e7d39dcefff93f9b97cbfffdb692dfcabffb6d92956ffff924b6b55ab
  | 5, 4 => 0xfff34bef77abffd34bef75abffd349ad74abfff2cbef57bbffb2cbeb57bbffb2c9a956bbff924beb55abfff24b6f57ab
  | 5, 5 => 0xfffbebefffbbfff7dbef77fffff3cbef77bbfff3cbef77bbfff3cbef77bbfff3cbef77bbfff3c9ad76bbfff3cbef77bb
  | 5, 6 => 0xfffe4f6fd7ebfffe4f6fd7ebfffe4d2dd6ebffda4f6fd5abffda4d2dd4abffb64f6b57ebffb64d2956ebfff3fbff7fbf
  | 5, 7 => 0xfff7dfff77ffffb6dffb57ffffb6dffb57ffffb6ddb956ffff924ffb55abff924db954abffffcfeff7fbffffcfeff7fb
  | 5, 8 => 0xffff6fffffebfffbefffffbbfffbefffffbbffdb6ffffdabffdb6ffffdabffdb6dbdfcabfffedfffd7fffff7dfff77ff
  | 5, 9 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbdfefffffffffffffffffffdbdfeff
  | 5, 10 => 0xffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 722 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 722 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 722 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 722 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 1 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := z2_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 32 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok z3_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c1 : span (Z 3) 6 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 38 → Z 3 i = true := span_ok z3_c1
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 38 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3 : ∀ i, 0 ≤ i → i < 38 → Z 3 i = true := z3_m0_0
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
private theorem z4_c10 : span (Z 4) 12 320 = true := by decide +kernel
private theorem z4_b10 : ∀ i, 320 ≤ i → i < 332 → Z 4 i = true := span_ok z4_c10
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 332 → Z 4 i = true := range_split z4_m0_4 z4_b10
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 332 → Z 4 i = true := range_split z4_m2_0 z4_m1_2
private theorem z4 : ∀ i, 0 ≤ i → i < 332 → Z 4 i = true := z4_m3_0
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
private theorem z5_c37 : span (Z 5) 24 1184 = true := by decide +kernel
private theorem z5_b37 : ∀ i, 1184 ≤ i → i < 1208 → Z 5 i = true := span_ok z5_c37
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
private theorem z5_m0_18 : ∀ i, 1152 ≤ i → i < 1208 → Z 5 i = true := range_split z5_b36 z5_b37
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m0_14 z5_m0_15
private theorem z5_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 5 i = true := range_split z5_m0_16 z5_m0_17
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1208 → Z 5 i = true := range_split z5_m1_8 z5_m0_18
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1208 → Z 5 i = true := range_split z5_m4_0 z5_m2_4
private theorem z5 : ∀ i, 0 ≤ i → i < 1208 → Z 5 i = true := z5_m5_0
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
private theorem z6_c25 : span (Z 6) 3 800 = true := by decide +kernel
private theorem z6_b25 : ∀ i, 800 ≤ i → i < 803 → Z 6 i = true := span_ok z6_c25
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
private theorem z6_m0_12 : ∀ i, 768 ≤ i → i < 803 → Z 6 i = true := range_split z6_b24 z6_b25
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 803 → Z 6 i = true := range_split z6_m2_2 z6_m0_12
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 803 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 803 → Z 6 i = true := z6_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 17 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 49 → Z 7 i = true := span_ok z7_c1
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 49 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7 : ∀ i, 0 ≤ i → i < 49 → Z 7 i = true := z7_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446744060823633920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060823633920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446744060823633920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (15 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (15 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_108532__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446744060823633920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446744060823633920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_108532__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_108532__k10

theorem PEqualNP.Outside.V_meta_108532__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235237570377567898928414720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_108532__k10.Seven.upper, PEqualNP.Outside.V_meta_108532__k10.Seven.lower⟩
