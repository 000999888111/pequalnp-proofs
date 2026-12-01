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

namespace PEqualNP.Outside.V_meta_107915__k10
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
def goal_63 : Nat := 0xfffffe00e0000000fffffe00e0000000fffffe00e0000000fffffe00e0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(9, 41), (10, 42), (11, 43), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 50), (19, 51), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 29), (28, 30), (28, 60), (32, 48), (33, 41), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 41), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [9, 10, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 28, 28, 28, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 40, 40]
def r2sG : List Nat := [41, 42, 43, 44, 29, 45, 30, 46, 31, 47, 48, 49, 50, 51, 52, 29, 53, 30, 54, 31, 55, 56, 29, 57, 30, 58, 31, 59, 29, 30, 60, 48, 41, 49, 42, 50, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 41, 42, 44, 56]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 6
  | 3 => 185
  | 4 => 904
  | 5 => 1620
  | 6 => 786
  | 7 => 49
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xda646b5fa2bb90ed8ed54ab9776f2e705dc18a933c3660ac
  | 3, 0 => 0x47cd1a7c46e199b843736fdb420511fb41d50e1941335dd840862def4028852c3f7632ab3f567c263e4e6fc73c39c1a13b0168b33af2b4bf3a5067b939f0caef3984da6b37be38ca365dced23656eb2a3574ca00346ea147319950602e87b4c52e49b54c2cf9d0772b4100a02abcad032a353cd227432bc725608146221d517421f29ae91f5c16dc1ebbed6b1e4f39941e1ba9691ddf02751ca5a3191c1b86481bdc558d182af67f17ee0eaf1784b9ef15f6602e1576f26d14e98f19147266b1129da15a11fb3f6d11143a6e10c5c4340f98a2d10d6aa2990d073e570c61afdf0bcc60570b175f570af158f3059d09b504a0ab1d049d2e2c048b3be5045878f6
  | 3, 1 => 0xb2777676b17b4e39b1118213afea113daf802b93ae640e50ae2bc105ab4c0434a9cde4f2a6bc8d10a649ca00a4404e64a3b5a663a2d53fa3a2124f5aa113f112a0767bfc9d1ba4009d19e05a9a9fb3ef997d6bbd9961f3d7981b9412964658239475569393cc3e7b91a419668f3407dc8cd6517e8a9273e28904bdd78864494d87f34ee387e85b1985fa67b57554ad6770efdb876fd2ea296f8a8d666f5abe0b6d4f78f1695b43616910faab6754d7c466b45ea762700668601648635dd7d4305ce581445ccc80db5bcab22d5913d464590153b156da4fec56aa4e45551206fc5135b7a44fa541bc4dfc64814b22f0714ab8854b4a624b524874344347d0b1b9
  | 3, 2 => 0xffbcbb9affb29c66fe722ef3fe3c00ddfc6b9be4f9c541dbf8c59310f69407e2f5cd77f7f436188df3af19d1f3854faaef6887ddef379b4febcbbc46ea1baf5de829b052e4d974bee3b98850e1318f0bdd4989a2dcf2dadddc16562ddb761c6fda106d1cd77dfb7ed775a774d5b06506d4e668d9d43f4f12d4059f5bd2cd025cd18d8668d166d198cfadf8dacf671c6cce774691cd4eb8b9cc6566b4c7197fe5c271438ac23b7334be3fd4eebe0b84f6bde1c1b7bdad86edbcc79859bb756dd5b9ee1228b839ab47b7d48108b6f950f5b6f65e4bb5be36b6b4c024c7b41f442eb32dd4ca
  | 4, 0 => 0x124c2c9a11697533107f67c30fe0ab4d0fbf0eca0fb8833b0fad83400f3991860f086b320e0a0d340daf13240d67a7cb0d5aa4280d03b4540c91f2030c4ca5510c20b75d0bf6c5410b9a3a7c0b9588250ad468bc0ad1eed90aac0aa70a6d7e070a67153f098b587309718905093c1772090467430894fdab07fae28b07e00c3407891e070748dac307163e0b06f321f406b4b42e06736021056a830005032eae04e9f90804a0ab1d0492196c04728904044afc0903d4c05603a964350349d0b0030e261a02fa136e02f111da02f0955e02ccf52a0254576e0253d08101d9e68701b3f2b00181a9890181197b017b2a4d015c231500a69cbd007e97170035837b
  | 4, 1 => 0x25316e7c24aca92424ab8dd1249f9040248449992439ab3c242d3dee2345b607220c5b77220a788d21b0e43021b08e0021394d8b20e5e6cd20d9d2bf209fde3f209f753c209bbbb720098d091fcacef91faa78931f73a1fb1f48dcd61f1abc971f171fa51ee99d161ec171f21ebbed6b1e8eaabe1e50e2331d336f5d1d1e1d211c9e88d41c8c2e361c571b491c36e2d91b2dcfb81b1425301a809cda19dab08919abf5b51947019e18cafc83187b6a741839c81c1825a7a117eb9cc2179ddd821784b9ef170a0ac615ef4f2f15bfd31615ba4e391576f26d15726ef01533ae3e150c9b6914feab9c145dcb03139ebf0e13878b221358eca912a2af0c1278047e
  | 4, 2 => 0x38287fc03824e4ea38092b6d37db673a37bc82533709d556360f1a2335eff4e135b040073559bc323515b4073508f5f63452fb7f33e59405330fcaf632d4251132287dfb3186c144316ae1c13158010831333542312546f230e7c2ea30c7ba6b30a085cc309b1b4b307b87d13072f4712fdfd4882fbfd0fb2f4b318d2f3e5f6e2eb9e13d2e4d724c2de62fef2d588d9a2d27f2822cbfffd82c3644192bd623012bc328b12b8af2182b4b82052b3d41a22b3a41772b36e70b2ab8fc932a6b6a072a58f1502a232690296fc96f2947f67d28e3c5f6281d3d7f280cdc3e27e02e35279610f427313f6526a5795126714fc62648e8af25e383d2258c48c3255dd71c
  | 4, 3 => 0x4c7eff564c5f3e064c5789c04c21df4a4b13a1844b1186374a7ec7274a77725449cca106495759d9491bb35948b0fb3648a592114814d9ac480e73c3474f322147159e6046f3ef8146e23d3d46ac908145ce4ade458b7ef6452f4ce5452bf24d4507519243e6535e439b30ad43345316432dbe1e42fc6a40428bcec14264d4224210d09a41e8fd4d41c665e14169dfe841335927412dda1e411a0cb240fce52140834d353fe198b23f832a6f3f5395963ee7dba43ec978c53ec40e713e62becd3ddb70c73d6a6bde3d0089853cd5b44f3c753dcd3c54dd023abd9fa63ab4fa783aacdafb3aa1d5bc3a5925683a4ef3f13a3116bb3a14de0a38f79d8838362414
  | 4, 4 => 0x5b9f22a35b9db7165b87f2535b140eba5acd30115a8c3fad5a76002b5a6c2b475a67f0295a029fde597f9f0858f2b941589cb62f5875f55b5855a3f958344f895813c1705805df5657d4e3095725f4a656e250eb56d28eb7569907b3566c2e3055c3c14b55a1f1ff558f93bd5587b264557144cf5540d1dd550e690655066b3554bf2e7d547ab40f544742dd53eda0a653db6d6853a9da18533453a1532ea1a352f554be52f2756852a9fe8f523dcf8251cc2e0d51b794a651525a88512d96e5508e73e6507134e14f894efe4f2fce414f0dc0e84f02d0724ed6aec94eb76fb74e2ffd0d4da82a114da7aa574d9d55ed4d6ff7af4d6c4b204d1952ff4ccb6a87
  | 4, 5 => 0x6ccefcb76c74e4fd6c366cec6c2dc5566c2879cc6c13e7636bebd2d86bd8a3816b22f5e16b2226c06b12da226aee5a426abee1ba6a7b0cf96a67847c6a0e336d698d2ca86952d18e691c1fde68fb6ff968c2d61f68bb288f68b1366b683fb20c67d5cc62679a548266b9af1f6652d82465d6d85565c88ecb65990f3764df31f264be07b664b3047864b0197563c7974f6333190e62ca9392627f37146213dd1361a960bc61a6487f6138f06560080fd05fa0faf55f32447a5f122ddf5f001a5c5ed8e78e5eb419c95e60aff15e4831d25dbcd6f25dbbfc525daf3a855d8ce0b05d84d9215d04e6035ca6637f5c42bdc85be7f6b65bd3af305bcab9da5ba7598c
  | 4, 6 => 0x7fa620c37f6f20b47efa74407e3d42517e3297927d61d8157c86a8027c611f1a7c5e471d7c5685af7c49e63b7c0912e37bcffc4d7b63b36a7b4b8dc37b4471467b3748db7a0693917981e4e3793fd4c078ce410c78c8cdbd788585e5782d420477c340c477607d8e77199c0d770674da769c91eb76242fbd75b579427583b1aa75834f24754c60f37508ee1774e943c174c27c86748c88207477ff107470fc31740f1f1173e74c7373c34ee573bebce9734a26b9730fffc772fabdda72bc937572b87b3e72ac3234724a967b71f0c8cb719c46917175a8837126147f709c90b37073c1fe7064d7ae702a21d76fff6b4c6f4bff1a6f4644206d14e0986d04d56d
  | 4, 7 => 0x8fe1de7c8fcb48438fbb85f78f402e3b8f3407dc8ee6c1fb8ed182b98ebc2b5a8ea2b7638e92fe528de9459f8de0e7ab8db7ce3f8d9c90cd8d278fcb8cfcb8908c7cb4008c5b402a8c552be38c0935de8ba6bb408b9c5c528b22a32b8aa81fae8a88da658a4692048a3645c78a1bf47089fffc0689fa262889e9281589e3d73989dd356c8945cce28904bdd78899b29f8897fa638809c1d487f34ee38791aace875c53e286f72c5b86c5a3eb864e36108632c72d860699af85ae4c26859155d2855cf59c852dc27e84f1434a84d06cb183b84ca083ac1cfc839d6cbe83819a638334716482c43ae08274f697825ed1ac81bc9025818034ff810f815080f3cf48
  | 4, 8 => 0x9e2634ca9dee38ee9ddb5ad69dd8c0269d973bc89d7a61239d4cd1769d4bbe649d4752939d2f158d9d0b528b9cbc0bb59bbd0a839bb7019f9bad1ecd9ba187c69b80f1769b7478129ac4583d9a9ad07f99d63613992fc0d498a7c4f2986f1bb5981b94129791161b9782ebfd97586ba19738d91d96bd9d0f968104a696460c61963c1b0195ff251695d9eadf9593b9e0955db0d7951637ec94ee6a1b94e6fbde946bf6fc93fb258a93bcbd3b93b3481c9364d6009342618f92f3a12f92efc58092e4fe2892aaf56f9286c60392833fbf92120d6091dee16091de3ec291c771ac91b4cffd91b10e5f9181933390865abf902c543e9011e25e900e52248ff8d95c
  | 4, 9 => 0xb28c165fb2559881b1ebdb5eb1d983c0b1bf91efb0e90edbb0680debb030e048b0030937af9eab14af81814baf3332adaf07eb97aefcd9adae3c78c8ae2318c6ad3c5c54ad109d2bac9acaa2ac8bb95cac5f4bbbac40e52aabf22b26abb2b054ab9f27d7ab9a2b34ab45d6c8aaf2b592aab4a7e2aa012ffaa9d19a70a983d4eca9783d84a933c056a8e787c8a8b5b51da8363459a7be28aca7b38b2ba6ee944fa69984a6a610ed0ca60d1541a587fb99a58107b7a52b95a3a4b71ea8a47efa35a4215d15a40d3603a374383ca2ddebdaa2c2497ca2a5354ca28a4f4fa174de10a12a4c97a0769cf69fd564d69f6930ad9f49d2059ef10dc79e8fefff9e77564e
  | 4, 10 => 0xc5833220c569d21ec55ef653c5253237c5026121c4d51019c4a79da0c42874abc3df2ab6c3c15b04c3b78309c3b255adc36d0026c346f9c2c308c644c2cc97fac265901dc23c8c8cc2290b5fc222749dc1742e11c12b2157c057c89bbfc1a780bfa482b3bf8be3b5bf7e5fe5bf5298e8bf0fff74bec7d3debe9aeb72be336d7abdeedfa7bd4f1794bd40b63ebcf64becbbbd6623bb440694ba0be823b9b485a5b95a5fabb8a2fe77b88d52beb85abd78b8513f68b7f812d8b79a7e5ab76813c4b70acafeb6b33d59b64f7c3db5a89f8cb57d069fb53986d0b519734bb4c441d3b4c024c7b491b55ab45b5ca8b4520be3b41f442eb37ca899b35a7e85b2cc4cb8
  | 4, 11 => 0xd8ee3836d8eb82aad8e8c4e5d8c223f5d8baab58d86da577d7efe5e9d7a09b3dd77dfb7ed75bc975d739a409d7118e3ad67119b0d64382e0d6415120d5cc311ed4d59bbdd4bb4a66d4221bfcd3ed4920d393e0fbd3834d5bd3439404d2c00fe4d2827207d1b662e6d1740b4fd1245f0ad083bf25d06af01ccfda5abecfca6827ceaecd1ccea3a698ce6f477fcdf9f6b1cd8d1d25cd746ba8cd5d85f0cd3f2fe8cd144c8dcd0cdaaccc5bb6f4cb95ceb4cb67cd4dcb5779cbcb4ff939cab4e614ca0a2b13c99cc399c9788263c969db3dc91b6503c8dc9847c8d1ed88c89d8fb8c87cbd34c7cc89cfc76830e5c716247ec70f309cc6658ca6c6324e4dc604b613
  | 4, 12 => 0xebc81444eb6fc42deb287463eb16a4b7eadf1f47ea887f32ea180cd2ea0e9618e94344ace88d8ee4e831d5b8e82637aae80febace7fa26e9e7f25e25e7d61ecce78a3c20e78718bee7737fb0e71c5676e70ff8f2e7019790e6dd5594e6110dd0e5801947e5407e92e50870c9e4ca4972e4abdb97e42fea0ce396a16fe37505c9e34b82dee31b0d6ae319a992e2b4f8a8e2aab736e28adda1e2607bcde2211b0de20d253be1d183bee136cd0be0b97773e0695a4ce0330fd6e01ff861df98cc96df87fc9bdf60d508df14a973dea591e5de6daadfde5c1331ddb62215dd581c03dc16562ddb5f6b73db42ae8ada9885c5da106d1cd9c32b00d981d6eed8ef59e9
  | 4, 13 => 0xfcabbe9ffbc2ed79fb096a52faf10699faec2900fae52e97fad6b038fa363cebfa1027edfa027b3ff9d32d98f985fc4bf958d497f946ac8df905c76af8dbcebef8cb3066f861b799f85a1ae7f7ac1cf5f7945b56f7541ad4f6ed418ff6bc5702f69407e2f6940331f64d4a77f61a9426f612444df55c173ef479527df460311af4569a63f3af7233f3af19d1f348558ef3468809f331a59df2b41d9af261338ff24d052ef221a11bf1c7f76ef1a5244ef17a1215f154e6aaf125390eefa7c307ef9e44f2ef8ae48aef728eb1ef542109ef20c175eeac8bf9ee30e5e5edcb1d04ed619f72ed462104ed29a545ed08bb5aece16446ecb735f4ec9091b0ec295a82
  | 4, 14 => 0xffd8dcc6ff4f47ebff4ba9dafebe0e63feae6752fda37058fd0724eefcc4efac
  | 5, 0 => 0xaa33f170a67153f0a1e6f4a0a0424c709fd901309d6c38109b9bdbc098337b4094735c2093c177209371a2608e414b508d010fd0894fdab088fc13e0883171b0854beec0846483308291ca507f26a7907d8baba07856f10076544d3073d06f2070d108606fc084b06f9162106bdf7ef06b905de06b19df906aa83e806aa428206a973f706859ddc0584448f0578b830056d15db053de0eb04e9f90804e3760c04a2b7d3045dd3cc0413b4fd03bc4e1f031c72af0300d05102cdeade02ccf52a0270f0a7025e5084024b6618020c917501f5d5e301b0da2c0142607d011524d3007f68e7006bf09e00668cc100641492003b41460037c2b000094a570001f4d9
  | 5, 1 => 0x136bc6b6135ab4b5133dc03b1333d47013252d4a130681b112e1e07c12d6b71012a2e18d128e153d1257206611ce2b67117c6c9f117171e4116d304411485a101112772f10e1b16d10b4450410abd70010a964f91094c6c3106adeb6105b8025103bdc1810306e620f80fe740f6b3a320f64333d0f4cb4460f3e842d0f37f1ba0f25242b0f0ea32e0f093a8b0ee701980eb797cf0eb3078d0e9062260e842a880e7aff9d0e62efad0de3c6b80dce77e30dc9ed240d9672ac0d8b30480d4d0ee80d2852330d024bcf0cfb57fe0ce8d9c20ce0e7820ce094770c5bd8530c403ddd0bf137290be45d6c0bdc7fa30b845d9d0b4816370ae673640ad1eed90aa81966
  | 5, 2 => 0x1ffca32d1fc52f871fa352b41f87832b1f75dcc81f1d5d6b1eb7d2601ea878f31e469eec1de6d6d51d7f3d131d7078ef1d4f33081d34d2c11ceb01671c9893751c8a61981c827abb1c4fd5821c06c7141bf04aa31b88b9dd1aee9d5f1a904e911a697de21a6887571a271a4e1a26422919f7b75e19db805519c2bfe61995accb1939724f190f85b2188fc63d17febdff17f3474717b577ad178052541755bb2b173a1fc5172fbdb516fa81f516f4bd9116f1c42e16e968aa16d21b3716c82cb9169e361f169cf49215ec7f3215e7266115c7d8c515c180f215828bbb156585c315231f5a1513497c14ea855a1454c64a14390a6913fcfa5b139bfebd1388ab8e
  | 5, 3 => 0x29b13d062986c81e29541ea32947f67d291e187f29136dc028be97352860e3f228525c1a284744fa281d3d7f2817653e280cdc3e27e2d51727e052b6278c8ba3277174222761067a274262f9272c99c1271c0af926a57951269a6d5e262c23dc262ad941262903e825e268932583c122254d6443251d4278251396ee250324b124aca9242468e7302466fb802371456423687af1235d449522fc112422f4695d22e375f822cbf1f522a98a43227d76022253b8b0224712a02244764d221dc49d21fa198321a8725d21901dbe215bed4a214f135721394d8b20f75b5a20f6fdc920f4f61620ee334f20ded89820cce04720bed2b1203cf284201b778a2012dee1
  | 5, 4 => 0x3383f744331d4d4f3317e3ce3315412c32b55ace32931cd8325c34603257749e3255c25331e189b731cb3db9317fab923174cb8a31445117314337ea312ed1bd312679f530db26b430cbe07c30acd89e3098a7a13082e2d3305a5ddd3058c0653018e193300587042fbb95322f8040142f3b6b542f323d9e2f2a78ea2ec403f42ebc4c382e81f2c72e672da42e23c6002e0d17b62de62fef2de46cf62d77f2592d5e8ee62d5acd8c2d588d9a2d55ccc52d51f37c2d2179d62d06d4eb2cd4fb9f2c85d45a2c534b512c462fae2c145db82be9b8532bdc6d1a2bd43f8b2b8e800e2b7395ee2b64ec662b41de432ae09e972a97bfe12a5e4fbe2a24ac592a232690
  | 5, 5 => 0x3e34a48a3e13f52c3d6a6bde3d03a79b3cd498913c998df33c54dd023c3db6483c0eb80e3b7827413b616c933b60765b3b5429933b2fc5ef3b1828e53af8e8843aef28523aee34a93ae911df3ae7d0a73ae393553abd9fa63a3ec4f93a362ae53a31a4cc3a3116bb3a1201cd39f7657e39d94ba639d5d0ac39816622396315143958205138e43aef38ca47683882791f3867de063833c58f3824e4ea37866f113758db663750150f3738c8fc36a75b37369cb6533692e320367ff6ad3650b6d63649c6393626877c35e2ef2f356243c9352926d9351d184935171bf534cd8b4b34b802b534b3e7ec349cce1f348b32143460a2d1343649c533cadee9338ce9aa
  | 5, 6 => 0x48cbcb9048b8d4104864be7f485b3751481a67fe480f4ba247ec28b947b1901c4776d5e3476781d146e23d3d46c276fb46ab6b5d466e751a466710ac4651017e463ee66e45aa01d445849e59455665ca44ea626c44d3bb3144c130ec44a77b0d44a5e0ed44a080a444920245445ed6ad445a1ada43f18ef843d9018d436fa9b642bb22d8429720cb4271953f426e31ad426d017d424fc6f741e06c0c41a393f941a338c2417553e04169dfe841676f024153586c413998344126e28f4117792c4114ea4140d85b2b40af250440834d354074900e40174a3b3ffc979e3fdfb5703fd4c7d13fb1f4b13fa14d473f7dbf8b3f658c073f4ccd2a3f1b44ba3ef81979
  | 5, 7 => 0x519b5e41518c985251585e4451042cd050fd65c1507134e1502fe964501631724fe6b6ea4fdd36e14fbb12c84fa0289b4f8e79ec4f77bb1e4f6cd6a04f25d50d4f05ade74ee6f56b4ed1996f4ea54b154ea3d3374e30feb04e24dc4f4def34be4ddd40bb4dd43a164dbec2084da31faa4d4e38404d1c1b924d0522bd4ce7223f4cc978274cabe76b4c90df3d4c604acb4c422ef44c0777b84b9a50bd4b9a13a24b9538944b6f44bd4b6b2a514b3e30e04b3cfb964b3c5ae14b367c5a4b35336e4b1775224b0e66dc4ad83fdc4a6883bb4a1d127b4a1021ad4a03053e49d7340249cca10649aa6efd4962106c494b8cf44910922648ee2f9648d5c2c748cf0f1c
  | 5, 8 => 0x5b8cab0a5b67748b5b2aafd55b24c7405b1c856a5afad61b5adff01e5acc19ca5ac11fee5a8c3fad5a82c9205a4a35135a3ab9d05a029fde598f40cb597fed66591d4ef658da297d58cc3dc558c3bd3f58b8db0a58a952bb5886c890586d6b11585e32845841d02f58040cce57c55f4157981f095733760b5722f9d856f7c4d656d28a0656bf0661569a469a56938682567bd599565d01215626acf655ecdc97559cf362558c69a555203926550758cb54da633554c6fa2254bf2e7d548d40e654761977546fa0ed5412ab5253ea0d6b53bc11e753888bf4535b9afd5346aa80533453a1532f1734530e998452c7902d529fba645290449e522d299551b63498
  | 5, 9 => 0x697a9e47692d3cc668d60ea468d3848068c940dd68bb288f68218c6c6814245667d7221a67b8c618679aee0e6789b75d6733a1f666ef2b786663650c6659dae16654e5d36646987f65edf46965c88ecb65287fdd645365ba642654726403955063eada5663c71e9c63b5c28c6380de9163321596630b7bff62d04245629186a06269df1162697a54624a6bf462167bf361f2a93861d975bb61c634c661945b85619413876176eefd614757af610f3f5c60fcd2e2608bd528608975ba600baa4f5f9c3d365f7e42475f634dc05f5243e45f32447a5f23304a5ed8e78e5e5a3ae25e0568c25df0df425dcbdf2d5dba53a35d8136725d3462a05c7be4695c59482a
  | 5, 10 => 0x74c27c86749bc67a747e20297455b9127404e46b73f8924373aa2f2d737be103737a88ff736c96ae7362fa85727230fc726188f272600510723f6ec0722b697171c4d2a971bb60ef7152866a70e8ab1970caec6670be493a7094df4c70778bd6704b9525701275936ff6330b6fde726c6fb5e6476fb4411f6fac659c6f9d1de26f99c3356f8e87076f6bc4636f4644206f094ad96efdca066e67fb316e3f9ba66e34e1f06de88ffb6de0e53a6d8fec2b6d55ad396ce668966c9066906c74e4fd6c13e7636c0cf96f6bdd55766bb627936b6c363d6b6be00d6b1075ae6ab234d76aa59c146a7b3a856a63ebac6a5b304c6a2cb8696a242eda6a1532be697bff89
  | 5, 11 => 0x8138630281323916811c9b5981049d6f80f3308780cad57e80bfad44800b503b7f9391a77f8d50a47f6bc54d7f64d16b7f4005a57f2a880a7f02f22a7e9d8cbd7e3d42517e35e4d07e3297927dc90b447db739c47dac3e637d92c6597d7559a37d5801f07c5a42af7c0d23d87c0129ff7b8c09027b6b36727b2238c97b1353157b10ef017af8165b7aecbf2a7ae098ff7acce3327abb30ec79cff91479c9cee0792834457906839a78ef740f7875334a785bace47845aa9b77fa238277e7b0be77d3b00277c33c6177bc3d62776f80417763c6a8771adf507713dfa776e3448f76d5ebe576890e497630cf6775f196267562b30b7561205675464425750ac3d8
  | 5, 12 => 0x8ad473e48a61ad658a3e9f428a3645c78a0d662289bdc50d89867d528979ffd98921a23c891f5a3588f8e66888c1cadb88a54dd5889c2c308884cad2885bc454884b631388418f1a882bd408881e10da87c9e39987bb5834878a07b987613c028759805b87046deb86f72c5b86e40026864adbad8610f4ca85f012f585a6dfa2859f625c859a789385972e5d8587a68e8587269d857160bf8558e5ff85266f5f84eb2ff984d4a58184b157c38478f1b3845dc25083dbee6383c726c483bd106a83b2c9718344193f833ccb088322846a8321cf1582b2ef95829c18fb8274f697825fcbe281f8d22381f2646881e036f781c588a481bf795b818f83b581831c85
  | 5, 13 => 0x95adbcd29593b9e0952d84f894b97759949861fc946bf6fc94649efa945f04c89449c4f39445a3149432c46194279a9f941221d793ff338893984f59938e4bc99387f3139356fb8993070dd892f8097f92eefa8692d7056692c49f5a92aa26149271bf4691f1649d91d02bb991c45f669193c3f3917e4486915fe6f391412379913a8e8190fcb8e990958dd79067e28e900e52248fc3eaba8f8cb1c58f6eaea38f46d1038f2514528ef934e88ee7445a8e5fd7478e24b6c48e03bf888d9c7ce88d97146f8d827fa68d10eb358c6f8f308c6bdf208c42e9ef8c17a3398bd8ee2a8bcca44d8bb440378b8670258b4b25398b263dd18b1bebc08ae92c2b8ae4e4b7
  | 5, 14 => 0x9f28829d9ed8210b9eb5cfe19e7a808a9dee38ee9ddc90f29dc376c59d961f619d7a61239d58355e9d4209bd9d2f9a949d0b528b9d07c8ca9ce920829c8f88b89c79a0d59c64f7779c2f7d309c2b36049c0d54c89c03bd259bee445d9b6f75cd9b3834b99b0878569b0058059afc267b9ab61b029a9316049a6f9d909a628e149a2c86ee9a11fa2699f9ca769979738a996f2f4d9941429c98fb09d698c2252c988e8ab498636bbf98594b84982697d8976832cf9758a7fa97584495974c2a1a972b49bc970ee74596ffa62d969ade5896714162965db8e596460c61961a9013960467d69601fc7395f60e6695f413b195f2c4f695efeff195dd315795d1790c
  | 5, 15 => 0xa7af5e17a74832bda7465b91a7402b2ea72ab8daa728a178a720c412a712740ea6ff89a4a6d91a4fa6cf7934a68fadf3a688a08aa6853b0fa6478dcca6411feca625eec9a5ccff2ea5cab584a5bbdb60a5a348c3a5894032a5860be7a57f4614a55a74b0a5590923a53c8a08a5042d63a4bd820da491c302a47080cba42e96c1a405b46ea3c564fca3bdf1eba37fa95fa34da240a30fd076a30dde20a2ddebdaa2cbfee0a2c2497ca25d8f3aa258083ca2541340a210f606a1a866bda174d95fa1226c62a0ff45cba0c1d40aa07da0d4a074ef02a067309aa03d6467a02bbf9b9fd8fe709fbca0009f900f289f5d440c9f4e51a19f4a8e769f3d0c1d9f3a6748
  | 5, 16 => 0xb2bfd4dbb2ac420db2240c85b1fb0419b19c4d5cb1911e6fb0e408f7b0afbbb6b075012cb057b1efb04bb348b04713a1b043c4f8b01d5eb6afe7dc87afd763a3afcacf36af93a127af606eeeaf546144af45c0c8af14b8dfaea2eb46ae3c78c8ae1a46bfae1a0d34ade3b66aadd09876adb1b80dadadcb58ad7dd02face77e6dacb5d1e9ac7324b9ac54ac7fac425f7eabe6bf91abb2b054ab9c28d8ab45ece0ab45d6c8ab455871ab0ef50faacff31eaa4f8e2baa1d983daa0b27dbaa09bcfbaa02a3b6a9e9dfe3a9b615bea9aa8779a994c2b6a9864c8fa9348e2ea903b9cba8e76047a8dcee9ba8d7a505a8860ce2a86ccb6ba86b4551a85cfc8da7ff474c
  | 5, 17 => 0xbae1668cbadbcd1abacac682baca3eaabaa96c26ba98ebccba7dc862ba67ed1dba544cd8ba433d4fba4126b3b9e573e4b9d56744b9cb3344b9829e9cb92ef723b91faa85b9075127b8d98466b8d437e6b887dd5cb8749894b8513f68b80a1764b7e9bb8ab7b29f24b78872f4b75fa1f1b72f1013b7177cb5b7040821b6d032a5b6b33d59b68a4ec4b67cab6cb678cda6b64679e5b630370ab5b2c507b5a89f8cb5a724e5b58fea87b57af67cb55163dcb547eb6db51a907bb5058be7b4fdb552b4e42c5fb4de47eeb4a9ac4fb48fef3cb47a33c7b41ceda0b375d3d9b372da76b367b997b3487eb5b33c7d7db321e34fb2feb76db2f9fbd7b2d771ebb2cad819
  | 5, 18 => 0xc56ca22bc513453dc4f8b4ddc4d51019c4bce472c4684ca5c4573584c4310020c42874abc413ad8fc38f6332c341454ac33d36f0c315be7ac3019b36c2f71cb6c2b25f50c263bbf3c20278d9c1d01f48c1cb8d4cc184527ac183ea12c14a5b8ec1161de2c0a8c041c099c14fc088d1e1c07d2ccfc003e921bfd040cabf8278e6bf519faabf3f03b7bf2582a5bf17dff2bf176e63bf0941aabee3e1bebece68f6bea96116be9e307abe4b0382be47da2dbe251f1ebe19b542be0f36eabde87088bd83bb92bd531483bd40b63ebd1e8435bcf64becbcd035f3bcc6e9c0bca2df68bca09cd8bc73d320bc42098bbc2a6125bbca9038bbc0b9e7bbac1ad8bb6a425c
  | 5, 19 => 0xd04f4769cff0f89bcfee193acfdad3d4cfda5abecf8d7f52cf84caf5cf6a6ca5cf3c2a5fcf257720ceef3b3ece9abd74ce71e443ce1e4839cdd439eecd7e04c3cd6f5d7ccd02d997ccee41b1ccb36bd2cc9b7c2ecc8cb266cc7f8cedcc526e38cbf93cb1cbcb2035cb77e232cb4ff939cb222afccafefe2acab28baecaaf2155caa4dc48ca6def7dca6b1780ca28ab72c9f908a1c9dcccb0c9bf36f0c95da465c8f9af64c8d6c0e0c8ab33dbc896380dc83637e1c81f49fac814af99c81363f4c801446dc7f3b449c7af3e81c7a76919c7530b09c6f8458ac6d21beec6c34accc6b88296c6a9041ac6925648c65e6ba8c60715a0c5b044f7c59c8622c5938cac
  | 5, 20 => 0xd7118e3ad7091c67d7081ac6d6e4235ad6c76f17d6b80a9dd6a68302d6871de9d681da97d62dfe99d62a9b16d617b895d6169237d6107df0d6027c6ad5f18e7cd5c70b38d5620d4dd5218509d503fcbed501035bd4ddf538d4d2744ed4b4dbd7d4acbc18d499cddbd48eede0d46b393dd428ccabd4221bfcd40922fdd3db3681d3bb1c89d3b30d2cd3988779d369c5ffd350b339d344a3cbd32b4f54d3011eefd2fe13add2edb26cd2e4c8b8d2c00fe4d2b0fbb4d2a19f05d26e6655d25504acd2534c70d2422f7ad1f93d7fd1f07087d1cf1f7dd1aa3d21d1a7b54bd1864f7fd17e3002d1773c20d15bff66d15bca1bd103f68dd0fd980cd0d10b43d08f68eb
  | 5, 21 => 0xe12b281be11ef245e0f0fd7ae0e62142e0d52f85e0b4b003e08f45e7e0580566e03dd0ede0015e6edff76d0edfebb1c3dfde4527dfccdaeedfb2d70adf8e6396df7f6183df3e982ddefb1a20dec6f095dea24debde9e897ede890361de7bc926de711e67de3924a1de274909de0dba0fddc8565add780f48dd09404ddc16562ddc078996dbf61602dbeb0fa8dbbfc9c3db9a336ddb8b834bdb70220adb6c606cdb58270ddb23374cda9d7548da80909dda6c1550da61fc46da160641d9fc28ebd9ecb7c5d9e7a64bd9c9a431d9b42b69d9869a50d976d804d8c924fbd8c7061dd8b11a7ed8af0c8ed884918bd83963c8d806f68bd7beaccdd7a7ff4bd757e2da
  | 5, 22 => 0xea1769f3ea1491f6e9eff5dce9dc6213e9c08290e9814875e970e734e91d00bde919624be90e92ede8f04a77e8ee5800e8d128a0e8ac5fd4e87c7247e832a85be82637aae8098447e7d46da2e7bcde6ae79a75afe788c630e73de50de735b330e7250ec4e6ea679ae6c6a498e6a3e1f4e6a3131be6742d63e64b72b9e63bd0bee5bf5f27e5aaba0ee59f57d4e59e75d4e55cd9d3e54b2cabe53e6313e51b7a4ae511ece9e50916fee4d0671ae4abdb97e4ab34e7e4953cd9e47faa4ae418c980e3918820e37aaf6be35a60bbe3451700e305bb18e2bf38f0e2b37d6ce2732dc8e257233ae1ed99ffe1a55fc4e19ee6d7e1971ddfe17507c2e136cd0be12bb925
  | 5, 23 => 0xf3386606f30a9b47f2ef1263f2d60a2cf2cc031ff2993c92f26d34e9f261338ff2563ca7f20eb813f1f93bbbf1c3136bf1bc8af1f19d343af18fefa8f16ecf2af15b797df14485cff10f06fef0b9d819f054d6b3f04cd8f9f0354225f0310809f02fc6bdf006a9ecefcc3f19ef924ed6ef5b5839ef4cfadbef4a3ae5ef324156eef273bfeeafbebbee64baf2ee4595b0eddcaf22edc88810edbc2da0edaed38ded6d0efeed6b54d6ed0e55c7ecf0a546ecd5745bec993de7ec696376ec4ab616ec48cb62ec33052dec232a31ec04062deba4eac2eb873186eb735b7feb642363eab214f8eaadadfeea74cc9cea6731ebea5bf5f6ea58f01aea488acaea18acbf
  | 5, 24 => 0xfdcd9111fdb8e7f8fdae5dfbfd49d960fd37faa6fd2716bcfd1cb711fcd77fedfccee7e3fc9d3e49fc7258b5fc1fc46bfbb00253fb9f9078fb835eedfb7326b3fb520b0ffaec2900fac1ce00fa667169f9c84bc8f9bf80b7f95d7ec7f95285f0f95062c4f91bf32bf8da5e72f8c920f4f8c33da4f8830c60f86f0b4af7f7cad5f7e8d76ff7de6ad3f7b07101f790a54ff72fdda0f7142d35f6f43cdcf6d32e34f6cbef38f6940331f6849336f6782336f6561caff6470b69f64304bcf641d378f61a9dc8f5d4f9ecf5d240b5f58488e9f56e0261f55b3fc5f55a79e4f54d9ea7f50128d5f4ad7734f4aa7dd1f486daccf47beec4f44a1176f4289207f3521ca4
  | 5, 25 => 0xffeae9d9ffe65423ffcc6252ffc422c2ffacf1c7ffa004abff7a717fff6b3f2fff63f199ff549f7cff37de0cfe954d16fe8c1ab1fe72dbc3fe2cbfc3fe1529cffe11f7aefe0fd99afe0d5df0fe08e54a
  | 6, 0 => 0x14ba503714b33fef1426c87513d2224a13bcccb013b45aae137a88fd1318f67212f56ad912e1e07c12518a1a11f189ee11d001a611bc967a1162bb261135bc0111228fcc110e5d16108d6dfb107e9cd91073d4a3106456270f6b97040f1d4f220ee46b7e0e9062260e239eb20cfc97570cf752210cdc55ab0cb26ec30c9536490c6db15d0c1f0e000bdda9100bdc7fa30bbdcae60b9a8fd50a5f18750a4423ee09d6c3810916179c08a9cc26089f33cb0894fdab0889bb0307ca88f706fc084b068b8800065beee505fd5b98053de0eb0516515404971f27040f9ee5030a85b5028f89f3020c917501f8b0d30143c50100d2cec200bf5a2e00ab1040006d3fd3
  | 6, 1 => 0x29c0cf4729a703d029999734293ab39028f9ea3a28b66c2d2859db8b28562fd12844556e280f9e2127f476ae2783a8672769a896271c0af92710a2c326e78aef26c4925a25f1c52f24de895924d092db2458c7552427675d241d4e53233e2fb22335a38b22847708224712a0216e0155216351582151742e20cce04720c46e7420c36cd320bdcc172061d50f20426ff6203d2ca42012dee11fe5ed231fd30aa21fcdac661face0891f75dcc81f2268931e680e251e268b4a1dc4750a1d96888e1d919b581d51ade61c4fd5821babc2941abf489a1ab8ea191a8c5d501995accb18cba8c418195e9a173a1fc516f4bd9116be2ba416a993be16a8496115ec7f32
  | 6, 2 => 0x3a90ed8d3a1201cd39084ce83907abd038ed936338d81a4f3882791f38200cff3800e7bd37f376e33747a33c3728610b3726a6e33692e3203686c9cc35f3c47c3542839334ee3c503499b06f348b321433cfe40333ab47e93399ddb33397b4203380075e337bd49d3317e3ce32dbd39832d852ca328c7aad3237c454320176c331e189b7317830773155c7bc30f9371a30da0ebd30d0e92330cbe07c305e65283058c065302f7f702ff722cb2f7ab1342f2a78ea2e672da42e5ce8c32dd41b8d2d15b2c82c7a8afd2c6225072c224c902bf829422be9b8532b832bec2b60b1d12b5a38e42b3059cf2ae931522ada44522aac4f872a9081922a7002102a232690
  | 6, 3 => 0x4a5318cb4a3cd3554a3abaf44a1f669f4a1de24b49f6935349f314bd49cca10649aa6efd49a63be64926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb4769b008470a126f46e4935346e268c9468a39f0467a5793455ae285453eb0fa44f5657844a77b0d445a49b84421c37643839dd5437ad2c44318d0d442fdbfc542d74538425f623e422a5d5741b38e9741a393f9416bc30e413998344114ea4140cf7f42404afab33ffd25853faa0f863f904bf93f4ccd2a3f3fdaf63f39a0f53f08f0b43f0870cd3ee009b63e3740d13e1787fc3e0563833cc5ed543c87552c3c118eb43bca0a203bb48dc83b77dcfe3b4b41b53ae7d0a73aca590b
  | 6, 4 => 0x60f571d260e091e0608d6d446059882c6058469f5fa7d13f5f7e42475f7664e15f634dc05ea5d7675e3d3ec55e099f4d5db84c685d1606c25cf912485c9d32895c909a9e5c5e339a5c49674a5bde174d5bc4df255b2cc3f15b1c856a5b03ac1d5acdc93c5a9fccc95a2630c359fe078c598f40cb591f854a58f343c758c48c9857eef7d65751c4b956b6aa0b56a42bcf5597d1b0558c69a554ebfe0954d31b0054ba759953d9c157534c1b7f533e89c1529f66c251940cc7511376e150c8629350b4682e507949fc506dc0425040efe94f161cee4ec2265e4def34be4dacd50e4d94237d4cd50d014c2c42b44c06b8254bc5b85b4bbb63f04b0e66dc4a9d762e
  | 6, 5 => 0x7c17866d7c12c6ab7b3afd9f7b301d977b10ef017aee79cd7ae1cc027a9678c17a3e34e0793b922178ed8fab78e5caf778247a4177c869c37778a69a7733446677161f99762b060775cfafc575a50a60758f9198754f335c74cbf73073206751720dae277202970771c0409971b2f21c7189da487147ddb070caec666fde726c6e86f1a16e67fb316dd7f2e46d2c97716c6028536c1b06786c13e7636bfca8066bdd55766bd916aa6b63c46a6a7a24be6a154a5669c4b7ec69312ed568d384806863cb006833eab1672bcafc66ef2b78668268046654e5d36645b3a565cf800f65440bea648dba396424cfef6403955062167bf361ae9954613ba46160fcd2e2
  | 6, 6 => 0x9274261d91a67efe9167163a911ca6ec900c538b8ffa387b8f68ffbf8e2d73338e1a28ba8da00f1e8d8a8fee8d5e72bd8c60d3658c55ddf08c2ce74c8c2983ba8c283f288c0b19048b9bbe198b5ee6068b5e8acf8af4ea418a61ad658a3e9f428a0d662289fb9d2b89dbf04e89b7e9ab899b077d896d46be88b6ddf288a54dd586c24e33868fea9e8654e00085f012f58533794e851cbea084b43a9184a986b684941f588438049883cd53da83a9fb2983673d738285997581e9f29581e3a36a81e036f78115ff06804e352d800c08e37fb4639d7f2a880a7ed86a567ebdc4967e6f39f97df19bd27d7559a37d483bb77c88d2687c70acdb7c4e6ee57c45ad7e
  | 6, 7 => 0xa3bdf1eba33b3f73a2cbfee0a291472fa264a4c8a2421a9da228bd1ea1e21acea1781f09a1537116a05598a7a03727a69fbca0009fa82ea49f8b53ff9f5cc4f29f58456f9f47bbb29f3d0c1d9e7a808a9dcdfd5f9cc9eb919c03bd259be0d8e19ba29a059b13b0519ab8b7ce9a8478e99a5088a29a2c86ee9a14481b99a208f79979738a9955506a9949cbf999330d2b992c389698c0fff498995e8e978f8c2396d76d9f96d169f596a2744c966807b495fd810195efeff1957a513295267c5e94f982ed94f7acee94f5682494f0857b94c9b8e9946bf6fc945f04c894279a9f93ff338893dd017f93d864889387f31393566aa39329d65f9306df01929db498
  | 6, 8 => 0xbdb3e450bd531483bd27e8bbbd1e4c92bd158983bc97c672bc2d8309bc1b571dbbe6bb7ebb8024b6bb1d02e4ba4012e6b9cdc7a0b96f932cb9586fefb8bf053ab8b91c13b7f033fdb74b3e38b74203acb6bd55d1b630370ab5caf07ab4b799afb4368c92b3f83c3eb3df80e7b375d3d9b190acfcb17e4e9cb17d5d6cb1679528b0e408f7b01eb719b01037e0afa94676af2d102fade3b66aadbee75dadb5adc4acc109e7abd1ce00abadfb45aba19132ab94c7c8ab4cedb1aaca9169aab824efaa472735aa18b43aaa0b27dba9a272cca98c50e3a9578f43a9399454a9050f13a86b4551a73c887fa6efb4ada68066a6a66b02e7a547fd17a4a056e5a49b422b
  | 6, 9 => 0xd4823c91d3c8b82fd33551e6d27b6f78d1fce127d1f93d7fd14559c6d0fa61ccd0bfbff8d04f4769cff0f89bcfab6502cf3c2a5fcf14380cce6ca9d0ce5e7691ce22c4f4cd974070cc576b08cc526e38cc42b533cc35c40ccc3398d0cb222afccaf3b50fcaed8b23caae8294ca56b2f6ca33a57dc9b9ab2ec927175ac9202378c74e1866c730abb0c71353fdc6d21beec6a9041ac6936ca8c5622e4dc54f379bc5475b0fc4dd8ad6c4cc410ec4421c25c39557abc2f71cb6c25502c8c21af5f3c216fef1c200fca8c1c7ad75c1b5758fc13b59b7c11f18b5c0cd5560c0913df2c0446056c003e921bfbcc91cbf8b44f0bf1e0518bee3e1bebdc2b6aabdc03678
  | 6, 10 => 0xe65e2186e64adac5e63bd0bee62e99cae5e68811e5c8a6d5e5bf0f32e5a9966ae56514f8e4f2d7fbe4bbaa12e47e11c5e4716d0fe3451700e334c597e2bf38f0e27d7739e26f020fe1933521e17507c2e173b94ee1077c27e0015e6edf690edfdf1ac6fddefb1a20deee27ecde5fb41fde274909de00f521ddf8b9fcdde2ecacddba8595ddb835e9ddb3e078dd53a166dcaa4c93dc657821dc2d1153dbcd980cdbacb6aadb8b834bdb4f75d6db399693dafbf2fedab80af6da0b4f18d9c9a431d8e0665fd8d80e0bd8c924fbd8b486f5d8af0c8ed7091c67d6cc3d42d6ca8e81d62ae13dd5fe3bfcd5944037d541c232d5067746d503fcbed4d32304d4a036c4
  | 6, 11 => 0xf9b7fa5ff91bc0fbf8d00aecf85e3d53f7f7cad5f7d55f41f7b07101f78bea83f76d0a1af6a2d07af69b10b1f6782336f67123f6f62e76c6f5ef3d0af56e0261f5577ae5f5013eedf50128d5f4ad7734f4aa7dd1f48b452bf47beec4f4662174f43dba5df3d8ea4af365d986f2efe03bf2bf0bd8f2a2b254f226975ef2184e9af101ad9ef0e60ae7f0cdc61bf002dfd9ef860791ef3a9821ee4d150fee2bd2d8ed80b709ed559ca8ec993de7ec8750edec846a27ec1a6e62eb873186eaddbe6fea4becf7ea18acbfea1491f6e9e711a8e9bd5441e920290ee909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e86fb3aee7bcde6ae6cbbc2ce6c6a498e6a3e1f4
  | 6, 12 => 0xfffb26d5ffc22430ff7b92f2ff63f199ff37de0cfed5e288fe6ceccffda0718afcf7cf8afcd77fedfc4243fafbdf5e92fbd1083dfb9f9078fb579f69fa9f5b04fa0265aef9bf80b7
  | 7, 0 => 0xfa9f5b04f4ad7734f226975eec8750ede8f85e2ae5bf0f32e334c597de274909ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe0949cca106455ae285437ad2c4416bc30e3e1787fc348b321433cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000000000000000000000000000000000005555555500000000000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000011111111000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0x11110000111100000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000eeeeeeee
  | 0, 2 => 0xeeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000333300003333
  | 0, 3 => 0xf000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f00000f0f0
  | 0, 4 => 0xff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000011001100110011
  | 0, 5 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00000000
  | 0, 6 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000e0e0e0eeeeeeeee0000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000c0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa
  | 0, 7 => 0x1111000011110000000000000000000000000000000000000000000000000000110011001100110000000000000000000000000000000000000000000000000010101010f0f0f0f000000000000000000000000000000000000000000000000010101010101010100000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 0, 8 => 0x1f1f1f1f1f1f1f1f00000000000000000000000000000000000000000000000011ff11ff11ff11ff000000000000000000000000000000000000000000000000115511551155115500000000000000000000000000000000000000000000000011331133113311330000000000000000000000000000000000000000000000001111ffff1111ffff00000000000000000000000000000000000000000000000011111111ffffffff00000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000001111111100000000
  | 0, 9 => 0x30303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000002200220022002200
  | 0, 10 => 0x3f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff0000000000000000000000000000000000000000000000003333333333333333000000000000000000000000000000000000000000000000333333330000000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000003300330033003300
  | 0, 11 => 0x50505050f0f0f0f000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c00000000000000000000000000000000000000000000000044cc44cc44cc44cc0000000000000000000000000000000000000000000000004444cccc4444cccc00000000000000000000000000000000000000000000000044444444cccccccc00000000000000000000000000000000000000000000000044444444444444440000000000000000000000000000000000000000000000004400440044004400
  | 0, 12 => 0x5f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000055550000555500000000000000000000000000000000000000000000000000005500550055005500
  | 0, 13 => 0xa000a000a000a0000000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000888888880000000000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000006666666666666666
  | 0, 14 => 0xaa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000a0a0aaaaa0a0aaaa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000
  | 0, 15 => 0xaa80aa80aa80aa80000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aaaaaa00aaaa000000000000000000000000000000000000000000000000aa00aa00aaaaaaaa000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa00aa000000000000000000000000000000000000000000000000000000aa00aa00a000a000
  | 1, 0 => 0xaaa8aaa8aaa8aaa8000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aaa0aaa0aa00aa00000000000000000000000000000000000000000000000000aaa0aaa0a0a0a0a0000000000000000000000000000000000000000000000000aaa0aa00aaa0aa00000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa88aa88aa00aa00000000000000000000000000000000000000000000000000aa88aa00aa88aa00
  | 1, 1 => 0xaaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa000000000000
  | 1, 2 => 0xaaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00
  | 1, 3 => 0xaaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0
  | 1, 4 => 0xaaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0
  | 1, 5 => 0xaaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aabbaabbaabbaabb000000000000000000000000000000000000000000000000aaafaaafaaafaaaf000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeeeeeeeee000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff
  | 1, 6 => 0xafafafafafafafaf000000000000000000000000000000000000000000000000afafaaaaafafaaaa000000000000000000000000000000000000000000000000aeaeaeaeeeeeeeee000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aaffaaffaaaaaaaa000000000000000000000000000000000000000000000000aaffaaaaaaffaaaa000000000000000000000000000000000000000000000000aafaaafaaafaaafa
  | 1, 7 => 0xc8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c0c0ccccc0c0cccc000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb
  | 1, 8 => 0xcc0ccc0ccc0ccc0c000000000000000000000000000000000000000000000000cc00cccccc00cccc000000000000000000000000000000000000000000000000cc00cc00cccccccc000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc00cc000000000000000000000000000000000000000000000000000000cc00cc00c000c000000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000
  | 1, 9 => 0xccc0ccc0cc00cc00000000000000000000000000000000000000000000000000ccc0ccc0c0c0c0c0000000000000000000000000000000000000000000000000ccc0cc00ccc0cc00000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc88cc88cc00cc00000000000000000000000000000000000000000000000000cc88cc00cc88cc00000000000000000000000000000000000000000000000000cc80cc80cc80cc80000000000000000000000000000000000000000000000000cc44cc44cc44cc44
  | 1, 10 => 0xccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc4444cccc4444000000000000000000000000000000000000000000000000cccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc8ccc8ccc8ccc8000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0
  | 1, 11 => 0xcccccccc88888888000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cccccc00cccc0000000000000000000000000000000000000000000000000000cccccc00cc00cc00
  | 1, 12 => 0xccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c00000000000000000000000000000000000000000000000000000ccccccccc000c000
  | 1, 13 => 0xcccccccccfcfcfcf000000000000000000000000000000000000000000000000ccccccccccffccff000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000
  | 1, 14 => 0xcccfcccfcccfcccf000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccfcfcccccfcfc000000000000000000000000000000000000000000000000cccceeeeeeeeeeee000000000000000000000000000000000000000000000000cccceeeecccceeee000000000000000000000000000000000000000000000000ccccccffccccccff000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000cccccccceeeeeeee
  | 1, 15 => 0xcecececeeeeeeeee000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccffccffcccccccc000000000000000000000000000000000000000000000000ccffccccccffcccc000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000cceecceecceeccee000000000000000000000000000000000000000000000000ccddccddccddccdd
  | 2, 0 => 0xe0e0e0e000000000000000000000000000000000000000000000000000000000e0e00000e0e00000000000000000000000000000000000000000000000000000e0c0e0c0e0c0e0c0000000000000000000000000000000000000000000000000e0a0e0a0e0a0e0a0000000000000000000000000000000000000000000000000e000e000e000e000000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000cfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcfcccccfcfcccc
  | 2, 1 => 0xeaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eac0eac0eac0eac0000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000ea00ea00ea00ea00000000000000000000000000000000000000000000000000e0e0f0f0e0e0f0f0000000000000000000000000000000000000000000000000e0e0eeeee0e0eeee000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0
  | 2, 2 => 0xecececececececec000000000000000000000000000000000000000000000000ececececcccccccc000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eca0eca0eca0eca0000000000000000000000000000000000000000000000000ec00ec00ec00ec00000000000000000000000000000000000000000000000000eaeaeeeeeaeaeeee000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea
  | 2, 3 => 0xee00ee00e000e000000000000000000000000000000000000000000000000000ee00ee00cc00cc00000000000000000000000000000000000000000000000000ee00ee00aa00aa00000000000000000000000000000000000000000000000000ee00ee0000000000000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000ee00aa00ee00aa00000000000000000000000000000000000000000000000000ee000000ee000000000000000000000000000000000000000000000000000000ececeeeeececeeee
  | 2, 4 => 0xee00eeeeee00eeee000000000000000000000000000000000000000000000000ee00ee00eeeeeeee000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00ee00ee00cc00000000000000000000000000000000000000000000000000ee00ee00ee00aa00000000000000000000000000000000000000000000000000ee00ee00ee000000000000000000000000000000000000000000000000000000ee00ee00ec00ec00000000000000000000000000000000000000000000000000ee00ee00ea00ea00
  | 2, 5 => 0xeeaa0000eeaa0000000000000000000000000000000000000000000000000000eea0eea0eea0eea0000000000000000000000000000000000000000000000000ee88ee88ee88ee88000000000000000000000000000000000000000000000000ee44ee44ee44ee44000000000000000000000000000000000000000000000000ee22ee22ee22ee22000000000000000000000000000000000000000000000000ee0eee0eee0eee0e000000000000000000000000000000000000000000000000ee00ff00ee00ff00000000000000000000000000000000000000000000000000ee00fe00ee00fe00
  | 2, 6 => 0xeeaaeeaaeaaaeaaa000000000000000000000000000000000000000000000000eeaaeeaae0a0e0a0000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000eeaaee00eeaaee00000000000000000000000000000000000000000000000000eeaacc00eeaacc00000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa
  | 2, 7 => 0xeeaaeeeeeeaaeeee000000000000000000000000000000000000000000000000eeaaeeaaeeeeeeee000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaaeeaacc00000000000000000000000000000000000000000000000000eeaaeeaaeeaaaaaa000000000000000000000000000000000000000000000000eeaaeeaaeeaa0000000000000000000000000000000000000000000000000000eeaaeeaaee00ee00000000000000000000000000000000000000000000000000eeaaeeaaeca0eca0
  | 2, 8 => 0xeecceeccaa00aa00000000000000000000000000000000000000000000000000eecceecc00000000000000000000000000000000000000000000000000000000eeccee00eeccee00000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeccaa00eeccaa00000000000000000000000000000000000000000000000000eecc0000eecc0000000000000000000000000000000000000000000000000000eec0eec0eec0eec0000000000000000000000000000000000000000000000000eeaeeeaeeeaeeeae
  | 2, 9 => 0xeecceecceecccccc000000000000000000000000000000000000000000000000eecceecceeccaa00000000000000000000000000000000000000000000000000eecceecceecc0000000000000000000000000000000000000000000000000000eecceeccee00ee00000000000000000000000000000000000000000000000000eecceecceccceccc000000000000000000000000000000000000000000000000eecceecceac0eac0000000000000000000000000000000000000000000000000eecceecce0c0e0c0000000000000000000000000000000000000000000000000eecceecccccccccc
  | 2, 10 => 0xeee0eee0eee0eee0000000000000000000000000000000000000000000000000eee0eee0ee00ee00000000000000000000000000000000000000000000000000eee0eee0e0e0e0e0000000000000000000000000000000000000000000000000eee0ee00eee0ee00000000000000000000000000000000000000000000000000eeceeeceeeceeece000000000000000000000000000000000000000000000000eecceeeeeecceeee000000000000000000000000000000000000000000000000eecceecceeeeeeee000000000000000000000000000000000000000000000000eecceecceecceecc
  | 2, 11 => 0xeeeceeeceeeceeec000000000000000000000000000000000000000000000000eeeceeeceecceecc000000000000000000000000000000000000000000000000eeeceeececececec000000000000000000000000000000000000000000000000eeeceecceeeceecc000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eeeaeeeaeeaaeeaa000000000000000000000000000000000000000000000000eeeaeeeaeaeaeaea000000000000000000000000000000000000000000000000eeeaeeaaeeeaeeaa
  | 2, 12 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeaeaeeeeeaeae000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeee0e0eeeee0e0e000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee000000000000
  | 2, 13 => 0xeeeeeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000eeeeee00eeee0000000000000000000000000000000000000000000000000000eeeeee00ee00ee00000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0000000000000000000000000000000000000000000000000eeeececeeeeecece
  | 2, 14 => 0xeeeeeeeceeeeeeec000000000000000000000000000000000000000000000000eeeeeeeaeeeeeeea000000000000000000000000000000000000000000000000eeeeeee0eeeeeee0000000000000000000000000000000000000000000000000eeeeeecceeeeeecc000000000000000000000000000000000000000000000000eeeeeecceeeecccc000000000000000000000000000000000000000000000000eeeeeecceecceecc000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeeeaaeeeeaaaa
  | 2, 15 => 0xeeeeeeeeeaeaaaaa000000000000000000000000000000000000000000000000eeeeeeeeeaaaeaaa000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeee0e00000000000000000000000000000000000000000000000000000eeeeeeeee000e000000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000
  | 3, 0 => 0xeeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeeeaaaaaa000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeee000000000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeececcccc000000000000000000000000000000000000000000000000eeeeeeeeeccceccc000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea
  | 3, 1 => 0xeeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeeeceeec000000000000000000000000000000000000000000000000eeeeeeeeeeeaeeea000000000000000000000000000000000000000000000000eeeeeeeeeee0eee0000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeeecccccc
  | 3, 2 => 0xeeeeeeeeeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeeeecc000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeaa000000000000000000000000000000000000000000000000eeeeeeeeeeeeee00000000000000000000000000000000000000000000000000eeeeeeeeeeeeecec000000000000000000000000000000000000000000000000eeeeeeeeeeeeeaea000000000000000000000000000000000000000000000000eeeeeeeeeeeee0e0
  | 3, 3 => 0xeefeeefeeefeeefe000000000000000000000000000000000000000000000000eeefeeefeeefeeef000000000000000000000000000000000000000000000000eeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeefefeeeeefefe000000000000000000000000000000000000000000000000eeeeeeffeeeeeeff000000000000000000000000000000000000000000000000eeeeeeeeffffffff000000000000000000000000000000000000000000000000eeeeeeeeefefefef000000000000000000000000000000000000000000000000eeeeeeeeeeffeeff
  | 3, 4 => 0xf000f000e000e000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000efefefefefefefef000000000000000000000000000000000000000000000000efefeeeeefefeeee000000000000000000000000000000000000000000000000eeffeeffeeffeeff000000000000000000000000000000000000000000000000eeffeeffeeeeeeee000000000000000000000000000000000000000000000000eeffeeeeeeffeeee
  | 3, 5 => 0xf030f030f030f030000000000000000000000000000000000000000000000000f010f010f010f010000000000000000000000000000000000000000000000000f000ff00f000ff00000000000000000000000000000000000000000000000000f000fe00f000fe00000000000000000000000000000000000000000000000000f000f0f0f000f0f0000000000000000000000000000000000000000000000000f000f000f0f0f0f0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f000f0000000
  | 3, 6 => 0xf0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0c0f0c0f000f000000000000000000000000000000000000000000000000000f0c0f000f0c0f000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f0a0f0a0f000f000000000000000000000000000000000000000000000000000f0a0f000f0a0f000000000000000000000000000000000000000000000000000f080f080f080f080000000000000000000000000000000000000000000000000f050f050f050f050
  | 3, 7 => 0xf0f03030f0f03030000000000000000000000000000000000000000000000000f0f01010f0f01010000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0e0f0e0f0e0f0e0000000000000000000000000000000000000000000000000f0e0f0e0f000f000000000000000000000000000000000000000000000000000f0e0f0e0e0e0e0e0000000000000000000000000000000000000000000000000f0e0f000f0e0f000
  | 3, 8 => 0xf0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f000f0f00000000000000000000000000000000000000000000000000000f0f0f000f000f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f05050f0f05050
  | 3, 9 => 0xf0f0f0f0e0c0e0c0000000000000000000000000000000000000000000000000f0f0f0f0e0a0e0a0000000000000000000000000000000000000000000000000f0f0f0f0e000e000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0e0f0f0f0e0000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0
  | 3, 10 => 0xf0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0e0f0e0000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0f0000000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0e0e00000
  | 3, 11 => 0xf0f0f0f0f1f1f1f1000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0e0e0000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0
  | 3, 12 => 0xf0f3f0f3f0f3f0f3000000000000000000000000000000000000000000000000f0f1f0f1f0f1f0f1000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fefef0f0fefe000000000000000000000000000000000000000000000000f0f0fcfcf0f0fcfc000000000000000000000000000000000000000000000000f0f0fafaf0f0fafa000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff
  | 3, 13 => 0xf1f1f0f0f1f1f0f0000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0fff0fff0f0f0f0000000000000000000000000000000000000000000000000f0fff0f0f0fff0f0000000000000000000000000000000000000000000000000f0fef0fef0fef0fe000000000000000000000000000000000000000000000000f0fcf0fcf0fcf0fc000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0f5f0f5f0f5f0f5
  | 3, 14 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000fa00fa00f000f000000000000000000000000000000000000000000000000000fa00fa00aa00aa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f1f1f1f1f1f1f1f1
  | 3, 15 => 0xfafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0faf0aa00aa00000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaf000f000000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa
  | 4, 0 => 0xfafafafafafafafa000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaaaaafafaaaaa
  | 4, 1 => 0xfcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0fcf0cc00cc00000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfcccf000f000000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fc00fc00f000f000000000000000000000000000000000000000000000000000fc00fc00cc00cc00
  | 4, 2 => 0xfcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0
  | 4, 3 => 0xfeaafeaaeeaaeeaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fe00fe00f000f000000000000000000000000000000000000000000000000000fe00fe00ee00ee00000000000000000000000000000000000000000000000000fe00fe00e000e000000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfcecececec
  | 4, 4 => 0xfefafefaeeaaeeaa000000000000000000000000000000000000000000000000fef0fef0fef0fef0000000000000000000000000000000000000000000000000fef0fef0f0f0f0f0000000000000000000000000000000000000000000000000fef0fef0ee00ee00000000000000000000000000000000000000000000000000feeefeeefeeefeee000000000000000000000000000000000000000000000000feeefeeef000f000000000000000000000000000000000000000000000000000feeefeeeeeeeeeee000000000000000000000000000000000000000000000000feccfecceecceecc
  | 4, 5 => 0xfefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeeeeeeeeeeeee000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fefcfefcfefcfefc000000000000000000000000000000000000000000000000fefcfefcf0f0f0f0000000000000000000000000000000000000000000000000fefcfefceecceecc000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000fefafefaf0f0f0f0
  | 4, 6 => 0xfefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefee0e0e0e0000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefef0f0fefef0f0000000000000000000000000000000000000000000000000fefef0f0f0f0f0f0
  | 4, 7 => 0xff00ee00ee00ee00000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00cc00cc00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff00aa00aa00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe
  | 4, 8 => 0xff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fe00ff00fe00000000000000000000000000000000000000000000000000ff00fe00f000f000000000000000000000000000000000000000000000000000ff00fe00ee00ee00000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00f000f000f000000000000000000000000000000000000000000000000000ff00ee00ff00ee00
  | 4, 9 => 0xff00ff00fc00fc00000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00ee00ee00000000000000000000000000000000000000000000000000ff00ff00ee000000000000000000000000000000000000000000000000000000ff00ff00e000e000000000000000000000000000000000000000000000000000ff00ff00cc00cc00
  | 4, 10 => 0xff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00ee00000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00fe00fe00
  | 4, 11 => 0xff11ff00ff11ff00000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff0fff00ff0fff00000000000000000000000000000000000000000000000000ff01ff01ff01ff01000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff11ff11000000000000000000000000000000000000000000000000ff00ff00ff0fff0f
  | 4, 12 => 0xffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff11ff11ff11ff11
  | 4, 13 => 0xffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaeeaaeeaaeeaa
  | 4, 14 => 0xffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffcceecceecceecc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000
  | 4, 15 => 0xffeeff00ffeeff00000000000000000000000000000000000000000000000000ffeeff00ff00ff00000000000000000000000000000000000000000000000000ffeeeeeeffeeeeee000000000000000000000000000000000000000000000000ffeeeeeeeeeeeeee000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000ffe0ffe0ffe0ffe0000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 5, 0 => 0xfff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeff00ff00000000000000000000000000000000000000000000000000ffeeffeeeeeeeeee000000000000000000000000000000000000000000000000ffeeffee00000000
  | 5, 1 => 0xfffefffefffefffe000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000000000000000000000000000000000000000000000000000fff0ff00fff0ff00
  | 5, 2 => 0xffff0000eeee0000000000000000000000000000000000000000000000000000ffff0000eecc0000000000000000000000000000000000000000000000000000ffff0000eeaa0000000000000000000000000000000000000000000000000000ffff0000ee000000000000000000000000000000000000000000000000000000ffff0000e0e00000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000
  | 5, 3 => 0xffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fefe0000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000f0000000
  | 5, 4 => 0xffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff1111000000000000000000000000000000000000000000000000ffff0000ffff0f0f000000000000000000000000000000000000000000000000ffff0000ffff00ff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffee0000
  | 5, 5 => 0xffffaa00ffff0000000000000000000000000000000000000000000000000000ffffaa00aa00aa00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333000000000000000000000000000000000000000000000000ffff1111ffff1111000000000000000000000000000000000000000000000000ffff0f0fffff0f0f
  | 5, 6 => 0xffffcc00cc00cc00000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaeeeeaaaa000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00
  | 5, 7 => 0xffffe0e0ffffe0e0000000000000000000000000000000000000000000000000ffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccceeeecccc000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000
  | 5, 8 => 0xffffeeee00000000000000000000000000000000000000000000000000000000ffffeeccffffeecc000000000000000000000000000000000000000000000000ffffeecceecceecc000000000000000000000000000000000000000000000000ffffeeaaffffeeaa000000000000000000000000000000000000000000000000ffffeeaaeeaaeeaa000000000000000000000000000000000000000000000000ffffee00ffffee00000000000000000000000000000000000000000000000000ffffee00ffff0000000000000000000000000000000000000000000000000000ffffee00ee00ee00
  | 5, 9 => 0xfffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000fffff000f000f000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffeeeeffff0000000000000000000000000000000000000000000000000000ffffeeeeeeeeeeee000000000000000000000000000000000000000000000000ffffeeeecccccccc000000000000000000000000000000000000000000000000ffffeeeeaaaaaaaa
  | 5, 10 => 0xfffffcfccccccccc000000000000000000000000000000000000000000000000fffffafafffffafa000000000000000000000000000000000000000000000000fffffafaf0f0f0f0000000000000000000000000000000000000000000000000fffffafaaaaaaaaa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000
  | 5, 11 => 0xffffff00ff000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffefefffffefe000000000000000000000000000000000000000000000000fffffefef0f0f0f0000000000000000000000000000000000000000000000000fffffefeeeeeeeee000000000000000000000000000000000000000000000000fffffefe00000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcf0f0f0f0
  | 5, 12 => 0xffffffee00000000000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaa00000000000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00
  | 5, 13 => 0xffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff000000ff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffeeffffffee
  | 5, 14 => 0xffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff11111111
  | 5, 15 => 0xffffffffeecceecc000000000000000000000000000000000000000000000000ffffffffeeaaeeaa000000000000000000000000000000000000000000000000ffffffffee00ee00000000000000000000000000000000000000000000000000ffffffffe0e0e0e0000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 6, 0 => 0xfffffffffefefefe000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeee0000
  | 6, 1 => 0xffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffeeffee000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000
  | 6, 2 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffeeee000000000000000000000000000000000000000000000000ffffffffffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xbae93878eeba661c3bae97874eeba8a1b3a4e568c8e906a1223
  | 3, 0, 0 => 0xa42517718f4baea2891a94baea26d5254baea27d9254a66567297d4b7e90771964baea26a5564a4251771224b36a2919964baea26a1254baea26a9254baea26a52e4baea26ed254baec26a5614bae97879dc4a42517713b4
  | 3, 0, 1 => 0xbaea26a5244a5246771964b7aa2771254a424a771964baec16a5964ba6a26a5964b7aa2771854b7a3a719964b42a29597d4baea2875614a62466a5964baea26dd254a4251771504b7a3a771964baea2825254baea26a5224
  | 3, 0, 2 => 0xbaea26a5414b7a3a771504bae9995a364bae986a5254baea26a5324a66568c9964b7aa26a5714baea2711254baea26a5754bae9795a374baea2831254a764674d964baecda89254baecf695254b7aa2719254a76466a5964
  | 3, 0, 3 => 0xb7aa26a53d4baea26a5234baea26a1224b7aa26a56e4baea26a56d4baea2871a94bae9d6a5254b4690945964b2a90945dc4b8ea2771254a42516a5964baea26a51f4baea2871084baea2715254bf2eba8a1e4a425175d964
  | 3, 0, 4 => 0xbaea292e374baea2875084baea26b1964c0aa2699254a7646771894baea2825504baea26a5264baecf6f5254baea2721254b8690771254baea28753d4baec0a89a94b96a2771254baec26a5194b7aa26a5744a42517718d4
  | 3, 0, 5 => 0xbaea2879084a5e568c9dc4b6aa2959084b42a2935964baea2871d14baea2879034baea2875254a5e4b771784a42516a1964b7aa26a5254a664d729964baea2889254b1ea2959d14c12a2871ca4b7a3a6a5964c12eba8a1c4
  | 3, 0, 6 => 0xa42517718e4bae976a5254baea295a354baea269d254baea26a5544baea2725254baea2719254a76467713d4baea2879064baea2905254b7aa274d964baea2875964baece771254baea2915084b7aa26a5964bae946a5254
  | 3, 0, 7 => 0xa42517713d4baea2875504bae99879964baea26cd254baea26c5254baea271d254baea2936364b7aa26a5504baea2879054b9ea2771254baea28fda94baea28757d4a42517714f4b7a9d771964baea26e9254baea26a56c4
  | 3, 0, 8 => 0xa424c771964baea26a5204b7a3a771714baea2879d14bf2a295a324bf6a26a51c4baea290ddc4b86906a5964bae9395a384a7646771254a7646771874c3a906a5254a7646771854baea26a56e4baea26d1254c06eba8a1d4
  | 3, 0, 9 => 0xa7646771964baece6a5254baea2926384b7a3a771744b7a3a7713d4a4251771254bae996a5254baea2879044baea26a5554baea28751f4baea28797d4b7a3a7716e4a6246771964baea2911964baea26e1254b02a2919dc4
  | 3, 0, 10 => 0xbaea27e5254a4251771964baea27116c4baea26e5254baea27d93d4baea26c9254baea26a5454c06a2875784baea26d9254b7aa27716c4baea26a5214b1ea292ddc4a425675d8d4baea26a5254b7aa2711964baea26a5574
  | 3, 0, 11 => 0xbaea2871a74a5246771254baec16a5254baea2871bd4baea2771284a7646771504a5e56745784baea2871dc4b7a3a771254
  | 4, 0, 0 => 0xb96a2959dc6596eba8a566a57b5b6aa2959dc6596eba8a4d6a5965baea2959dc5b96eba8a54771965baea2871dc7296eba8a486a5965bae99959ca6596eba8a886a5965baea2771964a56eba765674d965baea2771ad6596ebb72a2959965baea26a5a54956de8e9dc310a25
  | 4, 0, 1 => 0xbaea2915dc6596eba7e56771965baea2824ec1e96ebb82a2771505baea2936386596eba8a567719c5baea29360765970ea4256771255baea2879dc659400baea26ed254baea295a367456eba8a56771115baea29e5b74956eba8a80771255b86906a4ec2896eba8a56779965
  | 4, 0, 2 => 0xbaed3a8a565f5690931dc3b0a25baea2959960f56eba8a517713b5bf6a2959dc4716eba5e56771965baea26a4cc1e96eba8a56819505baecc959dc5856eba8a56721965baea2959c65b96eba8a56771745baea295a2a7716eba8a567713d5b8690959dc659709a8a466a5965
  | 4, 0, 3 => 0xbaea292e38771702a8a56699965c26a2919d36596eba8a56719745baea26a5251e96eba8a567712c5baea2901a96596eba8a567193d5baea293ddc6596eba8a4d869965baea295a374956ebb3e566f5965baea26a52514d704a8a5680d965baea2879bd6596eba8a56771205
  | 4, 0, 4 => 0x2eba89b7495298919dc3b0a25baea2959a96256eba8a56819675baea2981a9659400b7a3a771964baea2959dc6316eba8a56771375baea2959dc6796eba89a95b8ec5baea26d1253b16eba8a51771225baea2a31a94f56fda8a46771965bfaa2959dc4cd6eba8a568c9085
  | 4, 0, 5 => 0xbaede8e9dc6596eba8a56819835beeeba89a94956ebb1a56771425baea27d8c42896eba8a4b771255baea2959dc5956eba8a517718f5baec2a89a96596eba8a56771a15baea2959ee4f56ebb8a3a771255baea26a5784956fcbaea295a385baea2959d66596eba8a56771595
  | 4, 0, 6 => 0xbaea295a1e4216eba8a56771775baea2959ca5f56eba8a56770685baea295a226596eba8a56771555baea26a5503116eba8a69771965baecca5e567716eba8a566b9965baea2959a956d400b7aa2771254baea2959d36256eba8a5a771255baea2945dc541701a8a56745785
  | 4, 0, 7 => 0xb7aa2710ec28970ea4256771965baea2959dc6096eba89dc6a5575c0aa2959ca6596eba8a56770f45c12a2935ca6596eba89a9310825baea29a9dc4956eba8a56771585b7aa2959a9659709a7646771965a7646770ec2896eba8a38879085bae99959dc4956eba8a56755965
  | 4, 0, 8 => 0xbaea2959dc5fd6eba8a56771255a4251770ec1e56eba8a56771875c06eba8a1e7716eba8a56771575baea2959dc6156eba8a56875965baea2991dc4956eba8a1e771505baea2771a94956eba89a9585255c26eba89a94956ebb7aa2771255baea2929dc6596eba8a56735255
  | 4, 0, 9 => 0xbaea29599613d6eba89bd6a5255baea29b9dc4956eba8a568dd965bae9e959dc6596eba89f5770c45baea294ddc6596eba8a566a55f5baea26a5252f16eba8a566ad965baea2718c41e96eba8a566d13d5bae93959dc6596eba8a567715c5bfea2959dc5196eba8a56899035
  | 4, 0, 10 => 0xbaea2959dc5456eba89a9494635baea2979dc4956eba8a476a5965baea26a4da1e96ebb82d1a89965bae99959dc6016eba8a56719255baea2959ce4f56eba8a567715e5baea29bddc4956ebb82caa89dc5baea2879a94956eba7656771895baee0a89a96596eba8a56771215
  | 4, 0, 11 => 0xbaea2959dc5156ebb8a3a771965baec5a8a567716eba8a82771255a7646771963b16eba8a56771095baecfa89a94956eba8a76771255b7aa26a4da2896ebb2e56771615baea2a31a94956eba8a1c811dc5baea29e9a96596dea89a9658a25baea2a31a955d6eba8a1e420a25
  | 4, 0, 12 => 0xbaea2959dc5bd690945dc3b0a25baea2959a95c56eba8a5675d8e5b7a3a770ec2416eba89a9494ec5baea292ddc6596eba89a9494725baea27dcc41c96eba8a7c959dc5baea2959ee4956eba89a955cec5baea2959dc6016eba8a1d658a25b8adea89a96596eba8a0a2f07a5
  | 4, 0, 13 => 0xbaea2909dc4956ebb2a56771615baea2959dc4f96ebb8aa2771255baea2959a96396eba8a5175d965baea2959dc52d6ebba2a2771255bae99959dc6596eba8a568ad505baea2959dc49d6ebb8aa2771855baea2959d15e16ebb8a3a719965c26a2919dc6256eba89a9658355
  | 4, 0, 14 => 0xbaea29addc49570ea4256771505baea2a0ddc4956eba8a5679d965baea2959dc6296eba8a516a5965bf2a2959ca6596ebb3a56771965baea2959cd6596eba8a4b69d965c3a90959dc63d6eba8a7f6a5965baea26a5250e16eba89c6494a25baea295a264216eba8a568dd7d5
  | 4, 0, 15 => 0xbaec1959dc4956eba9256771965baea2959dc6416eba8a56905965baea2965dc6596eba8a4d810ec5baea2959dc5316ebb46566f5965baea2959dc6596eba8a1e659085baee0a75dc6596eba8a49771965baea295a0f4f56eba89dc6581b5baee2a89c64956eba89b43107a5
  | 4, 1, 0 => 0xbaea29b9b44956eba8a56719965baea2879a96596eba89dc6ed255baea2945dc6356ebb32a292ddc5baea2959d74f56eba8a6c771255baea29dddc4956eba8a568e1035baea295a277716ebb863a771965baea3959dc6596eba8a566a56e5baea29a2567716eba8a566d1255
  | 4, 1, 1 => 0xbaea2a31a96596eba8a56771865baee2a89a95c5690945dc658ec5baea2959a95d16eba8a567712e5baea2959a94f56eba8a56770ff5baea2959a76596eba89a9495035baec2959dc5856eba8a56771685baea2899a94956eba8a56725965c06eba8a568dd6eba8a3a6a5255
  | 4, 1, 2 => 0xbaea2959dc62d6eba8a23771255baea2959dc5c96dfa41dc3b0a25baee1a89dc4956eba8a1c770ec5baecaa5e567716eba8a56771995baea2959eb6596eba8a74771965bae99959dc5f56cda8a463b0a25bae97959a9659400bada94941d4baed1a8a564f56ebb32566a5615
  | 4, 1, 3 => 0xbaea2959af6596a2a42466a5965b7aa26a4ec1e96eba8a56771565baea2959dc4e56eba8a46771255baea2959dc4ed6ebb8a3a771505baea2959ba6596eba8a567b9965baea2719964956eba89a9494d35baea2959d86596eba8a46771855baea295ddc6596eba89a9310865
  | 4, 1, 4 => 0xbaea2959dc5f56eba89b7310825baea2959dc6216eba8a56771815bae96959dc5416eba8a56771495bf6a2959dc5e16eba6e56771965baea295a146596eba8a4b771505c02a2959dc5e16eba89a94f5255baea2959ed6596eba8a5674d3d5baea2939dc6596eba89a94946f5
  | 4, 1, 5 => 0xbaea26a4d02196ebb8aa26a56e5baea295a19591701a5e56771785baee4a89dc4956eba6656771505baea2959dc4896eba89dc6dd255a62466a4ec2896eba8a568653d5baea26a5251196eba8a56891dc5baea26a56e2896de8e9dc3b0a25b9ea2959dc6596eba89b4494a25
  | 4, 1, 6 => 0xbaed2959bd6596eba89a9494935baea2959f36596eba8a56881dc5baea2959dc2a96eba8a567718f5baea295a194416eba8a566cd965baea2959b16596e9a89a93b0a25baea2959c76596eba89a94943b5b7a3a718ec2896eba8a568e1085baed3a8a4d6596eba89bb494ec5
  | 4, 1, 7 => 0xbaea2a29a96596eba8a566d1965baea26a525465704baea2879965baec1959dc6596eba8a56771505ba6a2959dc65969d919a93b0a25c2290959dc6596ebb8aa26a5745baea26a52542170ea425675d965baea2959e16596ebb8aa26a53d5baeb8959dc4f56ebb4e566f53d5
  | 4, 1, 8 => 0xbaea2959c65416eba8a566a5855baea295a384196e0b7aa2771965baea2959dc6116eba8a266a5965c3ad1a42566596eba89a9478a25c3acaa42567716eba8a5675d255a7656919dc6596eba8a56771245c3a90959a96596eba89a93107a5baea2959bf6596eba76567713d5
  | 4, 1, 9 => 0xbaea26d1964956eba8a56771385baea28e1a94956eba6656771835baea2959a94956eba8a516a1965a764674cec289704a8a567293d5baea29f9dc6596eba8a566a5875b7aa26a4c42896eba8a076a5255baea295a254956ebb76a2959085baea2959dc05d6eba8a566a5575
  | 4, 1, 10 => 0xbaea2771250696eba8a906a5255baea2935ca6596eba8a567717e5c3a90959dc6356ebb0ea2959dc5baea29b9a94956eba8a0d771255baea26dd253b1690945dc30ca25baea2935dc4f56eba8a8c6a5505baed1a8a564956eba89a96596e5b7a3a771963b16a2a7646771965
  | 4, 1, 11 => 0xb7aa2959dc5c56eba8a566e1965b7aa2771253b16eba8a79771255baea2959dc60d6eba8a5674d255baea2959d361d6fdbaea26a5255baea2869a94956eba8a56771755baea2959ee541709a8a467713d5baea26a4d01e96eba665685ca25baea2959d36156eba8a5688d035
  | 4, 1, 12 => 0xbaea292da96596eba5e56745965baea26a5572896eba8a566a5805baea2935dc4dd690945d73b0a25baea2919a94f56eba8a56771325baea295a194956ebb8a3a6a5965baea2959dc68969d919dc658a25baee0a89c46596eba8a56771a35baea295a2c4156eba8a5678d965
  | 4, 1, 13 => 0xbaea295a0f6596eba8a5676d965002dea89a96592eba8a5a6a5965c26dea89dc659690945a93b0a25002eba8a1e4212eba8a56771415baea29d5dc4956eba89a9494a25baea26a525105701a8a568dd785baea2975dc6596eba8256771965baea26a4da2416eba5e56771785
  | 4, 1, 14 => 0xbae9d959dc61569095a51771965baea29a9a96596ebb8aa26a5255baea295a016596ebb4e566f5255bae99959a96596eba8a56770b55a7646770e52896eba8a567711f5baea295a367716eba89dc699255baee0a89dc5b16ebafaa26a5255baea295a2e7716d1a42513b0a25
  | 4, 1, 15 => 0xbaea2959dc5b56ebb3a566a5965baeeaa89a96596eba8a56871dc5002eba8a1d6592eba66568e1965baea2959964296eba8a566d1505baea2959b74f56eba7656771255c12eba89a94956eba8a1e771615bae9d959dc61d6eba665681d965a4251770e82896ebb4699959965
  | 4, 2, 0 => 0xbaea2959dc4fd6eba8a567b9a25baea2872177716eba8a56771935baea2959dc6556eba8a646a5965baea295a366f56eba89dc494505a8a90945dc659703a8a56729965baea2a0da94956bba4251770a25baedea89a96596dea8a567716e5baea2959d76596eba425675d965
  | 4, 2, 1 => 0xbae9995a1a659704a8a56729255b7aa2959dc4f56ebb2aa2959dc5baea2959d06596eba8a567712a5baea2959dc48d6eba8a56701965baea2959a9659690945dc3b09e5c0aa2919dc659701a8a4b771785baea295a234216eba8a56865805baea295a256596ebb12567712f5
  | 4, 2, 2 => 0xc26a2919dc6156eba89a9659575baea29bda96596eba8a56771535baea2959e96596ebb02a2959dc5baea2935dc4956ebb0a56771195002eba89c64952eba8a48771255baea2959dc5d96eba8a566f9965baea2a21dc4956eba8a567719f5b7aa2959dc5d16ebb46a2959965
  | 4, 2, 3 => 0xbdeeba89a94956eba8a567718d5bae9c959dc6596eba42567718d5c26a2919dc4956eba89a9659255baea2959bb4956eba8a567712d5baea29e1dc4956eba8a566d9965baea2959d3659709a8a46771875baee6a89dc4956eba8a568e1d15baea2959dc5c1708a8a46771965
  | 4, 2, 4 => 0xbaea2959b26596eba6256771965baee0a89dc4f56eba8a56865965c06a2959dc5e16eba8a236a5255baea27e9dc4956eba8a1c770a25baea2829dc4956eba89dc4943e5baec7959dc5856eba8a56771925baea2959dc5396ebb56a2959965a4251771962896eba8a567b1965
  | 4, 2, 5 => 0xbaea2959a95f56eba8a87771965baea2959a96056eba8a4d771805baea26a5253756eba8a566e5965baea2945dc6396eba8a568193d5b82a2919dc6596eba8a566585f5c12a2959ca6016eba89f77713d5baea291ddc4f56eba8a466a5255baea2959dc4996eba8a56745255
  | 4, 2, 6 => 0xbaea295a385f56eba8a56775965baea2959960656eba8a567e5965c1299959ca659701a8a568c9dc5baea295a075f56ebb8aa26a5965baeb8959dc6596eba8a56799965baed3959bd6596eba8a517714f5baea26dcc41e969d919dc3b07a5b7a3a6a4ec2896ebad6a26a5255
  | 4, 2, 7 => 0xbaea2959dc6516eba8a5675d505b7aa2770c41e96eba89a9474ec5baecca89a94956eba8a568a5045baea5959dc6596eba8a566dd255b7aa26a4ec2416eba8a4d7714b5baea26ed252896eba8a56771975bae99935dc6596eba8a5675d8f5bae9d959dc6596de95a3a771965
  | 4, 2, 8 => 0xa42516a0ec2896eba8a566a5505baea295a37585704a8a56729965baea292ddc5e16eba8a56885dc5baea292dd16596eba8a5687ddc5002eba89a95b92eba8a568697d5baea2959dc4f16ebb8aa274d965002eba89b44952dea8a3a771965baea2959a963d699935ca3b0a25
  | 4, 2, 9 => 0xbaea2959dc4ad6eba8a37875965c26a2919dc6596eba8a566ed965baee08e9dc6596eba8a56771915baea2a0dbb4956eba8a517713d5baea2959dc529704b42a2959965baed1a8a565416eba8a567717b5baea2935dc6596eba8a1c771965baea295a306596dea8a56771255
  | 4, 2, 10 => 0xbaea26dd2528969d919dc310a25baed0959bd6596de8e9dc368a25c06eba89a94956ebb86a26a5965b7a3a771962896eba89a9541255baea26a5252e570eb8290771965002eba89a91192eba8a5674d505b42a2934ec2896eba8a56771625baea295a0645d70ebaea26a5255
  | 4, 2, 11 => 0xbaee2a75dc6596e2b7a3a771965baea26a5254716eba8a56865505baee0a89dc4956eba8a466a5965baea2a16566596eba8a56745965baea2959a95f96eba89a9310905baea2a05dc4956eba8a1e7713d5baea2959a86596eba8a566a9965baea2959dc6816eba8a0d6a5255
  | 4, 2, 12 => 0xbaea29e9dc4956dea89dc494a25baea2931dc6596eba8a566d5965baea2959f66596eba8a796a5255baea2959a960d6eba89dc494605baea295a064956eba8a5673d505baea295a284f56eba89f7771255baea291ddc4956eba8a5677d965a4251770ec1e96eba89bb659255
  | 4, 2, 13 => 0xb8adea89dc4956eba8a568d9085baea2959dc5356ebb8aa26a5505baed3959bd5416eba8a4674d965baea2935dc5f56eba8a56825965baea2959a96896ebabe56771965002a26a5250312eba8a56771525baea2949dc6596eba8a1d659785baea2959dc625704a8a567297d5
  | 4, 2, 14 => 0xbaea295a366a56eba89a9699255baea2959dc56d6ebb4ea26a5255b7aa2771a96596eba89a94940c5bae9995a043b16dea89a93b0a25baea2879dc421701b1ea2959dc5c3a90959dc639400baea24943b4bae9d959dc541703a4256771965baea2959b76596eba56567713d5
  | 4, 2, 15 => 0xbaea2959b06596eba8a7f771255baea26dd964956eba8a567f1965baee0a89dc5bd6ebb32a2959d15c12a2959ca5416eba8a567659650029d919dc65929d919dc3b09b5bae9a959dc6596dea8a56771965bae94959dc4956eba8a567715a5baea2955dc65970ea4251771965
  | 4, 3, 0 => 0xc26a2919dc5416ebb6ea2959dc5baea2a31a956d6eba7646771965a4251770c4289702a8a466a5965b7aa2959c66596eba89a9494c45002eba89a94952dea89d33b0a25baea2945dc4956eba8a4d771505002eba89a955d2eba8a1d771965baea2921dc5416eba8a1d3b0a25
  | 4, 3, 1 => 0xbaea2959ea6596eba8a0a771505baea2a2da96596eba89b43307a5baea2771c64956ebb36a2959965bae9795a387716eba8a56751965baed1b2aa2959700a4256771965baea2959dc57d6ebb8a3a771715baea2961dc6596ebb2aa2959a95b7aa2771964956ebb3e56695965
  | 4, 3, 2 => 0xbaea2959dc5516eba8a567bd965baea2959e26596eba8a466a5505baea2821dc1e96eba8a56769965baea2959c46596eba8a56770345baea26a5960696eba8a1e771255baea26a5964716b2a4251770ec5baee0a89dc6596eba8a5675d8d5baea295a0c65970ea42567713d5
  | 4, 3, 3 => 0xbaea2959dc5016ebb3ea2771255bae97959dc4956eba8a56771185baea2959dc5cd6eba8a50771965baea2959dc575704a8a56729835b7aa26a5963b16eba8a566a58d5baea2879083b16eba8a56819965a42468e9dc6596de8e9dc3b07a5baea2959dc4d96eba89ca6a5255
  | 4, 3, 4 => 0xbaea2959dc5f1704a8a568c9965baea2875963b16ebabe56771505baea2959dc5b16eba62566a5965baea26a53d1e96ebb4e99959965c06a2959a95e16eba8a56791965baea27e9a94956eba8a5f771965baea2a25a96596eba8a4d771835b7a9d770ec2896eba8a8c6a55f5
  | 4, 3, 5 => 0xbaea295a3f7716fda8a4677125500290945dc6592eba8a56715965baea26a5250756eba8a4d85ca25baee0a89dc5c96eba8a56771715baea2959dc66d6eba8a566dd505baea26a5250a56eba8a756a5965c12eba8a568d96a2a4246771255baee28e9dc5b96ebb62a2959965
  | 4, 3, 6 => 0xbaea2935dc47d6eba8a36871dc5baea2719253b16e3a8a56771965baee28e9dc5d16eba8a567713a5baee28e9dc4f56eba8a5c771965002eba8a1c7712eba8a567718e5baea26a5251b96eba5256771965c12a295a367296eba8a63771255bb2a2959dc6596eba89a9494895
  | 4, 3, 7 => 0xc12a295a166596eba5e4b771965baea2959fc5416eba8a568dd085baea2945dc6596eba8a567a1965bae90945dc6596eba8a56749965baea29ce567716ebb0aa26a5255baea2959dc53d6eba8a4b7713d5b7aa2959dc5416eba8a6d771255baea2959c65c56eba76566a5965
  | 4, 3, 8 => 0xbaea295a216a56eba89dc6a56e5bae99959dc4f56fca8a56771785baea2771b44956eba8a56771985baea1959dc659702baea26a5255
  | 5, 0, 0 => 0xbaea29ca56771966c12d0a8a563b0a26c1aeba8a56771966baea2935dc3b0a26baea2959dc6582c6baea2959dc3b0856baea2959dc6a5506baea2959dc3b0786baea2959dc6586a6baed3a8a567713d6baea2959dc5e4c46baee2a8a56719966baea2959dc658126c12a2959dc729966baea2959dc3b0976baea2959dc4f40c6
  | 5, 0, 1 => 0xbaea2959dc288326baea29de56771966baea2935dc308a26baee08e9dc3b0a26baea2919dc494a26baea2959dc3b0866002eba8a1e771965baea2959ee658a26baea2959dc59c936beea2959dc5e4dd6baea29ee56771966baea295a07771506baea295a19658ec6c06a2959dc5e0ec6baee2a89dc659256002eba8a567716e5
  | 5, 0, 2 => 0xbaea2959dc5aca26baea2a0ddc659256baea2959dc4f5336baea2959a93107a6baeb4a8a56771966baea2959dc6ed966baea2959dc3b0af6baea2959dc5a8ec6baea29b256771966c26a2919dc3b0a26baea2959dc705966baea2959dc658016c06eba8a568e1dc6baea2959bb3b0a26baea2959dc3b0b46bdea295a03770ec6
  | 5, 0, 3 => 0xbaebe959a934ca26002ebb3256771615baea2959dc658716baea2a4256771506baeb9a8a567713d6baea2959dc4f4c46baea2959dc5f4a26baea295a3a6a5966c3ae0a41dc3b0a26002eba8a56771745baea295a1934ca26baea29ba566d1966baea2959dc3b0b16002eba8a567713d5baea295a0b770a26baea29ba56771506
  | 5, 0, 4 => 0xbaea2959a83b0a26baea2959aa3b0a26baea2959dc658da6baea2959dc658186baea2959dc58cec6baea2959dc590c46baea295a1a771506c3aeba8a56771256baee2a89a9658ec6baed0959bd3b0a26bdeeba8a56771966baed3959bd658ec6baea2959a9659036baee1a89a93b0a26002eba5e56771965baee28e9dc3b07a6
  | 5, 0, 5 => 0xb8ade8e9dc3b0a26baea295a07771676baea2959dc658b36baea2959dc5e1616baea2959dc745966baea29e5b7310a26baea2919a93b0a26baea2959dc658086bae9d959dc658ec6baea2a16563b0a26baea2959d13b0a26baea2959dc541256baea2959fa3b0726002eb959a96581d5002eba8a56770465baea2959dc5e8726
  | 5, 0, 6 => 0xbaea295a10771966baea2959dc440c46baea2959dc438ec6c12eba8a567717d6baea295a38420a26baea2959dc3f8a26baea2959dc658626baea295a23771966baea2959a93b0966baea2a31a93b0866c06eba8a56771256c3a90959dc310a26baea2919dc6a5966baea2959dc3b0ae6baee2a75dc3b0a26baee1a8a56771966
  | 5, 0, 7 => 0xbaea2959dc4951c6baea2959dc658e56c4eeba8a56771966baea2931dc3b0a26baea2959b53b0a26bae99959dc3b07a6baea295a46771966baea2959f63b0a26baea2959dc659026baeb6a8a56771966baea2959dc3b8a26baea2959dc310906baea2959dc3b0746002eba89a9658295baea29e5dc3107a6baea2959a9658d36
  | 5, 0, 8 => 0xbbeeba8a56771966baeb0a8a56771966baea2959dc658dd6c12a2959ca658ec6c3ab2a4256770ec6baea2959a945ca26c26eba8a56771896baea2959dc400a26baea2949dc3b0a26baea2959dc540666baea2959dc658246baea2959dc7293d6baea29a9dc3b07a6baea2959a96586f6baea2959dc63ca26baeb9959dc34ca26
  | 5, 0, 9 => 0xbd2a2959dc3b0936baea2959dc364a26baea2935dc658ec6baea295a1a420a26baea2959dc658076baea2959dc3b0736baea2959fe771966baea2959b4658a26baeb5a8a56771966baea2919d33b0a26baea295a093b0a26baea2959dc540a26baea2959a9540ec6baea29e656771256baeb1a8a56771966baeaf959dc3b0a26
  | 5, 0, 10 => 0xbaeada8a56771966baea295a2d771966baea2959dc3b07a6baee2a8a56771506baea2919dc659256baee4a8a56771966baea2959a93b0826baea2959a9330a26baea2959dc6dd966002a2959dc4940c5baea26a4c42887a6c0e90959dc3b0a26baebea8a56771506baea295a176a4a26baea2991dc3b07a6baea2959b73b0a26
  | 5, 0, 11 => 0xbaea2955dc3b0a26baea2959dc4f41d6baea2959a9494a26c3a90945dc3b0a26baecca8a56771966baea295a0d2f0a26baea2959dc3f47a6baea2959a96583b6baea2959dc4f4296c12eba8a56771506c26a2919dc658ec6baea2959dc6582f6b7aa2771a93b0a26baea2959bb658ec6baea2959dc541056baea2959a9288596
  | 5, 0, 12 => 0xbaed3a8a56771256baea2959a9658936baea2959dc4940c6baea2959d93b0a26baea2959dc6583c60029d919dc3b0a25baeb4959dc3b0896baea2959dc70d966bae9a959dc3b0a26baea2959dc510a26baea2959dc4f4896b7aa2959dc3b0a26baea2959dc658576baea2959dc6597d6c06eba8a4b771966baea29b9dc3b07a6
  | 5, 0, 13 => 0x30ea4256771965baea2959f5770ec6baea2959d1658ec6bc6eba8a56771966baea2959a9659086002a2959dc1040c5baea2959dc4c0c46baea2959c63b07a6baee28e9dc310a26baea2959dc4f46e6baea2959b03b0a26baea2959fc3b0a26baea2959dc3e8a26baea2959dc59ca26baea295a073b0706baea2959dc658566
  | 5, 0, 14 => 0xb7aa2959c63b0a26baea295a3b770ec6baea2a31a93b07a6baea295a38659086baea295a04770ec6002eba89dc6a5255baea2959dc4d0c46baea2959dc3b09d6baea2959a9388a26baea295a3685ddc6baea295a07659086baea2959dc50cec6baea2959dc3b0b26002eba8a564f4385baea2919a9658ec6baea2959dc3b0a56
  | 5, 0, 15 => 0xbaea2959dc3b08b6baea2959d73a0a26baecf959a53b0a26002eba8a56771875baea29e5dc494a26baea2959dc60ca26baea2959dc3104c6bae9d919dc3b0a26beaeba8a56771966bbaeba8a56771966002eba8a56771575c0aa2919a93b0a26002eba8a56771855baea2959dc659696baea2959dc44ca26baea2959dc6586d6
  | 5, 1, 0 => 0xbaea2959ee3b07a6baea2959dc6249b6baecda8a563b0a26baea295a076a5966c3aeba8a56771966baea2959d43b0a26c3aeba4256771966baea2959dc624ec6baea2959dc658206baea2959dc494c46bae99959dc310a26baea2959dc3b0b66baea295a2f771966baeb3a8a56770ec6baea2961dc3b0a26002eba8a56771255
  | 5, 1, 1 => 0xbaea2959fa3b06f6baea295a1a659086baee0a89dc3b0a26bdeeba8a56771506baea2959dc658c06002eba8a6e771255baea2959a93a0a26baea2959dc659506baea295a386a5966baea2959dc658b96002eba8a568dd965baea2959dc688a26baea295a0c3b0a26baea2a32567715b6baea2959ea3b0a26baea2a2da93b0a26
  | 5, 1, 2 => 0xbaea2a2e56771966baea29ba566a5966bdea2959dc3b0936baea2945dc3b0796baea2959c43b0a26baea295a0d771966baea2959d73b09e6baeb5959dc3b0896baea2959b7658ec6c12eba8a56771836baeb0959dc3b0896bdaeba8a56771966baea26a4ec2881a6baea2959dc6582e6c06eba8a56771966baea295a046f4ec6
  | 5, 1, 3 => 0xbaecaa8a90959dc6baed1aeea2958a26002eba8a56770415baea2959dc6591c6baea295a06771966baea2959dc6586b6baea2a42566a5966baea2959dc658886baea2959f73b0726baea295a063b0a26a42468e9dc3b0a26baea2959dc658546baea2959dc658826baea295a1a388a26baebba8a566a4a26baea2959e23b0a26
  | 5, 1, 4 => 0xbe2eba8a56868a26baea2959a9659256baea2959dc729256baea295a07310726baea295a46771506baea2959dc658f16baea295a36770a26baea2959dc328a26baea2959a93b09e6baea295a1a6a5966baea295a19388a26baea2959dc310a26baea2959dc56cec6baed1a8a90959966baea2959dc448a26baea2959dc6581a6
  | 5, 1, 5 => 0xbaeaea8a56770ec6baeb0a8a56771506baea2959dc659676beea2959dc374a26bae98959a93b0a26baea2959dc540dd6002ebb8a3a771965baed3a66563b0a26baee0a89dc3b08e6b7aa2959dc658ec6baea2959dc324a26baea2959dc598a26baea2a25a93b0a26baea29e656771966c12eba8a5685ca26baea2959dc658706
  | 5, 1, 6 => 0xbaea2959d7658a26baea2a2656771966baea299a56770ec6baeb2a8a56770ec6baea29bddc310a26002eba8a4b771965baea2959dc3b04b6baea2a32567715f6baea2959a9430ec6002eba8a56771805002a2959dc6580c5baea2959dc378a26baea2959dc4f4536baea2959dc3a09e6baeb5a8a56771506baed8a8a563b0a26
  | 5, 1, 7 => 0xbb2a2959dc3b0a26baea2959dc3b080600290945dc3b0a25baea2959c53b0a26baea2959dc658526baea2959dc658696002eba89a9494ec5baea2959dc4f47a6baea2959dc3cca26baed9a8a56771966baea2959dc6583a6baea29d5a93b0a26baee0a89dc360a26baea2959c6310a26c12a295a17728a26baea8a8a56771966
  | 5, 1, 8 => 0xbaea2959dc340a26bdea2959dc659786baebd959dc34ca26002eba6656771965baecaa8a56770a26baeb0959dc3b0766002eb771960a41d5baea2959dc658056baea2959dc494296baea29d656771966baea29e5dc659256baea2a31a9310a26beeeba8a56771796baea2959a9658a26baea2959a9658416baea2959b43b07a6
  | 5, 1, 9 => 0xbaea29b9b43b07a6bae9d959a93b0a26baea2959dc699966baea2959dc658236baea2959dc494896baebea8a566a5966002eba8a56658355baed3a8a56771966baea2959dc6582a6baea2959dc57cec6002ebb8aa2771255b8ea2959dc3b0a26baea2959dc4941d6baea2959dc6580c6baed1a8a56658a26baea2959a9368a26
  | 5, 1, 10 => 0xc12eba8a566a5966baea2959dc2885c6baea2959dc658406baea2959dc520a26baee0a89dc658ec6baeb5a8a56771676baea2959ee310a26baea2945dc3b0a26bae99959dc3b0986baea2959e83b0a26bae90945dc3b0a26baee2a8a566a5966baea2959dc4946e6baea2959d23b0a26baea2959dc689966c06ebb32a2959dc6
  | 5, 1, 11 => 0xbaebe959dc34c7a6c12eba8a5681d966baea295a06658ec6baea26a596494a26baea295a0a2f0a26baec2a8a56771256baea2959d3658a26baea2959dc688b36baea2959a9394a26c12a2959ca388a26002eba8a83771255baea1959dc3b0a26002eba8a56494385baea2959dc3c0a26c12a295a163b0a26baea2959dc6f1966
  | 5, 1, 12 => 0xbaea2771ad3b0a26baea2959dc658c46c3aeba8a567718f6baecba8a56771966baea2959dc658506baea2935dc388a26c12eba8a568e1966baea2a0e566a5966002eba8a56771965baea2959dc3b09b6baea2959dc541426baed3a8a566f5966bdeeba8a56818ec6baecaaeea2959dc6beeeba8a567713d6baea2959dc634a26
  | 5, 1, 13 => 0xb96a2959dc3b0a26baea2935a93b0a26baea2959dc3b4a26002eba8a56770455baea2a7656771966baea2a31a9340a26baea295a36771966be6a2959dc304a26baea2921a93b0a26bae99959ca3b0a26baea6a8a56771966baea2959dc6589e6baea2a21a93b0a26baea2959dc6582b6bae9d959d33b0a26baeb9a8a56771966
  | 5, 1, 14 => 0xbeea2959dc658dd6baea2959dc310b36baea2959dc5e4bc6baea2879dc3b0a26baea2959dc3b07f6c3aeba8a56771506baea2959dc390a26baea2959dc3b0986baea2959dc468ec6baea2959dc658146baea295a19658a26c06a2959dc5e0a26baea2959dc3b08f6baea2959dc658066baea2959de3b0a26baea2a3a56771966
  | 5, 1, 15 => 0xc26a2919a93b0a26baea2959dc3b04d6c12eba8a56869966bae9f959dc3b0a26baea295a4d771966002eba8a56719965baea2959dc3bca26baea2959d3394a26baea295a48771966baea2959a93b0866baea2959dc3b0ad6002eba8a56104385baea2a2256771966baea2959dc658bb6baea2959dc3b09c6baea2936073b0a26
  | 5, 2, 0 => 0xbaea2959a94f4c46bdaa2959dc3b0936baee6a8a56771966baea2959dc45c7a6baea2959dc540826baea2959dc5e1086baea2959fb770ec6baea2959c83b0a26002eba8a566a53d5baea295a0b6a4a26baed6a8a56771966c26eba8a567713d6baea2959dc5c4ec6baea2959dc450a26baea2959dc4f52f6b8690959dc3b0a26
  | 5, 2, 1 => 0xbaea2959dc638ec6c12a295a033b0a26002a2959960e00c5baee2a89a9658a26bdeeba8a566a5966baea2959b73b0826baed3959bd658a26c26a295a46771966baea29e256771966baea2959dc729966baea2959f0771966baea2959dc669966baea2959dc5406b6baea2959dc675966002eba8a8c6a5965bae97959dc3b0a26
  | 5, 2, 2 => 0xbae9d959dc658a26baea29e656771506baea2959dc6583e6baea293ddc3b0a26baea2959dc3307a6baea2959dc658216baed0a8a56771966baea29c256771966baee2a89a9368a26baea2959dc4f4bc6baea295a177707a6baea29361a3b0a26baea2959dc658d06baea2959b4310a26baecf959bd3b0a26baecaa8a56771966
  | 5, 2, 3 => 0xbaea2959dc658df6baea2959dc494536baea2945dc658ec6c0aa2959a63b0a26baea2959dc3b0496baea295a236a5966baea2959fa771966baea2959dc6f53d6baea2959dc1e8596002eba8a46771255baea2959dc3b0b06baea2959dc36ca26c26a2919d33b0a26002eba8a567b9965baea2959dc5e8a26baea295a0a771966
  | 5, 2, 4 => 0xbaea2959dc659016baea2959dc658296baea2959dc5e4ec6baea2959dc6598d6002de8e9dc3b0a25baee28e9dc3b0906002eba8a567717d5baea2959dc658166baea2959dc4f4636baea29e5dc4f4c46baea2959dc4947a6baea295a40771966baea295a466a5966baea2959ca6f5966baea29b9dc3307a6002a2959dc5400c5
  | 5, 2, 5 => 0xbaeb5959dc584ec6baec9a8a56770a26baea2959fd3b0726baea2959dc658896baea2a3656771966baeb5a8a566a5966baea2959dc658336baea2a32567713d6baea2959a9540a26baea295a1a2f07a6bae9d959dc394a26baea2959dc658116baea2959dc6581d6baea2959a9658dd6c12a2959ca658a26c46eba8a56771966
  | 5, 2, 6 => 0x2eba8a56658385baea2959dc5e1256baea299656771966002eba8a568e1085baea2879dc658ec6baea2959dc3887a6c06a2959dc659786baea2959dc6586e6baed3a8a56771506baea298256771966baeb7a8a56770a26baea2959dc5400c6baea2935dc658a26baea2959dc5b8ec6baea295a17811dc6baea2959d73b07a6
  | 5, 2, 7 => 0xbaea2959dc5d0ec6baea2959dc3eca26baea29a5dc3b0a26baea2959dc4f4ec6baed1a8a563b07a6002eba8a567718f5c26a2919dc658a26baea2959dc38ca26baea2959bb658a26baec2a8a56771966baea2959dc3a8a26baec4a8a567713d6baea2959dc4f4726baea2959a93b07a6baea2959dc658866baede8e9dc3b0a26
  | 5, 2, 8 => 0x2eba8a56771505baea2959dc3a07a6baea2959dc590ec6baea295a38771616b7aa2959a93b0a26c269d919dc3b0a26bae97959dc658ec6baea29b9a93b07a6baecc959dc584ec6c0aeba8a56771966beeeba8a56771256baea2959d53b0a26baea2959dc63c9e6c12eba8a4d771966baecca8a566a5966baea295a37659786
  | 5, 2, 9 => 0xbaea2935dc3b0786baea2959d33b07a6baebba8a567707a6002eba89a93107a5baea2959d1658a26baea295a19658dd6c3a90959dc3b0a26c0aa2959ca3b0a26baea2959dc695966c12a2935ca3b0a26baea2959dc3b0486baea295a02771966baea2959dc540c46baea2959a959ca26baea295a1a2e4a26002eba8a566d1965
  | 5, 2, 10 => 0xbaea295a13771966baea295a046a4ec6baea2959dc310826baea2959dc3b0876baea2959dc3b0906bdeeba8a567717a6bdeb1a8a56770ec6be6a2959dc374a26c26a2919dc394a26baea2959dc6597a6baea295a18770a26baea2959dc440ec6baea2919a9658a26baea2959ee658296baea2959dc4f4386baea298a56771966
  | 5, 2, 11 => 0x2eba8a566a5255baea295a0f310a26baea2959dc585256c26eba8a56771256baebaa8a56771966baea2959dc6580d6baea2959dc3f0a26baec8a8a56770ec6c26eba8a56771876baea2959dc658026baea2959dc6588c6baea2959dc658766baea2a0e566ed966c22eba8a56771966c26eba8a56771856c3aeba8a5675d966
  | 5, 2, 12 => 0xbaea2959dc729506baea2959dc3b09a6baea9a8a56771966baea2959c63b0906baea2959dc658b86baea2959dc3b08a6baea295a373b0a26bae9e959dc3b0a26baea2959dc658266c3aeba8a566a5966baea2959dc624a26baea294ddc3b0a26baea295a06658936baea295a193b07a6baea2959ab3b0a26baed7a8a56770a26
  | 5, 2, 13 => 0xbaea2959dc658536baeb5959a93b0896baeb9959dc300a26baee0b46a23b0a26baea2959d7310a26baea2959b7658a26baea2959dc494bc6c06eba8a566a5966baea2959dc354a26baee0a89a93b0a26baea2959dc3d4a26baea2958ec2884f6baebda8a56771966baea2959dc6581c6baea2959a9658b96baea295a37771966
  | 5, 2, 14 => 0x2eba8a79771255baee2a89a93b07a6002eba8a56771835baed3959bd3b07a6002eba8a566a4415baea295a3a7713d6bceeba8a56771966baea2959dc6587a6baee0a8a56771966baea2959dc6f5256baea2a0656771966baea2959dc5e4d36c2eeba8a56771966bdea2959a93b0936baea295a0d6a5966baea291da93b0a26
  | 5, 2, 15 => 0xbaea29b9dc6587a6baea29e6566a5966baea2a3256771576baed1a8a56310a26baea2959dc658606be6eba8a567713d6bae9d959dc3b07a6c3aeba8a567718d6baea2959dc494636baea2959dc3b0796baea2959f7771966baea295a47771966baea2959dc3687a6baea2959a9310a26baea2959dc56ca26baea2945dc30ca26
  | 5, 3, 0 => 0xbaea2959dc2885d6baea2959dc5401d6baea2959fd3b06f6baea2a3256771256beea2959a9374a26b8adea89a93b0a26baee0a8a90771966002eba8a56771a25baea29ea56771966baea2959dc4c0ec6b7aa2959dc658a26baee28e9dc3b0a26baea2959dc540296002eb959dc4f41d5baea2959dc3e4a26baee0aeea2770a26
  | 5, 3, 1 => 0xbaea2959dc3947a6002eba89dc4f4295baea2959dc4d0ec6baea295a12770a26baeb2a8a566a4ec6baea2959dc4f4d36baeaba8a56771966baea2959dc2885b6c3a90959dc658ec6baea2959dc3b0a96002a2959a96580c5baea292ddc3b0a26baea2959dc540896baea2959dc658556baea2959dc658256b7aa2959dc368a26
  | 5, 3, 2 => 0xbaea2959dc614ec6baea295a04771966c12a2959ca3b07a6baea26a4ec288356baea2959d3310a26baea2959dc3b04c6baea2959dc6580a6baed1acaa2958ec6baea2959dc318a26b8adea8a56771966002eba89a9494a25baea2771a9494ec6baea2959dc5406e6baed3a8a56659086baea2959dc659786baea2959ff770ec6
  | 5, 3, 3 => 0xbaea2935dc3b07a6baea2959dc494ec6bae99959dc3b0a26002eba8a568d9dc5beeeba8a56771966baea2921dc3b07a6baea2959dc61cec6002eba8a566583b5baea2959dc3b0a46bc2eba8a56771966baea2959dc3e0a26baea2959dc494726baea29e5dc310a26002eba8a56540385baee28e9c63b0a26baea2959dc55cec6
  | 5, 3, 4 => 0xbaea295a37658ec6baebe959dc584a26baea2959a9699966baea2959dc658356baea2959dc2f8a26baed3a8a566a5966baea2959dc57ca26baea2959a96580c6baebea4a56770a26baea2959a9340a26baea2959dc658106baea2959dc658a76bf2eba8a56771966baea2959dc3109e6baea2945d73b0a26c16eba8a56771966
  | 5, 3, 5 => 0xbaea2959dc494386baea2959dc6580b6baea2959dc430c46baea2959e73b0a26002eba8a5675d965c26a2919dc3b07a6baee0a89dc658a26baea295a32771966baea2945a93b0a26baea2959dc658276baea2959dc658956baece959dc3b0a26c12eba8a56810ec6baea29b9dc494ec6baebbacaa2959dc6baea295a19310a26
  | 5, 3, 6 => 0xbaea2959dc3b0a26baea2829dc3b07a6baea295a06658a26c12a295a04728ec6baea2959dc658656baee0a75dc3b0a26baea2959dc51cec6baea2959dc658046baea2a4a56771966bdea2959dc658936baea2770ec2881b6baea29d5dc310a26beea295a19374a26baeb5959dc658896baea2959dc5d0906baea29fe56771966
  | 5, 3, 7 => 0xbaea2959a9658c46002ebb2aa2959dc5baea2959f8770ec6baea2959dc540766baea29c656770a26002eba8a566a5965baea2945dc3a0a26baea295a073b0726baea2959a93b09b6baea2959dc658646baed1959bd3b0a26baea2959dc659616bae90959dc659616c26eba8a56771966baea295a51771966baea295a102e4a26
  | 5, 3, 8 => 0xbaea3959dc3b0a26baea2959dc3b0946baea2959dc308a26beebaa8a56770a26baee2a89a9310a26baeb8959dc310a26002ebb46a2959965baea4959dc3b0a26baed3959bd310a26baea2959dc3c8a26baea295a36771ca6baea2959dc288586baea2959dc388986baea2959dc3f4a26baea295a413b0a26baea2959dc4f4936
  | 5, 3, 9 => 0xbaea2959c63b0a26baea2959dc2f4a26baea2959ca659086baea2959dc658bc6baea2959dc454a26baeb5a4656770ec6bae9d959dc310a26baea2959dc6582d6baea2959a93b0986baee28e9dc658ec6baebe959dc590d36baea2959dc688296002eba8a567703e5baee18e9dc3b0a26baea2919a93b07a6baea2959dc658226
  | 5, 3, 10 => 0xbaea2959dc3b08e6baea2959dc3b09f6baea2770c4288506baea7a8a56771966baeb2a8a56771966baea2959dc6f5966bae90959dc6f5966baea2959dc334a26baea2945dc3b09e6baea295a073b0986baea2959dc719966baea292ddc658ec6baea295a15771966c32eba8a56771966baea2959dc600ec6bfaeba8a567713d6
  | 5, 3, 11 => 0xbaea29e5dc658c46baea2959dc658ba6baea2959dc3b07e6baea2a31a93b0a26002eba8a567718d5baea28e21e771966baea2959dc6a53d6baea295a1e771966002eba89a9659255baea2959dc540536baea2959dc5c4a26baea2959a9450a26002eba8a5674d965baea2959dc3b0836baea2959d33b09b6baea295a16771966
  | 5, 3, 12 => 0xbaea2959dc731966baea2959dc495036bae99959dc658ec6baea2959dc658476baea2959dc360a26c12a2959ca310a26baea295a077713d6baea2959ca6a5966baea295a26771256baea2959dc5407a6baeaf959dc3b07a6baea29d1dc3b0a26baea2a31dc6a5966baea295a063b0896baea2959dc658636baea295a3a771256
  | 5, 3, 13 => 0xbaebe959dc659616baecfa8a56771966baea2959ee3b0a26baea29b9dc5407a6002eb959dc4941d5baea2935dc310a26baea295a297713d6002eba8a56865965baea2a325677196600301a8a56771785baea2959b73b07a6baea2959d83b0a26baee2a8a56771716baea295ddc3b0a26baee2a89dc494ec6baea2959dc638a26
  | 5, 3, 14 => 0xbaea2959ee3f4a26baea2945dc658a26baea2959dc658d76baea2959a93b0496baea2959ed3b0a26be2a2959dc374a26baea2939dc3b0a26baea2959fa6a5966baea2959af3b0a26a8a90919a93b0a26baea2959dc4f4cc6baea29ba567713d6baea29f656771966baea2959ee771966baea2959dc658b76baea2959a95e8a26
  | 5, 3, 15 => 0xbaea29e1dc310a26bae9b959dc3b0a26baea2959e0771966baea295a143b0a26baea2959e5771966002eba89dc494295baea2a0ddc494ec6baea2959dc6588d6baea2959dc494d36baea2959dc43cec6baea2959dc380a26baea2959dc638e86baea295a05770ec6baea2a42567713d6baea2959dc658676baea2959dc310866
  | 5, 4, 0 => 0xbaea2959a95e4ec6c06eba8a56771786baea2959dc5107a6a8a9095a46771966b7aa2959dc3b07a6c06eba8a56745966baea2959dc6584e6baea2959dc658516c12ebb4ea2959966baea295a1a7713d6baea2a5e56771966beea2959dc5e0a26baecca8a56771616baea2959dc658726c36eba8a56771966c26a2919dc310a26
  | 5, 4, 1 => 0xbaea2959a9658896baea2959dc658fd6beeeba8a56771506002eb959dc1041d5baea295a1a771646002ebb8aa26a5965baea2959a96581d6c26ebb8aa2771966002ebb4e566f5965baea2959fc3b07a6baea2959dc59c7a6baea2959dc6589b6baea2959dc4f5256baea2959a9658296baea2959dc658ec6baea2959dc540446
  | 5, 4, 2 => 0xbaea2879dc658a26baea2919a9310a26baea2959fd771966baed3a8a4d3b0a26baea2959dc494466baea2959dc658986baea2959a96586e6002eba7656771965bae9d959dc3b09b6baea2959dc658316baea2959dc3b0b36c42eba8a56771966baea298e56771966baea2959dc5b8a26baea2959dc45c936baea295a03771966
  | 5, 4, 3 => 0xbaee2a8a567716e6baea295a0772cec6baea2959dc6580e6baea2959b33b0a26baea29b656771966baea2959b13b0a26baea2959dc658386baea2959c6658ec6baea2959c73b0a26baea295a38771086baea2959dc3f4b36baea2a1256771966baea2959dc39ca26002eba89dc104295baea295a1a771106baea2959dc4f4c16
  | 5, 4, 4 => 0xbaec7a8a56771966c2290959dc3b0a26c3a90959d73b0a26baea2959dc6580f6baea2959e13b0a26baea2959dc5d0a26baea2959dc4f4a26baea2959a94f4ec6baea2959dc658436baed2959bd3b0a2600256771960740c5baea2a3e56771966baea295a0d2e4a26baea2959dc3949b6baea2959f33b0a26baea2959dc340866
  | 5, 4, 5 => 0x2eba8a566a5505baea2a29a93b0a26baea2959a9590ec6baebea8a567713d6c26eba8a56771506baea2959b43b0a26bae97959dc658a2600304a8a56729965ba6a2959dc3b0a26baea2959dc5c4da6baea295a3d770a26baea295a073b06f6baecc959dc584a26c0aeba8a566a5966baea295a1a440bc6baea2a31a9658ec6
  | 5, 4, 6 => 0xbaea2959dc495086c3a90959a93b0a26baea2959dc288156baea2959a9695966baee2a8a567713d6baea295a195e4ec6002eba8a4d771965baea2959dc338a26baea295a07771176baea2959dc3b0846baea2959dc658396baea2959dc494936baee0a89dc3b07a6002a2771960a40c5baea2959dc6d1966baea2959bf3b0a26
  | 5, 4, 7 => 0xc3ad1a42563b0a26baea2a2a56771966baea2919dc494ec6baea2770ec1e8606baea295a063b07a6baea2959b7310a26baea2959a9440ec6c12eba8a567713d6bcaeba8a56771966baea2959dc495196baea2959ee658ec6a7656919dc3b0a26baea2771a93107a6c12a2959ca3b0986baebea8a56771646baee2a8a56771746
  | 5, 4, 8 => 0xbaebea8a56771106baea2959dc3107a600309a8a46771965c26a2919dc3b09b6002eba8a566ed965c12eba8a56729966baea2959dc6583f6baea2959dc3b0926baea29e6566dd966baea2935dc3b0986baea2959dc658496baea2a0256771966baea2959dc42cec6baea2959dc540bc6b82dea89dc3b0a26baea2959a93b0906
  | 5, 4, 9 => 0xbaea2959dc6a5256a8a9d919dc3b0a26beea295a16770a26baeb5959dc59c896baea2959dc5f4ec6beea2959dc659786baea295a3a771966bae9095a3a771966baea2959dc478a26bfeeba8a56771506baea2959dc6f5506baea2945a83b0a26c3a90959dc3a0a26baea2959ee3b0b36baea2959dc658376baea2959dc3b0816
  | 5, 4, 10 => 0xc3aa2a4256771966baea2959dc658366be6eba8a56771966b7aa2959dc310a26baea295a07771256baea2959dc540636c3abba4256770a26beea2959dc3747a6baea29b9dc3107a6baea2959dc659036baec6a8a56771506baea2959dc659796baea2959dc3b07b6baebe959dc34ca26baea2959dc2885a6baea295a26771966
  | 5, 4, 11 => 0xbaea29e5dc310826baea2a3256771506c3a90959dc3b09e6002eba8a466a5965baea295a07420ec6c26eba8a46771966baea2959dc3b0a16baea2959dc6596e6002eba8a56745965baea2959dc4d4a26baeb5959dc659616baea2959dc709966baea2935ca3b0a26baea295a38771256baea2959dc541466002eb959dc6581d5
  | 5, 4, 12 => 0xbd6eba8a56771966baea2959dc3b0a66baea2959dc3b0a06baeaca8a56771966baea299e56771966baea2959dc5e8896002eba89dc658295baea295a3e771966baea2959dc72d966baea2959dc658d36baea29ba56771256002eba8a56770445baea295a38420ec6baea2959a9658536baea2959dc3b0966baea2959dc3b0136
  | 5, 4, 13 => 0xbdeeba8a567713d6bf6eba8a56771256baea295a1a771256baea2959dc658426baea2959dc6593d6baea2959dc3407a6baea2959dc658ac6baea2959dc6586f6baea2959dc63cec6baea2959dc458a26baea295a36811dc6baea2959dc6581f6baea2959dc658756baea295a04770c46baea2959a96587a6baea2a4256771256
  | 5, 4, 14 => 0xbaea2945dc3b07a6baea2959dc659646baea2959dc658d26baea2959b4658ec6beeeba8a56864a26baea2959dc4f4456baee28e9a93b0a26baea2959dc540ec6baea295a0745c726baecc959dc659616baee0a89c43b0a26002eba8a56771895baea2959dc45ca26baea2a4656771966baea2959dc540726baea2959e33b0a26
  | 5, 4, 15 => 0xbaea2959dc3b0826baea2959dc330a26baea2975dc3b0a26baea295a107713d6002eba8a566dd965c3a90959dc658a26baea26a4ec3107a6baee0a89dc310a26baea295a17770a26bdea295a063b0936baea2959dc658466baebca8a56770a26baea2959dc1e85c6baea2959dc5207a6baea2959dc46ca26baea2959dc30ca26
  | 5, 5, 0 => 0xc26dea89dc3b0a26bae99959dc388a26baea2959dc288596baea2959dc658906bdea2959dc310936baea295a467713d6baea2959fd771506baea2771a9494a26baea27dddc310a26baea291ddc310a26baeb5959dc310896baea2959dc3b0916baea2959dc659106baea295a39771966baee295a3a771966baea2959a9659786
  | 5, 5, 1 => 0xbaea2959dc368906baed4a8a56770ec6baea295a0f3b0a26baea295a4b771966baea295a31771966baea29e5a9310a26baea2959dc540386baea2959db3b0a26baea2959dc55ca26baea2959dc614a26baea295a06310a26002dea89a93b0a25baee2a89a93b0906baea2959dc3b0996baea2959dc4c4a26baea2969a93b0a26
  | 5, 5, 2 => 0xbaee0acaa2770ec6baea295a013b0a26baea2959dc3b0306baea2959dc494a26baea2959a9494ec6bae99959a93b0a26baea2959dc494416baea2959dc4f4dd6beeeba8a566a5966baee2a89dc3107a6baea2959dc3a4a26baea2959dc658096baea2959dc61ca26002eba8a567715b5baea2959dc6583b6baea2959f2771966
  | 5, 5, 3 => 0x2dea8a56771965baea2959dc658936002eba89ee658295baea295a176f4a26beaa2959dc374a26baed1a66563b0a26baea296a56771966baebe959dc658d36baea2959dc658776baea2959dc3b04a6baee2a8a3a771966c3eeba8a56771966a4256945dc3b0a26baea29a9a93b0a26baeb5a8a567713d6baea2959dc658616
  | 5, 5, 4 => 0xbaea2959dc659196baedea89a93b0a26baea2959d73b0a26bae90959d73b0a26baece959a93b0a26baeeaa89a93b0a26baea2959dc659086baea29b9dc494a26c3aeba8a567718e6baea295a1a2f0a26baea295a34770a26baea295a37658a26baebea8a56771256baea2959dc590dd6c0eeba8a56771966bae9995a073b0a26
  | 5, 5, 5 => 0xbaea295a192f0a26c12eba8a56771256baeb2a8a56770c46baea2959dc440dd6baea2991a93b0a26baea2959dc388a26a8a90945dc3b0a26c0ea2959ca3b0a26baea2959dc4507a6baea296e56771966baea2959dc75d966baea2959dc3dca26baea2a1a56771966baea29aa56771966baee2a8a56771256baea2959dc3b07d6
  | 5, 5, 6 => 0x2eb959960e01d5baea295a11771966baea2959dc6a5966baea2959a9659616baea2959c03b0a26c26eba8a566a5966baea2a6656771966baea29e5dc494ec6baea2959dc60cec6baedea8a56771966baea2959a93b0a26baea295a1a2e8a26baeeaa8a56771966c0aa2919dc3b0a26c3aeba8a5177196600000baea26a5254
  | 5, 5, 7 => 0xbaea295a3a771506baea2959dc658bf6baea298656771966baea2959dc4f4566baed1a8a56771966baea2959f1771966baea2959a93f4a26baea295a1a730a26bd2eba8a5681cec6baed1a8a563b0a26bae9995a1a3b0a26baea299256771966bb6eba8a56771966baea2959f86a4ec6bdea2959dc5e0ec6baea2a0e56771256
  | 5, 5, 8 => 0xbaea2959e93b0a26baea2959dc60c986002eba89960e0295baea2959dc3a0a26baee28e9dc658a26baea295a38771966baea2959dc688ec6baea2959dc600e26baea2959dc5e87a6baea2959dc56cd06baea2959dc659176baea2959dc6586c6c1eeba8a56771966baea295a07771966002eba8a567715f5baea2959dc4f5046
  | 5, 5, 9 => 0xbaea295a17771966baea2945dc310a26baea295a063b0726baea292ddc658a26c22a2919dc3b0a26baea2959dc659066002eb959dc5401d5baea2959dc688fd6baea2959dc600a26baea2959dc350a26baee28e9dc368a26002ebb82a2771965baea2959dc691966baea2959dc434ec6baea29bda93b0a26baea2959a9658bc6
  | 5, 5, 10 => 0x2eba8a56819965baea2771a9659256baecaacaa2959dc6baea2a4256771966baea2959dc74d966baea298ddc3b07a6c26eba8a5674d966baea26a5253b0a26baea2959dc659606baea2959b63b0a26baea2959d33b0a26baebba8a56770a26baea2959bd6a5966baea2959dc658cc6baea295a0e770a26baea29ba56771966
  | 5, 5, 11 => 0xbf6eba8a56771966baea295a1a771966baea2959dc658d66baea2959a9658636baea297a56771966baea2959dc659576baea2959dc659856baea295a076f5966002eba89dc540295c02eba8a56771966baea2959dc540d36baea2959dc398a26baea29be56771966baed5a8a563b0a26baea2959dc658596baea2959ec3b0a26
  | 5, 5, 12 => 0xbaea295a063b0986bdeeba8a56771256baea2959dc4f4b96c12eba8a56771806baea2959dc5406f6baea2959dc659256baea29b5dc3b07a6bae99959dc658a26c3aeba8a567713d6baea2959dc3109b6baea295a36770ec6baea295a386f5966baea2959a95407a6baea2959dc320a26bd6eba8a56771506baea2959dc3b09e6
  | 5, 5, 13 => 0xbaea2959dc310986baea2959dc659076baecfa8a566a5966baea29da56771966baea2959b23b0a26bae98959dc3b0a26baea2919dc3107a6baeb5a8a56771176baea295a19771966baea2a32566a5966baecca8a56771086bd6a2959dc3b0936baea2959dc4f4c06baea295a193b0a26bd6a2959dc3b0776baee2a89dc494a26
  | 5, 5, 14 => 0xbaea2959dc4f46b6baea2959dc32ca26baea2959dc658c16baea2959dc658036b82a2919dc3b0a26baea2959d7658ec6baea2959dc33ca26baea2a0a56771966c06eba5e56771966baedda8a56771966baea2958ec2885f6baea2959dc430ec6baebfa8a56771966baea291a3a771966baea29b9dc659256baea295a1a658bc6
  | 5, 5, 15 => 0xbaea295a46771256baea2959a9658726baea2a1ddc3b0a26baea2959dc61ce56baea2959dc658666baea2959b4330a26baea2959dc384a26002eba8a56771715c12eba6656771966baea2959dc658e26c4aeba8a56771966baea2a0ddc494a26baea295a1a6f5966baea2959dc3b0a86baeaaa8a56771966baea2959a9380a26
  | 5, 6, 0 => 0xc1299959ca3b0a26baed3959dc6f5966baecaa8a56770ec6baea295a07658726baee2a89a93b0a26baea29e6567713d6baeb8959dc3b0a26baea295a3c771966baed3959bd3b0a26baea2959dc658a26baea2959a9658ec6baea2959dc3b0ab6baea2959dc658416bd2eba8a56771966baea2959dc31ca26baea2959dc370a26
  | 5, 6, 1 => 0xbaea295a065e8a26b7a568e9dc3b0a26baebea8a56771966baeb5a8a56771256c3a90959dc3b07a6be2eba8a56771966baea295a08770a26bdea2959dc5e8936baea2959dd3b0a26002eba8a567718e5baed1a8a56658ec6baea2959dc368a26baea2958ec288196baea2959f93b0a26baea2959dc494dd6baee2a89dc6a5966
  | 5, 6, 2 => 0xbaea2959c6658a26002eba8a51771965baea2959dc3b0a36baea295a42771966baea2959dc658e86baee2a8a56771966baea2959dc658f66baee8a8a56771966baea2959dc540936baea2959dc6585e6002a2959dc4f40c5baea2959dc540776bae99935dc3b0a26baea2959a93b0b36c26eba7656771966bae9d959dc3b0a26
  | 5, 6, 3 => 0xbaea2959dc57c866baea26a596494ec6c2aeba8a56771966baea2959d3658ec6b7aa28e9dc3b0a26baebba8a56771966baea2959c6368a26baea2959dc394a26baea2959dc658006baea295a33770ec6baea2959dc344a26baea2959dc310496baea2959dc314a26c12eba8a56771966baea2959a9658386baea2959dc3b07c6
  | 5, 6, 4 => 0xbaea295a102f0a26baea2a31a9658a26002eba89dc688295baea29ae56771966c12a2959ca3b0a26baea2959f4771966baea2a0e56771966baea295a00771966baea2959dc658286baea295a2c771506baea2959dc634ec6baea2959a94f4a26baea2959dc6581e6b7aa2959dc3b0906baee2a89d33b0a26baea2959dc3aca26
  | 5, 6, 5 => 0xbaed2a8a56771966baea2959dc474ec6baecca8a56771256baea298ddc310a26
  | 6, 0, 0 => 0xc12eba8a56728ec289eeba8a79959b73b0a27baea2959dc3b0a2125c00baea2959dc3b0866baea2959dc3b07a1adeeba8a8a959dc3b0a27bcaeba8a56770ec289eeba8a8c959dc658ec7baea2959a9694ec289c00baea2935dc3b0a26baeb5a8a56770c4289eeba8a56770ec288397002a2770ec28829031aeba8a56771b43b0a27baea2959dc374c4289eeba8a56771ca658a27
  | 6, 0, 1 => 0xc3aa2a4256770ec289eeba8a56770ec288367baea2959dc658a2075c00bdeeba8a56771966be6eba8a56770ec289c00baea2959dc288566baea2959dc658a20a5eeba8a56771793b0a27002eba8a567713d311aeba8a79959dc3b07a7baea2959dc658ec1c9eeba8a568e9dc3b0a2700000baea2959dc4f56eba42568e9dc3b0a27baea2959dc3b0a20ddc00c26a2919dc3b0a26
  | 6, 0, 2 => 0xbaea2959dc658ec0e1eeba8a67959dc3b0a27002eba89dc3b0a20a5aeba8a568f9dc3b0a27baea2959dc72cec289eeba8a56770ec34ca27baea2959a93b0a214dc00baea2959dc18c536baea2959dc658a21b9c00baea2919a93b0a26c26eba8a46770ec289eeba8a56771c23b0a27baea2959dc658a2225eeba8a56770c4288567002eb959dc3b0a2075800a8a56770ec1e80c6
  | 6, 0, 3 => 0xbaea2a4656770ec289eebad6a2959dc3b0727baed3a8a56770ec1e9efbbaea295a1a770a27baea2959dc3b07a031eeba8a567713d3b0a27baea2959dc3b0ac289eeba8a56770ec2886f7002eba89dc3f4a20a5800baea295a46771966baea2959dc3b0a207deeba8a56770ec288757baea2959a93b0a21e9ef5baea2959dc3b0a27baeaca8a56770ec289c00baea295996288386
  | 6, 0, 4 => 0xbaea2959dc3b0c41e9eeba8a56770c42886b7002eba8a56770ec1e9aeba8a56770ec288907baea2959dc440ec289eeba8a568e5dc3b0a27baee295a3a770ec289c00baea2959b73b0a26baea2959dc310c0289eeba8a56770c42e4a27002ebad6a2959dc659800baea2959dc540a26baea2959dc590ec289eeba8a56770ec348a27c3aeba8a56770c4289c00baea2959dc658dd6
  | 6, 0, 5 => 0x2eba89ee3b0a20a5aebb8aa2959dc3b0907baea296a56770ec289eebafa56770ec34ca27baea2959dc3b0a21ddc00baea29b9dc3b07a6baee2a8a3a770ec289f0fbaea2959dc3b0a27002eba8a56770ec181aeba8a56770ec288617002ebb32a2959dc659aeba8a568e9dc658ec7beeeba8a566a4ec289eeba8a56770ec288097baea2959dc3b0a20edeeba8a567c9dc3b0a27
  | 6, 0, 6 => 0xc3aeba8a51770ec289eeba8a5677196288537baea296e56770ec289c00a8a56770c42880c6baea2959dc75cec289eeba8a86959dc3b0a27baea29aa56770ec289eeba8a56869dc2f0a27002eb959dc658ec075aeba8a56771083b0a27002eba8a5677167289afbbaebea8a56770a27c0eeba8a56770ec289eeba8a79959dc310a27002dea8a56770ec289aeba8a56770ec288937
  | 6, 0, 7 => 0xbaea2959dc45ca21c9eeba8a64959dc3b0a27bb6eba8a56770ec289c00bae563b0a20e01d6baea295a11770ec289eeba8a56771a93b0a27c26eba8a566a4ec289eeba8a56771962887a7baea2a6656770ec289eeba8a56771ca3b07a7baedea8a56770ec289eebbaaa2959dc3b0a27baea2959dc28863165c00baea295a04770ec6002eba89dc658ec0a5aeba8a56771963b0d37
  | 6, 0, 8 => 0x2eba88ec288380a5aeba8a568e1dc3b0a27baed3a8a56770c4289c00baea2959dc14c496baea2959dc310a2031c00c3aeba8a56771966baea2959dc5e4ec375eeba8a56771173b0a27baea2959dc3b0a21b1eeba8a5681ddc3b0a27002eba89dc3b0b30a5aeba8a56770ec2fca27baea298656770ec289eebb46a2959dc3b0a27baea2959f1770ec289c00002eba8a56771255
  | 6, 0, 9 => 0x2eba8a56818ec289aeba8a90959dc3b0a27baea2959dc74cec289f09baea2959d33b0a27baebea8a56770bc289eeba8a56771965e0a27002f7a8a56770ec24daeba8a566f5a93b0a27002ebad656770ec225aeba8a56770ec330a27baea29ba56770ec289eeba8a5685ddc3b0a2700301baea2959dc659800baee0a89dc3b0a26002a2959dc3b063031aeba8a566a4ec2f0a27
  | 6, 0, 10 => 0xbaea2959dc494ec289efbbaea2959dc658a27baea2959dc3b0891e9c00baea2959dc310a26baea295a1a770ec289eeba8a56770ec358a27002eba8a56770a2141aeba8a566a4ec288637baea2959dc3b07a075eeba8a5e959dc3b0a2700000baea2959dc1056eba8a56811dc728ec7baea295a076f4ec289eeba8a6f959dc3b0a27baea2959dc3b0a2165eeba8a56770ec1e8297
  | 6, 0, 11 => 0xbaea2959dc59ca2225c00002a2959dc6580c5baea291a3a770ec289eeba8a5677196420ec7baea295a1a3b0bc289c00baea2958ec1e8386002fba8a56770dd289aebb3ea2959a93b0a27baea29da56770ec289ef7baea2959dc3b0937baea2959dc658ec24deeba8a56865dc3b0a27baea2a32566a4ec289c00baea29e656771966baea2959dc3b07a1b9eebae6a2959dc310a27
  | 6, 0, 12 => 0xbaea2959dc6a5963b1eeba8a568f1dc3b0a27baea2959dc65961289f09baea2959dc658a27baea2959dc3b0a2105c00baea2959dc3b0636bd2eba8a56770ec289eeba8a566a4ec288727baea2959dc3b0a2199f04bae99959dc3b0a27baea2959dc3b0e2289f12baea2959dc3b0a27baea295a1a6f4ec289eebaaaa2959dc3b0a27002ebacaa2959dc3b1aeba8a56770ec304a27
  | 6, 0, 13 => 0xbaea295a38771963b1eeba8a56770ec2885e7bdeeba8a5681ddc3b1f09bae9d959dc3b0a27baea295a07771963b1c00baed3a8a56771966baebea8a56770ec289c00baea2959dc6580c6002eba8a56770d0289af8baea2959dc3b0a27baea2959dc728c4289eebb8aa2771a93b0a27beeeba8a56770dd289eebb4e56771bd3b0a27002eba8a566a596289aeba8a5681cec288727
  | 6, 0, 14 => 0xbaea2959dc3b0a2079f0abaea2959dc3b0a27c26eba8a56770e5289eeba8a56771bd658a27baebba8a56770ec289eeba8a56770ec288007baea29ba56771963b1f04baea2959dc3b0a27baea2959a93b0a20e1eeba8a56770ec1e8767002eba8a51770ec289aeba8a56771962f0a27baea295a42770ec289eeba8a56770ec3a0a27baee2a8a56770ec289eeba8a56770f63b0a27
  | 6, 0, 15 => 0xbaea295a1a771963b1eeba8a56770c4288297baea2959dc3b0a21a9eebb8aa2959c63b0a27baea2959dc658a218deeba8a56770ec288127c12a2959dc728ec289c00002eba8a56771965002eba8a56770ec26daebb4aa2959dc3b0a27baea29ae56770ec289eeba8a567d1dc3b0a27baea2a0e56770ec289eeba8a56801dc3b0a27baea2959dc3b0a20a1eeba8a90959dc658ec7
  | 6, 1, 0 => 0xbaea2959dc704ec289eeba8a56770ec288017baea295a1a770d3289eeba8a77959dc3b0a27baea2959dc374bc289eeba8a56770c42886e7002eba8a56770ec261aeba8a8c959dc658a27baea2959dc3b07a14deeba8a56770c4288897baea29ca56770ec289f06baea2959dc3b0a27baea2959dc659253b1eeba8a56770c42881d7002eba8a5677196311aeba8a56771502887a7
  | 6, 1, 1 => 0xbaebea8a56771963b1c00bae566a4ec2881d6baea2959dc3b0da289eeba8a56770ec288187bdeeba8a56770ec289c00baea2959dc729966baea2959dc658ec289c00a8a56770a214c0c6baea2959dc658ec105eeba8a56770ec288717baea2959dc658a21c9eeba8a568e9a93b0a27baea29ba566d0ec289eebad2a2959dc3b0a27002eba8a56310a20e1aeba8a6c959dc3b0a27
  | 6, 1, 2 => 0xbeeeba8a56770ec1e9eeba8a56771023b0a27baeb6a8a56770ec289f04baea2959dc658ec7baea2959dc658a20e1c00baea26a4ec288296002eba8a56770ec125aeba8a566a4ec34ca27baea295a10770ec289c00baea2958ec18c386baea2959dc3b0a2189eebb8aa2959dc658ec7002eba8a567717a289aeba8a46771a93b0a27baee1a8a56770ec289eeba8a56770ec2cca27
  | 6, 1, 3 => 0xbaeb5a8a56770ec289c00baea2959dc2e0a26baeb1a8a56770ec289eefbaea2959dc3b0a27baeb0a8a56770ec289eeba8a56770ec374a27002eba8a56771960a5aeba8a83959dc658ec7002eba8a56771793b1aeba8a56770ec288247baea2a3256770ec219eebafaa2959dc34ca27baea2959a93b0a21bdeeba8a56770ec394a27c4eeba8a56770ec289eeba8a56919dc3b0a27
  | 6, 1, 4 => 0xbaea2959a93b0a20edeeba8a56770c42887a7baea2959dc3b0a20bdc00baea2959a93b07a6c26eba8a56770ec1e9c00002eba8a56658385baeada8a56770ec289eeba8a56770c4288537baee4a8a56770ec289c00baea2959dc288536baea2959dc6dcec289c00baea2959dc6586e6002eba8a5677196225aeba8a56770ec288077baea2959fe770ec289c00baea2959dc6581d6
  | 6, 1, 5 => 0xbaea2959dc6f4ec1e9c00c3a90959dc3b0a26002eb959dc658a2075af1baea2959dc3b0a27baea29ba56770cc289ef7baea2959dc658ec700000baea2959dc5416eba8a56770ec2f07a7002eba8a56771643b1aeba8a56770ec288567baea2959a93b0a224deeba8a56770ec288577baea2959dc4f4ec311eeba8a568e9dc658a27baecca8a56770ec289c00baea2959dc4f4ec6
  | 6, 1, 6 => 0xbaea2959dc3b0b9289eeba8a56771963b0dd7baea295a076a4ec289f0ebaea2959dc3b0a27c3aeba4256770ec289eeba8a8c959dc3b07a7beeeba8a56770c4289eeba8a56919dc658ec7beaeba8a56770ec289eeebaea2959dc3b0a27baea2959dc3b07a18dc00baea277196288296baea2959dc658d3289eeba8a56770ec2886d7002eba8a56770ec241800baea2959dc440ec6
  | 6, 1, 7 => 0xbaea2a42566a4ec289eeba8a56770ec288887baea2959dc3b0a2151eeba8a56770ec288827002eba8a567719614daeba8a56770ec1e8727baea2a2e56770ec289eeba8a6e959a93b0a27baea295a0d770ec289ef6baea2959dc3b0a27baea2959dc3b0a20b9f01baea2959dc3b0a27bdeebad6a2959dc3b1eeba8a56770ec300a27baeb5a8a56771963b1eeba8a56771503b0a27
  | 6, 1, 8 => 0x2ebb8a3a770ec289800baea2958a214c386baea29e656770ec289eeba8a56770ec288707baecca8a56771963b1c00baea2959a9310a26baea2959dc3c4ec289f09baea2959dc310a27baea295a1a6a4ec289eebb46a2a42563b0a27002eba8a56771961e9aeba8a56770ec2881a7002eba8a5677063165aeba8a56819dc3b0a27baea2959dc3b0a21adeeba8a56770dd34ca27
  | 6, 1, 9 => 0xbaea2959dc6f4c4289eeba8a56770ec288527baea2959dc3b0a21a5c00baea2959dc659786baed9a8a56770ec289eeba8a56770ec2883a7baea8a8a56770ec289eeba8a89959dc3b0a27baebba8a90959dc289eeba8a56770c42f0a27002a2959dc3b0a2031aeba8a5677196420a27baea2959dc3b07a0e1eeba8a56771673b0a27baea2959dc658a224deeba8a567f5dc3b07a7
  | 6, 1, 10 => 0xc3aeba8a56771963b1eebafaa2959a93b0a27002eba8a563b0a20d5aebb4ea2959dc3b0a27baea2959dc3b0a20a9eeba8a56770ec2880c7002eba8a56771253b1800bae99959dc3b0a26002fbbaea2959dc659aeba8a56770c4288637baea2959dc6a596289c00baddc3b0a20a41d6baea2959dc3b0a2015eeba8a75959dc3b0a27002eba8a566a4ec18d800baea29e5dc310a26
  | 6, 1, 11 => 0xc12eba8a5681cec289c00baea2959dc3b0666baea295a3a770ec1e9eeba8a6e959dc658a27baea2959dc6f0ec289f04baea2959a93b0a27c06eba8a56771963b1eeba8a56770ec24c897baee2a8a566a4ec289eeba8a568e1dc658a27baea2a3256770c4289f04baea2959dc388a27baea2959dc3b053125eeba8a5681ddc658a27baea2959dc698ec289eeba8a56770ec288237
  | 6, 1, 12 => 0xbaea2959dc3b0a2279eeba8a56770ec2882b7baea295a1a77196289eebae6a2959dc3b0a27baea2959dc3b0c4289c00002eba8a566a5965002eba8a5681cec1c9800baea2959dc65961600309baea2959dc659b09baea2959dc3b09b7baea2959dc3b0a2141c00baea2959dc3b0a26002eba8a56770ec105aeba8a56770c4288727baed3a8a566f4ec289eeba8a90959dc658a27
  | 6, 1, 13 => 0x2eba8a56771962f1800baea2770ec1e8296baea2a2256770ec289eeba8a56770ec2eca27baea2959dc3b0d31e9efba8a56770ec374a27baea295a07770ec225eeba8a56770ec288147baea2959dc3b0a2019eeba8a79959dc658ec7baea2a3a56770ec289eeba8a5677196494a27baea2a7656770ec289c00baea2959dc3f4a26002eb959dc3b07a075aeba9aa2959dc3b0a27
  | 6, 1, 14 => 0xbaea29e256770ec289eeba8a56771ca3b0a27002eba8a567719618d800baea2a31a93b0a26baee6a8a56770ec289eebb5aa2959dc3b0a27002eba8a56771bd659aeba8a56770ec1e86f7baea2959dc310a20e1f04baea295a1a3b0a27baea295a4d770ec289ef5baea2959dc3b07a7002a2959dc658ec031800baea2959c63b0a26baea2a3256770d0289eeba8a56921dc3b0a27
  | 6, 1, 15 => 0x2eba8a567b8ec289aeba8a56829dc3b0a27002eba8a8c959dc659aebafaa2959dc658a27baea2959dc3b0a2085eebb42a2959dc3b0a27baea29c256770ec289eebb4ea2959dc658ec7baea2959dc658ec031eeba8a56770ec340a27002a2958ec28838031af7baea2959a93b0a27002eba8a56771501e9b09a8a56919dc3b0a27baea2959a9658ec289eeba8a5677196288417
  | 6, 2, 0 => 0xbaea2959a93b0dd289eeba8a83959dc658a27002eba8a56771963b1aeba8a568e9dc310a27baea2959dc3b0931e9eeba8a56771013b0a27baea2959dc3b0a20a5eeba8a56770ec1e8777002eba8a56771961c9aeba8a56919a93b0a27baea2959ca6f4ec289f04baea2959dc658a27baee2a8a56770da289eeba8a56770ec37ca27baee2a8a5677196289eeba8a567e9dc3b0a27
  | 6, 2, 1 => 0x2eba8a56771960e1aeba8a56770ec288867002eba8a563b0a20e1aeba8a65959dc3b0a27002eba8a566a4a214d800baea2959dc3b0b36baea2959dc3b0a21b9c00bae56770c42881d6be6eba8a56770c4289eeba8a56770ec288897baea2a3656770ec289eeba8a56770fd288297baeb5a8a566a4ec289eeba8a56771963b0c47baea2959dc3b0a2045eeba8a56770ec2881d7
  | 6, 2, 2 => 0xbaea295a193b0dd289eeba8a56771a53b0a27baea295a02770ec289c00bae56770ec18c1d6bdeeba8a5677196289c00baea2959b43b0a26baea2959dc729963b1eeba8a567713d310a27c0aeba8a56770ec289eeba8a5681ddc3b07a7c12eba8a4d770ec289c00baea2959dc4f4a26002eba89dc310a20a5aeba8a56771a93b07a7002eba8a56771023b1aeba8a56770d3310a27
  | 6, 2, 3 => 0xbaea2959dc3b0a2035c00baea2959dc3107a6baea2959dc3b0a2009eeba8a56770ec2888c7baea29e656770ec209eeba8a56869dc3b07a7baea2959dc3b0a21d9f08baea2959dc3b0a27c3aeba8a5675cec289eeba8a5684ddc3b0a27002eba89dc3b0630a5aeba8a90959dc3b07a7baea2959dc5e8ec289eeba8a567b8ec288297baea298a56770ec289eeba8a6e959dc3b07a7
  | 6, 2, 4 => 0xbaebda8a56770ec289eeba8a56770ec2881c7baea2959dc310a224deeba8a566a4ec2e4a27baea2959dc658ec075eeba8a56770ec2e0a27baea2959dc658dd289eeba8a56770ec288267c3aeba8a566a4ec289c00baebe959dc34ca26baea2959dc658ec0a5eeba8a56771103b0bc7baea295a063b0a224dc00baea295a3a771966baea295a4677196289eebaeaa2959dc3b0a27
  | 6, 2, 5 => 0xbceeba8a56770ec289eeba8a56770ec2887a7baee0a8a56770ec289c00002eba89dc658295002eba8a567719634d800baea2959963b0386c3aeba8a56770e8289eeba8a56770ec1e8667c2eeba8a56770ec289eeba8a56835a93b0a27baea2959dc3b0a214deeba8a56771963b06e7baea2959dc3b0b30a5c00002eb959dc6581d5baea2959dc658ec225eebad6a2959dc658a27
  | 6, 2, 6 => 0xc12eba8a56770ec1e9eeba8a56770ec288557baee0a8a90770ec289c00baea2959dc540ec6baee2a8a56770ec1e9f0ebaea2959dc3b09e7baea295a07770c4289c00baea2959dc45ca26baea29b9dc3b0a21e9eeba8a79959a93b0a27baea2959dc3b0a2181eebb32a2959dc658a27baebea8a56770ec1e9eeba8a56771a9310a27baea2959f7770ec289eeba8a5691ddc3b0a27
  | 6, 2, 7 => 0xbaea2959dc3b0931c9efbbaea2959dc3b0a27002eba8a563b0a20edaeba8a90959dc310a27baea295a04770ec289c00baea2959dc288596baea2959dc3b0a2029eeba8a6e959dc310a27b8adea8a56770ec289c00baea2959dc3b0826002eba8a56770cc289aeba8a56771783b0a27002eba8a5685ddc289aebaaea2959dc3b0a27002a2959a93b0a2031aebad6a2959dc3b0897
  | 6, 2, 8 => 0xbaea2959dc3b0a209deebacaa2a4256770ec7002eba8a5677196421aeba8a56770ec288957002eba8a56868bc289800baea2959dc658936baea2959a9698ec289f0ebaea2959dc658a27baea2959dc3b0a20d5eebb4ea2959a93b0a27baea2959a93b0a2031eeba8a56770ec288107baea2959dc3b0a7289c00baea2959dc494a26baea295a1a770c4289f05baea2959dc3b0a27
  | 6, 2, 9 => 0xc26eba8a56770ec289c00bae56770a214c1d6baea2959dc658ec1e9eeba8a56945dc3b0a27baea2959dc3b0a2195eeba8a56770ec288047baea2a4a56770ec289eeba8a56770c4304a27bdea2959dc3b0a224dc00baea2959dc388a26baea2959dc658ec14deebad656770ec288897baea295a17771ca289eeba8a56770ec2880b7c06eba8a5677196289c00baea2959d73b0a26
  | 6, 2, 10 => 0xbaea2959dc3b0a20b5eebafaa2959dc310a27002eba89dc288530a5800baea295a07771966baea29e65677196289eeba8a56770ec288227002ebb46a2958ec289aeba8a566a4ec310a27002eba8a56770c418d800baea2959dc6a5966baea295a07770ec1c9ef7baea2959dc3b07a7002eba8a566a4ec289aeba8a56770ec288647002eba8a56770a2105aeba8a56771613b0a27
  | 6, 2, 11 => 0xc12eba8a56770c4289eeba8a56859dc3b0a27002eba8a6e959dc659aeba8a56771965e0ec7baea7a8a56770ec289eebacaa2959dc3b0a27baea2959dc6f4ec289eeba4256771bd3b0a27baea295a46770ec1e9c00a8a56771962880c6baea2959dc718ec289eebb8aa2959dc310a27baea295a15770ec289c00baea2959dc3a0a26baea2959dc3b0bc289c00baea295a38771966
  | 6, 2, 12 => 0xbeeeba8a56771963b1c00baea2959dc3b09e6002eba8a56869dc659aeba8a56729a93b0a27baeb5a8a56770ec1e9eebac2a2959dc3b07a7baea2a31dc6a4ec289eeba8a56770ec288637baea29e5dc3b0c4289eeba8a56771643b0d37baea2959dc3b0ba289eeba8a56770ec3747a7002eba8a90959dc659aeba8a567717a288937002eba8a5674cec289800baebba8a56770a26
  | 6, 2, 13 => 0xbaea2959e0770ec289eeba8a56795dc3b0a27baea2959dc3b0a2235eeba8a56770ec288677baea2959dc3b0d7289eeba8a567e9a93b0a27baea2959ee770ec289eeba8a56770ec2dca27baecfa8a56770ec289c00baea2959dc1e8536002eba8a56864ec289aeba8a8c959dc3b0a27baed3a8a5677196289eeba8a56771962880c7002eba8a5677196495aeba8a56771cc3b0a27
  | 6, 2, 14 => 0xbaea2959a93b0a2075f09baee2a89dc3b0a27002ebb4e566f4ec289800baea2959dc658a26002eba8a566a5963b1aeba8a56770ec2889b7002eba8a5677196105aeba8a5677196584ec7c26eba8a56771963b1eeba8a566a4ec288297a8a9095a46770ec289eeba8a56770ec2884e7baea2959dc3b0a2145f04baed3a8a563b0a27baea2959dc3b0a21c9f0dbaea2959dc3b0a27
  | 6, 2, 15 => 0xbaea2959dc658ec2f1eeba8a567f5dc3b0a27baea2959dc3b0a2261eeba8a566a4ec2886e7002eba7656770ec289aeba8a56770ec288317002ebafaa2959dc659b10baea2959dc3b0a27baea298e56770ec289eeba8a5680ddc3b0a27bdeeba8a56770c4289c00baea2959dc368a26baea2959a93b0a2225eeba8a56770fd3b0a27baea2959dc658c4289c00baee2a89a93b0a26
  | 6, 3, 0 => 0xbaea2959dc658ec18dc00c12a2959ca3b0a26002eba8a83959dc659b02baea2959a93b0a27c3aeba8a56770ec1e9eeba8a56919dc310a2700256770ec2881d031800baea2959dc394a26baea2959dc6f5963b1eeba8a56770ec2880e7baea295a10770c4289c00c12eba8a56771966baea29b656770ec289eeba8a56770ec288387baea2a1256770ec289c00baee2a8a56771966
  | 6, 3, 1 => 0xbaea2959dc540ec1e9f04baea2959dc3b0987
  | 7, 0, 0 => 0xc12eba8a56770ec289eebb8aa2959dc3b0a27baebea8a56770ec289c00baea2959dc3b0636002eba8a56770c4289aeba8a56869dc3b0a27baea2a4256770ec289eeba8a6e959dc3b0a27baea295a07770ec289eeba8a56771a93b0a27baea2959dc3b0a224dc00baea2959dc3b07a6002eba89dc3b0a20a5aeba8a56770ec34ca27002eb959dc3b0a2075aeba8a568e9dc3b0a27
  | 7, 0, 1 => 0xbaea2959dc3b0a20a5eeba8a56771ca3b0a27baea2959dc3b0c4289c00baea2959dc3b0a26baed3a8a56770ec289eeba8a56770ec2880c7002a2959dc3b0a2031aeba8a79959dc3b0a27c3aeba8a56770ec289c00baea2959dc288536baeb5a8a56770ec289eeba8a56770ec374a27baea295a46770ec289ef7baea2959dc3b0a27baea2959dc658ec289c00002eba8a56771965
  | 7, 0, 2 => 0x2eba8a5677196289aeba8a56770ec288727baea2a3256770ec289eeba8a56770ec288637baea2959dc6f4ec289eeba8a56770ec2f0a27002eba8a566a4ec289b09baea2959dc3b0a27beeeba8a56770ec289eeba8a56770ec2887a7baea2959dc3b0a214dc00baea2958ec288386baea2959dc3b0a21b9eeba8a56770ec288897baea2959dc3b0a2075c00baea2959dc658ec6
  | 7, 0, 3 => 0x2eba8a56770ec288387
  | 8, 0, 0 => 0xbaea2959dc3b0a26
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
  | 0, 0 => 0x3c78cf1800000cd9ab3500001cc995328000070e1cc3900001c081102000000fe03c0700000007ff0000000000003ff
  | 0, 1 => 0xf030200000023c03f800000070fffe0000000000007fffffff00001fffff00000007fe003ff00001c07f0fe000000fdfbbf7
  | 0, 2 => 0xfcfc3f7eefdc3f3f000003f70f0f03c78cf183c3c000003c60cccc3366acd4333300000335f33320000032bc3c380000039
  | 0, 3 => 0xfe0000f003ffffffffffffffffe00000fffffff80000000f0001ff800fffc000000003ff0ff01c07f0fe03fc0000003f8
  | 0, 4 => 0x7ff0003fc0001fc0000fcfc007ee0003c3c001e30000cccc0066a0000ccc8006540000f0e0007300000c080004400
  | 0, 5 => 0xcc3300a017c00c83201402f000e03803007c00080200400ffffe007ffffc3fffffffffff0fffe007ff0003fff80000000
  | 0, 6 => 0xf00fe0000000000000fe03c00f00003f80001c003f0fdfbbf7000fc3f00e01c003c0f1e33c6000f03c00c01800330cd9ab35
  | 0, 7 => 0x1c0811003c0007020000800301c07f0fe000c070004008ffffe3ffff01fffff8fe03ffff00ffffffffffc03f8fe03c07
  | 0, 8 => 0xf03ffff81f03ffffff03ffc08f3333c0995023c3c3f021cc08fffffc0811fffc0c0fffffffff0303c0811023c0c080000000
  | 0, 9 => 0xf01c07f0fe003c07001c03800ccc3306a0d4333300d9a8310cccc03062cd403030cd9ab3500c0c030620c4000000c00031
  | 0, 10 => 0xf0fffff87f0fffffff0fffc39fffffc3873fffc3c3fffffffff0f0fc38730e7c3c38000000000001c3873003c00070e00039
  | 0, 11 => 0x3301c07f0fe00cc0700640c8030f03c18c3183c3c031e30c20f0f00c184f180c0c0f1e33c6030300c1843080000030000c2
  | 0, 12 => 0xf33ffff99f33ffffff33ffccafffffcc995fffccccfffffffff3333cc99532bcccc8000000000001cc995003c000732000ca
  | 0, 13 => 0xcc030300c1823040c0c00000000000000c1820000000030000c10300000180300f3f3fcf9f73ec0f0f03c798f3
  | 0, 14 => 0xcc000000ccc030668cd0330300d98b310cccc00660cd43300001983300cc0000000000000000198000
  | 0, 15 => 0xc00033600cd403030cc18b35000cc3300acd433330cc00335000003366acd400000cc003350000033000000000000000330
  | 1, 0 => 0xccc033668cd433000cd983350cc0033000cd43300001983300000033660cd430300cd823350c0c033000cd400000cd82335
  | 1, 1 => 0x3366a00000000cc003350cc003366acc030300cd9ab0400c0c3366a0c400330cd9a805000003366a000000000000000
  | 1, 2 => 0xcccc006600003333000003300cccc30608c10333300c188310cccc0000000033000cd9ab350c0c03366acd400000cd9ab35
  | 1, 3 => 0xcccc3366ac1033330cd9a8000cccc33660cd433330cd823350cccc33000cd433330cc000000cccc30668cd0333300198330
  | 1, 4 => 0xcccdfffffffc33330fdfbbf70cccc3fe6fcdc33330cdfff350cccc3366affc33330cd9ab350cccc3366acd433330cd9ab30
  | 1, 5 => 0xfcfc337eecd433f38cd9ef350ccfe3366fcd7ffff8cd9abff0ffcc3366aff43f3f0fdfbbf70fcfc3366afdc3fff8cd9ab35
  | 1, 6 => 0xfccfe3fe6fcdc33330ff9bf350ccfc3f7eefdc333f0fd9bb370fffe337ffcd43fff8cd9ab350cccc337ffcd43ff30cdfeb35
  | 1, 7 => 0xf0c030788f103c0c031e13c20f0f000780f183c00001e03c00f000000000000000001e00000000000000f03f3f3fcf9ef3d
  | 1, 8 => 0xf03c00cf183c3c0f0003c6000003c78cf1800000f0003c6000003c0000000000000003c0000000000000000000f000000
  | 1, 9 => 0xf0003c000f183c00001e03c0000003c780f1830300f1823c60c0c03c000f1800000f1823c60c0003c600f180c0c0f0613c6
  | 1, 10 => 0xf0003c78cf0030300f1e3304030303c78c308003c0f1e3006000003c78c0000000000000000f0c03c788f183c000f1e03c6
  | 1, 11 => 0xf0f030608c103c3c030610c20f0f0000000003c000f1e33c60c0c03c78cf1800000f1e33c6000003c78c00000000f0003c6
  | 1, 12 => 0xf0f03c780f183c3c0f1823c60f0f03c000f183c3c0f0000000f0f030788f103c3c001e03c00f0f0007800003c3c000003c0
  | 1, 13 => 0xf0f03ff8ff1c3c3c0f1fffc60f0f03c78cffc3c3c0f1e33c60f0f03c78cf183c3c0f1e33c00f0f03c78cc103c3c0f1e3000
  | 1, 14 => 0xf0fe3c78ff1bffff8f1e33ff0fff03c78cff83f3f0fdfbbf70fcfc3c78cfdc3fff8f1e33c60f0f1fffffffc3c3c0fdfbbf7
  | 1, 15 => 0xf0fc3f7eefdc3c3f0fde3bc70fffe3c7fff183fff8f1e33c60f0f03c7fff183ffc0f1ff3c60fcfc3c7eef183cfc8f1e77c6
  | 2, 0 => 0xfc00000000000000001f80000f00000780fc03300001983f00000000000fc3fcfcff3e77ceff0fe3ff8ff1c3c3c0ffe3fc6
  | 2, 1 => 0xfccc3366acd433330cdfab350f00033780fd433330cd9abf50000033000fd43fc0001f83f80fcfc007e0fdc3f00001f83f0
  | 2, 2 => 0xfcf03c7ecfd83f3c0f1e33c60f0f03c7ecf183c3c0f1e33f60cc003c660fd800000f0003f60fcfc337eafdc3f330cdfabf5
  | 2, 3 => 0xfc000000f0003c60000033000cd4000000000000000003f000f1800000fc00335000003f0000003f3f0f1fb3f7
  | 2, 4 => 0xfcfc3f000fdc00000fdfbbf7000003f000fdc00000fc003c6000003f000cd400000fc00000000003c000fd800000cc003f5
  | 2, 5 => 0x3f66a00033000fd983f70c0c03f608fdc0c0c0fc613f700c0c3f062fdc003f0fc03bf7f00003f000ffc00000fc003ff
  | 2, 6 => 0xcccc3366afd43333001983f00cccc3c000f1833330cd9ab350cccc0000000000000fd9abf7000003f66af1833330fd9ab35
  | 2, 7 => 0xfcfc3f66afdc33330fdfbbf70cccc3f66afdc33330fd9abc60cccc3f66acd433330fd9a8000cccc3f000fdc33330f1983f6
  | 2, 8 => 0xf0f033000cd43c3c00000000000003f78cfdc3c3c0fde33c6000003f78ccd400000fde30000f0003f780fdc333f0fd9bbf7
  | 2, 9 => 0xf0f03f78cf183c3c0fde33350f0f03f78c0003c3c0fc003f70f0f03c78cfd83c3c0cde03f50f0f000780fc03c3c0f1e33c6
  | 2, 10 => 0xfc003f7e0fdc3f000fc003f70fc00007e0fc000000fdf83f70f0fc3f78efdc3f3f0fde33f70f0f03f7eefdc3c3c0fde33f7
  | 2, 11 => 0xfcf03f7ecfdc3f3c0fde33f70fcf03c7ecfd83c3c0fdfb3f70fccc3f7eafdc3f330fd9abf70fccc337eafd433330fdfabf7
  | 2, 12 => 0xf0f03f7eef183c3c0f1e33c60ccfc3f7eecdc33330fdfbb350cccc3366acd4003f0fdfb807000003f7ee000000000000000
  | 2, 13 => 0xcccc3f66afdc00000fdfbbf7000003f7ee00000000fc003f70fcf03f7eefd83f330fdfbbf50fc003f7eefc03c3f0fdfbbc7
  | 2, 14 => 0xfcf03f7eefdc3f330fdfbbf70fc003f7eefdc3c3c0fdfbbf70f0f03f7eef183c3c0fde33f70cccc3f7eefdc33330fdfbb35
  | 2, 15 => 0xfcfc337eacd43f3f0cd9abf50fcfc007e0fc03f3f001f80000fcfc00000fc03f3f0f1e33c60fcfc3366acd43f3f00000000
  | 3, 0 => 0xfcfc3f66afdc3f3f0fd9ab350fcfc3f000fdc3f3f0fc000000fcfc3c7ecfd83f3f0f1fb3c60fcfc3c78cfd83f3f0cdfabf5
  | 3, 1 => 0xfcfc3f7eef183f3f0fdfbb350fcfc3f7ee0003f3f0fdfb3f70fcfc3f7eafdc3f3f0fdf83f70fcfc3f78cfdc3f3f0fde33c6
  | 3, 2 => 0xfcfc3f7eeffc3f3f0fdfbbf70fcfc3f7eefdc3f3f0fdfbbf70fcfc3f7eefdc3f3f0fdfbbf60fcfc3f7eefd43f3f0fdfbbf0
  | 3, 3 => 0xfffc3f7fefdc3f3f8fdfbff7ffffe3f7eeffc3fff0fdfbbff0fffe3f7eefdc3f3f7fffffff0fcfc3ffeffdc3f3f0fdffff7
  | 3, 4 => 0xfc000000000000000001c0000003ff3f8fffbff70fcfc3ffeffdc3fff8fdffff70fffe3f7eefdc3f3f0fdffff7
  | 3, 5 => 0xf01c0070fe000c0700043f8f0001c0000ffc0000700003ff0ff01c0000fe00000701fc3f800001c0000fe0000070000000
  | 3, 6 => 0xf001c0780fe03c00700003f800001c0780fe03300701983f80cc01c0000fe00000701983f80c001c0600fe00cc0700643f8
  | 3, 7 => 0xf01c07f00e000c0701fc00800001c07f00000000000000000fc01c07e0fe03f00700003f80fc00007e0fc00000701f83f8
  | 3, 8 => 0xcc01c07f0fe00000701fc3f800001c07f00000000700003f80fc01c07f0fc03c00701fc3c00cc01c07f0cc00cc0701fc0c8
  | 3, 9 => 0xff0000780fc03fc0001983f00ff0000000fc03fc0001e03c00ff0000660cc03fc0000000000fc01c07f0fe03c00701fc3f8
  | 3, 10 => 0xff01c07f00003fc0701f83f80ff01c0780fe03fc0701983f80ff01c0000fe03fc0700000000ff00007e0fc03fc0001f8000
  | 3, 11 => 0xff01c0ff1fe03fc0701ffff80ff01c07f0ffc3fc0701fc3f80ff01c07f0fe03fc0701fc3f00ff01c07f0f003fc0701fc330
  | 3, 12 => 0xff0fc07f3fe03fc0f01fc7f8fffffc07f0ffc3fff701fc3ff0fff1c07f0ff83ff3701fc3fd0ffffc07f0fe03fc07fffffff
  | 3, 13 => 0xff01c0ff1fe03ffff01ffff80ffffc07f0fe03fc0701ffff80fffdc07fefe03ffc701ff3f80ffcdc07fafe03fccf01fd7f8
  | 3, 14 => 0x1f3000ff40000700003f80000033000cd43ff07c1fe3fc0ffc1c07f0fe3ffccf33fd7fafff0fc3ff3fe7ffc0f03fc7f8
  | 3, 15 => 0xcccc3366acd400007cdfe8000ff01f37f0ff43fc0701fc3f80ff0033000cd433337cd9abfd0cccdc0000fe033330cd9ab35
  | 4, 0 => 0xffcdf37faff43ff3701fc3f80ffcc337eafd43ff30cd9ab350ffcc000000003fc07cdfebf80ff01c07f0fe033337cdfeb35
  | 4, 1 => 0xff01c07f0fe03fc00f0003c60f0f1fc78cff83c3c700003f80f0f03c78cf1800007f0003fe00001c0000fe000000f0003c6
  | 4, 2 => 0xfff03c78cf183ffc000000000ff01fc7fcfe03fc0701fc3f80f0f1fc7fcf183c3c0f1e33c600001fc7fc0003fc07f1fc3fe
  | 4, 3 => 0xcccc3f66afdc00007fc003ff00001c0000fe000000fc003f70000000000fc03ffc7f1ff3fe0fff1c07f0fe03ffc0f1fb3f6
  | 4, 4 => 0xffcc3f66afdc3fc07fdfc3ff0ff01c07f0fe03fc00fc003f70fcfdff7eeffc3f3f700003f80fcfc3f7eefdc3c3c0fde33f7
  | 4, 5 => 0xfcfdff7fefdc3f3f0fdfbbf700001ff7fe0003ffc7fdff3ff0fff1c07f0fe03ffc0fde33f70ffcdff7faffc3ff3701fc3f8
  | 4, 6 => 0xfffdc07f0fe03fff0fdfbbf70fffc007e0fc03fff0f1e33c60fffc3366acd43fff000000000ff01ff7fefe03fc0701fc3f8
  | 4, 7 => 0x3f000fdc00007fe003c6000003c000f1800007fe003350000033000cd400007fe0000000000000000003fff7fdffbff
  | 4, 8 => 0xf000033000cd7c0000000000000001ff800ffc0000700003f8000003f000fdc00007fe003f800001c0000fe000007fe003f7
  | 4, 9 => 0xf0001fc000ffbc0007cc003fdf0001c0000fe3c00070000000f00003f000fdfc0000fc00000f000000000fc3c0000f0003c6
  | 4, 10 => 0xf0001ff800fffc0007fe003fff0001ff800fe3c0007fe003f7f0001ff800f1bc0007fe00335f0001ff800003c0007fc003ff
  | 4, 11 => 0xf0001ff811fffc03fffe03ffff0001ff80ffffc000ffe007fffffffff800fffc0007ffffffff0001ff811fffc0007fe03fff
  | 4, 12 => 0xcccdffe6acd433330cd9ab3500001ffe6a003f3007ff983fffc0c1ffe08fffccccffe657fff0f0fff873fffc0c0ffe047ff
  | 4, 13 => 0xff001fff80ffff3337ff9abfffcccdff800ffff3330cd9ab35fcccc00000003c0007ff9abfff0001ff800ffc33330fd9abf7
  | 4, 14 => 0xff0f03c78cf1bfc3c00000000f0001fff8cfffc0007fe003ff0f0f03f78cfdc3c3c7ffe33c60f0f03c78cf1800007ffe3000
  | 4, 15 => 0xf0001fffeefffc0007fe003ff0fcfdfffeefdc3f3f0fdfbbf700001fffee003ff007fff83ffff0f1fff8cffffc3c7fe003ff
  | 5, 0 => 0xf0001ff800ffc3fc07fffc3f80ff01c07f0fe000007fffc000ffcfdfffeefffff3f7fe003ffffcfc3f7eefdfff3f00000000
  | 5, 1 => 0xffffdffffeffffffc7ffff3fffffcdffffafffffc07fffc3fffff01ff800fffffc0701fc3f8fff0000000003c0007fffc3ff
  | 5, 2 => 0x3f7ee00000000fde3000000003f66a00000000fc0000000000007e000000000f1e3000000003366a000000000000000
  | 5, 3 => 0x1fff8c00000007ff9a80000001ff80000000007fdff80000001fc7fc00000007cdfe80000001c07f0000000070000000
  | 5, 4 => 0xfffffffff00000007fffffff00001fffff02000007ffffc0700001fffff00000007ffffc0000001ffff000000007fffb800
  | 5, 5 => 0x1fffff00000000cc003350cc01fffffcc030307fffff04f3333fffff32bc3c3fffffc39f0303fffff023c03ffffffc07
  | 5, 6 => 0x3c000f183c007fffffc00cccdfffffcd433337ffffc000cccc3f7eecd433330cd9ab350cccc0000000000007fffff35
  | 5, 7 => 0xfc01ffffffc03c3c7fffffc60f0f1fffff0003c3c0fdfbbc60f0f03c78cf183c3c0000000000001ffffff1800007ffffc00
  | 5, 8 => 0xfcfc000000003c3c7ffffff70f0f03f78cfdc33337ffffff70cccc3f66afdc00007ffffff700001fffff00000000fc003f7
  | 5, 9 => 0x1ffffffe000007ffffc0000001c0000fe03f3f7ffffff70fcfdfffff0003f3f0fdfbbf70fcfc3c78cf183f3f0cd9ab35
  | 5, 10 => 0xfff03c78cf183ff37ffffffd0ffcdc07f0fe03ff30cd9ab350ff01ffffffe03fc07ffffc000ff01c07f0fe03fc000000000
  | 5, 11 => 0xf0001ff800003c000000000000fffdfffffffc3fff701fc3f80fffc3f7eefdc3fff000000000fff1fffffff83ffc701fc3f8
  | 5, 12 => 0xffcfc00000003fc3c7fffffffff0f000000003f3337ffffffffcccc00000003c0007ffffffff0001fffff003c0007fe003ff
  | 5, 13 => 0xffffe3f80f01fffff801ffc00ffffe00000fffffff80000000ffffe00000003ffc07ffffffffff0000000003ff3f7fffffff
  | 5, 14 => 0xffffe3366acd7ffff8cd9a800ffffe33000cd7ffff80198330ffffe30608c13fffff32654cafffffc38730e7fffff0204408
  | 5, 15 => 0xffffe3f78cfdfffff8fd9abf7ffffe3f000fdfffff801f83f0ffffe3c78cf1bffff8f1e3000ffffe3c000f1bffff801e03c0
  | 6, 0 => 0xfffffff7fefffffffff1ff3feffffff37faff7fffff01fc3f8fffffc07f0003fffff00003f8ffffe3f7eefdfffff8fdfb800
  | 6, 1 => 0xffffffffffcd7fffffffffc00fffffffff0fffffffffffbbffffffffff8cffffffffff9abfffffffff800fffffffffe00000
  | 6, 2 => 0xffffffffffffffffffffffff8fffffffffffdfffffffffffc6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x94280500000014488110000008408010000001040801000000000000000000000000000000000000000000000000000
  | 0, 1 => 0x4010000000020c0150000000700000000000000000354a815000000d52a05400000354a815000000d52a05400000354a8150
  | 0, 2 => 0x35454d52a0fdcd515000002a72505094280f189414000002861444451220cd45111000002256111000000229414100000029
  | 0, 3 => 0xaa0000f001d555354a83ff7555400000abdd555000002af75554d52a0ffdd555000002af45500d52a0fe11540000002a8
  | 0, 4 => 0xaaaa0055f0002a80001540000a8a80054e000282800143000088880044a00008888004540000a0a00053000008080004400
  | 0, 5 => 0x100cc2200a016800c822014029000e028030060000802004007fffe0055fabc2aaab55ffd500aaaa0055f0002aaa80157c00
  | 0, 6 => 0xb00fe2a80f01e002a8aa03c00b00542a80001cc03f3fcab957300fc2a00e01c803c2f0a3146200f02800c01840331cc8a915
  | 0, 7 => 0x802030081100300404020000840301d52b056100c040004008baafe2ad5f01fd57f8aa03eafb00feffaaf55ec03f8aa03c07
  | 0, 8 => 0xf03ff2a81f03f2aeac0357c08c23230091502302c2c0214c08f575700811abf00c0f56ac558c03030081102300c0c0204408
  | 0, 9 => 0x40f01d52f05e103c05041c03810ccc6306a0d4632310d1a83114c4c430628d4430314c9893110c0c430620c4410110c08031
  | 0, 10 => 0xf0fff6b87f0ff6bebd0f5fc39f5f5f43873aff43c3f5ebcd79d0f0f438730e743c3c0a14c2980a0b43873043414150e08039
  | 0, 11 => 0x43301d53b07610cc0610640c8230f0ac18c318ac2c231630c2270708c184b188c0c270e11c2230308c1843088404230200c2
  | 0, 12 => 0xf33ffae99f33faeeee3377ccaf77778c995bbf8cccf76ed5dae33338c99532b8cccc224548a822238c9951038444632200ca
  | 0, 13 => 0x440051220cc030300c1823040c0c02040881020200c1821000404030200c10300004180300f3f3fcf9f73eccf0f33c798f3
  | 0, 14 => 0x144442200089400001cc881100ccc071668cd0730314d98b311cc4451660cd43300145983300cc0000440880220014598110
  | 0, 15 => 0x1c44473620cd453131cc98b35144cc7322acd451111cc883351444473220cd451111cc883351444473220cd451111cc88335
  | 1, 0 => 0x1ccc473668cd473111cd983351cc4473660cd473111cd983351cc4473660cd471311cd8a3351c4c473628cd471311cd8a335
  | 1, 1 => 0x1cccc7366acd473331cd9ab350cc887366acc032321cd9ab1418c8c7366a4c462331cd9a915088887366a440222208912800
  | 1, 2 => 0x1cccc7366acd473331cd9ab351cccc3264ac94733318d1aa351cccc2244a89473331cd9ab351cccc7366acd473331cd9ab35
  | 1, 3 => 0x1cccc7366acd473331cd9ab351cccc7366acd473331cd9ab351cccc7366acd473331cd9ab351cccc7366acd473331cd9ab35
  | 1, 4 => 0x1ccccf76eadd473333ddbab751cccc7366acd473331cd9ab351cccc7366acd473331cd9ab351cccc7366acd473331cd9ab35
  | 1, 5 => 0x1ecec7376ecd473b39cd9ef351ccee7366fcd5f7771cd9abbf5ddcc7366aef4f7373ddbabf73dcdc7366aedc73331cd9ab35
  | 1, 6 => 0xbccfe7be6fcde733b9ef9bf353ccfcff6eeddcf33f1ed9bb371eeee7377fcd47bbb9cddff351eeee7377fcd47bb31cddeb35
  | 1, 7 => 0xf0c0b4788f10bc0c271e13c22f05094780f183c00251e03c00f00000500a002800251e01400500094280f0373f3dcf9ef3d
  | 1, 8 => 0x250f0bc28cf1894142f0a03c625050bc280f1894142f0a03c625050bc280f1894142f0a03c62505028000a1800002f0a0140
  | 1, 9 => 0x2f050bc780f18bc142f1e03c62f050bc780f18b4342f1a23c62d0d0bc688f18b4342f1a23c62d050bc680f189c1c2f0e13c6
  | 1, 10 => 0xf0a0bc78cf0038382f1e33442b0b0bc78c708a83c2f1e31460a0a0bc78c50028280a1430002f0d0bc788f18bc142f1e03c6
  | 1, 11 => 0x2f0f03870ce18bc3c2b1632c62f0f02850ca18bc3c2f1e33c62f0f0bc78cf18bc3c2f1e33c62f0f0bc78cf18bc3c2f1e33c6
  | 1, 12 => 0x2f0f0bc78cf18bc3c2f1e33c62f0f0bc78cf18bc3c2f1e33c62f0f0bc78cf18bc3c2f1e33c62f0f0bc78cf18bc3c2f1e33c6
  | 1, 13 => 0x2f0f0bc78cf18bc3c2f1e33c62f0f0bc78cf18bc3c2f1e33c62f0f0bc78cf18bc3c2f1e33c62f0f0bc78cf18bc3c2f1e33c6
  | 1, 14 => 0x2f0fabc78ff19fd7d2f1e33ef6f5f0bc78cfb8fd3d3f5eb3f73f4f4bc78cf9cbc3c2f1e33c62f0f0fd7acf58bc3c3f5eb3d6
  | 1, 15 => 0x3f0fcff7aef5cfc3f2f9e3bc72fafabc7dff18bebeaf1f7fc62fafabc7dff18bebc2f1f73c62f8f8bc7cef18bcbcaf1e77c6
  | 2, 0 => 0xfc0000540a802a00355f81500f400d57a0fc03700355b83f005400d52a0fc3bcfcef3e77cebf0febef8ff1ebc3eafbe3fc6
  | 2, 1 => 0x1fccc7376aed47b333ddfab751f444f77a0fd477333ddbabf515444f72a0fd53f40355f83f83fc54d57e0fdc3f00355f83f0
  | 2, 2 => 0x2fcf0fd7ecfd8bf3c2f1f33e62f8f0fd7ecf58bd3c3f5eb3f62dc50fd6e0fd895143f4a83f63fcdcf77eafdc7f333ddfabf5
  | 2, 3 => 0x35454ff2a0fdcd5152f8a03e7354547b220edcd5150a8002a725050ff2a0f5851113fca837500000ff2a0540ff3d3f5fb3f7
  | 2, 4 => 0x35454ff2a0fdcd5153fca83f735454ff2a0fdcd5153fca83f735454ff2a0fdcd5153fca83f735454ff2a0fdcd5153fca83f7
  | 2, 5 => 0x8888ff6ea540f7153fdb83f73d4d4ff6a8fdcdd1d3fce93f735c5cff2e2fdcd53f3fcabbf775554ff2a0ffdd5553fca83ff
  | 2, 6 => 0x3dcdcff6eafdcf7373fdbabf73dcdcbe6caf9cf7371ed9abb73dcdc2a44aa9cf7373fdbabf72d8d8ff6eaf5873333fdbab75
  | 2, 7 => 0x3dcdcff6eafdcf7373fdbabf73dcdcff6eafdcf7373fdbabf73dcdcff6eafdcf7373fdbabf73dcdcff6eafdcf7373fdbabf7
  | 2, 8 => 0x3f4f47b72cedcfd3d0a9432a73f4f4ff7acfdcbc3c3fdeb3d61e4e4ff7acdd428283fdeb1503f454ff7a0fdcf73f3fdbbbf7
  | 2, 9 => 0x3f4f4ff7acfdcfd3d3fdeb3f73f4f4ff7acfdcfd3d3fdeb3f73f4f4ff7acfdcfd3d3fdeb3f73f4f4ff7acfdcfd3d2f9e33e7
  | 2, 10 => 0x3fc54ff7e0fdcff153fdf83f73fc54ff7e0fdcff153fdf83f73f4fcff7aefdcfd3d3fdeb3f73f4f4ff7acfdcfd3d3fdeb3f7
  | 2, 11 => 0x3fcf4ff7ecfdcff3d3fdfb3f73fcf4ff7ecfdcff3d3fdfb3f73fcdcff7eafdcff373fdfabf73fcdcff7eafdcff373fdfabf7
  | 2, 12 => 0x2f8f8ff7eef58be3e2f9f3bc63ecfcff7eeddc7b3b3fdfbb751ecec7b76ecd4ea3f3fdfb9570a8a8ff7ee5402a2a0a953800
  | 2, 13 => 0x3fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf72fcf8ff7eefd87f3b3fdfbbf50fca8ff7eefc0fe3f3fdfbbd7
  | 2, 14 => 0x3fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf7
  | 2, 15 => 0x3fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f2f9f3be73fcfc7b76eedcff3f0a953aa7
  | 3, 0 => 0x3fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf7
  | 3, 1 => 0x3fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf7
  | 3, 2 => 0x3fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf7
  | 3, 3 => 0x3fefcff7fefdcff3fbfdfbff77fdfcff7eeffdff7f3fdfbbff3fcfcff7eefdcff3f3fdfbbf73fcfcff7eefdcff3f3fdfbbf7
  | 3, 4 => 0x45501d52a0fe11540400002a800001d52a0542ff3fbfffbff7bfcfefffeffdcffbfbfdffff73fefeff7fffdcffbfbfdffff7
  | 3, 5 => 0x45f01d52f0fe115c0754ac3f875555d52a0ffdd555754a83ff45501d52a0fe11540754a83f845501d52a0fe11540754a83f8
  | 3, 6 => 0x4f501d57a0fe13d40755e83f84f501d57a0fe13740755b83f84dd01d56e0fe13740755b83f84d501d56a0fe11dc0754ec3f8
  | 3, 7 => 0x4af01d57f05e12ac0755fc1580aa01d57f05402a80401540004fd01d57e0fe13f40755f83f84fd01d57e0fe13f40755f83f8
  | 3, 8 => 0x4ff01d57f0fe13fc0755fc3f84ff01d57f0fe13fc0755fc3f80fe01d57f0fc03e80755fc3d00ee01d57f0dc12ec0755fc1d8
  | 3, 9 => 0x4ff01d57f0fe13fc0755fc3f84ff01d57f0fe13fc0651f43e84ff0151770ee13fc0401542a84ff01d57f0fe13fc0755fc3f8
  | 3, 10 => 0x4ff01d57f0fe13fc0755fc3f84ff01d57f0fe13fc0755fc3f84ff01d57f0fe13fc0755fc3f84ff01d57f0fe13fc0755fc3f8
  | 3, 11 => 0x4ff01d57f0fe13fc0755fc3f84ff01d57f0fe13fc0755fc3f84ff01d57f0fe13fc0755fc3f84ff01d57f0fe13fc0755fc3f8
  | 3, 12 => 0x4ff0bd57f3fe13fc0f55fc7f87ff55d57f0ffdffd5755fc3ff6ff51d57f0ff97fd1755fc3fd4ff01d57f0fe13fc0755fc3f8
  | 3, 13 => 0xcff03d5ff1fe13feaf55ffff84ffabd57fffe13feaf55ffff84ffa9d57fefe13fe8755ff3f84ff89d57fafe13fc8f55fd7f8
  | 3, 14 => 0x55545f72a0ff555517dca83fd5554573220ef53ff07d5fe3fc4ffc1f57f8ff3bfccf77fd7fadff0fd7ff3fe73fc0f57fc7f8
  | 3, 15 => 0x1eecd7377acd42aa27ddfe9505ff45f77f0ff57fd17ddfc3fd5ff4573770ef577737ddbabfd5ddcdf76eaff577735cd9abbd
  | 4, 0 => 0x5ffcdf77faff57ff37ddfebfd5ffcdf77faff57ff35cddebbd5ffcd2255aab53fe27ddfebf84ff89f77fafe07bb37ddfeb75
  | 4, 1 => 0x6ff51fd7f0ff9bfd46f1f43ee6f5f1fd7acff9bd7c7f5eb3fe6f5f1bc78cfb995547f4a83fe65551fd2a0ff995546f0a03ee
  | 4, 2 => 0x6fff1bc7dcfb9bffc4a1572ae4ffa1fd7fcfe13fe87f5ff3f82faf1fd7fcf58bebc6f1f73c60aaa1fd7fc541bfd47f5fc3fe
  | 4, 3 => 0x7ddddff6eaffdd5557fca83ff75555ff2a0ffdd5557fca83ff75555ff2a0ffdbffc7f5ff3fe6fff1fd7fcff9bffc7f5ff3fe
  | 4, 4 => 0x7ffddff7faffdffd57fdfc3ff7ff55ff7f0ffdffd57fdfc3ff7fdfdff7eeffdff7f7fdfbbff7fdfdff7eeffdfd7d7fdeb3ff
  | 4, 5 => 0x3fefdff7fefdcffbf7fdffbf70aaa9ff7fe541fffd7fdff3ff7fff5ff7fcffdfffd7fdff3ff7ffddff7faffdfff77fdfebff
  | 4, 6 => 0x7fffdff7feffdffff7fdffbff7fffdff7feffdffff6f9f7bef7fffd7b77eefdffff4a957aaf4ffa9ff7fefe13fea7fdffbf8
  | 4, 7 => 0xb5455ffaa0fde94147fea83d6a5051bea80f1a51117fea8375944457ba20cd600007fea8150800012a800001ffff7fdffbff
  | 4, 8 => 0xf55557ba20effd5554aa002aff5555ffaa0fffd5557fea83fff5555ffaa0fff15407fea83f8c5501ffaa0fe2d5157fea83f7
  | 4, 9 => 0xf5555ffaa0fffd5557fea83fff5555ffaa0fffd5557fea83fff5555ffaa0fffd5557fea83fff5555ffaa0fffd5556faa03ef
  | 4, 10 => 0xf5555ffaa0fffd5557fea83fff5555ffaa0fffd5557fea83fff5555ffaa0fffd5557fea83fff5555ffaa0fffd5557fea83ff
  | 4, 11 => 0xf5757ffab1fffd57fffeabffff55ffffaaffffd555ffea87fff5555ffaa0fffd5557fea83fff5555ffaa0fffd5557fea83ff
  | 4, 12 => 0x9cccdffeeadd673335ef9ab3588889ffeea543f7557ffb83fffd5d5ffea8fffddddffeed7fff5f5fffaf3fffd5d5ffeac7ff
  | 4, 13 => 0xff555fffa0ffff7777ffbabfffddddffeeaffff7775ef9abbffdddd2ac4aabff7777ffbabfffddddffeeaffef7377ffbabf7
  | 4, 14 => 0xff5f5bef8cfbffd7d4ab432afff5f5fffacffffd7d7ffeb3ffbf4f5fffacfdebc3c7ffeb3d6af0f1bef8cf1a28287ffeb150
  | 4, 15 => 0xffdfdfffeefffff7f7fffbbffbfcfdfffeefdeff3f7fffbbf78a8a9fffee543ff557fff83ffff5f5fffacffffd7d7ffeb3ff
  | 5, 0 => 0xfff55ffff0fff3fc07fffc3f8cff01ffff0fe22a807fffc150ffdfdfffeefffff7f7fffbbffffdfdfffeefffff7f4ab53aaf
  | 5, 1 => 0xffffdffffeffffffd7ffff3fffffddffffafffffd57fffc3fffff55ffff0fffffd57fffc3fffff552ad50abfffd57fffc3ff
  | 5, 2 => 0x8aaabfffff5422aaafffffd508aaabfffff5422aaafffffd508aaabfffff5422aaaefbf7d408aaab7bf7f4422aaacab57c00
  | 5, 3 => 0x8aaabfffff5422aaafffffd508aaabfffff5422aaafffffd508aaabfffff5422aaafffffd508aaabfffff5422aaafffffd50
  | 5, 4 => 0x8aaabfffff5422aaafffffd508aaabfffff5422aaafffffd508aaabfffff5422aaafffffd508aaabfffff5422aaafffffd50
  | 5, 5 => 0x9eeeffffffdd67bbbdefdff358eeabfffffdc23abaffffff54ebbbbfffff76b6bebfffffd79cababfffff562eabffffffd57
  | 5, 6 => 0xafafbbefdff1a3eaaffffffd09eeeffffffdd67bbbffffff759eeeffffffdd67bbbdefdff359eeef2ad5f8967bbbffffff75
  | 5, 7 => 0x8feabffffffc2bebeffffffd6afafbffffff5abebeffffffd6afafbbefdff1abebecab57e86afafbffffff5abebeffffffd6
  | 5, 8 => 0xbfeff2ad5fa9effbffffffff7bfeffffffffdeffbffffffff7bfeffffffffdeffbffffffff7bfeffffffffdeffbffffffff7
  | 5, 9 => 0xcffabffffffe33feafffffff8cffabffffffe2ffbffffffff7bfeffffffffdeffbffffffff7bfeffbefdff9effbfdefdffb7
  | 5, 10 => 0xefffbbefdffbb7ffbfffffffddffeffffffff77ffbdefdffbdcffabffffffe33feafffffff8cffabffffffe33feacab57ea8
  | 5, 11 => 0xfffffffffffffffffcab57eafffffffffffffffffffffffffffffffffffffffffffcab57eafefffbfffffffbbffefffffffe
  | 5, 12 => 0xfffff2ad5fabffffffffffffffffff2ad5fabffffffffffffffffff2ad5fabffffffffffffffffffffffffffffffffffffff
  | 5, 13 => 0xfffff2ad5fabfffffcab57eaffffff2ad5fabfffffcab57eaffffff2ad5fabffffffffffffffffff2ad5fabfffffffffffff
  | 5, 14 => 0xfffff7bf7feffffffdefdffbffffff7bf7feffffffdefdffbffffff3af5febfffffebb77eeffffff6bd7faffffffcab57eaf
  | 5, 15 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffbefdffbfffffefbf7feffffffbefdffbfffffefbf7fef
  | 6, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 788 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 788 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 788 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 788 then wireAt i else 0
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
private theorem z3_c1 : span (Z 3) 32 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 64 → Z 3 i = true := span_ok z3_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c2 : span (Z 3) 32 64 = true := by decide +kernel
private theorem z3_b2 : ∀ i, 64 ≤ i → i < 96 → Z 3 i = true := span_ok z3_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c3 : span (Z 3) 32 96 = true := by decide +kernel
private theorem z3_b3 : ∀ i, 96 ≤ i → i < 128 → Z 3 i = true := span_ok z3_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c4 : span (Z 3) 32 128 = true := by decide +kernel
private theorem z3_b4 : ∀ i, 128 ≤ i → i < 160 → Z 3 i = true := span_ok z3_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c5 : span (Z 3) 25 160 = true := by decide +kernel
private theorem z3_b5 : ∀ i, 160 ≤ i → i < 185 → Z 3 i = true := span_ok z3_c5
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 3 i = true := range_split z3_b2 z3_b3
private theorem z3_m0_2 : ∀ i, 128 ≤ i → i < 185 → Z 3 i = true := range_split z3_b4 z3_b5
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 3 i = true := range_split z3_m0_0 z3_m0_1
private theorem z3_m2_0 : ∀ i, 0 ≤ i → i < 185 → Z 3 i = true := range_split z3_m1_0 z3_m0_2
private theorem z3 : ∀ i, 0 ≤ i → i < 185 → Z 3 i = true := z3_m2_0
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
private theorem z4_c11 : span (Z 4) 32 352 = true := by decide +kernel
private theorem z4_b11 : ∀ i, 352 ≤ i → i < 384 → Z 4 i = true := span_ok z4_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c12 : span (Z 4) 32 384 = true := by decide +kernel
private theorem z4_b12 : ∀ i, 384 ≤ i → i < 416 → Z 4 i = true := span_ok z4_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c13 : span (Z 4) 32 416 = true := by decide +kernel
private theorem z4_b13 : ∀ i, 416 ≤ i → i < 448 → Z 4 i = true := span_ok z4_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c14 : span (Z 4) 32 448 = true := by decide +kernel
private theorem z4_b14 : ∀ i, 448 ≤ i → i < 480 → Z 4 i = true := span_ok z4_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c15 : span (Z 4) 32 480 = true := by decide +kernel
private theorem z4_b15 : ∀ i, 480 ≤ i → i < 512 → Z 4 i = true := span_ok z4_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c16 : span (Z 4) 32 512 = true := by decide +kernel
private theorem z4_b16 : ∀ i, 512 ≤ i → i < 544 → Z 4 i = true := span_ok z4_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c17 : span (Z 4) 32 544 = true := by decide +kernel
private theorem z4_b17 : ∀ i, 544 ≤ i → i < 576 → Z 4 i = true := span_ok z4_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c18 : span (Z 4) 32 576 = true := by decide +kernel
private theorem z4_b18 : ∀ i, 576 ≤ i → i < 608 → Z 4 i = true := span_ok z4_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c19 : span (Z 4) 32 608 = true := by decide +kernel
private theorem z4_b19 : ∀ i, 608 ≤ i → i < 640 → Z 4 i = true := span_ok z4_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c20 : span (Z 4) 32 640 = true := by decide +kernel
private theorem z4_b20 : ∀ i, 640 ≤ i → i < 672 → Z 4 i = true := span_ok z4_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c21 : span (Z 4) 32 672 = true := by decide +kernel
private theorem z4_b21 : ∀ i, 672 ≤ i → i < 704 → Z 4 i = true := span_ok z4_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c22 : span (Z 4) 32 704 = true := by decide +kernel
private theorem z4_b22 : ∀ i, 704 ≤ i → i < 736 → Z 4 i = true := span_ok z4_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c23 : span (Z 4) 32 736 = true := by decide +kernel
private theorem z4_b23 : ∀ i, 736 ≤ i → i < 768 → Z 4 i = true := span_ok z4_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c24 : span (Z 4) 32 768 = true := by decide +kernel
private theorem z4_b24 : ∀ i, 768 ≤ i → i < 800 → Z 4 i = true := span_ok z4_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c25 : span (Z 4) 32 800 = true := by decide +kernel
private theorem z4_b25 : ∀ i, 800 ≤ i → i < 832 → Z 4 i = true := span_ok z4_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c26 : span (Z 4) 32 832 = true := by decide +kernel
private theorem z4_b26 : ∀ i, 832 ≤ i → i < 864 → Z 4 i = true := span_ok z4_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c27 : span (Z 4) 32 864 = true := by decide +kernel
private theorem z4_b27 : ∀ i, 864 ≤ i → i < 896 → Z 4 i = true := span_ok z4_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c28 : span (Z 4) 8 896 = true := by decide +kernel
private theorem z4_b28 : ∀ i, 896 ≤ i → i < 904 → Z 4 i = true := span_ok z4_c28
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 4 i = true := range_split z4_b12 z4_b13
private theorem z4_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 4 i = true := range_split z4_b14 z4_b15
private theorem z4_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 4 i = true := range_split z4_b16 z4_b17
private theorem z4_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 4 i = true := range_split z4_b18 z4_b19
private theorem z4_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 4 i = true := range_split z4_b20 z4_b21
private theorem z4_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 4 i = true := range_split z4_b22 z4_b23
private theorem z4_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 4 i = true := range_split z4_b24 z4_b25
private theorem z4_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 4 i = true := range_split z4_b26 z4_b27
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 4 i = true := range_split z4_m0_8 z4_m0_9
private theorem z4_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 4 i = true := range_split z4_m0_10 z4_m0_11
private theorem z4_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 4 i = true := range_split z4_m0_12 z4_m0_13
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 4 i = true := range_split z4_m1_4 z4_m1_5
private theorem z4_m2_3 : ∀ i, 768 ≤ i → i < 904 → Z 4 i = true := range_split z4_m1_6 z4_b28
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4_m3_1 : ∀ i, 512 ≤ i → i < 904 → Z 4 i = true := range_split z4_m2_2 z4_m2_3
private theorem z4_m4_0 : ∀ i, 0 ≤ i → i < 904 → Z 4 i = true := range_split z4_m3_0 z4_m3_1
private theorem z4 : ∀ i, 0 ≤ i → i < 904 → Z 4 i = true := z4_m4_0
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
private theorem z5_c38 : span (Z 5) 32 1216 = true := by decide +kernel
private theorem z5_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 5 i = true := span_ok z5_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c39 : span (Z 5) 32 1248 = true := by decide +kernel
private theorem z5_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 5 i = true := span_ok z5_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c40 : span (Z 5) 32 1280 = true := by decide +kernel
private theorem z5_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 5 i = true := span_ok z5_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c41 : span (Z 5) 32 1312 = true := by decide +kernel
private theorem z5_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 5 i = true := span_ok z5_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c42 : span (Z 5) 32 1344 = true := by decide +kernel
private theorem z5_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 5 i = true := span_ok z5_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c43 : span (Z 5) 32 1376 = true := by decide +kernel
private theorem z5_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 5 i = true := span_ok z5_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c44 : span (Z 5) 32 1408 = true := by decide +kernel
private theorem z5_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 5 i = true := span_ok z5_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c45 : span (Z 5) 32 1440 = true := by decide +kernel
private theorem z5_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 5 i = true := span_ok z5_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c46 : span (Z 5) 32 1472 = true := by decide +kernel
private theorem z5_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 5 i = true := span_ok z5_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c47 : span (Z 5) 32 1504 = true := by decide +kernel
private theorem z5_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 5 i = true := span_ok z5_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c48 : span (Z 5) 32 1536 = true := by decide +kernel
private theorem z5_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 5 i = true := span_ok z5_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c49 : span (Z 5) 32 1568 = true := by decide +kernel
private theorem z5_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 5 i = true := span_ok z5_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_c50 : span (Z 5) 20 1600 = true := by decide +kernel
private theorem z5_b50 : ∀ i, 1600 ≤ i → i < 1620 → Z 5 i = true := span_ok z5_c50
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
private theorem z5_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 5 i = true := range_split z5_b38 z5_b39
private theorem z5_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 5 i = true := range_split z5_b40 z5_b41
private theorem z5_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 5 i = true := range_split z5_b42 z5_b43
private theorem z5_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 5 i = true := range_split z5_b44 z5_b45
private theorem z5_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 5 i = true := range_split z5_b46 z5_b47
private theorem z5_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 5 i = true := range_split z5_b48 z5_b49
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 5 i = true := range_split z5_m0_6 z5_m0_7
private theorem z5_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 5 i = true := range_split z5_m0_8 z5_m0_9
private theorem z5_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 5 i = true := range_split z5_m0_10 z5_m0_11
private theorem z5_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 5 i = true := range_split z5_m0_12 z5_m0_13
private theorem z5_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m0_14 z5_m0_15
private theorem z5_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 5 i = true := range_split z5_m0_16 z5_m0_17
private theorem z5_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m0_18 z5_m0_19
private theorem z5_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 5 i = true := range_split z5_m0_20 z5_m0_21
private theorem z5_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m0_22 z5_m0_23
private theorem z5_m1_12 : ∀ i, 1536 ≤ i → i < 1620 → Z 5 i = true := range_split z5_m0_24 z5_b50
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m1_10 z5_m1_11
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 5 i = true := range_split z5_m2_4 z5_m2_5
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m4_1 : ∀ i, 1024 ≤ i → i < 1620 → Z 5 i = true := range_split z5_m3_2 z5_m1_12
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1620 → Z 5 i = true := range_split z5_m4_0 z5_m4_1
private theorem z5 : ∀ i, 0 ≤ i → i < 1620 → Z 5 i = true := z5_m5_0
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
private theorem z6_c24 : span (Z 6) 18 768 = true := by decide +kernel
private theorem z6_b24 : ∀ i, 768 ≤ i → i < 786 → Z 6 i = true := span_ok z6_c24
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
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 786 → Z 6 i = true := range_split z6_m2_2 z6_b24
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 786 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 786 → Z 6 i = true := z6_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446741878444392448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446741878444392448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446741878444392448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (29 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (29 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107915__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446741878444392448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446741878444392448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107915__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107915__k10

theorem PEqualNP.Outside.V_meta_107915__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282326425443898360015054931616595968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107915__k10.Seven.upper, PEqualNP.Outside.V_meta_107915__k10.Seven.lower⟩
