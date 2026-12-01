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

namespace PEqualNP.Outside.V_meta_107153__k10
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
def goal_63 : Nat := 0xfefefc00f0000000fefefc00f0000000fefefc00f0000000fefefc00f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (17, 49), (18, 50), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 42), (40, 44), (41, 43), (41, 45), (41, 57), (48, 49), (48, 50), (48, 52), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 48, 48, 48, 56, 56, 56]
def r2sG : List Nat := [42, 43, 28, 44, 29, 45, 30, 46, 31, 47, 49, 50, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 29, 57, 30, 58, 31, 59, 49, 42, 50, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 42, 44, 43, 45, 57, 49, 50, 52, 57, 58, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 16
  | 3 => 125
  | 4 => 491
  | 5 => 1224
  | 6 => 793
  | 7 => 49
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfe74122afe3a5bb4fad4148cea11bc58de4d55d3b1a975cfa8f88660a7df2222a51e431e7e666d44667f63a04fdc6dca424ed59e3febf60e1480215203d45e68
  | 3, 0 => 0x721f40b3704daf0c6ff7d7326c853dff6bb157e6692cc0f7678049b46412e53d5d417a725c8a4bfd58050879578d34d85549e3c74e63818c4e5260c74c06cb454a559c2845922c484489dd0c44717a8d43108dd94307e2ad418f7b5c3dea334d3d6d27e43c1474f83bc7d89b393d8f0036c2ffb1363d2fdd35a8fdd434d02bc5341fdfa0323e191631b7fcd2315f009c2ef0b4a62d3877c72b0c4694219ba6e321761fe12148b53d1ff4581a1c8edcd51a24343f1a0c118a191e085017d3d72216a8fea8162a046d15de0195154c8794136925691352874112ad2cf511e7fca40d67ebc70c8451bd0c21968309e709b1051796ea04f7308b03d45e6801710c38
  | 3, 1 => 0xfc3898f3fc31f4cff7db4010ef07fe1ee964a406e573883fe2fba8abdf8d1439db7a5cb9daf49990da706aebd463afead342700ed0a6173ecff43c94ca14b017c1ffd390c1d72103bd8ce612ba57da95b8d10c36b78fd3efb381becfb36cf87fb1c41b90b1a975cfb0c0dfcbb099b7e9aeb53496ac92650ca7a7382da774cc60a5b05777a52dff9ba2136c9ba1da1494a14a0e51a1129d039c8084c19b63abee9b4223c59990e4f698754b53942191ca9219177e9035d3c58e962f628b9da18d8b2079748889894387251ffd8535ddfa815625c77ebf35967e25dd797dc953fb7c240b3d7a1802b972c2b391729a56d6725d7dff
  | 4, 0 => 0x25b590a425316e7c2399901d22f865172249b8ef2248563821394d8b2137e34e1ff4581a1feecef81fc611111ec14fbc1e7445c31d9d52d31d57406e1d3e542d1d0016e11aa1b1fc1a96616a19a5f4f8199fa44619307b3d1926952818e5a2e0187e028b17e0d2f8170a0ac6155103bc1365dd7b12c979ff12a56eef124577031216b66f111598ea1027594a1024f6df0fdba14b0fa089200f94f09c0f5d7f4e0f25d7ff0e9a018f0e0a0d340e00de190d786e810c3c73940bf6c5410b103a630afa963c098d061008ae1b6707bfb571063b1bd605b3ab8105613f3d053d2c09051c7e7004ab29a6040709860394f2be0361dd19028b3e76015123d800062ca0
  | 4, 1 => 0x49cab5b049c53f04485283d046c1f8bd454ca4214511c9b444b30afb4494be4b427d32fc41ce25d2418de9ad418d52594091bc193fc5ecb13f355b513ee73ade3ebfb3ec3e6dec593e3f1edf3e1143ab3dea334d3d7a3f0c3d6d27e43d6a6bde3c753dcd3b932e063b8062a63a2027e43a03495439bec35c399e08ee394bff3438112dff37be943e37bc8253371ec4c2367e77bb36266be534e88b9f34e2c1f1347a5298341fdfa033e03755330f32033233dcfb3090e469305fe3482f7414a32f19477e2ea7bbca2c4a96b32bd4da7d2b0c46942a81371f2a31fc6c299ea47b292b84642885c46c2739f1a32721941b271bee8126a674c626a5bf9a26199564
  | 4, 2 => 0x67f696646759cc9a673abf30672afe3666a68d276693c7af65d6d85565be80566538b0c36508a38464efdd2b64ce836264b01975634ce55b62d5cb67627e59e962148b6c61ee1a1c61a6487f616c76ce6142b7a6614062bc6114a09a60f74dbc60c5fe905f72cc6e5f32447a5e355e855d73e8be5d60aa895d59feab5d2fafde5cf8b47a5cb60b205bd1b7a45a9fcb8559ed0d5f59572fb9583611bf5725f4a656b9d8165674fa39563c6562550433e454ad283953ef496953eda0a653918e96525991385246449050b7aa824f3dd50d4e8b08704dd7f6844d5f60bf4d433f184d355ac14cb458034bf9d5084bf373314bae89bc4ac0e5ac4ab6eaca4a08f62f
  | 4, 3 => 0x89f85e3089dd356c893897c5886f168a87fc4b0886773dbc83ac1cfc8311634182a5f4a88258c9e981219f4680f3cf488032deef7fb8e6397f222cb37e69f25c7e0ad04d7d73d5f97b63b36a7b45482a7b1469487ab2faf67a9b47ef7a6c78ce7a3b275579851466794c7cb4792247a077663c72763dce33762becf275d382cf75b57942759b69b874c6dd417477ff10742922e873b27a00734e8e7d725d7dff721f40b371c0ea11711f735f7113d22470d2bc79709e1e5c6ed2f7316ed27d6d6eb65c456e1ce8a16dcf41a86dcaa7f56d327b2f6c8076c76c48ad966b15ec2a6afc89946a8aa13a6a837b3e699db0656924fe89691c1fde68e85bb768b1366b
  | 4, 4 => 0xac6e4249ac165ffbabdfb8b2ab9f27d7aaff18c3aad3709daa01cf2ea95580f7a94bc335a800007fa59a053ba56e2a74a54cefdca4d97d37a40be7f2a3e77c7aa2ff006ca2ddebdaa1ff47fea1ee0909a1129d03a08fcb82a03ef7a4a00a4cfca002df1d9fabde4e9f3bae959ecbd6fa9e28ba229dabaeb99d8003619d61bcf59bdb21bf986254019830080b977b42cf9749b81f96628e7696428cf4963c1b0195cc75b99532e36195197eab945e667593fb258a93ed48359342618f9302eb7292a4fd3391191e7c90c1149d8ebc0df18ea2524a8d8b9d6c8d278fcb8d1aa4e28c9df41d8c5ab7128c4b3e8e8bc685098b9da18d8b6f9f568b4acd698a88da65
  | 4, 5 => 0xcc9b4939cc7270d8cb5e28e4cb543784cb139bd1cad52e48caa4edf7ca629aacca04b47cc911fcc0c8842f0ac87bc008c824d31cc70a1da4c67642f4c5fe9b36c56071b0c4a476d7c4379ff6c305a6ccc2b4ead5c230f8aac222749dc1b042bfc17f70fcc0d3c70dbfb70942bf87a072beed1e80be9aeb72be7a3714be5a7f6fbe57c5b7be4ba3d2bdfe697bbda7ed90bceca123bcae63d7bc8ebaf3bc4f8156bac3ddaeba57da95ba51ad90b9dafd35b94056acb891f115b88e9381b530e343b51db8cdb491b55ab4228b56b3a222c5b3345298b2cc4cb8b1ee1a17b1ca542cb1b316dab07bbb3cb02905adaf47845faf2d9232aec43fd4ae77d34dad7415fb
  | 4, 6 => 0xe62889d7e5f18e73e5eadad4e5989a28e52dd40be510eb3ce4688272e44e68fae342cf07e3423af8e301a9f7e2eb70bee2a1a978e23eec1de11a0190e0d0073fdf6ce084df00b5cede32243dde1b25badd5dcf6edd022f57dcdf3606dcadc368dc5a93a9dc37d507dc12d51cdbd61434dbcd71e7db5f6b73dacf471ad9e27d9fd8df7234d8749870d84788c3d8337787d75bc975d6f74381d6dccb37d69659a6d62cc4b1d5158ea0d490236dd474616ad467d090d43a4b93d4362b4dd30a948bd2f2563fd2f01a65d2a1b582d29c04d4d25dc788d22595ccd1f3d832d0cb3bb1d0778746cfdc3966cf00c298ce6eca84cdfde975cda09f43cd12778acccc05f9
  | 4, 7 => 0xffcf52b0ffcecc4affa6204fff99f960ff8d3644ff6e2c71fe07d990fd2b1a8efcabbe9ffb26667dfb1b1132fadf5574fa49bbe8fa2f5ab5f9c3bbd1f786d86cf77a3d18f774aac7f6c00c40f61be714f5700248f3d8b4e3f331a59df29c0322f28d2ffcf0ca8ed4f0b3f430eeb32ad4ee6d6279ee3d849bee2d3de3ed99876eed21eaf8ec9091b0ec143646ebe79a4eebdc2862eba1c027eada51aae8cb097be84dfe12e7e2eedbe6e99307
  | 5, 0 => 0xbe3ffc30be385490b845d9d0b61740f0b4418b50b3e9b630af843b20ab969410aae90500a9ed4870a8f191a0a5bd7e109b87a7709b4d998096031fa0951204c094735c209371a260935e1c208df58de088fc13e0854beec084180b707fb97b207958bad076544d3073d06f206fc084b06fbdb8d06d8340c06c73e9906aa83e806aa428206a973f7065d3d59060dde45058532c20578b83004ffdd2b04acf97404a2b7d3045dd3cc03f7a40b0328857a031c72af0316e7ed0300d0510276de4e0270f0a70268e32c020c917501b052b5018853ac0171f7ca015474d600fa242900f588b400f0f7d200a0b0a5008c585700668cc100405c1f001d962000094a57
  | 5, 1 => 0x17ae2d6217a28fcb172fbdb516dd984f16c22c9d168abb4f15ec7f3215e726611574f57b155679d615231f5a14d9ca70147ca21714390a691412610513d56c2a13a0d2411388ab8e135ab4b51333d47013218285130c0ab71306b43512ba71a612ab092012a2e18d125b452f12572066123d766412371215120bd46411f10a2211e323be119940c8117c6c9f113b5a981112772f10e4d0ef10c2d2d710ba421110b44504102c0afa0f7c57bd0f5d7f4e0f3e842d0f3882430f25242b0f0ea32e0eecf1720e7aff9d0dbc86a40d9470d50d92f77c0d28bfdc0cfb57fe0ce0e7820ce094770cc0f8d90c94b58c0c6a680a0c4274e00c3f65e30c2138ea0be45d6c
  | 5, 2 => 0x26d00eb326bd07f926b4c9c9262c23dc262903e825a9f5f825826ef3254a0c6d254a09ad250324b124f23b8224ca8ed42455efeb24031dce22ff1e5d22a98a43229cf3d02253b8b0224712a0223c258a22094a8b21eec99421a7a706219710852189302c215bed4a21394d8b21124de220f75b5a20f4f61620ee334f20cce0472079e9312012dee1200ac8891ffca32d1fea49071f87832b1eb8c9421e99e3811e30b3241dbe9c651d9b67cf1d7f3d131d57406e1d4f33081d30ceaf1cd4faed1c6133741c2f2ca31b2ebe321ade1e521a26422919ffae0b19db805519d30e4c19973273195d11de195bbb351939724f190f85b21903006a188fc63d17febdff
  | 5, 3 => 0x3302167e32931cd832905c96323f48cf31d106d031cb3db9318bd5ab316f0b9b31445117310e7a5a30cbe07c30b7acfb309c702a3098a7a130843acc3082e2d3305a5ddd3058c0652fbb95322f7be6bf2eb244ac2e81f2c72e672da42e492a822dd3b0c72db3d2c92d6cede02d06d4eb2cf428682cd4fb9f2ca2a8022c07d9562bdc6d1a2bce28e12b8e800e2b0586a02ab420572a81371f2a75b3bc2a4af4762a25a1182a24ac592a2216da29b6c26d29b13d062986c81e2962c10c294708c529392be428e6eb3828c9e6ca2860e3f22856925a282c4c25279cba0a278c8ba32771742227651b7527591c232748a479272cf5592721941b271c0af927032040
  | 5, 4 => 0x3f6d5bb43eb96c723e65f05e3e5889e93e34a48a3e2da6843d9d43143d712e043d6a6bde3d45870e3d1347d43d03a79b3cb70cd13ca6a8643ca52f1e3c765bdc3c4d96c33b9222443b810c3b3b7827413b6cdba33b5429933b1828e53ad63a713ad5297c3aa243643a8e6cb13a3ec4f93a3e870d3a0d2d5f39f7657e39d5d0ac39c3d61839761b0f38ca476838aa44f1388b2fbb3882791f3866a2e8380134f03763829b376013c33758db663750150f36ea4bfb36d030ee36a75b37369cb653369a03a8367ff6ad3649c63935adb6fc35a9023835776c7c355a3f8f351d1849350a92f034bed61734b3e7ec349cce1f3460a2d133c3db0a339d1d0a33847914
  | 5, 5 => 0x4d9404604d4e38404d0522bd4cc978274c90df3d4c73d2254c29d75c4bc1fa4c4b6f44bd4b3cfb964b367c5a4b35336e4b31b3d74b1775224b0e66dc4a9883354a4957e74a1021ad49aa6efd48f4880a48a25ae8482421f848092e6f47d517cd4790b99d476781d1475281cd4732a8f04705726646f4629b46c276fb4684d0d5466e751a466710ac46301548462eaf254618114d45ecefed45aafb88454225cc452dd6fb4509764244ea626c44d3bb3144b1259d44a77b0d44a5e0ed44920245447fdc734452def543f18ef843861a9e43432a2f42e0304d42cb120c4215fb90420f55f041676f0240fa61ed40af2504407b7be83ff1b3ea3fc2896c3f79ded0
  | 5, 6 => 0x5b2f8bbf5b2aafd55b1c856a5af182335a82c9205a5c69185a4a35135a3ab9d05a0242a659eca27259c835d1599f16e6598353bf597fed6659667bf958c3bd3f587dceb9587a953e583611bf57c55f4157981f095722f9d85709be0056d28a0655fa0416556ff688554adbb15545d1d354dbb4e4546fa0ed54469905542fa95753c5a94f5346aa8052d83cd952a7fbef529fba645290449e5246e07f52407c305205b3f851b63498518c98525166948f51585e4451042cd050c3a06450ae1bbf502fe964501631724fb632954f6cd6a04f05ade74ef65b8d4ed554144ea54b154e99cc414e6a95af4e24dc4f4def34be4dd467a74dd43a164dbec2084daffe39
  | 5, 7 => 0x6b00f3086ae2d1656aa59c146a5b304c6a4084ac6a399a7e6a2f0b336a1aa1af697a9e47696691be68d60ea468d384806899b2cf6867f923681424566806c50167ab9d39679aee0e672afe366725751466d0fe6c6659dae1659bc3546560cf94652973c365287fdd64d3f8ef644cb143643bdc2a642c7e8c6403955063ea524263e127f563d9222c630b7bff62d04245626a2d946269df11614757af614062bc613bd13b611bb7fd60e2802c60d64a62601c48fc5ff1100a5f634dc05f32447a5f23304a5e1ea9b05df0df425de3bd895dc0b3195d73e8be5d69a1635d60aa895d19db805c923a985c8091a95c6c3a955c52ff2c5b8cab0a5b5c916a5b419de1
  | 5, 8 => 0x77663c72771adf5077062fd076e3448f7670707175f1962675e3984675db4fb37599d1ce756cde6375105a4374650d0a745158a17449d604741e15ac740dc19e7404e46b73ae34587362fa85730b809972dd5fa272d3e47e726fd7fa724e599e722b2f1871eaf3d271df85a371c4d2a971bb60ef7157192270d54a9770caec6670778bd670622a80704b95256ff6330b6fde726c6f9c06236f7596346f3d2f656efdca066ed333a06eb65c456eab58dc6ea7c7856e77ce5f6e7097bf6e67fb316e52949d6e3f9ba66e0726606dede8cc6de88ffb6ddd1ae26cd24f296cccf6586c9a44756c9066906c112b0e6bdd55766bb49d3b6b6be00d6b4548f06b0ef0bb
  | 5, 9 => 0x86c652a186707ac786397f63860c53f085ff8aa385f65a0885d23bc385b2a79685a6dfa285972e5d8587a68e85266f5f84eb2ff984d4a58184b0e52884632c0e845e68fa8431aa0583c7ae4083c2ec5183bd106a83b2c97183260511831ffd5a82954d88826c12a681f8d22381e036f78199b4cf818f83b580d625bd80a75fa4804f83a1803226f57ffb1e057fb8e6397ef3c5187ed7a67c7e5c28fa7e1ecdbb7cc076ec7ca017d97c882c217b8a76567b77141a7ace48c97a3223ef7a16977a79f27d9f79d6689179715e36792247a07920f92c78ef740f78c23ed978a802487875334a785bace4784bbf617810c3237801950377f81dd977c33c61776f8041
  | 5, 10 => 0x952d84f89517053294649efa945f04c89432c4619429f44293ee813f9387f31392fd625092f8097f92d7056692c07c289279eafa924d9c759205d12a91d02bb991c45f66919d30bc9193c3f3912be68e9106d41290d264a190abe62b908582799032fec58fd048e28fb0175f8ee7445a8eaeb5308e966e4e8e57380e8e35e5068e24b6c48df89ed98de242328dd2bd148dd020eb8db44ceb8d9c7ce88d827fa68d17ddb38cae379e8c6e553a8c5ab7128c02e8408bf436388bcb64678bc685098b99b7e38b4211188ae92c2b8a3e9f4289dbd34189b3d91889867d528921a23c88a54dd58884cad2884b631387cc16fc87bb58348768b2ca8718ab3586f4177c
  | 5, 11 => 0xa38ae8eea2f7c798a2ddebdaa2c534e3a2822732a25f8e54a258083ca210f606a20c5853a0fc95f1a0c89a53a0c1d40aa074ef02a00bcc689fc4c4d59f6cb7db9f5d440c9f28829d9ee36dd59eccec0a9eb5cfe19e7a808a9dc023059d6fc8f59d098c519ce920829cad37d39c8f88b89c79a0d59c64f7779c3a17bc9bd032639b8b010e9b3834b99b2987979b25ef859a9f74039a6f9d909a4884fb9a2c86ee99b5081e996f2f4d98cd275a98636bbf9862540198594b8498465a7d982b096e981a7fb19796d86c9758a7fa972b49bc9716d45f970ee74596615042961a90139606f86f9601fc7395f5585f95f2c4f6956870619537d92b9533171e95317b1b
  | 5, 12 => 0xb197cf92b1145366b0d45681b0afbbb6b088d264b07bbb3cb075012cb043c4f8aff03073afe7dc87afbdf924af35fc04aebf4213ae71654cae5f5ab6ae4efe48ae1a46bfae1a0d34ad84b975ad7dd02fad6b137ead6a7af4ad0896e6accb79afac7324b9ac11f89babe6bf91ab3a9b2aab326613ab22ff09ab0ef50faaf4a897aac188f8aa0b27dba9b0d389a959c7dea8dcee9ba8aa8a6da8a31ceaa83fa4ada83e2e3ba80bf0bca7af5e17a76625afa74832bda7402b2ea720c412a71550b8a6d91a4fa6cf7934a691ab5ca68fadf3a688a08aa6800c0ea6672ce3a640d54ca5eb7ddea5e0f3d7a5894032a5860be7a55a74b0a4a491ffa4105ff6a405b46e
  | 5, 13 => 0xbefa3302bec9fad7be251f1ebde7287ebdb26f93bd9f315ebd9f050dbd94fb5cbd1e8435bcbad3a3bcb6816ebca2df68bc73d320bc51f8d3bc4af4cebc254964bc03baedbbac1ad8bb5cf69abb0ab1c1bae9c2f0bab9bbc6ba3e557cb9e573e4b9d08c15b9cd3d68b9cb3344b9829e9cb9457f69b90bc7f7b8ad7f39b8749894b8509e1fb80187f4b7e9bb8ab7bdb280b7a7018eb7a351a3b755253db6d032a5b68a4ec4b65ace33b649d858b645556bb5ed0261b5a724e5b58fea87b58bc654b55163dcb5379186b5058be7b4ffa72ab4fdb552b4de47eeb4a9ac4fb47a33c7b3487eb5b2f9fbd7b2d771ebb2ac420db2727b01b2107fccb1dc4f83b1ce4744
  | 5, 14 => 0xc9723bc0c94b17e5c94af8bac92249cbc8f9af64c8e55ee7c8dd7ec0c8d6c0e0c8aaa2a0c8717483c85313d9c847f7b8c83b68bac838169cc83637e1c800e6b7c7f3b449c7af3e81c7a76919c769850bc71c2625c7130ef6c70a1da4c6fddcc1c6c34accc6c0ce4ac6bd50f6c69134bfc67642f4c60715a0c5f2776ac5e399fdc5cdcdd5c5a0bc33c59ec6ddc59c8622c5769d1cc4f8b4ddc4bce472c4573584c3ff6c19c3b16ac4c33d36f0c1e9a112c1c1360bc1b042bfc1a31eeac198cef4c17ee991c108c83ec0fb0f87c0d3c70dc08895f2c06c5395c059da27c058edbcc0142c05c003e921c0036fafbfcef5f8bf3f03b7bf2582a5bf17dff2bf176e63
  | 5, 15 => 0xd8af0c8ed8997d34d84fc498d7beaccdd7b0afd5d7a4c347d7766248d75cce08d6e9da36d6e4235ad6c76f17d6ae20bad68d4994d6871de9d63f1363d62dfe99d6169237d604e0bdd5620d4dd5218509d4ef34d5d4b4dbd7d48eede0d47b0a26d4686ee3d405557fd3bb1c89d3988779d3915d2ed38e3526d3011eefd2ce36d3d2a19f05d2534c70d2422f7ad2026a49d18fd6add15bca1bd131f07dd0aba9e6d0659a4cd01d21abd00ca78ecfee193acfd61482cf7e45bacf3efdf5cf3c2a5fcef4e31ace9bae59cdc5c0efccd6a789ccc8eefccc9b7c2ecc390ac5cbf93cb1cb77e232cb44a517cb357b69cb222afccaeed997caaf2155ca48095dc99d5891
  | 5, 16 => 0xe5268ffae5212c0be50916fee4d0671ae4bf5b63e488b07ee46836a8e4568aa1e3cd2715e3c75c06e3918820e3489015e3451700e33fb3c4e2a1a978e2732dc8e24d63abe23592efe1cb2229e1c8b963e1c4ef9de1bf96cce1a55fc4e11ef245e0c609b9e0580566e04e7595e017178cdff76d0edfb2d70adf332520df1d9ec4dec2fc49debb4b64de91d331de83eaa5de7da463de711e67de0dba0fdd793310dd780f48dd5061ecdce4b188dcac43bddc37d507dc078996dbd0fff0dbbfc9c3db8b834bdb7d5d7adb70220adb6c606cdb395629db23dd61da6b1fe8da537008da499a3bda495288da35f109d9fc28ebd9c9a431d9b42b69d960ce75d8d3c869
  | 5, 17 => 0xf1bc8af1f19d343af17885b4f1385405f11dbd81f10f06fef090b822f054d6b3f04cd8f9ef924ed6ef727ca4ef493bb6ef324156ef219f26ef102f1cef102adceed42203edc88810edc18e4eed7b0c26ed6d0efeed50203eecf0a546eceabe4dec993de7ec7d7d2aec30daf8ec2b8227ec084871ec050bdeeb735b7feb49ab8eeaf95b5dea74cc9cea58f01aea18acbfea1491f6e9f4eed3e9eff5dce99f107be957ad7ee8ee5800e8859f11e83f6d4fe83b3bdfe80f1eebe77744a5e7519cd8e74fbb2ce7337c71e71ebad3e6c6a498e6742d63e66051dee65d21d5e65ca490e62889d7e5f18e73e5e9e77ee5c296c6e5bf5f27e59f57d4e55cd9d3e55a14ec
  | 5, 18 => 0xfe0d5df0fe08e54afd49d960fd37faa6fd2b1a8efd2716bcfd1cb711fd1379f7fcd77fedfc9d3e49fc5b533efc545ee9fb80e65efb6660b5fb57f2b4fac1ce00fa11661ef9c84bc8f9c3bbd1f9ba6bfdf8c33da4f8a0dad6f88d4e8ff85d38cdf7f7cad5f7de6ad3f7b07101f7a7a401f786d86cf756a9a8f6cbef38f6782336f66d5357f664384ef6534273f639a125f628e998f61ff699f61a9dc8f60e5294f55a79e4f53c6b27f5120726f50128d5f500f331f486daccf481aff4f46bb75af4429f86f4289207f427506cf3e1d4aaf3c398d9f3a17601f37558aff3721f03f3521ca4f2fa75f7f2ef1263f2ecd598f2d60a2cf28f741ef26d34e9f20eb813
  | 5, 19 => 0xffe1985eff694a6aff63f199ff549f7cfee8feb7fe3b6960fe2cbfc3fe0fd99a
  | 6, 0 => 0x16997c46162b89361606daaf15ec7f32157dfcbb151aebab14ba503713d3d5aa13d2224a13b45aae137a88fd1318f6721252c7fe12518a1a123d766411f189ee11bc967a1162bb2611228fcc110e5d16108d6dfb107e9cd91073d4a3106456270f1d4f220eecf1720ee46b7e0edf44480e239eb20d8bff020cfc97570cb26ec30cb0c0710c6db15d0c6a680a0c1f0e000bbdcae60b399cc60b2913090b1211600a8f191a0a4423ee08a9cc26089f33cb0889bb0307ca88f7073a15cb071954df06fc084b068b880005fd5b980514648204d5ab2904971f27040f9ee5030a85b50298d1d70232bda8020c91750143c50100f0f7d200d2cec200bf5a2e00ab1040
  | 6, 1 => 0x2783a867271c0af92710a2c326e78aef26c4925a265444e0265163c925d677f725c8794d24de895924ca8ed424b442f72458c7552427675d241d4e5323c7684123625cbf233e2fb22335a38b2286e15422847708224712a021e1a5bf21929846216351582151742e20cce04720c46e7420bdcc17209774912061d50f20426ff6203d2ca42012dee11fe5ed231fd30aa21face0891f2268931e99e3811e3fc1051e30b3241e268b4a1dc4750a1dc3efb01d96888e1d793c9f1cbeb3591bf18f371babc2941b27ec1c1afc76ca1abf489a1ab8ea191a8c5d501a6b01df19ffae0b19a03eb419421b8b182129ae17b3255717a1d4e016be2ba416a993be16a29913
  | 6, 2 => 0x38ed93633882791f3800e7bd37f376e33747a33c3728610b3726a6e33635668a354283933499b06f33efb1fa33cfe40333ab47e9337bd49d33201ef3331203073302167e32dbd398328c7aad3237c454323545cd323001793222731331c97665317830773155c7bc30f9371a30cbe07c30ad9865305e65283058c06530426352302f7f702ff722cb2f7ab1342e672da42e5ce8c32e33539c2df856482dd3b0c72d15b2c82c90bb082c7a8afd2c224c902b832bec2b60b1d12b5a38e42b3059cf2ada44522aac4f872a9081922a7002102a25a11829c0cf4729a703d029999734299687c8293ab3902901c84528f9ea3a28b66c2d2844556e27f476ae27b687b8
  | 6, 3 => 0x4a1f669f4a13515249f6935349f314bd49aa6efd49a63be6499bdcec4964c3174926913c490ff18948f3301948a89de648509f2348476cbe47fb653f47cd49bb4769b008470a126f46e95f6c46e268c9468a39f0467a579345ecefed455ae2854509764244a77b0d4421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425f623e422a5d574203767241b38e97416bc30e4131bcee40fa61ed40cf7f423ffd25853faa0f863f904bf93f3fdaf63f39a0f53f08f0b43ef8d7bc3e3740d13e1787fc3e0563833dc3e2e03c87552c3c118eb43bca0a203bb48dc83b77dcfe3b4b41b53ad5297c3aca590b3aa8c51f3a90ed8d39084ce83907abd0
  | 6, 4 => 0x5f7664e15f634dc05ecc520e5ea5d7675e6e6bde5e099f4d5e07eeb55d1606c25cf912485c9d32895c5e339a5c49674a5bde174d5b419de15b1c856a5acdc93c5a9fccc95a2630c359fe078c59f055ac591f854a58f343c758c48c98587a953e5868a8445800af9357eef7d656b6aa0b56a42bcf566162e95597d1b054ebfe0954d9b58154d31b0054ba759953d9c15753a382e3532813f151faf40951a0668951940cc751554ac750c8629350b4682e509dca565096d816507949fc506dc0425040efe94f161cee4e0334ef4def34be4dbd02604cbbd8de4c6f61cd4c2c42b44c06b8254bc5b85b4bc1fa4c4b238a544b0e66dc4a9883354a5318cb4a3abaf4
  | 6, 5 => 0x77663c727733446677255e1c77161f99762b060776257b457608388a75e3984675cfafc575a50a60758f919874cc0a5b74808b227320675172b5b260720dae277202970771819a927147ddb070caec667094e46870008ce66fde726c6f222de16e67fb316e1475e36dba8b396d508f746d2c97716d15c5bb6cd24f296c83f5186c1b06786bdd55766bd916aa6b39c3ea6a7a24be6a154a5669312ed56903545568d3848068bfd6486899b2cf68085fc3672bcafc6680b25b6645b3a56628f90d65b5203965440bea648dba396424cfef6403955062a9da60626c9aee61ae9954613ba46160f571d260cdd88f608d6d446059882c6058469f5fa7d13f5f8f9c1d
  | 6, 6 => 0x8c2ce74c8c2983ba8c283f288c1022408c0f4c408b9539878b5ee6068b5e8acf8af4ea418a3e9f4289b7e9ab899b077d89917c1f896d46be88a54dd5868fea9e8654e000860c53f085644ca08533794e851cbea084b43a9184a986b683cd53da83843cdf828aeb1582859975823ef06481e036f781a360e58199b4cf8191497781752d298115ff06804f83a1804e352d800c08e37fc9e4ab7fb4639d7ed86a567e6f39f97e20f2177df672ba7dcd5ae67d483bb77c70acdb7c6ec5527c4e6ee57c45ad7e7c12c6ab7b3afd9f7b301d977b10ef017ae1cc027a3e34e07a1b7382793b922178ed8fab78e5caf77893c61a7826769477c869c377bc7acf7778a69a
  | 6, 7 => 0x9fa82ea49f58456f9f47bbb29ee135369e7a808a9dcdfd5f9d6fc8f59d60278a9d5987ce9cd7c86e9cc9eb919ca69ca49c296cd39bd87a229b13b0519ab8b7ce9a8677eb9a5088a29a2c86ee99a208f79949cbf999330d2b98c33da398c0fff498995e8e98758bd39796d86c978f8c23977fb57d9711b12696d76d9f96d169f596a2744c961f70ec960124e295fd810195a13bcb95267c5e94f982ed94f7acee94f5682494f0857b94c9b8e99497c384945f04c893dd017f93d864889387f31393566aa39306df01926bdd1391865312914c0baa901a8c90900c538b8fb0175f8f68ffbf8ee8e5178e2d73338d5e72bd8d13ca228ca5c5cb8c60d3658c5ab712
  | 6, 8 => 0xbb1d02e4b9cdc7a0b9586fefb8bf053ab8b91c13b7f033fdb74b3e38b74203acb65ace33b6245d62b5eea7e8b5ed0261b5caf07ab5ae747bb4368c92b41f1d39b3f83c3eb3df80e7b2c3e744b193d19cb17d5d6cb1679528b13c39dcb0e3d783b01eb719b01037e0afa94676af5c2a1baf455a95af2e2725aed4c7cdadbee75dad78ba00ad4d1a65abd1ce00abadfb45ab4cedb1aad70a0aaaca9169aab824efaa0b27dba9f8df53a98c50e3a9578f43a9399454a727e641a6efb4ada6abb062a66b02e7a547fd17a49b422ba33b3f73a309b862a291472fa264a4c8a2421a9da228bd1ea1e21acea1781f09a1537116a138e8c2a0fedbeda05598a79fb13b5a
  | 6, 9 => 0xcf14380ccee2f620ce5e7691ce0cb97dcd974070cd10d5feccd6c929cc576b08cc35c40ccb685021cb54035dcb44a517cb222afccafe545ccaf3b50fcaeed997caae8294ca821623ca317b3bca063748c927175ac9202378c87e89e0c81ab465c74e1866c730abb0c71353fdc6936ca8c5906acac5622e4dc5475b0fc53ce369c4cc410ec4421c25c3d6bdf5c300d66fc25502c8c216fef1c200fca8c1a31eeac1792907c167c752c13b59b7c11f18b5c0cd5560c0913df2c09048bdc05c9a54c058edbcc0579f48c021465fc0162ac8c003e921bfbcc91cbf8b44f0bdc03678bdb3e450bd27e8bbbd1e4c92bc4af4cebc2d8309bc1b571dbbe6bb7ebb8024b6
  | 6, 10 => 0xe5bf0f32e5a9966ae4bbaa12e4716d0fe36a6108e3451700e344a98ee334c597e30e0f1fe27d7739e1c4ef9de1c42e7fe1933521e18661b7e1077c27df5125cddeee27ecde00f521dde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dd293507dcfb0037dcaa4c93dc657821dc2d1153dbacb6aadb8b834bdb4f75d6db399693db395629dafbf2fedab80af6d9c9a431d94ee17bd8e0665fd8d3399bd8b486f5d8af0c8ed7a4c347d6e9da36d6abde67d62ae13dd5bfeeb8d541c232d5067746d4d32304d4a036c4d4823c91d3c8b82fd3915d2ed2869fc0d1fce127d1f6bef8d18fd6add14559c6d131f07dd0bfbff8cffc5625cfab6502cf3c2a5f
  | 6, 11 => 0xf76d0a1af7403d5df6d64198f6a2d07af6782336f62e76c6f5ef3d0af566c459f5013eedf50128d5f48b452bf4662174f43dba5df365d986f2efe03bf2e9132ef2bffb5af2bf0bd8f226975ef2184e9af1365899f101ad9ef0e60ae7f0cdc61bf019a1fbf002dfd9efee9e34efaeab31efa6e514ef860791ef0e13f6ee4d150fee2bd2d8edc85178edb739eced80b709ed750da2ec993de7ec8750edec30daf8ec2f8c84ebdb381beafad8feeaddbe6feac18f0aea4becf7ea18acbfea1491f6e9e711a8e97bcb6ae942fe6fe909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e766eb92e71c54f6e6c6a498e6a496e0e64adac5e62e99cae5e68811e5c8a6d5
  | 6, 12 => 0xffc22430ff7b92f2ff694a6aff63f199feae405dfd54fe89fd2be6b5fcf7cf8afcd77fedfc4243fafbdf5e92fb579f69fa9f5b04fa0265aef9ba6bfdf9b7fa5ff979ff51f91bc0fbf8d00aecf8c7eac5f85def00f7f7cad5f7d55f41f7b07101f78bea83
  | 7, 0 => 0xff694a6afa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fd3915d2ec730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 2 => 0xf000f000f000f0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00ff000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc
  | 0, 3 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000033003300330033
  | 0, 4 => 0xa0a00000a0a00000000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000030303030f0f0f0f0000000000000000000000000000000000000000000000000303030303030303000000000000000000000000000000000000000000000000020202020a0a0a0a000000000000000000000000000000000000000000000000020202020202020200000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ff00ffffffffff
  | 0, 5 => 0xc0c0c0ccccccccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a00000000
  | 0, 6 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0ccccc0c0ccccc
  | 0, 7 => 0x222222222222222200000000000000000000000000000000000000000000000022222222000000000000000000000000000000000000000000000000000000002222000022220000000000000000000000000000000000000000000000000000111133331111333300000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff
  | 0, 8 => 0x3300330033003300000000000000000000000000000000000000000000000000323232323232323200000000000000000000000000000000000000000000000030303030f0f0f0f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa00000000000000000000000000000000000000000000000022222222aaaaaaaa
  | 0, 9 => 0x44444444444444440000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff000000000000000000000000000000000000000000000000333333333333333300000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000003333000033330000
  | 0, 10 => 0x55555555ffffffff000000000000000000000000000000000000000000000000555555555555555500000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050505050505050500000000000000000000000000000000000000000000000004c4c4c4c4c4c4c4c0000000000000000000000000000000000000000000000004444cccc4444cccc
  | 0, 11 => 0x888888880000000000000000000000000000000000000000000000000000000088880000888800000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff
  | 0, 12 => 0xa2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008c8c8c8c8c8c8c8c0000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a0000000000000000000000000000000000000000000000008888888888888888
  | 0, 13 => 0xaa88aa88aa88aa88000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a8a8a8a8a0a0a0a0
  | 0, 14 => 0xaaaa0000ffff0000000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000000000000000000000000000000000000000000000000000aaaa0000aa000000000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0
  | 0, 15 => 0xaaaa888888888888000000000000000000000000000000000000000000000000aaaa888800000000000000000000000000000000000000000000000000000000aaaa8800aaaa8800000000000000000000000000000000000000000000000000aaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000ffffffff
  | 1, 0 => 0xaaaaa8a8aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000000000000000000000000000000000000000000000000000aaaaa0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8888aaaa0000
  | 1, 1 => 0xaaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0000000000000000000000000000000000000000000000000aaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaaa0000000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8
  | 1, 2 => 0xaaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000000000000000000000000000000000000000000000000000aaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa
  | 1, 3 => 0xaaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88000000000000000000000000000000000000000000000000aaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000
  | 1, 4 => 0xaaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff000000000000000000000000000000000000000000000000aaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000
  | 1, 5 => 0xaaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff000000000000000000000000000000000000000000000000aaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb
  | 1, 6 => 0xaaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa000000000000000000000000000000000000000000000000aaaaffff0000ffff000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb
  | 1, 7 => 0xbabababababababa000000000000000000000000000000000000000000000000afafafafafafafaf000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aeae0c0caeae0c0c000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aaaaffffffffffff
  | 1, 8 => 0xcc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb
  | 1, 9 => 0xcccc0c0ccccc0c0c000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000cc88cc88cc88cc88000000000000000000000000000000000000000000000000cc44cc44cc44cc44000000000000000000000000000000000000000000000000cc0ccc0ccc0ccc0c000000000000000000000000000000000000000000000000cc00cc00cc00cc00
  | 1, 10 => 0xccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc88cccccc88000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cccccc00cccc0000000000000000000000000000000000000000000000000000cccccc00cc00cc00000000000000000000000000000000000000000000000000cccccc0000000000000000000000000000000000000000000000000000000000ccccc0c0ccccc0c0000000000000000000000000000000000000000000000000cccc8888cccc8888
  | 1, 11 => 0xcccccccc88880000000000000000000000000000000000000000000000000000cccccccc88008800000000000000000000000000000000000000000000000000cccccccc80808080000000000000000000000000000000000000000000000000cccccccc44444444000000000000000000000000000000000000000000000000cccccccc0c0c0c0c000000000000000000000000000000000000000000000000cccccccc00cc00cc000000000000000000000000000000000000000000000000cccccccc0000cccc000000000000000000000000000000000000000000000000cccccccc00000000
  | 1, 12 => 0xcccccccccc88cc88000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000cccccccccc000000000000000000000000000000000000000000000000000000ccccccccc8c8c8c8000000000000000000000000000000000000000000000000ccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c00000000000000000000000000000000000000000000000000000ccccccccc000c000000000000000000000000000000000000000000000000000cccccccc88888888
  | 1, 13 => 0xccccccccccffccff000000000000000000000000000000000000000000000000ccccccccccccffff000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0
  | 1, 14 => 0xccccccffccccccff000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000ccccccccffffcccc000000000000000000000000000000000000000000000000ccccccccffccffcc000000000000000000000000000000000000000000000000ccccccccfcfcfcfc000000000000000000000000000000000000000000000000cccccccceeeeeeee000000000000000000000000000000000000000000000000ccccccccdddddddd000000000000000000000000000000000000000000000000cccccccccfcfcfcf
  | 1, 15 => 0xcfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000cececccccececccc000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000ccfcccfcccfcccfc000000000000000000000000000000000000000000000000cceecceecceeccee000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccfcfcccccfcfc
  | 2, 0 => 0xeaeac0c0eaeac0c0000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000e0e0c0c0e0e0c0c0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000dcdcdcdcdcdcdcdc
  | 2, 1 => 0xececececa0a0a0a0000000000000000000000000000000000000000000000000ecececec00000000000000000000000000000000000000000000000000000000ececccccececcccc000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaeaea00000000
  | 2, 2 => 0xeeaaeeaa00000000000000000000000000000000000000000000000000000000eeaacc00eeaacc00000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa000000000000000000000000000000000000000000000000eeaa0000eeaa0000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ee00cc00ee00cc00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000ececececcccccccc
  | 2, 3 => 0xeeee0000aaaa0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eecceecceecceecc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa
  | 2, 4 => 0xeeeecccc00000000000000000000000000000000000000000000000000000000eeeecc00eeeecc00000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa000000000000000000000000000000000000000000000000eeeeaaaa00000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee0000cccc0000
  | 2, 5 => 0xeeeecccceeaacc00000000000000000000000000000000000000000000000000eeeeccccee00cc00000000000000000000000000000000000000000000000000eeeeccccececcccc000000000000000000000000000000000000000000000000eeeecccceaeac0c0000000000000000000000000000000000000000000000000eeeecccce0e0c0c0000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeccccaaaa8888000000000000000000000000000000000000000000000000eeeeccccaaaa0000
  | 2, 6 => 0xeeeee0e0eeeee0e0000000000000000000000000000000000000000000000000eeeecceeeeeeccee000000000000000000000000000000000000000000000000eeeeccccffffffff000000000000000000000000000000000000000000000000eeeeccccffffcccc000000000000000000000000000000000000000000000000eeeecccceeeeeeee000000000000000000000000000000000000000000000000eeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccceeee0000000000000000000000000000000000000000000000000000eeeecccceecccccc
  | 2, 7 => 0xeeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeececeeeecccc000000000000000000000000000000000000000000000000eeeeecececececec000000000000000000000000000000000000000000000000eeeeececcccccccc000000000000000000000000000000000000000000000000eeeeececaaaaa0a0000000000000000000000000000000000000000000000000eeeeecec00000000000000000000000000000000000000000000000000000000eeeeeccceeeeeccc000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea
  | 2, 8 => 0xeeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000000000000000000000000000000000000000000000000000eeeeeecceeeeeecc000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeee00eeeeee00
  | 2, 9 => 0xeeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeecceecc000000000000000000000000000000000000000000000000eeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeecececec
  | 2, 10 => 0xf050f050f050f050000000000000000000000000000000000000000000000000f030f030f030f030000000000000000000000000000000000000000000000000f000ff00f000ff00000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000000000000000000000000000000000000000000000000000f0000000f0000000000000000000000000000000000000000000000000000000eeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeffffffff
  | 2, 11 => 0xf0f0f000f000f000000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f03030f0f03030000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0
  | 2, 12 => 0xf0f0f0f0f0000000000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f0f0f0a0f0f0f0a0000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0f000f0f00000
  | 2, 13 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0000000000000000000000000000000000000000000000000f0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f0a0f0a0000000000000000000000000000000000000000000000000f0f0f0f0f000f000
  | 2, 14 => 0xf0fcf0fcf0fcf0fc000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fcfcf0f0fcfc000000000000000000000000000000000000000000000000f0f0f0fff0f0f0ff000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0f0fff0ff000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff
  | 2, 15 => 0xfaaa0000faaa0000000000000000000000000000000000000000000000000000fa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f8f8f8f0f0f0f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f2f2f2f2f2f2f2f2000000000000000000000000000000000000000000000000f0fff0fff0fff0ff
  | 3, 0 => 0xfaf0faf0faf0faf0000000000000000000000000000000000000000000000000faeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaf000f000000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaafaaa00000000000000000000000000000000000000000000000000000000faaaf000faaaf000000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa
  | 3, 1 => 0xfafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafaaaaa00000000000000000000000000000000000000000000000000000000fafa0000fafa0000000000000000000000000000000000000000000000000000fafa0000f0f00000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000fafa000000000000
  | 3, 2 => 0xfafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf8f8f0f0f0f0000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fafaf0f0aaaa0000000000000000000000000000000000000000000000000000fafaf0f000000000000000000000000000000000000000000000000000000000fafaeaeafafaeaea000000000000000000000000000000000000000000000000fafac8c8fafac8c8
  | 3, 3 => 0xfafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafafaf0fafafaf0000000000000000000000000000000000000000000000000fafafaaafafafaaa000000000000000000000000000000000000000000000000fafafa00fafafa00
  | 3, 4 => 0xfafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafaaafaaa000000000000000000000000000000000000000000000000fafafafafa00fa00000000000000000000000000000000000000000000000000fafafafaf8f8f8f8
  | 3, 5 => 0xfcccfcccf000f000000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccfccc00000000000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00000000000000000000000000000000000000000000000000fc00fc00f000f000000000000000000000000000000000000000000000000000fafafffffafaffff000000000000000000000000000000000000000000000000fafafafaffffffff
  | 3, 6 => 0xfcfccccccccccccc000000000000000000000000000000000000000000000000fcfccccc00000000000000000000000000000000000000000000000000000000fcfc0000fcfc0000000000000000000000000000000000000000000000000000fcfc0000f0f00000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcecfcecfcecfcec000000000000000000000000000000000000000000000000fcccfcccfcccfccc
  | 3, 7 => 0xfcfcfc00fc00fc00000000000000000000000000000000000000000000000000fcfcfc00f0f0f000000000000000000000000000000000000000000000000000fcfcfc00f000f000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcececfcfcecec000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfcccccf0f00000
  | 3, 8 => 0xfcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfca8a8a8a8000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcfcf0fcfcfcf0000000000000000000000000000000000000000000000000fcfcfcf0f0f0f0f0000000000000000000000000000000000000000000000000fcfcfcccfcfcfccc000000000000000000000000000000000000000000000000fcfcfcccf0f0f000000000000000000000000000000000000000000000000000fcfcfc00fcfcfc00
  | 3, 9 => 0xfcfcfcfcfc00fc00000000000000000000000000000000000000000000000000fcfcfcfcf8f8f8f8000000000000000000000000000000000000000000000000fcfcfcfcf0fcf0fc000000000000000000000000000000000000000000000000fcfcfcfcf0f0fcfc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfcf0f00000000000000000000000000000000000000000000000000000fcfcfcfcf000f000000000000000000000000000000000000000000000000000fcfcfcfcecececec
  | 3, 10 => 0xfe00fc00f000f000000000000000000000000000000000000000000000000000fcfcfcfcffffffff000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcfcfcf0f0000000000000000000000000000000000000000000000000fcfcfcfcfcfccccc000000000000000000000000000000000000000000000000fcfcfcfcfcfc0000000000000000000000000000000000000000000000000000fcfcfcfcfcf0fcf0000000000000000000000000000000000000000000000000fcfcfcfcfcccfccc
  | 3, 11 => 0xfeeefcccfeeefccc000000000000000000000000000000000000000000000000feeeccccfeeecccc000000000000000000000000000000000000000000000000feaafeaafeaafeaa000000000000000000000000000000000000000000000000feaafeaafaaafaaa000000000000000000000000000000000000000000000000fe00fe00fe00fe00000000000000000000000000000000000000000000000000fe00fe00fa00fa00000000000000000000000000000000000000000000000000fe00fe00f000f000000000000000000000000000000000000000000000000000fe00fc00fe00fc00
  | 3, 12 => 0xfefeaaaafefeaaaa000000000000000000000000000000000000000000000000fefeaaaafafaaaaa000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fefe0000fcfc0000000000000000000000000000000000000000000000000000fefe0000fafa0000000000000000000000000000000000000000000000000000fefe0000f0f00000000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000feeefeeefeeefeee
  | 3, 13 => 0xfefef0f0f0f0f0f0000000000000000000000000000000000000000000000000fefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeccccfefecccc000000000000000000000000000000000000000000000000fefeccccfcfccccc000000000000000000000000000000000000000000000000fefeccccfafa0000000000000000000000000000000000000000000000000000fefecccceeeecccc000000000000000000000000000000000000000000000000fefecccccccccccc000000000000000000000000000000000000000000000000fefecccc00000000
  | 3, 14 => 0xfefefcfcfafaf0f0000000000000000000000000000000000000000000000000fefefcfcf0f0f0f0000000000000000000000000000000000000000000000000fefefcfceeeecccc000000000000000000000000000000000000000000000000fefefcfccccccccc000000000000000000000000000000000000000000000000fefefcfcaaaa0000000000000000000000000000000000000000000000000000fefefcfc00000000000000000000000000000000000000000000000000000000fefefafafefefafa000000000000000000000000000000000000000000000000fefef0f0fefef0f0
  | 3, 15 => 0xfefefefefafafafa000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefecccccccc000000000000000000000000000000000000000000000000fefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefefcfcfefefcfc000000000000000000000000000000000000000000000000fefefcfcfcfcfcfc
  | 4, 0 => 0xff00fc00ff00f000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefefcfcfcfc
  | 4, 1 => 0xff00ff00fc00fc00000000000000000000000000000000000000000000000000ff00ff00fa00fa00000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00f0000000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00fc00ff00fc00
  | 4, 2 => 0xff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff0fff0f000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00000000000000000000000000000000000000000000000000ff00ff00ff000000
  | 4, 3 => 0xff88ff88ff88ff88000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff0fff0fff0fff0f000000000000000000000000000000000000000000000000ff0fff00ff0fff00000000000000000000000000000000000000000000000000ff03ff03ff0fff0f000000000000000000000000000000000000000000000000ff03ff03ff03ff03000000000000000000000000000000000000000000000000ff00ffffff00ffff
  | 4, 4 => 0xffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0
  | 4, 5 => 0xffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffaaffaaffaaffaa
  | 4, 6 => 0xfff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffccffeeffcc000000000000000000000000000000000000000000000000ffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccff00ff00
  | 4, 7 => 0xffff000000000000000000000000000000000000000000000000000000000000fffcfffcfffcfffc000000000000000000000000000000000000000000000000fffcfffcfff0fff0000000000000000000000000000000000000000000000000fffafffafffafffa000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff000000000
  | 4, 8 => 0xffff0000ffaa0000000000000000000000000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000000000000000ffff0000fcfc0000000000000000000000000000000000000000000000000000ffff0000fafa0000000000000000000000000000000000000000000000000000ffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000f0000000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000
  | 4, 9 => 0xffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0f0f000000000000000000000000000000000000000000000000ffff0000ffff00ff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffcc0000
  | 4, 10 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555000000000000000000000000000000000000000000000000ffff3333ffff3333
  | 4, 11 => 0xffffccccffffcccc000000000000000000000000000000000000000000000000ffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 4, 12 => 0xfffffafafffffafa000000000000000000000000000000000000000000000000fffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee
  | 4, 13 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff00ff000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffcfcfffff0f0000000000000000000000000000000000000000000000000fffffcfc00000000
  | 4, 14 => 0xffffffff000000ff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffccffffffcc000000000000000000000000000000000000000000000000ffffffcc00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffffaa00000000
  | 4, 15 => 0xffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000ffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff
  | 5, 0 => 0xffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffeeeecccc000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffc0c0c0c0000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000
  | 5, 1 => 0xffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000000000000000000000000000000000000000000000000000fffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000
  | 5, 2 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0000000000000000000000000000000000000000000000000ffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x851f26d0e76789aa3851f2788e437e9ab392a0d7c8e4a7e9aa39d9e275ce76795aa3929f26a8dfa789ab390e147c8e4a7c9d737e9e36a8e76789ab3851e2714e7678daa3
  | 3, 0, 0 => 0x9da147d9e249da14795cb492a147159449da43851f8492a147c9cb490e147e9d5492a147158a4929fa6a8ed490e147148f490a09754a449da4a805aa49da4a835f9491a095bd32492a147c95440027678daa38fe0c754a44
  | 3, 0, 1 => 0x9d9e56ad6f49ae0370ca449d9ff78daa4929f26ad6f492a1472d9249d98b550d5490e14714a44a2e4a851f24929fe7e9ab48fe105bd32492a147e9cb49da4a6f4a449d9b46a875491a0972ca4490e14805c5490e14715a74
  | 3, 0, 2 => 0x92a147e9aa4929fa6ad5b49da43805ab48fe14728a449ae035bd324929fa6acc4490e147154f4929fa6ad6f492a1472d9b4851e47156f49d9e56ad5b49d9e56acc4492a147158448fe1072ca448fe105bd2a49da147ddb44
  | 3, 0, 3 => 0x9da1478dcb49d9e5550c84a2e14795c549da14789cb49da4a7d9d749da14789d549d9e46ad6f49d9e36a8ed492a0d7149a4929fa6a8a449ae0372ca449ad8b550ed4929fa72daa49d9e36a96f492a147158e4929c56a88f4
  | 3, 0, 4 => 0x92a147d964490a14714a449da4a851f6492a0d7e9d54929fa6ad5449da4a7edaa492a0d7148f49da0d795d549d9e56ad54492a146bd9b4929fa6a8d849a2146d0a44929fa550c84929cb6a99b47e9e56ad6f492a147159f4
  | 3, 0, 5 => 0x929fa765d54851fa789d549d9e372daa4929fa769cb4a2e4a7e9ab490dc56aca449da4a78daa49da4a7f9aa49da4a7fdaa49da1478daa4a2e76795ab4929aa66cd8490e0d714a4490e1471475490e147edc549da43851f94
  | 3, 0, 6 => 0x9da087956f49d9e36a8d8490e1471473492a147c95b49a2147956f492a147d9f2492a147c96f49da4a7e9aa492a147f9c549d9e57616f49d9ab56d214851f26d56f40024a7e9aa3929f27616f4851fa78dcb49d9e36a8a44
  | 3, 0, 7 => 0x929fa6a96f492a147c99449d9e3769cb4851f27956f4929c56ad9f490e147149a49da4a7f9ab4929ff7e9aa49da4a7ddaa491a095bd30492a087e96f48fe10650ed49da4a799aa4
  | 4, 0, 0 => 0x92a146756f36164a851cb66cd859da4a831d529167692a1472d4559da4a801ab5bd67692a1472d235a4e3f851943b567692a1472d9559da4a851963b566b92a145bd3258fe147496f2916468256f3b48f59da4a72dab29167692a1472d1f59da4a7fdaa3b567692a14704a45
  | 4, 0, 1 => 0x9da4a769cb29167692a147b554592a147156f50d67692a1478dcb59da14795c55bd68a8fe14754a459da4a851fe72d67692a147fdcb59d9b56ad6f1d567692a145bd2c59da4a835d553d646825a75bced59da4a851b067d67692a147f9d558fe0c5bced29167692a1472c815
  | 4, 0, 2 => 0x9da1478dcb291676851f97956f592a147c96f3b564a851fa7156f59ae4a851cb29164a851c55bc97592a1466d6f39167692a2872c6c59d9e576dd55bd64a851f97c96f590a095bced29168592a145bd2759da4a7edab5bd66b929d5550a4592a14755c567d6769b64a5bd325
  | 4, 0, 3 => 0x9da4a6ad6f51566b9295f3b4a459da4a851df5bd67692a1472cad58fe145ace929164a7e9db7556f591a095bced29167690e14650ed50024a851fa72d27692a1472d9c58fe105bced23d67690e147547359da4a8517c51167692a1472d4359da147956f3b564a851c567ca45
  | 4, 0, 4 => 0x9da4a72daa1d567692a146f8a459da4a851cd29167692a1472d21500243851c529127692a14650ed58fe1069d6f3b568192a1472c8f59da58851cb1d567692a105bd3259da6d929cb29164a851fa5bced59da4a851fa72d67692a1472c9759da6d9296f4a966892a148056f5
  | 4, 0, 5 => 0x9da4a8516f4bd67692a1472c87591a095bd4f3b564a851c566d6f59da4a851f629167696e145bd2159da4a822015bd676929dc72daa59da4a6a96f5114009d9e56ad6f49da4a851d55e567692a14730a459da43851c529167692a147e55459da4a835953b5668851b55bca45
  | 4, 0, 6 => 0x9da4a851cb21963f8516b360a459da1478dcb361676929d56ad9f50024a7e9ab5bd27692a1072ca450024a851cb66d23f8416f3b4a459ae035bced231676929ab5bd4359da4a8516f4d567690e147549a59da5e8516f47d67692a147fdaa59da4a8c96f44964a851c55bc9a5
  | 4, 0, 7 => 0x9da4a6ad6f48567692a147ddcb5a224a851d529167692a1472c9a592a147e96f1a5676929fa6ad6f59da4a7fdcb6a967692a1472d9b59da4a851cb275676929e76ad6f59ae035bced23d67692a14799cb59da4a75555291676929c0550a459da4a851b251167692a147ad6f5
  | 4, 0, 8 => 0x9da4a81dcb2916938fe145bd3259da147916f3b568b92a147edc559a24a8516f53d64a851ff7e9cb59da4a8516f4f167692a145bd305a2e7692a147e567692a235bd3259ae0369d6f3b5676929ff6a8a459da4a851ca291676929b46a8a4592a147f9fa75567692a145bd345
  | 4, 0, 9 => 0x9da4a7e5ab5bd676851b95bd215851fa7956f3b564a851f27556f59da4a851de5bd64a851c75bd4359da4a851cb51166c8fd6f3b4a459da4a8516f0c967692a147bced59da4a851cb4a168992a14714a45a2e4a835c529167692a1472c3f58fe105bd4f3b568b92a14714755
  | 4, 0, 10 => 0x9da43851d523d67692a145bd3d59da4a851cb46967692a1472cb7591a097556f29164a851c55bc8f59da4a88d6f4a967696a145bd4459da4a851e85bd67692a145bd2959ae035bced29164a851fa5bcc559da4a8516f4fd676851e57556f59da4a8216f53d68b929c56aca45
  | 4, 0, 11 => 0x9da14795543b567692a147558a5a4e3f851cb29164a851fa7556f5a4e3f8516f4a967692a1470ca459ae03584ed2916769be035bd32592a147c96f291676851e57555b59da4a835d51d56769921462ced59da4a851cb49567697a145bd21592a147e9c75bd676851e5754c45
  | 4, 0, 12 => 0x9da4a851cb23d67690e145bd3259da4a7616f4c967690e14805d559da4a7fdaa36167690e14755a7592a147e9d5311676929aa69ced59da5f851e55bd67692a1475594592a147e9cb5bd67692a1472c8c59da4a851f85bd67692a145f14f592a147155b23d67692a1472d0b5
  | 4, 0, 13 => 0x9ae035bd4f3b5643851c55bca4597e4a851fa5bd646825683b4a459da4a851f45bd676851e25bced592a1472d6423d40092a147159f400276851e372d24a851fa550ed59da4a851c929167692a147a96f59da4a715aa2916638515b360a4592a147e9d556d676851b55bd325
  | 4, 0, 14 => 0x9da4a851614c963f841d55bca459da43851c72916768518b5bcd558fe105bced1c56769be0372ca459da4a851f64c967692a14805cb59da6f62d543b567692a147159f59da1478d6f3b567692a1472da759da4a8516f4c967692a3d6a8a459da4a6ad6f51164a851c65bc8f5
  | 4, 0, 15 => 0x9da4a851f55bd67692a146c94f59da147956f361676851cb6d075592a1472d9b5bd63f851c556ca458fe105aced29167690e1472ca459da4a6ad6f49567692a3b5513259da668518a3b567692a145d14f592a147e9cb3b567690e14754a459da4a6a96f53d67692a1472d185
  | 4, 1, 0 => 0x916147156f29166892a1472ca459da14791d55bd67692a145bcbc591a095bced1d5676929cb6a94458fe105bce92916468256f360a4592a1466d6f38d67692a1472ca4590e14590e329167692a145bd2a50027692a147d927692a1475584590e14714ed2916468256f398a45
  | 4, 1, 1 => 0x851fa795d55bd67692a016ad6f59da4a8b1cb29167692a145bd2e59da4a851ec5bd67692a14650d859da4a851cb63d67690e147554f59da69851b4291676929a7550d559da4a7fdda72d676795ab5bced58fe105bced28166392a1472ca459da4a851cb51d64a851fa5bcd85
  | 4, 1, 2 => 0x9da4a851d563967692a1472d4f592a146496f36167692a147a56f500276929ff6a928b92a147149a59da4a8516f4e567692a016ad5b59da147fde372d67692a1472d0959ae037556f2916769ba145bd325929fa6ad6f3b564a851cb66ced59da4a805ab31168b92a14648ed5
  | 4, 1, 3 => 0x9da4a851f35bd676851e55bd32592a147155423d67696a145bd4f59da4a851f865163f8416f3b47559da4a835c529164a851f25bd3258fe105bcd8291676851e57555459ae1462d6f3b567692a145bcfd59da147b56f3396769295f34ca459da4a72daa23d67692a147d8755
  | 4, 1, 4 => 0x9da4a851cb0a567692a147554659da4a8516f4ed67692a145bd3e59da6d62d6f3b5643835643b4a459da4a835d526964a851fa7555459da468516f4c164a8519b5bcd8590e14590d829167692a147550a59da4a851cb62d6769aa147956f59da4a72daa69d676929c4550a45
  | 4, 1, 5 => 0x9da4a755aa29167692a145bd3a592a147156f26d67692a145ad32592a147159f5bd676851e372d6f592a147156f1c567692a1467d105a024a8516f49d40092a147c96f492a1472dc523d67692a146bda759da4a851944c967690e14654ed59aa4a851fa5bd67690e145bd2d5
  | 4, 1, 6 => 0x9da6d929943b568b9da14795d559ae035bced225676929b35514f59da4a851c767d68a92a14714a459ae035bcd5291676929cb6a8a459da4a851f25bd676929ab5bd4f59da4a6fd6f29166b929a7550ed59da668515b4fd67692a1467d1159da4a8516f4b5676851e55bcc85
  | 4, 1, 7 => 0x9ae035bced1d567692a1a72ca459924a851c5291643851d5714a459ae035bcd829164a851fa72ca459da4a851684c967692a1472d9f59da4a851cb1c564a90e14714a45a2e4a851c523d676929ab56d4f592a147e96f32167692a147559f59da4a851ed5bd676929e06ad6f5
  | 4, 1, 8 => 0xa264a825d529168b92a14715a7592a147c96f1d564a851c567ced59da1478dcb3b5676929e56ad6f5a1a4a8516f49d64a851fe590ed59da4a851cb4c967692a145bd3659da4a851cb10168b92a147e9d559da4a8517c51567692a146512a59da01795ab5bd676851e56ad6f5
  | 4, 1, 9 => 0x9da668515b4c9676795db5bced5929c56ad6f23d676929cb6a94f591a095bced275676929aa69cd8592a017e9ab5bd64a851fa6ad6f59da4a851f65bd64a851cb69d9b59da4a8055432167692a147fc6859d9e5755ab5bd68b92a14805c5591a095bced1d167692a145bd335
  | 4, 1, 10 => 0x9da4a851f649d676795ab5bca45929fa755ab5bd64a851f26556f59da147e5b55bd67692a145bd265a2e43851c5291676851d556d2159da4a7e5d85bd67692a145bd2759da4a8516f4c567691a145bd3259da147c15b3b566b929683b4a4592a14801c55bd67692a0d7548f5
  | 4, 1, 11 => 0xa2e4a851c529167692a147e56f59da4a8356f4c967692a0d805d559da1478d6f361676851e56e56f59da4a851f940967692a0d755a759da42851d529168b92a145913259da4a805ab55167692a1472ca059da5f8516f48564a7e9db5bced592a147e96f18164a8516f591275
  | 4, 1, 12 => 0x9da4a851cb08d676929ab5bd3259da43835d529167696a1472ca459da4a851f956d67690e147547559ae465bced29164a851fa72cd85a2e4a851d566d67692a147d8ed59da4a7fdaa5bd68f92a095bd325929fa6ad6f29164a851cb66ca459da4a851cb20167692a1469d0f5
  | 4, 1, 13 => 0x9da4a835cb29164a851c55bd4559da4a8516f4ad67692a1472c7559da4a835d529164a8519f590d859da5f8516f48167690dd56aca4592a1466d6f38167692a147edcb59ae4a851c329167692a0d71ca4592a147f16f36167692a1472d8559da46851cb29167692a147dd6f5
  | 4, 1, 14 => 0x27692a23650ed5a3e4a825cb29168b9da4a805ab592a147159f23d67692a14771cb59ae035bcd2291676929ab67ced59da4a8516f4a168b92a147154f59da147b5e55bd64a8519b550d85
  | 5, 0, 0 => 0x9da4a8ae145bd4f69da4a8516f3b49669da4a8356f3b4a469da4a8518c5bced692a14755c55bc8f69da4a8520372ca469da4a851a95bced69da4a8518b550ed69da4a8516f3d88f69da4a8516f3b47569da4a8516f3b43369da4a851d55508f69da4a8516f510c869da4a851a736066692a14805fa7556f69da4a8516f3b4996
  | 5, 0, 1 => 0xa064a8519b5bced69da4a8516f2902f69da4a851a7564ed69da4a85161360a4600276851cb2901559da6d80d6f3b4a469da4a8516f1d42e69da4a8ed85550ed69da4a8516f4c88f6a164a8516f510d869da4a8516f3b4bf69ae4a8516f3b48f69da4a851cb53ced69da4a851cb510a46a1e4a8516f50ced69da4a851d5578a46
  | 5, 0, 2 => 0xa4e6d8fd6f3b4a469da4a851cb338a469da4a8916f3b46a69da4a8516f3b49169da4a851ae5bca469da4a8516f4fca469da14795d55bca469da4a892145bd3269da4a851613b47569da4a8516f3b4b969da4a8516f4e0ed6a3e4a8256f3b4a4698e4a8516f360a469da4a8516f4347569da4a851b069d6f69da4a8516f3b4bd6
  | 5, 0, 3 => 0x9da4a8516f490ed69da4a8ed543b47569da668515b53ced69da4a851a75bcf669da4a851d25bca469da4a8b16f360a469da4a851d569d5469da4a8516f2f42e60027692a142902559da4a851a05bced69da4a6ad6f3b4a469da4a8ed54360a469da4a8516f47ced69da4a851f96556f600276929cb2901f59da4a8518f5bcd86
  | 5, 0, 4 => 0x9da4a8516f514ed69da468516f53ced69da44851a75bced69ae4a851a75bced69da4a851b65bca469da4a8519a5bced69da4a8516f53cd569da4a8516f48ced69da4a8516f494c869da4a6cd543b4a469da4a8516f5513269da4a851955bced69da4a852017555469da4a72daa5bca4692a147156f2908f69da638515b3b4a46
  | 5, 0, 5 => 0x9da4a8516f3b4b369da4a851d567d6f69da4a8516f3b46769da4a851d55bc7169da4a851b35bd4f69da4a8516f510e069da6d9296f3b48f692a1466d6f3b4d869da4a8516f418ed69da668518b5bced69da4a851cb334a460027692a147fdcb59da6f9196f3b4a469da4a8516f4c85e69be6b80d6f3b4a469da4a851a75bd326
  | 5, 0, 6 => 0x9da4a851d52900769da5b8516f338a469da4a8516f53ce669da4a8316f3b4a469da4a851bb360a469da4a851943b47169da6a92a148056f69da4a8516f424d869da4a851d55bc9b69da4a8516f53d0169da4a8516f3b4b069da4a8516f3bca469da4a8516f3b48169da4a6ad5b3b4a4692a147e9d55bca469da4a8516f4c9126
  | 5, 0, 7 => 0x9da4a851d55bd3269da4a851af5bca469da4a825683b4a46a2a7692a14754a469da4a851fe5bced69da4a851ff5bced69da4a8516f53cd86a2e4a8516453ced69da4a8516f4a07569da4a8fe145bd3269da4a8456f3b4a469da4a851865bced69da4a8516f3b42b69da4a8916f3b46c69da4a8519556ced69da4a8a2145bd326
  | 5, 0, 8 => 0x9da6a851b55bca469da4a8519f550ed69da6d929a75bced6a164a8516f3608f6a2a3f8516f3b4a469da4a851b05bca469da4a851c7550a469da4a851d55aca469da4a851cb2908f69da4a8516f3b48869da4a8516f5106069fa4a8516f3b48f69da4a8516f350a469da4a8516f4a88f69da4a8356f53ced69da4a851d540ca46
  | 5, 0, 9 => 0x9da4a851953b46669da4a8a16f3b46c69da6492a14754a469da4a84d6f3b4a469da4a851d55e8a46a4e3f8416f3b4a469da4a8517c360a469da4a8516f3d8a469da4a851d5550a469da4a90e14754a469da4a8516f3b4af6a3e4a8256f53ced600276851e55bced59ae4a5bd543b4a46a2e7692a147548f692a3f851c55bca46
  | 5, 0, 10 => 0x9da4a852015bcc869da4a8516f3eca469da4a8516f4c8a469da4a8518b5bcd869da4a8a17e5bced69da4a72daa3b4a469da4a851b056ca469da678518b5bced69da4a851cb550a469da4a8516d3b4a46002468256f3b4a459da4a6ad6f53ced69da578516f3b47569da448516f3b4a469da4a8516f46ca469ae4a8516f3b4a46
  | 5, 0, 11 => 0x9da4a851d55a0a469da4a8ca145bd3269da4a851ed5bced69da4a8516f3b49f69da4a851fd71d6f69da4a851935bced69da4a8516f3b49069da5f92a145bd326a164a851a75bcd869da4a8516f3b4a769da4a8edb0550a469da4a8516f50ced69da4a851cb510d869da4a851cb69ca469da4a8516f3b49469da4a851573b4a46
  | 5, 0, 12 => 0xa2e7692a145bd326a2e7692a14805d569da4a8a21472ca469da468256f3b4a469da6e8516f3b47569da4a8516f360296a2e7692a14755a769da4a8516f53c5f69ae4a851613b4a469da4a8516f3808f69da6f92a145bd3269da4a851d567ced69da4a6ad6f338a460024a851fa5bced59da4a8519c5bced69da4a8416f3b48f6
  | 5, 0, 13 => 0x9da4a851693b4a469da4a8516f3b4ab69da4a8516f52ced69da4a851e75bced69da4a8516f3b4b860027692a14650ed59da4a8516f3b4b469da4a8fe1472ca469da4a8516f3b4ad69da4a8596f3b4a469da4a851d55bca069da4a8fe145bd2a69da4a8516f3b47b69da4a8516b3a4a4692a145bd6450ced69da438516f3b4736
  | 5, 0, 14 => 0x9da4a8516b3b4a069da588516f3b47569da548516f3b47569da4a852007556f69da4a851ce5bca469da4a851d553d0369da6d9296f3b4a469da4a851fa5bced69da4a8516f3b49769da5e92a145bd4469da5f8516f3387569da4a851773b4a469da4a755ab5bc8f69da4a8e9543b4a469da4a851d572ca469f64a8516f360a46
  | 5, 0, 15 => 0x9da4a8516f484ed69da4a8516f53c5d69da4a8516f3b47369da4a8516f450ed69da4a851a75bce068fe0980d6f3b4a46a2e7690e14754a469da4a841a75bced69da4a851d538ca469da4a852016ad6f6a064a8516f3b48f6a2e4a851c55bca469da4a8516f3b47969da4a8515f3b4a469da4a851a25bced69da4a851b05bd4f6
  | 5, 1, 0 => 0x9da4a8516f3b4726a2e7692a1471ca46a0a7692a14754a469da4a851e06c16f69da538516f3b47569da6f929d5550a4692a145bced23c5569da4a8516f53cf669da66851d556ca469da4a6a96f360a469da4a851d55514f69da4a851cb38ca469da4a8516f474ed69da4a8516f348a469da4a851cb31ca469da4a69d543b4c86
  | 5, 1, 1 => 0x9da4a851d56156f6a067692a145bd3269da4a8516f53d3269da4a805d56ad6f69da4a8516f444756a164a8516f360a469da14755b55bc7569da46851d55bca46a364a851c55bca469da4a755ab69d6f69da6d9296f3b48a69ae4a8516f53ced60027692a1472c5659da4a851a7550d869da4a8516f4a8a469da4a8e1543b4a46
  | 5, 1, 2 => 0x9da6f92a1472ca469da4a852015bc6069da4a8656f3b4a469da6a92a145bd4f69da4a76da75bced69da6d9296f34ca46a2e4a851c7590a469da4a851cb3608f6a2e7692a14754a469da4a851a65bced69da4a851d05a0a469da4a8516f3b44169da5f92a1472ca469da4a851dd5bced69da4a8516f370a469da4a8516f3a4a06
  | 5, 1, 3 => 0xa2e4a851d5590a469da5f8516f3388169da4a851795bced69da4a8516f2903069de4a8516f3b4a46a2e7692a1472ca469da4a851b95bc8f69da4a8519f5bcd860023f8416f3b4a459da4a851925bced69da4a8516f3607169da4a851603b4a469da4a805db5bced69da4a851fb7556f69da4a851c75bc7569da4a8516f49ced6
  | 5, 1, 4 => 0x9da4a89d6f3b46b69da4a851cb5bc7569da4a851673b4a469da4a8516f4c8d869da4a805ab5bca469da5f8516f484ed69da4a851943b47569da4a835d55bca469da4a8516f3604069c24a8516f3b4a469da4a851d55bc7569da5e8516f338a469da4a852095bd3269da4a8516f3b42269da4a6d5ab5bca469da4a851b2360a46
  | 5, 1, 5 => 0x9da4a8516f3c8a46a2e4a851c53b4a469da4a851f95bced69da4a851d5574a469da4a851d53107569da4a8516f3b48669da4a8516b360a469da4a851cb69cd869da4a8516f3b47c69da4a8516f380a469da6d9296f53ced69da5892a145bd3269da4a8516f43ca469da4a8416f3b4a469da438516f3b49a69da3f8416f3b4a46
  | 5, 1, 6 => 0x9da4a851ad5bca469da4a8356f38ca469da4a8516f3b49d69da4a8516f38c7569da4a851d556c75692a1469d9b5bcd869da4a851b969d6f69da4a8516f480ed69da4a5bd5453cc86a2e4a8516438ca469da4a8519f3b46569da4a8516b3b4756a3e4a825d55bca469da5e8516f334a469da498516f3b4a469da4a8516f3b4746
  | 5, 1, 7 => 0x9da4a8516f3b42c69da4a8516f3b48b69da4a851713b4a469ca4a8516f3b4a469da4a8516f3b8a469da4a851d56556f69da4a851d15bca469da4a8519b5bced69da43851643b4a469da4a8dd543b4a469da46851683b4a469da5b92a145bd4f69da4a88d6f3b48f69da4a5bd553b4a469da4a8516f53cc869da4a755ab5bca46
  | 5, 1, 8 => 0x9da4a8516f3c0a469da4a85168398a469da4a755ab310a469da4a8516f3b49e6a164a8516f53cd869da4a851d55bd4569da4a851d35bca469da4a76d6f3b4a469da4a825d5550a46a067692a1472ca469da4a8516f394a469da4a8516f3b49a69da4a8516f3d0a469da4a8516f53c1069da4a851cb53ca469da4a8c16f31ca46
  | 5, 1, 9 => 0x9da4a8516f37c7569da4a851633b4a46a224a8516f3b4a469da4a85168360a469da4a8516f504ed69da4a8516f430a469da4a851d55bc8169da4a755ab56ca469da4a8516f3b49569ba3f8516f3b4a469da4a8516f3b44369da4a851b069d546a2e7692a147554f69da488516f3b4a46a4e3f8516f3b48f69da4a8516f3a4756
  | 5, 1, 10 => 0x9da4a851b85bca469da4a851cb360a460027692a1472d4459da4a835d53b4a469da4a8516f53ccc69da628515b3b4a469da4a85195550ed69da4a8516f534ed69da4a8516f360a069da4a8520972ca469da6692a145bd3f69da4a851915bced69da4a851a75bce46a024a8516f3b48f69da4a851d567c8f69da4a851683b4756
  | 5, 1, 11 => 0xa4e3f851a75bced69da4a8416f53ced69da4a8516f3b43f69da4a8516f3608069da4a8516f3b4ba69da4a851cb6a8a469da4a8516f358a46a3e4a825683b4a469da4a851cb3b47569da4a851ff72d6f69da5892a1472ca469da4a851d5564a46a4e7692a145bd3269da4a851ab5bd4f69da4a851d55bc8869da4a83d6f3b4a46
  | 5, 1, 12 => 0x9da6f80d6f3b48c69da4a851ed69d6f69da4a8c56f468c86a164a8516f50ced69da4a851805bced60027692a145bd3f59da4a8516f4a0ed600276851e57556f5a027692a145bd3269da5f92a145bd4569da4a8516f3b48269da4a8516f3b47e69da4a851905bced69da4a8516f53ce0692a1466d6f360a469da4a851b95bca46
  | 5, 1, 13 => 0x9da4a8516f3547569da468516f360a469da4a8516f500ed69da4a851c76716f69da668515b3b47569da588516f484ed69da468516f398a460024a851c55bc8f59da5a8516f360a469da4a755ab5bd4f69da668515b360a469ae4a851d55bca469da4a8a1d55bc6c69da4a8516f4c87169da4a8516f510ed60026b80d6f3b4a45
  | 5, 1, 14 => 0x24a8516f4c80a59da4a8516f3aca460024a851fa7556f59da4a851d56716f69da4a8516f488ed69da6b80d6f3b4a469da4a851855bcd869da468516f3b47569da4a851b963d6f69da4a76d6f53ced69da4a851d55bd4369da4a8516f3b48569da6f80d6f3b48f69da4a8c6145bd3269da4a8516f53c6069da4a8516f4c8646
  | 5, 1, 15 => 0x9da4a8c56f3208f69da4a851b15bca469da608516f484ed69da4a8516a3b4a469da4a8516f3987569da4a8516f438a469da4a851d55bcad69da4a851cb2905f69da4a8516f508ed69da4a851975bced69da4a88d6f3b4a469da4a8516f468ed69da4a8516f3b4b769da4a851c55bc8f69da4a8516f390a469da4a851995bced6
  | 5, 2, 0 => 0x9da4a851fa7556f6a264a851643b4a469da4a8516f3b4b669da4a8356f360a46a2e4a835643b4a469da4a851d55bc9769da4a8516f360756a2e4a851643b47569da438516f3b48f69da4a851d5304a469da6d9296f3b47169da4a8516f494ed69da4a6ad6f53ca46a3e468256f3b4a46a2e4a85164360a469da4a851e77556f6
  | 5, 2, 1 => 0xa0e4a8516f360a469da58851d55bc756a3e4a8256f398a469da4a851c85bca469da4a8516f42ced69da4a851ff72ced69da4a8356f3b47569da6692a145bd3269da4a851cb53cd869da4a8516f4c80a60027692a1472c8f59da4a85199584ed69da6f80da75bced6a4e7692a1472ca469da6d929d55bca46a4e3f8516f3b4a46
  | 5, 2, 2 => 0x9da5c92a145bd4f6a2e7692a14654ed69da4a8516f53c8169da4a851d55bd216a3e4a8256f360a469da4a851c569d6f69da5f92a145bd4369da4a851cf5bca469da4a851f05bced69da4a851d567ca469da4a8518a5bced69da4a851b95bd4f69da4a8519c550ed69da4a851ed5bca46a064a851d55bc8f69da4a8516f3b48c6
  | 5, 2, 3 => 0x27692a145bd3259da4a8516f3b47a69da43851a75bced69da478516f3b4a469da4a6ad6f360a469da4a8496f3b4a469da4a8516f3b48f69da4a8516f3b47d69da4a8516f47cd869da4a8c5a75bcc869da4a851945bced6a3e4a8256f3b47569da4a8516f4a8716a1a7692a145bd3269da4a852017156f69da4a851cb2904b6
  | 5, 2, 4 => 0x9da4a8516f23c2e69da4a8516f2902d69da4a8516f464ed60027692a1472da759da4a8c61472ca469da4a8516f3e0a469da4a8516f48cd869da4a8516f4c8c869da4a850ed2904569da5e92a145bd4f69da4a851955bcd869da4a851a15bced69da4a8516f3b47669da4a6ad6f3b47569da4a8516f3b49c69da4a851613b48c6
  | 5, 2, 5 => 0x9da4a851a75bced69da4a851b06156f69da4a851d55bc2260027690e14754a459da4a8516f540f669da6692a1467ced69da4a8516f364a469da4a8516f3608169da4a805db7556f60024a851cb2900a59da4a851613b48f69da4a865d55bca469da4a851825bced69da4a8516f514d869da4a8516f3b4aa69da4a851dd7556f6
  | 5, 2, 6 => 0x9da4a851a75bc2e69da6692a1472ca469da4a851cb2900a69da4a851a25a0ed69ae4a8516f354a469da4a8516f2905169da4a8516f5913269da4a851e15bced69da4a6c16f320a469da4a851ff5bcd869da4a8516f454ed69da6f80d6f3b4a469da4a852015bced69da4a8516f3e8a469da4a8ed543b48f69da5f92a145bd216
  | 5, 2, 7 => 0x9da4a75554320a46a2e4a851d5714a469da4a851f97556f69da4a851c55bca469da4a8516f478ed69da4a851d55bc8669ae4a8516f3b4896a324a8519b5bced69da4a8518d5bced69da4a8516f460ed69da4a851b75bca469da4a8516f290506a4e3f8516f53ced69da4a8516f3b4b169da4a841d55bca469da4a851d5615546
  | 5, 2, 8 => 0x9da4a851d55507569da4a8eda7550ed69da4a8416b3b4a469da438516f3b4a469da4a851985bced69da4a851d55bc9d69da4a8516f528ed69da4a8516f3b4a669da4a8c56f320a469da6f80d613b4a469da4a8516f524ed69da4a8516f458ed69da4a8516f3b44269da4a851b05bc7569da4a8516f49ca469da4a851a7584ed6
  | 5, 2, 9 => 0x9da4a8a16f44ced69da4a851d55bc9a69da4a851fc5bced69da4a851c05bca469da4a72daa360a469da4a851c556ca469da4a851cb320a469da5f8516f484a469da4a8516f4c81f69ae4a8516f360a469da4a8516f5145f60027692a1472ca459da4a8516f3d87569da4a8a16f3606c69da4a851d566d6f60027692a145bd2a5
  | 5, 2, 10 => 0x9da4a8b56f320a469da4a8516f4c8606a164a851cb360a469da4a851ee6e56f69da4a6c1ab5bca469da4a851f95bca469da4a8516f50cd869da4a851a75e0ed69da4a8520d754a469da4a851a35bced69da4a8516f4c87569da618516f3b4a469da4a76dd55bca469da4a8516f4c81569da4a8516f46c7569ae4a8516f3b4756
  | 5, 2, 11 => 0x9da4a851835bced69da4a851d35aca469da4a8416f3a4a469da4a851a73b46669da648515b3b4a469da4a851ed62d6f60027692a144c83759da4a8516f3b4a469da4a8519c5bcd86a2e4a8519c590ed69da6d9196f3b4a469da4a8519f590ed69da4a8516f3b4b569da4a839a75bced69da4a851cb30ca469da4a5bced290136
  | 5, 2, 12 => 0x9da4a851cb590a469da4a8516f2902e69da6e80d6f3b4a469da4b8516f3b4a469da4a8c5ab5bca469da4a8516f3b49369da4a8519b550ed69da4c8516f3b4a469da4a8516f360ad69da4a8516f3dca469da4a851845bced69da4a8516f38c9a69da4a8516f3b4ac69da4a755ab550a469da4a8517c3b48f69da1462d6f3b4ce6
  | 5, 2, 13 => 0x9da4a8516f3b42769da4a8416f3b4a069da4a851955bd3269da4a851d55bc3f69da4a851c65bca469da4a8516f51ced69da6d9296f360a469da4a851613b4a469da4a8516f3609769da4a8516f434a469da4a83dd55bca469da6f80d6f53ced60027692a016ad6f59da5f8516f494ce69a24a8516f3b4a469da4a8c21472ca46
  | 5, 2, 14 => 0x9da4a8b16f3b4a469da4a8c56f53cc869da4a8516f484d869da4a8516f3d4a469da4a8516f3b46e69da4a8ed543b4a469da4a8f17e5bced69da4a8518f5bced69da4a8517f5bced69da4a851683b49d6a064a8516f3608f69da4a851c55bd4f69da4a8516f3b48a69da4a8516f3b4a169da588516f3607569da6d9296f3b4756
  | 5, 2, 15 => 0x9da4a851cb2901569da4a851a7560ed60027692a1472d4f59da4a851cb5bd4469f64a8516f3b48f69da5f8516f3388f69da4a8516c3b4a469da4a8556f3b4a469da4a851cb2901f69da4a8516f4c88169da4a8516f3b49269da438516f53ced69da4a8516f34ca469da4a8516f4c86a69da4a852015bc6969da4a851d55bd446
  | 5, 3, 0 => 0x9da4a8516f424ed69da4a8516f384a469da4a851cb2906069da4a8516f534e969da4a8519e5bced69da4a88d6f3b47169da4a8516f510c769da4a8519d5bced6a164a8516f3607569da4a851b9550a46a0a4a8516f360a469da4a8396f3b4a469da4a851563b4a469da4a851cb2907569da4a8516f4a87569da5f8516f53d216
  | 5, 3, 1 => 0x9da6992a1472ca469da4a8516f53ced6a267692a14754a46a2e7692a0d754a469da4a851d55bd1a69da4a8516f4c84a69da4a851d55bcb769da4a8516f3b4286a2e7692a147547569da4a8516f4a0a469da4a8c16f320a469da668515b3b48669da458516f3b4a469da4a851bb3b4a469da4a8cd6f44ced69da4a8216f3b4a46
  | 5, 3, 2 => 0x9da468516f3b49d69da4a8516f53c2e69da4a8518e5bced69da4a8516f4448f69da4a8f9ab5bca469da4a851d5548a469da5f92a145bd4469da5f851a75bcce69da4a8516f53cfc6a4e3f8516f3b47169da4a851d55bd2569da4a8516f2906269da4a8516f4408f69da4a851d45bca469da4a8516f4c86c69da468516f3b4746
  | 5, 3, 3 => 0x9da4a851c75bc8f69da4a775ab5bced69da4a851d55bc8c69da4a8516153ced69da4a8416f360a460024a8519b5bcd859da4a851623b4a469da4a8516f3a0a469da4a8516f514c869da4a851d55bd0b6a024a8516f3b47169da4a851e05bced69da4a851a55bced6a4e3f851d55bca469da4a851953b46469da4a851cb290256
  | 5, 3, 4 => 0x9da4a851a73b46369da4a8516f3d8ad69da4a851d542cc469da14795a75bced69da4a8ed5453ced6a3a3f8516f3b4a46a4e3f8516b3b4a469da4a851733b4a469da658515b3b4a469da4a8516f3989d69da4a8517c3b4a469da4a851a7594ed69da4a8516f3807569da4a8416f3b4756a2e76929d56aca469da4a8516f360866
  | 5, 3, 5 => 0x9da4a8516f368a469da4a755ab5bc7569da4a851a75bd1169da4a851943b48f6a167692a145bd3269da4a8519b5bcd869da4a8516f3b46169da4a8515c3b4a469da4a8e5543b4a469da4a8518b5bced69da14805e55bced69da3f8518b5bced69da4a851d55bc8f69d24a8516f3b4a469da4a8516f504d569da4a8516f3609d6
  | 5, 3, 6 => 0x9da4a851c769d6f69b66b9296f3b4a469da4a851e55bced69da4a851d53108f69da5e92a1472ca469da4a8516f4fc8669da4a851ff72ca4691a148256f3b4a469da4a8516f3609a69da4a8516f428ed6a2e4a851643b49a69da5f92a145bd2569da4a851cb5bc8f69da4a851cb6d0a469da4a852015bcc569da4a851cb510ed6
  | 5, 3, 7 => 0x9da4a851c25bca4692a147e9a75bced6a4e3f8516f3a4a469da4a8516f38c8f69da4a8516f4fced69da14795d55bced69da4a851cb2904a69da4a851d556c8f6a3e4a8256f3b49d69da66851b956ca469da4a8516f41ced69da4a8516f3b48e69da4a8356f3b49a69da4a8516f36ca469da4a8516f3b42969da4a8516b3b48f6
  | 5, 3, 8 => 0x92a147156f3b48f69ae4a8516f348a469da4a8516f378a4600276929ab5bd4f59da4a8516f4c85869da4a8516f4c90269da4a8516f0b82969da4a851d569d6f692a14805fa5bced69da5f8516f338a469da4a851cb2906c69da4a851a75eced692a468256f3b4a46a164a851c55bca469da588516f4c87569da4a8516f518ed6
  | 5, 3, 9 => 0x9da4a8516f50cc869da4a8516f3a48f69da4a851c2584a469da4a8516f3b49869da4a851d569cc46a4e3f8516f3b4a069da4a851a740ced69da4a8516f3b4a369da4a851d65bca469da4a851cb69d6f69da4a835643b4a469da6f80dd55bca469da4a8516f4c921600276929cb6a8a459da4a852017556f6a3e7692a145bd326
  | 5, 3, 10 => 0x9da4a8516f3b4a969da4a8516f3b4a269da5292a145bd4f692a147e9d55bced69da4a851ac5bca469da4a8516f4c8c460027692a147559f59da4a8516f3603f69da4a852055bd4f69da4a85201754c469da4a8516f4dced69da4a851a75aced60027692a147b56f59da4a8520140ced69da4a8516f3f8ed69da4a851cb360756
  | 5, 3, 11 => 0x9da4a851ee5bced69da4a852017555b69da4a8516f4a0d869da4a851683b48f69da4a8516f538ed69da4a8516f5146069da4a6a96f3b4a469da4a8516f440a469da4a851b95bc7569da4a8fe14650ed69da4a851a75bce369da6f8518b5bced69da4a8516f420ed69da147956f3b4a469da4a8516f53c6969da4a851d569d5b6
  | 5, 3, 12 => 0x9da4a851cb3b48f69da4a8516f3b43d69da4a8516f3c4a469da4a8516f4c85669da6492a1469ced6a167692a1472ca469da4a85201550ed69da4a851a74446669da6d9295f3b4a469da4a8516f510d869da4a8516f4c92769da4a8516f444a469da4a851a7550ed69da4a851743b4a469da43851d55bca469da4a8516f56d326
  | 5, 3, 13 => 0x9da4a8516f3b49b6a3e6b9296f3b4a469da438516f38ca4692a147e96f3b4a469da4a8519f5bced69da4a8516f3b48d69da4a8516f3b47169da4a851c5550a469da4a8ee145bd3269da4a851ba5bca469da4a851a75bce969da4a86d6f3b4a469da4a851f15bced69da4a8516f2903169da5f92a148056f69da4a851c75bca46
  | 5, 3, 14 => 0x8fe148416f3b4a469da4a8516f4c86669da4a851943b4a469da4a8516f3b42a69da4a851f95bd3269da4a8516f468d869da4a8516f3a8a469da4a8516f360b769da4a851d569c6669da4a8516f484c869da4a8516f3548c69da4a851b23b4a469da4a851d55bca469da4a851a75a0ed69da4a8516e3b4a46a164a8516f360976
  | 5, 3, 15 => 0x9da4a851d5310a469da5f851b55bca469a24a851d55bca469da4a8516f494d869da4a8516f3b4a869da4a8516f4c8ed69da4a851a45bced69da668515b3b48f69da4a851cb5bca469da4a851c756ca46a124a8516f360a469da4a851895bced6a3e7692a1472ca469da5f8516f53cce69da4a88d6f3b47569da4a8516f3b4406
  | 5, 4, 0 => 0x9da4a8516f38ca469da4a851ff72cd8692a3f8416f3b4a46a2a4a851643b4a469da4a851d556ca469da3f851d556ca469da4a851885bced69da468516f3b48f69da4a8516f3b4846a4e3f8516f360a469da4a851d5584a469da4a8516f3b46d69da4a8516b3b4a469da3f8516b3b4a469da4a851cb69ced69da4a8516f3548f6
  | 5, 4, 1 => 0x9da4a8516f50c6069da147956f53ced69da4a851cb56ca469da4a8edd5550a469da4a8516f4c83769da4a8516f520ed69da4a851d5308a469da4a851d563d6f6a264a8256f3b4a469da4a8516f3b48369da4a8516f5105f69da4a8516f3608c60027692a145bd2759da4a851cb310a46a4e3f8516f3b47569da4a8516f42cd86
  | 5, 4, 2 => 0xa064a8516f3808f69da6f929a7550ed69da4a851cb2905669da66851a756ced69da4a8516f3608f6a2e4a851643b48f69da4a8516f53d1169da4a8516f53cc569da528516f3b47569da4a851d5598a469da4a8516f3b47f69da4a8516f3b43e69da43851d53b4a46a064a8516f50ced69da4a8516f3988f69da4a851cb714a46
  | 5, 4, 3 => 0x9da4a8516f4c83c69da4a851d563d5b69da4a8516f33ca469da6f80d6f354a469da46851a75bced69da4a8f61472ca469da4a8356f3b48f69da4a850d82904569da4a851815bced69da4a851d55e0a469da4a851763b4a469da4a851a85bced69da4a8516f3a4a469da4a851a75bcd560027697e145bd2159da4a8516f51ce36
  | 5, 4, 4 => 0x9da4a851d05bca469da145bd5b484ed69da4a821d55bca469da4a851683b4a469da4a8516f53ccb69da4a851d55d4a4692a145bd643608f69da4a8516f37ca460028b92a14714a450027692a147e56f59da4a8516f3b44669da588518b5bced69da4a851c75bd4f69da4a8519f3b4666a3a4a8256f3b4a469da4a8ee1472ca46
  | 5, 4, 5 => 0x9da4a851cb2906669da4a851fd5bced69da4a8516f328a469da4a8516f3b4a069da4a851d55bd4f69da4a8516f414ed69da4a8516f53cd069da4a851a75bce66a3e4a8256f3b48f69da4a8516f39ca4692a147e96f53ced69da4a8516f3b47869da4a8516f45ced69da4a8518f550ed69da4a8516f400a469da45851d55bca46
  | 5, 4, 6 => 0x9da4a835a75bced69da428516f3b4a469da6f80d6f360a469da4a852015bcd869da4a851cb5bd4f6a2e7692a14714a469fe4a8516f3b48f69da4a6ad6f3b48f69da4a851cb3b4a469da4a852035bd3269da4a851a75bcd86a2e4a851a7590ed69da4a8516f3b47769da4a8516f4a8ed69da4a89d6f3b46c692a145bcd8290496
  | 5, 4, 7 => 0x9da4a851d556d4f69da4a8516f3b4ae69da4a8516f460d869da578516f3b47169da4a775d56ad6f69da4a8516f53cc76002768516f4c81559b64a8256f3b4a469da4a8516b53ced69da4a8516f410ed69da4a852005bced69da6f80d6f3b47569da4a851d553cc469da4a851fb7156f69da145bced1d45469da4a8516f3b4806
  | 5, 4, 8 => 0x9da4a8516f4c8ce69da4a8516f324a469da4a8516f374a469da4a8516f540ed6a3e4a825a75bced69da4a8516f544ed69da4a851c55bc7569da4a851cb2903769da4a8516f35ca469da4a5bd54354a469da4a8d96f3b4a469da4a851a7574ed69da4a8516f528e669da4a8516f1d45069da4a8516f388a469da4a8516f53ce36
  | 5, 4, 9 => 0xa2e4a8519b5bced69da4a851d562d6f69da14805e57556f69da4a851d5560a460027692a145bc3c59da438516f360a46a2e43851643b4a469da4a8c56f3207569da5a8516f3b4a46a2e7692a147549a69da4a851cb2906869da668515b3b4a469da4a851a55aced69da4a8516f3b4b269da4a8516f49c756002769296f4c81f5
  | 5, 4, 10 => 0x9da4a8e614754a469da4a8516f53ce960027692a1472c7559da4a851855bced69da438356f3b4a469da4a805ab5bced69da4a8516f3b48969da146d56f3b47569da468516f3b4a469ae1480d6f3b4a469da5f92a145bd4f69da438516f3b47560027692a0d754a459da4a6ada75bced69da4a851703b4a469da4a8516f354a46
  | 5, 4, 11 => 0x9da6f929683b4a469da4a8516f3b0a469da4a8516853ced69ae4a80d6f3b4a460027692a145bd2859da5d92a145bd4f69da4a85161354a469da4a715ab5bca469da4a8516f398a469da4a851fb5bced69da4a851b05bc8f69da4a851d55bc2969da4a851c45bca469da4a851e57556f69da4a825a7550ed69da4a8516f3b4a56
  | 5, 4, 12 => 0x9da4a8516f3cca469da4a8516f360a46a2e4a851643b4a469da4a8517d5bd4f69da668518f56ced69da4a851f95bc7569da4a8516f530ed69ae4a8516f3b48c6
  | 6, 0, 0 => 0x28f92a095bced291a8b9da4a851643b4a479da4a8516f3b4a40fde7692a145bcd830ca479da4a851d55bca4129e7692a398516f3b4a479f27692a145bced291e7692a3b8516f53ced79da4a8516f3b48f1ade7692a145bced3207570027692a0d5bced291a7692a145bced2903870027692a145bced1d58009296f3b4a407c0a69da4a8516f560ed291e7692a145bcd8320a47
  | 6, 0, 1 => 0x9da4a8516f590ed1d5e9392a3f8516f3b4a470027692a146556f3b5a7692a145bced290357a0e7692a145bced291e7692a308516f360a479da4a8516f590d8291e7692a145bd543b48f700276929ab5bced291a7692a145bd443b4a479da4a8516f53ced199e7692a1480d6f3b4a479da3f852035bced291e7692a145bced2903679da4a851d55bca41b1e819da4a8516f380a47
  | 6, 0, 2 => 0x9fe7692a145bced291e7694a4a8516f3b4a479da4a8516f53ced0dde7692a228516f3b4a47002769296f3b4a407da7692a148156f3b4a479da4a8516f594ed291e7692a145bced338a470027692a145bc561298009da4a8516f514ed69da4a8516f53ca4181c0092a145bcf62900a6a3e7692a095bced291e7692a1469d6f3b48f79da4a8516f578ed291c009da145bced290156
  | 6, 0, 3 => 0x9da4a8516f360a4055e7692a147556f3b48f79da4a8516f3d8a4029c009da4a8516f53cd869da4a851a75bd543b5e7692a145bcd82901f79da4a902145bced291e7692a3f8516f3b48f7a167692a147556f291e7692a145bd1a3b4a479da4a8516f3b4b7291e7692a145bced2906379da4a8a2145bced23de7692a145bced2901770027692a145bced205a7692a145bced290697
  | 6, 0, 4 => 0x9da4a8516f3b4a4231e7692a145bced1d46070027692a145bca412da7692a145bd0b3b4a479da4a852025bced291e769be1480d6f3b4a470024a8516f3b4ad0298009da4a851b05bca469da4a8516f360a4181e7692a14805a75bced79da4a8516f3b475055e7692a145bcd82907579da4a851a75bced315e7692a145bd253b4a479da4a8516f3b4cd291e7692a145bced1d41f7
  | 6, 0, 5 => 0x9da4a8516f3b4a41adc009da4a8a16f3b46c69da6f92a035bced291e949da4a8516f3b4a479da4a8516f3b4a4151e7692a1480d6f53ced70027692a145bcf6291a7692a3f851a75bced70027692a1475554291a7692a145bced2900779da4a8516f3b4a40e9e8f9da4a851d55bca479da4a8517b5bced291c009da4a850ed1d43769da4a8a21469d6f3b5c009da4a850d8290376
  | 6, 0, 6 => 0x9da4a8516f3b4370a5e7692a147556f310a47002768516f53ced055a7692a147556f2902479da4a8516f40ced291c009da4a8516f4c8a469da4a852017556f3b5e7692a145bced2b40a7a2a7692a145bced291e7692a318516f320a470026b92a145bced291a7692a145bced2908f79da6f92a145bced231e7692a14755a75bced79da4a85e145bced291e7697e145bced338a47
  | 6, 0, 7 => 0x9da7592a145bced291c009da4a8519c5bced6002769296f53ced07da7692a145bd4f3b4ce7a4e7692a105bced291e7692a14755c55bca470027692a145bca4125a769be4a8516f3b48f79da4a851d55bd5b291e7692a188516f3b4a470027692a145bd433b5a7692a146556f3b47579da4a8516f5aced291e7692a358516f3b4a479da4a892145bced291e7697e4a8516f3b48f7
  | 6, 0, 8 => 0x9da4a8516f3b4c5291e7692a1d8516f3b4a479da6492a145bced291e7692a145e96f3b4a470027692a145bced2b5a7692a145bd112906679da4a882145bced291e789da4a8516f3b4a479da4a8516f3b4751a9c009da143b4a40dc1569da4a851d55bca4159e7692a146d56f3b4a479da4a8516f550ed291e7692a438516f3b4a479da6b92a145bced291e8b9da4a8516f3b48f7
  | 6, 0, 9 => 0x9da4a8516f3b4cb291e7692a288516f3b4a479da4a851c75bced291c009da6d9296f3b4a460024a8516f3b456029a7697e4a851a75bced79da5e92a145bcd8291c009da4a8516f3b497600276928ed2903707da7692a3b851d55bca479da4a852015bced291c009da4a8516f1283f69da4a8516f510ed361e7692a145bd113b4a479da4a8516f3b4a4179e7692a1469d6f3b4a47
  | 6, 0, 10 => 0x27692a145bd213b5a7692a146716f590ed79da4a8a6145bced291e7692a145bced2904f79da4a8516f3b475129e7692a147556f290667a2e7692a1469d6f3b5c009da4a8516f3b45869da4a8fe145bced291e7692a145bd683b4a47a3e7692a145a0ed291c00a064a8516f3b48f69da4a8516f360a4129e7692a1456d543b4a4700276962145bced1d5a769be4a851a75bced7
  | 6, 0, 11 => 0x9da4a851d53b4c4291c00a164a8516f360a469da4a8ba145bced291e819da4a8516f3b48f79da4a8516f53ced23de7692a1472d6f3b4a479da4a8ee14550ed291e7692a145bced23c6579da4a8516f44ced291e7692a145bced1d46c79da5792a145bced23de7692a147556f3b4a479da4a8516f3b4d0291e7692a1c8516f3b4a470027692a145bced15da7692a145bcd82906c7
  | 6, 0, 12 => 0x9da4a8516f3b4a40edc009da4a8516f3b45669fa7692a145bced291e7699a4a8516f3b48679da4a8516f3b4a4165e8b9da438516f3b4a479da4a8516f3b4e3291e969da4a8516f3b4a479da4a851d556ced291e769424a8516f3b4a470028b9da4a851d5291a7692a145bced31ca479da4a851d55bca40dde7692a145bd322907579da4a826035bced291e7692a145bd4f40ced7
  | 6, 0, 13 => 0x9da4a8516f3b4a4149e819da4a851a75bced7a3e7691a145bced291e7692a145bced3608f79da4a851a75bd4f3b5e7697e4a8516f3b4a47a167692a145bced1d5c009da4a851d55bc756a0a7692a145bced291e769be4a5bd543b4a47a167692a145bcd8291e7699a145bd5b3b4a479da4a851a73b4a4199e7692a145bd5453ced79da4a852045bced291e7692a148256f3b48f7
  | 6, 0, 14 => 0xa427692a145bced291e8f9da4a8516f398a470027692a145bc8f129a769764a8516f3b4a479da4a8516f3b4a4001e7692a288516f53ced70027692a145bced219a8b9da4a8516f3b4a470027692a145bce02918009da4a8416f3b4a469da4a852065bced291e7692a145bced3a4a479da6f92a145bced291e769624a8516f3b48f79da4a8516f3e4ed291e7692a148056f53ced7
  | 6, 0, 15 => 0x9da6f92a14584ed291e7692a145bced1d45879da4a8516f3b4a403de8b92a145bd643b4a470027692a145bced275a769964a8516f3b4a47a3e7692a145bcd8291e7692a14825a75bced79da4a896145bced291e7692a145f56f3b4a479da4a8ce145bced291e7692a1480dd55bca479da4a8518f5bced291e7692a145bced2901e79da4a8fe145bd4f3b5e7692a145bced290167
  | 6, 1, 0 => 0x9da4a8be145bced291e7692a145bcd8310a479da4a851a762d6f3b5c009da4a8516f3b49a69da5892a1469d6f3b5c009da147556f2901569da4a851a75bced361e7692a2b8516f3b4a47a367692a145bced291e7692a145bd4f44ced70027692a1466d6f3b5a8f9da4a8516f3b47570027692a145bd4f3218009da4a755ab5bca469da4a851d55bd4f3b5e7692a145bced2905c7
  | 6, 1, 1 => 0x9da4a8516f360a4159c0092a145bca41280a69da4a8516f53ced0ede7692a145bced2906579da4a8516f3b48f17de7692a145bd5b3b47579da4a851d55bca41a5e7692a145bd5b360a479da5792a145bced291c009da4a851a75bc4a69da4a89a145bced291e7692a145bd5d3b4a479da4a8516f3b4c41d5c009da4a7556f2901f69da4a8516f3b4a4005e7692a147556f338a47
  | 6, 1, 2 => 0x27692a143b4560dda7692a145bced2905579da6f92a145bd4f3b5e7692a3b8516f3b47579da4a8256f550ed291e769ba4a8516f3b4a479da4a8516f3b4bb291c009da4a851cb360a469da4a8ee145bcd8291e939da4a8516f3b48f79da5f92a145bd4f3b5e7692a145bced354a479da4a8516f3b4a4045e7692a145bced1d4567a067692a145bced291e7692a145bd4f3b4a47
  | 6, 1, 3 => 0x9da4a8ce145bd4f3b5c009da4a8516f510ed69da4a8519f5bced23de7692a145bced2901b79da4a8516f3b48f1c5e7697e4a8516f338a479da4a8516f360a4199e7692a145bced398a47a5e7692a145bced291e7692a148256f3b4a479da4a8516f404ed291e769664a8516f3b4a47a2e7692a145bd4f3b5c009da4a851b95bca460027692a145bced0fda7692a146cd6f3b4a47
  | 6, 1, 4 => 0x9da4a851a75bced099e769c64a8516f3b4a470027692a145bca4129a7692a145bd593b4a470027692a145bd4f181a7692a318516f3b48f7a4e7692a1469d6f3b5e7692a145bced2900679da4a8518b5bced291e769624a8516f3b4a479da4a851d55bca423de769564a8516f3b4a479ea7692a145bced291e769524a8516f3b4a479da4a8516f3b4d8291e7692a145bced1d4667
  | 6, 1, 5 => 0xa067692a145bd4f3b5c009da4a8516f494ed69da4a8516f3b4a4135e7692a14755a75bca479da4a8516f3b4a4139e7692a145bd1a3b4c879da6092a145bced291e7692a14755b55bca470027692a145bd1a3b5a7692a147556f550a470027692a145bced2dda7692a145bced1d43779da4a8516f3b4a40a5e7692a145bcd82903779da5392a145bced291c0092a145bced23c0a6
  | 6, 1, 6 => 0x9e67692a145bced291e7692a3f851d55bca479da4a8516f3b4a417dc009da4a8516f3b48c60024a851a75bced029a7692a28851d55bca470027692a145bd0b3b5a7692a3f8516f3b4717002938fe145bced291a859da4a8516f3b49779da6692a145bced23de7692a145bced23c0a79ee7692a145bced291e7692a31851a75bced70027692a145bcd81d5a7692a14805d55bca47
  | 6, 1, 7 => 0x9da4a8516f4c967692a145bd1c3b4a479da4a8516f3b4c823de7692a145bced304a479da4a8516f53ced361e7692a145bd44360a479da4a852035bced1d5c009da4a8516f3b48f69da4a851a7550ed291e939da4a8516f3b4a47a4e768fe145bced291c009da4a8516f3b45469da4a852035bcd8291e7692a148256f53ced70027692a145ed6f3b5a849da4a8516f3b4a47
  | 6, 1, 8 => 0x9da4a8516f360ce291e7692a145bced2907179da4a8516f3b4a412de7692a145bced2906f70027692a145bd4f129a7692a3a8516f3b4a479da4a851b05bced291c009da145bced1d4156a027692a145bced291e7692a145bced290267a1e7692a145bced291c009da145bcd82901569da6692a1469d6f3b5e7692a145bced318a479da4a851a75bced029e769624a8516f53ced7
  | 6, 1, 9 => 0x9da5f92a147556f291c009da4a850a41283760027692a1469d6f3b5a7692a318516f3b4a479da4a8516f3b4a4191e7692a145bced2dc1579da6092a145bd4f3b5e7692a145bcf63b4a479da4a851d5550ed291c009da4a851d55bc566002769296f3b47507da7692a145bced3387579da4a8516f3b4a4049e7692a1467d6f3b4a47002769296f360a407da7692a145bced2905d7
  | 6, 1, 10 => 0x9da4a8516f3b4a416dc009da4a851c55bca46a2e7692a147556f291e769aa4a8516f3b4a479da4a8516f3b4a40e5e7693e4a8516f3b4a479da4a8e2145bced291c0092a145bced2900a69da6f92a147556f291e7692a145bcd8334a479da4a8516f4c8ed291c009da4a8516f290246002769be035bced291a7692a145bd643b48f70027692a148056f3b5a7692a1469d6f3b4c87
  | 6, 1, 11 => 0x9da4a8516f54ced291e7692a145bced2901a7a4e7692a145bd4f3b5e8d9da4a851d55bca479da4a851a75bd643b5e7692a145bced23c1f79da6692a145bced291e7692a145bced2902079da4a8516f3b4a4029c009da438516f3b4a46002765bced2901f055a7692a145bced2900479da6792a1469d6f3b5e7692a2d8516f3b4a470027692a315bcc8291a7692a145bced290497
  | 6, 1, 12 => 0x27692a145bced0eda7699a4a8515b3b4a470027692a143b48f0dda7692a248516f3b47579da4a5bd543b4c8291e7692a145bced23c6079da4a8516f568ed291c009da4a8516f4c8756a1e7692a145bd4f3b5e7692a146156f550ed79da4a8516f3b48f1d5e8b9da4a8516f38ca479da4a8516f3b48f055e7692a145bcd82908f79da4a8516f3b44a0fdc000027692a1472ca45
  | 6, 1, 13 => 0x9da4a8fa145bced291e7692a145bd543b47579da4a851a75bced07de7692a468516f3b4a47a067692a147556f291e769364a8516f3b4a479da4a8516f3b4a4281e7692a145bced2902179da4a851d55bd4f291e7696e4a8516f3b4a479da4a8516f3b4c8291e7692a145bd54360a470027692a1469ced199a8f9da4a8516f3b49d79da4a8516f3b4a411dc009da4a8516f3b4a46
  | 6, 1, 14 => 0x9da4a851a75bced181c0092a145bd4f3b40a60027692a14584ed291a7692a1482d6f3b4a479da4a8de145bced291e7692a145bced30ca479da4a8516f3b475179e8592a145bced360a479da4a851a75bced1d5e7692a3c851a75bced70027692a145bca40b9a7692a145bced2901079da4a851a75bced055e7692a1469d6f360a479da4a8516f3b4a4015e7692a318516f53ced7
  | 6, 1, 15 => 0xa3e4a852095bced291e7692a308516f3b4a479da4a8516f590ed291e7692a3f8516f3b47570027692a3b550ed291a769ce4a8516f3b4a470027692a1463d6f3b5a7692a288516f3b47579da4a8fe145bcd8291c009da4a851a73b43769da6792a145bced291e7692a14825d55bca479da4a8516f514ed23de7692a288516f360a47a2e7692a14754ed291e7692a148356f3b4a47
  | 6, 2, 0 => 0x9da6f92a145bcd5291e7692a145bced380a479da4a851855bced291e7692a146ad6f3b4a479da4a851cb5bcd8291e7697e4a8516f53ca479da4a8516f3b4a4061e7698e4a8516f3b4a479da4a8aa145bced291e7699a4a8516f53ced79da4a8516f53ced029e7692a145bced330a479da4a851d55bced1d5e769624a851d55bca470024a850ed29037029a7692a147556f360a47
  | 6, 2, 1 => 0x9da4a851b95bd5b291e7697e4a8516f360a479da4a8516f3b4a41d5e7692a3c8516f3b4a479da4a8516f53ced321e76929d56ad6f3b4a479da4a8516f3b4a4039e7692a145bced2901570027692a145bd4f3b58009da4a8516f3605669da4a8516f3b48f1b1e7692a145bcff3b4a479da4a8516f3b4a407de7692a145bced23c4a79da4a8516456ced291e7692a145bcd831ca47
  | 6, 2, 2 => 0x9da4a851a75bced1b1e8b9da4a8356f3b4a47a2e7692a145bced1d5e7692a1469d6f3b44a70027692a145bd013b5a7692a145bcce320a47a2e7692a145bcd8291e769be4a8516f3b47579da4a8516f3b4a41c1c009da4a850ed2903769da4a886145bced291e769be4a8516f360a470027692a145bced155a7692a146c16f550a479da5f92a145bced1d5e7692a145bced290607
  | 6, 2, 3 => 0x2769296f3b45607da7692a145bd453b4a479da4a87a145bced291e7692a288516f3b46c79da4a851cb3b4d8291e7692a145bd523b4a479da4a851955bced291c009da145bced1581560027692a1462d6f3b5a859da4a8516f3b48f79da4a851a75f96f3b5c009da4a851d55bc8f69da4a8516f5914f3b5e939da4a851d55bca47a267692a145bced291c009da4a850a40dc2e6
  | 6, 2, 4 => 0x27692a14755a75bda7692a31851d55bca479da5f92a145bced205e8f9da4a8516f3b48f70027697e145bcce291a7692a145bd4f3b41f79da4a8516f42ced311e769724a8516f3b4a479da4a8516f3b4a402de7692a145bced2900279da4a8516f3b4a4205c009da4a8516f3b42969da4a8516f3b4a41a9e8e9da4a8516f3b4a47a4e7692a145aced291e7692a146e56f3b4a47
  | 6, 2, 5 => 0x9da4a8516f3b4a4129e7692a145bd4f3b46070024a851d55bca4029a819da4a8516f3b47579da4a8516f53ced1d5e7697a4a8516f3b4a479da4a8516f3b4a4051c009da4a852017556f6a067692a145bcd8291e8c9da4a851a75bced79da4a8516f53ced055e7692a145bced300a479da4a8516f53cd8291e7692a145bced2901c7a167692a1469d6f3b5e7692a145bced23c577
  | 6, 2, 6 => 0x9da4a8516f3b4a414de8f9da4a851a75bced70027692a145e96f291a7692a148256f3b47579da4a8517e5bced291e7692a148296f3b4a479da4a852095bcd8291e7692a145bd5b3b48f79f67692a145bced291e7692a145bced2906c79da6d92a145bced291c009da4a8514f3b43769da4a8516f3b4c423de939da4a8516f3a4a47a467692a145bced291e769aa4a851d55bca47
  | 6, 2, 7 => 0x9da5192a145bced291e7692a3b8516f3b48f79da5892a145bced1d5c009da4a8516f3b42669da4a8516f3b4a4131e7692a145bced3607579da5892a145bcd8291e769b64a8fd6f3b4a47a4e7692a145bced281e7699a4a851d55bca479da4a8516f3b48f159c009da4a8516f510d860027692a145bd11291a7692a147556f2900a79da4a8a16f3b4a41b1c009da4a851a7550ed6
  | 6, 2, 8 => 0x9da4a8516f3b4ad291e7692a147556f320a47a327692a145bced291e7692a145bced23c667a167692a145bced291c009da4a851d55bca469da4a851a75bd5b3b5e7692a146716f3b4a470027692a145bc751298009da4a8519f5bced69da4a8516f3b4a4021c009da4a8516f3b47169be6b92a145bced291e7692a1469d6f3b4c479da4a8516f50ced291c009da4a851c75bca46
  | 6, 2, 9 => 0x9da588516f3b4a41d5c009da4a851d556ca469da4a851c75bd64291e7692a145bced2900970027692a145aced291a7692a3b851a75bced79da4a8516f3b4a4075c009da4a850ed0dc2969da4a8516f3b4a425dc009da4a851d5310a460027692a145bd323b58009da4a851cb5bca469da4a8fa147556f291e7692a145bced2903479da4a851a75bced159e7692a145bced2900d7
  | 6, 2, 10 => 0x9da4a851a75bced199e7692a145bced2905779da4a8516f484ed291e8f9da4a8516f3b4a47002768516f2904a055a7692a145bd4f3b46c79da4a89e145bced23de7692a148416f3b4a479da4a8516f360a417de7692a145bced23c3779da4a8516f3b4a4161e7692a145bced2900379da4a906145bced291e8192a145bced2908f70027692a145bce3291a7692a145bd4f3b44a7
  | 6, 2, 11 => 0x9da4a8516f56ced291e768fe145bd5b3b4a479da4a8516f584ed291e7692a146f16f3b4a479da4a851a766d6f3b5c009da4a8516f3a4a469da4a851d56ad6f291e7692a145bced310a47a4e7692a145bced1d5e7692a145bced2902470027692a145bcd823d8009da145bced2dc156002769296f2904a07da939da4a8516f360a479da4a8516f3b4a4065e7692a147556f590a47
  | 6, 2, 12 => 0x9da4a85164550ed291e7692a145bced1d47179da4a851d55bca407de7692a3b5bd543b4a479da4a8516f3b4a4159e7692a315bced320a479da4a8516f494ed339e7692a145bced308a479da4a851a75bced0dde7692a145bcd82904b70027692a145a0ed291a809da4a8516f3b47579da4a851c55bced291e7692a145bd4f50ced79da4e92a145bced291e7695a4a8516f3b4a47
  | 6, 2, 13 => 0x9da4a8516f3b4be291e7692a147556f2906079da4a8c6145bced1d5e7698a4a8516f3b4a479da4a8516f3b475191c009da4a851cb3b4a469da4a8ee145bced291c009da4a851a75bcd869da4a8c6145bcd8291e7692a147556f2907579da4a852035bced23de7692a145bd663b4a479da4a851d55bca4055e859da4a8516f53ced70027692a145bced2818009da4a851d55bd4f6
  | 6, 2, 14 => 0x9da4a8516f3b4ce23de7692a145bced2904879da4a8516f3b4a4199e929da4a8516f3b4a470024a8516f3b475029a7692a145c96f3b4a479da4a851755bced291e7692a145bced2908670027692a14754a40dda7692a145bced2905a79da4a8516f4c8ed1d5c0092a145bcd82900a69da4a8518f5bd5b3b5e7692a145bced344a47002768516f3b48f055a7692a145e16f3b4a47
  | 6, 2, 15 => 0x9da4a87e145bced291e7699a4a8516f360a479da4a8516f360a4029e7692a1466d6f3b4a470027692a145bcd5291a7692a145bcfc3b4a479da4a8516f53cc8291e7692a1480da75bced7a3e769be4a5bced291c009da668515b3b4a469da4a8516f3b4a4275e7692a145bd4f484ed7a3e7692a145bd4f3b5e4a8fe148256f3b4a479da4a8516f3b4a4111c009da4a5bced23c1f6
  | 6, 3, 0 => 0x9da4a8516f56d4f3b5e7692a145bced2900c79da4a89e145bced291e7692a145bced2903779da4a8d2145bced291c009da4a851855bced69da4a8516f53ced311c009da1469d6f3b41569da4a851875bced291e7692a145bced2909a79da6692a145bced1d5e7692a145bced1d40a70027691a145bced291a7692a145bced2902e70027697e4a8516f53da959da4a8516f3b4a47
  | 6, 3, 1 => 0x28b9da4a8516f3b49a79da4a8516f53ced159c009da4a8516f360a460028b92a14590ed291a7692a145bca40dc2e700276929a75bced07da7692a1469d6f3b4ce7002145bced290150298009da4a8516f398a46
  | 7, 0, 0 => 0x9da4a8516f53ced291e8b9da4a8516f3b4a479da6f92a145bced291e7697e4a8516f3b4a470027692a145bced159a7692a147556f3b4a479da4a8fe145bced291e7692a288516f3b4a479da4a851a75bced291e7692a145bd543b4a479da4a8516f3b4a423dc009da4a5bced2901f69da4a8516f3b4ce291c009da145bced2901569da4a852035bced291c009da4a8516f3b4756
  | 7, 0, 1 => 0x9da4a8516f3b4a407de7692a145bd643b4a479da4a8516f3b4c8291c009da4a8516f3b4a469da6692a145bced291e7692a145bced2900a70024a8516f3b4a40298009da4a851a75bced69da4a8c6145bced291c009da4a8516f3b48f6a4e7692a145bced291c009da4a8516f2904a69da5892a145bced291e7692a145bced360a479da4a852095bced291e819da4a8516f3b4a47
  | 7, 0, 2 => 0x9da4a8516f3b4a40dde7692a145bced2906679da4a8ee145bced291e7692a145bced2905679da4a8516f56ced291e7692a145bced310a47a3e7692a145bced291e859da4a8516f3b4a470027692a147556f291a7692a145bced2906c79da4a8516f3b4a4129c009da4a850ed2903769da4a8516f3b4a4181e7692a145bced2907579da4a8516f3b4a4055c009da4a8516f53ced6
  | 7, 0, 3 => 0x9da4a8516f360a46
  | 8, 0, 0 => 0x9da4a8516f3b4a46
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
  | 0, 0 => 0x1fe3fc000000f1e1bc3000000cd9973200000032668cd0000000e1e43c000000fe01c0300000001ffc0000000000003ff
  | 0, 1 => 0x39999000033200666600000cd03e1e1000003c03e01f0000003001fff0000000000000fffffff000000ffffc00000000fe003ff
  | 0, 2 => 0x1c001f0001c0003fffffffffff03ffff00003ff03ffff000000003e000fe003ff03e00000003ff001fe000003fc001e1e00003c3
  | 0, 3 => 0x1c1fff01ffc001c1fff00000001c000001ffc00001fe001fe000001e1e01e180000199901994001c066600668001c01e1001e400
  | 0, 4 => 0xcc01400fc60063200801ffe001fe01c03ffe0010e00400038001cc014020380010c004001fffff01fffff1c1ffffffffff
  | 0, 5 => 0x1ef1e1bc300001ef00180300001e0000000039999cd99402039999cc01732038019cd99732038019cc014020380190000000
  | 0, 6 => 0xffe01ffe01c03ffe01f0000000fc0000fe01c00e3e000fe0000303801ffc01c0300001efc01c03001e1ef1e1803001e1ef001bc3
  | 0, 7 => 0x381810c1843003818100000000000000c18400ffe1e1020603cfc6060020600cffffffffffc03fffffffe01fffffe01ffffffff
  | 0, 8 => 0xe3e0000e0003c0381e10c1e43c0001e001fe3fc0001e0001e03c038199cc194320399990d994300399990c18732038181cd99732
  | 0, 9 => 0x60630608c1ffe1fffe1fc3fffffff0fffc3cffffff0e1e7ffffe1e1fffffffffe1e10e1e43cffe1e10000000fc00000e1e400
  | 0, 10 => 0xfc6666ffffffffc666632668cdfc66660000000fc00003266800e0600032000cd00066000660cc00061ef0618c3001e1e3060bc3
  | 0, 11 => 0x18180000000000000c181000000000c0003020018000180300ffe7e73e7ecfdffe67ffe67ccffc7fff33ffccdffffff3266bff
  | 0, 12 => 0x399810d98730001980019833000198000000000000000198000000000000033000181ef181b03039819cd81702001818c181302
  | 0, 13 => 0x39818cd81332038181cc18732038019cc01732038000cc003320380000000000000000cc00000001998c1993320019980198330
  | 0, 14 => 0xffffc00000000cd99732000000cd99400000000cc000000000000198000000000c1810000000000000000039980cd98332
  | 0, 15 => 0x1818c1813020018180000000000000cd99702001800cd99700038181cd99430038019cd99402001999cd99400000000fffffff
  | 1, 0 => 0x1998cd99730001980cd99730001980cd9940000198001983300019800000000000000cd99730001818cd99702001818cd99400
  | 1, 1 => 0x399990000000039980cd99732039818cd99732038000cd99732038000cd99400038000cc003320380000000000001998cd99732
  | 1, 2 => 0x39999c181302039999c181000039999c00030203999901803000399990c18430039999cc0140203999901994000399990000332
  | 1, 3 => 0x39999cd98332039999cd81332039999cc00332039999cc00000039999c199332039999019833003999901980000399990000330
  | 1, 4 => 0x39999ff99f33039999cdfff32039999cd997ff039999cd99732039999cd99732039999cd99730039999cd99702039999cd99400
  | 1, 5 => 0x3f99fcd99733039fffcd99732039999fffffff039999fffff32039999ff997ff039999cdff7fe039999fdf9ff3039999cf9f73e
  | 1, 6 => 0x3ffffcd997ff03ffffcd9973203ffff00003ff03ffff000000003f999cd997ff039ff9cd997fe039f9fcd997f303f9f9cd9973e
  | 1, 7 => 0x399f9cd9f73efff99fff99f3303999ffd99f3300001efd99c031f9fffcdfff32039ff9cdff732039f9fcdf9f3203fffffffffff
  | 1, 8 => 0xf000000001e18c1e13c2001e0001e03c0001e00000000000000001e000000000000003c0fff9f9cf9f73e
  | 1, 9 => 0x1ef1e1803000000f1e18000000000000000001e00f1e03c3001818f1813c3000606f060bc300001ef001bc3000000f0003c3
  | 1, 10 => 0x1e00f1e1bc3001818f1e1bc3000000f1e1bc3000000f1e1800000000f0003c30000000000000001e00f1e1bc0001818f1e1b02
  | 1, 11 => 0x1e1ec181000001e1ec000302001e1e0180300001e1e30608c1001e1ef001803001e1e01e1800001e1e00003c3001e1e0000000
  | 1, 12 => 0x1e1ef1813c3001e1ef0003c3001e1ef000000001e1ec1e13c2001e1e01e03c0001e1e01e0000001e1e00003c0001e1ec181302
  | 1, 13 => 0x1e1ef1fffc3001e1ef1e1bff001e1ef1e1bc3001e1ef1e1bc3001e1ef1e1bc0001e1ef1e1b02001e1ef1e1800001e1ef1e03c3
  | 1, 14 => 0x1ffff1e1bc3001e1efffffff001e1efffffc3001e1effe1bff001e1ef1ffbff001e1efdf9ff3001e1ef3e7bcf001e1effe1fc3
  | 1, 15 => 0xfffe1fffe1fc3039e1ffde1fc3001e1efde1fc31c1ffff1fffc3001ffef1ffbc3001f9ff1f9fc303fffff1e1bff001ffef1e1bff
  | 2, 0 => 0x1e00cdf97c0039999cdf9732000000cdf9400039999cd997f2001f8001f83f0001e0001f83c0fc7e7ef3e7bcf001e7ef1e7bcf
  | 2, 1 => 0x1f9e0198330001f9e0000000001e1ef1f9bc3001e1ef1e1bf3039f99cdf97f2039f9901e03c0039f99cd99732039f990000000
  | 2, 2 => 0x399990000000000000fd997c3039999fd99732000000fd99400038000fc003f3000000fc003c3001f9ef1f9bf3001f9ef1e1bc3
  | 2, 3 => 0xcd994000000000000000039f99fdf97f3039e1efde1bf3001e1efde1bc3039999fd997f3039999f0003c3039999cd99732
  | 2, 4 => 0x1e1e0000000000000fdf9fc3039999fdf9f32039999f1e1800039999cd997320399990000000000000fdf9c00000000f1e1800
  | 2, 5 => 0x1e1efd997c3001e1efc003c3001e1ef1f9bc3001e1ecdf97c0001e1e01f83c0001e1ef1e1bc3001e1ecd99702001e1ecd99400
  | 2, 6 => 0x1f80fdf9ff0001f9ffdf9fc3001e1efffffff001e1efffffc3001e1efdf9ff3001e1efdf9fc3001e1efdf9c00001e1efde1bc3
  | 2, 7 => 0x1f9efdf9ff3001f9efdf9fc3001f9ef1f9bf3001f9ef1e1bc3001f9ecd99730001f9e0000000001e1efdf9ff3039f99fdf9ff2
  | 2, 8 => 0x39f9fcdf97f2039f9f01f83f0039f9ff1e1bc3039f9fcd99732039f9f0000000039e1efdf9ff3039999fdf9ff3038000fdf9ff3
  | 2, 9 => 0x39f9ffdf9ff3039f9ffdf9fc3039f9ffdf9f32039f9ffdf9c00039f9ffde1bf3039f9ffd997f3039f9ffc003f3039f9ff1f9bf3
  | 2, 10 => 0x66000663fc0001e0001e3fc03e00000003ff00000000003fc0000000000000000000000000003fffffdf9fff039f9ffffffff
  | 2, 11 => 0x3fc001e0001fe3c000198001fe3300001e001fe03c00000001fe0000000000000000001e0001e03fc00198001983fc
  | 2, 12 => 0x1fe00000000001fe001e03c0001fe00198330001fe00000000001e0001fe3fc00198001fe3fc00000001fe3fc00000001fe000
  | 2, 13 => 0x1fe001fe3fc001fe001fe3fc001fe001fe3c0001fe001fe330001fe001fe000001fe001e03fc001fe001983fc001fe000003fc
  | 2, 14 => 0x1ffe01ffbfc001ff901ff7fc03ffff01fe3ff001ffe01fe3ff001fff01fe3fc001fe0fffffff001fe001ffffc001fe001fe3ff
  | 2, 15 => 0xcd99400038000cc003fe001ff8c1ff3fe001ff801fe3fcfc7fe633febfdffffe10ffe7fc039fe10dfe7fc1c1fff01ffffc
  | 3, 0 => 0x39fe0cdfe3fe039f99cdf97fe039999cd997fe03999900003fc039999cd997320399990000000000000cd997fc039999cd99732
  | 3, 1 => 0x39999cdff73203999901fe000039999cd997320399990000000000000cdff40000000001fe000000000cd994000000000000000
  | 3, 2 => 0x1ff8cdff7fe001ff801fe3fc001fe0cdff7fc001fe001fe3fc001fe0cd99400001fe00000000039f99cdff7f2001e18cdff7c2
  | 3, 3 => 0x39ff901fe3fc039ff9cdf97f2039ff9c1e13c2039ff9cd99732039ff90000000039fe0cdff7fe039999cdff7fe038000cdff7fe
  | 3, 4 => 0x39ff9cdff7fe039ff9cdff7fc039ff9cdff732039ff9cdff400039ff9cdfe3fe039ff9cd997fe039ff9cc003fe039ff9c1ff3fe
  | 3, 5 => 0x1e1e00003fc001e1ef1e1bc3001e1e0000000001e1ef1e1bc3000000f0003ff00000000003fc03ffffcdff7ff039ff9fffffff
  | 3, 6 => 0x1e1ef1e1bc3001e1e0000000000000f1ff80000000001fe000001fe0f1fe3ff001fe001fe3fc001f9ef1f9bff001e1ef1e1bff
  | 3, 7 => 0xf0003ff00000001fe3fc00000000003fc001fe0f1ffbfc001fe001fe3fc001f9ef1ffbf3001e1ef1ffbc3001e1e01fe000
  | 3, 8 => 0x1ffef1e1bc3001ffec199332001ffe0000000001fe0f1ffbff001fe001fe3fc001e1ef1ffbff001e1e01fe3fc000000f1ffbff
  | 3, 9 => 0x1ffef0003ff001ffec1ff3fe001ffe01ffbfc001ffe01fe3ff001ffe01fe3fc001ffe01fe000001ffe00003fc001ffef1f9bf3
  | 3, 10 => 0x3fc001ffefffffff001ffef1ffbff001ffef1ffbfc001ffef1ffbc3001ffef1ff800001ffef1fe3ff001ffef1e1bff
  | 3, 11 => 0x1e1efdf9fff001e1efdf9fc3039999fd997ff039999cd997fe038000fc003ff038000cc003fe03800000003fc000000fc003ff
  | 3, 12 => 0x39999fdfff32039999cdff732000000fdffc00000000f1ff800000000cdff40000000001fe000039ff9fdff7ff039f9ffdf9fff
  | 3, 13 => 0x1fe001fe3fc039f9ffdffff3001e1efdfffc3001e1ef1ffbc3001e1ecdff400001e1efdf9fc3001e1ef1e1bc3001e1e0000000
  | 3, 14 => 0x1ffecdff7fc001ffe01fe3fc001ffefdf9fc3001ffef1e1bc3001ffecd99400001ffe0000000039ff9fdffffe001fe0fdffffc
  | 3, 15 => 0x39fffcdff7fe039fff01fe3fc039ffffdf9ff3039ffff1e1bc3039fffcd99732039fff0000000001ffefdfffff001ffef1ffbff
  | 4, 0 => 0xe00000fe003fce00000fe003fce00000fe003c3e38000fe00332e00000fe00000e000000000000039ffffdfffff039ffff1ffbff
  | 4, 1 => 0xe3e000f0003ffe3e000cc003fee3e00000003fce3e0000000000e3e000f0003c3e3e000cc00332e3e0000000000e00000fe003ff
  | 4, 2 => 0xe3e000fffffffe3e000fe01fffe3e000fe003ffe3e000fe003ffe3e000fe003fce3e000fe003c3e3e000fe00332e3e000fe00000
  | 4, 3 => 0xe3f818ff813ffffe666fe66bffffe1e1fe1e7ffffe01ffe01fffffe000fe01fffffe001fe01fffffe001fe007ffe3fffffe003ff
  | 4, 4 => 0xe3f999fe003ffe3f999cd99732e3f9990000000e3e000ff997ffe3e000fe003ffe39999ff99732e00000ff99400e3f980ff983ff
  | 4, 5 => 0xe3fe1ef1e1bc3e3fe1e0000000e3e000ffe1bffe3e000fe003ffe01e1effe1bc3e00000ffe1800e3fe00ffe03ffe3f999ff997ff
  | 4, 6 => 0xe3e000fffe3ffe3e000fe003ffe01fe0fffe3fce00000fffe000e3ff9ffff9fffe3fe1efff9fffe3fe1effe1bffe3fe1efe003ff
  | 4, 7 => 0xfc00000000000e3fffeffffbffe3fffefffe3ffe3fff9ffff7ffe3ffe0fffe3ffe3ffe0fe003ffe3ffe001fe3fce3ffe00000000
  | 4, 8 => 0xfc0000ff99400fc0000fe00000fc0000f1ff800fc0000cdff400fc000001fe000fc00000000000fc0000f1e1800fc0000cd99400
  | 4, 9 => 0xffe01fffffc03fc1fffffffc00fc0000ffffffffc0000ffffc03fc0000ffffc00fc0000ffffc00fc0000fffe000fc0000ffe1800
  | 4, 10 => 0xff9999ffffc00ff9999cd99732ff99990000000ff8000fffff32fc1980fffff30fc1818fffff02fc6666ffffccdffe1e1ffffc3c
  | 4, 11 => 0xfc1e1efffffc3fc1e1effffc00fc1e1ef1e1bc3fc1e1e0000000fc0000fffffc3fc0000ffffc00fc1e00fffffc0ff9999fffff32
  | 4, 12 => 0xff9ff9ffffffefc1fe0ffffffcfc1fe0ffffc00fc1fe001fe3fcfc1fe00000000fc0000ffffffcfc0000ffffc00ff9f9fffffff3
  | 4, 13 => 0xffe000fffffffffe000ffffc00ffe000fe003ffffe000fe00000ffe0000000000fc1ffeffffffffc1ffeffffffcfc1ffe0000000
  | 4, 14 => 0xffffff0000000ffffff0000000ffffe0fffffffffffe00000000fffe1effffffffffe1e0000000fff999ffffffffff9990000000
  | 4, 15 => 0xffffffcc00332ffffff0198330ffffffc181302ffffff32668cdffffff0e1e43cfffffffe01c03ffffff01ffc00ffffff00003ff
  | 5, 0 => 0xfffffffdf9ff3fffffffdf9fc3fffffff1e1bc3fffffff1e1800fffffff0003c3ffffff01e03c0ffffffcd99732ffffffcd99400
  | 5, 1 => 0xfffffffe003fffffffffe00000fffffff1ffbffffffffcdff7feffffff01fe3fcffffff01fe000ffffff00003fcffffff0000000
  | 5, 2 => 0xfffffffffffffffffffffffffcfffffffffffc3fffffffffff32ffffffffffc00fffffffffe3ffffffffffe1bffffffffff997ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x56aa15400000050a014000000044881100000001222044000000060a014000000000000000000000000000000000000000
  | 0, 1 => 0x18888000022200622200000890140a0000002800a00a0000003000000000000000000056aa15400000056aa15400000056aa154
  | 0, 2 => 0xc00150001c0001eaaa56aa3ff01eaaa00002ab01eaaa00002ab01eaaa56aa3ff01eaaa00002ab014aa000002a800aa0a0000283
  | 0, 3 => 0x1c15550155c001c15550155c001c15550155c0010154001540000814140141800041111011140018044400448001401410014400
  | 0, 4 => 0x2600118801400482006200080126000108004002600010800400260001080040026000108004001dffff0155eab1c155557ffd54
  | 0, 5 => 0x48a01ef0a194348a01ea00180348a01ea00180326911989114022788998801622268019cc8951226801988014022680198801402
  | 0, 6 => 0x6ea01fa801c036ea01fa801c036e0015a801c0062a00aa8000036ea01fa801c036ea01fa801c0348b41ea14180348aa1ea001a83
  | 0, 7 => 0x2701810c1843027018108104202601010c184109140e0020602c904060020600c7eb55fa955c036feabfa801eab6ea01ffeabd57
  | 0, 8 => 0xa340a00e0a03cb741e10e1e43c9141e056be17c9141e0061e03c2781998c194322711910d194302789890c186322701814c98530
  | 0, 9 => 0x48260630608c1ffe1ffae1fc3fbf55f50f5fc3cb7ebeb0e1e6bfb741e15ebe57cb741e10e1e43cb741e10814428b601410e1e414
  | 0, 10 => 0xd8666676ee9ddd8666632668cdd866662044889d804443266844c0622232220cd90466012660cc48a61eb0618c348ae0e3060ac3
  | 0, 11 => 0x98188101202001010c181100008808c0803020018004180300ff67e73e7ecfdfee67fba67ccfdc77773377ccdd9eeee3266aef
  | 0, 12 => 0x2719814d98730011980459833001198001102200011004598110010880448833048b81ee181b03269819c981702009818c181302
  | 0, 13 => 0x239898cd89332278989cc98732278899cc89732238888cc883322388888800222220000cc88110019998c599332019998c599332
  | 0, 14 => 0x261111dfbb554261111cd99510261111cd99510261111cd99510261111cd99510261111c9915002611118911400239988cd98332
  | 0, 15 => 0x269919c9917022699198911602269919cd99712261911cd99710271191cd99530269119cd99512261111cd99510261111dfbb554
  | 1, 0 => 0x279999cd99732271991cd99730271991cd99730271991cd997302719918911620271991cd99730269919cd99712269919cd99712
  | 1, 1 => 0x2799998911622279999cd99732279999cd99732279999cd99732279999cd99732279999cd997322799998911622279999cd99732
  | 1, 2 => 0x279999c991722279999c991722279999c991722279999c9917222799998d19632279999891162227999989116222799998911622
  | 1, 3 => 0x279999cd99732279999cd99732279999cd99732279999cd99732279999cd99732279999cd99732279999cd99732279999cd99732
  | 1, 4 => 0x279999cd99732279999cd99732279999cd99732279999cd99732279999cd99732279999cd99732279999cd99732279999cd99732
  | 1, 5 => 0x27b99bcd99733279999cd99732279999dfbb776279999dfbb776279999dfbb776279999dfbb776279999ddb9772279999cf9b736
  | 1, 6 => 0x27fbbbcd997bb27fbbbcd997bb27fbbb89116ab27fbbb89116ab27fbbbcd997bb27dbb9cd997ba27bb9bcd997b327d9b9cd9973a
  | 1, 7 => 0xb7d9f9cf9f73e6fb99fed99f336fb99fed99f336eb11fed99d133f9dddcdddf32379dd9cddd7322f9d9dcdd9f3227fbbbdfbb7ff
  | 1, 8 => 0x40aa0aa000283400000f0a0140009e18d1e13c2001e0051e03c0001e00014028000140051e0140000a0050a03c0b7d9f9cf9f73e
  | 1, 9 => 0x48b41ef1e1943481414f1e1940481414a14180040be0af1e03c340ba1af1a13c348ae0ef0e0bc348aa1ef0a1bc340aa0af0a03c3
  | 1, 10 => 0x48be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ea141a83481e14f1e1bc0489c1cf1e1b42
  | 1, 11 => 0x48be1ee1c1b8348be1ee1c1b8348be1ee1c1b8348be1eb161ac348be1ea141a8348be1ea141a8348be1ea141a8348be1ea141a83
  | 1, 12 => 0x48be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ee1c1b83
  | 1, 13 => 0x48be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc348be1ef1e1bc3
  | 1, 14 => 0x48be1ef1e1bc348be1ef7ebbd748be1ef7ebbd748be1ef7ebbd748be1ef7ebbd748be1ef5e9bd348be1ef3e3bc748be1ef1e1bc3
  | 1, 15 => 0x6ebe1ff9e1fc36ebe1ff9e1fc36ebe1ff9e1fc35cbf5ff1f5fc358bf5ef1f5bc34cbf1ff1f1fc349febef1e1beb49febef1e1beb
  | 2, 0 => 0x261f11ddf97d0279d99ddf9772261511ddf9550279b99ddb97f2011f8055f83f0001f0055f83d0d8fe7ef3e7bcfd8fe7ef3e7bcf
  | 2, 1 => 0x49bf9ee5d9bb349bf9ea151aa348bf1ef5f9bd349be9ef5e9bf3279f99ddf97f2279f99d9f17e2279f99cdd97b2279f9989516a2
  | 2, 2 => 0x67bb9ba9116a366bb1bfdb97d3679999fdb9772661111fdb955063aa8afca83f362aa0afca83d349bf9ef5f9bf349bf9ef1f1be3
  | 2, 3 => 0x6e1515edd9d106e1515a951c0067bf9bfdf97f36bbe9efde9bf36abe1efde9bd367bb9bfdb97f367bb9bf9b17e367bb9bed997b3
  | 2, 4 => 0x6ebf1fa951e836ebf1ffdf9fd36f9d9dfdf9f726f9d9df9f1f626f9d9dedd9f326f9d9da951e226e1515fdf9d506e1515f9f1d40
  | 2, 5 => 0x6ebf1ffdf9fd36ebf1ffdf9fd36ebf1ffdf9fd36ebf1ffdf9fd36ebf1ffdf9fd36ebf1ff9f1fc36ebf1fedd9f936ebf1fedd9f93
  | 2, 6 => 0x6f1f95fdf9ff06ebf1ffdf9fd36ebf1ffffbfd76ebf1ffffbfd76ebf1ffdf9fd36ebf1ffdf9fd36ebf1ffdf9fd36ebf1ffdf9fd3
  | 2, 7 => 0x6fbf9ffdf9ff36fbf9ffdf9ff36fbf9ffdf9ff36fbf9ff9f1fe36fbf9fedd9fb36fbf9fa951ea36fbf9ffdf9ff36f9f9dfdf9ff2
  | 2, 8 => 0x6fbf9ffdf9ff36fbf9ffdf9ff36fbf9ff9f1fe36fbf9fedd9fb36fbf9fa951ea36fbf9ffdf9ff36fbf9ffdf9ff36fbf9ffdf9ff3
  | 2, 9 => 0x6fbf9ffdf9ff36fbf9ffdf9ff36fbf9ffdf9ff36fbf9ffdf9ff36fbf9ffdf9ff36fbf9ffdf9ff36fbf9ffdf9ff36fbf9ffdf9ff3
  | 2, 10 => 0x914ee056ee3fc914be056be3fc81eaaa56aa3ff814aa056aa3fc814aa000002a880000056aa1546fffbffdf9ffb6fbf9ffffbff7
  | 2, 11 => 0x915fe057fe3fc901f4057fe3d4911dc057fe3749155e057fe17c90154057fe1549015400154000815ea057ea3fc815ba057ba3fc
  | 2, 12 => 0x915fe057fe3fc915fe051f43e8915fe045dc3b8915fe001542a8915fe057fe3fc915fe057fe3fc915fe057fe3fc915fe057fe3fc
  | 2, 13 => 0x915fe057fe3fc915fe057fe3fc915fe057fe3fc915fe057fe3fc915fe057fe3fc915fe057fe3fc915fe057fe3fc915fe057fe3fc
  | 2, 14 => 0x995ff457ffbfc955ff157ff7fc91ffea57fe3ff91ffea57fe3ff915fe057fe3fc915fe057fe3fc915fe057fe3fc915fe057fe3fc
  | 2, 15 => 0xa61111dfbb554a3caa8deaa3fe91dff8d7ff3fe91dff8d7ff3fed97fe677febfdb75fe15ffe7fcb75fe15ffe7fc9d5ff557ffffc
  | 3, 0 => 0xb3dfe8dffe3fea7dfb9dffb7fea7dbb9dfbb7fea7dbb9dfbb7fea7dbb9cd997baa7dbb989116aaa75bb1dfbb7fca79999dfbb776
  | 3, 1 => 0xb79dd9dfff776b79dd9dfff776b79dd9cddd732b79dd98955622b61551dfff554b61551dfff554b61551cddd510b615518955400
  | 3, 2 => 0xb7dff9dfff7feb7dff9dfff7feb75ff1dfff7fcb75ff1dfff7fcb75ff1cddd7b8b75ff189556a8b79fd9dfff7f6b69f59dfff7d6
  | 3, 3 => 0xb7dff9dfff7feb7dff9ddfd7fab7dff9d9f57eab7dff9cddd7bab7dff989556aab7dff9dfff7feb7dff9dfff7feb7dff9dfff7fe
  | 3, 4 => 0xb7dff9dfff7feb7dff9dfff7feb7dff9dfff7feb7dff9dfff7feb7dff9dfff7feb7dff9dfff7feb7dff9dfff7feb7dff9dfff7fe
  | 3, 5 => 0xc9febef7ebbffc9febef1e1bebc9febea141aabc8be1ef7ebbd7c1eaaaf6aa3ffc1eaaaf6aa3ffb7fffbdfff7ffb7dff9dfff7fe
  | 3, 6 => 0xd8bf5ef1f5bc3d8bf5ea155a83d81554f7ff954d81554f7ff954d1ffeaf7fe3ffd1ffeaf7fe3ffc9ffbef7fbbffc9febef7ebbff
  | 3, 7 => 0xd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd95ff4f7ffbfcd95ff4f7ffbfcd9bfdef7ffbf7d8bf5ef7ffbd7d8bf5ef7ffbd7
  | 3, 8 => 0xd9fffef1f5bebd9fffee5ddbbbd9fffea155aabd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbff
  | 3, 9 => 0xd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef5fdbfb
  | 3, 10 => 0xe3eaaafeaa3ffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbffd9fffef7ffbff
  | 3, 11 => 0xefffbffffbfffeebf1ffffbfd7e7fbbbffbb7ffe7fbbbffbb7ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ff
  | 3, 12 => 0xff9dddfffff76ff9dddfffff76fe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555ffffd54f7fffbffff7ffefffbffffbfff
  | 3, 13 => 0xff5ff5ffffffcffbfdfffffff7febf5ffffffd7febf5ffffffd7febf5ffffffd7febf5ffdfdfd3febf5ff9f5fc3febf5fa955e83
  | 3, 14 => 0xfffffffffffffffffffffffffffffffffdfdffbfffffff9f5febffffffedddfbbffffffa955eabffdffdffffffeff5ff5ffffffc
  | 3, 15 => 0xfffffffffffffffffffffffffffffffffdfdffbfffffff9f5febffffffedddfbbffffffa955eabffffffffffffffffffffffffff
  | 4, 0 => 0xe3eaaafeaa3ffe34aa0feaa3fce2aa0afeaa3d7e38888feaa376e20000feaa154e20000a800000ffffffffffffffffffffffffff
  | 4, 1 => 0xe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaaf8a03ebe3eaaaec883bbe3eaaaa8002abe3eaaafeaa3ff
  | 4, 2 => 0xe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ffe3eaaafeaa3ff
  | 4, 3 => 0xe3fabaffab3fffbeeeefeeebfff7ebebfebe7ffefeabffeabfffefeabffeabfffe7eaabfeaa7ffe7eaabfeaa7ffe3eaaafeaa3ff
  | 4, 4 => 0xe7fbbbffbb7ffe7fbbbed997bbe7fbbba9116abe7fbbbffbb7ffe7fbbbffbb7ffe79999ffbb776e61111ffbb554e3fbaaffba3ff
  | 4, 5 => 0xebfebef9e1bebebfebea941aabebfebeffebbffebfebeffebbffeabe1effebbd7ea1414ffeb954e3feaaffea3ffe7fbbbffbb7ff
  | 4, 6 => 0xf3ffeafffe3fff3ffeafffe3fff35fe0fffe3fcf21540fffe154efffbffffbfffefffbffffbfffebfebeffebbffebfebeffebbff
  | 4, 7 => 0xfe1555a955c00fbfffeffffbfffbfffeffffbfff7fffbffff7fff3ffeafffe3fff3ffeafffe3fff3ffeafffe3fff3ffeaa9542ab
  | 4, 8 => 0xfe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555f9f5d40fe1555edddd10
  | 4, 9 => 0xfeb55fffffd57fe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555ffffd54fe1555ffffd54
  | 4, 10 => 0xff9dddfffff76ff9dddedddf32ff9ddda955e22ff9dddfffff76ff1dd5fffff74fe9d5dfffff56fe7777ffffdddff55f5ffffd7c
  | 4, 11 => 0xfebf5ffffffd7febf5ffffffd7febf5ff9f5fc3febf5fa955e83febf5ffffffd7febf5ffffffd7fe1f55fffffd4ff9dddfffff76
  | 4, 12 => 0xffdffdffffffeff5ff5ffffffcff5ff5ffffffcff5ff5ffffffcff5ff5a955ea8ff5ff5ffffffcff5ff5ffffffcffbfdfffffff7
  | 4, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa955eabffffffffffffffffffffffffffffffffa955eab
  | 4, 14 => 0xffffffa955eabffffffa955eabfffffffffffffffffffa955eabfffffffffffffffffffa955eabfffffffffffffffffffa955eab
  | 4, 15 => 0xffffffedddfbbffffffedddfbbffffffe9d5fabffffffbb77eefffffffaf5febfffffffa955eabffffffa955eabffffffa955eab
  | 5, 0 => 0xfffffffdfdffbfffffffdfdffbfffffff9f5febfffffff9f5febfffffff9f5febfffffff9f5febffffffedddfbbffffffedddfbb
  | 5, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 664 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 664 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 664 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 664 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 16 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 16 → Z 2 i = true := z2_b0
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
private theorem z3_c3 : span (Z 3) 29 96 = true := by decide +kernel
private theorem z3_b3 : ∀ i, 96 ≤ i → i < 125 → Z 3 i = true := span_ok z3_c3
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3_m0_1 : ∀ i, 64 ≤ i → i < 125 → Z 3 i = true := range_split z3_b2 z3_b3
private theorem z3_m1_0 : ∀ i, 0 ≤ i → i < 125 → Z 3 i = true := range_split z3_m0_0 z3_m0_1
private theorem z3 : ∀ i, 0 ≤ i → i < 125 → Z 3 i = true := z3_m1_0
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
private theorem z4_c15 : span (Z 4) 11 480 = true := by decide +kernel
private theorem z4_b15 : ∀ i, 480 ≤ i → i < 491 → Z 4 i = true := span_ok z4_c15
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 4 i = true := range_split z4_b10 z4_b11
private theorem z4_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 4 i = true := range_split z4_b12 z4_b13
private theorem z4_m0_7 : ∀ i, 448 ≤ i → i < 491 → Z 4 i = true := range_split z4_b14 z4_b15
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 4 i = true := range_split z4_m0_4 z4_m0_5
private theorem z4_m1_3 : ∀ i, 384 ≤ i → i < 491 → Z 4 i = true := range_split z4_m0_6 z4_m0_7
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m2_1 : ∀ i, 256 ≤ i → i < 491 → Z 4 i = true := range_split z4_m1_2 z4_m1_3
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 491 → Z 4 i = true := range_split z4_m2_0 z4_m2_1
private theorem z4 : ∀ i, 0 ≤ i → i < 491 → Z 4 i = true := z4_m3_0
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
private theorem z5_c38 : span (Z 5) 8 1216 = true := by decide +kernel
private theorem z5_b38 : ∀ i, 1216 ≤ i → i < 1224 → Z 5 i = true := span_ok z5_c38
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
private theorem z5_m1_9 : ∀ i, 1152 ≤ i → i < 1224 → Z 5 i = true := range_split z5_m0_18 z5_b38
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 5 i = true := range_split z5_m1_2 z5_m1_3
private theorem z5_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 5 i = true := range_split z5_m1_4 z5_m1_5
private theorem z5_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m1_6 z5_m1_7
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1224 → Z 5 i = true := range_split z5_m1_8 z5_m1_9
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1224 → Z 5 i = true := range_split z5_m4_0 z5_m2_4
private theorem z5 : ∀ i, 0 ≤ i → i < 1224 → Z 5 i = true := z5_m5_0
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
private theorem z6_c24 : span (Z 6) 25 768 = true := by decide +kernel
private theorem z6_b24 : ∀ i, 768 ≤ i → i < 793 → Z 6 i = true := span_ok z6_c24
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
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 793 → Z 6 i = true := range_split z6_m2_2 z6_b24
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 793 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 793 → Z 6 i = true := z6_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18374400610674933760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374400610674933760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18374400610674933760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (28 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (28 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107153__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18374400610674933760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18374400610674933760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107153__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107153__k10

theorem PEqualNP.Outside.V_meta_107153__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338947865572933000513283390580100956160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107153__k10.Seven.upper, PEqualNP.Outside.V_meta_107153__k10.Seven.lower⟩
