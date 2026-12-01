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

namespace PEqualNP.Outside.V_meta_107604__k10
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
def goal_63 : Nat := 0xfffeffc0ffc00000fffeffc0ffc00000fffeffc0ffc00000fffeffc0ffc00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 24), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 40), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 48, 48, 48, 48]
def r2sG : List Nat := [22, 38, 23, 39, 24, 40, 25, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 24, 25, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 40, 41, 49, 38, 42, 50, 39, 43, 51, 38, 44, 52, 39, 45, 53, 49, 50, 52, 56]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 2
  | 3 => 39
  | 4 => 307
  | 5 => 1177
  | 6 => 839
  | 7 => 50
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf5cc0ca9aad10836
  | 3, 0 => 0xfd3f296bf4257979f0ce4ddce96cf97ae8219e83dd246c17da08e5ffd2ea198ecdb5e660c8587c92c0108844bf451451bc428c21b24424f8ad871676aa73acb9a1bacc909c8d250389d3e1ca86903de8823f811180a5b3cb751583d1724ce3e5721572976f4c87535827f59151922090512717db4afd33ec45ff83e43f207dec2b60cbca2768531c268fc4dd24fcf30816e7ade21236dbf503db189b
  | 4, 0 => 0x48b973d24838bf8f45c76bcc442c3457426716f641d5920d3ffc24573d62f2ec3ca4fe983c18c1be3b0adc883767736c36ac7273360756f8354de620338cbe303317b01e32cc065732c16abd32b42ff132a49007301f80692ea44c8a2cd13e9b2c7170ba2b24bc362a81371f2967da9b2877f37e27d1920227b38f3b27165e7626c910a62678dd5a23ee9ec62375cc6a235284fc1fc31d6c1a9d6fcc17259a12170adbfe170a57a3155103bc1489460612e99af011f72fe211d88eef1155a7c21138c1140eb637ac0ea4a1dc0ae19f6e09ded51e08024b82078b386907143fea0668b7af057d282c05613f3d041a3b04033cc7740318f4b901fc1f6f00da57b7
  | 4, 1 => 0x75d09270756e00a474ccd2d374b53d0d7445150874242b4b73bc9e13732b8bdd7316bc08725d8a26722a420e72240c50721f679b71b6407e71833fc370f0f3b270b3cad3700120226e51644b6e2925186e0b4f946bb22e536bb11aa46b1f54226aeb727d6ae582716945a81b6879568a675d2e7b66a68d2765b3f09561af1d626114a09a603c1f255e953cfd5db68ba45d68550c5d50aca65d2605315ce551e859d3ac555939071258b69dfd57d4e30957ccfb4256dabce75674fa3954482ed0534ffc7252c298dd529c6f0d51b8a642503b0460502502474f4650ee4f1547c94e95e0724e0dc9ee4d433f184bf63e9f4a7cf3bb49f7c2ce491e1e79490e469d
  | 4, 2 => 0x9c72c7989b4011f79ae269e89a9ad07f9a49b80e9a4155619a36bfbf9944d69e98d540949852425a95d3c2b59451a52f93f68c4d92ee3fab92b31853902d923f8fff8d0a8fc3c2688f5a9b4b8f53f5278e17043e8dfe1bd78d5914ca8d278fcb8bcc6c4d8bc907fb8bc685098b05687c8adb9b8688a670168805424587621c3f87090956869a8cae855ebd9e84ae3cc58484a1828434c44f842ce4aa83e5847183ac1cfc82c04132829b534381acb5b881521bf281219f4680e8f4d5805e887f7ea9c14b7e472b787dbe9db37d6c5d077c8b52f67c222bd97b8847c77b1490b379c7331479016404787c06fb782f67e8781e46da77cb921177abfcaf76c9453c
  | 4, 3 => 0xcfe4af2bcda09f43cc65732ccb93f254cb697f65cae46940ca2d28b6c9157941c90d7183c8a07d03c8687d6cc83e81ffc833a627c6b05ae5c6822380c1c6d95ec19a9089bfbb0626bfb323ffbeeeaf0abe96c470be4d9085bdf53876bd395d3dbcaaaa18bc966334bba15528bb69e3dababc7f27ba1dcfafb8a69dd5b7f2f487b7e514e2b73f9058b708f264b6bc6e22b69817cdb506cbdeb4fa3338b28a3cbbb25beb8dac56f77dab71cb59aa87f783a8b19017a8335c07a7fa1915a768e7b2a6a72458a6514ce3a646f730a5ddd013a56e2a74a53a007ea1ee0909a18fcd8ba17c66d4a0918ab0a05e298d9fbb98979e88770d9d61bcf59d3e45df9c81411d
  | 4, 4 => 0xffcf52b0fe56f6bffd2cc727fd08f46cfcc3a00afc063b9ff7deb3a3f7ddcf55f774aac7f6db87b9f63127f8f5f63b52f5a8948ef3d6cd3af3b2454bf22d2b94f1d41ea2f0e1cb92ef6ee64cef5eadb2ecaf5344ec647c61eb0f3dd3e9c3a868e99658fee92a11fae675e037e635bdbae62d5113e49788d9e3947d2ee2e54916e02fbaffdf303d6adec9fa36ddfb9bfedd93ebbddd246c17dbce0c33dbbd5b69dab9d744da3ba98ed9f092e9d965cc71d91bf0ead55cbb79d5412f17d3dba64fd3a799bdd37dc01fd328530d
  | 5, 0 => 0xc6a680a0c2ff2a20be8a15b0be3ffc30be385490bbfb28e0b8e07950b845d9d0aeb036d0a9ed48709b87a77099c78e509447f510935e1c208df58de088fc13e0883171b082aa6b30808e292076544d307495913073d06f206fc084b06c73e9906aa83e806aa428206859ddc065d3d5905f6320805ead47705c4336a05c1abab055c00da04d91b3504c8704804acf974045dd3cc045a31c5041a3b0404031eb703f7a40b03bc4e1f033d4fa7033cc7740318f4b90300d05102fc949b0289d6130270f0a7026b538b0268e32c0263885e02620266025a327d01ccffa201c2575a01b052b5015474d600f0f7d200cd251700a0b0a5009cb062007f68e700094a57
  | 5, 1 => 0x1939724f1903006a18ff53d01768039c16f4bd9116c82cb916c22c9d16b599cd168abb4f1682720415ffde3c15e72661156c430115231f5a151c59cc14ea855a14dca63e14d9ca70149d59bc147ca21714390a691438da83141261051338aafe130c0ab712e25bb912b025c912a2e18d128d22c3128804cf125b452f123d7664123aa32011f4ee4611e323be119e07e211912a051188176a117c6c9f1162bd6b10db8f9d10db8e4110b445041094c6c3107ccc2b103ea618102c0afa0f6132880f3d5fcd0f3882430efe3e650eecf1720e70aff20e67f23c0e62efad0e2170140de3c6b80db7a00a0d5989820d28bfdc0ce0e7820cd78b480cd73ee60c957e52
  | 5, 2 => 0x277100c2271c0af92703204026c1dae026b4c9c92678dd5a26680f99262c23dc25a9f5f825826ef3257bfd9a2564f847254a09ad251b1b35250324b124f23b8224ca8ed42485a3b12466fb80239104242375690e23103e1622ff1e5d22a1a2a3228e2dfd227d76022270622d225cc5752251ff6822094a8b220256a921971085215bed4a20f75b5a20ee334f20e6c00d20adb11a2079e9312028733520232cb22012dee1200fae58200e42981ffca32d1ff5872e1fc37ff61f87832b1f01a0ae1e87e4731d9b67cf1d8298bc1d7f3d131d5d2c281d2a2b4e1bf5a2961b47799c1ae79fb71ade1e521adaa2c01a697de21a00182819ffae0b195d11de195ba19d
  | 5, 3 => 0x343038db33f5fd1633c4001933bb8756333ac98a3302167e32905c96326f47aa3242f26d323f48cf31fe0d0531f968553174cb8a316f0b9b3146f45730cf848730cbe07c309c702a30843acc3082e2d3305a5ddd3058c065301b9f582fd678f22fbb95322f75ec212e8319972e7fe90e2e61a2d32e492a822df5eb342dd3b0c72daa50022d7c29712d7c113b2d77f2592d6cede02cd656902c39ba592bce28e12bc607db2bb2bc452b8e800e2b0586a02b023bcf2acd76532ac2e44e2ab420572a9a15302a81371f2a75b3bc2a25a1182a10d2a929f7843a29cf780929b6c26d29b13d062986c81e291e187f286fe8c12856925a2806c1a427f4bb4c27b20afd
  | 5, 4 => 0x44a77b0d447fdc7343c9b7c643b792b04397fdec438bde8042e2897842e0304d42d0dd8742cb120c422bc20c41ac7d964195fe36417b7bfb417251344122f78440af25044063579e3ff1b3ea3fa14d473f3c1b323eeb2bb73ec8fb1b3eb96c723e65f05e3ddade863d45870e3cfcf0db3cd7685a3c765bdc3c43eb7d3c18c1be3b819cd73b1789a53b14591c3ae911df3aa243643a9a58ff3a4cb75f3a3ec4f93a0d2d5f39d5d0ac3957c87e390a4fe63895dbce3882791f387ed2f336ed345c36dce18836a75b3736a6617a369a03a83692e3203635d497361bb3a535bdf35535adb6fc35a90238358c45af355a3f8f34d84a4f349c5e92346b24743460a2d1
  | 5, 5 => 0x5295d8ff5290449e525724835205b3f851fc5f2e51c85018518c985251042cd050dfa9ac50c3a06450b7110a50ae1bbf5076c93b502fe964502502474f6cd6a04f5a5bb44f4337e44f05ade74ef52f784ed1996f4ea95e284e8b820a4e4335134def34be4dd467a74dcbea984da817dd4d9404604d4e38404cc978274c90df3d4c280b0b4bd252364bc1fa4c4b3effbb4b31b3d74affe19c49aa6efd48f4880a48d2b01347faf9c947d517cd47abf32c47a6b227477548e0476781d1475281cd4732a8f0470148f846f2b3d546e501f346c276fb468fb7484684d0d5463015484618114d45ecefed45c6a26645aa01d4455665ca45492157452dd6fb45031dd6
  | 5, 6 => 0x61cb900d60cd62da606c99e4605f4d415ff654bb5f9c3d365f98a71c5f634dc05f23304a5ee9022b5ee703f15e1791f25df0df425de3bd895de385605dc0b3195db9abc25d6b6dd35d69a1635c923a985c8091a95c6c3a955c5f6f745c52ff2c5be575da5b8cab0a5b4ba1255b2f8bbf5b2aafd55b1c856a5b10f9cf5b04dd045aaa19055a82c9205a323502599f16e65956c09e5948ee2a592e034459261f81591381dd585dc001581aa9b3580ac76057e3a15257981f095737cdab56d28a0656a15ecf5694a49255a79284557ba2615545d1d35532b1b154dbb4e454d6aa0e5485cacc546fa0ed545d2aa35346aa805317b5c352d83cd952a4690f529fba64
  | 5, 7 => 0x7273d0067244a252722b2f1871df85a371b01bae71a325ef7108007e70caec667071a95d6fde726c6ebd60ee6ea7c7856ea524106e67fb316e0726606dd388766dd068d16db550806d311e776cccf6586c0d15956bdd55766bd055516b3c3e996b00f3086aa59c146a5b304c698cc020697a9e47696691be68d60ea468d384806899b2cf681424566806c50167bd8293679aee0e679074586704624e66d0fe6c66709f9166515f76664c35bf662d86e8661fff7e661348b0660859bf65b3f09564e44168647795316458c1d9644cb143643bdc2a642c7e8c64039550637b4e4963767e4c63577b8e63414174630b7bff62c9ab5c626a2d946269df1161f3a0e1
  | 5, 8 => 0x833fd516831ffd5a82edb05082aa407e829b5343823c356281f8d22381e036f78199b4cf8188e41a80dfe25880d625bd80d5da468088678d804f83a1803226f57fb6138e7f4ff6f17f3b271c7ed7a67c7e4ead227dc42c327da7aad77d7bed397cd835e77c3bf9877c258b367c0f114a7bfa956d7b77141a7ace48c97a4d902c7a33a75f7a3223ef79aad1ef799a995579715e36793c782578c8c111782f67e87810c3237801950377f0da0277c33c61776215b87743bf36771adf507709ed8576a068047636d3ad76021ace75f1962675ea0aa775e3984675db4fb3756cde6375105a4374b3d2c8749dc19e747d759a74650d0a745158a173ae3458736e9081
  | 5, 9 => 0x8fd048e28fc3c2688f5a9b4b8f4780bc8f0b83e88ee7445a8ebfbe578e57380e8e24b6c48de242328dcdae0c8daab5a88d80a59a8d7d9de38d78b3178d54e05c8d40b9e38d2560e58d162bd98c854f968c6e553a8c6bdf208bebacde8bc685098bc594428b6eadde8b4211188b2a03508ae92c2b89e2b31789dbd34189867d528950959a8921a23c88a54dd5884b631387cc16fc87bb583487b2772887acb2db8799548b8768b2ca87621c3f875f9e6c8738fbc786f5565886b7642f86a7e4e2864227428619237c85ff8aa385b2a79685a6dfa285972e5d8587a68e856d330185164c9d84eb2ff984d4a58184bd39b4845dc2508453d2fc8441b93e842b52f3
  | 5, 10 => 0x9cc6615d9cbc28c69c79a0d59c64f7779c63a1369bfdc6b89be8edcd9bc51b129b8b010e9b74acb79b542e659b3daacc9b3834b99a6f9d909a6137be99e054549979738a9970388c992f0a04992b6b7b98f2234f98ee43ee98636bbf98594b8497fde86c97eb23e597af4afb979dde0e9758a7fa974f65e99716d45f9715888b970ee74596ef79b796cdb80d95f5585f95f2c4f695d3c2b595687061952f0602952d84f8949861fc94649efa945f04c89387f313938687539383c390932fb4ad932d746a92f8097f92e4f89e92c07c2892b72fbd9279eafa91dcf4d5919d30bc918328b291502b8d90ea187990e8430a9075958f905071ad9009ef859008da14
  | 5, 11 => 0xa7e9ae40a7b51e29a76625afa7402b2ea720c412a6d91a4fa6cf8c91a68fadf3a688a08aa6821a40a6800c0ea640d54ca5eb7ddea5e78c65a5cab584a5894032a56941b2a4c91966a4b0746aa4748cc0a45b54b6a4105ff6a39f40b8a38efe62a37fa95fa34c049aa2f7c798a2ee30dca28d7855a2845312a2822732a25f8e54a258083ca210f606a20b0f40a1f82dc9a1bb5144a1938b54a1884d4fa16185b5a1216c85a10df591a0c89a53a05e298da04e9b4ba01af761a019cd019fd1d4cb9f5d440c9f28829d9ec531a99eb7a3689eb5cfe19e7a808a9e45bb0e9e3889469e1259eb9dc023059db7bb729d8c520f9d6fc8f59d4932ce9d098c519cee21cd
  | 5, 12 => 0xb9cb3344b8b723fbb8ad7f39b87b6291b8509e1fb7ea3250b7bdb280b7a7018eb755253db6d1d013b6ad5c5db67e3093b65ace33b5a724e5b5058be7b4fdb552b4f3c0b6b4a9ac4fb45cd7a1b457c71bb3fbcdbdb3a3c63eb34f48c2b3487eb5b2cb8f6cb2ac420db26a86bbb2107fccb19242abb1524a19b063891cb043c4f8b042d1b4b0101bebb00ab6ffafbdf924af35fc04af3504c1aebf4213ae8c9dd7ae761a3eae5f5ab6ae2a8a69ae1d9da2adf9cae7adb1b80dad84b975ad03f491accb79afacb5f5c4ac9a9a26ac8294a1ac7be725ac56f77dac3dd80eac11f89babe003abab96558dab8563f6aac1c22eaa0b27dba93fe8faa8508f0aa83fa4ad
  | 5, 13 => 0xc71810b0c7130ef6c6e0ea3bc6c0ce4ac6bd50f6c6b1f2e9c69134bfc65fd4c7c6423ac3c61cadcac60715a0c5f2776ac5ebaa19c5a0bc33c59c8622c5769d1cc50fd29fc4f8b4ddc4dc9460c4cb08e9c4bce472c4573584c4175f9bc4097ff6c3c2d547c3acaabdc363fb6cc2be8b0cc26d7433c2375908c155cd02c003e921bfcef5f8bf89d1c3bf176e63bebda37ebeb3ffaebeaea7cfbe934fb4be8056a1be251f1ebe214416bdf53876bde7287ebdb26f93bd539bc1bd1e8435bce07baabcb6816ebca2df68bc71a72fbc4af4cebc254964bbf3e96cbb9dfbe2bb787d93bb5cf69abb0ab1c1baeee8e9baed8d9bba5b6c0cba07fc03b9e5d7d3b9cd3d68
  | 5, 14 => 0xd5218509d4d3708ad4c4e817d48eede0d462ed13d459d9bfd433ae71d3988779d3011eefd2ed4bbbd2d4c5f9d2ce36d3d2a68e94d2a19f05d28e64c0d274ab32d25e0e47d1f13f63d18fd6add170c263d15bca1bd159b388d131f07dd12f3652d0fec72ed08b30cbd00ca78ecfd61482cf7e45bace9bae59ce7423d7ce496112cdd912c5cd4d26edcd2a7667cd19dcd5cccb5886ccc8eefccca86f7acc679555cbdf713acbd78f13cb76f57ecb57fdbbcb269dc3cb131a1ecabb2f84ca3d6618ca067629c97c7b52c9723bc0c95dc851c8f9af64c8e55ee7c8ce6585c8717483c85313d9c83b68bac7f3b449c7f0881dc7af3e81c7932ab1c74b3492c71c2625
  | 5, 15 => 0xe062e5d9e04e7595e017178ce0065537e0055f76e0001163dfd113afdfce65c5dfb2d70adfa22b33df0b5072df076dcfde841a73de711e67de4c9931dd8be815dd7c1569dd5061ecdcfe8480dcd025a5dcc9f9a2dc078996dbf491e5dbd0fff0db8b834bdb6c606cdae18d5dda85435ada7b5f73da76f003da6b1fe8da52e58cda499a3bda45ffc3d9fc28ebd9e9be6fd9e8e44cd9c9a431d9984439d951336cd8f0a8fbd8b54c6dd8af0c8ed86deebdd849b591d7efd9ecd7b0afd5d7a4c347d794942dd7766248d75cce08d6c76f17d6ae20bad6ad860dd6871de9d63f1363d6322a42d62dfe99d61487d1d59a6537d581b7a4d5620d4dd539e455d531dc97
  | 5, 16 => 0xef324156ef102f1cef102adceee96a41edb37799ecf0a546ec73285eec2b8227ec084871ec050bdeebedbbdfebeb0905eb735b7feb60b92eeb442dcceb2ee120eaed4cb1ea74cc9cea18acbfea04092de9fbbe01e9f4eed3e9eff5dce957ad7ee8d128a0e83f6d4fe83b3bdfe80aded4e7e1c67de7dce850e7a440afe7a0a314e78c9849e6f997ece692b722e68f825fe6742d63e614fdfde5e9e77ee5c42ea4e5c296c6e59f57d4e597b23ee58a3785e5809539e55cd9d3e5006501e4c5bc9de3cd2715e36b1f8de3489015e3451700e2d9da18e2732dc8e1c8b963e1bf96cce190c29ee16d968be150b729e148ad8ce11ef245e0e1784de0c609b9e0c2f5c5
  | 5, 17 => 0xfaefb676fad88e56fac1ce00fa5df695f9c84bc8f9ba6bfdf9a04856f95062c4f923d1ecf88d4e8ff88a61d5f888e775f87bb36af86510bbf6e61aa1f6e2eb91f6cbef38f69be126f66d5357f630161df612498af60e5294f5ee19f6f55b3fc5f55a79e4f5216e14f50128d5f500f331f486daccf4726700f4641e3cf4429f86f3e1d4aaf3d6cd3af3c398d9f3a17601f38dfe05f38193bef3521ca4f2ef1263f2ecd598f2b5422df29a4b4bf26d34e9f20eb813f1b551b6f19d343af14e8a58f1385405f0f24b23f0cc9062f0c0b67ef0bf849cf04cd8f9f01b7901f0026914f002493deff5aa1cefb8e842ef992220ef924ed6ef727ca4ef493bb6ef492c0b
  | 5, 18 => 0xffd6b05fffa9ec47ff63f199ff315b1bfee8feb7fe72a3cafe675092fe5b3d21fe2cbfc3fe08e54afdf889b6fd52a7abfd2716bcfd0636a6fceb2aa6fccb5bb4fcb0857bfc9d3e49fc662db1fc5b533efc4e3550fc0b271dfb2cdf55fb05d875fb0411dc
  | 6, 0 => 0x13d3d5aa13b45aae137a88fd1318f6721252c7fe12518a1a123d766411f189ee11bc967a119e07e211806bee1162bb2611228fcc110e5d16108d6dfb107e9cd91073d4a31064562710550f1f103ea6180f6132880f3d5fcd0f1d4f220eecf1720ee46b7e0e7799c10e239eb20d8bff020cfc97570cd73ee60cb26ec30cb0c0710c6db15d0c6a680a0c1f0e000bbdcae60b1211600a4423ee090f95ba08a9cc26089f33cb0872a06407ca88f707b7d8dc06fc084b068b880005fd5b9804c8704804971f27040f9ee5030a85b50298d1d7026b538b0232bda8022cc5a5021bc78501f2afb10143c50100f0f7d200d2cec200cd251700bf5a2e0096d21400888950
  | 6, 1 => 0x25d677f7255e3d8d24de895924ca8ed424b442f72458c7552427675d241d4e5323c7684123625cbf233e2fb22335a38b232a2f9123068a012284770821e1a5bf21bdd8fa21929846216351582151742e20c46e7420c1c4d020bdcc17209774912061d50f20426ff6203d2ca42012dee1200fae581fe5ed231fd30aa21face0891f2268931efda8b11ed490dd1e3fc1051e268b4a1dc4750a1d96888e1d793c9f1cbeb3591babc2941b27ec1c1b22a9791abf489a1ab8ea191a8c5d501a6b01df1a44c5b719ffae0b19421b8b182129ae17e6a14b17a1d4e0177ca586170f6e8116f4bd9116be2ba416a993be16a29913162b8936157dfcbb14ba50371418f1d3
  | 6, 2 => 0x35f3e31d35c14f993542839335092c4e3499b06f33efb1fa33cfe40333ab47e9337bd49d33201ef33302167e32fa1c9832dbd398328c7aad3237c454323545cd3222731331c97665317830773155c7bc30cbe07c3058c065304e092f30426352302f7f702ff722cb2f7ab1342f34a92a2eec600d2eb078632e7fe90e2e5ce8c32e33539c2dd3b0c72d15b2c82c7a8afd2c224c902bcf76f72b832bec2b60b1d12b5a38e42b3059cf2ada44522aac4f872a9a15302a9081922a7002102a55b8a42a25a1182a0b016e29a703d029999734299687c8293ab39028f9ea3a28b66c2d2844556e27f476ae27b687b82783a867271c0af92710a2c326e78aef26c4925a
  | 6, 3 => 0x4769b00847262b3a46e95f6c46e268c9468a39f0467a579345ecefed455ae28544a77b0d445a49b84421c37643839dd5437ad2c4435117054318d0d442fdbfc542d74538425f623e42401eb942261df34203767241b38e97416bc30e4131bcee40cf7f4240a16cae3fe86b2d3faa0f863f904bf93f3fdaf63f39a0f53f08f0b43ef8d7bc3e675d813e3740d13e1787fc3e0563833dc3e2e03c97f3253c87552c3bca0a203bb48dc83b4b41b53aca590b3ab4eac63a8189a33a46a2a239a0948539084ce83907abd038f8099238ed93633882791f385989453800e7bd37f376e33747a33c373fe0343728610b3726a6e336e93c0f3692e3203635668a3626a5f9
  | 6, 4 => 0x59fe078c59f055ac59cc82f158f343c758c48c985800af9357eef7d656d2657456b6aa0b56a42bcf566162e9561c13c35597d1b054ebfe0954d31b0054ba759953d9c15753cb1d3b53b866f553a382e3532813f15283cb5c51eb0d7a51cf165451940cc751554ac75153fc5351362ac950c8629350b4682e509dca56507949fc5076c93b5040efe94fdbfdc44f161cee4eaf84f14e2b8c134e0334ef4def34be4dbd02604c87c2b24c6f61cd4c2c42b44c06b8254bc5b85b4bc1fa4c4b238a544a9d762e4a5318cb4a3abaf44a13515249f6935349f314bd49aa6efd49a63be64964c3174926913c490ff18948f3301948509f2348476cbe47fb653f47cd49bb
  | 6, 5 => 0x6fde726c6fbc80dc6f65ac886f222de16efccbdb6e67fb316e180bf56e1475e36dba8b396d508f746d2c97716d15c5bb6c1b06786bdd55766bd916aa6b0d6d3f6a7a24be6a4240da6a154a5669312ed568d384806899b2cf68085fc3673363ea672bcafc6645b3a5662d86e86628f90d65b5203965440bea648dba396424cfef64080c6664039550635c38bf62a9da60626c9aee61ae9954613ba4616104fc9760f571d2608d6d446059882c6058469f605073745fa7d13f5f8f9c1d5f7664e15f634dc05ecc520e5ea5d7675e6e6bde5e4e28745e099f4d5d1606c25cf912485c9d32895c5e339a5c49674a5bde174d5b1c856a5acdc93c5a9fccc95a2630c3
  | 6, 6 => 0x8402cd1183cd53da831d3b798285997581e036f781a360e58199b4cf819149778115ff06804f83a1804e352d800c08e37fc9e4ab7fb4639d7ed86a567eae52a37df672ba7dcd5ae67d483bb77ced3f907c8343cb7c70acdb7c4e6ee57c45ad7e7c12c6ab7b6ccb7a7b3afd9f7b301d977b10ef017ae1cc027a3e34e07a1b7382793c7825793b9221790f0c3278ed8fab78e5caf77826769477c869c377bc7acf7778a69a7733446677255e1c77161f99762b06077608388a76021ace75e3984675a50a60758f91987580196f755bad6474cc0a5b7320675172fdf4ef72b5b2607246ca77720dae277202970771dc8eb77147ddb070caec667094e4687051442e
  | 6, 7 => 0x96a2744c961f70ec960124e295fd810195d3c2b59526ef1095267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139386875393566aa39319c16c9306df01926bdd13923d8e909186531290d6153c901a8c90900c538b8f68ffbf8f4780bc8ee8e5178ebfbe578ebe6fe38e2d73338d78b3178d5e72bd8d13ca228c60d3658c2ce74c8c2983ba8c283f288c0f4c408bb3bc0f8b9539878b5ee6068b5e8acf8af4ea418ad89c0589b7e9ab899b077d89917c1f896d46be88a54dd5879233e587271649871e73af868fea9e865812738654e000856d33018533794e851cbea085164c9d84b43a9184a986b68453d2fc84154516
  | 6, 8 => 0xaab824efaa0b27dba98c50e3a9578f43a9399454a727e641a6efb4ada5e78c65a547fd17a512af02a49b422ba4656b12a33b3f73a339f39fa264a4c8a2421a9da228bd1ea1f82dc9a1e21acea19e916aa1781f09a1537116a138e8c2a137a000a05598a7a04e9b4b9fa82ea49f58456f9f4d40e79f47bbb29ee135369e7a808a9e45bb0e9e1259eb9dcdfd5f9d6fc8f59d60278a9d3c54cf9d1529409cec116c9cd7c86e9cc9eb919c467e799c296cd39ac7edde9ab8b7ce9a8677eb9a5088a299e0545499cf20bc99a208f79979738a996524f79949cbf9993a2a0899330d2b98c33da398c0fff498995e8e98758bd3978f8c23977fb57d96d76d9f96d169f5
  | 6, 9 => 0xc0579f48c021465fc0162ac8c003e921bfbcc91cbf8b44f0be8ef1cfbdffebbcbdc03678bdb3e450bd27e8bbbd1e4c92bc7ede10bc4af4cebc2f2213bc2d8309bc1b571dbbe6bb7ebb8024b6bb1d02e4baed8d9bba4208b6ba1e35fbba07fc03b9cdc7a0b9586fefb9285fa5b917a88ab8bf053ab8b0067bb87b6291b7f033fdb7b81514b7a9cf0ab74b3e38b74203acb65ace33b65a9a98b6245d62b5eea7e8b5caf07ab53e2772b4f3c0b6b4368c92b3f83c3eb2c3e744b193d19cb17d5d6cb0e3d783b01eb719b01037e0afc3abccafa94676af455a95af2e2725aed4c7cdae8c9dd7adbee75dadb7f668ad4c29b9abd1ce00abadfb45ab4cedb1aaca9169
  | 6, 10 => 0xd62ae13dd5bfeeb8d5a0e666d57aeb5ed541c232d5067746d4c31f21d4a036c4d4823c91d3c8b82fd33c7bc4d295d5b1d2869fc0d1fce127d1f6bef8d1e29dcad18fd6add14559c6d131f07dd0028e09cffc5625cfab6502cf48df1fcf14380ccee2f620ce5e7691ce0cb97dcdf37e53cd974070cd10d5fecc35c40ccb54035dcaf3b50fcaae8294ca9f4341ca821623ca6dc8b2ca063748c927175ac9202378c81ab465c7c266f6c74e1866c730abb0c71353fdc6936ca8c5906acac5622e4dc55711b9c5475b0fc4cc410ec488a302c4421c25c300d66fc26d7433c25502c8c216fef1c200fca8c167c752c13b59b7c11f18b5c0913df2c09048bdc05c9a54
  | 6, 11 => 0xea18acbfe98d26d8e97bcb6ae924edcee909a3aee8f85e2ae8ecb179e8e3d4aae8b9b88ae8937318e766eb92e6a496e0e64adac5e62e99cae5e68811e5c8a6d5e5bf0f32e4bbaa12e4716d0fe3b4f0e8e36a6108e3451700e334c597e30e0f1fe27d7739e238f2e5e2355674e21f8cf5e1c42e7fe1933521e173b94ee148ad8ce1077c27e08f6067e062e5d9deee27ecde15aa77de00f521dde2ecacddba8595ddb835e9ddb3e078ddb3449cdd53a166dcfb0037dcaa4c93dc657821dc2d1153dbacb6aadb8b834bdb4f75d6db44c7a0db399693dab80af6da86b7b4d9c9a431d9984439d94ee17bd8e0665fd8d3399bd8b486f5d8af0c8ed7a4c347d74d68bc
  | 6, 12 => 0xfd2be6b5fcf7cf8afc4243fafbdf5e92fb579f69fa9f5b04fa2d8d55fa0265aef9ba6bfdf9b7fa5ff979ff51f91bc0fbf8d00aecf8c7eac5f85def00f7d55f41f78bea83f76d0a1af76898e0f6fa4ecdf6a2d07af62e76c6f612498af566c459f50128d5f48b452bf4662174f43dba5df42f49e8f30795b6f2efe03bf2e9132ef2bffb5af2bf0bd8f24db3b8f226975ef2184e9af1a5004df1365899f101ad9ef0e60ae7f0cdc61bf0ac8b34f002dfd9f0026914efee9e34efa6e514ef860791ef0e13f6ee4d150fee2bd2d8edb739eced80b709ed7d2d17ed750da2ec8750edec2f8c84ec2db48eec2ac04bebedbbdfeafad8feeaddbe6feadcbe92ea4becf7
  | 6, 13 => 0xffd2a1d6ffc22430ff7b92f2ff63f199fe675092fe40c84dfd54fe89
  | 7, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaa0b27dba9399454a1f82dc99f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804f83a1804e352d75e3984675a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74200fae58108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 8, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000555555550000000000000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000000000000000000000000000000000000ffff
  | 0, 1 => 0xaaaa0000aaaa0000000000000000000000000000000000000000000000000000555500005555000000000000000000000000000000000000000000000000000033330000333300000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000000000000000000000000000000000000ff000000ff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff00ff00
  | 0, 2 => 0xf000f000f000f000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ff000000ff000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000cccc0000cccc
  | 0, 3 => 0xaaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aa00aaaaaaaaaa00000000000000000000000000000000000000000000000000aa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa0000000000000000000000000000000000000000000000000000005500550055005500000000000000000000000000000000000000000000000000330033003300330000000000000000000000000000000000000000000000000022002200220022
  | 0, 4 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f000f0f0f0f0f000000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000cc00cccccccccc00000000000000000000000000000000000000000000000000cc00cc00cc00cc
  | 0, 5 => 0x20202020202020200000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000ff00ffffffffff00000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff0000ffff000000000000000000000000000000000000000000000000000000ff000000ff0000
  | 0, 6 => 0xaaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000a0aaaaa0a0aaaaa0000000000000000000000000000000000000000000000000a0a0a0aaaaaaaaa0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000a0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a000000000000000000000000000000000000000000000000000005050505050505050000000000000000000000000000000000000000000000000303030303030303
  | 0, 7 => 0xf0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c
  | 0, 8 => 0x22222222aaaaaaaa00000000000000000000000000000000000000000000000022222222222222220000000000000000000000000000000000000000000000002222222200000000000000000000000000000000000000000000000000000000222200002222000000000000000000000000000000000000000000000000000011111111111111110000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000f0fffff0f0fffff0000000000000000000000000000000000000000000000000f0f0f0fffffffff
  | 0, 9 => 0x33223322332233220000000000000000000000000000000000000000000000003300330033003300000000000000000000000000000000000000000000000000323232323232323200000000000000000000000000000000000000000000000030f030f030f030f000000000000000000000000000000000000000000000000030303030303030300000000000000000000000000000000000000000000000002a2a2a2a2a2a2a2a00000000000000000000000000000000000000000000000022aa22aa22aa22aa0000000000000000000000000000000000000000000000002222aaaa2222aaaa
  | 0, 10 => 0x3f3f3f3f3f3f3f3f0000000000000000000000000000000000000000000000003f003f003f003f0000000000000000000000000000000000000000000000000033ff33ff33ff33ff0000000000000000000000000000000000000000000000003333ffff3333ffff00000000000000000000000000000000000000000000000033333333ffffffff000000000000000000000000000000000000000000000000333333333333333300000000000000000000000000000000000000000000000033333333000000000000000000000000000000000000000000000000000000003333000033330000
  | 0, 11 => 0x555555555555555500000000000000000000000000000000000000000000000055555555000000000000000000000000000000000000000000000000000000005555000055550000000000000000000000000000000000000000000000000000550055005500550000000000000000000000000000000000000000000000000050f050f050f050f0000000000000000000000000000000000000000000000000505050505050505000000000000000000000000000000000000000000000000044cc44cc44cc44cc0000000000000000000000000000000000000000000000004444444444444444
  | 0, 12 => 0x88880000888800000000000000000000000000000000000000000000000000008800880088008800000000000000000000000000000000000000000000000000808080808080808000000000000000000000000000000000000000000000000077777777777777770000000000000000000000000000000000000000000000005f5f5f5f5f5f5f5f00000000000000000000000000000000000000000000000055ff55ff55ff55ff0000000000000000000000000000000000000000000000005555ffff5555ffff00000000000000000000000000000000000000000000000055555555ffffffff
  | 0, 13 => 0xa0a0a0a000000000000000000000000000000000000000000000000000000000a0a00000a0a00000000000000000000000000000000000000000000000000000a000a000a000a0000000000000000000000000000000000000000000000000008a8a8a8a8a8a8a8a00000000000000000000000000000000000000000000000088cc88cc88cc88cc00000000000000000000000000000000000000000000000088aa88aa88aa88aa00000000000000000000000000000000000000000000000088888888888888880000000000000000000000000000000000000000000000008888888800000000
  | 0, 14 => 0xaa00aa00aa00aa00000000000000000000000000000000000000000000000000aa00aa0000000000000000000000000000000000000000000000000000000000aa000000aa000000000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000a2a2a2a2a2a2a2a2000000000000000000000000000000000000000000000000a0f0a0f0a0f0a0f0000000000000000000000000000000000000000000000000a0aaa0aaa0aaa0aa000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0
  | 0, 15 => 0xaaaa0000aa000000000000000000000000000000000000000000000000000000aaaa0000a0a00000000000000000000000000000000000000000000000000000aaaa000088880000000000000000000000000000000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000aaa0aaa0aaa0aaa0000000000000000000000000000000000000000000000000aa88aa88aa88aa88000000000000000000000000000000000000000000000000aa22aa22aa22aa22000000000000000000000000000000000000000000000000aa0aaa0aaa0aaa0a
  | 1, 0 => 0xaaaa8080aaaa8080000000000000000000000000000000000000000000000000aaaa2222aaaa2222000000000000000000000000000000000000000000000000aaaa0a0aaaaa0a0a000000000000000000000000000000000000000000000000aaaa00aaaaaa00aa000000000000000000000000000000000000000000000000aaaa0000ffffffff000000000000000000000000000000000000000000000000aaaa0000ffff0000000000000000000000000000000000000000000000000000aaaa0000aaaaaaaa000000000000000000000000000000000000000000000000aaaa0000aaaa0000
  | 1, 1 => 0xaaaaa0a0a0a0a0a0000000000000000000000000000000000000000000000000aaaaa0a000000000000000000000000000000000000000000000000000000000aaaaa000aaaaa000000000000000000000000000000000000000000000000000aaaa8888aaaa8888000000000000000000000000000000000000000000000000aaaa8888aaaa0000000000000000000000000000000000000000000000000000aaaa888888888888000000000000000000000000000000000000000000000000aaaa888800000000000000000000000000000000000000000000000000000000aaaa8800aaaa8800
  | 1, 2 => 0xaaaaaa88aaaaaa88000000000000000000000000000000000000000000000000aaaaaa00aaaaaa00000000000000000000000000000000000000000000000000aaaaaa00aaaa0000000000000000000000000000000000000000000000000000aaaaaa00aa00aa00000000000000000000000000000000000000000000000000aaaaaa0000000000000000000000000000000000000000000000000000000000aaaaa8a8aaaaa8a8000000000000000000000000000000000000000000000000aaaaa0a0aaaaa0a0000000000000000000000000000000000000000000000000aaaaa0a0aaaa0000
  | 1, 3 => 0xaaaaaaaa88008800000000000000000000000000000000000000000000000000aaaaaaaa80808080000000000000000000000000000000000000000000000000aaaaaaaa22222222000000000000000000000000000000000000000000000000aaaaaaaa0a0a0a0a000000000000000000000000000000000000000000000000aaaaaaaa00aa00aa000000000000000000000000000000000000000000000000aaaaaaaa0000aaaa000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000aaaaaaa0aaaaaaa0
  | 1, 4 => 0xaaaaaaaaaa00aa00000000000000000000000000000000000000000000000000aaaaaaaaaa000000000000000000000000000000000000000000000000000000aaaaaaaaa8a8a8a8000000000000000000000000000000000000000000000000aaaaaaaaa0a0a0a0000000000000000000000000000000000000000000000000aaaaaaaaa0a00000000000000000000000000000000000000000000000000000aaaaaaaaa000a000000000000000000000000000000000000000000000000000aaaaaaaa88888888000000000000000000000000000000000000000000000000aaaaaaaa88880000
  | 1, 5 => 0xaaaaaaaaaaaaffff000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000aaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000aaaaaaaaaaaaa0a0000000000000000000000000000000000000000000000000aaaaaaaaaaaa8888000000000000000000000000000000000000000000000000aaaaaaaaaaaa0000000000000000000000000000000000000000000000000000aaaaaaaaaaa0aaa0000000000000000000000000000000000000000000000000aaaaaaaaaa88aa88
  | 1, 6 => 0xaaaaaaaaffffffff000000000000000000000000000000000000000000000000aaaaaaaaffffaaaa000000000000000000000000000000000000000000000000aaaaaaaaffaaffaa000000000000000000000000000000000000000000000000aaaaaaaafafafafa000000000000000000000000000000000000000000000000aaaaaaaaeeeeeeee000000000000000000000000000000000000000000000000aaaaaaaabbbbbbbb000000000000000000000000000000000000000000000000aaaaaaaaafafafaf000000000000000000000000000000000000000000000000aaaaaaaaaaffaaff
  | 1, 7 => 0xaaaaffff0000ffff000000000000000000000000000000000000000000000000aaaaffff00000000000000000000000000000000000000000000000000000000aaaaffaaaaaaffaa000000000000000000000000000000000000000000000000aaaafafaaaaafafa000000000000000000000000000000000000000000000000aaaaeeeeaaaaeeee000000000000000000000000000000000000000000000000aaaabbbbaaaabbbb000000000000000000000000000000000000000000000000aaaaafafaaaaafaf000000000000000000000000000000000000000000000000aaaaaaffaaaaaaff
  | 1, 8 => 0xafaaafaaafaaafaa000000000000000000000000000000000000000000000000aeaeaeaeaeaeaeae000000000000000000000000000000000000000000000000aaffaaffaaffaaff000000000000000000000000000000000000000000000000aafaaafaaafaaafa000000000000000000000000000000000000000000000000aaeeaaeeaaeeaaee000000000000000000000000000000000000000000000000aaaaffffffffffff000000000000000000000000000000000000000000000000aaaaffffaaaaffff000000000000000000000000000000000000000000000000aaaaffffaaaaaaaa
  | 1, 9 => 0xc0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000c0c0c0c000000000000000000000000000000000000000000000000000000000c0c00000c0c00000000000000000000000000000000000000000000000000000c000c000c000c000000000000000000000000000000000000000000000000000bbbbbbbbbbbbbbbb000000000000000000000000000000000000000000000000bbaabbaabbaabbaa000000000000000000000000000000000000000000000000babababababababa000000000000000000000000000000000000000000000000afafafafafafafaf
  | 1, 10 => 0xcc88cc88cc88cc88000000000000000000000000000000000000000000000000cc00cc00cc00cc00000000000000000000000000000000000000000000000000cc00cc0000000000000000000000000000000000000000000000000000000000cc000000cc000000000000000000000000000000000000000000000000000000c8c8c8c8c8c8c8c8000000000000000000000000000000000000000000000000c4c4c4c4c4c4c4c4000000000000000000000000000000000000000000000000c0f0c0f0c0f0c0f0000000000000000000000000000000000000000000000000c0ccc0ccc0ccc0cc
  | 1, 11 => 0xccccc0c0ccccc0c0000000000000000000000000000000000000000000000000ccccc0c0cccc0000000000000000000000000000000000000000000000000000ccccc0c0c0c0c0c0000000000000000000000000000000000000000000000000cccc8888cccc8888000000000000000000000000000000000000000000000000cccc00cccccc00cc000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000cccc000000000000000000000000000000000000000000000000000000000000ccc0ccc0ccc0ccc0
  | 1, 12 => 0xccccccccc0c0c0c0000000000000000000000000000000000000000000000000ccccccccc0c00000000000000000000000000000000000000000000000000000cccccccc88888888000000000000000000000000000000000000000000000000cccccccc00cc00cc000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000ccccccc0ccccccc0000000000000000000000000000000000000000000000000cccccc00cccccc00000000000000000000000000000000000000000000000000ccccc8c8ccccc8c8
  | 1, 13 => 0xcccccccccccccccc000000000000000000000000000000000000000000000000cccccccccccccc00000000000000000000000000000000000000000000000000ccccccccccccc0c0000000000000000000000000000000000000000000000000cccccccccccc8888000000000000000000000000000000000000000000000000cccccccccccc0000000000000000000000000000000000000000000000000000ccccccccccc0ccc0000000000000000000000000000000000000000000000000cccccccccc00cc00000000000000000000000000000000000000000000000000ccccccccc8c8c8c8
  | 1, 14 => 0xccceccceccceccce000000000000000000000000000000000000000000000000ccccffffccccffff000000000000000000000000000000000000000000000000ccccffccccccffcc000000000000000000000000000000000000000000000000cccccfcfcccccfcf000000000000000000000000000000000000000000000000ccccccccffffffff000000000000000000000000000000000000000000000000ccccccccffccffcc000000000000000000000000000000000000000000000000cccccccccfcfcfcf000000000000000000000000000000000000000000000000ccccccccccccffff
  | 1, 15 => 0xcfcfcfcfcfcfcfcf000000000000000000000000000000000000000000000000cfcecfcecfcecfce000000000000000000000000000000000000000000000000cfcccfcccfcccfcc000000000000000000000000000000000000000000000000cececececececece000000000000000000000000000000000000000000000000cececececccccccc000000000000000000000000000000000000000000000000cececccccececccc000000000000000000000000000000000000000000000000ccffccffccffccff000000000000000000000000000000000000000000000000cceecceecceeccee
  | 2, 0 => 0xeaeac0c0eaeac0c0000000000000000000000000000000000000000000000000eaeaaaaaeaeaaaaa000000000000000000000000000000000000000000000000eaea0000eaea0000000000000000000000000000000000000000000000000000eaaaeaaaeaaaeaaa000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e0000000000000000000000000000000000000000000000000dddddddddddddddd000000000000000000000000000000000000000000000000ddccddccddccddcc000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0
  | 2, 1 => 0xeeaa0000eeaa0000000000000000000000000000000000000000000000000000ee00ee00ee00ee00000000000000000000000000000000000000000000000000ecececececececec000000000000000000000000000000000000000000000000eccceccceccceccc000000000000000000000000000000000000000000000000eaeaeaeaeaeaeaea000000000000000000000000000000000000000000000000eaeaeaeac0c0c0c0000000000000000000000000000000000000000000000000eaeaeaeaaaaaaaaa000000000000000000000000000000000000000000000000eaeaeaea00000000
  | 2, 2 => 0xeecceecccccccccc000000000000000000000000000000000000000000000000eecccccceecccccc000000000000000000000000000000000000000000000000eeaaeeaaeeaaeeaa000000000000000000000000000000000000000000000000eeaaeeaacc00cc00000000000000000000000000000000000000000000000000eeaaeeaaaaaaaaaa000000000000000000000000000000000000000000000000eeaaeeaa00000000000000000000000000000000000000000000000000000000eeaacc00eeaacc00000000000000000000000000000000000000000000000000eeaaaaaaeeaaaaaa
  | 2, 3 => 0xeeeeaaaa00000000000000000000000000000000000000000000000000000000eeee0000eeee0000000000000000000000000000000000000000000000000000eeee0000cccc0000000000000000000000000000000000000000000000000000eeee0000aaaa0000000000000000000000000000000000000000000000000000eeee000000000000000000000000000000000000000000000000000000000000eeeaeeeaeeeaeeea000000000000000000000000000000000000000000000000eeceeeceeeceeece000000000000000000000000000000000000000000000000eecceecceecceecc
  | 2, 4 => 0xeeeecccceeeecccc000000000000000000000000000000000000000000000000eeeecccceecccccc000000000000000000000000000000000000000000000000eeeecccccccccccc000000000000000000000000000000000000000000000000eeeeccccaaaa0000000000000000000000000000000000000000000000000000eeeecccc00000000000000000000000000000000000000000000000000000000eeeeaaaaeeeeaaaa000000000000000000000000000000000000000000000000eeeeaaaacccc0000000000000000000000000000000000000000000000000000eeeeaaaaaaaaaaaa
  | 2, 5 => 0xeeeeeecceeeeeecc000000000000000000000000000000000000000000000000eeeeeecceecceecc000000000000000000000000000000000000000000000000eeeeeecccccccccc000000000000000000000000000000000000000000000000eeeeeeaaeeeeeeaa000000000000000000000000000000000000000000000000eeeeee00eeeeee00000000000000000000000000000000000000000000000000eeeeececeeeeecec000000000000000000000000000000000000000000000000eeeeeaeaeeeeeaea000000000000000000000000000000000000000000000000eeeee0e0eeeee0e0
  | 2, 6 => 0xeeeeeeeeeeaaeeaa000000000000000000000000000000000000000000000000eeeeeeeeee00ee00000000000000000000000000000000000000000000000000eeeeeeeeecececec000000000000000000000000000000000000000000000000eeeeeeeeeaeaeaea000000000000000000000000000000000000000000000000eeeeeeeee0e0e0e0000000000000000000000000000000000000000000000000eeeeeeeecccccccc000000000000000000000000000000000000000000000000eeeeeeeeaaaaaaaa000000000000000000000000000000000000000000000000eeeeeeee00000000
  | 2, 7 => 0xf0000000f0000000000000000000000000000000000000000000000000000000eeeeffffeeeeffff000000000000000000000000000000000000000000000000eeeeeeeeffffffff000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000eeeeeeeeeeeecccc000000000000000000000000000000000000000000000000eeeeeeeeeeeeaaaa000000000000000000000000000000000000000000000000eeeeeeeeeeee0000000000000000000000000000000000000000000000000000eeeeeeeeeecceecc
  | 2, 8 => 0xf0f0a0a0f0f0a0a0000000000000000000000000000000000000000000000000f0f000f0f0f000f0000000000000000000000000000000000000000000000000f0f00000f0f00000000000000000000000000000000000000000000000000000f0f0000000000000000000000000000000000000000000000000000000000000f0c0f0c0f0c0f0c0000000000000000000000000000000000000000000000000f0a0f0a0f0a0f0a0000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000f000f00000000000
  | 2, 9 => 0xf0f0f0f000f000f0000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000f0f0f0c0f0f0f0c0000000000000000000000000000000000000000000000000f0f0f000f0f0f000000000000000000000000000000000000000000000000000f0f0e0e0f0f0e0e0000000000000000000000000000000000000000000000000f0f0c0c0f0f0c0c0000000000000000000000000000000000000000000000000f0f0c0c0f0f00000000000000000000000000000000000000000000000000000f0f0c0c0c0c0c0c0
  | 2, 10 => 0xf0f0f0f0f0f0a0a0000000000000000000000000000000000000000000000000f0f0f0f0f0f00000000000000000000000000000000000000000000000000000f0f0f0f0f0c0f0c0000000000000000000000000000000000000000000000000f0f0f0f0f000f000000000000000000000000000000000000000000000000000f0f0f0f0e0e0e0e0000000000000000000000000000000000000000000000000f0f0f0f0c0c0c0c0000000000000000000000000000000000000000000000000f0f0f0f0c0c00000000000000000000000000000000000000000000000000000f0f0f0f0a0a0a0a0
  | 2, 11 => 0xf0f0f3f3f0f0f3f3000000000000000000000000000000000000000000000000f0f0f0f0ffffffff000000000000000000000000000000000000000000000000f0f0f0f0fff0fff0000000000000000000000000000000000000000000000000f0f0f0f0f3f3f3f3000000000000000000000000000000000000000000000000f0f0f0f0f0f0ffff000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000f0f0f0f0f0f0c0c0
  | 2, 12 => 0xf2f2f2f2f2f2f2f2000000000000000000000000000000000000000000000000f2f2f2f2f0f0f0f0000000000000000000000000000000000000000000000000f2f2f0f0f2f2f0f0000000000000000000000000000000000000000000000000f0fff0fff0fff0ff000000000000000000000000000000000000000000000000f0faf0faf0faf0fa000000000000000000000000000000000000000000000000f0f2f0f2f0f2f0f2000000000000000000000000000000000000000000000000f0f0fffff0f0ffff000000000000000000000000000000000000000000000000f0f0fff0f0f0fff0
  | 2, 13 => 0xfa00fa00fa00fa00000000000000000000000000000000000000000000000000f8f8f8f8f8f8f8f8000000000000000000000000000000000000000000000000f8f0f8f0f8f0f8f0000000000000000000000000000000000000000000000000f5f5f5f5f5f5f5f5000000000000000000000000000000000000000000000000f5f0f5f0f5f0f5f0000000000000000000000000000000000000000000000000f3f3f3f3f3f3f3f3000000000000000000000000000000000000000000000000f3f2f3f2f3f2f3f2000000000000000000000000000000000000000000000000f3f0f3f0f3f0f3f0
  | 2, 14 => 0xfaeafaeafaeafaea000000000000000000000000000000000000000000000000faaafaaafaaafaaa000000000000000000000000000000000000000000000000faaafaaaf000f000000000000000000000000000000000000000000000000000faaafaaaaaaaaaaa000000000000000000000000000000000000000000000000faaafaaa00000000000000000000000000000000000000000000000000000000faaaf000faaaf000000000000000000000000000000000000000000000000000faaaaaaafaaaaaaa000000000000000000000000000000000000000000000000faaa0000faaa0000
  | 2, 15 => 0xfafa0000fafa0000000000000000000000000000000000000000000000000000fafa0000f0f00000000000000000000000000000000000000000000000000000fafa0000aaaa0000000000000000000000000000000000000000000000000000fafa000000000000000000000000000000000000000000000000000000000000faf2faf2faf2faf2000000000000000000000000000000000000000000000000faf0faf0faf0faf0000000000000000000000000000000000000000000000000faf0faf0f0f0f0f0000000000000000000000000000000000000000000000000faf0f0f0faf0f0f0
  | 3, 0 => 0xfafaf0f0aaaa0000000000000000000000000000000000000000000000000000fafaf0f000000000000000000000000000000000000000000000000000000000fafaeaeafafaeaea000000000000000000000000000000000000000000000000fafac8c8fafac8c8000000000000000000000000000000000000000000000000fafaaaaafafaaaaa000000000000000000000000000000000000000000000000fafaaaaaf0f00000000000000000000000000000000000000000000000000000fafaaaaaaaaaaaaa000000000000000000000000000000000000000000000000fafaaaaa00000000
  | 3, 1 => 0xfafafaf0faf0faf0000000000000000000000000000000000000000000000000fafafaf0f0f0f0f0000000000000000000000000000000000000000000000000fafafaaafafafaaa000000000000000000000000000000000000000000000000fafafa00fafafa00000000000000000000000000000000000000000000000000fafaf8f8fafaf8f8000000000000000000000000000000000000000000000000fafaf0f0fafaf0f0000000000000000000000000000000000000000000000000fafaf0f0faf0f0f0000000000000000000000000000000000000000000000000fafaf0f0f0f0f0f0
  | 3, 2 => 0xfafafafafa00fa00000000000000000000000000000000000000000000000000fafafafaf8f8f8f8000000000000000000000000000000000000000000000000fafafafaf0f0f0f0000000000000000000000000000000000000000000000000fafafafaeaeaeaea000000000000000000000000000000000000000000000000fafafafac8c8c8c8000000000000000000000000000000000000000000000000fafafafaaaaaaaaa000000000000000000000000000000000000000000000000fafafafa00000000000000000000000000000000000000000000000000000000fafafaf0fafafaf0
  | 3, 3 => 0xfafafffffafaffff000000000000000000000000000000000000000000000000fafafafaffffffff000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000fafafafafafaf0f0000000000000000000000000000000000000000000000000fafafafafafaaaaa000000000000000000000000000000000000000000000000fafafafafafa0000000000000000000000000000000000000000000000000000fafafafafaf0faf0000000000000000000000000000000000000000000000000fafafafafaaafaaa
  | 3, 4 => 0xfcfc0000fcfc0000000000000000000000000000000000000000000000000000fcf0fcf0fcf0fcf0000000000000000000000000000000000000000000000000fcf0fcf0f0f0f0f0000000000000000000000000000000000000000000000000fcf0f0f0fcf0f0f0000000000000000000000000000000000000000000000000fcccfcccfcccfccc000000000000000000000000000000000000000000000000fcccfccccccccccc000000000000000000000000000000000000000000000000fcccccccfccccccc000000000000000000000000000000000000000000000000fc00fc00fc00fc00
  | 3, 5 => 0xfcfcfcfcfcfcfcfc000000000000000000000000000000000000000000000000fcfcfcfcf0f0f0f0000000000000000000000000000000000000000000000000fcfcfcfccccccccc000000000000000000000000000000000000000000000000fcfcfcfc00000000000000000000000000000000000000000000000000000000fcfcf0f0fcfcf0f0000000000000000000000000000000000000000000000000fcfcf0f0f0f0f0f0000000000000000000000000000000000000000000000000fcfcccccfcfccccc000000000000000000000000000000000000000000000000fcfccccccccccccc
  | 3, 6 => 0xfefecccccccccccc000000000000000000000000000000000000000000000000fefeaaaafefeaaaa000000000000000000000000000000000000000000000000fefe0000fefe0000000000000000000000000000000000000000000000000000fefafefafefafefa000000000000000000000000000000000000000000000000fef0fef0fef0fef0000000000000000000000000000000000000000000000000feeefeeefeeefeee000000000000000000000000000000000000000000000000feccfeccfeccfecc000000000000000000000000000000000000000000000000feaafeaafeaafeaa
  | 3, 7 => 0xfefefefeaaaaaaaa000000000000000000000000000000000000000000000000fefefefe00000000000000000000000000000000000000000000000000000000fefefcfcfefefcfc000000000000000000000000000000000000000000000000fefefafafefefafa000000000000000000000000000000000000000000000000fefef0f0fefef0f0000000000000000000000000000000000000000000000000fefef0f0f0f0f0f0000000000000000000000000000000000000000000000000fefeeeeefefeeeee000000000000000000000000000000000000000000000000fefeccccfefecccc
  | 3, 8 => 0xff000000ff000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000fefefefefefefefe000000000000000000000000000000000000000000000000fefefefefcfcfcfc000000000000000000000000000000000000000000000000fefefefefafafafa000000000000000000000000000000000000000000000000fefefefef0f0f0f0000000000000000000000000000000000000000000000000fefefefeeeeeeeee000000000000000000000000000000000000000000000000fefefefecccccccc
  | 3, 9 => 0xff00ff00ff000000000000000000000000000000000000000000000000000000ff00ff00f000f000000000000000000000000000000000000000000000000000ff00ff00cc00cc00000000000000000000000000000000000000000000000000ff00ff00aa00aa00000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000ff00f000ff00f000000000000000000000000000000000000000000000000000ff00cc00ff00cc00000000000000000000000000000000000000000000000000ff00aa00ff00aa00
  | 3, 10 => 0xff0aff0aff0aff0a000000000000000000000000000000000000000000000000ff00ffffff00ffff000000000000000000000000000000000000000000000000ff00ff00ffffffff000000000000000000000000000000000000000000000000ff00ff00ff00ffff000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ff00ff00ff00f000000000000000000000000000000000000000000000000000ff00ff00ff00cc00000000000000000000000000000000000000000000000000ff00ff00ff00aa00
  | 3, 11 => 0xffaa000000000000000000000000000000000000000000000000000000000000ffa0ffa0ffa0ffa0000000000000000000000000000000000000000000000000ff88ff88ff88ff88000000000000000000000000000000000000000000000000ff80ff80ff80ff80000000000000000000000000000000000000000000000000ff55ff55ff55ff55000000000000000000000000000000000000000000000000ff33ff33ff33ff33000000000000000000000000000000000000000000000000ff22ff22ff22ff22000000000000000000000000000000000000000000000000ff0fff0fff0fff0f
  | 3, 12 => 0xffaacc88ffaacc88000000000000000000000000000000000000000000000000ffaaaaaaffaaaaaa000000000000000000000000000000000000000000000000ffaaaaaaff000000000000000000000000000000000000000000000000000000ffaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaaaaa00000000000000000000000000000000000000000000000000000000ffaa0000ffaa0000000000000000000000000000000000000000000000000000ffaa0000ff000000000000000000000000000000000000000000000000000000ffaa0000aaaa0000
  | 3, 13 => 0xffaaff88ffaaff88000000000000000000000000000000000000000000000000ffaaff00ffaaff00000000000000000000000000000000000000000000000000ffaaff00ff00ff00000000000000000000000000000000000000000000000000ffaaff00aaaa0000000000000000000000000000000000000000000000000000ffaaff0000000000000000000000000000000000000000000000000000000000ffaafaaaffaafaaa000000000000000000000000000000000000000000000000ffaaf0a0ffaaf0a0000000000000000000000000000000000000000000000000ffaaeeaaffaaeeaa
  | 3, 14 => 0xffaaffaaff00ff00000000000000000000000000000000000000000000000000ffaaffaafaaafaaa000000000000000000000000000000000000000000000000ffaaffaaf0a0f0a0000000000000000000000000000000000000000000000000ffaaffaaeeaaeeaa000000000000000000000000000000000000000000000000ffaaffaacc88cc88000000000000000000000000000000000000000000000000ffaaffaaaaaaaaaa000000000000000000000000000000000000000000000000ffaaffaa00000000000000000000000000000000000000000000000000000000ffaaffa0ffaaffa0
  | 3, 15 => 0xffaaffffffaaffff000000000000000000000000000000000000000000000000ffaaffaaffffffff000000000000000000000000000000000000000000000000ffaaffaaffaaffaa000000000000000000000000000000000000000000000000ffaaffaaffaaff00000000000000000000000000000000000000000000000000ffaaffaaffaaaaaa000000000000000000000000000000000000000000000000ffaaffaaffaa0000000000000000000000000000000000000000000000000000ffaaffaaffa0ffa0000000000000000000000000000000000000000000000000ffaaffaaff88ff88
  | 4, 0 => 0xffccf0c0ffccf0c0000000000000000000000000000000000000000000000000ffcceeccffcceecc000000000000000000000000000000000000000000000000ffccccccffcccccc000000000000000000000000000000000000000000000000ffcccccccccccccc000000000000000000000000000000000000000000000000ffcc0000ffcc0000000000000000000000000000000000000000000000000000ffc0ffc0ffc0ffc0000000000000000000000000000000000000000000000000ffc0ffc0ff00ff00000000000000000000000000000000000000000000000000ffc0ff00ffc0ff00
  | 4, 1 => 0xffccffcceecceecc000000000000000000000000000000000000000000000000ffccffcccccccccc000000000000000000000000000000000000000000000000ffccffcc00000000000000000000000000000000000000000000000000000000ffccffc0ffccffc0000000000000000000000000000000000000000000000000ffccffc0ffc0ffc0000000000000000000000000000000000000000000000000ffccff00ffccff00000000000000000000000000000000000000000000000000ffccff00ff00ff00000000000000000000000000000000000000000000000000ffccfcccffccfccc
  | 4, 2 => 0xffccffccffccffcc000000000000000000000000000000000000000000000000ffccffccffccff00000000000000000000000000000000000000000000000000ffccffccffcccccc000000000000000000000000000000000000000000000000ffccffccffcc0000000000000000000000000000000000000000000000000000ffccffccffc0ffc0000000000000000000000000000000000000000000000000ffccffccff00ff00000000000000000000000000000000000000000000000000ffccffccfcccfccc000000000000000000000000000000000000000000000000ffccffccf0c0f0c0
  | 4, 3 => 0xffeeeeeeffeeeeee000000000000000000000000000000000000000000000000ffeeccccffeecccc000000000000000000000000000000000000000000000000ffeeccccffcccccc000000000000000000000000000000000000000000000000ffeecccccccccccc000000000000000000000000000000000000000000000000ffeeaaaaffeeaaaa000000000000000000000000000000000000000000000000ffee0000ffee0000000000000000000000000000000000000000000000000000ffeaffeaffeaffea000000000000000000000000000000000000000000000000ffceffceffceffce
  | 4, 4 => 0xffeeffeeaaaaaaaa000000000000000000000000000000000000000000000000ffeeffee00000000000000000000000000000000000000000000000000000000ffeeffccffeeffcc000000000000000000000000000000000000000000000000ffeeffccffccffcc000000000000000000000000000000000000000000000000ffeeffcccccccccc000000000000000000000000000000000000000000000000ffeeffaaffeeffaa000000000000000000000000000000000000000000000000ffeeff00ffeeff00000000000000000000000000000000000000000000000000ffeeff00ff00ff00
  | 4, 5 => 0xfff0ccc0fff0ccc0000000000000000000000000000000000000000000000000fff00000fff00000000000000000000000000000000000000000000000000000ffeeffeeffeeffee000000000000000000000000000000000000000000000000ffeeffeeffccffcc000000000000000000000000000000000000000000000000ffeeffeeffaaffaa000000000000000000000000000000000000000000000000ffeeffeeff00ff00000000000000000000000000000000000000000000000000ffeeffeeeeeeeeee000000000000000000000000000000000000000000000000ffeeffeecccccccc
  | 4, 6 => 0xfff0ffc0fff0ffc0000000000000000000000000000000000000000000000000fff0ffc0ffc0ffc0000000000000000000000000000000000000000000000000fff0ff00fff0ff00000000000000000000000000000000000000000000000000fff0ff00ff00ff00000000000000000000000000000000000000000000000000fff0fcf0fff0fcf0000000000000000000000000000000000000000000000000fff0faf0fff0faf0000000000000000000000000000000000000000000000000fff0f0f0fff0f0f0000000000000000000000000000000000000000000000000fff0f0f0f0f0f0f0
  | 4, 7 => 0xfff0fff0fff00000000000000000000000000000000000000000000000000000fff0fff0ffc0ffc0000000000000000000000000000000000000000000000000fff0fff0ff00ff00000000000000000000000000000000000000000000000000fff0fff0fcf0fcf0000000000000000000000000000000000000000000000000fff0fff0faf0faf0000000000000000000000000000000000000000000000000fff0fff0f0f0f0f0000000000000000000000000000000000000000000000000fff0fff0ccc0ccc0000000000000000000000000000000000000000000000000fff0fff000000000
  | 4, 8 => 0xfffaf0f0fff0f0f0000000000000000000000000000000000000000000000000fffaf0f0f0f0f0f0000000000000000000000000000000000000000000000000fffaaaaafffaaaaa000000000000000000000000000000000000000000000000fffa0000fffa0000000000000000000000000000000000000000000000000000fff2fff2fff2fff2000000000000000000000000000000000000000000000000fff0fff0fff0fff0000000000000000000000000000000000000000000000000fff0fff0fff0ff00000000000000000000000000000000000000000000000000fff0fff0fff0f0f0
  | 4, 9 => 0xfffafff0fffafff0000000000000000000000000000000000000000000000000fffafff0fff0fff0000000000000000000000000000000000000000000000000fffafff0f0f0f0f0000000000000000000000000000000000000000000000000fffaffaafffaffaa000000000000000000000000000000000000000000000000fffaff00fffaff00000000000000000000000000000000000000000000000000fffaff00ff00ff00000000000000000000000000000000000000000000000000fffafafafffafafa000000000000000000000000000000000000000000000000fffaf0f0fffaf0f0
  | 4, 10 => 0xfffafffafffafffa000000000000000000000000000000000000000000000000fffafffafff0fff0000000000000000000000000000000000000000000000000fffafffaffaaffaa000000000000000000000000000000000000000000000000fffafffaff00ff00000000000000000000000000000000000000000000000000fffafffafafafafa000000000000000000000000000000000000000000000000fffafffaf0f0f0f0000000000000000000000000000000000000000000000000fffafffaaaaaaaaa000000000000000000000000000000000000000000000000fffafffa00000000
  | 4, 11 => 0xffff0000f0f00000000000000000000000000000000000000000000000000000ffff0000cccc0000000000000000000000000000000000000000000000000000ffff0000aaaa0000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffefffefffefffe000000000000000000000000000000000000000000000000fffefffe00000000000000000000000000000000000000000000000000000000fffe0000fffe0000000000000000000000000000000000000000000000000000fffcfffcfffcfffc
  | 4, 12 => 0xffff3333ffff3333000000000000000000000000000000000000000000000000ffff0f0fffff0f0f000000000000000000000000000000000000000000000000ffff00ffffff00ff000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffff0000fff00000000000000000000000000000000000000000000000000000ffff0000ffcc0000000000000000000000000000000000000000000000000000ffff0000ff000000
  | 4, 13 => 0xffffaaaaffff0000000000000000000000000000000000000000000000000000ffffaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffaaaa00000000000000000000000000000000000000000000000000000000ffffaa00ffffaa00000000000000000000000000000000000000000000000000ffffaa00ffff0000000000000000000000000000000000000000000000000000ffffa0a0ffffa0a0000000000000000000000000000000000000000000000000ffff8888ffff8888000000000000000000000000000000000000000000000000ffff5555ffff5555
  | 4, 14 => 0xffffccccffff0000000000000000000000000000000000000000000000000000ffffcccccccccccc000000000000000000000000000000000000000000000000ffffcccc00000000000000000000000000000000000000000000000000000000ffffcc00ffffcc00000000000000000000000000000000000000000000000000ffffcc00ffff0000000000000000000000000000000000000000000000000000ffffc0c0ffffc0c0000000000000000000000000000000000000000000000000ffffc0c0ffff0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaa
  | 4, 15 => 0xfffff0f0fffff0f0000000000000000000000000000000000000000000000000fffff0f0ffff0000000000000000000000000000000000000000000000000000fffff0f0f0f0f0f0000000000000000000000000000000000000000000000000fffff0f000000000000000000000000000000000000000000000000000000000fffff000fffff000000000000000000000000000000000000000000000000000fffff000ffff0000000000000000000000000000000000000000000000000000ffffeeeeffffeeee000000000000000000000000000000000000000000000000ffffccccffffcccc
  | 5, 0 => 0xffffffcc00000000000000000000000000000000000000000000000000000000ffffffaaffffffaa000000000000000000000000000000000000000000000000ffffff00ffffff00000000000000000000000000000000000000000000000000ffffff00ffff0000000000000000000000000000000000000000000000000000ffffff00ff00ff00000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000fffffcfcfffffcfc000000000000000000000000000000000000000000000000fffffafafffffafa
  | 5, 1 => 0xffffffff33333333000000000000000000000000000000000000000000000000ffffffff0f0f0f0f000000000000000000000000000000000000000000000000ffffffff00ff00ff000000000000000000000000000000000000000000000000ffffffff0000ffff000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fffffff0fffffff0000000000000000000000000000000000000000000000000fffffff000000000000000000000000000000000000000000000000000000000ffffffccffffffcc
  | 5, 2 => 0xffffffffc0c00000000000000000000000000000000000000000000000000000ffffffffaaaaaaaa000000000000000000000000000000000000000000000000ffffffffaaaa0000000000000000000000000000000000000000000000000000ffffffffaa00aa00000000000000000000000000000000000000000000000000ffffffffaa000000000000000000000000000000000000000000000000000000ffffffffa0a0a0a0000000000000000000000000000000000000000000000000ffffffff88888888000000000000000000000000000000000000000000000000ffffffff55555555
  | 5, 3 => 0xfffffffff000f000000000000000000000000000000000000000000000000000fffffffff0000000000000000000000000000000000000000000000000000000ffffffffeeeeeeee000000000000000000000000000000000000000000000000ffffffffcccccccc000000000000000000000000000000000000000000000000ffffffffcccc0000000000000000000000000000000000000000000000000000ffffffffcc00cc00000000000000000000000000000000000000000000000000ffffffffcc000000000000000000000000000000000000000000000000000000ffffffffc0c0c0c0
  | 5, 4 => 0xffffffffffccffcc000000000000000000000000000000000000000000000000ffffffffffaaffaa000000000000000000000000000000000000000000000000ffffffffff00ff00000000000000000000000000000000000000000000000000ffffffffff000000000000000000000000000000000000000000000000000000fffffffffcfcfcfc000000000000000000000000000000000000000000000000fffffffffafafafa000000000000000000000000000000000000000000000000fffffffff0f0f0f0000000000000000000000000000000000000000000000000fffffffff0f00000
  | 5, 5 => 0xffffffffffffff00000000000000000000000000000000000000000000000000fffffffffffff0f0000000000000000000000000000000000000000000000000ffffffffffffcccc000000000000000000000000000000000000000000000000ffffffffffffaaaa000000000000000000000000000000000000000000000000ffffffffffff0000000000000000000000000000000000000000000000000000fffffffffff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x98e5a808e8b966023
  | 3, 0, 0 => 0xa2e63809c24a2e63809c34a0e14568ae4a2e63809bf4a2e5990a174a2e638d93c4a2e63809c44a2e63809c1498e5a74ccf4a2e63809bc4a262e85cae4a2e6393a174a2e63809b94a2e63809b54a2e6390a18498642834ae4
  | 3, 0, 1 => 0xa1e4280cae4a2e63809bb4a0e3f3bcae498e5a74d4349723f85cae4a2e6393a244a2e5974cd84a2e6396e024a2e6390e174a2e63809bd498e5a90a174a2e63809be4a2e63809b64a2e63809b84a2e6390a244a2e5974d434
  | 3, 0, 2 => 0x98e5a74cd84a2e5974ccf4a2e6382d9d4a2e63809c0497242850ae4a2e63809c5498a3885cae4
  | 4, 0, 0 => 0xa2e6390a174c968b98e4285d8a5a2e638b61769968b98e2474d5a5a2e6374d8a39d68b98e4e7b4ef5a2e63809913bd68b98e4285de25a2e63902172b968b98e02569315aa65c74d883bd68b98e17698ae5a2e6390a1720168b98e5790a175a92637b95a3bd6a4a15e6568ef5
  | 4, 0, 1 => 0x98e5a85dd356968b98dd3714cf5a2e8890a032b968b98e427753c5a2e6374d5a3ed6a4a15fd568ef5a2e6385da64f168b98e4285d775a2e63809a92b968b98dd36eccf5a726374d5a48d68b98e4285c8c5a2e638815a3bd68b98e02569225a2e63871d356968b98e025393c5
  | 4, 0, 2 => 0xa5a6390a1726568b98dd363cef5a2e6374dc033d68b98e4e74cef5a2e7090a1720168b98e4285ca15a2e6374d9d34968b98e02714cf5a2e6390a172dd68b98e4674cef5a2e6374d883bd68b98e4285d925a2e6390a172a568b98e3e85cae5a2e63809c556968b98e4285d305
  | 4, 0, 3 => 0xa2e6374d623bd68b98e4285c915a2e637719d3bd68b98e2d8095a5a2e63906172b968b98e026b0ae5a2e63809ab2b968b98e02714ef5a9285908ef2b968b98e02674ef5a2e6b7dd5a3bd68b98e17674d85a2e6390a1746968b98e5190a175a2e6390a174796898b9d33bcae5
  | 4, 0, 4 => 0xa2e6190a172b968b98e4285df75a2e6390a2d80968b98e4285ca85a2e6390a1729168b98e025693c5a2e5974d5a3bd68798e4285cae5a2e6382d5a2b968b98e4285d915a2e6374d5a49968b98e4285ca75a2e6385ded56968b98e4289e175a2e6395e1780968b98a4285cae5
  | 4, 0, 5 => 0xa2e637b55a49568b98dd36d4cf5a2e6390a024f168b9664274cef5a2e6390a1711968b98e4289a175a1e0374d5a2b96a9a0dfd568ef5a2e637715a4f168b98e0260cef5a2e638099d36968b98dd35692e5a2e63809454f16a5a11fd568ef5a2e6374dba3bd68b98e5b90a175
  | 4, 0, 6 => 0xaa65c90a172b968b98e5090a175a2e6374db933d68b98e4285d225a2e6391dd33bd68b98e42840ae5a2e63809af42d68b98e4285d155a2e6374d5a3f968b98e4285cc15a2e6390a132b968b98e4285de65a2e63935d33bd6a9971d3569255a2e6374d5a3f168b98e4285d315
  | 4, 0, 7 => 0xa2e63809d371568b98e426c59d5a2e63809c567568b98dd36f0cf5a92858c4ef2b968b98e4274cfc5a9684908ef2b968b98e177655a5a2e6390a1725965c851d3568ae5a2e6390a1742d68b98e025fcef5a2e63909a326568b98e026bc995a2e6385da620168b98e4286e175
  | 4, 0, 8 => 0xa2e6374d5a4b568b98e427f5185a2e638095a49d68b98e02715af5a2e63909a367568b98e026bd9d5a2e6390a177b968b98e4590a175aa683908ef2b968b98e42854ae5a2e6374d484f168b98e4285c995a9e6390a0d2b968b98e5b74d435a96847c95a3bd68b98e5690a175
  | 4, 0, 9 => 0xa2e639124285d6a4a1605568ae5aa2638e2172b968b98dd3638ef5a2e63809a72b968b98e428b5435a2e6374d5249d68b98e4285dc55971cf558ef2b968b98dd3654df5a2e6390a1767568b98e42830ae5a2e63909fd68d68b9fdd35f8ef5a2e63809fd6bd68b98e1774d675
  | 4, 0, 10 => 0xa2e6374d893bd68b98e4268cae5a2e63809af2b968b98dd3704cf59860d74d5a2b968b98dd35a4ef5a2e63809953bd65c73d5a3acae5a96848e8ef2b968ba15e1568ef5a2e6374d5a49568b98e026b4ae5a2e637f57a46168b98e426c4ae5a2e63809c52b968b98e4285dfd5
  | 4, 0, 11 => 0xa2e63861d356968b98e428b47a5a2e638d8ef2b968b98dd3569195a2e6390a2585d663969d3568ef5a2e63909d349568ba2a2e85cae5aa65c7b55a3bd68b98e42858ae5a2e6390a172b968b98dd3710cf5a2e6385dfd5e968b98e4275cef5a2e63809ae2b968b98e4250d3c5
  | 4, 0, 12 => 0xa2e6393e4285d69398dee568ef5a2e63909a34f168b98e026bd3c5a2e6374d5a3e968b98e4286a175a2e6374db756968b98dd35ecef5a2e6374dbf33d68b98e4285df15a2e6390a2d85d68b98e4285d835a2e63809c54f16a198dd3618ef5a2e638099d4f169598ded568ef5
  | 4, 0, 13 => 0xa2e6395e173616a498e4285cae5a2e6385dd362168b98dd3594ef5a2e6390dd33bd68b98e02569325a2e6396dd336168b98e176ccae5a2e6390a1705968b98e4285d3c5a2e63909b268d68ba15e5568ef598e5a909d33bd68b98e4285df25a2e638099d38d68b98dd3715435
  | 4, 0, 14 => 0xa2e6374d663bd68b98e177799d5a2e638de172b968b98e4285c985a2e6390a170d168b98dd34f1005a2e637b55a3bd68ba124285cae5a2e639295a3bd68b98e57808ef5a2e6374dc233d68b98dd370ccf5a928585d5a2b968b98e2f85cae5a2e6390a175fd68998e4285cae5
  | 4, 0, 15 => 0xa2e6374db633d68b98dd3621255a2e63909ed3bd68b98dd36e0cf59723f74cef2b968b98e02569305a2e6374d9d37568b98e3c85cae5a2e6385db34f168b98e178099d5a2e6390a2c85d68b98e3985cae5a2e638098a3bd68b98e5785c7b5a2e638fe172b96a5a120e568ae5
  | 4, 1, 0 => 0xa2e6f7b55a3bd68b98dd35293250028b98e0271528b9661774d5a5a2e638ce172b968b98dd3568f75a2e6390a1706168b98e4285d275a2e6385da645568b98e025691e5a2e6390a082b968b98e1774d625a2e6390a1765568b98e4285c975a2e6390a171f168b98dd36f8cf5
  | 4, 1, 1 => 0xa2e6390a142b968b98e1d74d5a5a2e6390a172a968b98dd36f4cf5a2e6388dd356968b98e40854ae5a2e63909d33dd68b98e17698995a2e6390a112b96628e1d33bcae5a2e6374dc536168b98e4285c1d5a2e63809923bd68b98e247b55a5a2e847dd5a3bd6a598deb568ef5
  | 4, 1, 2 => 0xa2e6395e4268d68b98e026bc805a2e6390a175d96a9a0e17568ae5a2e63866026bd68b9e1d35691d5a2e6396dd333d6a598dec568ef5a2e63909a35d968b98e177f5a65a2e6374d673bd68b98e176d1a65a2e63962022b96a5a1217568ae5a2e6385da667568b98e4281cae5
  | 4, 1, 3 => 0x28b98ded620ef5a2e6390a1985d68b98e4268c805
  | 5, 0, 0 => 0xa2e63815d35693c6a2e6385dd3568996a2e6374d5a3bca06a2e6386602568ef6a2e63839f274d5a6a9e63835d3568ae6a2e637f5d3698ef6a2e63909d3388ae6a2e6374d80568ef6a2e6374d9f568ef6a2e6374d5a3bc806a2e6395dd3568ef6a2e6374d5a3bc3a6a2e6390a2d85cef6a2e6374d5a4f0656a2e6374d5a3bca36
  | 5, 0, 1 => 0xa2e6385da6358ae6a2e6374d793bc996a2e63789d3568ef6a2e6390976504ef6a726374d5a4c4e36a2e6385dc9568ae60028b98e17698ae5aa68374d5a3bcae6a2e6374d5a3bcc96a2e6374d9d569186a2e63855d3568ae60028b98e4285c8050028b98e5790a175a766374d5a4c0ef6a2e6374d5a4a4df6a2e6385dd32b8246
  | 5, 0, 2 => 0xa2e637f5d3569186a2e63909d35d8ef6a2e6374d003bcae6a2e6374d5a3bcc36a2e638095a3bc806a2e6374d5a4a4ef6a966372d5a3bcae6a2e6374da36755a6a2e6374d5a3bcc66a5a6374d91568ef6a2e63839d35693c6a2e6374d9d50cef6a2e637edcf568ef6a2e6395dd33bccf6a2e6385dee74d5a6a2e638095a38cae6
  | 5, 0, 3 => 0xa2e6374d8a568ef6a2e6374d5238cae6a2e63831d3568ae6a2e6374d5a484ef6a2e63909413bc806a2e6395e42504ef6a2e637f5d368d5a6a2e7f74d454f0ef6a2e6390a1771cae6a2e6374d96568ef6a2e6374d5a470ef6a2e63908ef2b84e6a2e7f8b9d33bcae6a2e637b95a3bc756a2e6374d5a3bc9b6a2e6374da2568ae6
  | 5, 0, 4 => 0xa2e6395e4274cef6a2e6374d5a49c6760028b90a172b8145a2e6374d5a4c8ef6a2e638b5d3569436a2e8585dc7568ae6a2e638c1d33bcae6a2e6385dd37155a6a2e6374d533bcae6a2e6374d523bc806a9263815d3568ae6a2e6374d90568ef6a2e6374d5a480ef6a2e63909d32b8206a2e6385dd36755a6a2e6390a174f0ef6
  | 5, 0, 5 => 0xa2e637f5db568ef6a2e6385dd3674cf6a2e6374d5a3bcbd6a2e6385dfd74d5a6a2e6378dd3568ef6a2e6374d8a3bccf6a2e6374d5a3bc736a2e6374cef2b85b6a7263835d3568ae6a2e6390a1774c996a2e6374d5a418ef6a2e6374d5a3f0ae6a2e63909ce3bcae6a2e6374da63bcae6a2e7f74d7f568ef6a2e63909d33bc806
  | 5, 0, 6 => 0xa2e6395dd33bc706a2e6374d77568ef6a2e6390a172b8176a2e6374d5a3bc366a2e637b95a3bc776a2e6374d5a4c0cf6a2e6374d8a514ef6a2e63909e274cef6a2e6374d883bc7c6a2e6374db1568ae6a2e6390a17368ae6a2e6374d5a4f1026a2e63901d33bcae6a2e63785d3568ef6a2e6374d5a3bcba6a2e6374d5a3bc8c6
  | 5, 0, 7 => 0xa4a6374d5a3bc996a2e6374d5a494996a2e63909a03bcae6a2e84839d3568ae6a2e6374d5a460ae6a2e6b74d5a3bcae6a2e6374dc2568ef6a2e85789d3568ef6a2e6374dc3568ef6a2e638ea0e74cae6a2e6377dd3568ef6a866374d4e4f0ef6a9663909cb3bcae6a2e637415a3bcae6a2e6390a123bcae6a2e6374d5a4f0206
  | 5, 0, 8 => 0xa2e6385dda568ae6a2e6374d5a3bcb96a2e6385dde568ae6a966372d5a4f0ef6a2e63909d34c8ef6a2e6375dd3568ef6a2e6374d7a3bc806a2e6390a1774d9d6a2e638a5d3568ef6a726374d5a38c996a2e63909d3628ef6a2e6374d5a50d3c6a2e637a5d3568ef6a2e6374da3568ae6a2e6374d5a3bc926a96637c9cb568ef6
  | 5, 0, 9 => 0xa2e6374d583bcae6a2e6f74d5a3bc806a2e6374d5a458ae6a2e6385dd3674706a2e63909d33bc8c6a2e6374d8a3bc706a2e637e5d3568ef6a2e6374d4b3bcae6a2e637f55a3bc776a2e6385dd3568ae6a2e6390a177f5d36a2e637495a3bcae6a2e8398dfd568ef6a2e6374d5a3bc3c6aa65c73d5a3bcae6a2e7174d5a3bcae6
  | 5, 0, 10 => 0xa2e6374d5a4c0ef6a2e638961774d5a6a2e6374d534f0ef6a2e6374d5a3bcca6a2e6395dd3508ef6a2e6390a172b8996a2e6374d5a3bc9e6a2e6374d5a3bc236a2e63859d3568ae6a2e6374d793bcae6a2e6374d5a478cf6a926374d5a3bc806a2e6374cef2b8256a2e637f56f568ef6a2e637f5cc568ef6a2e8074d7f568ef6
  | 5, 0, 11 => 0xa2e638e9d33bc806a2e6374d92568ef6a2e6373d5a3bc996a2e6374da64f0ef6a2e6374db8568ef60028b98dd3714cf5a2e6385e02568ae6a2e6374d5a3bca96a2e6374d87568ef6a2e6374d5a3bc9a6a2e638b5d35687a6a2e63909d3460ae6a726374d9d568e36a2e6374d673bc526a2e6374d5a3bcb16a2e63909a3504ae6
  | 5, 0, 12 => 0xa2e638b61774d5a60028b98dd3620ef5a2e6374d5a3bcbe6a2e6374d5a3bcb76a72637f5d3568e36a2e6385dd360d5a6a2e8a98e4285cae6a2e63971d3569256a2e6374d5a3bc866a2e6374d563acae6a2e6385d5a438ae6a2e63909d368cae6a2e8474d5a3bc806a2e63809d36bcae6a2e6374d5a374ae6a2e6374d5a45c996
  | 5, 0, 13 => 0xa2e637fdd3568ef6a2e6390a17674ae6a96638e9cb3bcae6a2e6374d5a4f1186a2e7874d5a368806a2e6385dd3548ae6a2e6374d923bccf6a2e6374d5a3bcb56a2e638015a3bcae6a2e639099d5bcef6a2e6374d5a4e0ef6a2e6374db6568ef6a2e6390a17504ae6a2e6385df174d5a6a968b98dee568ef6a2e6374d5a3bcc26
  | 5, 0, 14 => 0xa5a6374d5a3bc996a2e6374d5a3bc846a2e6374d98568ef6a2e6374da35693c6a2e6374d563bcaa6a2e7074d5a3bc806a2e63885d3568ef6a2e6374d4a3bc806a2e6c74d5a3bc806a2e6386a1774d5a6a2e63909fd3bc776a2e6390a1774cae6a968472d5a3bcae6a2e6374dbe568ef6a5e6374d5a3bcae6a2e6374d5a3bca16
  | 5, 0, 15 => 0xa2e70789d3568ef6a2e638f9d33bcae6a2e639724285cae6a2e63945d3568ef6a2e63909d34c0ef6a2e6374d5a478ef6a2e6374d5a3bc7e6a2e6385df274d5a6a2e6390a177f4ae6a2e6374d5a43cef6a2e638c60574cae6a2e6374d7a460ae6a2e6374d5a4f07a6a2e6373d9d568ef6a2e63795d3568ef6a2e6374d783bcae6
  | 5, 1, 0 => 0xa2e639263174cef6a2e6374d5a494ae6a2e6374d4b4f0ef6a2e6374d5a3bc7d6a2e6385dd35693c6a2e637f5cf568ef6a2e6390a176bcae6a2e637f1d3568ef6a2e6374db268d5a6a2e6a74d5a3bc806a2e63909d3648ef698dd3568ef2645e6a2e6390a17808ae6a2e63909d33bca96a2e637add3568ef6a2e6374d5a468ef6
  | 5, 1, 1 => 0xa2e63961d333cae6a2e637f57a3bc776a2e6385dd35e8ae6a2e63791d3568ef6a2e6374d9c568ef6a2e6374d523bca16a2e6390a17834ae6a2e6374d5a3bc486a2e6374db0568ef6a2e6374d5a3acaa6a2e6374d5a3f0346a2e6390a2d85dd36a2e63909d33bcb76a726374d5a38cae6a2e86789d3568ef6a2e6374d5a3e0ef6
  | 5, 1, 2 => 0xa2e7774d5a368ae60028b98e4285c5f5a2e6374d5a3bc2f6a2e6385d5a4f10e6a5a63909d33bc996a2e639096f3bcae6a2e70909d33bc806a2e7874d5a3688c6a2e6374d67568ef6a2e6374d5a3d4ae6a2e6374d86568ef6a2e6374cef310246a2e8398e423bcae6a2e6374d5a48cef6a2e63909d33bca160028b98e02674ef5
  | 5, 1, 3 => 0xa2e6373d5a3bcae6a2e637dd5a3bc766a2e638edd33bcae6a2e7898e4285cae6a2e6387dd3568ef6a2e6374d9d3bcd86a2e6385dd35fd5a6a2e7874d5a478ef6a2e63909d3468ef6a2e6374d883bc806a2e639464274cef6a2e6374d5a37c916a2e637c1d3568ef6a926385dd3568ae6a2e63909d3478ef6a2e6374d4a3bc8c6
  | 5, 1, 4 => 0xa2e6374d563bc806a2e638c5d33bc806a7263909d338cae6a2e6374d5a378ae6a2e6274d5a3bcae6a2e638ea1774cae6a2e6374d5a3bc7f6a2e6374dbd568ef6a2e6374daf33c806a2e6374d5a3bc916a2e8598e4285cae6a2e6374d5a2b8596a2e6374d5a45cae6a726374d5238cae6a2e6374d5a3bc876a2e6390a1774d3c6
  | 5, 1, 5 => 0xa2e6374d5a0801d6a2e637b1d3568ef6a2e6374d91568ef6a2e6390a2d85cae6a2e637b55a3bc996a9a637c5d3568ef6a2e6374d5a3bca76a2e6374d5a39c806a2e6385dd3568346a2e63889d3568ef6a2e6374d5a474ef6a2e6389dd3568ef6a868b98e4285cae6a2e8485dd3568ae6a866374d4e39cae6a2e6374d953bc6f6
  | 5, 1, 6 => 0xa2e6374d5a3f4ae6a2e637a1d3568ef6a726374d5a4f0e36a2e6385dd3528ae6a2e6374d5a4c4cf6a2e6385da6568ae6a2e63905d33bcae6a2e6374d513bcae6a2e6374d5a3bca46a2e6374d5a3c8ae6a2e6390a17568806a2e6395e4285d5a6a2e6374d5a3bc376a2e6374d5a3bc956a1e6374d5a3bcae6a2e6374d5a3c0ae6
  | 5, 1, 7 => 0xa2e6374d5a2b8226a2e6374d5a430ae6a2e6374d9d3bc7b6a2e6374d5a3bc9f6a2e6396dd3568ef6a2e7880dd3568ae6a2e6374d5a3bc4a6a2e6174d5a3bcae6a2e6374d913bccf6aa65c74d5a3bc996a2e63879d3568ef6a2e6374d5a3ac806a2e637ddd3568ef6a2e6374d5a3c4ae60028b98e025693c5a2e6374d5a3bca86
  | 5, 1, 8 => 0xa2e637b5d3568ef6a2e8573d5a3bcae6a2e637b9c7568ef6a2e6374d5a3bc1f6a2e6374d85568ef6a2e62909d33bcae6a2e6374d9d568e86a2e637edd3568ef6a2e85799c7568ef6a566374d5a3bc996a2e63909d33bc916a2e6374d4d3bcae6a2e63909cf3bcae6a7a6374d5a3bcae6a2e638b21774d5a6a2e6374d5a4b0ef6
  | 5, 1, 9 => 0xa2e6374d4e4f0cf6a2e6374d5a3bcc46a2e63909d3644ef6a2e6374daf50cae6a2e63815d3568806a4e6374d5a3bcae6a5a637c5d3568ef6a2e6374d5a36cae6a666374d5a3bcae6a2e6374cef264246a2e63909d33bca76a2e638b5d3568696a5a8b98e4285cae6a2e6374d5a4f0d86a2e6390a174f0ae6a2e6374d5a4e8ef6
  | 5, 1, 10 => 0xa2e6385dd35687c6a2e63839d3568806a2e6374d5a490ef6a2e7898dd3569326a2e6374d5a3bc8d6a2e6374d5a3bc896a2e63909d33bca46a2e6374d84568ef6a2e63971ed568ef6a2e6374d5a4f0e56a2e6374d5a488cf6aa65c74d9d568ef6a2e6373d5a4f0ef6a2e6374d5a3bc466a2e638094e3bcae6a2e63899d3568ef6
  | 5, 1, 11 => 0xa2e6374d5a404ae6a2e6374d603bcae6a2e6396e4274cef6a2e6374da933cae6aa65c7f5d3568ef6a2e6374d5a4f0ff6a2e63821d3568ae6a2e6374d5a4c4ef6a2e8571d5a3bc966a2e6390a1772cae6a2e63909f774cef6a2e6385dd36555a6a2e6385d5a454d66a726374d5a4c0ef6a2e6385dd3568976a2e6374d71568ef6
  | 5, 1, 12 => 0xaa68274d5a3bcae6a2e6385dd3568186a2e6385da63bcae6a2e6374d5a3bc906a2e8571d5a3bc996a2e6385dd3569276a2e6374d5a4f0696a2e6390a173bc806a9663839cb568ae6a2e6395e4285cef6a2e7098e4285cae6a2e6374d5a4acef6a2e6374d9d3bc246a2e7f74d453bc806a2e7074d5a478ef6a2e6390a1738cae6
  | 5, 1, 13 => 0xa2e6374d5a3bcc16a2e6374d5a3a0ae6a2e6374d8d568ef6a2e8598df7568ef6a2e6374d5a3b4ae6a2e637f5d33bc246a2e6374d683bcae6a2e6374d5a47cef6a2e6390a1750cae6a2e6385dd3558ae6a2e6374d673bc466a2e63799d3568ef6a2e638c61774cae6a926373d5a3bcae6a2e63909d34f0d860028b98dd3568fc5
  | 5, 1, 14 => 0xa2e6385dd35681d6a2e63941d3568ef6a2e63909dd3bcae6a866374d4e3bc806a2e8473d5a3bcae6a2e6374d5a488ef6a2e6374d5a200206a2e637e1d3568ef6a2e6385d5a358996a2e7974d5a478ef6a2e6374d553bcae6a2e63909d33bc466a2e6374d5a4bcef6a2e6374d8b568ef6a2e637b55a3bcae6a2e6374d5a454ef6
  | 5, 1, 15 => 0xa2e63909d34f0696a2e6374d5a30c206a2e6374dbb568ef6a2e6374d7e568ef6a2e6374d5a3bc4f6a2e6374d5a37c996a2e6374dc5568cf6a2e6374d5a3bc966a2e63845d3568ae6a2e6374d5a42cef6a2e638f617568ae6a2e8571d9d568ef6a2e6386dd3568ef6aa65c74d5a3bcae6a2e6374d5a3bcc06a2e63909d34c4ef6
  | 5, 2, 0 => 0xa2e6385dd3568aa6a2e638095a42cef6a2e6374cef2b8246a2e637455a3bcae6a2e6374d493bcae6a2e6374d5a3bc996a2e6374d5a3bc886a2e6385d9d568d66a2e6374d88568ef6a2e8474d5a3bc956a2e63909e674cef6a2e63959d3568ef6a966372d5a3bc806a2e6374d5a4947c6a868b98dd3628ef6a2e857f5c7568ef6
  | 5, 2, 1 => 0xa2e6385dfd568d66a2e6374d5a3bcb46a2e6381dd3568ae6a2e63851d3568ae6a2e6374d5a450ef6a2e637b9d3568ef6a2e63915d3568ef60028b98e4285c995a2e6374d97568ef6a2e6374d5a3bc816aa68b98e4285cae6a2e6374d5a3bca66a2e638a60e74d5a6a2e63909d3454ef6a2e6374d5a3bc856a2e63909d33bcc16
  | 5, 2, 2 => 0xa2e637a9d3568ef6a2e63765d3568ef6a2e63909d33bc966a2e7f98dd3654ef6a2e63909d342cef6a2e6374d5a3d0ae6a2e6374da63bc806a2e6390a172b87a6aa65c909d33bcae6a2e638095a3bc996a2e639424274cef6a2e6374d9d568df6a2e638c9d33bcae6a2e6374d73568ef6a2e6374d5a4c8e36a2e63909d3488ef6
  | 5, 2, 3 => 0xa2e6374d63568ef6a2e6374db4568ef6a2e6395a4274cef6a2e6374d523bc9960028b98e4285d9d50028b98dd33f03f5a2e6374d5a440ef6a2e8571d5a3bcae6a2e6374dc5568ef6a2e7f85dd3514ae6a2e637ddcb568ef6a2e63909413bc996a2e637f5d3568df6a2e637cdd3568ef6a2e6374d9d568ef6a2e6374da35d95a6
  | 5, 2, 4 => 0xa2e6385dd35d95a60026390a172b80a5a2e6374d5a46cef6a8a6374d91568ef6a2e6374d81568ef6a2e6374d5a44cef6a2e6374da8568ae6a2e6374d9d3bccf6a2e637f5d3568ef6aa65c74d5a4f0ef6a2e6374d5a3bcbb6a2e63911d3568ef6a2e6374d5a460806a2e63909d33bc996a2e6394dd3568ef6a2e6374d85528ef6
  | 5, 2, 5 => 0xa2e6374dab33cae6a2e6374d5a3bcb06a2e6385d5a358ae6a2e6374d5a4d8ef6a2e6374d5a444ef6a2e6374d5a3bc496a966373d5a3bcae6a2e63909ee74cef6a9263799d3568ef6a2e6374da35688060028b98e4285dfd5a2e63955d3568ef6a2e639164274cef6a2e6390a3885cae6a2e6374dc53bccf6a2e638099d568ef6
  | 5, 2, 6 => 0xa2e6390a172b80a6a2e638d617568ae6a2e6374d9d548ef6a2e6374d3c3bc246a2e6374d5a4c8686a2e6374d5a348ae6a866385dd3538ae60028b98dd3569255a2e638099d3bccf6a2e63809fd568ef6a2e639099d504ef6a2e6374dac33cae6a2e6373d563bcae6a2e638055a3bcae6a2e6374d8c568ef6a2e6374d5a4dcef6
  | 5, 2, 7 => 0xa2e6374d99568ef60028b98e4268cae50028b98e026bcae5a2e6374d5a37cae6a2e638a9d3568ef6a2e7a74d5a3bcae6a2e63909d3674ef6a2e6374d5a458806a2e637f55a438ef6a2e6374dc0568ef6a2e6374d4f3bcae6a2e7f98e4285cae6a2e638b5d3568cf6a2e6385dcd568ae6a2e6385dd3568806a2e6395e1774d5a6
  | 5, 2, 8 => 0xa2e639124274cef6a866374d92538ef6a2e6385dd3675436a2e6374d95538ef6a2e6383dd3568ae6a2e6374d5a3bcbf6a2e637f5d3548ef6a2e6374d5a49c696aa2638e1d33bcae6a2e6385de274d5a6a2e638a1d3568ef6a2e6374d7a3bc996a2e637bdd3568ef6a2e85909c73bcae6a2e63909d3714ef6a2e63909fd504ef6
  | 5, 2, 9 => 0xa2e6374d5a3bc9d6a2e6374d4537cae6a2e6374daf360ae6a2e6374d75568ef6a2e6374d5a39ca460028b98e4285cae5a2e6374d5a3bcb66a2e6385d5a360ae6a2e6374d74568ef6a2e63811d3568ae6a2e6373d5a3acae6a2e6374d9d3bc706a2e6374d5a3bcae6a2e63909fd74cef6a966385dcb568ae6a2e638b617568d66
  | 5, 2, 10 => 0xa2e6374d5a4f0cf6a2e6374d5a3bc1e6a926374d5a3bca66a2e63949d3568ef6a2e6385dd36295a6a2e639624285cae6a2e8571d5a4f0ef6a2e7874d5a488da6a2e63895d3568ef6a2e637f5c8568ef6a2e63568ef2b8566a2e637d1d3568ef6a2e8471d5a3bcae6a926374d5a3bc996a2e6385da0568ae6a2e6390a17358ae6
  | 5, 2, 11 => 0xa2e6385dd3698ae6a2e6374d4e39cae6a2e6374d5a3bc946a2e6374d5a3bcab6a2e638e9d33bc996a2e6387e0574d5a6a2e6390a1774c806a2e6395e4285dd36a2e6374d5a3bc326a2e6385dd3569326a2e6374d9d5e8ef6a2e6374d9d568e06a2e6373d5a3bcaa6a2e6374d5a4d0ef6a2e6374d5a3bc716a2e638095a3bcae6
  | 5, 2, 12 => 0xa2e638255a3bcae6a2e6385d5a4f0d66a2e6385dd35688c6a2e6374d673bcae6a2e6374d5a3bc796a2e63909413bcae6a2e637c5d3568ef6a2e6374d783bc806a2e638b5d3568ef6a2e6395d6f568ef6a2e63909d337cae6a2e6374cef2b84c6a2e6374d83568ef6a2e8474d5a3bc996a2e6374d70568ef6a2e6374d463bcae6
  | 5, 2, 13 => 0xa2e6374d573bcae6a2e637515a3bcae6a2e6374d9d368cf6a2e63909d33bcae6a926374d9d568ef6a2e6390a17538ae6a2e63809453bcae6a2e6385dd35dd5a6a2e6374d454f0cf6a2e6392dd3568ef6a2e6374d5a3bc9c60028b98e428b6175a2e6374d523bcae6a2e637f5d35e8ef6a2e8898e4285cae6a2e638095a4f0cf6
  | 5, 2, 14 => 0xa2e8a8b9d33bcae6a2e6374d4a3bc996a2e6390a172b8196a2e6390a1780cae6a2e6393dd3568ef6a2e6374d5a494806a2e6390a17360ae6a2e637715a3bcae6a2e637f55a460776a928571d5a3bcae6a2e6374d9d508ef6a2e63869d3568ef6a2e6374d833bccf6a2e6374d5a2b8216a466374d5a3bc996a2e7874d5a368996
  | 5, 2, 15 => 0xa2e63909d34f0cf6a2e8474d9d568ef6a2e7f74d453bc916a2e6374daa3bcae6a2e638b55a438ef6a2e6374d5a424ef6a2e638e9d3674ef6a2e6374d5a4e8eb6a2e6374d94568ef6a92637f5d3568ef6a2e637b55a3bc7c6a2e6374d93568ef6a726374d5a38c806a2e637c9d3568ef6a2e6374d5a4f0df6a626374d5a38cae6
  | 5, 3, 0 => 0xa2e7874d9d568da6a2e63909f174cef6a2e6385dfd568776a2e6390a2d74cef6a2e847f5d3568ef60028b98e4285d3c5a2e638c5e674cef6aa65c74d5a3bc7c6a2e63909d360cef6a2e638e9fd74cef6a2e6390a172b82b6a2e6394e3a74cef6a2e6374d5a4f0ef6a2e63909d83bcae6a2e6390a023bcae6a2e6374d5a3bc336
  | 5, 3, 1 => 0xa2e6374d5d3bcae6a2e6374d5a3bc166a2e6390a172b8696a566374d5a3bc7c6a2e6374db2568ef6a2e6374d9d528ef6a2e6374d9b568ef6a2e6374d7a3bcae6a2e6374d5a380ae6a2e6374d8a3bc6e6a2e8880dd3568ae6a2e6390a172b8806a2e6395e4285cae6a2e63775d35693c6a2e6374d82568ef6a2e6390a172b8146
  | 5, 3, 2 => 0xa926374d5a3bcae6aa65c74d563bcae6a2e63855cf568ae6a2e63909f274cef6a2e637f5d3528ef6a2e6385dd36495a6a2e6374d94548ef6a2e7e74d453bcae6a2e6393e4274cef6a2e6374d9d540ef6a2e6390a172b87b6a2e6373d5a3bc806a2e787f5d3568da6a2e6385dd3569306a2e638095a4f0ef6a2e6374d5a3a8ae6
  | 5, 3, 3 => 0xa866374d4e3bca46a2dd3568ef2b8296a2e6374dc5568d36a2e63909d34f0ef6a2e6374d5a390ae60028b98e422b8195a2e6374d883bc996a728b98dd3569276a2e6374d5a3bc6c6a2e6374d524f0ef6a2e6385dd3568b76a2e638095a368ae6a2e6374d7f568ef6a266374d5a3bcae6a2e6374daf42ccf6a2e63909414f0ef6
  | 5, 3, 4 => 0xa2e6374d5a41cef6a2e6374d5a3bc986a2e63961d350cae6a2e6374d5a3bc346a2e6374d563bc996a2e638c5d33bc9960028b98e172b8175a2e6374d7f3bccf6a2e6374db5568ef6a2e6374daf33c996a2e8398e17568ae6a2e8474d5a3bcae6a2e6385dd3568a16a2e638e9d33bcae6a2e63909ca3bcae6a2e6374d5a428ef6
  | 5, 3, 5 => 0xa2e6374d9d5b0ef6a2e6385dd35691e6a2e6374d5a4ccef6a2e6374d5a3bc276a2e63909d33a8ae6a2e6374db33bcae6a2e63815e674d5a6a2e63909d33bc166aa65c74d5a3acae6a2e6374dc5674cf60028b98ded568ef5a2e6374d5a39c996a2e6374d5a4a8ef6a5a6385dd3568996a966372d5a3bca76a2e7085dd3568806
  | 5, 3, 6 => 0xa2e6374d7a4f0ef6aa65c74d5a3bcaa60028b98dd359c525a2e63909d35fcef6a2e6374d9d40cef6a2e6374d5a3bcad6a2663909d33bcae6a2e6395dd33bcd86a2e6374cef0901d6a2e63901cf3bcae6a9263909d33bcae6a2e6390a17568996a2e6374d4a3bcae6a2e6374d483bcae6a2e6379dd3568ef6a2e7874d5a368ae6
  | 5, 3, 7 => 0xa2e6390a172b8526a2e6374d5a49ccf6a928574d5a3bcae6a2e6374dc56bccf6a2e6374d5a4a0ef6a4e6374d5a3bc806a2e6374d9d558ef6a2e638c5d3674ef6a2e638bdd33bcae6a2e638b1d3568ef6a2e6374dc540cef6a2e6374d5a3f0ef6a2e7274d453bcae6a2e6374d5a3ac996a2e6374d5a3bca26a2e6374daf674cf6
  | 5, 3, 8 => 0xa2e6385d5a2b83b6a2e6390a172b8776a2e6374db9568ef6a2e84909d33bcae6a2e6374d5a4ecef6a2e6374d5a4c8696a2e6374d6d3bcae6a2e63971d3620ef6a2e6374d9d568e76a2e6374d5a420ef6a2e6374d5a3bcb36a2e858c5c73bcae6a2e6374d5a3bcac6a9e8b98e4285cae6a2e6374d6b3bcae6a2e6374da1568ae6
  | 5, 3, 9 => 0xa2e6374da733cae6a2e847c9d3568ef6a2e6390a176755a6a2e637f5d3568e76a2e6374d5a3f03f6a2e7d98dd3674ef6a2e6374d9d5a8ef6a2e638e9f274cef6a2e63779d3674ef6a2e638ddd33bcae6a926374d5a4f0ef6a2e637f5d3558ef6a2e638c5fd74cef6a2e63909d33bc986a2e63909d33bc346a2e637f5d36bccf6
  | 5, 3, 10 => 0xa2e63839d3568996a2e6390a177f55a6a2e6374d95568ef6a2e8474d5a4f0ef6a2e6374d5a3bc976a2e6374dc533cae6a2e6374d5a3bc7c6a2e6385dcf568ae6a2e6374da43bcae6a2e638e9d34f0ef6a2e6374d9d568eb6a2e6374dbc568ef6a2e6374d5a2b8396a2e6374d5a3bc446a2e78909d3368ae6a2e63815d3568996
  | 5, 3, 11 => 0xa2e6374d5a3bc356a2e637f5d3568eb6a2e63809d3674ef6a2e6374d5a3b0ae6a2e638e5d33bcae6a2e6374dad33cae6a2e6389e1774d5a6a2e6374da53bcae6a2e6374d593bcae6aa66074d5a3bcae6a2e6395dd33bc7b6a726374d5a38ca16a2e638fdd33bcae6a2e6374d5a3bca56a2e63819d3568ae6a2e6385dd3568916
  | 5, 3, 12 => 0xa2e6374d5a340ae6a2e6374d9a568ef6a2e7f74d453bc996a6e6374d5a38cae6a2e6374d7d568ef6a2e6374d953bccf6a2e7874d5a4f0da6a2e637b55a3bc806a2e6385dd3568a76a2e6374d5a3bc476a728b98e4285cae6a2e637d5d3568ef6a2e63931d3568ef6a2e6374d883bcae6a2e638f1d33bcae6a2e6374db34f0ef6
  | 5, 3, 13 => 0xa2e6374d5a3bc8f6a2e85815c7568ae6a2e6374d5a3bc786a2e63809af568ae6a2e63909433bcae6a2e6374d563bcae6a2e638c5d33bcae6a1e6385dd3568ae6a2e6374d4a4f0ef6a2e63815d36755a6a2e6374daf33cae6a2e6390a173bc996a2e6385dd36455a6a2e6374d5a3bc186a2e6374d5a3bcb26a2e6374d5a49cef6
  | 5, 3, 14 => 0xa2e63815fd74d5a6a2e6374d5a3bc8e6a2e6385df774d5a6a2e6374d5a3bc1b6a2e63839d36755a6a2e6374dae33cae6a2e6385dd3568a86aa65c74d5a3bc806a2e6374d5a39cae6a826374d4e3bcae6a2e7274d5a368ae6a2e6374d5a3bc6a6a2e638b5d3568d76a2e6385dd3568a46a2e6374d7c568ef6a2e63909a3568ae6
  | 5, 3, 15 => 0xa2e6390a17568ae6a2e6374d5a3bc8a6a2e6374d5a3bc456a968b98e4285cae6a2e6374cef344ae6a2e63909d3654ef6a2e63921d3568ef6a2e6385dd3534ae6a5a6374d5a4c0ef6a2e63909d33bc7c6a2e6374d4a368ae6a2e63809af33cae6a2e6396e1774d5a6a2e6374d5a4d4ef6a2e638add3568ef6a2e6185dd3568ae6
  | 5, 4, 0 => 0xa2e6374d72568ef6a2e6374cef200246a2e6374d9e568ef6a2e6374d5a3acae6a2e6390a17674ef6a2e6374d5a4d0e76a2e7f74d9d514ef6a866374d4e3bc996a2e63839fd74d5a6a2e848e9d33bcae6a96637c5d3568ef6a2e6374d5a3bc1d6a2e6374d5a4f0d36a2e6374cae090206a2e6974d5a3bc806a2e6374d5a264206
  | 5, 4, 1 => 0xa2e6389a1774d5a6a2e638099d3bcae6a2e6374d9d4f0cf6a2e7f7f5d3514ef6a2e6374d5a4f0d76a2e63909d349cef6a2e6374d5a3bc4d6a2e637e9d3568ef6a2e7074d7f568ef6a2e6374d953bc706a2e6374d5c3bcae6a2e6374da6454ef6a2e6390a1733cae6a926372d5a3bcae6a2e6374d5a2b86b6a86638e1d33bcae6
  | 5, 4, 2 => 0xa2e6390a2d85d5a6a2e6374dc1568ef6a2e6374d5a3bcaa6a2e637d9d3568ef6a2e63909d339cae6a2e6374d5a414ef6a2e6374d5a4f0dc6a966372d5a3bc996a2e63809d35693c6a2e6374d5a3bc836a2e6374d5a448ef6a2e6390a17514ae6a2e638cdd33bcae6a2e6374dc54f0cf6a2e6385dd3568466a2e6390a177f4ef6
  | 5, 4, 3 => 0xa2e6374daf4f0cf6a2dd3568ef2005d6a2e6374d5a3bc8b6a2e7874d4a368ae6a2e637f9d3568ef6a526374d5a3bc996a2e6374d9d3bc656a866374d9d538ef6a2e6374d5a3bc826a2e6374d5a494ef6a2e63815d3568ae6a2e6385dd3569316a2e637dd5a3bc776a2e6374d5a3bcc76a2e6390a172b85f6a2e6374d9d568206
  | 5, 4, 4 => 0xa2e6f74d5a3bc7c6a86637f5d3538ef6a2e63925d3568ef6a2e7f74d4537cae6a2e6374d5a3bc1c6a2e6374d564f0ef6a2e638c5d34f0ef6a2e63839d3568ae6a2e63909a33bcae6a2e637f5d3568206a2e63909d33bc1d6a2e63809af3bcae6a2e6374d5a410ef6a2e6374dc4568ef6a2e8571d5a3bc806a2e6374d5f3bcae6
  | 5, 4, 5 => 0xa2e6374d5a4f4ef60028b98dd359cef5a966372d9d568ef6a2e6374d5a4f8ef698dd3568ef2b82d6a2e6384dd3568ae6a2e6374d5a388ae6a2e638d15a3bcae6a2e6374d9d51cef6a2e6385de674d5a6a2e6374da63bc996a2e6374d5a398ae6a2e6374d5a4f0e76a2e63909d33acae6a2e6374d5a3bcb86a2e6374d9d38ccf6
  | 5, 4, 6 => 0xa2e6374d5b3bcae6a2e63781d3568ef6a866374d91568ef6a2e63951d3568ef6a2e6390a173bcae6a2e6385d5a358806a2e63841d3568ae6a2e6385dd3569156a2e7374d5a3bcae6a2e6385dd3568c16a2e7f74d453bcae6a2e6374d9b558ef6a2e6374d5a3bcbc6a2e6390a172b8706aa28b98e4285cae6a2e6374d5a49cda6
  | 5, 4, 7 => 0xaa65c85dd3568ae6a626374d4e3bcae6a2e6374d5a3bcaf6a2e6390a0574cae6a2e6374d5a4f0eb6a2e6374d76568ef6a2e63961d3360ae6a2e6374d5a460996a2e6b74d5a3bc996a2e6374d5a3bc936a96637f5cb568ef6a2e63909d33bcaa6a2e6374cef2b8726a2e6385dd3569226a2e6390a175693c6a2e6385dd3554ae6
  | 5, 4, 8 => 0xa2e6374d5a3b8ae6a968474d5a3bcae6a2e6385dd3568966a2e7698dd35693c6a2e6374da6674ef6a2e6390a172b83f6a2e6374cef2b8266a2e6374d5a37c806a2e6374dbf568ef6a2e6385dd35690b6a2e6374da3568996a2e6390a2e85cae6a2e63865d3568ef6a2e6386e1774d5a6a2e638095a4f0ae6a92638c5d33bcae6
  | 5, 4, 9 => 0xa2e6374db4698ef6a2e6374db16755a6a866374d4e3bcae6a2e6390a0a3bcae6a2e7f74d83514ef6a2e6390a0e74cae6a2e6374d5a2b8206a2e6374d5a4c8cf6a2e6374d5a4e4ef6
  | 6, 0, 0 => 0xa2e638e9d3568ef2b9e90a2e6374d5a3bcae7a2e63909d35693c3bde8b98dd3568ef2647670028b98e1774d5a265a8b98dd3568ef358807aa68b98e1774d5a2b9c00a2e637f55a3bc2b6a2e637f5d3568ef369e8b98dd3568ef2b84070028b98dd3568ef20180098d5a3bcae0ac0a60028b98e5774d5a3bda8b98dd3569423bcae7a2e63909d33bcae1c1ea8a2e63909d33bcae7
  | 6, 0, 1 => 0xaa663971d3568ef2b9c00a2e6374d8a568ef6a2e6374d5a3bcae0f5e9aa2e6374d5a3bcae7a2e6374d5a504ef265e8b98dd3569313bcae7a2e63909d33bcae0fde8b98dd35693c3bc707a2e6374dc7568ef2b9e8b98e428b9d33bcae7a2e6374d5a3bcae0f9e8b98e1774d5a2b87a7002a598dcb568ef2b9aa1a2e6374d4e3bcae7a2e6374d5a3bcae119c00a2e63789d3568ef6
  | 6, 0, 2 => 0xa2e6374d5a540ef2b9e8b98dd3568ef368ae70026385dd3568ae029800a2e6374da63bcae60028b98e4274cef201800a2e6395e4274cef60028b98dd35685f149800a2e6374d5a4c8ef6a2e6374d5a4f0ae1a5c00a2e6376dd3568ef6a968b98dcb568ef2b9e8b98dd36755a3bc997a2e6374d5a528ef2b9c00a2e6385dd36755a60028b74d5a3bcae051a8b98dd35694e3bc807
  | 6, 0, 3 => 0xa2e63971d3568ef265e8b98dd3569153bcae7a2e6374d5a3bcc12b9e8b98dd3568ef2b86d7a2e637f5d3568ef265e8b98dd3568ef2b81770028b98dd3568ef231a8b98dd3568ef2b8747a528b98dd3568ef2b9c00a2e6385dfd74d5a6a2e6374da63bcd62b9e8b9a66374d5a3bcae7a2e6374d5a4f0ef0fde8b98de674d5a3bcae70028b98d5a3bcae0ada8b98dd37255a3bcae7
  | 6, 0, 4 => 0xa2e637f5d3569413bdc00a2e6374da3568ae6a2e6374dc56755a3bde8b98dd3568ef200147a2e7f98e1774d5a2b9e8b98dd36755a3bcd37a2e6385dd3568ae029e8b98e4274dc73bcae70028b98dd3569182b9a8b98dd3569223bcae7a2e6374d5a3bcd92b9e8b98dd3568ef2002b7a2e6374daf568ef265e8b98dd36755a504ef7a2e63975d3568ef2b9e8b98dd3568ae0ac207
  | 6, 0, 5 => 0xa2e6374dc75693c3bdc00a2e63908ef2b82b6a2e63909d33bcda2b9e8b98e5c74d9d568ef7a2e6374d5a3bcae01de8b98dd3568ef2b8427a2e6374d6c568ef2b9c00a2e6374cef2003f6a2e637f5d36755a3bde8b98dd3568ef2b8967a2e6374d5a3bc801a5c00a2e4274cef2b8146a2e6374d5a42cef2b9e8b98dd37195a3bcae7a2e8574dc7568ef2b9c0098dd3568ef2dc0a6
  | 6, 0, 6 => 0xa2e637f5d3568ef35de8b98dd3568ef2dc0a7a828b98dd3568ef2b9e8b98e1774d5a358ae7a2e6374d5a3bcae265e8b98e4274cef2b8177a2e8598dd3568ef259e8b98dd36bd9d568ef7a2e63755d3568ef2b9e8b9e1d3568ef368ae7a2e6374d5a3bcae1d9c00a2e637f55a3bc7760028b98e1774d5a2b9a8ba166371d5a3bcae7aaa8b98dd3568ef2b9e8b98dd3568ef2b85d7
  | 6, 0, 7 => 0xa2e8598dd3568ef265e8b98dfd74daf568ef7a2e63759d3568ef2b9c00a2e6374d5a4c0ef6a2e6374d8a568ef201e8b98dd3569563bcae7a2e638c5d3568ef2b9e8b98dee74d5a3bcae7a2e7898dd3568ef265e8b98dd3568ef0fc347a2e6374daf568cf2b9c00a2dd35693c3bc146a2e639621774d5a2b9e8b98e5c7f5d3568ef7a2e6374d5a40cef2b9e8b98dd3715af568ef7
  | 6, 0, 8 => 0x28b98dd3568ef2ddaa498dd371d5a3bcae7a2e63779d3568ef2b9e8ca2e6374d5a3bcae7a2e6374d5a3bc801d5c00a2dd33bcae0fc146a2e6374da7568ef2b9e8b98dd3569413bcae7a2e6397dd3568ef2b9e8ba0a6374d5a3bcae7a868b98dd3568ef265e8ba2a6374d5a3bcae70028b98dd36495a3bd800a2e635693c3bc2b6a2e6374d5a4f0ef369ea9a2e6373d5a3bcae7
  | 6, 0, 9 => 0xa2e7898dd36755a3bdc00a2e6374d5a3bca160028b98cef2b83f0ada8b98dd37155a3bcae70028b98dd356852119a8b98e1774d5a538ae7a2e6374d5a4c4ef38de8b98dd35690d3bcae7a2e6374d5a3bcae19de8b98dd36755a3bcae7a2e6374d5a3bcd32b9e8b98dda74d5a3bcae70028b98e2d85dd3569a8b9f66374d5a3bcae7a2e6374d6a568ef2b9e8ba226385dd3568ae7
  | 6, 0, 10 => 0xa868b98dd36755a3bdc00a2e6374d5a3bc616a2e63971d3568ef2b9e8b98dd3569543bcae70029698dd3568ef265800a2e7074d5a3bc806a2e6374d9d3bccf2b9e8ba166374d9d568ef7a2e6374d5a3bcd72b9e8b98dfd74d5a3bcae7a2e6374dad568ef2b9e8b98e4274cef2b8997a2e6385dd3568ae065e8b98e1780dd3568ae70028b98e4285dd32b980098dd3568ef17c0a6
  | 6, 0, 11 => 0xa2e8a98e4274cef2b9e8b98e1774d5a2b82b7a2e6374d5a438ef2b9e8ba16637f5d3568ef7a2e6374d5a3bc801dde8b9be6374d5a3bc997a2e6374daf568ef2b9e8b98dd3568ef370ae7a2e63761d3568ef2b9c00a2e6374d5a3bc6060028b98dd35691e3bda8b9e2637f5d3568ef7a2e6374d925694e3bde8b98e0274d5a3bcae7a2e6374d5a3bcae161e8b98dd3568ef200527
  | 6, 0, 12 => 0xa2e6372dc7568ef2b9e8b98dd35693c40cef7a9a8b98dfd74d5a3bde8b98dd36bcef33cae70029c98dd3568e32b9a8b98e1774d5a2b8807a2e63835d3568ef2b9e96a2e6374d5a3bc997a2e6374d5a4f0ef265e8b98e1774d5a2b8147a2e6374dae568ef2b9e8b98e4274d413bcae7a868b98dfd74d5a3bdc00a2e6385dd35693c6a2e6374d5a3bc991bdc00a2e6374d5a3bc1a6
  | 6, 0, 13 => 0xa2e6374dcb568ef265e8b98e427f5d33bcae7a2e6374d5a3bcae10dc00a2e6374d5a3bc5f6a4a8b98dd3568ef2b9e8b9fe6374d5a3bc9170028b98e1774cae0fda8b98dd3568ef2b8627a2e6374d5a3bce72b9eaca2e6374d5a3bcae7a2e6798dd3568ef2b9e8b98dd3568ef354ae7a2e637f5f174d5a3bde8b98e2d7f5d3568ef7a2e6385dd3568ae1a5e8b98e4274d9d3bcae7
  | 6, 0, 14 => 0xa2e6374d5a3bcae169e96a2e6374d9d568ef7a2e63909d36bcef2b9c00a2e6374d5a2b8196a2e6374d5a3bce3265e8b98dd36755a4f0ef7a2e7898dd3568ef2b9e9ca2e6374d5a3bc807a628b98dd3568ef2b9e8b98e4285d5a3bcae7a2e639724274cef2b9e9ca2e6374d5a38cae7a2e7f74d5a514ef2b9e8b98dd3674ef2b8707a2e6374d5a5053c3bde8b98dd37215a3bcae7
  | 6, 0, 15 => 0xa9a8b98dd3568ef2b9e96a2e637f5d3568ef70028b98dd356899149a8b9da6374d5a3bcae7a2e6374d5a3bcae001e8b98dfd74d5a4f0ef70028b98dd3568ef245aa1a2e6374d5a3bcae70028b98dcf568ef2b9a8b98dd35693c33cae7a2e6374dca568ef2b9e8b98dd3568ef3acae7a2e8598dd3568ef2b9e8b9c26374d5a3bc997a2e6374d5a3d8ef2b9e8b98dd37155a4f0ef7
  | 6, 1, 0 => 0xa2e6374d5a460ae1dde8b98dd36bd5a4f0ef7a2e6374d5a3bcae195e8b98dd3568ef200617a2e6374d5a3bcae03dea198dd35694e3bcae70028b98dd3568ef29da8b9fa6374d5a3bcae7a2e6374dcb6755a3bde8b98df174d5a3bcae7a2e6374d6e568ef2b9e8b98e2d74d5a3bcae7a2e6374d83568ef2b9e8b98dd3568ef2b82a7a2e63971d35693c3bde8b98dd3568ef2b8157
  | 6, 1, 1 => 0x28b98df774d5a3bda8b98e0e74d5a3bcae7a2e7898e4274cef2b9e8b98dd3568e333cae7a2e638c5d371cef2b9e8b98dfd74dcb568ef7a2e6374d9d5fd5a3bdc00a2e6374d5a3bca46a2e7098dd36755a3bdc00a2e63909d33bc5f6a2e6374d9d568ef38de8b98e0574d5a3bcae7a8e8b98dd3568ef2b9e8b98dd35693c438ef70028b98dd36455a3bdaa5a2e6374d5a3bc807
  | 6, 1, 2 => 0xa2e6374d5a3bcae1bdea1a2e63909d33bcae7a2e6385dd3568ae1dde8b98dd3568ef264687a2e6374d5a514ef201e8b9c2637f5d3568ef7a2e8598e4274cef2b9ea7a2e6385dd3568ae7a2e6f98dd3568ef2b9c00a2e6374d9d568526a2e6385dd3568ae149e8b98dfd74d5a3bce37a2e637c9d3568ef2b9e8b98dd3569473bcae7a2e6374d5a3bccf201e8b98dd3568ef2b8017
  | 6, 1, 3 => 0xa2e8598dd35693c3bde8b98e4274d5a3bc807a2e6395e4274d5a3bde8ba126374d5a3bcae7a2e6374d5a3bcc52b9ea9a2e6374d5a3bc997a2e7898dd35693c3bde8ba1a637f5d3568ef7a2e6374d5a3bce12b9e8b98dd3568ef2b8117a2e6374d5a3bc8017dc00a2e637f5d3568526a5a8b98dd3568ef2b9e8b98dd35693c3bcae70026374d5a2b852029a8b98dd35693c3bc437
  | 6, 1, 4 => 0x28b98dd3569313bda8b98dd36555a3bc997a2e6374d5a3bcae081e8b98dd3568ef2647c70028b98d5a3bc2b075a8b9e26374d5a368ae7a2e6374d5a3bce92b9eada2e6374d5a3bcae7a2e6374dcb568ef2b9e8b98dd3569023bcae7a2e7298dd3568ef2b9ea1a2e6374d5a4f0ef70028b98dd3568ef119a8b98dd36995a3bcae70028b98dd33bc5f0fda8b98dd3568ef2b85e7
  | 6, 1, 5 => 0xa5a8b98e4274cef2b9c00a2e6374d5a4f0696a2e63909d34f0ef2b9e8b98e1774d5a3bc997aa68b98dd36755a3bde8b98dd3568ef2b8067a2e6374d7f568ef2b9e8b98e0574dc7568ae7a2e7098dd3568ef2b9e8b9b66374d5a3bcae7a3a8b98dd3568ef2b9e8b9b26374d5a3bcae7a728b98e1774d5a2b9e8b98dd3568ef38cae7a2e6374d5a3bc801c1e8b98e2d74d5a4f0ef7
  | 6, 1, 6 => 0xa2e6374d5a3bcae15dea5a2e6385dd3568ae7a2e6374d5a454ef359e8b9e66374d5a3bcae70028b98dd3569153bd800a2e6374d5a3bcc16a2e6374d5a3bc800fdea9a2e637f5d3568ef7a2e6374d5a3bcae0d1e8b9aa6374d5a3bcae70028b98de674d5a3bd80098dd3568ef2640a6a2e6374d9d568ef0c5e8ba1a6374d5a3bcae70028b98dd3568ae149a8b98dd3569433bcae7
  | 6, 1, 7 => 0x28b98dd35690b3bda8b98e1774d5a33cae7a2e7098e4274cef2b9e8b98e5c74d5a3bc7c7a2e637c9d372d5a3bdc00aa65c74d5a3bcae6a2e63909d33bce32b9e9ca2e6374d5a3bca17a2e7f98dd3568ef265e8b98dd3568ef2640a7a3e8b98dd3568ef2b9e8b98e1774d9d568ef7a5a8b98dd35693c3bdc00a2e6374d5a488ef6a2e6374d5a3bcae155e8b98e4274dcb3bcae7
  | 6, 1, 8 => 0xaa68b98dd3568ef2b9ea9a2e5c74d5a3bcae7a2e6385dd3568ae17dc0098dfd74d5a3bc0a60028b98dd3568ef175a8b98dd372d5a4f0ef70028b98e4274cae149800a2e6374d6c568ef6a2e6385dd3569452b9e9ba2e6374d5a3bcae7a368b98dd3568ef2b9e8b98e177f5d3568ef7a2e6374d5a3bcae1a1c00a2e6374d5a3bc9660026374d9d568ef029a8b9e26374d4a3bcae7
  | 6, 1, 9 => 0x28b98dee74d5a3bda95a2e6374d5a3bcae7a2e6390a1774d5a2b9e8b98dd3568ef2b8317a768b98dd3568ef2b9e8b9fe6374d9d568ef7a2e6374d5a3bcd42b9e8b98dd36755a3bc0a7a2e7098dd35693c3bde8b98dd3569183bcae7a2e6374d5a3bcd6265e8b98dd3568ef330ae7a2e6374d5a4f0ef38de8b98dd371d5a3bc8070028b98dd33bcae091800a2e6374d5a3bc996
  | 6, 1, 10 => 0x28b98d5a3bc800ada8b98dd3568ef368807a2e6374d5a3bcae049e8b9fe637f5d3568ef7a2e637f5d3568ef029e8b98dd36555a3bcae7a2e6374d5a3bcae199e8b98dd3568e3368ae7a2e6374d5a3bcae1f1c00a2e63568ae0ac206a2e6374d5a3bcae14de8b98dd3568ef2b87a70028b98dd35693c149a8b98e3d74d5a3bcae7a2e6374da3568ef2b9c00a2dd3568ef200146
  | 6, 1, 11 => 0xa2e8474dcb568ef2b9c0098dd3568ef2b80a6a2e638e9d372cef2b9e8b98dd3569273bcae70028ba15c7568ef2b9a8b98dd35694e3bc9970028b98dd37155a3bda8b98dd36755a3bcd670028b98dd32b8520fd800a2e6374d9d568ef6a2e6385dd3568ef2b9e8b98dd3568ef2b86e7a2e6374d5a3bcc1051e8b9e66374d5a4f0ef7a2e6374d5a3ccef2b9e8b98e1774d5a2b8707
  | 6, 1, 12 => 0xa2e63829d3568ef2b9c00a2e6385d5a358ae6aa68ba15d3568ef2b9e8b98e1774d5a2b83f7a2e7f98dd3568df2b9e8b98dd3568ef2b8517a2e637f5d3568ef359e8b98dd3568ef2b86470028b98dd3674ef33da8ba066374d5a3bcae7a2e6374d5a3bcae105c00a2e637f5d3568ef6a2e6698dd3568ef2b9e8b98e3874d5a3bcae70028b98e4274cef265aa9a2e63909d33bcae7
  | 6, 1, 13 => 0xa868b98dd3568e72b9e8b98dd3568ef264147a2e6374d5a3bc52119e8b98dd3569403bcae7a2e6374d5a3bcae075ea9a2e6374d5a4f0ef7a2e6374d9d5694e3bde8b98dd33bcae0ac247a2e6374d5a3bc990ade8b9fe6374d5a3bcae7a2e6374d5a3bcae0b1e8b98dd3568ef2b80a7a2e638b61774d5a3bdc00a2d5a3bcae0ac146a2e6374d5a3bcae011e8ba026374d9d568ef7
  | 6, 1, 14 => 0x28b98dd3568ef10da8b98e428e1d33bcae7a2e7f98dd3514ef2b9c00a2e6374cef2643f600263909d33bcae029a8b98dee74d5a3bc807a2e637f5d35694e3bde8b98dd3568ef264697a2e6374d5a510ef2b9e9da2e6374d5a4f0ef70028b98dd3568df2b9a8b98dd35d95a504ef70028b98e4274d9d3bda8b98e4285dd33bcae7a2e6374d5a3bc99201c00a2e6385dd3568806
  | 6, 1, 15 => 0xa2e63961d3568ef2b9e8b98dd3569413bc807a2e6374d9d568ef0ade8b98e6074d5a3bcae700000a2e6390a172b968b98e1774dc7568ae7a2e6498dd3568ef2b9e8b98dd3568ef2b8aa7a2e6374d5a3bcae0b9e8b9d26374d5a3bcae7a2e6374d5a3bcd62b9c00a2e6374d9d3bc706a968b98dd3568ef29de8b98dd3568ef2b84e70028b98dd3568ef2b9800a2e63909fd74cef6
  | 6, 2, 0 => 0x28b98e02568ef2b9a8b9fe63909d33bcae7a2e6374dcd568ef2b9c00a2e6374d5a4f0cf6a2e63909d33bcae029e8b98e3574d5a3bcae70028b85dd3568ae051a8b98dd3568ef338ae7a2e6374d5a3bc8019de9c98dd3568ef38cae7a2e6374d9d568ef201e8b98e5774d9d568ef7a2e6374d5a3bcae041e8b98dd36755a3bc147a2e6374d5a3bcae015e8b98e1774d5a4f0ef7
  | 6, 2, 1 => 0x28b98df174d5a3bd800a2e638b5d3568ef6a2e8898dd3568ef2b9c00a2e6374d83568ef6a2e637f5d3568ef201e8b98e577f5d3568ef70028b98e17568ae0ada8b98e1774d5a368ae70028b98dd3674ef0fda8ba026374d5a3bcae7a2e637f5d3568ef051e8b98dd3569323bc997a2e637f5d3568ef0ade8b98dd37395a3bcae7a2e6374d9d568ef1a5c0098dd35693c3bc0a6
  | 6, 2, 2 => 0xa2e6380dd3568ef2b9c00a2e63909d33bcae6a2e7f98dd35693c3bdc00a2e637f5d33bc3f6a2e6374d5a4f0ef029e8b98dd3568ef360ae7a2e6374daf568ef201e8b98dfd789d3568ef70026374cef2b83f029800a2e6374d523bcae6a966374dcb568ef2b9e8b98e1274d5a3bcae7a2e637f5d3568ef1a5e8b98dd35694e3bcae7a2e63971d3568ef201c00a2e63909413bcae6
  | 6, 2, 3 => 0xa2e6374d5a3bcae051c00a2e6374d5a4f0ef6a2e6374d5a3bc991dde8b98dd3568ff3bcae7a2e6374d5a3bcae0ade8b98dd3568ef264527a2e6374d4e514ef2b9c00a2e637c9d3568ef6a2e6374d5a3bce52b9e8b98e58909d33bcae7a2e6374d76568ef2b9e8b98dd3538ef33cae7a2e6374da0568ef2b9e8b98e4274cef358ae7a2e6374d5a3bcae065e8b9f26374d5a3bcae7
  | 6, 2, 4 => 0xa2e8598dd3568ef201e8b98dd3568ef2b87b70028b98dd33bcae0fda8b98e4274cef360ae7a2e63789d3568ef2b9c00a2e6374d5a3bc5e6a2e6374da3569412b9e8b9e26374d5a3bc8070028b98dd35e8ef2b9a8b98dd3568ef2b8697a2e63909d3538ef2b9e8b98e1774d5a2b8997a2e6374d5a3bcae201e8b98e5774d5a3bcae7a2e6374d5a4f0ef359e8b98dd3568ef2b80e7
  | 6, 2, 5 => 0xa2e6385dd36755a2b9e8b98e4274cef2b82b7a2e6374d8a568ef2b9c00a2dd3568ef17c1460028b98dd35fd5a3bda8b98dfd74d5a3bc527a728b98dd3568ef265e8b98dd36756f568ef7a2e6374d5a5393c3bde8b98e1774d5a504ae7002a498dd3568ef2b9a9fa2e6374d5a3bcae7a2e6374d9d568ef1ddea1a2e6374d5a3bc807a2e6374d9d568ef149c00a2e6374d5a408ef6
  | 6, 2, 6 => 0xa928b98dd3568ef2b9ea9a2e6374d563bcae7a2e6374da9568ef2b9c00a2e63568ef17c2b60028ba11d3568ef2b9a8b98e4274cef2b8807a2e6395e4274cef2b9c00a2e638e9d33bcae6a2e6374d5a4c8ef2b9e8b98ddb74d5a3bcae7a2e63909d33bcae051e8b98e0e74dcb568ae7a2e637f5d3568ef1ddea9a966374d5a3bcae70028b98e4274d3c3bda8b98dd35693f3bcae7
  | 6, 2, 7 => 0xa2e6385dd36bd5a2b9e8b9e26374d5a3bc8c7a968b98dd3568ef265c00a2e7874d5a368ae6a2e6374d5a4f0ef0ade8b98dd35690b3bccf7a2e63909d33bcae1ede8b98e5c85dd3568ae7a2e7598dd3568ef2b9e8b98dd3568ef2b80b7a2e6374d5a3bcae009e8b98dd3568ef2b88c7a2e6385dfd74d5a2b9c00a2e6374d5a3bc346a2e63909d33bcae1a5e8b98dd3568ef2b8757
  | 6, 2, 8 => 0xa728b98dfd74d5a3bdea7a2e6374d5a3bcae7a2e6374d5a3bcae149e8b98e17835d3568ae7a2e6374d5a4f0ef1a5e96a2e6374d5a3bc8070028b98dd3528ef2b9a8b98dd35693c3bc807a2e7798dd3568ef2b9e8b98dd3568ef2b8137a8a8b98dd36755a3bde8b98dd35693c3bc147a2e6374d5a3bccb2b9e8b98dd3568ef2b8247a728b98dd36755a3bde8b98dd3568ef264607
  | 6, 2, 9 => 0xa2e637f55a3bcae1dde8b98dd3568ef2b85c70028b98e1774d5a17daa5a2e6374d9d568ef70028b98dda74d5a2b9a8b98dd372d5a3bc807a2e6374d6f568ef2b9e8b98dd37315a3bcae7a2e6374d5a514ef265c00a2e6374cef2b8176a468b98dd3568ef2b9e8b98dd3568ef2b8777a2e8398dd3568ef2b9c00a2e6374d3c3bc3f6a2e6374d5a3bccf265ea9a2e6374d5a3acae7
  | 6, 2, 10 => 0x28b98dd36555a3bda8b98dd3568ef2b80870028b98dd3568ef1f1a8ba166385dd3568ae7a2e6374d9d568ef33de8b98dd3569303bcae7a968b98dfd74d5a3bde8b9a26374d5a3bcae7a2e63909d3568ef265e8b9c26374d5a3bc8070028b98dd3568ef0c5a8b9e26385dd3568ae7a2e6374d5a3bcae151e8b98dd3568ef38c807aa68b98dd3568ef2a9e8b98dd3568ef2645f7
  | 6, 2, 11 => 0xa2e6374d5a3bcae0ede8b98dd36755a3bc5f7a2e63909d33bcae1dde8b98e2d85dd3568ae7a2e6374d5a3bcae035e8b98dd3568ef2dcae7a2e637f5d3568ef33dea2a2e6374d5a3bcae7a2e6374d5a3bc991c1e9ca2e6374d5a3bcae7a2e63909d33bcae149e8b98dfd74d5a3bc1a7a2e6374d9d569453bde8b98dd36495a3bcae70028b98dd356880149aa1a2e6385dd3568ae7
  | 6, 2, 12 => 0xa5a6374d5a3bcae265c00a2e6374d5a39cae6a2e6374d5a4f0ef149e8b98de674dc7568ef7a2e7074d5a3bcae201e8b98dd3568ef2b8097a2e637f5d3568ef17dc00a2e6374d563bcae60028b98e3174cef2b9a8b98e4274d9d568ef7a2e6374d5a3bcae0a1c00a2e6374cef0fc346a2e6374d5a3bcae285c00a2e6374daf33cae60028b98dd3569273bda8b98dfd74d5a514ef7
  | 6, 2, 13 => 0xa2e6374d5a3bcae069e9ca2e6374d523bcae70028b98e4285d5a2b9a8b98dd36755a3bc707a2e63909fd74d5a3bde8b98dd3568ef2b8607a2e6374d5a478ef2b9ea5a2e6374d5a3bcae70028b74d5a2b852051a8b98dd35693c3bc777a2e637ddd3568ef265e8b98dd373d5a3bcae7a2e6374d5a3bc990fde8b98dd3568ef2b8617a2e6374d5a3bcae00de8b98e5e74d5a3bcae7
  | 6, 2, 14 => 0xa2e6374d5a514ef2b9e8b98dd35694c3bcae7a2e6374dab568ef2b9e8b98dfd74d5a3bc707a2e6374d9d6455a3bdc00a2e6374d5a3acae6a2e6374d5a3bccf2b9ea9a2e6374d5a3bc807a2e6374d5a3bcae0c1e9ca2e63909d33bcae7a2e6374d7a3bcae1dde96a2e6385dd3568ae70028b74d5a3bcc1051800a2e63568ae1482b6a2e6385dd35693c2b9c00a2e6374d5a3bc1d6
  | 6, 2, 15 => 0x28b98dd3568ef2a9a8b98e02568ef33cae7a2e6374d5a3bc801f1e8b98e1774dcb568ae7a2e639095a504ef2b9e8b98dd3568ef2b85f70028b98dd874cef2b9a8b98e17568ef358ae7a2e6374d5a488ef369e8b98dd3568ef334ae7a2e6374d9d568ef0fde95a2e6374d5a3bc807a2e6374dac568ef2b9e8b98dd35693c4c0ef7a2e6598dd3568ef2b9e8b9ba6374d5a3bcae7
  | 6, 3, 0 => 0x28b74d5a3bc99051a8b98dd35915a3bcae7a2e6374d5a3bcc82b9e8b98e1774d5a3bc807a2e7b98dd3568ef2b9e8b9c26385dd3568ae7a2e6374d5a3bc801b9e8b98e4274d5a3bcae7a2e6385dd3568e32b9e8b98dfd74d5a3bc3f7a968b98e4274cef2b9c00a2e63815d3568ae6a2e6374dc7568ef265e8b98dd3569523bcae7a2e6374d453bccf2b9e9ca2e6374d5a4f0ef7
  | 6, 3, 1 => 0xa2e6374d5a3bcda265e8b98dd3568ef2b8507a2e637f5d3569423bde8b98dd3568ef2b8707aa28b98dd3568ef2b9e8b98e4274cef33cae70026374d5a3bc80029a8b98dd35795a3bcae7a2e6374d61568ef2b9e8b98dd3568ef2b8917a2e6385dd3569432b9e8b98dd3568ef2b86370028b98e0e74d5a2b9a8b98dd3569273bc807a2e6374d83569453bde8b98dd3568ef37cae7
  | 6, 3, 2 => 0xaae8b98dd3568ef2b9e8b98ddd74d5a3bcae7a2e63909d33bcae17de8b98dd3568ef0ac1d7a2e6374d91568ef2b9e8b98dd3568f93bcae70028b98e4285cef2b9a8b98dd371d9d568ef70028b9fdd3514ef2b9a8b98dd3568ef2b8a77a2e6374d5a4f11e3bdea5a2e6374d5a4f0ef7a2e63909d3514ef2b9c00a2e633bcae0ac246a2e6374d5a3bcae12dc00a2e63568ef2642b6
  | 6, 3, 3 => 0xa2e6374d9d568ef369c0074d5a3bcae0500a6a2e6374d5a5153c3bde8b98dd3568ef2b80c7a2e637ddd3568ef2b9e8b98dd3568ef2b83f7a2e637f5d371d5a3bde8b98e2e74d5a3bcae70028b98dd35d95a3bda8b98dd35693c3bccf70028b74d9d568ef051a8b98dd35e95a3bcae7a2e6374d5a3bcae291e8b9fe6374d5a3bc807a2e6374d5a3bc80029e8b98dd3568ef2b8387
  | 6, 3, 4 => 0x28b98dd3568da33cae7a868b98dd3568ef291e8b98dd35693c3bc5f7002a198dd3538ef2b9800a2e6374d5a2b82060028b7f5d3568ef051800a2e636755a3bc2b6
  | 7, 0, 0 => 0xa868b98dd3568ef2b9e8ba166374d5a3bcae7a2e7898dd3568ef2b9c00a2e6374d5a3bc5f6a2e6374daf568ef2b9e8b98e5c74d5a3bcae7a2e637f5d3568ef2b9e8b98dd36755a3bcae7a2e6374d5a504ef2b9e8b98dd3568ef2b89970028b98e1774d5a2b9800a2e63568ef2b82b6a2e6374d5a3bcda2b9c00a2dd3568ef2b8146a2e6374dc7568ef2b9c00a2e6374d5a3bc806
  | 7, 0, 1 => 0xa2e6374d5a3bcd62b9c00a2e6374d5a3bcae6a2e7f98dd3568ef2b9e8b98dd3568ef2b80a70028b98dfd74d5a3bd80098dd3568ef2b80a60028b98dd36755a3bda8b98e1774d5a3bcae70028b98dd3568ef265aa9a2e6374d5a3bcae70028b98dd3568ae149a8b9c26374d5a3bcae7a2e6374d5a3bce32b9e8b98dd372d5a3bcae7a5a8b98dd3568ef2b9e8b98dd35693c3bcae7
  | 7, 0, 2 => 0xa2e63909d3568ef2b9e8b98dd3568ef2b85f7a2e6374d5a514ef2b9e8b98dd3568ef33cae7a968b98dd3568ef2b9e9ca2e6374d5a3bcae7a2e6374d5a3bcae1dde8b98dd3568ef2b85270028b98dd33bcae0fda8b98dd3568ef2b8697a2e6374d5a3bcae201e8b98dd3568ef2b81470028b98dd35693c3bda8b98dd3568ef2b82b70028b98e4274cef2b9a8b98dd35694e3bcae7
  | 7, 0, 3 => 0xa2e6374d5a3bcae0fde8b98dd3568ef2b8707
  | 8, 0, 0 => 0xa2e6374d5a3bcae6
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
  | 0, 0 => 0x1f803fc03c000001f8f0f0f00001c71b3333000000e393333300001f81c3c3c0000001ff00ff000001fffc0003c00000000fffff
  | 0, 1 => 0xe38c000333330071c8000333330fc0e00003c3c000ff800000ff00fffe00000003c00007ffffffff00001fffc0000000000000ffff0
  | 0, 2 => 0xf03fe07fc0000000e301c6000000ffffffffffffc3fff8000fffff0fffe00000000000000000ffff00fc000003fc03c00fc0000f0f0f
  | 0, 3 => 0xe38dc71b3333038e371c6ccccc0e38dc7180003038e300000000000001c71800003c71c8e3900003ffc0ff81c000003803700600000
  | 0, 4 => 0xff8dff180003c3f007e00ff00f0fc01f803fc03c3f007e000000f0e3fdc7f80003c00fc01f8f0f0f003f007e3c3c3c00fc01f80000f
  | 0, 5 => 0xc001800303fffffffffffffffffe000000003fffffffffffffffffffffc0003fffff800000000f0001fffc00003c0007fff00000
  | 0, 6 => 0xe38dc7180333038e301c6ccccc0038dc71b3333000e301c600cc00038c000000000000001c600000f007200e400cc3c0038007000f0
  | 0, 7 => 0xf03fe07fc03fc3c0ff800000000f000007fc0000000e301c600ff000000000003fc000ff01fe00fc0003f007e003c3c00fc01f800f00
  | 0, 8 => 0xe00dc71b33330380370060c0c00e00c0000000000000700600000f1c0238040c0c3ffffffff00fffffffe07fffffffc0fffffffffff
  | 0, 9 => 0xe00dc0183c3c0000000000f0f00fc0df8183c3003f007e000f00f0fc01f8003c00038e371c60ccc00e38dc7183033038e37006ccccc
  | 0, 10 => 0xffffffffc3ffc0000000000fff0ffffffffc3c3fffffffe07fffffffc0ffffffffffff03fe070f0f0ffc0e000000003c0007e0700000
  | 0, 11 => 0xf1c7238e4ccccfc71c800000000f000038e40000000000000333300fc01f800cc03c07000e0033003003f007e0c0c3c001c003830303
  | 0, 12 => 0x7000000000000000c0c0000000000300033ff1ffe3f3f3f3f1ffe3ffccffcfffffffff3333fffffe38e7fffffc71cfffffffff
  | 0, 13 => 0xe00000000000000007000000000000000033000000e301c6c0ccc003f007e30303c38e371c6c0c0c0038007030303000e0000000000
  | 0, 14 => 0x33330000000000000000000000000000038e071c0ccc0c0e00dc01b303303f007e00cc00f0e38dc71b3003038007000cc00c
  | 0, 15 => 0x7000000000000007000000000000000000000e001c0033333000e001c0ccccc0e00dc01b3330000e301c6cccc0
  | 1, 0 => 0x1c71b00030380371c60c0c00038dc7180330038e371c60000c00001ffffffffc00007fff0000000001c71b33330000071c600000
  | 1, 1 => 0xe001c00330030380000000000000001c71b3000000e071c6c0c0c00381c7180000000e001c0c0c0c00380000000000000071c6c0c00
  | 1, 2 => 0x381c71b33330000071c6cccc000001c7180000000000000cccc00000000000000038e071c6ccc0c0e001c71b30030380071c600000
  | 1, 3 => 0xe38c00030300038e30000c000c0e38dc0183030038e301c600cc00e38dc7180003038e30000ccccc0e38c000000000380071c6ccccc
  | 1, 4 => 0xe38c00033330038e30000000000e38dc7033303038e37000cc00c0e38dc0000000038e30000cc0000e38c07030303038e301c000000
  | 1, 5 => 0xe38dc71bffffc38e371c6ccccc0e38dc71b3330038e371c6cc00c0e38dc71b0303038e371c6000000e38dc0033333038e301c0ccccc
  | 1, 6 => 0xe38dffffffffc38e37fffccccc0e38dc71bffff038e37fc6ffccf0e38dc7fbf3f3c38e37fc7cfcfc0e38dc7ff33ff038e37fffccccf
  | 1, 7 => 0xfffe0003ffffc3fff8000000000e38dc71bffff03fe371c6ffccf0e3fdc71bf3f3c3fe3f1c6cfcfc0e3ffc71b33ff03ffff1c6ccccf
  | 1, 8 => 0xe38dc71b33ff038ff71feccfccfffffffff3333c3fe37fc6ccccf0e3fdc7fb3333c3ffffffffffff0ffffc71bffffc3ffff1c6ccccc
  | 1, 9 => 0x3c003c00000000000000000000000000000000000f0000fff8fff1f3f3f038e371c6cfcfc0ff8dff1b3f333f8fff1ffccffc
  | 1, 10 => 0x3800703c3c3000000000f0f00000000000000000000000000000003800703c303c001c0038f030f0fc01f803c003c00fc01f8f000f
  | 1, 11 => 0x7e3c003c000001f800000000000003c003c00e001f8c0c0c003f007e00003c000001f8000000000000000000000000000f0f0f
  | 1, 12 => 0x3f00003c003c00fc000000000003f007030303000fc01f80000f003f0000000000000001f8f0f0f0000007e3c3c0000e001f8f0c0f
  | 1, 13 => 0x3f007e3c3c3c00fc01f8f0f00003f007e3c003c00fc01f8c0c0c003f007e00000000fc0000f0f0f003f00003c3c0000fc01c0f0c0f
  | 1, 14 => 0x3fc07fbc3c3c3fff81f8fffff003f007e3ffffc00ff81f8f0fff003f1ffffffffc00fc01f8fffff003f007ffc3ffc00fc01f8fffff
  | 1, 15 => 0xf03fe07ffc3ffc00ff01fef0fff003f007e3c3ffc00ff01fef0fcf003fc07e3c3c3c00fc01fef0f0ffffffffffc3c3c38ff71fef0f0f
  | 2, 0 => 0x1c71bc003c38e371c6ccccc00001c7180000038e371c6fcccc0e001c003f003fc7fc8ff9f3f3f003f007e3cfcfc07000e00f300f
  | 2, 1 => 0x1c7180000000000000fcfc00e3f1c7e3f3c3c00fc01f8fcf0f0e38dc71bf333c38e30000f000f0e38dc71b3333038e3000000000
  | 2, 2 => 0x3f007e3c3c3c00fc01f8f0f0f0e38dc71bf3f3038e30000f0f000e38dc71b3333038e300000000000001c71bc3c0038e371c6ccccc
  | 2, 3 => 0xe38c000000000000071fe000000000007e000000000071c6000000000000000000038e371c6fcfcf003fc07fbf3f3c00fc01f8fcfcf
  | 2, 4 => 0x3f1c7fbc3c3c00fc01f8f0f0f003f007e3c3c3c00fc71c600000003f000000000038e371feccccc0e38c07e00000038e371c6ccccc
  | 2, 5 => 0x3f1c7fbf3f3c00fc01f8fcfcf003f007e3c3c3c38e371fefcfcc00001c7fbf3f0038fc71fefcf0f0e38dc7fbf333c380071fefc00f
  | 2, 6 => 0xe3fdc71bf3f3038ff0000fcfc00e3fdc7e3f3c3c38ff71c6fcccf0e3fdc003f003c38ff01f8f0f0f0e3fdc71b3333038ff000000000
  | 2, 7 => 0x3ffff1fefffff0e3fdffffffffc38ff71fefcfcf0e3fdc7fbc3c3c38ff71feccccc0e3fdc7f80000038ff01f8fcfcf
  | 2, 8 => 0xe001f803300303f007e000000f00001f800000000000000000000000000003fc03c38007000ff00c000000003fc0000000000000000
  | 2, 9 => 0xfc01f8000003c3f0000000000000001f803fc03c00007e00ff0000e001f803f003c00007e00f000f00001f8000000000000000f000f
  | 2, 10 => 0xfc01f803300303f007e00000000fc000003fc03c3f000000ff0000fc01c003f003c3f000000f000f0fc000000000003f007000cc00c
  | 2, 11 => 0xfc0ff803fc3fc3f007ffffffff0fc01f803ffffc3f007e07ff0ff0fc01f803ffffc3f007e00ff00f0fc01f803fc0003f007e00f000f
  | 2, 12 => 0xfc0df81bfc33c3f037e00ff00f0fc01f81bfc03fffffffffff00f0ff8dff1bfc03c3f037e06ff00f0fffff803ffffc3f007e00fffff
  | 2, 13 => 0x3ff3003fe07fc0ffc0f0fc01f803ff03fff1cfe39ff33f0fc01f803fccffff03fe07ff0ff0fc0df81bfc3fc3f007e00ff0ff
  | 2, 14 => 0xe38dc71bff33c38e371c6ffccc0e38c0003fc00038e371c6ccccc0e38c000000000000071c6ff0000e38dc71b33330000071c600000
  | 2, 15 => 0x1ff180000000007e000000000001c7180000000000000000000fc0df81bff33c3f007e00ffccf0fc01f803fc03c3f007e00ff00f
  | 3, 0 => 0xfc01c718000003f000000000000e38dff1bf333c00e07fc6f0c0f0e38dff1b3333038e37e00000000e38dc71b3333038e3000000000
  | 3, 1 => 0xfc01f803ff33c3f007e00ff00f0e38dff1bff33000007fc6ffcc00ff81ff1bff03c3f007fc6ff00f0fc01f803fc03c3f007e00ff00f
  | 3, 2 => 0xff8c0003ff3003fe37fc0ffc0f0ff8df803fc03c3fe371c6fcccf0ff8c0703c303c3fe371c6ccccc0ff8c0000000003f007fc6ffccf
  | 3, 3 => 0xffffff1bffffc3fe37ffffffff0ff8dff1bff33c3fe37fc6ff00f0ff8dff1b333303fe37fc6000000ff8df803ff33c3fe371c6ffccc
  | 3, 4 => 0x1ffe0000003f007e00fff0f0fc01f803fc03c3f007e00ff00f003f007e3ffc3c00fc01f8f0f0f003f007e3c3c3c00000000fff00
  | 3, 5 => 0xfff1ffe3ffc3c3ffc7e00ff00f0fff007e3c3c3c3ffc0000000000fc01ffe3fc03c3f007e00ff00f003f1ffe3c3c3c00fc01f8f0f0f
  | 3, 6 => 0x3f007e3c3c3c38e37ffeccccc00001fff8000003fe37fc6fffcf0fc01f803fff3c38ff71fefffcf003f007e3fff3c38e371c6fffcc
  | 3, 7 => 0xfffdc71b333303fff0000000000fff1fffbffc3c3fe37ffeffccf0fc01fffbfc03c3f007e00ff00f0e3fdfffbf3f3c00fc7ffef0f0f
  | 3, 8 => 0xfffdfffbfff3c3fff7ff8fff0f0fffdff1bff33c3fff7e00ff00f0fffdc7fbf3f3c3fff01f8f0f0f
  | 3, 9 => 0xff000000000003c3c0000000000cccc00000000000000000000000ff000000000003c3c0000000000cccc0
  | 3, 10 => 0x38c071bfffc03fff8000fffff00001ffffffffc00000000fffff000000003fffc000000000ff000000000003c3c0000000000cccc0
  | 3, 11 => 0x38007000ffffc003800703ffff000000000ffffcf1c7238e7fffcfff03fe07ffff00e00dc01bfffc3c0ff81ffffff0
  | 3, 12 => 0x381c71bc3c3038e371c6ccccc0e38c00000000038e371c6ccccc0e38c000000000000071c60000000000000000000000071c600000
  | 3, 13 => 0x381c71bffff0000071c6ffff0000000003fffc0000071c6000000000000000000038e371c6ffccc0e001c71bfc03038e371c6fcfcc
  | 3, 14 => 0xe38c0003fffc038e371c6ffccc0e38dc003fc03038e371c6fcfcc0e38c0703c3c3038e371c6ccccc0e38c000000000380071c6ffffc
  | 3, 15 => 0xffffc71bffffc38e37ffffffff0e38dc71bffff038e371c6ffff00e38dc71b3333038e371c6000000e38dc003ffff038e301c0ffffc
  | 4, 0 => 0x7e3fc03c00fc01f8fcfcf003f007e3c3c3c00fc01f8f0f0f0000007e00000000000000fffff000000003fffc000000000ffff0
  | 4, 1 => 0x3f007e3f3f3c00fc01f8f0f0f003f0000000000000001f8fffff000000003ffffc000001f8ffff0000000003fffc000fc01f8fff0f
  | 4, 2 => 0x3f007e3ffffc00fc01f8ffff0003f007e3c3c3c00fc01f800000003f00003ffffc00fc0000ffff0003f007e3ffc3c00fc0000ff00f
  | 4, 3 => 0xe3fdc7fbf3f3c00fc71fef0f0f003f007e3c3c3c00fc01f8f0f0f0e38dc7fb33330000071fe000000e38dc71bffffc00ff01fefffff
  | 4, 4 => 0xe3fdc71b3333038ff000000000003f1c7fbffffc00fc01f8fffff003f007e3c3c3c38e371feffffc00001c7fbfffc000000000ffff0
  | 4, 5 => 0x1f803c3c3c00007e00000000e3fdc7fbffffc38ff01f8fffff0e3fdc71bffff038ff0000ffff00e3fdc7fbf3f3c38ff01f8f0f0f
  | 4, 6 => 0x1f803ffffc00000000fffff00001f803fffc000000000ffff00fc01f803ffc3c3f007e00ffccf0fc01f803fc03c3f007e00ff00f
  | 4, 7 => 0xfc01f800000003f000000fffff0fc000003fffc03f007e00fff0f0fc01f803ff33c3f007e00ff00f0fc000003c3c3c3f00000000000
  | 4, 8 => 0xfc01f803fc03c3f007e00ff00f0e38dff1b3333000007fc6000000fc0df81bffffc3f007e00fffff0fc01f803fffc03f007e00ff00f
  | 4, 9 => 0xfc01ff1bffffc3f007e00fffff0fc01f803fc03c38e37fc6ffffc00001ff1bfffc000000000ffff00ff8dff1bff33c3f007fc6ff00f
  | 4, 10 => 0xff8dff1bffffc3fe37e00fffff0ff8dc71bffff03fe30000ffff00ff8dff1bff33c3fe37e00ff00f0ff8dc71b333303fe3000000000
  | 4, 11 => 0xf0001f80000003c00001f800000f0001c71800003c0000000000000fffdfffbffffc3fff00000000000001fff8000003ffc7ff8fffff
  | 4, 12 => 0xffc0ffffc3c3c3c0ffffff00ff0ffffffffc0003fc0007fffffffff0001fffc00003c0007e0000000f000007e000003c000000000000
  | 4, 13 => 0xfe38dfffc00003f8e371c6cccccfe38c000000003c0007fffcccc0f0001fffc00003f8007fffcc00cf0381ffff03033c71cffff33333
  | 4, 14 => 0xf03f1fffc00003c0fc01f8f0f0ff03f0000000003c0007ffff0f00f0001fffc00003c0007ffff000ff0001fffc00003f8e37fffccccc
  | 4, 15 => 0xffc01fffffc03fff007fff00000ffc01f803fc03fff00000000000f0001fffffc003c0007fff00000fe3fdfffff3f3fc0fc7ffff0f0f
  | 5, 0 => 0xf03f0000000003f8e37fffffffcf0001fffffffc3c0007fff00000f00000003fffc3c000000000000ffff1ffffffc3fffe37fffffccf
  | 5, 1 => 0xffffff81c3c3c3ffff81ff00ff0ffffffffc0003fffff8000fffffffffe000000003ff007ffffffffffc00000000003c0fc7ffffffff
  | 5, 2 => 0xffffe000000003fffff1c6cccccfffffc71800003ffff8000cccc0ffffe000000003fffff000cc00cffffe070303033ffff8e3933333
  | 5, 3 => 0xffffe0003fc003ffff800000000fffffc7fbf3f3fffff81f8f0f0fffffe07e000003ffff8000f0f00ffffe000000003ffff8000f000f
  | 5, 4 => 0xffffe07e3ffffffffff1c6ffffcffffe0003fffc3ffff800000000fffffffe3ffc3fffffffc6ffccfffffff803fc03ffffffe0000000
  | 5, 5 => 0xffffffffffffc3ffffffffff00ffffffffffc3c3fffffffffcccccffffffffc00003fffffe00fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd92154014000012d85050500000c30911110000006191111100000900c141400000009300550000004920000140000000000000
  | 0, 1 => 0x6184000222220030c800022222048060000282800049800000aa002490000000028000036db5555500000db6d555540000249355550
  | 0, 2 => 0x30248049000000408201040000006db6db6fffffc1b6d8000aaaaa06db60002aaaa812498000aaaa006c900002a8028096c0000a0a0a
  | 0, 3 => 0x1e38d45122223068a271c64444c1a28945100003068a24104000081820945100001185140a2800003590092010000006002400400000
  | 0, 4 => 0x5b6996d300003d3f245a48aa00f4b491f9215403d2d245a480000f3a6d94db00003c89fc1368a0a0f226d04fe14143c89b413680000f
  | 0, 5 => 0x1000c001800301ffffdb6caaaaf7ffff2492aaaa9edb67fff5555f7b6d96db00003dedb649240000a79249fffd55555e4925b6c00005
  | 0, 6 => 0x1a38d47180333058e3018688cc81030cc7191331040c3018600cc01030c0410022004082018600440a006200c400cc240038007000f0
  | 0, 7 => 0xb036e06dc03fc2c0db812400aa0b024806dc0154240cb819700ff080126024c03fc0c0db01b600fc0227f04fe003c3c80d801b000f00
  | 0, 8 => 0x1c00dc31931310700360060c0c01c00d0010202006002600604040c180230040c0c3edffdbff00fffb6ffe06deabfeac0dbb7ff55ff5
  | 0, 9 => 0x9c80f901c3c3c21201a4030f0f05d80db0183c3013f247e480f00f4d801b0003c00070c361860ccc01e28dc51830330786360068c8c8
  | 0, 10 => 0xfdb6fb6dc3ffc21249a4930fff0ffedffdbc3c3ff7f6fec07afafadd80ffb7d7d7d77603ec070f0f0dd80f20102828364026c0705050
  | 0, 11 => 0xe1c7238e4ccccf871c882022222e104038e44444602088411333304bc917920cc03d07040e0833003226f04de0c0c3c811c023830303
  | 0, 12 => 0x20047010101000400080c0c0002080410300033f71fee3f3f3f3f1f7e3efccffcfefbedf7d3333fe7df638e6eeeef871cbefb77777
  | 0, 13 => 0xe08100022002020007040440040400080033000048e311c6c0ccc227d04fa30303c68e251c4c0c0c0238047030303008e0010080808
  | 0, 14 => 0x4104820b3330010410000888800000082091110038e071c0ccc0c1e08dc11b303313d247a48cc00f1e289c5133003038207040cc00c
  | 0, 15 => 0x1820986191110060827144440041820947110101060824104000000e185c30b3333018e131c2ccccc1c10d821b3330050c32186cccc0
  | 1, 0 => 0x1a289c71b11130708371c64c4c41830dc7191331068a271c64444c18209df7d55554608277df5555518209c71911110608271c644444
  | 1, 1 => 0x1e289c5133003078a24104880081c209c71b3111068e271c6c4c4c1a389c71b1313068e251c4c0c0c1a38904120202060c271c6c4c44
  | 1, 2 => 0x1e38dc71b3333070c371c6cccc41c30dc71b3331070c36186cccc01c30d04122220078e271c6ccc4c1e289c71b3113078a271c6cc44c
  | 1, 3 => 0x1e38d06132322078e35144c888c1e38d841a3232078e3418688cc81e38d45122223078e34104888881e38d04122222078e371c6ccccc
  | 1, 4 => 0x1e38d861b3332078e36186cccc81e38dc7133323078e37144cc88c1e38dc5133223078e36104cc8881e38d47132323078e351c4c8c8c
  | 1, 5 => 0x1e38dc71b3333078e371c6ccccc1e38dc71b3333078e371c6ccccc1e38dc71b3333078e371c6ccccc1e38dc71b3333078e371c6ccccc
  | 1, 6 => 0x1e38ddf7f7777478e377dfddddd1e38dd75f7777078e377ceddccd1e38dcf7b7373478e375c7cdcdc1e38dc75f3377078e373ceccccd
  | 1, 7 => 0x1efbf0412aaaa87befc104aaaaa1ebafc71bbbbb07be771c6eecce1e7bdc71bb3b387ae3f1c6cecec1e3afc71b33bb079e771c6cccce
  | 1, 8 => 0x9e3afc75f33ff0f8fb71f6ccfcc7f7ddefbb3333d7de77bceccccf3e7ddcfbb3333c7beff7dffffff1efbfc71bbbbb87beff1c6eeeee
  | 1, 9 => 0x24904923c003c09240000a000a0000049214001400000000f0000dfb8ff71f3f3f27ae3f5c7cfcfc5fb8df71b3f332f8fbf1f7ccffc
  | 1, 10 => 0x23a04743c3c3000480090f0f00001200002828000000009050500027904f23c303c893c1278f030f4b4916923c003c89b41368f000f
  | 1, 11 => 0x226d04fe3c143c89b413f8f050f226d04da3c003c88f013f8d0d0d226d04fe14143c809013f85050520240048000000096c12d8f0f0f
  | 1, 12 => 0x227f04da3c283c89fc1368f0a0f227f047838383889fc1368a0a0f227f004828282889fc13f8f0f0f203604fe3c3c1489f413f8f0d0f
  | 1, 13 => 0x227f04fe3c3c3c89fc13f8f0f0f227f04fe3c3c3c89fc13f8f0f0f227f04fe3c3c3c89fc13f8f0f0f227f006c3c3c2889fc13e8f0e0f
  | 1, 14 => 0x327f84ff3c3c3c9bfd93f8fafaf26ff64fe3ebebc89fd93f8f0faf227f0dfefd7d7c89fc37fbf5f5f227f04fefc3d7c89fc13f8f0f0f
  | 1, 15 => 0xb27fe4fffc3ffec9ff93fff0fffa27f64fefc3ffcc9ff13fef0fcf327fc4ff3c3e3cc9fe13fef0f4f7b7f96ff3c3c3ce9fe53fcf0f0f
  | 2, 0 => 0x1a699cf3bd113c78e373cedcccd18209cf395111478e371c6fcccc0e491c923f003f8ffc9ff9f3f3fa2ff25fe7cfcfd0f241e48f300f
  | 2, 1 => 0x18209c7595151010492092fcfc02e7f1cfe3f3c3c99fc33f8fcf0f1e79dcf3bf333c79e7534cf888f1e79dc71bb333879e74104a888a
  | 2, 2 => 0x267f44fe3e3e3c89fc33faf4f4f1e3adc75bf3f3078eb4194f8f881e3adc71bb3b3078eb4104a8a8818329c75bd3d1078e371d6dcdcc
  | 2, 3 => 0x3e3cd049222220e09273fe54545382494ff141414e09271e6444443824904900000079ef73defcfcf367fccffbf3f3c99fd33fafcfcf
  | 2, 4 => 0x3a7f9cffbd3d3ce9fe73fef4f4f3a7f94ff3c3c3ce9fe71e6e4e4e3a7f9049282828f8f373fedcdcd3e3cd4ff363634f8f371e6ccccc
  | 2, 5 => 0x3e7fdcffbf3f3cf9ff73fefcfcf3e7fd4ff3e3e3cf8fb73fefcfcd3c36dcffbf3f14f9fe73fefcf4f3e7ddcffbf373cf9b673fefc54f
  | 2, 6 => 0x3e7fdc7dbf3f38f9ff61b6fcfca3e7fdcff3f3e3cf9ff73eefcecf3e7fdcdb3f2a3cf9ff53fcf8f8f3e7fdc79bb3b38f9ff4124a8a8a
  | 2, 7 => 0x900154000fbfff3fefefef3e7fddffff7f7cf9ff73fefcfcf3e7fdcffbf3f3cf9ff73fefcfcf3e7fdcffbf3f3cf9ff73fefcfcf
  | 2, 8 => 0x4f081f923740352d247e485500f49001f92154015240048000000006c90d923fc03c3a207440ff00c048009003fc00012000000aa000
  | 2, 9 => 0x4fc916922a803d3f244800aa00a4fc91f923fc03d36007e48ff0054f491f923f403d2d247e48f500f4b491f923d403d2d245a48f000f
  | 2, 10 => 0x4fc91f923fc03d3f247e48ff00f4fc91f923fc03d3f246c00ff00a4fc91e923f803d3f245a48fa00f4fc916923e803d3f247840ee00e
  | 2, 11 => 0x4fc97f923fc2bd3f247edbff55f4fc91fb6ffd57d3f247e4bff05f4fc91f923fc03d3f247e48ff00f4fc91f923fc03d3f247e48ff00f
  | 2, 12 => 0x5fc9df93bfc33d7f277e4cff08f5fc99f93bfc13dffb67f6cff00f5fe99fd33fc03d7f267e4cff00f4fdb7f923feabd3f6dfe48ffaaf
  | 2, 13 => 0x4904920bff3013fe47fc8ffc0f4fd91fb23ff03fbf3cfe79ff33fcfcb3f967fccff7f27fe4fff0ffdfc9ff93ffc3ff3f25fe4bff0ff
  | 2, 14 => 0x1ef9ddf3bff33c7ae375c6ffccc1eb8d9413fe2207ae371c6eeccc1eb8d0412aa220728275c6ff4441e38dd71b77330608275c655444
  | 2, 15 => 0x59209ff395511564827f4c5500559209e7191111164824904000005fd9dfb3bff33d3f657ecaffccf4fd95f923fe23d3f247ecaff44f
  | 3, 0 => 0x5fe99e71bb91397fa64904aa00a5f79dff3bf733d6de67fcef5c4f5f38dff3b773357ce37f4cdd88d5f38de71b333317ce3490488888
  | 3, 1 => 0x5ff9dff3bff33d7fe77f4cff88f5fb8dff3bff33576c37fceffcc55ff99ff3bff13d7fa67fceff44f5fe99ff3bfd13d7fa67f4cff00f
  | 3, 2 => 0x5ff9db61bff3297fe77fccffc8f5ff9dfd33fe23d7fe77bcefeccf5ff9d6f33eb23d7fe779c6eecce5ff9d2412aa2297fe77fceffccf
  | 3, 3 => 0x5ffbfff3bffbbd7fe77fdfffddf5ff9dff3bff33d7fe77fceffccf5ff9dff3bff33d7fe77fceffccf5ff9dff3bff33d7fe77dc6ffcce
  | 3, 4 => 0x69241ffe1554153f6c7ed8fff0f4fdb1f923fe83d3f247ed8ff50f26ff0dfe3ffc3c9bfc13f8faf0f227f0dfe3d7c3c12482490fff00
  | 3, 5 => 0x6fff1ffe3ffc3dbffc7f68ffa0f6fff16fe3ebc3dbffc4920aaa0a6fed1ffe3fd43dbfb47f68ff00f6b7f1ffe3d7c3dadfc5bf8f0f0f
  | 3, 6 => 0x7b7f96ff3c3c3dfcf37ffedddcd79249fff9555157fef7fdefffcf4fdb5fb6bfff3cfbff77fefffcf26ff4dfebfff3c7aeb75d6fffcc
  | 3, 7 => 0x7fffde79bbbb39ffff4924aaa8a7fff9fffbffd3dfff77ffeffdcf7fed9fffbfd53dffb67f6cff00f7f7fdfffbf7f3dedfe7ffef5f4f
  | 3, 8 => 0x80000924d5554200000000000007fffdfffbfff3dffff7ffcfff8f7fffdffbbffb3dffff7f6cffa8f7fffdeffbfbf3dffff5bfcfaf8f
  | 3, 9 => 0x84926924ffffc21249a400ffaa0849260243ebe821249a082eeee0849260002aaa8212002493ff55080120924fd7d4210412493dddd0
  | 3, 10 => 0x94b2e965ffffc21b6da493ffffa84926db6ffffd61249a493ffff084926924ffffc21249a493ffff084926924ffffc21249a493ffff0
  | 3, 11 => 0x982090410000023a69f4d3ffffc86ba6d74fffff21a69b4d3ffffce5d76baeffffcf764bec97ffff09c92f925ffffc2d2dba5b7ffff0
  | 3, 12 => 0x9a3a9d75fd7d7278e375d7ddddc9e38d965f7776278e371c6ccccc9e38d041222222608275d75555498209965d55542608271c644444
  | 3, 13 => 0x9ebafd75fffff272cbf5d7ffff49cb2f965ffffc272cbf1c6eeee49cb2f0412aaa827ae375d7ffddc9ea89d75ffd57278eb75d7fdfdc
  | 3, 14 => 0x9ebaf965ffffe27aebf5c6ffeec9ebafd513feab27aebf1d6fefec9ebaf4753ebeb27aebf1c6eeeec9ebaf0412aaaa27aebf5d7ffffc
  | 3, 15 => 0x9efbfd75fffffa7aebf7dfffffd9ebafd75fffff27aebf5d7ffffc9ebafd75fffff27aebf5d7ffffc9ebafd75fffff27aebf5d7ffffc
  | 4, 0 => 0xa6ed0dfeffd57e99fd37fbfdfdfa27f0dfefd7d7e89fc13f8f0f0fa0240dfed555561b6db6dbfffff86db6924ffffea1249b6dbffff5
  | 4, 1 => 0xa6ff6cfebfbfbe9bfd93f8fafafa6ff60482aaaaa9bfdb7fbfffffa6ff6dfefffffe92d9b7fbffff5a4b6696cffffc29bfc37fbfff5f
  | 4, 2 => 0xa6ff6dfefffffe9bfdb7fbfffffa6ff6dfefffffe9bfdb7fbfffffa6ff6dfefffffe9bfda5b3ffffaa6ff6dfe3ffebe9bfdb768ffaaf
  | 4, 3 => 0xbe7fddffff7f7ee9fe77fff5f5fba7f9dfffd7d7ee9fe53fcf0f0fbe3cddfff77776e09277ff555559efbfdf7fffffedbffb7fffffff
  | 4, 4 => 0xbefffc79bbbbbafbffc124aaaaabefffdfffffffefbfff7fffffffbefff4ff3ebebefafbf7ffffffdbcb6fdffffffd6f2dbe5b7ffff0
  | 4, 5 => 0xcb5b1fb6fd7d7f24007edb55555befffdfffffffefbfff7fffffffbefffd7dfffffafbffe5b7ffffabefffcffbfbfbefbffd3fcfafaf
  | 4, 6 => 0xcfdb7fb6ffffff3f6dfedbfffffcd927fb6ffffd73649ec93ffff0cfdb1fb6fffd7f3f657edbffddfcfc91fb6ffd57f3f247e48ff00f
  | 4, 7 => 0xcfdb7fb6ffffff3f6dfedbfffffcfdb7b24ffffeb3f6dfed8fffafcfdb7fb2bffbbf3f6dfe48ffaafcfdb76b63ebebf3f6dc800aaaaa
  | 4, 8 => 0xdfe99ff7ffd57f7fa67f4cff00fdf38dff7f7777764827fdf55555dfdbffb7ffffff3f6dfedbfffffcfdb7fb6ffffff3f6dfedbfffff
  | 4, 9 => 0xdffbfff7ffffff7fefffdffffffdffbffd33feabf7eebffdfffffdddb2fff7ffffd776cbed97ffff0dff9dff7fff77f7fa67fdfff55f
  | 4, 10 => 0xdffbfff7ffffff7fefffdffffffdffbff75fffffb7fefed97ffffadffbfff3bffbbf7fefff4cffaafdffbfe71bbbbbb7fefc904aaaaa
  | 4, 11 => 0xf9249fdb154017e4925bfc50505f9249e79911113e492492400000ffffffffffffffffffc924aaaaaf9249fffd55557bffdfffbfffff
  | 4, 12 => 0xfda4ffffd7d7d7e4dbffff55ff5fb6d9fffd5557fe4927fff55555f9249fffd55557e4927fff55555f9249fffd55557e4926db755550
  | 4, 13 => 0xff3cdffff77777fcf379e6cccccff3cd249222223f4d37fffdddd5fd34dffff77757fcb27fffdd55dfb3c9ffff57577e79effff77777
  | 4, 14 => 0xfb7f9ffffd7d7fedfe5bfcf0f0ffb7f924928282be4da7ffff5f55f9369ffffd7d57edb67ffff555ffb6d9ffffd557ffcf37fffddddd
  | 4, 15 => 0xffed9fffffd57fffb67fffff55fffed9fdb3fc03fffb64924aa00afda49fffffd557f6927fffff555ff7fdfffff7f7fedfe7ffff5f5f
  | 5, 0 => 0xfffff2492aaaabfefbffffffffdfdb6ffffffffd7f6dbffffffff5fdb6fb6dffffc3f6dbc924aaaa0ffff9ffffffd7ffff77fffffddf
  | 5, 1 => 0xfffffb49ebebebffffc9b7aaffafffff6db2aaabfffffc924aaaaafffff2492aaaabffffffffffffffffff2492aaaabfffffffffffff
  | 5, 2 => 0xfffff6db3eaabffffff9e6eeeeefffffe79bbbbbbffffe9a6eeeeafffffa69bbbbabfffff964eeaaefffff6793ababbffffcf3dbbbbb
  | 5, 3 => 0xfffffb493feaabffffed24ffaaafffffeffbfbfbfffffdbfcfafaffffff6ff3ebebfffffc9b4fafaafffff26d3ebeabffffdb6cfaaaf
  | 5, 4 => 0xfffffffffffffffffffdf7ffffefffffb6dffffebffffedb7ffffaffffffff3ffebfffffffeeffeefffffffdb3feabfffffff6cffaaf
  | 5, 5 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 686 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 686 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 686 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 686 then wireAt i else 0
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
private theorem z2_c0 : span (Z 2) 2 0 = true := by decide +kernel
private theorem z2_b0 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok z2_c0
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := z2_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 32 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 32 → Z 3 i = true := span_ok z3_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c1 : span (Z 3) 7 32 = true := by decide +kernel
private theorem z3_b1 : ∀ i, 32 ≤ i → i < 39 → Z 3 i = true := span_ok z3_c1
private theorem z3_m0_0 : ∀ i, 0 ≤ i → i < 39 → Z 3 i = true := range_split z3_b0 z3_b1
private theorem z3 : ∀ i, 0 ≤ i → i < 39 → Z 3 i = true := z3_m0_0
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
private theorem z4_c9 : span (Z 4) 19 288 = true := by decide +kernel
private theorem z4_b9 : ∀ i, 288 ≤ i → i < 307 → Z 4 i = true := span_ok z4_c9
private theorem z4_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := range_split z4_b0 z4_b1
private theorem z4_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 4 i = true := range_split z4_b2 z4_b3
private theorem z4_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 4 i = true := range_split z4_b4 z4_b5
private theorem z4_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 4 i = true := range_split z4_b6 z4_b7
private theorem z4_m0_4 : ∀ i, 256 ≤ i → i < 307 → Z 4 i = true := range_split z4_b8 z4_b9
private theorem z4_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := range_split z4_m0_0 z4_m0_1
private theorem z4_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 4 i = true := range_split z4_m0_2 z4_m0_3
private theorem z4_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 4 i = true := range_split z4_m1_0 z4_m1_1
private theorem z4_m3_0 : ∀ i, 0 ≤ i → i < 307 → Z 4 i = true := range_split z4_m2_0 z4_m0_4
private theorem z4 : ∀ i, 0 ≤ i → i < 307 → Z 4 i = true := z4_m3_0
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
private theorem z5_c36 : span (Z 5) 25 1152 = true := by decide +kernel
private theorem z5_b36 : ∀ i, 1152 ≤ i → i < 1177 → Z 5 i = true := span_ok z5_c36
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
private theorem z5_m2_4 : ∀ i, 1024 ≤ i → i < 1177 → Z 5 i = true := range_split z5_m1_8 z5_b36
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m2_2 z5_m2_3
private theorem z5_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 5 i = true := range_split z5_m3_0 z5_m3_1
private theorem z5_m5_0 : ∀ i, 0 ≤ i → i < 1177 → Z 5 i = true := range_split z5_m4_0 z5_m2_4
private theorem z5 : ∀ i, 0 ≤ i → i < 1177 → Z 5 i = true := z5_m5_0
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
private theorem z6_c26 : span (Z 6) 7 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 839 → Z 6 i = true := span_ok z6_c26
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
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 839 → Z 6 i = true := range_split z6_m0_12 z6_b26
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 839 → Z 6 i = true := range_split z6_m2_2 z6_m1_6
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 839 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6 : ∀ i, 0 ≤ i → i < 839 → Z 6 i = true := z6_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446462328145707008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462328145707008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446462328145707008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 9 hT6 (by unfold IsConst; decide) low_full

end Six
namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [6, 15]⟩], 16⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 10 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have dep : ∃ x : Fin 7 → Bool, (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
    ⟨fun i => (22 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true) ≠ (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y' true) :=
    ⟨fun i => (22 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_107604__k10.GateElim.gate_elim 6 (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) true u dep nc hu
  have heq : (fun y : Fin 6 → Bool => (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446462328145707008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446462328145707008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_107604__k10.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_107604__k10

theorem PEqualNP.Outside.V_meta_107604__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277169632628318984637472274988924928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_107604__k10.Seven.upper, PEqualNP.Outside.V_meta_107604__k10.Seven.lower⟩
