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

namespace PEqualNP.Outside.V_meta_112819__k11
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

namespace GateElim.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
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

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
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

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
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
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
end GateElim.PermInputs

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
  let x := ((w ^^^ ((w >>> 64) * 0xD6E8FEB86659FD93) ^^^ seed) * 0x9E3779B97F4A7C15) &&& 0xffffffffffffffff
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
def goal_63 : Nat := 0xffffffa0fcc00000ffffffa0fcc00000ffffffa0fcc00000ffffffa0fcc00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(5, 37), (6, 22), (7, 23), (7, 39), (8, 40), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 37), (36, 44), (36, 52), (38, 39), (38, 46), (38, 54)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 38, 38, 38]
def r2sG : List Nat := [37, 22, 23, 39, 40, 41, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 48, 49, 22, 26, 50, 23, 27, 51, 22, 28, 52, 23, 29, 53, 26, 28, 56, 27, 29, 57, 40, 48, 37, 41, 49, 42, 50, 39, 43, 51, 37, 44, 52, 39, 46, 54]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [20998449272346, 38564765637680, 16643420331045, 41863635873814, 41846221118504, 16574918963226, 23253206050096, 27638368836144, 23197708003356, 38573423203877, 41889069540656, 21041299068464, 41871890455600, 27638436469288, 21041298154800, 16656523339045, 16600638956828, 23240489314341, 41945289601046, 16583508891164, 16574919484694, 16574917781530, 27651353620520, 20955734087190, 38590870791461, 41846188284456, 16583458566172, 41871890455088, 16574700067350, 41889070323248, 27638368052528, 27651253540400]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 420
  | 6 => 2162
  | 7 => 1106
  | 8 => 49
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9fd8d70c
  | 4, 0 => 0xfc22364fcdcb4729c21442e9913e93ae6b5c2b4d6a8ce8135f661fe3549e7fd44a193ce439860a4c0f16d42a0a261ed3
  | 5, 0 => 0x256ed4722507204624cff49e24ba7fd3242a857023f9681a23c1417822f8f2a82232073d2206b0dc214bbc94212c8569210111c120bcb9a61fcacef91f487fb41f44884e1f139f521e5fc9061c8f96c91bbe171019cb78d219a56833182eb7c516ec3b10167ce1e415bfb5fe154c810d14c25fdd1453b88d138c13bc137abb8d11a7c21d104ed812100b267a0fb114840ead6b530e3702290d97b3e90d394c950d18d2580c63f6d60beb89510bb96cbc0b00f93c0ad8f4710a3d9e9509eeb55a0923eacb08d1660a079cf48005f3bc9a05942afe054bdea20524cb0405095e8d030086590239595f0208b0e301b9e87e0172d389015e3d1a0115e405003ef4e8
  | 5, 1 => 0x5174657451578346515079bc50dc76335061c99e4fb3ee284f29cdb14e4fa5914de4d0964cae72e84bb4278d4b89cfa34b5936a54a879aa7499cb2c048ea7d8246c025d14626ec0f45e673ea4578f8ff454ea1a4450f90164500136844b8418c43e36d1543ab064742fd187c41a4fc8540aa0b743e400e993b46ad233b2bdd033b2872a13b0adc883aa4f4fb39a09b7e36f83f85362476fa35a3516a35435f20351535643400a15b33d076fe31fd5f383165d36530f337d23048601d30202cf62eef078d2de2d8a32ccc34ee2c4a36022b8c0dea2a5172382a25f61d29144e0928aaf3d627d7402126db7ad426a6da4926a1ee7d25e8b23125a92b562588bfe7
  | 5, 2 => 0x77cf2440778a9902771f1b567688d71b7659f05b76329607752124e97439c67e735d0183723eef6270a6b8ff6f9b9bce6f1768ad6d71990f6c91c2416c27c1016bbcce896b64aec26af9dc4c68845b21684a96206827abe2678c6682678c5ffa672cc50d656685b065504a95649c9c30640edb5c63a0d869636ca43162fada3562ec013b62d940fc6284502962531cc860ab626c5fd9e9c25fbd4d705fae09ac5fa488a95e56b7345e3395865d8b86d65d48dad45b446edc5b3f3d135b0496155abe18635aa655be5a3d00cc594e1eff585c06b357e2d28457bccbeb572d3b7e5720fc465703fc85560e285a55a113235526ebc85523633053d0542053403afc
  | 5, 3 => 0xa4232440a38cbafea30c02dca2dfa836a20c9b2ea1d40dba9f936a3d9e88fdcd9e4218c19d62fec29cfb7b689c4b69a99bead9b59bb8ff209b293cdd9ad427159a1e60fe994e9b6a9839cd5397a02bbe9790661996f8a62896b7a699968698d495f26da1936dae2792f5f48291bf012891a969b690b7183a90733fcd8ff050d48f085c4c8bfe5fe78bcc6c4d8b6e9da48abd6556891a2d8988835a01884857d987c064ea878221198743197d8647ceb084dedcb883ac1cfc83681a4582aa09648299a5e68223b2eb81a534c881521bf280e8f4d57f98b6747ebea6ae7e8e76697d92040b7cc91de47bbcaa4e7bac1ec47a778b5d799a08c4788db8a077e24b1b
  | 5, 4 => 0xc5658246c50eb80fc4b5f2ebc4b44b53c464cfb4c3fc8f25c389328fc3158424c2ebeed2c2611cbfc21268c3c1c6d95ec06a4763c0527765bf10ef9abe72e73fbe349effbdec335cbd9725a6bcc6d318bba0d2a6bb62d607b971ef0fb8dc580ab84c280bb7d063b9b7bee4ddb794f31cb5272485b47128d3b3ce9356b373a6edb3247513b30edda1b0d55c35b0b68054b0b4d9f3af500badaf3eefd8ae605dbdad58c121ad36d147abf6b56baba578eeab732be0ab117e3aab0192c9aa96c5c8aa87f783aa6ff2b6aa2e6f02a95b701ca94fb0eaa905a175a84ab352a75acaf7a619c8f1a586cb7ca574b1b2a52258d4a4e63418a4d09ca6a4b83132a466c85c
  | 5, 5 => 0xe88f9537e7ff5734e7be76e0e7695c52e727e803e5966945e42457fce2cdc7b1e1bc29d4e15e082fe1554205e1528627e0fd236fe0e29ef9e09f5efde000551ddf303d6adeb856d4de4aabd2ddfb9bfeddf09c44ddb8c2f0dd972e43dcdf9b23dc64f137dc45c4c5dc2555e5db4365bbda87a714da6da410d98ba31bd965cc71d849e9c4d769ce4bd699f224d66b66d5d5ea9b37d4aa8c65d46eea8cd450a8f8d411bb37d35a99e0d338c9fed2a68e0bd1e1d7ded1199849d044ec4dcf3139d8cecb8ed3ceb88414cdf96dabcd52b632cc566cfecbcc1aaeca919000ca3d1a8bc92c8e48c8f36cd9c88f4a8bc82dbdbbc76d656cc74f9255c62feb72c60c3837
  | 5, 6 => 0xff54a1f5fefa1c0ffddd14b0fd0d61e1fcbe428afaaa51a8fa82ff5cf976c8f7f86973c9f623a96df60ce76cf5f63b52f5d98bc5f5a8948ef4e7c603f4415842f424565ff3ec6ee2f3c18880f3a3eec7f2f4bb6af2f2f485f2f2dc26f2f2ad76f2b54021f268cb50f2269fd1f11417d8f10cc6cbf09d3e32f099a7f4ef8c2427ee4970bbed177f4debf703ebea3fdcdc
  | 6, 0 => 0x7e8fdfb0798b53d072c6d1f070ad37b06fc084b06c56c7d06b688fe06b19df906aa83e806a973f706a0f18c06945a98067c6af7064e12bb0625450a05f6320805d1bf9105976ff905963a6905942afe0580ac9d0566f290055c00da053de0eb04d91b3504acf9740435a0250431f85c0425e619041fddb2041ed5b4040f9ee503f9f895035d80dc032c26c10328857a028e06ff0268e32c02620266025e5084025da04a023a8346021bc78502148819020885bc01d1a7a201cfc98501ccffa201b0da2c01b052b501a5ad6501915bcb01765b480170127f015e878b015e2b910148469b00d2cec200847360008406df0081e9510044de7a00151d2800094a57
  | 6, 1 => 0xf86ef6d0f85ffeb0f78671a0f7157fb0f41559b0f3e842d0f1d4f220e82e2ef0e7799c10e696beb0e62efad0e5f270a0e3db8130e38b01a0ddef9b40ddbb0630dd920b80dd5ef0e0d8980780d4d0ee80d17f10f0d175e4e0d07f4ba0cee109c0ce5d9e60ce0e7820cb26ec30c8aade10c4cfba40bed97cd0be3ffc30babf0350bab00b30b9658c30b8e07950b8506bb0b7c4e350b374e8d0b3716a10b1d022d0b047a440aae8dce0a608e050a450ed20a3d9e950a27df5f09f35a8909e33d1b09db0e5609d3a310094735c2093cf1d709308a8509283ed708df58de08d010fd08b42be20890e91d088fc13e0885999c0871fc6c084de90c084b23b00846951a
  | 6, 2 => 0x1658483c1642b0ca163a48321631d0491628e4401627d0d115dab27a15c7d8c515ad42331584d33a15231f5a1501900414fbe9f214d4e9af14b67c2e1495a7141492531c147ca2171478c2a51450c3d014421bd71440bb00140f8b8113ef796e1388ab8e1326db1513225d3a131c54d31318cc4c1300680312c4e729128f11a51281ae72125299281246bb57123aa32011e323be11cf2752119f051411912a05117c6c9f11647fb0113b3a131120eaba10db8f9d10d5488e10ce1ec310ca00bc10c2d2d710b44504108d6dfb107ccc2b107504ce1065cf83105df8b2105afeac10583fa81045747f103ea618103cb77710306e62100d1aec0fd3a0d30fc293cc
  | 6, 3 => 0x1df8574c1d9b67cf1d9998ed1d70ab011d6f3fd21d5b138f1d544d791d5365df1d2b5d6f1cb66b061cabdc391ca879d21c87977a1c7200081c3aa9111c1b380d1c1389a81c01cdd81b4b35f61b03cb501aea0eee1adea48c1ade1e521ac90d1a1ab036231a7543dd1a6b01df1a00182819ffae0b19f39cb519c2bfe61995abc919801457195d11de195ba19d1939724f190f85b21904cbc71903006a18ff53d018f7901a18f74e6218a57000186b1afb184b8856184038d518206c8b17e84e8417b577ad17a4fc3a179b16e7178dd166178d603e177036be1768039c1766b2a617442904172c9edc16f2b71316c82cb9169a44a516827204167e16f31672af00
  | 6, 4 => 0x23b8b18123b7c92e2399e48a2391042423844d182375c7d92375690e23708f7423657fba235f7753234d3af12332c8b52320390222ff1e5d22ed074d22d90ce822c3214922a8a9c5227d76022251ff682225c94e222366d922094a8b220256a921f09a2a21dbbd2a21c625b8217c9061215bed4a211687b820f75b5a20f47e3220ad7b24209e212c2092e6042079e9312038b5822028733520274f5020232cb22012dee12001fb171ffca32d1ff5872e1ff381511fddb2491fc1d7dc1face0891fa9db7a1f87832b1f84781b1f5043851f1208151f06bf6b1efe0db01ef4fbe41eb9a3c41eac8e6b1ea40c521e61c7a21e397f181e19c6431e19118e1e080dae
  | 6, 5 => 0x2affde8e2ae09e972aac4f872a624a072a5e4fbe2a5e33db2a5da1ce2a25a1182a10d2a929f1d33629e98c4a29acad442988b0dc2986c81e297ec3c12976556929504b02293ab39028dd2c2b28b1ed9b28b099422881dc0228752437286fe8c1286fd6452849e90d2822e2fa2806c1a427df745227b4092e27b20afd27644d082747ff772747c8d42703204026e44b2626d994be26c3059626b7adad26b68635269c47762686b2d4267e1f67266c06c0265693b4264d853d262c23dc2621347c25fe661125ef2e3425d5c2eb25939c4725826ef3252447f225072046250324b124f23b8224ac957624a9b954247d35e92459ae52243361de23fcbb1023c36239
  | 6, 6 => 0x32a343cb32631be5321213ce315a4b083146f45731066b1730edaa9e30d9089d30cbe07c309c702a307c1e2f30790782306858f4305a5ddd3058c065304c99cb301ff07130171b6d2fe4bf692fd38c0e2fc59a5b2fac589b2f7c77152f7ab92d2f6f14e72f53ef9a2f3f17542f3a0f482eeff8722ed712c62eb90d532e8a1c342e6976b92e672da42e63948d2e61a2d32e5ce8c32e576c1f2e4278472e19b17d2e022f6e2df5eb342df173052dd3b0c72dc80cf12d7c113b2d5221432d2b4a3a2d15b2c82d0087b32cdc82572cab5dc82c8a426a2c6fcbe02c4ad57d2c4a36022c3046c52bce28e12bc607db2ba593ef2b8f08662b2d316e2b1576002b0586a0
  | 6, 7 => 0x38c5fb8638b582173882791f387ed2f33878d7be386a585f38675b0b384ab516381b167138167ae637f3088337afc7eb378b21f737866f113768b0a437334e0e372ec033372947ae370d76eb3708de1e3700066336f346ac36b918a336a75b373687f2d83635d497363250b43626a5f935e0c24735dbd3b535bdf35535bd609135a90238359e05143572f32d3571c98535676a72355c5a49355a3f8f353ea5f8350e620b34ecdbd434de151434d3cd2334c87da2348f5927345bcfe3344a042034477e94343038db33a982f933905d71338db16c335938993334e2be333277b3332e550833292e0733201ef3331d4d4f331a168c32f5c88c32cb4ea932b211fe
  | 6, 8 => 0x42afd5434239891a41f6af7241eccbc241ac7d964195fe364182f41341676f02411f39114114ea4140d13e1d40bc2a0240bba6ab40af25044075203a3fd57fbe3fce893c3f8917d63f7734563f6dc2573f4d2ac13f331af23f2cff073e606ae23e5066bb3e3740d13e3495853e2197f13e1787fc3ddade863dcee1bd3d75b7c83d6186293d58d59a3d1019ec3d0964093ce31c9c3cb0bb203c9b23ae3c998df33c8c569c3c631bf23c4abcc83c144d0b3c0eb80e3beae5fe3b46ad233b1828e53b0d862d3ae911df3ae7d0a73ae393553ad0183e3aa20b103a8941343a7849183a3ec4f93a0d2d5f39efcfc439d94ba639d715a539d5d0ac38e1f44f38ca7f2e
  | 6, 9 => 0x4affe19c4afac5024aef72714ae52d904a93c7734a718d064a5d6e934a5bf5944a5051be4a3a347d49d4a19249bb4f1e49b38f0749aa6efd49363034490a157348dc2ce348d5c2c748d00407489a261d4866a60f4863e41a480ab0f647faf9c947a1a9ce479c8220479bd6974768e364475281cd474a2bc64745c1304712f20746ea8ed446e95f6c46e501f346d93eaa46c37d5746c276fb46ade5e5467978854677a6324661748a464e58e3463e5320462fc52f462b37544623e4c7460a130b46073f5145ecefed45e673ea45e2af2b45d88fcf45ae1bfe4572d42b455c568f455665ca454fc9da452209ab44a77b0d447fdc7343d04444434afcaa43054ed9
  | 6, 10 => 0x5205b3f851d9883e51a9510f5183ee34515e6cf95150d9f751042cd050f3d63550c3a06450a658f45076c93b50723bfc50234e225018a23e4fcbf4c84fbdfb324fbb12c84fb7f2cb4fb45ece4fa863c04fa25b594f9097724f6cd6a04f4337e44f2ad7144f11bffa4eedba2b4ebb874b4ea3ff434e93893b4e6a39784e2f67324def34be4dea550b4d94e8e84d9404604d931f394d69bcbb4d5425494d4ed8184d38f8184d0e0a514cf69ca44ce105324cca02a64c973cc44c90df3d4c4ec5324c4a26764c41a5474c0777b84be88e4d4bdf93bd4bdcf3934bd88e9d4bc75c214bbe19544b89cfa34b69d4bc4b43fc064b3e7ce04b31b3d74b1d9a554b0509e3
  | 6, 11 => 0x5a73293c5a4a35135a14b5e0599f16e6598f40cb597009a05948d5da592e0344592bda1e59261f815918e547591381dd58efcdf258e5c4d458c3bd3f58be436658732acb5799dad3578abe425785ace657701574575a7dd157561487574ccc7f56e07d9656dca13856cf1f195694a49256864f1c5672e7af561c13c355f3d46d55e5d68d55de840055b4877655a11323557ba261555debab550abdec54da236d54d6aa0e54d45cb054d31b0054ccc1b95485cacc546fa0ed5448f6175428fe36541fe29d5415a57f541366c453d9e845539b2a71531b61cf5300150a52f41fe152e5fe1d52d83cd952c4823852b1660a52aeeac6529fba645290449e52384ea7
  | 6, 12 => 0x6294f66f628acc2c627534ba6269df1162697a54624a6bf461e2753e61bfe5ea61aa4e78615ffae86145574c613fe10361313ef8612fbfda60e344ef60cd62da60c3e962608aa5d46082eddc604a91e8603d4ddc5ff654bb5ff46bb55fe8d8e95fdfc4e75fd341775fce5da45fc9a70c5fb4ab965f686caa5f2896395efa38285ee713255ee1a3815ec86be95e82967f5e4e28745e4a2fb15e047cd25df0df425dc0b3195d9e1a625d9d2f0e5d9955205d867cfb5d06d9565c8634b25c6f92b05c22b63d5c04c5af5b95b0215b80a65b5b4934de5b446edc5b3148015b0f21b05b04ea935afc33605ad51d105abdb0d15ab5643b5aae4c025a9fccc95a9d19fa
  | 6, 13 => 0x68fc363068d60ea468d384806896bb9c6842b1ab6814ae6b6806c50167e8ff2067bd829367ab0e37679aee0e67928fc1673f92696734239e671e27a76710b3c06704377b66d0fe6c667ef5c866571e47664c1a9c66484b3c6632b3ca662d86e86628f90d65d63a9a65ccf43a65af112f65ab0aa86581a161657d22846564cbee6552e9ed65188ae464e4416864dfbe9564cf16496498d608649790ec648dba396486675a64678459644ebeb6644cb143644229cf643bdc2a6403955063f4179363e39d6f63cf922163ce05fd63a95cdc63a192d263767e4c6371a4396361f6766354f84263465a256343286f6315827162fada3562d7517862c92c5362995b8a
  | 6, 14 => 0x7094df4c7071a95d703d8e66703d8d15701b844b6fd9253a6fa29ee66f96436a6f8047b06f7019226f4b82346f23e5556f0b8e696f0038e16ebaee2e6eab5bb86ea524106e9c42ba6e75901b6e67fb316e1d4d866dee67e16dc5ca206dc4ff846db54ad66d8d4cc86d7ce4086d58b99b6d327b946d14a57a6d07e3fc6cff0e086cba84516cb350c06c81ad396c73f9c46c6c52136c6352d66c33eb456c138ede6c0d15956c08eb346bfa6d0d6bf6acb06bec80e66bdd55766b9577d26b912da86b8b966a6b3c3e996b3b45946b00f3086af9dc4c6adfeef66a937e0a6a8d10fd6a7be9356a7784b66a77798b6a5b304c69ba27f2699d45c4695fe4d2692ce4c4
  | 6, 15 => 0x78eaae9c78c8c11178c0927c788e6d49788d0a7c7859263477f8ad5177e3398a77e24b1b77c33c6177b8fdbf77a01c55779a970a779a4025775fc391773da9087730f7cf76ed538b76d9592676bfe6e576a6f2ed762b42507617859875ffbf4875f1962675e3984675b15e1c758349f8757b6326755bad64754db8f9752124e9750ac3d874fb71a574dc2a3674d30c5974c31040749da2637461430f73c1b73e73aa2f2d738e49c9738a315a737d9e1e736e908172fee48d72e4e7ad72a4589072870d32727e8ec5727c603f7274a0b8726e1b5a7266c8cd7259383c722597be7206a3bd71a325ef717a91f9715b5fcd715731eb71482fdc70f6101d70e8ab19
  | 6, 16 => 0x803226f5802683fb7ff2d4817fb6138e7f960c2f7f8f54a47f8ce1837f4fc0ba7f26fb997f199e6d7f17fb6c7ec62da27e916e407e7cbed17e758d677e685c9b7e509ae17e4c1a387e47f9557e2258b27dfc55fd7de4a6ad7ddbc63f7dd0ce477dc42c327d72073c7d36d36a7d24f7ed7cef36237cd6dda47cb86a8e7c948efd7c711db67c6a5f7b7c696c817c6735be7c26f14c7c1be95c7bfcb2317bee8a7e7b77141a7b4880637b4643357b2961077aec04b37ae098ff7ad66d417ad1221a7aa259117a9a8e2f7a33a75f7a3223ef7a2ddffc79feb24f79fd4a7279cbbf4879baccb279715e36794aeecc79283445791436eb79134aa078ef740f78ed8fab
  | 6, 17 => 0x863c4b9386188c4c85e9caac85e4d3c685d5d04785d58be585c92b7c85add12885a6dfa285972e5d8587a68e857160bf855bc94d85219f0085164c9d84f91ec584f622e584bd147584a4658f848e1e57847c4d188459391a840ede8d83f54e9183d798bb83cd53da83c2ec3d83ae8fff83a5c4918398f88d836edaab83441bde833ea177832abff282f9f87c82e5648582cb632782c6d54c82c5e5ca82b5cbb582b13dda82435bd381f8d22381f7e2f181e036f781bb173681a0cfb18193a21c81831c8581759f60812577bc8115ff0681029ce380e0ed8880dfe25880d625bd80d5da4680b0176b809fa5f5808bda1d8088678d806be23c8057d6ee804b21bb
  | 6, 18 => 0x8e8b1bd58e24b6c48e03bf888dd4abe98dc931968db529bc8d87724e8d7d9de38d69dee88d4421008c88bcd78c6e553a8c6cdaab8c6aa49d8c22ca0a8bf354c18bcca44d8b7d14a98b7aecc58b6eadde8b68fce28b0dc3298b0d9f6e8b05d7708af9a3028af03ffe8ae92c2b8adb69f68acaaaa68a91fc518a90f35789f38b8489e0fe6889b7e9ab89affc2a899b077d896921c88950959a8921a23c88fb297088a54dd5887b31b588659a438853214b884857d98847cad2883bcfd187bb583487a21571878245b78764f81d87613c02875f26c0875c9fc487553643874a7104872a8f31871a62ca87006abe86ee53f286b574e086b25e3c866e269d865c3ab2
  | 6, 19 => 0x9569885d956870619557d9409551033e9545b3bd952d84f894f5fefd949861fc94649efa945f04c8945ed843944c28d9944b4dba940a0bbf9408207893bf2c8b93957d8f938889679387f313932a29bb92e3794a928174859280850392776726926bdd1392509aa3923b4d43921916fa9211fbaf91f989a391e3f23191d02bb991c45f669183b6729176040691730067916aa19a915b5115913376dd90f4a3c290dff35d90a217fc9075970e90681ab090583bbe90571a8c90539ba6901276279008da148ffae1398fe5622c8f867e048f7a8c0f8f5b1dec8f4ff6308f4798dc8f4780bc8ef934e88eed27798ee7445a8ed4a23a8ebfe1518eaf431b8e8bcbc5
  | 6, 20 => 0x9cc6615d9cb62c479c64f7779c63a1369c4fe18a9c45082f9c3e1d799b8533f89b7a383c9b6f75cd9b671bbe9b6409e19b5d5b049b4e726f9b3834b99b293cdd9b1f412b9b0c8a479aefcbe29a9475c89a91fdfd9a6574039a61b0119a6137be9a17e6249a0a3a4a99f1054a99ee509c9970388c995aae369941429c993e4bf0993d5a9198bb67c198af36199876cf4b98594b849838bfd6980dc08497f66f0a97eb23e5979dde0e977a19f697707cc79758a7fa974441f3971f97569716d45f970ee745970528f39702e51d96f8976096cdb80d969ade589698181c968698d496855558962ced2c9618f2c79616d9eb9601fc7395f5585f95aed55d958b6bea
  | 6, 21 => 0xa5d39200a5b76883a5b4be1aa577015ea5734163a52d92a2a5037682a46cdf88a45e2542a44d7a5fa41f11b2a3c03731a3a2a797a38efe62a38bc507a3711472a35f9fd5a3501cc8a33050cca2f7c798a2f6125ca2845312a2822732a25f8e54a258083ca2494682a22be5fda210f606a2035ab6a1dc694ba1b428dca19e916aa138dcc6a137312ea107b81fa0c89a53a07a0ca7a0727b27a06b3019a0570c04a05598a7a03036479f90bdbe9f8abb5c9f5d440c9f1ada149f15bd259eceee459eb399dd9eaceaa39e96ae629e7e13369e7b330f9e7a808a9e687bc49e45bb0e9dae2f3b9d8c520f9d704a089d6fc8f59d5ddd8e9d4932ce9cee21cd9ccb5666
  | 6, 22 => 0xac44923cac37cd3bac27b00eac0ec2d1ac05f031abffa768abcfc589abc22377abaa3e3eaba578eeab96558dab6263abab5641a4ab4eef17ab3aa168ab32ee62ab326613ab31f666aaf14160aad9f96aaad92bafaacf6b57aabbbd70aab09c49aaa89683aa4d5ccaaa35f153a9f65c2ca9f38682a9e238aca96ef930a93f0c6fa90b9588a8f8eb29a8bef6f2a8bb79a0a8b72938a897ce4fa8860ce2a865cc14a791a954a7876473a7769140a76625afa74832bda742aeaba7402b2ea72b1c00a7159244a6fe2c77a6f02346a6dc7b81a6b33699a69dbdd1a659fc6ba655c5eaa6402e78a638e3bca63840f7a60e9a5ba5f45598a5f1f7dda5e78c65a5e73452
  | 6, 23 => 0xb51561aeb50d2d94b4a9ac4fb4944b49b4909cdfb47eb3d7b46aa33fb443ccb6b4124c57b3487eb5b32c20e1b321bfb6b3057632b2f301d6b2e55436b2cad819b2a3dd4cb29f1eb8b24e74b2b23e9c82b1d4294db1be1eb7b1acf4cfb197cf92b19242abb18b9d34b184f7d2b17f4a1cb1143695b1072594b0fce107b0b59da7b0b4d9f3b0a0e424b0819fafb075012cb04949e8b043c4f8b03a8612b025cf52b02599dbb01037e0b00a7b9daff18c23af5121a9af455a95af09b952af08c9d0aeffabe2ae898d7eae761a3eadfd30f1add15b64ada1eb12ad89fd59ad84b975ad7b8afbad5e3b4dad30bc3bacf202e9ac9ed1a0ac7be725ac65d5f9ac4a9aa3
  | 6, 24 => 0xbc82cd3abc811ed7bc7a805dbc75785abc74d3a7bc5ebc3bbc254964bbfb204bbbb39964bb9e01f2bb9df1ffbb64dd77bb46a5b1bb1e73e5bb1d4f73bb1d02e4bb185cc9bb0ab1c1baed8d9bbae3974dbae1668cbace3b01bacdffdbbab9d668ba88f5fbba7213bfba6335bcba3f65f1ba0da534ba07fc03b9f80dc2b9e99bd0b9e31327b9cbe278b9cb3344b9540886b8f060e6b8dffdc6b8d98466b8b723fbb8a0601eb8391510b81587fcb7ed4b8fb7d870d8b7cd6d02b7bdb280b7b2ee1cb7b29f24b77da585b74203acb7055a36b6149ba4b6043ba0b5c86647b5ac9716b5a724e5b58fea87b587f407b5870aafb53c229cb53933beb52de09cb51e74c3
  | 6, 25 => 0xc35112d8c34afc7cc33b7b66c30cd672c2f7d8aac2f26ad5c2e24138c2d4eaadc2ac769ac28568a4c2716e3fc26fd132c25d03a1c25bd6cdc257d739c2278493c21fe8aec1b0f6e7c183ea12c14dc08dc14aebd3c13dd85fc10baab8c107291bc0cf7cf1c0ca83e9c0c6fdd0c0abdeb9c0703ce0c0507792c04fae0ec013db1cc010e3f3c005eb9fc003e921c0039cb5bfd040cabfb89599bf818b26bf3a1c52bf2582a5bf176b9dbf05f1c6bef7e71bbeb38962be4c855bbe4b7f02be43ef97be3c6da9be251f1ebe1a6529be187249bdd5d4e5bdd1f6bdbdcb9d46bd50df20bd336f56bd22504ebd1e8435bd17e8e6bcf785dabcf374e6bcac8adabca2df68
  | 6, 26 => 0xcbe336d4cbcd9f62cb8316cbcb6d6a53cb57fdbbcb54035dcb50eaf2cb386321cb2769bdcaf4afa6cac03323caa5f5ceca6a4f5aca3d6618ca30b0e2ca1aeb06ca0f04f8c9e53fd7c9a144ebc9883325c8ff8727c8fa9c71c8f46d55c8e55ee7c8d6c0e0c8ce6585c861adecc849b849c81835dbc800546dc7f3b449c7d02735c7af3e81c71c2625c719b06ec6b6768ac6afe9e5c606effbc5eb77fec5a0bc33c59c8622c596c768c5938cacc58cf56fc5812ff6c54cc4bec535ef32c52444d2c4fb1a9ec4f8b4ddc4e4b0cdc48f42f4c4573584c44b3c18c444b9b7c4300942c404fae3c3fc7435c3eeda54c3de076dc3d57869c3b221dbc386462ec364b02d
  | 6, 27 => 0xd3bfc934d3988779d38a77c7d36e230ad36cc114d36aaea6d33f3190d3218eabd31faac6d301a9bdd3011eefd2eb5175d2e49aafd2e3fee8d2e04963d2ce36d3d2b9bc7bd2b277e3d2a19f05d29ce071d276c3c5d25e0e47d2534c70d24a7355d234dbe3d1d895e8d18fb7f8d18e0e53d1678902d15ef595d123383dd102c2cfd0fec72ed0ef8261d0d468d1d0747275d069b8bfd05baf94d046bf35d0280ac1cfe7f674cfbece85cf7e45bacf62b904cf468f73cf3c2a5fcf10523dcf08ffb0ce989f5cce7d85b8ce64c7f7ce38a61dce2d2e4bcdfd96b0cdbd7c28cd7c4423cd537ae8cd4d26edcd380d04cd1ac15cccae141fcc679555cc5fb16fcbf33513
  | 6, 28 => 0xd99b76ead92de8d4d90a4097d8fdbd27d8fade27d8f6c28dd8e398f2d8d3c869d8c36488d8b9335cd8af0c8ed884918bd849e9c4d833f3e3d8323b7ed820d1f0d802b9b6d801cf71d7ed2244d7ecf578d7badf23d7b0afd5d7a547b1d7a3211ed78b69dad778a424d775e161d775d268d75cce08d75a51cbd750a20ed75043d5d72b0c30d70111fbd6f7dcf9d6f41cafd6eb7a89d6e9ac51d6e942bbd6c76f17d6c33523d6a5d842d694bbb3d6859cf8d64e9b40d643a811d62b9a69d5c70b38d5becfc7d59a6537d581b7a4d5620d4dd539e455d503671cd4d3708ad49a26f2d48eede0d46eea8cd468a389d43698b9d4111879d3dfdfebd3ca4879d3c3ff33
  | 6, 29 => 0xe190c29ee16d968be150b729e14a12a0e148ad8ce1446d3ee12b4448e1091038e0e91857e0d50d09e0d380e5e0c0f6e3e07e4a0ce0580566e047c9dbe03b2f70e0015e6edfebf982dfa97178df7d60e7df662fe0df580298df5374bddf0a453fdea7ffaede6a1da4de47b8f6de430694de32a814de2b48bdde0a3a45ddf8d860ddeb9cccddb835e9dda17c04dd7a362cdd5061ecdd3e035ddd2e1100dd0e191fdcfa0dd1dcf881addcd8bc5fdcaa4c93dca9a128dc94a494dc8c2deedc0f5572db8c67d2db6c606cdb411a68db15c103dae18d5dda9ed008da86b7b4da85435ada80909dda7b5f73da5e0d86da499a3bd9f7de8ad9c9a431d9bcaa44d99fdf10
  | 6, 30 => 0xe957ad7ee945fffbe8f85e2ae8e2d05ee8b1101ce880ea3de87f09b8e83b3bdfe83816a5e8067cc0e7f1df9ce78f866be74fbb2ce718e391e70e0fe7e6fe4692e6e6fc24e6bd83fde6a3e1f4e68f825fe689cb6ce683354be6742d63e66b4418e64a2fcde63eca6ce6278351e609f9f0e5d8ff68e5c42ea4e5c296c6e5b86001e59f57d4e598f35be58a3785e55cd9d3e546899ce5401f32e50bb6ebe50916fee507d126e4d0671ae4c5bc9de4b7ebd3e4aedbe5e4ad2275e4162ea8e411dd2ce3cbb7b2e3451700e343ccd0e33ec67be33301d0e32e73f5e3120e08e2da49ffe29091b2e28233c5e224fbc1e21e05cce21c3aa4e1fe0030e1bf96cce1933521
  | 6, 31 => 0xf1f50eeef1c8d2f0f1ba14d8f1b57346f1385405f12f2f11f118a607f0f24b23f0e5c91bf0c74a18f0c0b67ef0bf849cf0afaa15f08fac42f072e7f6f047b2c6f0452349f040e45ff02f1c02f0026914eff505e1efeea7d8ef924ed6ef49b5cfef3abcb0ef370ff6ef0e13f6eec1b166ee8e859cee8adc09ee862914ee79d808ee681411ee4b6999ee484ac1ee086729ee00b23fedb37799ed9ca36ded7399e7ed214f0decf0a546ecb4ad0aec40473cebf5631aebe840c3ebc46f2ceba47f2aeb874502eb735b7feb70c905eb6d7619eb60b92eead0603ceaa23a4dea87845bea5e3483ea2489b5ea18acbfea04092de9ffccc4e9eff5dce9cf6fdfe958e648
  | 6, 32 => 0xfa407ab6fa3df938f9ba6bfdf9b7b4c1f94828d2f934ac40f92c6c34f9276cabf923d1ecf9124589f8f40566f8e35ce1f8ce71c0f8bc2000f8abbd26f88ed988f88a61d5f865492af842771cf83ff783f8182449f7f0a952f7b39e94f7a79a63f790e048f74518e8f72493f3f71b9671f719df12f6d32e34f6cbef38f6782336f66aa5d1f6678070f6561caff609a54af5f969a5f59df86ff5916517f58341b2f582fd0ff55a79e4f5516cfcf5392904f519062ef50128d5f4d2b85ef496cb4af48d1ed8f486283cf42acc85f428106bf3dafe7ff3b62625f3521ca4f2fe6c09f2ef1263f2ecd598f2e9132ef2e0340cf29a4b4bf296c63cf261284cf219efbf
  | 6, 33 => 0xffe9bb3bffcd5bcdffbed04cffaf1ed0ffacf1c7ffac19c1ff7c3e98ff6cf4caff63f199ff62afe9ff628eccff36f524fee8feb7fed977edfebcfa88fe9bfe03fe7c6a26fe695640fe40c84dfe3526a8fe22bd51fe1b79eefe1b4fd5fe0a4bf5fe08e54afdfb2e21fde689cbfdd0f259fd337163fcf7cf8afc9f3aadfc7258b5fc606629fc5b533efc564cc2fc23a1b0fc194883fbcba88afbb00253fb8c5fccfb872f22fb7326b3fb67c3b2fb57f77cfb43fd17fb3bb51ffb2b683efac1ce00fa6d4026fa4803bd
  | 7, 0 => 0xd8bff020cfc97570cee109c0cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b3298160b1211600ab417a50a4423ee0a37662809559fcd092efea209252d2c090f95ba08b8aa7408a9cc26089f33cb086460ee084bb7c307fa652907ca88f707978f740758a4b0072cc77206fc084b06edc883068b88000625450a05fd5b9805c16e2805963a690580a2f7053de0eb05314f57050d062a04d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee5032f52740298d1d7027df79d025ceb71024753ff021bc78501f2afb10170127f0143c50101423917010f494e00fce9f100d2cec200c6acbb00bf5a2e00a9b6ee00472e260028900600276699
  | 7, 1 => 0x1babc2941b75ba961abf489a1ab8ea191a8c5d501a6b01df1a44c5b71a3cac251a0381c219ffae0b18fbccf418723762184b8856184038d5173d374316be2ba416a993be1660a9ab162b893614ba503714b33fef148099ea14791392145da40e13d3d5aa13d2224a13b45aae137a88fd13659f5c1318f67212718a341252c7fe12518a1a11f189ee11cf33d111cf275211bc967a11806bee117a6ebe1162bb26110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd91073d4a310645627105b00a6103ea6180ff961120f1d4f220f13f97e0efed3900ee46b7e0ec8db060ec4739d0eaedc2b0e7799c10e6bec110e239eb20df434990dd5ef0e
  | 7, 2 => 0x29504b02293ab3902939234628f9ea3a28d748e828b66c2d28b1ed9b28a752cd2844556e27f476ae27bd9fd727b687b82783a8672747ff7726e9630d26c4925a269d98d625f1c52f25d677f7255e3d8d255d20cc253d100a2527789824fc49b024de89592484a3232458c7552452cdc4243361de2427675d241d4e53241544ca23c76841237d110b233e2fb223068a01228477082264100421bdd8fa21bd913e21929846216e0155216351582151742e20c46e742061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21face0891e268b4a1e19c6431dcb9ee81dc4750a1d96888e1d2c03951cbeb3591ca116c71c4d369a
  | 7, 3 => 0x378b21f73747a33c3728610b3726a6e336e93c0f3635668a3626a5f935ee7aef35a0434c359a0ff735847f2a3542839335092c4e34ee3c50340c034a33efb1fa33cfe40333c9d70033c0338b33ab47e9337bd49d335c07e333476ffd332af0ac33201ef3331a168c32fa1c9832f0feb8328c7aad3237c45431fb38f831b123d5317830773155c7bc30cbe07c30ad98653058c065302f7f702ff722cb2f7ab1342f3f17542e672da42e5ce8c32dd3b0c72da2f9af2d2b4a3a2d15b2c82cec9af42c7a8afd2c08f66c2b60b1d12b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a25a11829a703d0299997342962d87d
  | 7, 4 => 0x45ecefed45dd3277455ae2854554486c453eb0fa45315ed0452209ab44a77b0d443626984421c37643839dd5437ad2c443511705434afcaa4318d0d442d74538425fb33342401eb94203767241f7bc0441d1bbf641a8a422416bc30e4114ea4140f7b01940cf7f42405b27603faa0f863f904bf93f594dd23f3fdaf63f1cb4233f08f0b43ef8d7bc3eb2b85e3e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d624ab33d4cb3413c9f70d03c87552c3beae5fe3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b3ab4eac63a8189a339e381c639084ce838f8099238ed936338a530ae3882791f3800e7bd37f376e3
  | 7, 5 => 0x54ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d53a382e3530589cf5283cb5c51f3fa1b51940cc75153fc53513ad29951362ac950ce331750c8629350b4682e507949fc5076c93b506dc042505828d05040efe9500fc61b5004196a4fed32064eedba2b4e2b8c134e160cb64e0075444def34be4dbd02604cf333df4ce293504c94ff0a4c7f67984c2c42b44c06b8254baae61a4b4314be4a3abaf449f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f330194887870648509f2348476cbe47f8152347ce360e47cd49bb47b89e9c479702754769b0084745c13047262b3a46e95f6c46e268c946aad186468a39f0467a5793
  | 7, 6 => 0x613ba46160f571d2608d6d446059882c6058469f60507374603a407f6018af03600317915fd341775fa7d13f5f8f9c1d5ee98ae25ecc520e5ea5d7675e75f30c5e6e6bde5e4e28745e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485cf762715c9d32895c64ad2c5c5f41475c5e339a5c49674a5c04c5af5bfab1675bf09d825b446edc5ad64fea5acdc93c5ac0007d5ab5643b5a9fccc95a2630c359faba28598f40cb598009fc596a63ac58f343c758e8093e58c48c98584e7c465800af935795b1c456e5014556d2657456b6aa0b56a42bcf566162e9565c8c945637f07a561c13c355e5e14755e5d68d55de840055a748a75597d1b05547b9d8
  | 7, 7 => 0x71dc8eb771c040997189da48717442d67147ddb0709395f4704d82d86f5bd5f76f2c12466f1dcb1d6efccbdb6e67fb316e1475e36dba8b396d58b99b6d508f746d2c97716bdd55766bd916aa6b61244d6b528ff76b51130e6af728886a7a24be6a56156d6a154a566a108697698ccbd569312ed568d3848067e78b16673363ea672bcafc6710b3c06645b3a5662d86e86628f90d66077b5565fdd91265ea6b2765d4c13e65cf800f65b1cc9d65440bea65188ae4651431fe64de2bae648dba396424cfef6403955063f86b9f63e804d863e39d6f63cf922163ce05fd62ec02f962c48a1a62a9da606222d9da61f8bec461e3275261ae995461959945617cb57a
  | 7, 8 => 0x804e352d800c08e37f49f9f97f29db1a7ed86a567ec62da27ec4ae837e584d187e26d7447df19bd27d934e117d7db69f7d483bb77ced3f907ce1ccf97cd795267c8343cb7c70acdb7c4e6ee57c45ad7e7c30160c7c26f14c7c12c6ab7bee8a7e7bbdec157ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e079a4473e79a3ccf5793b9221793b0ec87925775678ed8fab78e5caf7788a0f2b78247a4177c869c377a4d5ec7778a69a7733446677255e1c77161f997634d98b75e3984675a50a60758f9198755bad64753e177d751d4ba074cbf73073c9d6b4738a315a734110bf7333f1ae7306f3a57235adef7220167d720dae2772029707
  | 7, 9 => 0x8f8d1c798f4780bc8ee8e5178eab8a668e2d73338dc45a808dc125a48d69d10f8d13ca228ca504ad8c2ce74c8c2983ba8bd40c478bbdd7668b9539878b5ee6068b5e8acf8af4ea418aba633689b7e9ab899b077d898ed1d7896d46be89404f1a893bd29b88a54dd5887b31b5884a1a7e87d0b47b87a82f6b879233e58786864c871e73af871cce66871a62ca86e89b8e868fea9e865812738654e00085a4aeb3856bdd2585678de28533794e851cbea085164c9d850f19b084b43a9184a986b684941f58843804988402cd1183cd53da83bb97e083b40fc9831d3b79831a15d582c5682982859975823479d081e036f781c9af7b81a360e58115ff0680a0c4e6
  | 7, 10 => 0x9e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59d60278a9d3c54cf9cec116c9cd679fa9cc9eb919cb62c479c7a309e9c467e799c296cd39c172ec79afd85b69acb4d9c9ac7edde9ab8b7ce9a14481b99eeea2499a208f7997ef51b997cdd4f9949cbf999330d2b98eb3ddb98c0fff49847b04f983672d69831b2f197f66f0a978f8c239716e5d696f293b496dc2e2596d76d9f96a2744c9616d9eb95fd810195267c5e94f982ed94f7acee94f0857b94c9b8e994664602945f04c893dd017f93d864889387f3139306df019281748592808503926bdd139242e69f922d4f2d9224dfdb917853b290d6153c904ea41b901a8c9090127627900c538b8f8d7507
  | 7, 11 => 0xae5d2921adeb8e97adbee75dad8192d2acfc9db3acfa5fb3abd1ce00abadfb45ab083cc7aaca9169aab824efaaa2ac27aa62649baa5c6920a98c50e3a9578f43a9399454a9219e7ba8f8eb29a835d4b7a7fcc245a7e72ad3a792c680a77d2f0ea732e9f7a727e641a6efb4ada6b33699a66b02e7a659fc6ba60b22fda5e78c65a5d39200a5bbe715a5499956a547fd17a52eefeda4ce7f55a49b422ba45ad57fa3c0adf6a33b3f73a2daddbea2c412e4a264a4c8a2421a9da228bd1ea1e0e7dda1b428dca19e916aa1537116a13c7f5ea137a000a0da3fd3a06b3019a05598a7a0451f0a9fa82ea49f58456f9f4d40e79f47bbb29f15bd259e7a808a9e45bb0e
  | 7, 12 => 0xbdbcc3dcbdb3e450bd8d1813bd27e8bbbd1e4c92bca54e74bc67b668bc5d01e8bc434c84bc2f4f9abc2d8309bc1b571dbbe6bb7ebbe597f1bbd0007fbb8024b6bb64dd77bb1d02e4baf3eb10baed8d9bba963ebeba6335bcba07fc03b9fe2550b9cdc7a0b9586fefb917a88ab8bf053ab8b6c53cb7f033fdb7760c77b756617ab74b3e38b74203acb6c4d658b665dce9b65a9a98b645ef01b6245d62b6149ba4b5ac9716b5183c56b511a1d5b4b8b3c8b43a8cbdb4368c92b32ec8b4b20d9da0b1ce9eb1b1928328b1679528b151fdb6b0d55eebb025cf52b01eb719b01037e0afa94676af969bdaaf455a95af2e2725aec04cbbae9f33ceae898d7eae7dab5f
  | 7, 13 => 0xcc35c40ccbc63ce5cba5222acb54035dcb157577cafd6bbdcaf3b50fcadffcb6caae8294ca5cc39cca472c2aca3c7572c927175ac9202378c8fa9c71c86faa3fc85a12cdc8261d77c81ab465c756012ec74e1866c74069bcc730abb0c71353fdc6d6c48fc60e06e4c5dfd410c5d77093c5c1d921c5c14d79c5906acac5622e4dc55711b9c54ce7a6c54bd80dc5475b0fc51cb283c4cc410ec44b3c18c4421c25c4222444c40e18f6c3f5a761c3c4d2fec33703dec32c5e84c3210f03c2605d6dc216fef1c200fca8c1d46443c18aba8dc11f18b5c0913df2c0804dacc0703ce0c05c9a54c0579f48c0162ac8c003e921bf569422be855e35be713df6bdc03678
  | 7, 14 => 0xdc2d1153dc07c560dbacb6aadbab524fdb44c7a0db399693dafbf2fedab80af6daa1994bda86b7b4da1fed82d9c9a431d9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed78e28cad74d68bcd70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4c31f21d4a036c4d4823c91d3c8b82fd392c3c9d37a265ed36cc114d3460116d2b277e3d29d4c98d29ce071d295d5b1d228d5a5d1fce127d1f178f1d14559c6d04b8feecfcea77fcfab6502cf48df1fcf3c2a5fcf14380ccee2f620cec24d60ce5e7691ce1679b9cdffe65ccd974070cd5739facd44cd80ccae141fcc898f34cc576b08
  | 7, 15 => 0xecb4ad0aec8750edec2db48eebfb57f7eafad8feeae4bbcbeaddbe6fea3a2400ea351cafea18acbfe9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8a17212e8937318e78db220e758e99fe6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e535fe94e4bbaa12e4716d0fe3ce87efe3b8f07de3b4f0e8e3451700e334c597e2da49ffe27d7739e26bf825e1933521e16a1d4de15485dbe148ad8ce1470e65e1077c27e0cf511de0655558e0015e6edf1e7feedeee27ecde5f78ecde15aa77de00f521ddfaecbadde2ecacddba8595ddb835e9ddb3449cdd64d1eddd53a166dcfb0037dcccb1b4dcc7593ddcad4c27dcaa4c93dc743a4adc657821
  | 7, 16 => 0xfa5861d4fa42ca62fa2d8d55fa0a7bdbfa0265aef9ce9059f9bc3353f9ba6bfdf978b0ddf91bc0fbf918b0a2f8e49492f8dd09adf8d00aecf7d55f41f78bea83f76d0a1af738a0e1f6fa4ecdf6a2d07af6782336f672b767f65560c0f62e76c6f5f969a5f529912bf5013eedf50128d5f4f42780f4b826c9f48b452bf42f49e8f2efe03bf2e9132ef2bffb5af2bf0bd8f2b3260af2aa8548f2a2b254f24db3b8f226975ef2184e9af1ca359af1c331a0f1b57346f101ad9ef0e60ae7f0cdc61bf08fac42f066946ef050fcfcf002dfd9f0026914efea776eefa6e514ef860791ef0e13f6ef0811efeecf8610ee4d150fee2bd2d8ee0a67aded80b709ed66da21
  | 7, 17 => 0xffe9bb3bffd2a1d6ffc22430ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe40c84dfdf88911fd53b015fcf7cf8afc3620f5fbdf5e92fbb216adfb75c936fb579f69fa9f5b04
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b025cf52b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4185164c9d83cd53da804e352d75e3984675a50a60738a315a648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe094745c130455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555550000000055550000000000003333ffff00000000333333330000000033330000000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0x550000005500000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000cccc000000000000aaaaaaaa
  | 0, 2 => 0x33330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff0000ffff000000ff000000ff000000aa000000aa00000055ffffffff
  | 0, 3 => 0x5555ffffffff00005555555555550000555533337777000055550000ffff0000555500005555000055550000000000005050000050500000333333333333
  | 0, 4 => 0xcccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000aaaa000000000000a0a00000a0a000005f5f0000ffff00005f5f00005f5f
  | 0, 5 => 0xffff3333ffff0000ffff0000ffff0000ffff000000000000ffaa0000ffaa0000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f0
  | 0, 6 => 0x55005500000000005000500050005000330033333333330033003300330033000f000f0f0f0f0f000f000f000f000f0000ffffffffffff0000ffffffff0000
  | 0, 7 => 0xa000a000a000a0005f005f00ff00ff005f005f005f005f005555550055555500550055ffffffff00550055555555550055005500ff00ff0055005500550055
  | 0, 8 => 0xf000f0f0f0f0f000f000f000f000f000cc00cccccccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa00000000
  | 0, 9 => 0xff00ffff00ff0000ff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff0000000000ff00aa00ff00aa00ff0000ffff000000ff000000ff0000
  | 0, 10 => 0x5050505050505050333033303330333030f030f030f030f0303030333333333030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff
  | 0, 11 => 0xc0c0c0ccccccccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a055505550555055505055555050555550505050555555555
  | 0, 12 => 0xf0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f000000000f0f0a0a0f0f0a0a0f0f00000f0f00000f000f000f000f000ccc0ccc0ccc0ccc
  | 0, 13 => 0xf5f0f5f0f5f0f5f0f0fffff0f0fffff0f0ff0f00f0ff0f00f0f5f5f0f0fffff0f0f5f5f0f0f5f5f0f0f0f5f0f0f0f5f0f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 14 => 0x111155553333ffff111155551111555511113333111133331111111155555555111111113333333311111111111111110fff0fff0fff0fff0ff00ff00ff00ff0
  | 0, 15 => 0x30f030f030f030f0303030303030303022aa22aa22aa22aa2222aaaa2222aaaa2222222222222222151515151515151513131313131313131155115511551155
  | 1, 0 => 0x33333333330033003333333300000000333333003333330033333030333330303333222233332222333300003333000033303330333033303300330033003300
  | 1, 1 => 0x33333f3f33333f3f333333ff333333ff33333333ffffffff33333333cccccccc3333333377777777333333333333ffff33333333333333333333333333330000
  | 1, 2 => 0x373737373737373733ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff3333cccc3333cccc3333aaaa3333aaaa3333777733337777
  | 1, 3 => 0x545454545454545450505050f0f0f0f05050505050505050505050500000000044444444cccccccc44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c
  | 1, 4 => 0x55555555000000005555550055555500555550505555505055554444555544445555000055550000555055505550555055445544554455445500550055005500
  | 1, 5 => 0x555555555f5f5f5f5555555555ff55ff555555555555ffff55555555555555555555555555550000555555555500550055555555505050505555555544444444
  | 1, 6 => 0x5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff55555555cccccccc55555555aaaaaaaa5555555577777777
  | 1, 7 => 0x5f5f5f5f000000005a5a5a5a5a5a5a5a575757575757575755ff55ff55ff55ff55aa55aa55aa55aa5577557755775577555f555f555f555f5555ffff5555ffff
  | 1, 8 => 0x888800008888000088008800880088008080808080808080777777777777777766666666666666665f5f5f5fffffffff5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f
  | 1, 9 => 0xa0a00000a0a00000a000a000a000a000999999999999999988aa88aa88aa88aa8888aaaa8888aaaa88888888cccccccc88888888888888888888888800000000
  | 1, 10 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0a0a0a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a0a0a0a000a000a0a0a0a080808080a0a0a0a000000000
  | 1, 11 => 0xa8a8a8a800000000a8a8a0a0a8a8a0a0a8a0a8a0a8a0a8a0a5a5a5a5a5a5a5a5a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0ffffffff
  | 1, 12 => 0xaa55aa55aa55aa55aa00aaaaaa00aaaaaa00aa00aa00aa00aa00aa0000000000aa000000aa000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a8a888888888
  | 1, 13 => 0xaaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0aaa0aaa000000000aaa0a0a0aaa0a0a0aa88aa88aa88aa88
  | 1, 14 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa0a000000000aaaa8888aaaa8888aaaa5555aaaa5555aaaa00aaaaaa00aaaaaa0000aaaa0000
  | 1, 15 => 0xaaaaaaaa22222222aaaaaaaa0a0a0a0aaaaaaaaa00aa00aaaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa00aaaaaa00aaaaa8a8aaaaa8a8
  | 2, 0 => 0xaaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88888888aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa55555555aaaaaaaa33333333
  | 2, 1 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0
  | 2, 2 => 0xaaaaaaaaccccccccaaaaaaaabbbbbbbbaaaaaaaaafafafafaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0
  | 2, 3 => 0xaaaaffffaaaaffffaaaaffaaaaaaffaaaaaaafafaaaaafafaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaafafafafaaaaaaaaaeeeeeeee
  | 2, 4 => 0xafafafaf00000000afafaaaaafafaaaaafaaafaaafaaafaaaeaeaeaeaeaeaeaeababababababababaaffaaffaaffaaffaaffaaaaaaffaaaaaaafaaafaaafaaaf
  | 2, 5 => 0xbbbbbbbb33333333bbbbaaaabbbbaaaabbbbaaaa33330000bbaabbaabbaabbaaafafafafffffffffafafafafafafafafafafafafaaaaaaaaafafafaf0f0f0f0f
  | 2, 6 => 0xc3c3c3c3c3c3c3c3c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c08080c0c08080c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbb
  | 2, 7 => 0xccc00000ccc00000cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cccccccccc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8
  | 2, 8 => 0xcccc0000cccccccccccc0000cccc0000cccc000000000000ccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0cc80ccc0cc80ccc0cc00ccc0cc00ccc0c0c0ccc0c0c0
  | 2, 9 => 0xcccc8800cccc8800cccc8080cccc8080cccc8080cccc0000cccc5555cccc5555cccc4444cccc4444cccc3333cccc3333cccc0c0ccccc0c0ccccc00cccccc00cc
  | 2, 10 => 0xcccccc00cccc0000ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0cccc0000ccccc000ccccc000ccccaaaaccccaaaacccc8888cccc8888cccc8888cccc0000
  | 2, 11 => 0xcccccccccc00cc00ccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc00000000ccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00
  | 2, 12 => 0xccccccccffffffffccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888cccccccccccc0000ccccccccccc0ccc0
  | 2, 13 => 0xccccffffccccffffccccffffccccccccccccffccccccffccccccfcfcccccfcfccccceeeecccceeeeccccddddccccddddcccccfcfcccccfcfccccccffccccccff
  | 2, 14 => 0xdd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcccccccccf0fcf0fcf0fcf0fccffccffccffccffccffccffcccccccccccfcccfcccfcccf
  | 2, 15 => 0xe0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a0e0a0e0a0e0a0e0a0ddddddddddddddddddddddddccccccccdddddddd55555555dddd5555dddd5555dddd5555cccc0000
  | 3, 0 => 0xececececccccccccececa0a0ececa0a0ececa0a0cccc0000eccceccceccceccceca0eca0eca0eca0eaeaeaeaeaeaeaeaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaa
  | 3, 1 => 0xeecceecccccccccceeaaeeaaeeaaeeaaeeaaeeaacc00cc00eeaaeeaaaaaaaaaaeeaaeeaa00000000eeaaaaaaeeaaaaaaee00ee00ee00ee00ecececececececec
  | 3, 2 => 0xeeeeaaaaeeeeaaaaeeeeaaaacccc8888eeeeaaaacccc0000eeeeaaaaaaaaaaaaeeeeaaaa00000000eeee0000eeee0000eeee0000cccc0000eecceecceecceecc
  | 3, 3 => 0xeeeeeeeeeeeeeeeeeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeaaeeeeeeaaeeeeeeaacccccc00eeeecccceeeecccceeeecccccccccccc
  | 3, 4 => 0xf0a0f0a000000000f0a0a0a0f0a0a0a0f050f050f050f050f00ff00ff00ff00ff000f000f000f000f000f00000000000f000a000f000a000f0000000f0000000
  | 3, 5 => 0xf0e0f0e0f0e0f0e0f0e0f0a0f0e0f0a0f0e0a0a0f0e0a0a0f0c0f0c0f0c0f0c0f0a0f0a0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0f000f000f0a0f0a0a0a0a0a0
  | 3, 6 => 0xf0f0a0a0a0a0a0a0f0f0a0a000000000f0f05050f0f05050f0f00f0ff0f00f0ff0f000f0f0f000f0f0f000a0f0f000a0f0f00000f0f00000f0f0000000000000
  | 3, 7 => 0xf0f0e0e0f0f0e0e0f0f0e0a0f0f0e0a0f0f0c0c0f0f0c0c0f0f0a0a0f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a000f0f0a0a0f0f08080f0f0a0a0f0f00000
  | 3, 8 => 0xf0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f0a0f0f0a0a0f0f0f0a0f0f00000f0f0f000f0f0f000
  | 3, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0f0f0f0f0f000f000f0f0f0f0c0c0c0c0
  | 3, 10 => 0xf3f3f3f333333333f333f333f333f333f0fff0fff0fff0fff0f0fffff0f0fffff0f0fff0f0f0fff0f0f0f5f5f0f0f5f5f0f0f0f0fffffffff0f0f0f0f0f0ffff
  | 3, 11 => 0xf8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f5f0f0f0f0f5f5f5f555555555f5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3
  | 3, 12 => 0xfaf0faf0faf0faf0faf0faf0f0f0f0f0faaafaaafaaafaaafaaafaaaf000f000faaafaaaaaaaaaaafaaafaaa00000000faaaaaaafaaaaaaafa00fa00fa00fa00
  | 3, 13 => 0xfafafaaafafafaaafafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaaaaafafaaaaafafaaaaaf0f00000fafaaaaaaaaaaaaafafaaaaa00000000fafa0000fafa0000
  | 3, 14 => 0xfcccccccfcccccccfccc0000fccc0000fca8fca8fca8fca8fc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000
  | 3, 15 => 0xfcf0fcf0f0f0f0f0fcf0f0f0fcf0f0f0fcf0eca0fcf0eca0fcf0a8a0fcf0a8a0fcccfcccfcccfcccfcccfcccccccccccfcccf000fcccf000fcccecccfccceccc
  | 4, 0 => 0xfcfcececccccccccfcfcccccfcfcccccfcfcccccccccccccfcfca8a8fcfca8a8fcfca8a8cccc8888fcfc0000fcfc0000fcfc0000cccc0000fcf0fcf0fcf0fcf0
  | 4, 1 => 0xfcfcfcfcfcccfcccfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcf0f0cccc0000fcfcececfcfcecec
  | 4, 2 => 0xff0000ffff0000ffff000000ff000000ff00000000000000fefefefefefefefefefefefeccccccccfefeaaaafefeaaaafeaafeaafeaafeaafcfcfcfcfcfcfcfc
  | 4, 3 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff00a000ff00a000
  | 4, 4 => 0xff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fc00fc00ff00ff00f000f000
  | 4, 5 => 0xff0fff0fff0fff0fff0fff0f0f0f0f0fff00ffffff00ffffff00ffff0000ffffff00ffaaff00ffaaff00ffa0ff00ffa0ff00ff55ff00ff55ff00ff00ffffffff
  | 4, 6 => 0xff55ff5555555555ff55ff5500000000ff555555ff555555ff50ff50ff50ff50ff33ff33ff33ff33ff33ff33ff00ff00ff33ff3333333333ff333333ff333333
  | 4, 7 => 0xffa0ffa000000000ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff80ff80ff80ff80ff5fff5fff5fff5fff55ff55ffffffffff55ff55ff55ff55ff55ff55ff00ff00
  | 4, 8 => 0xffaaaaaa00000000ffaa0000ffaa0000ffa8ffa8ffa8ffa8ffa0ffa0ffa0ffa0ffa0ffa0ffa00000ffa0ffa0ff80ff80ffa0ffa0ff00ff00ffa0ffa0a0a0a0a0
  | 4, 9 => 0xffaaff00ffaaff00ffaaff00ff00ff00ffaafaaaffaafaaaffaaf0a0ffaaf0a0ffaaeeaaffaaeeaaffaaaaaaffaaaaaaffaaaaaaff000000ffaaaaaaaaaaaaaa
  | 4, 10 => 0xffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaeeaaeeaaffaaffaacc88cc88ffaaffaaaaaaaaaaffaaffaa00000000ffaaffa0ffaaffa0ffaaffa0ff00ff00
  | 4, 11 => 0xffaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaff00ffaaffaaffaaaaaaffaaffaaffaa0000ffaaffaaffa0ffa0ffaaffaaff88ff88ffaaffaaff00ff00
  | 4, 12 => 0xffccccccffccccccffccccccccccccccffcc0000ffcc0000ffcc0000cccc0000ffc0ffc0ffc0ffc0ffc0ff80ffc0ff80ffc0ff00ffc0ff00ffafffafffafffaf
  | 4, 13 => 0xffccffccffccffccffccffccff00ff00ffccffccfcccfcccffccffccccccccccffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccff00cccc0000
  | 4, 14 => 0xfff0aaa0fff0aaa0fff0aaa0f0f0a0a0fff00000fff00000ffeeffeeffeeffeeffeeffeeccccccccffeeffaaffeeffaaffeeffaacccc0000ffeeaaaaffeeaaaa
  | 4, 15 => 0xfff0fff000000000fff0ffa0fff0ffa0fff0ffa0ff00ff00fff0ffa0f0f0a0a0fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 5, 0 => 0xfffafffafffafffafffaffaafffaffaafffaaaaafffaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0fcf0fcf0fff0fff0f0f0f0f0fff0fff0ccc0ccc0
  | 5, 1 => 0xffff0000cccc0000ffff0000aaaa0000ffff000055550000ffff000033330000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffccccccccc
  | 5, 2 => 0xffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000fcfc0000ffff0000fccc0000ffff0000f0f00000
  | 5, 3 => 0xffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff00aaffff00aaffff0055ffff0055
  | 5, 4 => 0xffff5f5fffff5f5fffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff5555cccc4444ffff555555555555ffff555500000000ffff5050ffff5050
  | 5, 5 => 0xffffa0a0ffffa0a0ffffa0a0ffff0000ffffa0a0ff00a000ffffa0a0f0f0a0a0ffffa0a0cccc8080ffffa0a0a0a0a0a0ffffa0a000000000ffff8888ffff8888
  | 5, 6 => 0xffffaaaa55550000ffffaaaa33332222ffffaaaa00000000ffffaaa0ffffaaa0ffffaaa0ffff0000ffffaa00ffffaa00ffffaa00ffff0000ffffa8a8ffffa8a8
  | 5, 7 => 0xffffaaaaffaaaaaaffffaaaaff00aa00ffffaaaafafaaaaaffffaaaaf0f0a0a0ffffaaaaeeeeaaaaffffaaaacccc8888ffffaaaacccc0000ffffaaaaaaaaaaaa
  | 5, 8 => 0xffffc0c0ffffc0c0ffffafafffffafafffffaaaaffffffffffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffffa0a0ffffaaaaffff8888ffffaaaaffff0000
  | 5, 9 => 0xffffeeeeccccccccffffeeaaffffeeaaffffccccffffccccffffccccffff0000ffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 5, 10 => 0xfffff0f0f0f0f0f0fffff0f0ccccc0c0fffff0f000000000fffff0a0fffff0a0fffff0a0ffff0000fffff000fffff000fffff000ffff0000ffffeeeeffffeeee
  | 5, 11 => 0xffffff00cccccc00ffffff0000000000fffffcfcfffffcfcfffffcfcccccccccfffffafafffffafafffffaaafffffaaafffff0f0fffff0f0fffff0f0ffff0000
  | 5, 12 => 0xffffffa0ffa0ffa0ffffffa0ff00ff00ffffffa000000000ffffff55ffffff55ffffff00ffffff00ffffff00ffff0000ffffff00ffccff00ffffff00ff00ff00
  | 5, 13 => 0xffffffaaffff0000ffffffaaffaaffaaffffffaaff00ff00ffffffaacccccc88ffffffaaaaaaaaaaffffffaa00000000ffffffa0ffffffa0ffffffa0ffff0000
  | 5, 14 => 0xfffffff0f0f0f0f0fffffff000000000ffffffeeccccccccffffffccffffffccffffffccccccccccffffffaaffffffaaffffffaaffffff00ffffffaaffffaaaa
  | 5, 15 => 0xffffffff3333ffffffffffff33333333ffffffff33330000ffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0
  | 6, 0 => 0xffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffa0a0a0a0ffffffff88888888ffffffff5555ffffffffffff55555555ffffffff55550000
  | 6, 1 => 0xffffffffcccc8888ffffffffcccc0000ffffffffccc0ccc0ffffffffccc00000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000
  | 6, 2 => 0xfffffffff0f00000fffffffff000f000fffffffff0000000ffffffffeeeeeeeeffffffffccccffffffffffffccccccccffffffffcccccc00ffffffffccccc0c0
  | 6, 3 => 0xffffffffffaaffaaffffffffff00ff00ffffffffff000000fffffffffcfcfcfcfffffffffcccfcccfffffffffafafafafffffffff0f0f0f0fffffffff0f0a0a0
  | 6, 4 => 0xffffffffffffff00fffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x317aae263
  | 4, 0, 0 => 0xbe6969f9fb4c5e8f898d44c76df73d124be6969bdfd4be6ab899b14c3a90898d44be6969f9f84be68f899b84be69698df54c5f12abe264be68f899b94be69698a084
  | 5, 0, 0 => 0x2eaa5a266ed655002f9a5a266ed435002f9b022673d915be696899bb594726002f9a5a26711655002f9a5a21721125002f9a5a26594dc500312be6af899b15002f9a5a26594be5002f9a5a2673c91500296875cf595125002f9aae96899cf5002f9905cf5942e50030ea422673d125be696899cf654ac600312a5a266ed5b5
  | 5, 0, 1 => 0x2f9a5a636a9655c7b12be696911cf6002f9a4226518d45002ea899cf5942e5c76f9a5a4473d6560031dc4ae373d125002f9a5a266f1655002f9a5a6a801125002f9a5a266ed6a5002f9a5a226ed655002f9b5a266c5125002f9a5a84791655002f9a5a266e1505002f9a5a7e68d655002f9a5a266e1655002f9ace2673d655
  | 5, 0, 2 => 0x2f9a59a4595125002f9a5a2673ccd50030ea5a2682912500296899bb2240e5002f9a5a2680dcf5002f9a5a2a73d655be6e0a5a4473d656002f9a59bb5444d500296898d72240e50030ea5a6973d125002f9b7e1673d125002af899b15940e5002f9aba4173d655002f9899bb5442e5002eaa59cf5944d5002f9aba267c9655
  | 5, 0, 3 => 0x322aa62673d655002f9abe266c5655002f9899cf6542e500312be696909cf5002f9a3e2672d125be6e7b829673d656002f9899bb5bc2e5002f9a462673d125002f9a5a26711465002f9a5a266ed595002f9a5a266ed9e5002f9a5a266ec905002f9899cf594f25be69689a1673d956002f9a5a2673cc35002f9a5a71899cf5
  | 5, 0, 4 => 0x2f9b52266c5655002f9a5a2673cb250030ead696899cf5002f9a5a266ec89500312a5a266ec0e50030fbe696899bb5002f9b3e96899bb5002f9a5a266c9655002f9a59cf6544d5002f9a59cf448955002f9a5a266e1465002f9a5a2635c895002f9a5a417c965500312a5a2635c0e500319c3a96898d4500296899653580e5
  | 5, 0, 5 => 0x2f9aba2673d9e5002f9ac65873d655002f9a5a267f1655002f9a5a2673d4c5002f9a5a2681135500322a2a266ed65500312be696898d75002f9a5a26594d65002f9a5a266ec935002f9a5a262246b5002efa2a2673d655002e0a5a5273d655002eab829673d655be6e89122673d656002f9a5a3c73d885002b5a5a2373d655
  | 5, 0, 6 => 0x2f9a5a58799655002f9aba2673c895002968996535c0e5002f9a5a267115150031ec4ae273d125002dea5a5873d655002f9a5a267e1bb5002f9a5a4273d655002f9a5a266ec045002f9a5a8f899bb500312be6968986b5002f9abe266c5465be696899bb594576002f9899cf594b7500312be696899bb5002f9a5a5073d655
  | 5, 0, 7 => 0x2f96ed651342e5be696899bb594076002f985dcf595125002f9a5a2673d965002f9a5a6f6ed3b5be696899cf594dc6002f9899cf448925002f9a5a4173d9e5be6969262673d466002f9a5a2673d2d5be6968996535c07600296899bb5940e500322c4ae073d125002f9b02267b5655002f9b8e166ed655002f9a5965448705
  | 5, 0, 8 => 0x2f9a5a26709655002f9b068f899cf5002f9a5a266ec825002f9a5a4173c8950031ea5a6873d125002f9899cf5482e5002f973d65448515002f9a5a2673d0050030eb5e96899125002f9a5a266ed5550030aa5a6a73d125002f9a5a26594d75002f9b5ec089965500312be6ae899cf5002f9a4a2672112500296899651ac0e5
  | 5, 0, 9 => 0x2f9a5a265946c5be696912166c5656002968994635c0e5002f9899b459512500317be6af89965500296899cf4488c5002f9b9a9673d655be696899b8594ac6002b5a5a2273d6550022673d65448305002f9a521f73d125002bea5a1c73d655002eaa5a2673d595002f9a5a266ed655002baa5a2673c0e5be696899c4594ac6
  | 5, 0, 10 => 0x2f9a3e26735125002f9a59cf5943e5002f9aea96899cf5002f9a5a2671158500312be696905cf500296899bb5180e5002f9abe90899655002eaa5a2673c895be696a3e44899cf6002ae899cf5940e5b96969122673d65600317a3e2673d125002f9b66266e1655002f9abe2672d65500317c4a96898d45002f9a5a265946b5
  | 5, 0, 11 => 0xbe6969121673d466002f9a5a1f729125002f9a5a2670565500312baa96899cf500296899cf594b15002f9a5a266ed565002f9aba2673d655002f9a5a266a9445002f9b62266ed655002f9a5a26518d75002f9a5a8068d125002f9ab2968996550030ea4e2673d125002f9a5a2670d655002f9a5a447edcf5002f9a5a446b1655
  | 5, 0, 12 => 0x2f9a59c45944d5002f9b8a26709655be6ada5a2673d656002f9a5a84979fb5002f9a5a6397a105002f9a5a265186b5002f9899c45942e5002f9a5a266ed4250030fad696899cf5002f9aba266c5655002f9a8e96899cf5002f9a5a7d73d655be6af899b1594ac6002f9ae696899cf500296905cf5940e5002f9a5a266ed465
  | 5, 0, 13 => 0x2f9a3e2273d12500296898d73280e50031eb8a8159512500296899bb5440e5002f9a5a626ed655be6e7a5a2673d656002f9a5a7e685655002f9a5a4173d655002f9b36266ed465002f9aea96898665002f9a59b85944d5be69690e2673d656002eab8e1673d6550028a889cb595125002f9899b85942e5002f9b8a266ed655
  | 5, 0, 14 => 0xbe6af89a166c5656002f9a3e266c4d45002f9a5a266bd3e500296899653000e5c7b19be696911656002f9a5a26835bb5002f9aba266e1655002eaa5a2673d655002deb022673d655002f9a5a267d5355002f98a9cf5942e5002f9aba2673d465002f9aba26594665c4af9a5a266ecac6002f9a5a2673c1d5002f9a5a416c5655
  | 5, 0, 15 => 0x296899653600b5002f9b82c073d655be696912266c5466002f9a5a265446b5002f9abdb15944d5be6b7a5a2673d65600319a5a26825125002f5baa96899cf5002f9a5a266ec835002f9a5a267f5655002f9abe266c54e5002f9a5a266ed62500296899cf6540e5002f9a5a2635cca5002f9a5a266ed515002f9ba22673d655
  | 5, 1, 0 => 0x2f9b8e4973d655002f9aba2673d875002f9899cf594215002eaa5a1973d655002f9a59bb2244d5002f9a59cf4f5125002f9a5a264dd125002f9a5a26594c05002f9a59b25944d50030eb829673d125002f9899bb2242e5002f9a5a4473d845002f9a5a4173d465002f9a5a4159466500312be696899b95be696899bb594b86
  | 5, 1, 1 => 0x2eaa5a2673d465002eaa5a26594665002f9aba26835cf50029673d654484f5be696899bb594ac600296899cf571125002f9a5a7c899655002f9b2e96899bb5002f9a5a76899655002eda5a1c73d655002f9a5a266f9655002f9a5a2673d9550028b899cf595125be6968996535cac6002f9a5a266ed615002f9a5a266ed6f5
  | 5, 1, 2 => 0x2f9a5a266ed585002eab8a2673d655002f9a5a4173d875002f9b66267ad655002f9a5a2681dbb5002f9aba2672d65500296899bb0380a5002f9a5a266a943500312be6966ec4d500322b82d7595125002f9a5a6c899bb500296899cf45c0e5002f9a5a266fd51500312be6266ec2e500296898d70380a5002eaa5a26711655
  | 5, 1, 3 => 0x2f9a5a265946a5002f9a5a26448985002f9a5a266e5655002266ed650b80e5002f9abe265946e5002f9a5a41835cf5002f9a5a2635c0a500296899cf59501500296594d71340e5002f9a5a266e9655c5ef9a5a448996560031eb8a6c73d125be6baa5a2673cac6002f9a3e2473d12500226594d70b80e500322b82cb73d125
  | 5, 1, 4 => 0x2f98996535c2e50031ea5a1c6ed655002f9a5a6a7f9125be696899bb518ac6002f9a5a26711595c06f9a5a266ed656be6ae899cf594ac6be696899cf595016002f9a5a266ec0a5be696a4244899656002966ed651340e5002f9a5a26654665002f9a5a846a5655002f9a5a2673d175002f9a5a266b9655c6712be696912266
  | 5, 1, 5 => 0x2f9a59bb5944d5002f9899654486d5002f9a5a26710895002eaa5a2673d515002e2ad62673d655002febe696899bb5002f9899bb5942e50031ea5a3f73d65500308a5a2682d12500318a5a266d9655002f9a5a266ed4e5002f9a596535c4d5002f9a5a6182d125002f9a5a6f73d835002f9a5a266e19e5002e5a5a2673d655
  | 5, 1, 6 => 0x2f9b8a5873d655002f9a5a2673d525002f9a5a81961655002f9b024e73d6550030ea5a2673d935be696905cf594ac6002f9aea96899bb5002f9a5a236ed65500319be6ae899655be696899cf594b76002f9899651ac2e5002f9a5a266e0895002f9a5a266b5655002f9a5a268213350030ebe696899bb5002f9a5a6f8018e5
  | 5, 1, 7 => 0xbe696a4e4473d656002f9aea9673c4d5002f9aba266ed655be696899bb594a36002f9899cf52912500312be696899c45002f9aea2673c2e5002f9a5a266b9465002f9a5a267edbb5002f9bb296899cf5002f9a5a847e5125002f9a59cf594e7500319aba2671565500296899ab5940e5002f9ada96899cf5002f9a59651ac4d5
  | 5, 1, 8 => 0x2f9a5a2673d9a50029689965448685002f9a59cf594bb500296899cf594105002f9aba2673d4d5be6968ce266ed656002f9ab9cf5944d5002f9b028f899cf5002f9899bb5182e5002f9a5a266ad655be696899bb544ac600319be696905655002f9a5a7d6ed655002f9b4e2673d655baa96899cf594ac600312be696899b85
  | 5, 1, 9 => 0x296899c6595125002f9a5a2673d85500296899b85940e5002eaa5a2673d585be6e6a5a2673d656002f9b82966ed655002f9abe266c4895002f9a5a847ede5500296899c45940e5002f9a5a6f97a005002f9a59bb5184d5002f9a5a2673c77500319a5a41715655002f9b8e167116550030ca5a2673d125002f9a5a2673d785
  | 5, 1, 10 => 0x31da3e2673d125002f9899b159420500296899bc5940e5c3af9a5a44899cf6
  | 6, 0, 0 => 0x2f9a5a2673d653b1800be696899e973d656002f9899cf65d460b9800be69689949448666be69689965350ac275c00be696899cf4480a6002f9b122673cf0225800c4af9a5a26735126be696899cf595121d5c00a59cf595121340e6002f9b66c0899cf595800a5a26801654480e6002f9a5a265951235d800be6c4899cf2242e600312be696979cf395800be696899cf595076
  | 6, 0, 1 => 0xc66f9a5a26594d42b1c00c3af9a5a5e899cf6002f9b2e9689912199800b7a96899cf594fb6002f9b5ec4a5a26595800be696899cf595046002f9a5a6c94e2673d800c66d5a5a26595126002f9aba2673d653edaf9a5a2673d6542cae7002f9a5a5e73d65135800c3a96899cf4480e6be696899cf594fb28dc00c1e96899cf3ec896002f99bdcf4ed120b9800be69697a26801656
  | 6, 0, 2 => 0x2f9b1296899cf585b1ebe6afa5a2673d657be696899cf519122b1c00002f9a5a26711655002f9a59cf65d46135800be6c4a5a2673d6f6002f9a5a6f8013b449800be696899cf594ed6002f9a5a26799653ed800be696a11e568d65600312be6a5a5a2673daf9a5a2673d65448a17002f9a5a2673cb3225800be6c4a59cf2244d6002f9a5a2673d9e2b1b01be696899cf595127
  | 6, 0, 3 => 0x2f9a5a2659525199af9a5a26859cf518fb7002f9a5a2673c890e1800c62f9a5a266ed6560031ea5a1c73d65449800be69689a196ed656002f9a5a2673d46439800be696899af595126002f9a5a2673d65491800be696899cf4485f6002f9a5a265950e199800be62673d6f2b02e6002f9a5a2673d4f449800be696899cf610d46002f9a5a266ed65449800be6969722273d656
  | 6, 0, 4 => 0xbe696899cf5ed122b1c00be6a5a5a2673d4b600322b828a73d65449800c4af9899121982e6002f9b2ec4a5a2673d800be6cda5a266ed656002f9a5a2673d653f5800be696899cf59521600312be6c4a5a266ed800a5a2673cd42240e6002f9a5a267e9cf449800899cf5942e0900e6002f9899cf555120b9800be6f3a5a2673d126002f9a5a2673d6e449800be696899cf4bd126
  | 6, 0, 5 => 0x2f9899cf448820b9800be626594fb1982e6002f9a5a5e899fb73daf9b1296899cf594ac7002f9a5a2673d4e449800be6e3a5a266ed656002f9a5a2673d65069af9ad696899cf594ac7c66f9a5a26594d4305f12be6968ce2673d12700312be6bba5a2673d800a5a267edcf4480e600000be696899b8595400c4af9a5a2673d1c6be69689a104d512225c00be6af899cf594cf6
  | 6, 0, 6 => 0x2f9a59cf59522105800c4af9a5a2673d056002f9899f3594d40b9800be696899cf678d4600312be69644866135800c66f9a5a266ed656be6968ce2673d653edc00bfaf9a5a2673d126002f9a5a266c5653b5800be696899cf651656002f9899cf595120b9800be6969b226448666002f9a59cf55512135800be6b8a5a2673c896002f9a5a2673d95595800be62673d463ec2e6
  | 6, 0, 7 => 0x2f9a59cf518fb135800be69673d122084d6be696a0626595122b1c00be696594fb1984d600312be6c4899cf0b9800be6e3a4dcf595126002f9a5a2673cac225af9b02969622673d657002f9a5a39899cf595800c4af9b829673d126002f9a5a7889965449800c4a96899cf2b00e600296899121980e029800be6e373d6544852600296899cf51d12039800be696899654486b6
  | 6, 0, 8 => 0x2f9b829673d653ed800be696899cf605656002f9a59cf59512135800be696a1220595126002febe696899cf3fd800be696899dc594ac6be6e2899cf595122b1c00c4af9b122673cf0600296979cf594e5039800be6c1a5a2673d656002f9a5a2680165449800c66f9a5a26594d06002f9a5a8468d653b5800be696899ec6ed656be6f2a5a2673d652b1c00be62673d6f3502e6
  | 6, 0, 9 => 0x2f9b129689951199800be6a5899cf594a36002f9ba696899cf595800be69697a3973d656002f9a5a2673d65479800c3af9a5a2673d126002f9b66266c546449800be69691e2673d656002f9a5a2673d6536d800be6967cd653504d6be69697a2673d6528dc00be62673d652742e600312a5a6b899cf449af9abe96899cf594ac700312c1e96899cf3ed800be696a125873d656
  | 6, 0, 10 => 0xbe696899ec73d65165c00be696899cf5945c6002a5a5a2673d65039800be696899cf4a8896002c4a5a2673c0e029af9a5a2673d65448ab7002f9a5a2673c931f1af9a5a2673d65448a47002f9b262673d46449800be6aea5a2673d65600312be696899cf2cd800c4af9b129673c4d6002f98ae2673d650b9800be69689958448666002f9aee96a3e2673d800be6c4a5a6c899cf6
  | 6, 0, 11 => 0x2f9a5a26795cf519800be696899e5594666002f9a5a8f899cf415af9a5a2673d6544858700312be696899cf0e1800be696899cf304896002f9aea96899cf449800c8ab8a2a2673d656002f9a5a2273d12225800be696905cf594fb6002f9a5a2373d65449800be6968c62673d126002f9a59cf5949d135800c6696899c5594d06002f9a762659512189800be693899cf519126
  | 6, 0, 12 => 0x2f9a5a2673d65365800be68468d654482e6c4af9b7e96899cf449c00be6d9b12266c565600312a5a2673cd4039800be652899cf5942e6002f9b8a6c899cf449800be69673d653684d6be6a2a5a2673d65449c00be696899cf594cb6002f9a5a2673cf7225800be6b1899cf595126002f9899ec73d650b9800be696a066c899126002f9a5a58899cf679800be696899cf414046
  | 6, 0, 13 => 0x226595121982e039800be696899cf594f860031ea5a53871cf595800c1296899cf594fb6002f9a5a2673d57449800be6c4a5a2673d586002f9a5a2673d983ed800be696a11f459512600322a2a2673d652b1800b1296899bb5940e600301a5a2673d6529d800be696899cf448036002f9a5a2673cd4225800be62673d650b8246002f9a5a265cd65449800be696899cf2b0936
  | 6, 0, 14 => 0x296899cf5951a039800c6696899c5519126002f9a5a5273d65135800be696a322673d12600312be6b8a5a2673d800be65e899cf5182e600312a5a2673d5b3ed800be65e899651982e6002f9a5a2673d0b225800be6967b1cf5944d600296899cf5951c039800be6969322673d656002f9a5a267edcf449800be6966cd654484d6002f9a5a4473d65395800899cf519120b80e6
  | 6, 0, 15 => 0x2f9a5a2644866029800be696899cf5951d6002f9a5a2673d47449800a59cf519121340e6002f9bc2e2899cf595800a5965448661340e600307be696899bb595800be6f2a5a2673d586002f9a5a2672d6534daf9a5a8a9122673d657002f9a5a2673d650ed800be696899bb67d656002f9a5a2673d4606d800be696899651981b6be69697a33899cf595c00be69673d65134246
  | 6, 1, 0 => 0x2f9a5a2673d652a1800c8a8a889cf595126002c4899cf5942e039800be62c899cf595126002f994e2673d650b9800be696899cf519046002f9899cf6ed650b9800be696899cf420896002f9a5a5e73d46135800b829673d654480e6002f9a5a5e59466135800be6daa5a2673d656c4af9a5a2673d121c9c00c4af9a5a2673cac600296899cf59505039800be696899cf594d16
  | 6, 1, 1 => 0xc06f9a5a2673d46449c00b122673d653c00e6be696899cf594fb1c9c00be696899ee594d46be696899cf5951c01dc00be69696a2673d656002f9a5a266ed651ad800be696899bf595126002f9a5a5e73d65395800be6ae899cf595126002f9a5a2573d65449800be6e0a5a5e73d656002f9a5a266c4d4225800be6c0899cf5942e6002c5a5a2673d65039af9a5a2673d65448a37
  | 6, 1, 2 => 0x2f9a5a266ed46449800c66f9abe96899656002f9a5a2679965449800be6968996544847600322a2a2673d65351800be62673d653402e6002f9a5a5e781cf595800be69697a1e73d65600319b1296899c5595800be696899cf518ed6002f9a5a26594ed199800be6969622673c896002f9a5a2673565449800be696899cf350936002f9b022673d653c1800be6969062673d656
  | 6, 1, 3 => 0x2f9b029673d65135800be696899cf52cac60031ea5a1c73d46449800be696899cf5952c60031ea5a1c59512199800be696899cf4b8826002f9a5a87899aa595800be696899cf50cfb600296899cf594b3039800b129673d651340e600312be696899cf4a9800be69689965490666002f9a5a2673d650d9800be696899cf595026002f9a5a5373d65135800be69673dbb5944d6
  | 6, 1, 4 => 0x2f9a59cf594d0135800c4af9a5a2673cf76002f9a5a2673d97325800be696899cf594a56002f9a5a2673d653f1800c4af9a5a2673cc1600000be6af899b1595400be696899cf595156002f9a5a847eda3449af9a5a26835cf448ac700312be696889cf449800be696899cf5952e6002f9a5a26871bb595800be6a5a5a2673d656002f9b1296899cf029800be696899cf448356
  | 6, 1, 5 => 0x312be696899cf351800be6969022673d656002f9a5a2273d653ed800be696899cf6a8896be696899cf5951225dc00be6d7a5a26594f56002f9a5a2673d652a5800be696899cf2b0046c06f9b1296899cf595c00be696899cf594a26002f9a5a8f899cf2b1800a5a2673d650e00e6002f9a5a26594d4009800a5a2673d65470086002f9a5a2673d65435800a5a2673d180380a6
  | 6, 1, 6 => 0x2f9899cf519120b9800be626595121982e6be696899cf545122b1c00be6c4a5a266ed656be696899cf5952a15dc00be696899cf655466002f9a5a2673d301ed800be696a12267ed126002f9899cf594a70b9800be6b5a5a266ed656be6c4a5a2673d462b1c00be69698e26841126002f9a59cf5944d129800c66f9899653502e6002f9a5a2673d8f3ed800be696899bb5955b6
  | 6, 1, 7 => 0x2f9a5a3989965199800be696899cf595266be6968ce2673d65449c00be6969822673d656002f9aee96899cf595800c4af9a5a26414666002f9a5a2673d12151800be696899cf5951c600312a5a5e899cf56d800be6968fe2673d65600296899d15951202d800c4af9a5a2673d0b60031eb1296871cf595800be696899cb585126002f9a5a2673d94519800bfaf9a5a26448666
  | 6, 1, 8 => 0x2f9a596544866135800be6f2a5a266ed656002f9a5a2680146449af9a5a2673d6535057700313be696899cf449800be6e3859cf594ac6002f9a59cf594a7135800002f9a5a266ec89500296899cf678fb039800be696899cf5951a6002f9a5a6173d65449800be696898ac22466600319be696594d4135800ae296899cf5940e6002f9a5a39899cf519800be69689a1273d656
  | 6, 1, 9 => 0x2f9a5a2673d12211800be6e0a59cf595126002f9a59cf59512139800c7ae2871cf59512600296899cf594ac039800c3af9a5a26448666002f9ad296899cf595800be699a59cf5944d6002f9abe96899bb595800c2296899cf59512600312be696899cf421800be696899cf595056002f9b1a96899cf595800c7a96a061c595126002f9a5a2673d81519800be69673d464484d6
  | 6, 1, 10 => 0x2f9a3e2673db1449800bf6f9a5a2673d126002f9a5a2673cd4011b17be696a1226595127be69697a2673d651c9c00be696a3e2673cd46002f9b1696899cf595800bfaf9b1296899cf600312be696899cf431800be69673c89134416002f9b122673d650b9af9a5a2672d65448ac700312be696899b1351800be6b5899cf5942e6be6e3a5a44899cf595c00be62673d1224c826
  | 6, 1, 11 => 0x2f9a5a5e899cf50daf9a5a2673d65448aa7002f9a5a3373d12201800a5a2673d434480e6002f9a5a49899cf595800c4af9a522673d126002f9b4296899bb595800be6968992a22466600307a5a2673d653ed800be696899cf594f16be6afa5a26859cf595c00c4af9a5a58899cf6002f9b1296899651ad800be696899cb5950e6002f9b122673d653c1800c7af9a5a4473d656
  | 6, 1, 12 => 0x2f973d652b04d0b9800be6c491a2673d6560031bbe696899cf449800a5a2673d654a80e6002f9bca2673d650b9800be6afa5a2673d4e6002f9a5a6f73d3b2b1800be681899654482e6002f9a5a2673d12229800be696905cf595126002f9a5a2673d652cd800be6d7b2e96899126002f9b129673d65135800baa9697a2673d656002f9b129689a00595800be6b5a59cf5944d6
  | 6, 1, 13 => 0x2f9abe2673d653c1800be6e3859cf594d46002f9aba2673d65341af9b5e9689965448ac700296899cf594c1039800c76f9b8dcf59512600296899cf594fb29d800be69ca5a2659512600296a2a52899cf595800a5a2273d654480e6002f9899cf5182e091800be696898d4224666002f9899651982e091800be6af899cf5942e60030ebe6c4a5a2673d800be6bea5a2673d656
  | 6, 1, 14 => 0x296899cf3ec89039800a5e2673d654480d6002f9a5a8159512135800a5a2673d464700e6be696a362673d65449c00a5a265951c1980e6be696899cf594ac105c00be696899cf661126002f9a5a267ed12199800be69697a2273d65600296899cf594f7039800be696899cf59438600312be696899cf6a9800be696899cf4600a6002f9a5a5d899cf595800c7a9673d65448506
  | 6, 1, 15 => 0x312be696885cf449af9a5a2673d61448ac700312a5a2673d5b449800be6f291a2673d656002f9a6296899cf595800be6afa59cf5944d6002f9b12baa5a2673daf9a5a2673d6f448ac7002f9a59d559512119800be696899cf388896002f9b89cf59512135800be6c4a5a2373d65600296899cf594d4039800be6d9a4226595126002f9bca9673d65135800be69692a2673c896
  | 6, 2, 0 => 0x2f9bbe96899cf595800be6969222673d656002f9ae296899cf595800be69698dcf4ed12600323ad696899cf595800c4af9a5a262b066600312a5a2673d12029800be696899cf620c96002f9a5a2673d651f1800be69689a1173d65600296899cf5950b039800be696899cf638896002f9a5a2673d552b1800be696899cf5850e6002f9a5a2673d953edaf9ae296899cf5941e7
  | 6, 2, 1 => 0x322be696899bb595af9a5a2673d65350077002f9a5a2673cac209800be6cd73d464484d6002f9a5a2673d97225800be696979cf518e56002f9a5a5e594e5199800be696899cf67cc46002f9b1296899fb73d800be6969bdcf4ecd46be696899cf5191228def9b2e96899cf448ac7002f9a5a2673d6b449800be696899cf678fb600000c4af9a5a266ed400c669689a0d715126
  | 6, 2, 2 => 0x2f9a5a2673d5106daf9a5a2673d65438ac7002f9a5a26825cf449800c8a8a899cf4488960028a899cf59512001800a5a266c5653500e6be696899da73d65449c00be62673d6f3ec2e600312be69673c4d105af9a5a2673d6544872700296899cf59508039800be696899cf448186002f9a5a2673d652b1800be696899cf5b51260031abe69689965351800be5cf594d41342e6
  | 6, 2, 3 => 0x2f9b1296899bf595af9b1296899cf594a37002f9899cf5951204d800c92f9a3e2673d126002f9a5a2673d553dd800be6969462673d656be69689a0059512225c00baa96899cf59512600296899cf56d12011800be696899cf50d126002f9a9696899cf519800a5a58899cf5940e6002f9a969689965199800be6cc899cf519126002f9b8a2673d57449800c4af9a5a264a8666
  | 6, 2, 4 => 0x312bfa96899cf449800be696899cf594f7600000a5a26594d70396f9a5a2673d97518767002f989946448660b9800be696899cf65c936be6969b22673d122b1c00be696899cf5a9126002f9a5a2673d8f449800be6c4a5a266ed466002f9a5a2673d65305800be696889cf595126002f9a5a5873d65391800c4af9a5a26350666002f9a5a2673d654a9800be696899cf554d46
  | 6, 2, 5 => 0x2f9a5a6089965199800be696899cf3ec896002f9a5a2673d54449800be696899cf594b56002f9a5a2673d46471800be695899cf595126002f9a5a265951c199800baae3a5a2673d656002f9a5a2673d7e595800a5a5e899cf2240e600312be696899cf2c1800be696899cf35082600312be69692a2673d800c4a96899cf3ec0e600296899cf6a965039800be696899bb545126
  | 6, 2, 6 => 0x2f9899cf5bd12099800c4af9a5a2673d8e6002f9a5a2673d65271800be696905cf594d06002f989a0d73d120b9800be696985cf519126002f9a5a6f899bb595800be6969ca2673d656be696899cf594d41e5c00be696899cf5ac246002f9b3a96899cf595800be69689965498666002f9a5a267c965341af9a5a33899cf519127002f9a5a2673d65351800c4af9a5a2673ce26
  | 6, 2, 7 => 0x31fa5a52899cf595800a5a2673d462b00e6002f9b829659512199800a5a26594ac1980e600308a5a2673d46449800be696899cf51905600312be696899ca449800be69689965414666002f9b1a9689965199800be696899cf59422600296899cf67912039af9a5a93899cf594d47002f9a594644866135800be696899cf5950b6002f9a5a2673d652e5800be696a11a3594ac6
  | 6, 2, 8 => 0x22673d6f4482e039800be696835cf4484d6002f9a5a8468d43449af9a5a2673d58448ac700312be696899cf65d800be6c4899cf5182e6002f9a5a5e899cf565800be6c4899651982e6002f9a8296899cf59580000296899bb5940e5be6c4a5a2673d512b1ef9a5a267edcf44889700312be6969662673d800be696939cf594fb6002f9a5a5e899cf679800be6e0a59cf519126
  | 6, 2, 9 => 0x2f9a5a2673d65421800be696899c0594d46002f9a5a266c5653dd800be696899cf5945d6002f997a2673d6f0b9800c1e96899cf518fb600307a5a26594fb199800be696899cf324726be6c4a5a33899cf595c00be6968996535c0e6002f9b122673d463c1800be6c4899653c0666002f9a5a266c565305800be62673d514482e6002f9a5a2673d66449800c1296899cf594d06
  | 6, 2, 10 => 0x2f9a5a2673d65481800be6c4a59cf5184d6002f9a5a2673cfb24d800be696899652cc666002f9b129659466135800be696899cf4488f6002f9a5a2673d65431800be69692e2673d656be696899e573d652b1c00be6968a62673d656002f9a5a266c565351800be696899d2595126002fea5a2673d12011800a59cf5944d1040e600322c4a8a899cf449af9a5a2673d76595127
  | 6, 2, 11 => 0x2f9a5a2673d6540d800be626841354482e6002f9a5a2673da9595af9abe969122673d657002f9a5a2673d65385800be69689a00594dd6002f9a522673d65449800be6e0b129673d65600322a2a2673d653ed800be696899d973d656002f9a5a58899cf595800be69673d514484d6002f9a5a2673dc4595800a5a265952a1980e6002f9a5a44899cf225800be696899cf518b36
  | 6, 2, 12 => 0xbe696899cf595122b5c00c4a96899cf4488d6002968996535066039800be62673d46448176002f9b12a5899cf595800be6d9a5a266ed656002f9a3e26859cf449800be62672d654482e6002f9b8e1673d12225800c5696899cf595126002f9a5a2673d460e1800be696899bb5940e6002f9a5a26594660e1800be696899cf66d656002f9a5a2673d84449800be696a11a3594d46
  | 6, 2, 13 => 0x312be696899cf3ed800be696899cf6a9656002f9a5a104d512135800002f9a5a26594d75002f9a5a2673d6510d800c4a9697a2673c0e600312a5a2656d12199800c7b0ea5a2673d126002f9a5a5c899cf595b19a5a2671565448ac700296899cf44889039800be696899cf6e1656002f9b8e4a859cf595800c1a96899cf594fb600296899cf67cc9039800a5a2673d463500e6
  | 6, 2, 14 => 0x2f9a5a26678fb199af9a5a2673d65448a67002f9a59cf594cc135800be6b8a5a2673d466002f9ae29689965199800be696899654a8d4600296899cf594e2039800be6968f1cf594d46be696899cf448ac029c00be696899cf5187c6002f9a59cb59512135800be6e3889cf595126002f9a5a2673d95449800a5a4a899cf5940e6002f9a5a5e899cf225800c4af9a5a2473d126
  | 6, 2, 15 => 0x2f9899cf594410b9800be696899cf565126002f9a5a2675165351800be69689a106b1126002f9a5a2673d9e449800be696899cf448906002f9bba96899cf595800c1e9694a2673d656002f9b5e26595120b9800be696899cf52112600296899cf63965039800c2a96899cf595126c4af9a5a2673d1215dc00be6969fa2673d656002f9a5a2173d65449800be696899cf448056
  | 6, 3, 0 => 0x296899cf65d65039800be62673d6f4482e6be696899bb595122b1c00a5a2673d653600e6be696899cf594fb15dc00002f9a5a266ed655002f9a5a44859cf595800c4ac4a5a2673d5b6002f9a5a266ed654cd800be696899aa595356be696899cf519121c9c00be5cf448891342e6002f9a5a2673d462b1af9a5a2673d653b4ac7002f9a5a26594ac199800be696899cf69d656
  | 6, 3, 1 => 0x2f9a5a5e899cf24d800a5a2673d653540e600312be6969122673d800be696899cf3ec046002f9a59cf5944d105800be696a3e2673cfb6002f9a5a2673d86595800be6969bdcf6393b6002f9a5a26785cf595800a5a2673d1224c0e6002f9a5a2650d12199800be696899cf5943f6002f9a5a266c5aa595800be6d7a59654484d6002f9a5a266ed654ed800be62673d614482e6
  | 6, 3, 2 => 0xbe6c4a5a2673d651c9c00c4af9a5a54899cf600296899cf470ca039800be69673d614484d600310be696899cf449800c8a8a97a2673d656002f9a5a2684112265800be696899cf5192a6002f9a59cf5bd12135800be696899654a8666002f9b2e2673d120b9800be696899cf594596002f9a5a6f73d12259800be696899cf2cc9b6002f9a5a3b899cf595800be696899cf5ecac6
  | 6, 3, 3 => 0x30fbe696899cf449800be696899cf518f76002f9a5a26594f7199800be6c4899cf649656002f9b3e96899cf449800be696899e7594d4600312be6e3859cf449800be696899cf518c16002f9a5a26594c1199800c669689965448696002f9a5a2273d46449800bfef9a5a2673d126002f9b122673d652e1800be69688965448666c8af9a5a44899cf595c00be696899d3595126
  | 6, 3, 4 => 0x2f9a5a2673d46351800c4a96899cf4480e6002f9a5a26594d4199800be6cba59cf4484d6002f9b1296899cf50d800c7a969b21c73d126002f9a5a263ec89199800be6eba5a2673d656002f9a5a2673d79595b12be696899cf414ac7002f9899cf5950e0b9800be696899cf5f946600000be696899651ad400be696899754485e6002f9a5a2673d40449af9a5a32899cf595127
  | 6, 3, 5 => 0xbe696899cf5951227dc00c4af9a5a5e899cf600322b7a2673d65449800be696899cf59423600296899cf594fb01d800be6969ca2673d466002f9a5a81899652b1800be696899cf448896002f9b6e96899bb595800be6bfa5a2673d656002f9a5a84899aa595800be696899cf594f66002f9a5a2673d65309800be6e3859cf594fb6002f9a5a2673d9f325800baac4a5a2673d656
  | 6, 3, 6 => 0x2f9a5a26715bb595800be696899cf64d656002f9a5a2673d6f32db12be696899cf448c47002f9a5a2673d652c1800be696899cf5190b6002f9a5a265950b199800be69692a2673d65600296899cf594fb039800be696899dc595126be696899cf594ed2e5ef9a5a2680165448ac7002f9a5a4473d65339800be6266c565448156002f9b8a2673d652b1800be696899f3350896
  | 6, 3, 7 => 0x2f9a5a2673c9d225800be696939cf595126002f9a5a2673d8e595800be6c4a5a266ed516002f2baa96899cf595800be696899cf3fc896002f9a5a267bdcf595800be6c4a5a2673d6a6002f9b8e96961cf595af9a5a5e8e5cf594ac7002f9a5a2673d63449800be62673d6f0b8246c3af9a5a2673d122b1c00be6c4a5a2273d656002f9a59cf5950e135800be696899cf594e26
  | 6, 3, 8 => 0x2f9a5a266c546351800be6969662673d656002f9a5a2673d65361800be6969bdcf4ecfb600000be6baa5a2673d400899cf4482e0380a6002f9b362673d462b1800be696899cf519086be69697a2673d6515dc00a5a2673d654640e6002f9a5a2659508199800be696899ca59512600312be5cf4484d0b9b12be696899cf448077002f9a5a2673d652ad800be66c899cf4482e6
  | 6, 3, 9 => 0x2f9b0296899cf679800be696899cf59437600319be696899653b5800c7af9b89cf59512600296899cf4480e011800be6a2a5a2673d65600296a3e2673d12039800be5cf594fb1342e6002f9b8a2273d65449800be69673d654484c6002f9a9e96899cf595af9a5a2673d653ec077be696899cf595120e9c00be696899cf65d656002f9a5a2673d652f5800be696899f973d126
  | 6, 3, 10 => 0x2f9a5a70899cf595800be696899cf594d56002f9a5a267b1cf225800c8a8a899cf595126002f9a5a266eda1595800be696899cf5942c6002f9a5a8189965351800be69673d65134406002f9a5a5e899cf011af9a5a2673d46448767002f9a5a8f97a2673d800be696899cf448936002f9a5a2673d65071800be6969622673d466002f9a5a6c73d12135800be69696226594666
  | 6, 3, 11 => 0x307ad696899cf595800be6969b62673d126002f9b122673d513c1800be696899cf470ca6002f9a5a2673c89091b1dbe696899cf594d47002f9899cf561120b9800be6af899cf6c5656002f9a5a8468d12225af9a5a267edcf448ac7002f9a5a52899cf225800be6c4899cf5442e6002969122673d65039800be696899cf678d060029673d121340e029800be6e2899cf594d46
  | 6, 3, 12 => 0x2f9a5a266ed6506d800c8af9b81cf595126002f9a5a2673daa519800be696899bb5942e600312be696898fb199800be696899aa594666be696899cf50d12225c00b8e1673d654480e6002f9b65b159512135800be696899cf554fb6c7b12be696899cf351c00a5a26448891980e6002f9899cf51912209800be6c4a5a26749656002f9a5a266ed65135800be696899cf594ee6
  | 6, 3, 13 => 0x2f9b7296899cf449800be696899cf595296002f9a5a2673cfb209800be696899cf644fb6002f9a5a6a73d39449800be62673d653982e600312be696899f3351800be6cd899cf518d46002f9a5a2673d71449800be696899bb594f0600312be696899cf449800be69673d584484d6002f9b8e5e859cf595800be6c4a59cf5444d6002f9899e573d650b9800be69697a26224666
  | 6, 3, 14 => 0x296899c559512009800be69694e2673c896002f9a5a2673dbb225800be696795cf5944d6002f9a5a2673d503ed800be696899bd594d46002f9a5a2667912199b12be696a4e2673d127002f9a5a2473d65449800be696899cf594fb60030aa5a2673d46449af9a5a5e73d65394ac7002f9a5a266ed65325800a5a5e899cf5940e6002f9a5a26594d4189800002f9aba2673d655
  | 6, 3, 15 => 0x2969bdcf4ed12039800be696a162673d65600296899cf65d46039800c6626715654482e6002f98996f448660b9af9a5a93899cf594fb700312be696899cf275af9a5a5e899cf594c4700000be696899bb519400be696899cf5950a6002f9b0296899cf225800c4af9a5a55899cf600296899653500e02d800ad69689a1c73d656002c4a5a2673c89039800be696899462b0666
  | 6, 4, 0 => 0x2f9a5a2673d86519800be62673d120b80a6002f9a5a6f979cf4ed800be696899cf595196002f9899cf594f006d800be696899cf340896001cf595121342e039800be69689a0d73cac600296871cf59512005800be696899cf635656002f9a5a2673db6595800be696899cf52d126002f9899cf5942e06d800be696899d673d126002f9a5a2673d6c449af9a5a2673d65448577
  | 6, 4, 1 => 0x2f9a5a265192a199b00be696899cf59512700319a59c559512135800c4af9a5a2673d0f6002f9a5a2673d12011800be6c4a5a2673d9e6002f9b1296899cf241800be696a3e2673d126002f9a5a26789cf595800be696911cf68d656002f9979cf5944d0b9af9a5a5e899cf594077002f9a59cf5184d105800be6e0b5e96595126002f9a59651984d105af9b8296899cf594d47
  | 6, 4, 2 => 0x2f9a5a2673db5595af9a5a53899cf5943a700312be69694a2673daf9b1296899bb594ac7002f9a5a2673d512b1800be696899cf5943c6be696899cf5951222dc00be696899cf594396002f9a5a2673d69449800c4af9a5a267b1cf6002f9b362673d1224daf9a5a2673d65448b47002f9a59cf5944d06d800be6c4a5a2673d596c4af9a5a2673cd42b1c00be696899cf61cd46
  | 6, 4, 3 => 0x2f9a5a267ede573d800c7a1c73d654482e6002f9a5a2673d79519800be6969362673d656be696899cf5951c2b1c00c66f9a5a2635089600296899cf55512039800be6266ed654482e6002f9a5a2673cfb1cd800be696899cf594bf600312be696899cf091800be6969122673d656002f9b122673d6f0b9800c4af9a5a8468d126002f9a59cf4484d029800be62673d653b42e6
  | 6, 4, 4 => 0x2f9b82cba59cf449800be62673d6e4482e6002f9bca96899cf565800be69689912224666002f9899cf5951f091800be6ae899cf715656002f9a5a58871cf595800be696a11a3594fb6002f9a5a5e899cf555800c3af9a5a2673d046be6968de2673d65449c00be6968999f324666002f9a5a54899cf595800be6968994635066600312a5a2644866039800be696899cf29c896
  | 6, 4, 5 => 0x2f9a5a26841352b1800be6966ed654484d6002f9a5a26835cf351800bf29689965448646002f9a5a4a899cf519800a5a2673d463ec0e600296899cf44882039800be69692a2659466600296899653ec66039800be69673d653b44d6002f9a5a2673d8a595800be696899cf594af6002f9b8e1673d65449af9a5a58899cf59489700312be69697a26199800be696899dc594a76
  | 6, 4, 6 => 0x2f9b3ec4a5a2673d800c8a2673d6544831600296899f3594d4039800be6cfad696899cf6be696899cf5dd65449c00be696899cb594ac6002f9a5a5e899cf209800be6eda5a2673d656be6e0a59cf595122b1c00a5a2673d654480e6c4af9a5a2673cd4305c00be696899cf518e26002f9abe266c565351800be69689965388666002f9a5a2673d93519af9a5a2673d65414ac7
  | 6, 4, 7 => 0xc1e96899cf594fb2b1c00bfaf9899cf4482e600312be69694e2673d800be69673d653f44d600312be696899cf6ed800be69673d654844d6be6c4899cf594f02b1c00a5a2673d6546c0e6002f9a5a267a9cf595800be696899cf631656002f9a5a26815cf449800be696899cf639466002f9a5a2663965199800c3ef9b1296899cf6002f9a5a5e899cf595800be696899cf448856
  | 6, 4, 8 => 0x2f98e62673d650b9800be696899cf594aa60029689965470d7039800be6d7ae296899656002f9a5a2659512195800be69689935448536002f9a5a26594d402d800c4af9a4a2673d126002f9a5a2673d51351800be6c4a5a2673c89600312be62673d050b9800bee9673d654484b600312be6c0a5a2673d800be6b5a5a2673c896002f9a5a44899b1595800c4ac4a5a2673c0e6
  | 6, 4, 9 => 0x2f9a5a2644893199800be5cf595121342e6002f9a5a2673d6549daf9a5a2673d65448077002f989a00595120b9800be69689a0b4d5126002f9a5a2673d65451800c4af9a5a2673cd06002f9a5a6f73d3b449800be696899cf65d466002f9a5a2665d65199800a5a2673d1c0380a600000be696905cf595400be62673cac2242e600296899cf5949d039800be696899cf5947d6
  | 6, 4, 10 => 0x2f9b368f899cf449800be6968e5cf5944d6c4af9a5a2673d052c1c00be69698e5e73d656002f9bca96899cf225800be696a0626448896002f9899cf5951e0b9800c8a8a899cf5191260030ebe62673d120b9800c8a8a89965448666002f9a5a2272d65449800c4af9a59cf4144d6a5a2673d653ecac29dc00c5ef9a5a26594d46002f9b5e96899652b1800bfaf9a59cf4484d6
  | 6, 4, 11 => 0x29694a2673d65039800be696979cf625656002f9b2eb8a5a2673d800be696899cf584ac60030ea5a2673d45449800a5a267b1cf5940e6002f9a5a2672d65351800be6969be1f73d126002f9a5a2673d6f2b1800be696801654484d6002f9a5a266ed65225800be696899cf678c86002f9a5a2684135351800be6afa5a2673c896002f9a59cf2b089135800be6e2899cf448896
  | 6, 4, 12 => 0x2f9a5a84979a3595800be6a8899cf519126002f9b1296899cf24d800be696899cf5d1126002f9a5a2673d65279800a5a2673d650900e6002f9a5a2673da8595800c4af9a5a2673ca76002f9a5a2673d55449800be696899cf67d056002f9a5a266ed65395800be6d1899cf5951260030ebe69673d12135800a5a8468d654480e6002f9a5a2682d32449800c6712be696898d46
  | 6, 4, 13 => 0x2f9a5a6a73d3b449800be696899654a4666002f9899cf350890b9800be696a4226594d46be696899cf59512079ef9a5a2673d9e3ecac7002f9b2e96899cf2b1800c8ac4a2a2673d656002f9899cf594d90b9800c8ab5a5a2673d65600296899cf594d7039af9a5a2673d65350b87be6b8a5a2673d652b1c00be62673d6532c2e6be696899cf595122e9c00c4af9a5a26448666
  | 6, 4, 14 => 0x22673d654702e039800be696a1165448716002f9a5a2673d65449800be6267edcf4482e6002f9a5a2f59512185800be696899cf518fb6002f9a5a2673d12209800be696899cf645126002f9a5a26594fb199af9a5a3373d65448807002f9a5a267cd65305800be69689a0473d656002f9a8696899cf595800a5a5e899cf5180e60029697a2659466039800be69673d654482b6
  | 6, 4, 15 => 0x2f9a5a5e73d652f1800be696899cf5951b6002f9a5a2673d65081800be69673cd42244d6002f973d651342e091800be696899e373d6560031dc4a96899cf449800be69699a2673d126002f9a5a2273d61449800be696899f3594d46002f9b6626595121b9800be696899da73d656002f9a5a2673d50449800be696899cf6dd656002f9a5a4173dc5595800be6d7a5a26594d46
  | 6, 5, 0 => 0x2f9a5a2673d653fd800be6967edcf4484d6002f9a5a2673d61351800b0296899cf5940e6002f9a5a2684143449800c4acaa5a2673d126002f9a5a2673d6f351800002eaa5a2673d655be696899cf50d122b1c00a5a53899cf5940e600296899cf6ed65039800c4af9b1296899cf6002f9a5a2673d68449800be696899e473d65600312be6b5a5a2673daf9a5a2673d46448577
  | 6, 5, 1 => 0x2f9979cf594e50b9af9a5a2673d654a8ac7002f9a5a2644866011800be696a3e26448666002f9b362673d97519800be69689965448166002f9a5a2673d1c029800be696899cf5949d6002f9a5a5e865cf595800be6969562673d656002f9a5a266e1653ed800a59cf5951c1340e6002f9b8a1673d65449800c4af9899cf2b02e6002f9a5a265951c35d800be6969bdf473d126
  | 6, 5, 2 => 0x312be69673cac135800be6968fa2673d65600312be6e2899cf449800be696899cf4488e6002f9a5a6c899cf2b1800c4af9bca96899cf6002f9b2e96899cf351800be696899cf594da6be696889cf595122b1c00c4af9a5a81899126be62673d65448f028dc00be6968ae2673d656002f9a5a2673d65109b12be6968e62673d127002f9b128e899cf595800a5a2673d653400e6
  | 6, 5, 3 => 0x2f9a5a6f89a00449af9a5a2673d65350ac7002f9a5a2673d6543d800be696a0626594fb6be696899cf5e965449c00a5a2673cac0380a6002f9a7e2673d12209800c4af9a5a266ed656be6c4a5a2673d6515dc00be696899cf50512600312be6afa5a2673d800be6969122673d466be696899cf594f72b1c00be69691226594666002f9a5a2273d65439800002f9a5a266ed515
  | 6, 5, 4 => 0x2f9b1296899cf011800be62673d653f02e6002f9a5a2673d8a519800be6e3859cf519126002f9b1296a3e2673d800be696a11a3595126002f9b8e1659512199800be69694a2673d656002f9baa96899cf595800be696899654487f6002f9a962673d6506d800be696899ec73d656002f9a962673d650b9800be6e2899cf594fb6002f9a5a266cd65449800be696899cf448736
  | 6, 5, 5 => 0x2f9a969673d65135800be696899cf594ae6002f9a5a2673d582b1800be696899cf594fe6002f9a5a2673d65379800c4af9899cf3502e600296899cf51912039800be69689a0e594d46002968996544866039800be696899cf594d76002f9b66266c5652b1800a5a2673d6529c0e6002f9a5a6973d65449af9a5a2673d6542cac7002f9a5a2673d65091800c6696899653500e6
  | 6, 5, 6 => 0xbe696899cf595082b1c00be62673d654702e6002f9a5a2673d654a1800be696899f36a9656002f9b12266ed653c1800be696899cf44845600303a5a2673d653ed800be6cd899cf518fb6002f9a5a2673165449800be6d6a5a2673d126002f9a5a2673cfb26d800be69689dcf595126002f9a5a5e899c4595800be6c4899bb5942e6002f9a5a5e899cf519800be69697a26594666
  | 6, 5, 7 => 0x2f9a5a2673dbb595800be6c4a59bb5944d600313be62673d120b9800c7af9a5a266ed65600296899cf3500e029800be6969bd3b448666002f9a5a2665d46199800be6e3b121673d656be696899b1594d42b1c00c4af9a59cf3504d6be696899cf594f72d5c00be6969b22673cd46002f9b129689889199800be6968f1cf595126be696899cf59512019c00be696899cf65cc76
  | 6, 5, 8 => 0xc4af9b8296899cf449c00be62673d654142e6002f9a5a2e89965449800be690899cf519126002f9b0296899cf595800be6c0a2a2673d656002c4a5a2673d65039800be5cf519121342e6002f9595121984d0b9af9a5a2673d46448077002f9a5a2659527199800be696899cf594766002f9a5a36899cf595800ad696899cf5940e6002f9a5a53899cf595af9a5a58899cf594ac7
  | 6, 5, 9 => 0xbe6c4a962673d652b1c00be696899cf594d06002f9b66266c565351800be6f2b8e1673d656002f9a5a265951219d800c3a96a2a2673d12600312a5a2673d9c449af9ba6969122673d657002f9b81cf595120b9800899cf594ac0b80e6002f9b0296899cf541800be6d9899b1594f76002f9a4a2673d65449800be6f1a5a2673d656002f9a5a2682965449800be69673d654704d6
  | 6, 5, 10 => 0x2f9a5a2673d873ed800be6c4a5a6f73d3b6002f9a5a266ed654d5800be696899cf5944a6002f9a59cf59505135800be696899cb448896002f9a59cf4ed120d1af9a5a2673d65438ad7002f2a5a2673d65039800a5a81899654480e6002f9a5a2673d58351800c1e2673d653ec2e600319a5a26715652b1800be696899653049d6be6e0a5a2673d653edc00be696899cf594ad6
  | 6, 5, 11 => 0x2f9b11cf5944d0b9800be69689a104d4e26be6c4a5a2673d6501dc00be69689974448666002f9a5a26594d4275800be696899cf2b00a6002f9a5a2655512199800be696899cf65d516002afa5a2673d65039800002f9a5a2673d955002f9a5a8197a26595800a59cf594ac1340e6c4af9a5a2673cfb2b1ef9a5a2673daa594ac700312be6baa5a2673d800b8a2673d654480e6
  | 6, 5, 12 => 0xbe696899cf679122b1c00c66f9a5a26594d46002f9a5a2673d56449800be6969a22673d12600307a59cf594fb135800be69673d653c44d6002f9a5a2673d651ad800be696899eb73d656002f9a5a266edb1595800be6c473d653c04d600319be696899653dd800be6968e5cf594a06002f9a5a2673d651e1800be6e297a2673d65600319be69689965305800be62673d652cc2e6
  | 6, 5, 13 => 0x2f9a5a266ed652b1800be696899b1594d06be696899cf595122d9c00be696899c4595126002cd899cf51912039800be696899cf58112600296899cf5951c3ed800be696899cf519126002f9a59cf594b3135800be69689965448666be6969122673d65225c00be696899cf595236002f9899cf594380b9800be696899cf594a76002f9a5a26518fb199800be69689912208666
  | 6, 5, 14 => 0x312be696899cf425800c4af9b1296898666002f9a5a2673c89105800be696899df594d46002f9b1296899cf555800be696899cf5a81b600312899cf56d120b9800be69689a0d73cfb6002f9b365e899cf519800c7a96871cf594ac6002f9af696899cf595800be696899ec594d46002f9a6696899cf595800be6d7a5a26448896002f9a5a267cd46351800899cf594d40b80e6
  | 6, 5, 15 => 0x2f9899cf678fb0b9800be6c4a5a2673c82600322a2a2672d65449800be696899cf5189d60029673d653504d039800be69689965274666002f9a5a2673d7b449800be696a12266ed656002f9ae22673d650b9800be6d8899b1595126002f9a59cf5944d0e1800c6696899c5594d46002f9a5a38899cf595800c52f9a5a2673d056002fa899cf595120b5800be696899cf50ced6
  | 6, 6, 0 => 0x2f9a5a2673d653ad800bfaf9a5a2673cac6002f9899cf594ac0b9800be62673d6d4482e6002f9b1296899cf595800be6968d62673d656002f9a5a2673d513ed800be6b5a5a2673d656002f6a5a2673d65449800be696899cf66d58600312a59cf56d12135800be6e3a5a2671165600312be696a0a26449800be62673d6b4482e6002f9a5a2673cd4029800be696899b8595126
  | 6, 6, 1 => 0x2f9a5a266ed65351800c4af9a5a2672d12600319a5a2671565421af9a5a2673d46350ac7002f9a59cf678fb135af9a5a2673d654487a7002f9a5a2673d1209d800be62673d65448496002f9b8ec0899cf595800a5a2673d654600e600296899cf4480e025800be6b8a59cf5944d6002f9a6a9673d65449b01be696899cf594d47002f9a5a267b5653ed800c4af9a5a2673d166
  | 6, 6, 2 => 0x2f9a5a8468d46449800be69689a104d4fb6002f9b8a2673d65449800be69694a2673d46600322b5e8a89965449800be69689a00594ac6002f9a5a5289965199800c7a96871cf594d46c4af9a5a5e899cf2b1c00be696899cf5949f6002f9bca96899cf595800be62673d434482e6002f9a5a267b1cf519800be696a0626595126002f9a5a267b165199af9a5a6f73d3b448897
  | 6, 6, 3 => 0x2f9a5a2673d653a5af9a5a2673d65388ac700319c3a96899cf449800be62673d654a82e6002f9a5a2673d120bd800c3af9a5a2673cac6002f9a5a2672d653ed800be6969a5cf519126002f9a5a2673d46091800be69689965198246be69692a2673d652b1c00be6afa5a2673d656be696899dc595122b1c00be696899cf438896002f9a5a267496506d800be69673d652b04d6
  | 6, 6, 4 => 0x2f9a5a5e89946199800c8a8a899cf585126002f9a59cf50d12135b12be6e1a5a2673d127c0af9a5a2673d65449c00be62273d654482e6002f9a5a2680143449800be696899653f8666be6a5899cf5951228dc00c66f9a5a266a96560031ea5a1c73d6542d800be696899cf518de6002f9a5a2673d65381800a5a26519121980e6c4af9a5a2673d122e1c00be696899cf594fa6
  | 6, 6, 5 => 0xbe6969123f899cf595c00c8af9a3e2673d126002f9b362673d46449800c4af9b5e96899126002f9a5a2673d1226d800be696899654a06660029689a0d73d12039800be696899cf538d4600312a5a26831cf449800be62673d653dc2e6be696899cf594fb2e1f07c0696899cf595127002f9a5a80899cf449800be62673d653042e6002968a1cf59512031af9a5a2673d8e594ac7
  | 6, 6, 6 => 0x2f9a5a26805cf449800be62673d6f51912600322b2e8a899cf449af9a5a2673d97594ac700312be696899cf105800be696899cf5f5656002f9a5a2673d650e9800be6c4a5a8468d656002f9b9296899cf595800be69697a26835cf6002f9899cf5ac2e091800bfaf9a5a2673cd46002f9899cf594d40b9800be69673d654a84d6002f9a5a2673d16011800be62673cfb2242e6
  | 6, 6, 7 => 0x2f9b0296899cf519800be6968e5cf594386002f9b029689965199800be6afa5a266c5656002c4a5a2673d46039800be69673d653dc4d6002c4a5a2659466039800be62673d6542c2e6002f9a5a2673d461d9800be69694e2673d466002f9a5a2673dbb519800be69694e26594666002f9b5e96899653ed800be696899bb594666002f9a5a2673da5595800be69673d653044d6
  | 6, 6, 8 => 0x2f9a5a5e899cf545800c8a8a899cf5950e6002f9b1296899cc595800be696899fb73cac6002f9a5a2673d65445800be69673d653504d6002f9a59a3595120c9800be696a222673d126be69689a166c565351c00be69689a00594d46002f9a59cf3ec89135800be69689a0a519126002f9b0e96899cf595800a5a2673d514480e6c0696899cf5951229dc00be62673d650b8226
  | 6, 6, 9 => 0x2f9a5a2673d65441800be696899f773d126002f9899cf595080b9800c46f9a5a2673d126002f9a59cf5950b135800be6d9899b1448896be696899cf5951221dc00be696899cf584fb6002f9a5a2673d65419800be696899cf518d06002f9a5a2673d65095800c3af9a5a2673cd46002f9a5a26594d0199800be6d4a5a2673d656002f9a5a2673d6f3ed800be6a6a5a2673d656
  | 6, 6, 10 => 0x296899cb59512039800a5a2673d123280e6002f99622673d650b9800bf2f9a5a26594d46002f9b2e96899cf3edb12be696899cf448ac70029689a104d512039800be696899cf678c96002f9a5a2673d87449800be696899de595126002f9a59cf5c912111800be6c0a5a266e1656002f9899b1594d40b9af9a5a267edcf448567002f9a5a2673d65461800be696899cf448096
  | 6, 6, 11 => 0x2f9a5a2673d4629d800be6968996529c666002f9a5a7e899bb595800be62675165448286002f9a5a5e899cb595af9a5a2673d653ecac7002f9a5a64899cf449800be6baa5a2673d65600319be69689946351800be69673d654204d6002f9a5a26795cf225800be696899cf5952b6002f9a5a267a165351800be69697a26841356002f9a5a2673d12205800c4af9a5a2673d0e6
  | 6, 6, 12 => 0xbe696899cf52d122b1c00be6c4899cf594246002f9aaa96899cf595af9a5a5e899cf594b87002f9b62c4899cf595800899cf448890b80e6002f9a5a267edcf351800be696961cf5944d6002f9a5a266b165351800be6e294e2673d656002f9bca96865cf595800be6969ce5e899cf6002f9a5a2651912199800be696a0653899656002f9a5a265952a16d800be6966c5653504d6
  | 6, 6, 13 => 0x2f9a5a267f965449800be696899cf2241b6c5af9a5a2673d46449ef9a5a2673d65448a5700319a5a2671512225800be69689a166ed656002d7a5a2659512039800be696899cf5eca76002f9abe266c565449af9a5a8468d65448897002f9a5a2673d12181800be696899f673d126002f997a2673c890b9800be69689a0d73d12600312be62673cfb0b9800be62673daa5942e6
  | 6, 6, 14 => 0x2f9899cf679120b9800be6c4a5a2673d466002f9a5a2673d65425800be6c4a5a2659466600320be69687dcf449800be6969b22673cfb60031eb7a9673d65449800be6b5a5a2673d466002f9ad69689965199800a59cf448891340e6002f9b5e9697a26595800a5a2673d651040e6be696899cf59512289ef9a5a8f899cf448ac7002f9a59cf594e50e1800be6c4a5a2673d566
  | 6, 6, 15 => 0x2f9aba2673d65351800be696899ff59512600296899cf58512039800be696899cf594d26002f9a5a2673d51449af9a5a2673d65350a37002f9899d4594d40b9800be696979cf2244d600296899cf5bd12039800be6c4a5a26711656002f9a5a2673965449800c4af9a59cf3ec4d60030dbe696899cf449800be69673daa5944d6002f9a5a6f911cf595800c4a96899cf56d056
  | 6, 7, 0 => 0x2f9a5a37899cf595800be69695a2673d656002f9a5a86899cf595800be696899ed595126002f9a5a8289965449800c4af9b66266c5126002f9a5a5e899cf585800be696899cf594dd6002f9a5a2673d62449800002f9899bb5942e5002f9a5a5e899cf5bdaf9a5a44899cf594ac700296899cf3ec0e029800be62673d462b02e6002f9899652b0660b9800be696a0e5e73d656
  | 6, 7, 1 => 0x2f9a5a266ed12225800be6f2a5a2673d466be696899cf595121d1c00be696899cf620c56002f9bca9689965199800be696899cf594d36002cba5a2673d12039800c3a96899cf56d126c5af9b1296899cf595c00be696a0626519126002f9a59cf67912135800be696899cf448836002f9a5a2673d651bd800be696899cf3b4896002f9a59cf52112135800be6e0ae29673d656
  | 6, 7, 2 => 0x2f9abe96899cf519800c7a96871cf448896002f9abe9689965199800be62d73d654482a6002f9a59cf518ac135800be696899cf595166002f9a59652b066135800be696899cf594df6002f9b8a2673d46449800be5cf5944d1042e6002f9a5a2677565275800be6e289965448666002f9b66266c5653ed800be6dfa5a2673d126be6e3859cf595122b1c00be6f2a5a26711656
  | 6, 7, 3 => 0x2f9a5a2673d77595800be6b0a5a2673d656002f973d6f4484d0b9800be6265952a1982e6be69689a1673d46351c00be6e0a59cf594ac6002f9a5a77899cf595800be696899cf560fb6002f9a5a2673d6503db1dbe696899cf519127002f9a5a2684135449800be69689a1373d12600000be6966ed65135400be6f7a5a26595126002f9b2e9697a2673d800be696899bb595466
  | 6, 7, 4 => 0x2f9a5a73899cf449800c5e96899c5595126be6969122673d65305c00a5a2673d364480e6002f9b1e2673d46449800be69673d651343f6be69697a2673d652b1c00be696899cf594cc6002f9a5a2673d70449800be6969d22673d3e600296899cf5950e039800be696899cf594f56002f9899d3595120b9800be696899cb59512600312be696899e573d800be696899cf448ca6
  | 6, 7, 5 => 0xbe696899cf65d462b1c00be62673d122242e6be6afa5a26861cf595c00be6e2b122673d656002f9a5a2673d653d1800be696899cf60d656002f9899cf67cc90b9800be62673d463502e600312899cf4482e039800be626594d41982e6002f9a59654a866135af9a5a2673d65448b87002f9a5a2673d12251800be6c4a5a81899656002f9b362651912199800be69689965448636
  | 6, 7, 6 => 0x2f9b5e9689965449800c4af9a5a2673c1b6002f9899cf5bccb0b9800be6968e62673c89600319c4a96899c5449800be64a899cf5942e60022673d653ec2e039800be696899d84487e6c76f9b1296899cf595ef9a5a33899cf594d47002f9a5a2673d87341800c4af997a2673c2e6002f9a5a81899653ad800be696899cf5941f6002f9899cf5942e08d800a5a5f899cf5940e6
  | 6, 7, 7 => 0x2f9a5a6c97a2673d800be6e2a06265951260031ea5a52899cf595800be696899cf448566002f9a5a2673d65105800be69689a00448896002f9af296899cf595800be69673d9f3244d6002f9a59cf518d4135800c4a9673d121340e6002f9a596535066135af9a5a30899cf595127002f9a5a2673d12221800be69689a10721126002969b22673d12039800be62673d653882e6
  | 6, 7, 8 => 0x2f9a5a2673cfb029800be696899cf5851260029697a2673c0e029800be6968d22673d656002f9a5a4a73d65135800a59cf594fb1340e600312a5a2673d5b2b1800be696899cf5bd126002f9b36c4899cf519800be696899cf36c896002f9b829673d65351800c4af9a5a5e73c4d6002f9a5a26594d415d800be62673d8e5942e600319a5a26715653ed800be69673d122244d6
  | 6, 7, 9 => 0x2f9a5a267c965351800a5a2673d674480a6002f9a5a268018e595800c7696871cf595126002d9899b159512039800c4af9a5a2673ced6002f9a5a5e73d65105800be696899cf525126002f9899cf65d650b9800be6e3859cf56112600319a5a7f89965449af9a5a2673d55448ac7002f9a5a45899cf595800be69689a0d73cd06002f9a59cf594e2135b12c06f9a5a2673d127
  | 6, 7, 10 => 0x2f9a5a4173d65351800a5a2673d584480e6002f9b2e96899cf449800be6d997a266c5656002f9a5a2673d65079800be62673d1224c2e6002f9a5a2673d9f4f9b01be696899cf594fb7002f9a5a7394a2673d800b1296899cf5440e600312be696899bb449800c66f9a5a44899656002f9a59cf63965135800be69696e2673d656002f9b12267a1cf595800be696899cf6ed516
  | 6, 7, 11 => 0x31ea5a1c73d653ed800be62673c890b8246be696899cf595122b1c00be69673d975944d6002f9a5a2673d53449800be696899bb594fb6002f9aa696899cf595800be696899cf62d656be696899cf594b8091c00be69697a2673d586be696899cf518fb2b1c00c8ef9a5a266ed656002f9a5a2683dcf449800be62673d650b82c6002f9a5a2673d3f449800c7b12a5a1c73d126
  | 6, 7, 12 => 0xc4af9b1296899cf2b1c00be696961cf594e5600296899cf47089039800c8a8a73d654484d6002f9a5a2673d65495800be696899cf4d9126002f9a5a2673d2f3edaf9a5a2676dcf595127002f9a59cf44893135800c3af9a5a2673d976002f9a5a2673d65439800be69695e2673d65600296899e573d65039800be696899cf67d516be696899f3594d42b1c00be6968ea2673d656
  | 6, 7, 13 => 0x2f9a5a2673d6f091800be696899653506e6002f9b0a96899cf595800c1e96899cf594b36002f9a5a5e899cf511800be69697e2673d656002f9a5a267f946449800be6a4a5a2673d656002f9a5a2673d65065800c1696899cf594fb600312be62673d120b9800c4a96899cf56cd4600296899cf4f112039800be696899bb6d9656002f9a5a2683512199800be696899cf50cac6
  | 6, 7, 14 => 0xbe696899cf594d42f1c00c4af9a5a2680112600296899cf5941b039800be6969b22673d126002f9a5a2654512199800be696899cf5f09a6002f9a5a2673d80595800bfaf9a5a2673cfb6002f9b129689946199800be696889cf594ac6002f9899cf594fb0b9800be696899d773d126002f9a5a267d5cf595800be696899654485560025e899cf5942e039800c4af9a5a39899cf6
  | 6, 7, 15 => 0xbe696899cf594d41c9c00be6c4a5a26835cf6be696899cf595122d5c00a5a2673d120380a6002f9b022673d653bdb12be696899cf448b07002f9a5a5e73ce5225800c669697a26715656c7af9b0296899cf595c00a5a265951235c0e6002f9b66266c555449800be696899cf594406002f9a59cf5c512135800c4af9a59cf4484d6002f9a5a266eda3595800c4af9b0696899cf6
  | 6, 8, 0 => 0x2f9a6dcf59512121af9a5a2673d652b02470030ebe696899cf3ed800be6eeb829673d656002f9a5a2673d9e415af9a5a52899cf594ac7002f9a5a2673d5a449800be69697a2673c0a6002f9a5a7a73d65449800be696899f36ed656002f9a59cf594fb135af9a5a267b1cf594ac7002f9a5a26801653ed800a5a2673d652cca7600296979cf5944d039800be62673d6c4482e6
  | 6, 8, 1 => 0x296899bb59512039800be696899cb519126002f9a5a26595120a5800be6f0a5a2673d656002f9b1296899cf545b01be69697a2673d657002f9ad696899cf545800a5a2673d653b40e6002f9a5a2673d2e225800be6c8899cf595126002f9899cf4482e011800be6a5a5a2673c896002f9a3e2673d120b9800be6d9899b1595126002f9a5a2673d43351800be696899cf4b0896
  | 6, 8, 2 => 0x31ea5a5e871cf595800be696889cf594d4600312be62673c2e091800be69697a266bd656002f9a5a26821bb595800be644899cf5942e6002f9a5a5e899bb595800be696899cf594116002f9a5a2673d650f5af9a5a8494a2673d657be69697a2673d462b1c00be6c4a5a2673d626002f9a7a96899cf449800c1e96899cf678fb6002f9a5a2674165449800be696899cf561126
  | 6, 8, 3 => 0x2f989912224660b9800c5f12a5a2673d126002f9a5a26795cf595800be6c4a5a266ec896be696899cf519122e1c00be696a2a266ed656002f9a59cf4484d011800be696899cf678b36002f9ac62673d653ed800be6c4a5a2673c836002f9a5a8f73d12135800be69689965448336002fea5a2673d12219b1ec66f9a5a26594d47002f9a5a26835cf381800c72f9a5a26721126
  | 6, 8, 4 => 0x2f9b1296899cb595af9b0296899cf594ac7002f9859cf59512049800be696911cf5944d6002f9a5a2673d3c449800be69689a106ed656be696899d973d65449c00be696899cf594e66002f9a5a266ed65545af9a5a53899cf594ac7be696899cf6ed652b1c00be6c4a5a26841356002f9a5a2673d1c225800be696899cf59513600312a5a2673d1c039800be6f2a5a2673d516
  | 6, 8, 5 => 0x2f997a2673d650b9800be6d0a5a2673d516002f9a5a2673d653a9800be696448891984d600312a5a2673d05039800c4af9a5a2673cd16002f9a5a2673d64449800be696899cf699656002f9a5a2673d46105800be69689965198416002fea5a2673d12039800899cf595120b80e6002f9b5e9689946449800be696899cf511126002f9a5a2673d65169800be696899fb73cfb6
  | 6, 8, 6 => 0x2f9a59cf59512051b12be696899cf448a37002f9a5a2680135449800c4af9a5a2673ca8600322be6af899cf595800be6e0a59cf44889600319a5a2671565449800a5a2673cac2240e6002f9a5a265bd12199af9b1296899cf594b87002f9b66267b1b1595800be696899cf414896002968e62673d65039800be6c4a5a26594636002febe69697a2673daf9a5a2673d65340ac7
  | 6, 8, 7 => 0x2f9a5a2673d6506d800be69689961448666
  | 7, 0, 0 => 0x2f9a5a2673db1519127002f9a5a266c56544866700000be696979cf5944d6002f9a5a5e899cf59546700000be696899cf4480a6002f9a5a2673d65448697be696899cf595123c0ac8002f9a5a2682dcf519127002f9a5a5e899cf44889700000a59cf595121340e600312be696899cf448fb7002f9a5a2673daa59512700296899cf595464480e70031ebe6c4a5a2673d657be696899cf595122b02e800307be696899cf594ac7
  | 7, 0, 1 => 0x2f9a5a2673d654487b7002f9b1296899cf595357002f9a5a2673d46448ac7002f9a5a26595122b066700000be696899cf594ed6002f9a5a2673d464c9127c4af9a5a2673d65448898002f9a5a26841cf448897002f9a5a2673d652b0a77002f9a5a81899cf595127002f9b662673d654482e7002f9899cf595120b80e700301be696899cf595127be696899cf59512324ac8002f9a5a2673d653ece47002f9a5a8a899cf448897
  | 7, 0, 2 => 0x2f9a5a84899cf519127002f9a5a848996544866700312be696899cf68d127002f9a5a2673d9f594d47002f9a5a26859cf595127002f9b669673d654484d7002f9b1296899cf6c5657002f9a59cf595121340e7002f9a5a2673d65448647002f9a5a2673d65350d07002f9a5a26841cf594e27002f9a5a26871cf594ac700000c7a96871cf595126002f9a5a2673d7c594ac700319be696899c559512700000be696899bb595126
  | 7, 0, 3 => 0x2f9a5a267cdcf594fb7002f9a5a2673dbd59512700000bfaf9a5a2673d12600000be62673d654482e600322a5a8a899cf595127002f9a7e96899cf448897002f9a5a2673d654486270030bbe696899cf595127002f9b1296899cf594ac700312be696899f373d127002f9a5a2673da3594fb7002f9a5a265952a448667002f9a5a2673d9d595127002f9a5a2673d6556cac700307be696899cf594d47002f9a59cf59512134417
  | 7, 0, 4 => 0x2f9a5a2673d65519127002f9a5a26871cf594d4700000be69689a0059512600312be69697a2673d12700000be696899cf2b0896002f9b1296a122673d657c7af9a5a2673d65448898002f9a5a2673d9f448c97be6968e62673d65448ac8002f9a5a2673d46448d47002f9a5a265951235066700000be6968e62673d65600296899cf595120380b70031ebe696871cf595127002f9899cf5953b4482e700000c4af9a5a2673d056
  | 7, 0, 5 => 0x2f9a5a2673d65448327002f9a5a2673d65448e27002f9a59cf5953b4484d700000c3af9a5a2673d12600305be696899cf595127002f9a5a26801654ed12700312be696a2a2673d127002f9aa296899cf595127002f9a5a4a899cf59512700296899cf595123ec0e7002f9899cf595120b8267002968a22673d654480e7be696899f373d6544857800000be69673d654484d6002f9a5a26869cf595127002f9a5a2673dc7595127
  | 7, 0, 6 => 0x2f9a5a2673d6551512700319be696899cf448897002f9a5a26841cf594fb7002f9a5a8e899cf595127002f9b1296899cf594d47002f9b8e96899cf448897be696899cf59535448898002f9a5a26595121985e7002f9a5a8a899cf594fb700312be69689a1073d127002f9a5a2673d8e595127002f9a5a2673d6547d127002f9a5a2673d6556cd47002f9a5a2673d65448ce7002f9b3696899cf448897002f9a5a5e899cf594fb7
  | 7, 0, 7 => 0x2f9a5a2673d65448f9700296899f373d654480e7002f9a5a2673d82595127002f9a5a26855cf595127002f9b8e26859cf59512700000a5a2673d654700e6002f9a5a5e899cf68d657be696899cf595122b0898002f9abe96899cf594d4700000be696899fb73d12600296899cf68d654480e7002f9899cf715654482e700000be696899cf35089600000be62673d650b8246002f9a5a2673d46448667002f9a5a2673d97595127
  | 7, 0, 8 => 0x29697a2673d654480e700322be696899cf594ac7be696899cf595122b0a0800000be696979cf594e56002f9b8e96859cf59512700323be696899cf595127002f9a5a2673d65448a37002f9a5a2673d654480b700000c4af9a5a2673cac6be696a122673d65448898002f9a5a2673d65448717002f9a5a26775cf595127002f9b1296899cf594667002f9a5a5e899f373d657be696899cf59512394ac8002f9a59cf715654484d7
  | 7, 0, 9 => 0x2f9b3696899cf594fb700312be6e3a5a2673d127002f9a5a26841cf4d5127002f9a5a8a97a2673d657002f9a5a2673d7f595127002f9899cf595121342e7002f9a5a5e899cf5953e700296a2a2673d654480e7002f9a5a2673d654700e700312be6cda5a2673d12700317be696899cf595127002f9a5a6f899cf4ed127002f9a5a2673d65448fb7002f9a5a28899cf595127002f9b362673d65519127002f9a5a2673d65448e47
  | 7, 0, 10 => 0x307be696899cf448897002f9a5a2673d9f448897002f9b8e96899cf594fb7002f9a5a5e89a1073d65700319c4af9a5a2673d127002f9a5a26859cf519127002f9a5a2685965448667002f9899cf595123c02e7002f9a5a2d899cf595127be6a5a5a2673d65448ac8002f9a5a2673dcb595127002f9a5a265951219864700000be6a5a5a2673d656002f9a5a79899cf595127002f9a5a4f899cf5951270029689a1073d654480e7
  | 7, 0, 11 => 0xbe62673d464482e600000be626595121982e6c4af9a5a2673d65448ac8002f9a5a26809cf595127002f9a59cf595123c04d7002f9a5a2673da359512700000be6c4a5a266ed656002f9a5a2659512198627002f9a5a90899cf595127002f9b7a96899cf595127002f9a59cf595121342e700319be696899cf594fb7002f9be296899cf59512700000c4af9a5a2673cd46002f9899cf595123242e700322be696889cf595127
  | 7, 0, 12 => 0x2f9a5a26851cf5951270031cc4af9a5a2673d127002f9a5a2673d88595127002f9a5a2673d65448c77002f9a5a267cdcf595127002f9b129689a1673d657002f9a5a6f899cf594ac7002f9a5a2673d654e1127002f9a59cf595123244d7002f9a5a33899cf595127002f9b5e96899cf595127002f9a5a26761cf59512700000be696899cf5951c6002f9a5a44899cf595127002fabe696899cf59512700322be696899cf594d47
  | 7, 0, 13 => 0x2f9a5a8a899cf595127002f9a5a2673dc959512700000c1e96899cf594fb6002f9a5a2673d5b44889700000be6c4899cf594f06002f9a5a2673d654f9127002f9a5a5e899cf595127002f9a5a26835cf59512700000be6c4899cf5942e600000be6e0a59cf59512600000a5a2673d652b00e600000be696899cf595056002f9a5a26871cf44889700000be69673d464484d600000be696595121984d6002f9a5a2659546448667
  | 7, 0, 14 => 0x2f9a5a26841cf595127002f9a5a2673d65350cf7002e3a5a2673d654480e7002f9a5a2673d65545127002f9a5a2f899cf595127002f9a5a2673d97519127002f9a5a2673d46515127c7af9a5a2673d65448ac800000be696899cf594b3600000be6c4a59cf5944d6002f9b369697a2673d657002f9b1296899cf595467002f9a5a63899cf595127002f9a5a2673d654489a7002f9b1296899cf448897002cda5a2673d654480e7
  | 7, 0, 15 => 0xa5a2673d653500e6002f9a5a2673d9f594fb7002f9a5a26839cf595127002f9a5a84899a359512700319be69697a2673d657002f9a5a2673d653ecd0700000be696899cf594386002f9b6696899cf594ac700319a5a2673d654480e700312c1ef9a5a2673d127002f9a5a2673d652b00e7002f9a5a2673d89595127002f9b8e9697a2673d65700312be696899cf67d127002f9a5a6f899cf594d47002f9b0296899cf594fb7
  | 7, 1, 0 => 0x325be696899cf595127002f9a7e96899cf595127be696899cf6c565448ac8002f9899cf595120b82d700000be6b8a5a2673d656002f9a5a2673d654e9127002f9a5a5e94a2673d657002f9a5a7497a2673d657be69689a1673d65448898002f9a5a1c859cf5951270031fbe69697a2673d657002f9a5a26841654d5127be696899cf59535448ac800000c4a96899cf56d126002f9a5a6b899cf59512700307be696899cf594fb7
  | 7, 1, 1 => 0x2f9a5a26865cf595127002f9a5a26871cf594fb7002f9a5a2673d653500e7002f9a5a2673d65448727002febe696899cf44889700000be696899cf594ac600304be696899cf595127002f9899cf595122242e7002f9b6696899cf594f77002f9a59cf59512134467002f9a5a2673d46448fb7002f9a5a26595123ec66700312be69689a1c73d127002f9a5a2673d65448bc700000be696899cf678fb6002f9a5a2673d65579127
  | 7, 1, 2 => 0x323be6c4a5a2673d657002f9a5a8489a10595127002f9a5a2673d6556cfb7be696a122673d65448ac8002f9a59cf595122244d7be696899cf59546448898002f9b3696899cf59512700000be696899cf50d12600312be6c4a5a2673d12700309be696899cf595127002f9899cf595123942e700312be696899cf56d127002f9b662673db1595127002f9a5a2673d654ecac7002f9a5a267cd65448d47002f9b6696899cf594d47
  | 7, 1, 3 => 0xbe696899cf594f7600307a5a2673d654480e700319be696899cf595127002f9a5a2673da3519127002f9a5a2668d6544866700296899cf67d654480e700000be696899cf594c1600000be696889cf595126002f9a59cf595123944d7002f9a5a2686dcf595127002f9a5a2673d65585127002f9b8e96899cf595127002f9b1296899cf594fb700000be696899cf5952a6002f9a5a2673d6f595127002f9a5a2673d654489d7
  | 7, 1, 4 => 0x2f9a5a2673d654ecd47002f9a5a267b1cf595127002f9a5a2673d654484b7002f9a5a2673d46448c77002f9a5a267cdcf519127002f9a5a2673d65448317002f9a5a267cd65448667be696899cf59512350ac80031fbe696899cf59512700000be696899cf594d4600307be69697a2673d65700000be696899cf3ec896002f9b2e96899cf59512700322be696899cf448897002f9a5a2673d65448007002f9a5a5e899cf67d657
  | 7, 1, 5 => 0x29689a1c73d654480e7002f9a5a5e899cf519127002f9a5a5e89965448667002f9a5a67899cf5951270031cbe696899cf595127c1ef9a5a2673d65448078002f9b1296899cf68d657002f9a5a2673d65448c57002f9a5a2673d6544824700319a5a2673dc5595127002f9a5a2673dc5594ac700000be696899cf5950b6002f9b6296899cf595127002f9a5a52899cf595127002f9a5a2677dcf595127002f9a5a74899cf595127
  | 7, 1, 6 => 0x2f9a5a2673dbb595127002f9a5a2673d6544801700000be6969622673d656002f9a5a26841cf519127002f9a5a2684165448667002f9a5a6c899cf595127be696899cf595122b0668002f9a5a2f8996544866700296899cf5955b4480e700000be696899b1594d46002f9a5a5e89a1c73d657002f9a5a8a899cf519127002f9a5a8a8996544866700000be696899cf595086002f9b1296899f373d65700312be62673d654482e7
  | 7, 1, 7 => 0x2f9a5a2673d9f59512700000a5a2673d122240e6002f9b1296a2a2673d657002f9a5a2673d65448d0700319be696a1226595127002f9a5a2673d652b04d7002f9a5a2673d653ecc87002f9a5a2673dc5594d47002f9b129697a2673d65700296899cf595120380a7002f9b0296899cf595127002f9a5a6f899cf448897002c4a5a2673d654480e7002f9a5a5e899cf5955b700312be69673d654484d7002f9a5a53899cf595127
  | 7, 1, 8 => 0x322be696899cf594fb7002f9a5a2673d122248670031ebe62673d654482e7002f9bca9697a2673d657002f9a5a2673d65561127002f9a5a2673d65448287002f9a5a2673d653c0ac7002f9b129689a1073d657002f9b1296899cf59551700000be69697a2673c896002f9a59cf5951213448700000c4af9a5a2673cfb600000be696899cf6a965600322c4af9a5a2673d12700307be696899cf595127002f9a5a2673d652b02e7
  | 7, 1, 9 => 0xbe6968ce2673d6544889800000002f9a5a266ed655be69689a1673db1595128002f9a5a26801cf5951270031ebe69673d654484d700000be696899cf518ac600000be696899652b0666002f9a5a2673d65448a77be696899cf68d6544889800000be696899cf679126c06f9a5a2673d65448ac800319be69689965448d47002f9b8a96899cf59512700314c4af9a5a2673d127002f9a5a2673d65489127002f9a5a2673d65324ac7
  | 7, 1, 10 => 0x2f9a5a2673d653ecef700000be69673d65134416002f9a5a84899cf594ed7be69689a1673d65448ac8002f9b3696899cf519127002f9b369689965448667002f9a5a2673d6557d12700326be696899cf595127002f9a5a2673d653504d7002f9a5a26871cf595127002f9b6696899cf448897002f9899cf595354482e7002f9a5a2673d7c595127002f9b1e96899cf59512700000be62673d6f4482e6002f9a5a2673d122240e7
  | 7, 1, 11 => 0x2f9a5a267a1cf595127002f9b1296899cf595127002f9ad696899cf595127002fcbe696899cf595127002f9aca96899cf59512700312be6969be2673d127002f9a59cf595354484d7002f9b8e96899cf519127002f9b8e968996544866700000be696899654a8666002f9a5a2673d6556d127002f9a5a2673d653c0d47002f9899cf6c5654482e7002f9a5a267c9cf594fb7002f9a5a2673d65448447002f9a5a2673d653502e7
  | 7, 1, 12 => 0x2f9a5a2673dac59512700000be696899cf67cc96002f9b36c4a5a2673d657002f9a5a39899cf594ac700000be696899cf518d4600000c4a96899cf4480e600000be69689965350666002f9a6e9673d654484d7002f9a59cf6c5654484d7002f9a5a6f899cf594fb7002f9899cf595122b02e700319be696899cf51912700319be69689965448667002f9a5a2673d654480a7002f9b129689a1973d657002f9a5a2673d65350c97
  | 7, 1, 13 => 0x2f9a5a2673d654485b700000be696899cf594e26002f9abe96899cf59512700000be69692a2673d65600000a5a2673d653ec0e6002f9b8ec4a5a2673d657002f9a59cf595122b04d700322a5a2673d654480e7be696899cf59546448ac8002f9a5a2673d3b448897002f9a122673d654482e7002f9bca96899cf59512700000c4af9a5a5e899cf6be69689a1073d65448898002f9a5a2673d1222480700000be696899cf448896
  | 7, 1, 14 => 0x2febe696899cf59512700000be696899cf65d656002f9a5a2673d6544896700312be6d9a5a2673d127002f9a59d573d654484d7002f9899cf595123502e700312be696899cf4480e7002f9a5a2673d65448997002f9bcae3a5a2673d657002f9a5a2673d8e5953b7002f9899d473d654482e7002f9a5a8473d654484d7002f9b4296899cf59512700000be696899cf63965600319be6c4a5a2673d65700322be69697a2673d657
  | 7, 1, 15 => 0x2f9a5a6f97a2673d657002f9a5a2673d65394ac7002f9a5a2673d9f519127002f9a5a2667d65448667002f9a5a2673d65448c87002969be2673d654480e7002f9a5a2673dc5448897002f9a5a2673d652b0897002f9a59cf595123504d700296899cf59d654480e7002f9a5a5389a1c73d65700000c8a8a899cf59512600312be696899cf595057002f9b6696899cf594fb700000be696899cf448936002f9a5a2673d653ec0e7
  | 7, 2, 0 => 0xbe696899cf594fb600322be696899cf59512700322be68a899cf59512700000a5a5e899cf5940e6002f9a5a2673d652b0a07be696899cf595122b0a3800312be696899cf4ed127002f9899cf595121982e700000c4af9a5a2673d126002f9b1296899cf6ed657002f9a59cf5c9654484d7be696899dd73d65448ac800307be696899cf51912700307be696899654486670030ebe696899cf595127002fbbe696899cf595127
  | 7, 2, 1 => 0x312be69689a1f73d127002f9a9696899cf594ac700306be696899cf595127002f9a5a26871cf519127002f9a5a2687165448667002f9a5a2673d6544857700314be696899cf595127002f9a5a2673d6535089700307be6c4a5a2673d657002f9a5a2673d654e5127002f9a59cf595121984d7002f9b1296899cf67d657002f9a5a2673d90595127002f9a5a2673d654ecfb7002f9a5a2673d654c5127be696899cf595123ecac8
  | 7, 2, 2 => 0x2f9a5a5e899cf5940e7002f9a5a267c9cf595127002f9a5a2673d65448c67002f9a5a2673d5b519127002f9a5a265955b44866700000be696899cf448046002f9a5a2673d65448ef700000be696a3e2673d126002f9a5a2673d122242e7002d9a5a2673d654480e7002f9a5a2673d654488d7002f9a5a2673d65448e87002f9a5a2673d65394d47002f9a5a83899cf595127002f9a5a2673d122244d7002f9a5a267edcf595127
  | 7, 2, 3 => 0x2f9a5a6f899cf595127002f9a5a2673d65448cf700312be696899cf715127002f9b129689a1c73d657002f9a5a2673d6759512700000be6969122673d656002f9a5a2673d1232489700312be696899cf594ac7be696899cf68d65448ac8002f9b5e96a2a26595127002f9b1296899cf519127002f9b129689965448667002f9a5a2673d654482a7002f9b669697a2673d657002fcbe69689965448667002f9a5a2673d123c0897
  | 7, 2, 4 => 0x2f9b2e96a2a2673d127002f9a5a2673d3b4d5127002f9b8a26871cf59512700000a5a2673d654480e6c4af9b8e96899cf595128002f9a5a26595121985b7002f9a5a8189a1c595127002f9b12b5a5a2673d657be69689a1073d65448538002f9a5a2673d99595127002f9b1296899cf5955b700000be6e3859cf595126002f989a1673d654482e7002f9a5a2673dc5594fb700000be69689912224666be696899f373d65448ac8
  | 7, 2, 5 => 0x2f9b6696899cf55512700296899cf5951203808700000be6c4a5a2673c896be696a2a2673d65448ac8002f9a5a2673d65448867002f9a5a5e899cf5953b7002f9a5a2673d65448c47002f9a5a1673d654484d700297a5a2673d654480e7be69697a2673d65448ac8002f9b7696899cf595127002f9a5a2673d654486e700000be69697a2673d65600296899cf5953b4480e7002f9a7696899cf595127002f9a5a7f899cf595127
  | 7, 2, 6 => 0x2f9a5a2673d65448507002f9a5a2673d654480e700312be696899cf4482e700000be5cf595121342e6002f9a5a2673d65448077002f9899cf595464482e7002f9a5a6a899cf595127be69689a1073d65448ac800312be696899cf4484d700000be6969bdcf4ed12600000be696899cf65d4660031ebe696899cf594ac7002f9bcac4a5a2673d657be696899cf595122b09a800322be6e3899cf59512700312be696899cf594d47
  | 7, 2, 7 => 0x296899cf715654480e700000be696899cf555126002f9a5a26795cf68d6570030ebe696899cf519127002f9a5a2673d653ecf07002f9a5a2673d654d4ac700312be696899cf448c97002f9a59cf595464484d7002f9a5a2673d653ec2e7002f9899cf5951f4482e7002f9a5a2673da2595127002f9a5a2673d6544841700312be696899cf448f07002f9b42c4a5a2673d657002f9a5a2673d653ec4d7002f9b6696899cf595127
  | 7, 2, 8 => 0x2f9a5a2673d6544880700000be696899cf595126002f9b6696899b159512700000be696899cf518fb600000be696899cf44882600000be696899653ec66600322be696899cf51912700322be69689965448667002f9a5a2673d304488970031ebe696899cf594d47002f9a5a5e899cf715657002f9a5a2673db1594ac7002f9a5a2673d653ecc9700000c4af9a5a26448666002f9a5a2673db0595127c7b19be696899cf595128
  | 7, 2, 9 => 0x2f9a5a2673d65448267002f9a5a84899cf594ac7002f9a5a2673d654d4d47be6cda5a2673d65448ac8002f9a5a2673d65448087002f9a5a89899cf59512700000c4af9b1296899cf6002f9a5a93899cf595127002f9a5e96899cf595127002f9a5a2673d654490e7002f9a5a2673d65448527002f9b2696899cf595127002f9a5a2673d654ed127002f9a5a2673d464e512700000be696899f3594d460031ebe696899cf5950b7
  | 7, 2, 10 => 0xc66f9a5a2673d65448ac8002f9a5a5e899cf5944d7002f9a5a26881cf595127002f9a5a84899cf50d127002f9899cf595123ec2e7002f9a5a2687dcf59512700296899cf595121340e7002f9a5a2673db1594d47002f9a5a7b899cf595127002f9a5a2673d654d1127be6e3a5a2673d65448ac800312a5a2673d6556d127be696899cf595122b09d8002f9a5a2673d1239489700322be6c4a5a2673d65700000be696899cf5949d6
  | 7, 2, 11 => 0x2f98b62673d654482e700296899cf595123240e7002f9bd296899cf595127002f9a59cf595123ec4d700000be696899ec73d656002f9a5a5e899cf594f07002f9a5a8797a2673d657002f9a5a6f899cf519127002f9a5a6f89965448667002f9b6e96899cf595127002f9a5a2673d65350ac7be6e3a5a84899cf595128002f9a5a5e899cf5942e7002f9a5a2673d9e594fb700296899cf595123c00e700296899cf595120b80e7
  | 7, 2, 12 => 0xbe69697a2673d46600000be69697a26594666002f9a5a2673d6550d127002f9a769689965448667002f9a5a5e91a2673d657002f9b1296899cf54512700000a5a2673d464480e600000a5a26595121980e6002f9a5a84899cf594d470031ea5a26871cf595127002f9a5a6e899cf595127002f9a5a5e899cf594c97002f9a5a2673dc559512700000be696899cf59424600000be696a11a359512600000be69694a2673d656
  | 7, 2, 13 => 0xbe696899cf6ed656002f9a59cf68d654484d700320c4af9a5a2673d127002f9a5a2673d65575127002f9a5a2673d652b066700312be696899cf448897002f9a5a26795cf595127002f9899f373d654482e7002f9a5a2673d65350c17002f9a5a267d1cf595127002f9b12969be2673d657002fabe62673d654482e7002f9a5a2673d65448347002f9b5696899cf595127002f9a5a65899cf595127002f9899cf68d654482e7
  | 7, 2, 14 => 0x2f9a5a2673d654484d7002f997a2673d654482e700000be696899cf594d06002f9a59f373d654484d7002f9b6696899cf519127002f9b669689965448667002f9a5a2673d464480e7002f9a5a26595121980e700312be696899cf448e57002f9a5a2673d653ec897002f9a5a26715b159512700000be6c0a5a2673d656002f9b8e96899cf56112700000b1296899cf5940e6002f9a5a6a899cf51912700000be69694e2673d656
  | 7, 2, 15 => 0x2f9a5a2673d65350667002f9b66c4a5a2673d657002f9a5a2673d65448c97002f9b1296899cf5940e7002f9a5a5e73d654484d7002f989a1073d654482e7002f9a5a2673d65448f07002f9a5a87899cf595127c1ef9a5a2673d65448ac8002f9a5a2673d654481b7002f9a5a2673d654482e7002f9a2a2673d654482e7002f9a5a2673d654a8667be696899cf67d65448ac8002f9a5a2673d653ece57002f9a5a2673d75595127
  | 7, 3, 0 => 0xbe696899cf5f165448ac8be6969be2673d65448898002f9a5a2673d464ed127002f9a5a265953b448667002f9a5a1073d654484d700000be696899cf519126002f9a5a2673d65448ed700000be69689965448666002f9a5a46899cf595127be696899cf595122b0a7800000be696899cf594a76002f9a5a267edcf68d1270031ebe696899cf44889700301be696899cf594ac700000c66f9a5a26594d46002f9a5a8a73d654484d7
  | 7, 3, 1 => 0x2f9a5a267b9cf59512700000be62673d652b02e6002f9a5a2673db1448897be6c4a5a2673d65448ac8002f9a5a5e899cf594897002f9a5a2673d650b824700312be696899cf594fb700000be6c4a5a2673d65600000be6b5a5a2673d656be696899cf5955b448ac800296899cf595122240e7002f9a5a2673dc5594d07002f9a5a2673d3544889700316be696899cf595127002f9a5a26859cf594ac7be69689a1c73d65448ac8
  | 7, 3, 2 => 0xbe6afa5a2673d65600000be69673d652b04d6002f9a5a2673d65518ac700000be6e2899cf595126002f9b362673d654482e700000be6f2a5a2673d65600000be696a0626595126002f9a5a2673d122b0897002f9a5a2673d9e595127002f9a5a39899cf595127002f9a5a6c89a1c73d127002f9a5a5e899cf594e5700312be696899cf449057002f9a5a2673da059512700296899cf595123940e7002f9b1296899cf5953b7
  | 7, 3, 3 => 0x31ec4af9a5a2673d127002f9a5a2673d65448127002f9a5a84899cf448897002f9a5a2673d65448027002f9a5a2673d65448f37002f9b8e2673d654482e700312be696899cf448047002f9a5a26859cf594d47002f9899cf5bd654482e700312be696a3e2673d127002f9a5a2673d65448e370031dbe696899cf59512700322be696899cb595127002f9a5a2673dc5519127002f9a5a2671565448667002f9a5a26819cf595127
  | 7, 3, 4 => 0x2f9b3296899cf595127002f9a5a2673d654482d7002f9b1296899cf71565700296899cf595120380c7002f9a5a2673d654c1127002f9a5a2673d65448467002f9b8e9673d654484d700000be62673d653502e6002f9a5a2673d653ecb37002f9a5a6f89a1073d1270031ebe696899cf594fb700000be6cd899cf519126002f9b6ec4a5a2673d65700319be62673d654482e7002f9b369673d654484d7002f9b2a96899cf595127
  | 7, 3, 5 => 0x312be69697a2673d657002f9a59cf595121344b700296899cf5951c4480e700320be696899cf595127be696899cf59512224808002f9a5a2673d6544889700000be69673d653504d6002f9a5a2673d9f594c97002f9a5a2673d65518d4700312a5a2673d654480e7002f9a5a2673d122247e7002f9a5a2673d1222482700312be696899cf4d5127002f9a5a2673d12350897002f9899cf595120b824700319be69673d654484d7
  | 7, 3, 6 => 0x2f9a5a26595123c0667002f9a5a26775cf594ac7002f9a5a2673db1594fb7002f9a5a2673d464482e700303be696899cf595127002f9a5a26595121982e7002f9a5a2673d65448e57002f9b8296899cf595127002f9a5a2673d65350ce7be696899cf5953b448898002f9a5a265d565448667002f9a5a2673d464484d7002f9a5a26595121984d700312be696899cf6c5127002f9a5a2673d654d4fb700322be696899cf585127
  | 7, 3, 7 => 0x322be696899cf5950e7002f9b1296899cf5944d7002f9a5a2673d12224667002f9a5a2673d653ecac7c8af9a5a2673d65448ac800296899cf595120380d7002f9a5a5e73d65448e5700312be696899cf721127002f9a5a2673d65448a07002f9a5a2673d46448c97002f9a5a2659512324667002f9a5a2673d652b0a37002f9a5a26781cf595127002f9a5a26879cf59512700312be696899cf448ac7002f9a5a2673d46448f07
  | 7, 3, 8 => 0x2f9899cf595120b8287002f9a5a2673d9c5951270031ebe69697a2673d65700000be69689a0d73d126002f9a9696899cf595127002f9a5a84899cf594fb700307be62673d654482e7002f9b1296899cf594f07002f9899cf67d654482e70031ea5a2673d654480e7002f9a5a2673d65448937002f9b1296899cf5941b7002f9b1296899cf5942e700000be6968994644866600312be696a122673d127002f9b8296a29cf595127
  | 7, 3, 9 => 0x31abe696899cf595127002f9a5a2673d653ecd4700312be696899cf595127002f9b1296899bb59512700296899cf595354480e700000be696899cf545126002f9a5a2673da3594ac700000be6c4a5a2673d46600307be69673d654484d700000be6c4a5a26594666002f9a5a5e899cf59438700312be696899cf448d47002f9a5a267c5cf595127002f9a59cf67d654484d7002f9a5a2673d654480c7002f9b1296899cf594c97
  | 7, 3, 10 => 0x2f9ae296a2a2673d657002f9899cf5955b4482e7002f9a5a2673d6544905700000be69689a104d512600324c4af9a5a2673d127002f9a5a5e899cf6c5657002f9a5a2673d122247b7002f9a5a2673d6544861700296899cf6c5654480e7002f9a59cf595224484d7002f989a1c73d654482e7002f9a5a267cdcf594ac7be6969be2673d65448ac8002f9a5a2673d65448177002f9a5a2673d65471127002f9a5a5e899cf595357
  | 7, 3, 11 => 0x2f9a5a8f899cf595127002f9a5a8a899cf594ac700307a5a2673d65448fb7002f9a59cf59512134447002f9a5a4a89a1673d657002f9b122673d65448f07002f9a5a26835cf715127002f9a5a2673d654480d700312be696899cf448667002f9a5a5e899cf594ac7002f9b122673d654482e700000be696899cb595126002f9a5a26859cf448897002f9a5a1c73d654484d700296899cf595122b00e7002f9a5a2673d65448487
  | 7, 3, 12 => 0x2f9a5a8497a2673d657002f9a5a2673d65448b37002f9b129673d654484d7002f9a5a2673d925951270031ebe696899cf59512700000be62673d122242e6002f9a5a58899cf594fb7002f9a5a44899cf594d47002f9a5a26889cf595127002f9a5a2673d653ec66700296a122673d654480e7002f9a5a2673d652b09a7002f9a59cf5955b4484d7002f9a5a2673d65448b87002f9a5a2673da3594d47002f9a5a2673d65448047
  | 7, 3, 13 => 0x2f9a5a2673d654d512700000be696899cf5bd126002f9a5a2673d6544853700296899cf595123500e700000be69673d122244d6002f9a5a2673d46448897002f9a5a265951222466700000be696899cf59441600296899d173d654480e7002f9a5a2673d65448387be6d9a5a2673d65448ac8be696899cf595122b00e800000be6d7a5a26595126002f9a5a2673d88594d47002f9a5a267cdcf594d47002f9a5a26841cf594ac7
  | 7, 3, 14 => 0x2f9a5a2673d654c9127002f9a5a26841cf594d47002f9b1296899cf594897002f9a5a2673d9e448fb700000be6cba5a2673d126002f9a5a26831cf595127002f9a6e96899cf595127002f9ae296899cf595127002f9a5a2673db1595127002f9a5a8a899cf594d47002f9a5a2673dc0595127002f9a5a2682dcf595127002f9a5a2673d46448e57002f9a5a2659512394667002f9a5a5e899cf594d4700000be696899cf585126
  | 7, 3, 15 => 0xc4af9899cf4482e6002f9a5a84899cf595127002f9a5a5e899cf594667002f9b3696899cf594ac7002f9a5a26859cf594fb700296899cf595121980e7002f9a5a2673dc8595127be696899cf5953b448ac8002f9a5a2673d4644893700000be696899cf5950e6002f9b1296899cf594e57002f9a5a8473da3595127002f9a5a2673d65448ac7002f9a5a6f73d654ed127002f9a5a2673d9759546700312be69689a1673d127
  | 7, 4, 0 => 0xc4af9a59cf4484d600312be696899cf51912700312be69689965448667002f9a5a2673d65448c1700000be6969b22673d12600319be696899cf594ac7002f9a5a267b1cf6c5657002f9a5a2673d6555512700000be62673d653ec2e6002fbbe69673d654484d700322be62673d654482e7002f9a5a26755cf595127002f9a5a2673d654a9127002f9b8e96899cf594ac7002f9b4a96899cf595127002f9a5a2673d652b09d7
  | 7, 4, 1 => 0x2f9a5a2673d654487e700000be69673d653ec4d6002f9a5a2673d65518fb7002f9a5a2673d65448827002f9a5a265951219861700322be69673d654484d700319be6d9a5a26595127002f9a5a5e899cf6a9657002f9a5a2673d65448d4700321be696899cf595127002f9a5a2673d123ec89700304be696899cf594d4700000a5a2673d120380a6002f9a5a26745cf595127002f9a5a26751cf595127002f9a5a2673d65448f77
  | 7, 4, 2 => 0x2f9a5a3d899cf595127002f9b8e96899cf594d47002f9a5a2673d65134417002f9a5a267c1cf59512700000be696899cf561126002f9899cf595120b82a700312be6c4a5a2673d657002f9a5a2673d7259512700000be6c4a5a2673d516002f9b3696899cf594d470031ebe6e3a59cf59512700000be6d9899b1595126be696899cf595123c0b88be696899cf71565448ac8002f9a5a2673d654490b7002f9a5a84899b1595127
  | 7, 4, 3 => 0x31ebe696899cf5191270031ebe69689965448667002f9a5a5e89a1673d657002f9a5a2673d6f4482e7002f9a5a75899cf595127002f9a5a266c565448d47002f9a5a2673da344889700000be696899e573d656002f99be2673d654482e7002f9a5a2679dcf59512700319be696899cf594d470029689a1673d654480e7002f9a5a2673d120380a7002f9a5a2673d65449087002f9a5a2673d654485e700324be696899cf595127
  | 7, 4, 4 => 0x319be696899cf595087002f9a5a2659535448667be696899cf67d65448728002f9a5a2673d9f594ac700000c6696899c5595126be696899cf595122b04d800000be65e899cf5942e6002f9a5a2673d65350c57002f9a5a6f73d654484d700000899cf595120b80e6002f9a5a267cdcf448897002f9a5a2673d65448157002f9a5a33899cf448897002f9a5a26761cf448897002f9a5a58899cf595127002f9a5a2673d65448667
  | 7, 4, 5 => 0xbe696899cf5941b6002f9a5a2673d464d5127
  | 8, 0, 0 => 0xbe696899cf67d65449c00be696899cf594d46c66f9a5a2673d65449ef9b8e96899cf595127be6cda5a2673d65449c00be696899cf594ac6be69689a1073d65449ef9a5a8a899cf595127be69697a2673d65449ef9a5a267cdcf595127be696899cf68d65449ef9a5a2673d65448fb7002f9a59cf59512135af9a5a2673d65519127002f9899cf595120b9af9a5a26859cf595127
  | 8, 0, 1 => 0xbe696899cf71565449ef9a5a2673d654ed127002f9a5a2673d65449af9b6696899cf595127be696899cf59512039c00be69697a2673d65600296899cf59512039af9a5a6f899cf595127002f9a5a2673d653edb22be696899cf59512700312be696899cf449800be696899cf448896be6c4a5a2673d65449ef9a5a2673d6556d127be69689a1c73d65449f07be696899cf595127
  | 8, 0, 2 => 0xbe696899cf59512351ef9a5a84899cf595127be696899cf595122b1ef9a5a2673db1595127be696899cf59535449f1ebe696899cf595127c4af9a5a2673d65449ef9a5a2673d65448e57be696899cf59512225c00be6c4a5a2673d656002f9a5a2673d46449800be69689965448666be696899cf59512325ef9a5a2673d65448f07be696899cf595120b9ef9a5a2673d654484d7
  | 8, 0, 3 => 0x2f9a5a2673d65448667
  | 9, 0, 0 => 0xbe696899cf595126
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c71d33348000071c7400000000fff03ffffc0003ffc0c3c310000fff03000000003f03fc03f0000003fff0003c000000003ffff
  | 0, 1 => 0xfc6300000000080003fffffffff0000fffff000000003f0003fff0000003f00ff03c0000003f3c3ce0000000fc0000000038e38b332d
  | 0, 2 => 0x1c1f000000f0c40ffff03fc03f003ff0000000fc3fffc0fffc000fffff00000ffffffffc00000000f039c0000000037f18ffffffffff
  | 0, 3 => 0xfc63fffffffffff18c71c74ccd2fc63fff033f3cff18c00003fffffc63000003334bf18c000000000fc000000033008707fffc0c3c31
  | 0, 4 => 0xe3e0000fcf0f3b8f8000003c3ce039ce38e2cccb40e7000003332d039c0000000000000000003300dffff00000ffffffffc00000cff2
  | 0, 5 => 0xfffffff03ffffffffc00003ffffffff00000000000e7000003fffd0000fc000fffc0000000003fff0fc0003f00ff03ff00000003fc0f
  | 0, 6 => 0xfc630000000003f00001c0000021c1ffff030f0c4707c0fc0c000103fffc0ff00fc00ffc003fc0000ffffffffffffffffffffffc0000
  | 0, 7 => 0x380000037fffc0fffc000fffff007ff0000bf18c01c74ccd2fc63fffffffffff18c71c74ccd2fc6303fff0003ff18c01c740002
  | 0, 8 => 0xfc0003f00ff03ff0000fc00000fe3e0000fcf0f3b8f80003f0000e039c038e2cccb40e738e38b332d039c038e2000340e70000000000
  | 0, 9 => 0xfffffc000fffc3fffc0ffffffffffff03fff0003ffffc0fffc0000ffff00000000000e700fffc000d0000fffff0000000000fffc0000
  | 0, 10 => 0x631c01d00340707fffc0c003103fffc0ff000c0007fffc0c3c31001ffc003000c3fffc0ffffffff000003ffffffc3fffffffffffff
  | 0, 11 => 0x3e0000fcf0f380f80003f003c0039ce38e200cb40e738038b332d039ce00e200c83f18c71c7400d2fc631c01d33348018c71c74ccd2
  | 0, 12 => 0x3fffc0ffffffc0ffff03fc03f003fffc0ff000000ffc000000000039cfc0ff00c800003f03fc00000000fc00000fc38f80003f003ce
  | 0, 13 => 0xfffffc7ff00fcbfffff03fffffffc00fc0ffff03ffffff03fffffffffffc0ff33fcbfffff03fc03f203fffffffffffc0ffc0fc03fc0f
  | 0, 14 => 0xfc63fff03ffffff18c71c04ccd21c1f1c7010f0c4700c71c74ccd21c03fff030f0c4700c71c040c10fffffffff00ffff003ffc0003ff
  | 0, 15 => 0xfc0003f000f03c70000fc003c01039ce38e20c0b40e738e00b332d001ce38020c084718c71c740cd01c1ffc703030c3f18c71c740c12
  | 1, 0 => 0x1c1ffc0000f0c0707c0000000000000fff030f0c07003ffc0c3c01001cfff030c0840003ffc0c00001c00fff000f0c40003f00003c30
  | 1, 1 => 0x1ffffff030ffc7ffffffc0c3c3f1c1ffffffffffc707c003f3c3ce1c1ffff1f3f3cc707fffc0fffff1c1ffff030f0c4707fffc0c0000
  | 1, 2 => 0x1c7ffff1f0f3c7ffffffffc3c3fe3e0fc0fc0f0f87fffffffc3c31fffffff03fffff8f83ffc0fc3ce039cfff03cccb7f1ffffc0cfcf3
  | 1, 3 => 0xfc600071c3330bf0000fc03fc0ffc00007003300bf000000000000e060000fcf0f3b818000070c0c21ffffffff0ffc47f800fff03fc1
  | 1, 4 => 0xfc630000000000000071c74ccd0fc001c71d3300b818071c74c0c200001c71d00003f00071c00ccd2e0601c01c33348000070000ccd0
  | 1, 5 => 0xfc63fc7ff33fcbf18c7fffcccdffc631c71dffffff18c71c74ccd2fc631c71d00003f18c70000ccd0fc63007003300bf18c00070c0c2
  | 1, 6 => 0x39c1c71dcccb7f1fc71c74fcf3ffff1c71d33fcbfffc71c74ccdffc63fffffffffff18c003f3c3cefc63e38e2cccb7f18fffc7cfcf3
  | 1, 7 => 0xffff0000000003fe7381f88cf22fc7ffc71f333cbfffc7fffcccdf039c1f8e233377f1fc7fc7cccd3ffff1c7ff3334bfffc71c77ffff
  | 1, 8 => 0xe0000000000000030300000000000c0033f1ffffc7cfcf3e07ce381e3c38fffffffffffffffffffc7ff33fcbfffff03fc03f0
  | 1, 9 => 0x38000000000000000330001f831c7e1c3c700e700e38b030d039c000e0cccb40e00003f3c3ce0380000e0c0c300e00000000000
  | 1, 10 => 0x3f00ff03c00000fc03300d0000e38e2cccb400000e003300d000003800000000000000033000000000000c00300000000000000
  | 1, 11 => 0x380000000000000000e383300d000003800ccc34018c7e07730dd001ce3802cc0b40e700e38b300d039c03800cccb40003fffffffff
  | 1, 12 => 0xfc63e071dccc880e7380003332d0000e0000ccc8000000000000000000e0000000000e000e383330d038003800cc0340e0000383030c
  | 1, 13 => 0xe038e383332d0000e3800cccb40003800033320000003800cc03400000000000000000e3800cc0340e0380383332c
  | 1, 14 => 0xe38e2cc03400038e3880000000003800cc03400000000000000380e38e2c0c33f18f8e388ccd2039ce38e20003400038e3880000
  | 1, 15 => 0x39ce38020c0840e73803880320039c038e2000340e7000003332d039c000000000000038e38b332d0000e38e2ccc800e038e38b330d
  | 2, 0 => 0x39c03800000000e70000033000039c000e0c0c300e70003800000039c00000c0c000e7000003000c039c1c71d333480e73ffc0c3c31
  | 2, 1 => 0x39ce38e2c0c300e738e3880000039ce3800cccb40e7380383332c039ce0000ccc800e73800000000039c038e0ccc340e700e003300d
  | 2, 2 => 0x39c000fcf0f380e73fff8f3f3d039cff8ffccff40e738ffff332f039ce38e2ffffc0e738e38b332d039ce38e2ccc800e738e38b300d
  | 2, 3 => 0xffffe38e2ffffc0e738e38bfffd03ffe38e2ccff40e73fffffffff039cfffffcccb40e73fe38bfffd039ce3fe2ffcbc0e738e3fbf3ef
  | 2, 4 => 0x3ff00000000000e73fe3ff332d039cff8e2ccff40ff38e3fb33ed039fff8e3cccf7ffff8ffff332f039ce3fffcccb40fff8e3ff332d
  | 2, 5 => 0x1f9ffff030f0c40e73fff8f332d039cfff03000000e73fe38b3f3d03fffffffffffc0ffffe3ff33fd03ffe38e2cccb40ffff03fc03f0
  | 2, 6 => 0xe01ffc003f00fb8000003f3c3cee00000000f003b8000000000000000000000c00300000000000000000000000f00007e7ffff8f3f3d
  | 2, 7 => 0xe0000383c3cc1c1f03f03f0f040000003f3c3ce000000000f0f000000000000000000000000000038e0000383c30e
  | 2, 8 => 0xfcf0f380000003f00000000000000000038e0000383c3cee00000000f0f38000000003c3cc000000000f0f03800000003c00e
  | 2, 9 => 0xfcc0c000000003f3000c0000000fc00003f18c003f0ccd2e060000fc30308707c003f03c3103e0000fc00f038f80003f0000e
  | 2, 10 => 0xfc000038e00003f3c30ee000000fcf003b8000003f000000000000fcf00000e70003f3332d0380000fcc0c300e00003f00000
  | 2, 11 => 0xe3e000000f0f038f8000003c00ee3e0000e0c0c338f83ffc0c3c31e3e000000000038000003f3c3ce0380000fcf0f300000003f3c3c0
  | 2, 12 => 0xe3e0ffffffffff8f80003f3ffffe3e0000fcf0f3b8f80003f3c3c0e3e0000fcf003b8f80003f3030ce3e0000fc000038f8000003c3ce
  | 2, 13 => 0xffff000fcffffffffc003f3c3cee3e0000fcffffbff80003f3ffcfe3fc000fcfcfbfff8c003f3cfdee3ff000fcf0ffbfffc003f3c3cf
  | 2, 14 => 0xfc631c71df3f4bf18c71c77ccdee3fffc0fff0ffb8ffc003f3c3ce03fffc0fff0fc3fffc0ffffc3cfffff000fcf0f3b8ffc003ffc3ce
  | 2, 15 => 0xe00003800fc03c00000e003300d000003800fc037ff8c71ff7cfdeffe3000fcf0f3bff8c71c74ccd2fc631c7fd3334bf18c003f00000
  | 3, 0 => 0xe3e0000fcf0f3800000e3f3300d0000000fc000038f80003f3f3ce000003800fcf378e738e38bf32f039ce38e2cccb40e738e38bf32d
  | 3, 1 => 0xe3e0000fcf0f380e738e38bf3ed039c00000f0f000e738e38b332d039c00000000000e738e38b332d0000e0000fcf838f800e3f3f3cf
  | 3, 2 => 0x39ce38fecccb40e70003f3030c039c000fc000000e738e38b332d039c000000000000038e3f800000000000fc000038f83803f3f3ee
  | 3, 3 => 0xe3fce38fefcfbf8ff0003f3c3cee3fce38e2cccb78ff0000000000039ce38fefcfb40e70003f3c3c0e3e0e38fef0f3b8f80003f3c3ce
  | 3, 4 => 0xe003300dfc0000700ff0080ffc003fffc00000000000ff0000000000000000000000000cc0000000000000000
  | 3, 5 => 0xe00003800ff03c00000e003fc0d000003800cc037800000003fc0e000003f00ff03c00000e003fc0d000000000ff00000000e003300d
  | 3, 6 => 0x3800cc0340000000000000fc0003f00330080ffc0fc0003f0fc0003f000003c00000fc00000d000003f00000000000000000000
  | 3, 7 => 0xe00003f00fc03c00000fc03f00de00003f00f003800000fc03fc0f000003f00cc03400000fc033000000003f00c003000000fc000000
  | 3, 8 => 0xfc0003800cc037f003f03fc03f0fc00000000000000000fc03fc0d000003f00ff00000000fc03300d000003f000000000000fc03fc00
  | 3, 9 => 0xfc0003f00ff03ff0000fc03fc00fc0003f00f003bf0000fc03300dfc0003f0000003f00000003fc0efc0000000ff003f00000003c00e
  | 3, 10 => 0xfc1ffff030f0c4707fffc0ffc31ffff03fffff03ffffc0fc03fffffc0003f00ffffff18c0fc03fcdffc00fffffffffff0000fc03ffff
  | 3, 11 => 0xff8003fe0ffc3ff0000fc03ff0ffc631ff1dff37ff18c0fc03fc0ffc631c71d3334bf18c7fc74ccd2fc631c71dff34bf07fffc0ffc3f
  | 3, 12 => 0xfc00e3f00ffcbff0000fc03fc0f039ce38e2ffcb40e7000003fc00039ce38e2cccb40e70000000000039ce38e2cccb4000380003ff20
  | 3, 13 => 0x39ce3fe2ffcb7f0038ff8bfc0ffc0003f00ff03c0e738ff8b332d039c03f00000000e738e38b332d039c000000000000038ff880000
  | 3, 14 => 0xe3e0000fcf0f380000003f000000380038e0fff34000000003ffc0ff9ce3fe2ffcbffe700fc03fc0fff9ce38e2cccb7fe70000000000
  | 3, 15 => 0xfc0003f00ff03ff0000fc03fc0f000003f00fcf3400000fc03330de3e0000fcfff3b8f80003f3c3ce0000000fcff0038f80003f3f3ce
  | 4, 0 => 0xe3e0000fcf0f3b8f800fff3c3cee3e0000fcf0f380e000fff3330d0380000fcc0c3000000fff000000000000fc00003f0000fc03ffcf
  | 4, 1 => 0xffe0000fcfff3bff800fc03fc0fffe0000fcf0f3bff80000000000fc0003ffcff03ff0000fc03fc0ffc00000fc000038f800fff3f3cf
  | 4, 2 => 0xfffffc0000003c0003f0000000000000000000003fff38fffbffeffffc000fcf0f380e738fffb332d039ce38e2fffb7ff800fff3ffcf
  | 4, 3 => 0xf0f000003800033320000003fff0003c00000000000000000fc000ff0000003f0003c3c00000fc000ccc800003f00033000
  | 4, 4 => 0xfc000ffffc0003f0003fff00000fc000ff0000003f0003c3c00000fc000ccc800003f00000000000000000fff00000000003fc00
  | 4, 5 => 0x3fffc0fffffc00ffff03fc03f0fffffc000ffffffffc00003ffff039cfc000ffff40003f0003fffdfc63fc000fffc80003fffffffff
  | 4, 6 => 0xfc631c71d3334bf18c000000000fc63fc71d3334bf003f1c03fff21c1ffff03fffc4707ff0003fff01c1ffff030f0c4707fffc0c3c31
  | 4, 7 => 0x3fe003300d0380fc0e0ffff00003f0003fffcfffffc7fffffcbf18fffffffffffc63fc71dfffcbf18ff0003fff0
  | 4, 8 => 0x39c00000000000003fe38800000380ff8e0ffff40003fe003fffd0000ff800000000003f0003fffc0000fc000fffc000000e003300d
  | 4, 9 => 0xff8e2fffc00003f0003fff0039cff8e2ffcb40003fe38bfc0d039cff8e2fcfb40e73fe38b332d039cfc000000000e738e38b332d
  | 4, 10 => 0x39ce38e2ffcb40e700e003fc0d039ce38e2fcfb40e7000383c3cc039ce38e2cccb40e700000000000000ff8e2ffff40003f0003fff0
  | 4, 11 => 0x39cfffffffffc0e73fe38bfffd039cff8e2fffc00e73fe38b332d039cff8e2000000e73fe003fffd039cfc0e0ffff00e73f0003fff0
  | 4, 12 => 0xe3e0fc0fcf0f3b8f80003f3c3ce0000fc0fc000000000003f00000e000fc000ffff80003f0003fffc0000fc000fffc00ffffe3fffffd
  | 4, 13 => 0xe3e0fc0fcffffb8f83f0003fff0e3e0000fcfff3b8f80003f3c3cee3e000000000000003f03f3fff00000fc000fffc00000003f00000
  | 4, 14 => 0xfff00cccb400000fc03300d0000fff00000038ff3fe3fbffffe3fc000fcf0f380e73fe3fbfffd039c000fc000000e73fe3fb332d
  | 4, 15 => 0xfc0000000000000003ffc03fffd0000fc000fffc000000fc03300d0000fff00fffc00003f0003fff0fc00fff00ff03ff0000fc03fc0f
  | 5, 0 => 0xff9cfffe2ffffc0e73fff8bfffd039cfffe2cccb7f003ffc03fffffc00fc000fffc3f0000fc03ffcffc0003f00ff03ff00000003c3ce
  | 5, 1 => 0xfc0000000038e388000000001c71d000000003ffc0c0000000000000ffffc0000000000000ffe0ffffcfffffff80003f3c3ce
  | 5, 2 => 0xfffffffffc0003ffffc00000000fff00000000003f03f000000000fc0000000000000fff000000000000fc0000000000fc000000
  | 5, 3 => 0x1c1ffffff0f0c4707fffc0c3c3103fffffff00fc00ffff03fc03f0fffffffff0003ffffc0fffc000f039cfffff00037f18fffffc0002
  | 5, 4 => 0xfffffffff33fcbf18fffffffffffc63fffff3334bf18fffffc0000fc63000fc3030bf18c71c74ccd2fc630000000003f003ffffccc02
  | 5, 5 => 0xfffffcc0340003ffffc00000000fc000cc00000000fc03300d0000000fcc003000000e003300d000000000000000e03fffff030c
  | 5, 6 => 0x39c1c71d000000e73ffc0c3021039c00000000000003fffff332d0000fffff000000003fffff33200000fffff000000e03fffff330d
  | 5, 7 => 0x39cff8e2cccb40e73f00033320039ce3fe2cccb40e700fc03300d039ce38fecccb40e70003f3030c039c000fc000000e738e38b332d
  | 5, 8 => 0xe000ffffff00380ffffffff33fd039cfffffffffc0e73fffff332d039cfffffccc800e73fffff300d039cfffffc0c300e73ffffc0000
  | 5, 9 => 0xe3fc000fcf0f380e73ffffff3ede3e0ffffff0f3b8f83ffffc0000e3e0000fcf0f3b8f800000000000000ffffff0f000003ffffc0000
  | 5, 10 => 0xfc0003f00ff03ff000003f3c00efc0000000000000003ffffffc0d0000fffff000000003ffffffc000000fffff000038ff3ffffff3ef
  | 5, 11 => 0xfcf0f000000000000000ffe0ffffffff3fff80003f3c3ceff9cfffffffcbc0e73fffffff2dfc00fffffff03ff003ffffc0000
  | 5, 12 => 0xff800ffff40003f0003fff000000000000003f18fffffffff20000ffffffffc00003ffffc00000000fc0fcfffc00003f0003fff0
  | 5, 13 => 0x39cfffff000000e73fe38bfffd039cfc000fffc00e70003f3c3cc039ce38e2cccb40e700000000000000fffffffff40003ffffc0000
  | 5, 14 => 0xfc0003f00ff03ff000000000000e3fc000fcf0f3b8f83ffffffffee3e0000fcf0f380e73ffffffffd039cffffffffc00e73fffff332d
  | 5, 15 => 0xfffffff03fffffffffffc0c3c31fffffff0300003fffff03fc03f0ffff03fff0003ffffc00003ffffffff0000000003f003fffffffff
  | 6, 0 => 0xffffe38e2cccb7ffff8e3880000ffffe0000ccc83fffc0e003300dffff000e0c0c33fffc71c77ffffffff1c71d3334bfffc71c740000
  | 6, 1 => 0xffff000fcc0c33fffc003f00000ffff00000f0f3bfffc000000000ffff00000f0f03fffc000000000ffff00000f003bfffc000000000
  | 6, 2 => 0xffff03f0000003fffc00003fc00ffff0000000003ffff8e3fbf3efffff000fcffffffffc003f3c3ceffff000fcf0f03fffc003f3c00e
  | 6, 3 => 0xffffff8e2ffff7fffff0003fff0fffffc00000003fffc0fff3ffcfffff000fcfff3bffff8ff8bff2fffff03f00ff03ffffc0fc03300d
  | 6, 4 => 0x3ffffffffffff0fffffffffff03ffffffffffc3cefffffffffcccb7ffffffffc0000fffffff00ffffffffff03f3fffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc30c11108000030c304442000049200050000001248001400000049200050000000901200140000000924000180000000000000
  | 0, 1 => 0x1b6db1554600006db6c555180001b49215540000049b24550180000925b1414600002496c505180001861811104
  | 0, 2 => 0xc0d000000a0c404a49012003f001290000000ac0921002490000f248400000000249210000000009248400000000240001b6db15546
  | 0, 3 => 0x48216db6c77759208430c30ccd2482149200272412084000008890482100000222412084000008890480000000220003035248003c31
  | 0, 4 => 0x61a02496cf0f398680000028288258c61860cccb49630000022229258c00000888a4921000002200949290000022ac124a4000008ab0
  | 0, 5 => 0x6dad49200afae5b6b400002aab96dad00000aaae5b6b400002aab949296d248fffc124a400002aab06c8449b24ff03db21000002a809
  | 0, 6 => 0x90420041100002400001410000214164b6030500450580900c00010252240db0050009480024c00006dad6db6cffffdb6b5b6db3ffff
  | 0, 7 => 0x248402820000364948036dc00069252005970000b618c01454889290426df7d5551a410831c744442904200d350001a4108014540002
  | 0, 8 => 0xb4844bf245503ed2100b490000fa2c0249fc5053a8b00026d0000e279c028a2888b49a518e389110d2694028a2000349a50082080009
  | 0, 9 => 0xb6d66f6db55526db580b6dc000fb6d602db70003edb580b6dc000fb6d60249300026db580b6dc000f92526ffff5551a49480b6dc0006
  | 0, 10 => 0x631401900340507e4900c0031025b90093000c0006f6480c1430001b90003000c3fffc0b6deaabfdb7b02db7aaadadb59bfffd554f
  | 0, 11 => 0x360249fc50f180d809036003c0279ca28e200cb49e728030a23290318a00c200c82418c5147400d248631401922340018c70c7444d2
  | 0, 12 => 0x37bb40db00fc00deed036c03f0037bb40db00fc00dee4024c02b0035ab40db00d80094ad036c01400129b404800fc28f80927f003ce
  | 0, 13 => 0x937bb45df00fc9bffed036eabf96ed6b40dbaa5252deed036c8bf04b7bb40db22fc00deed036c03f0037bfdbff55fd80def66edd56b6
  | 0, 14 => 0x58235960127241608c618048c901c0f186010b0c4600c71c344c5218035960107040600c618040c10b7ffb6dff00ffed6b6db5b003ff
  | 0, 15 => 0xbc844bf240f03c70112d8003c01269cc38a20c0b496730c00a3229041cc30020c084618c718640cd0181b98603030c2610c61c540c12
  | 1, 0 => 0x1c1fdb6030f0c4707e4900c2831181bdb6030f0c0705b6d80c3c01141edb6030d084404b6d80c14001c0ddb6000f0c42027648003c30
  | 1, 1 => 0x1d3fdb6030fac4f27f6d80c3c391c1ffff6f5f5dc707edb5bd69771c1fdf70f1f1cc707f6d80c3c311c1fdb6030f0c4707f6d80c3c31
  | 1, 2 => 0x1c7fdf61b0f3c6fb7f6fedc3c3faac9d9bb40f0f8797f6da4c3c317dbfdb603afae5c6cb6d80e9688359edb6038d8a570ff6d80cbcb1
  | 1, 3 => 0xd8600c71c3330b600127c91dc06d800087043300b6000010008800c0602497c7071b018010470c0c21f7fff6db0ffc47d91bdb603fc1
  | 1, 4 => 0xd8631041122243618c71c74ccd2d8421c71d3310b418871c74c4c290421c71d1110b608471c30ccd2c8611c31c33349208470820ccd0
  | 1, 5 => 0xd8633c75d3374b618c73cf4ccd6d8631c71d3334b618c71c74ccd2d8631c71d3334b618c71864ccd0d863187153324b618c51474c8d2
  | 1, 6 => 0xb5ce1c71d999af71bc71c74ecf3d96b1c71d33bcbf39c71c74ccdbd8637df7d7775b618cd35f5c9d6d86371c7166653618d75c74dcd2
  | 1, 7 => 0xdb7b9049322ac36c62a1f18cf22d87b9c71f333cbfbdc7befcccdf6eb51eaaa3337771dc79c7cccd3da731c79f3334bf7bc71c76eefb
  | 1, 8 => 0x200208e0404100400801030300208000820c003371ff7dc7cfcf3c47cc711e3c38f6deff7ffddff6db7bbc7df33fcb6deed136c8bf0
  | 1, 9 => 0x438204401000010400330003b8338ee1c3c709e508a38b030d278c208e0c8cb48e00927b3434e2380208e0c0c308e00002020208
  | 1, 10 => 0x24844bb24dd03c92112ec93740f248463860cc43492110e083300d248443820cc03492110c0033009248402820c80349210080022009
  | 1, 11 => 0x278402080888249a118e383310d258463860ccc34939d5e0e730dd249cc3822cc0b49a510e28b300d258c43820cc8b49211bedb3754f
  | 1, 12 => 0x914ae1555ccc8896338410333290108e1040ccc8004220000222200000e1040444009e118e383330d2784438a0cc8349e108a383230d
  | 1, 13 => 0x21082082000009e338e383332d258ce3860cccb496338c1033329258cc3820cc8b496320800222292484e3860cc4348e2386383332c
  | 1, 14 => 0x2694e38e2cc4349a538e38b310d2694c38a2cc0349a520820a20092390e38e2c4c3128c78e38999942694e38e24443408438e3891104
  | 1, 15 => 0x279cc30828c8a49e728830a2329279c828a2888b49e720820a2229279c82082888a49e738e38b332d0318e38e2ccc909e538e38b330d
  | 2, 0 => 0x279cc38a2cc8b49e730c20b3229279ca28e2c8cb49e728a38b232d279ca20c2c8ca49e720a28b222d279c8e38e999ac9e732ca0a3629
  | 2, 1 => 0x279ce38e2cccb49e738e38b332d279ce38e2cccb49e738e38b332d279ce30c2ccca49e738c30b3329279ce38e2cccb49e730e28b322d
  | 2, 2 => 0x279ca69eed8dbc9e73aeb8b372d279ce78eaccdb49e738e79b332f279ce38e2cccb49e738e38b332d279ce38e2cccb49e738e38b332d
  | 2, 3 => 0x6fbde38e2eeef5bef78e38bbbbd27bde38e2ccef49e73befbb776f279cefbeedddbc9e73bebab776d279cebbe6ddcbc9e739e7bb736f
  | 2, 4 => 0x27ff9209388ae49f7bde3ef336d27bdf78eaccff49ff39e3eb33ed279ff38e3cccf6df7b8f7df332fb7dee3df7cccbc9f7b8e3cf332d
  | 2, 5 => 0x3f9fdb6838f8e4de7befb8f372d379edb6838d8a4be77eeb8b3f3d27ffffbffddffc9fffde3ef33fd27fff38f3ccef49ffed836e23f9
  | 2, 6 => 0xe09b90927f00fb8200925b3c14ee08000924f003b8200000028008a08000924d003a0000024914006400000000f0000fe7fefb8f3f3d
  | 2, 7 => 0x80002496c505198e80923a3c3cc55362644bf0f050480925b3c3c6412024048f0f010480000028280000024048505038e0082793c30e
  | 2, 8 => 0x8240249fc5051a0900927f14146824000090000038e80927b3c3cee1a02496cf0f3b8680925b3c3cec1202496cf0f1b8200925b3c14e
  | 2, 9 => 0x8340249fcd0d1a8b00927f3414ea2c0249fcd053b2984927f1c9d6c260249fc7071a3934927f169778360249fc50f1a8b00927f1414e
  | 2, 10 => 0xc360249fcf0f1b8f00927f3c34ee2c0249fcf053b8b00927f3c14ec240249fcf051a9f30927f3636fa3c0249fcd0d3a8f00927f3434e
  | 2, 11 => 0xe3e0240d8f0f238f80026d3c28ee3e0208f0e0e338f8124a429688e3e000090a0a238f80927f3c3cee3e0249fcf0f3b0d80927f3c3c6
  | 2, 12 => 0xe3e06dbfcf5f3b8f80927f3c3cee3e0249fcf0f3b8f80927f3c3cee3e0249fcf0f3b8f80927f3c3cee3e0249fcf0f3b8f80927f3c3ce
  | 2, 13 => 0xefed249fcfafffbfb4927f3ebffebe9249fcfaffbbf90927f3ebcfe7ec249fcf8fbfaf84927f3cbdee3e9249fcf0ffb9f90927f3c3cf
  | 2, 14 => 0xd9633c75df3f4be38c73cf7ccdee3fbb49fff0ffb8feed27ffc3fe437bb40dbf0fc3dfd89b7ffc3cff7f626dfff0f3f8fc8927ffc3ce
  | 2, 15 => 0xe48443924fc03e92110e493700f648443820fc037ef8cf3ff7cfdefbe334dfdf2f7bef8c71e76cedada633cffd7375b698cd37f5c9d6
  | 3, 0 => 0xe7e4269fcf8f3e9b119e7f3714fa6c4269fcd853f8f81967f3f3ce65a467868fcf379e738e79bf32fa79ce39e6dccbd9e738e38bf32d
  | 3, 1 => 0xe3e8a49fcf8fb99ef39e3abf3ed67bca60caf8fa59ef38e38bb3ad67bc82082a8aa49e739e3ab736d4128e5048fcf839f919e7f3f3cf
  | 3, 2 => 0xa7dce79fedcdbe9f729a7fb636fa7dca69fed8dbe9f738e3cb332da7dc82092888a609439e7f951468250a69fe5051b8fa3967f3f3ee
  | 3, 3 => 0xe7fce79fefcfbf9ff29a7fbe3efe7fce38f2eceb79ff20824aa2a9e7fce79fefcfbf9ff29a7fbe3efe3f0e79fef4f3b8fc29a7fbc3ce
  | 3, 4 => 0x6c8402000aa02492112e883740dd80049704ff009294924a4ffc00480049200ff001200000002a800000049200dd0000001248015400
  | 3, 5 => 0xec844bb24ff03fb2112ec93fc0fa4844bb24dd03fa20126c93fc0e6c844bb24ff03db2112e883fc0d6c844b200ff025b2110e083b80d
  | 3, 6 => 0xb48443c20cc036d210090022009d8004bf247701a44a52fc9156b6b4844bf245503ed2112fc91540f90004bf245501a4000090000000
  | 3, 7 => 0xf4844bf24fd03fd2112fc93f40ff0804bf24f503ad2112fc93740fb4844bf24dd03ed2112fc93740fb4844bf24dd03ed2112fc93740f
  | 3, 8 => 0xfc8443c20ee037f21099122a949fc8402400aa027f2112fc93fc0ffc844bf24ff03ff2112fc93fc0ffc844bf24ff03f60012fc93fc06
  | 3, 9 => 0xfc844bf24ff03ff2112fc93fc0ffc844bf24ff03ff2112fc93fc0ffc844bf24ff03ff2112fc93fc0ffc844b600ff027f2100b493e80f
  | 3, 10 => 0xfc9fdb603af0e5707f6d80ffc31fed64bfb7ff03ff6b52fc93febffdad4bf24ffafff2952fc93fc9ffc846ff6cff53ff2112fc93fc0f
  | 3, 11 => 0xff846bfe4ffc3ff611afd93ff0ffce75ff3dff37ff39d6fcd7fc9ffce71e71dbb36f618d7fcf5dcd6d8635d71dff34bf27f6fc9ffc3f
  | 3, 12 => 0xfd8cebf64ffcbff6332fc93fe2f6f9cebae2ffcb5be732ca0bfe296f9ce38e2eecb5be720820aaa29279cebae2ddcb52423a4903ff20
  | 3, 13 => 0xff9cebfe6ffcbffa53aff9bfd0ffe94cbfa6ff03ede73aff9b772fb79ccbfa6dd8bede738f38b332db79c82482888a64843aff995506
  | 3, 14 => 0xe3e06dbfcf5f3a0901b6ff155466fa46fae8fff352481b4923ffc0ff9cebfe6ffcbffe732fe9bfe2fff9ce3ce2eecb7fe720920aaa29
  | 3, 15 => 0xfda44bf24ffa3ff211bfdb3fd4ff5a46ff6cfdf3ed611bfdb3774febe06dbfcfff3baf80927f3ebceca406dbfcff51b8f81b6ff3f7ce
  | 4, 0 => 0xf7e426dfcf8f3fcf81bfff3d7cef3e026dfcf0f3adf11bfff3774fb7c426dfcd8d3e4901bfff15546924026dfc5051bf691bfdb3ffcf
  | 4, 1 => 0xffe46fffcfff3fff912fed3fe8fffe426dfcfaf3fff9009242aa89fec46fffcff53ffb112fed3fc0ffec426dfcfa53fdf91bfff3f7cf
  | 4, 2 => 0x2484fd248555240003f4921554000009000000003fff3bfffbffeffffca6dfefafbedf73bfffb776f6fbcefaeafffb7ff91bfff3ffcf
  | 4, 3 => 0x4929b4048fafc124a7c4103bbb0492990924aaad924a640002aab04800fd248ff5010483f4923d7c00108fd248ddd800003f49237540
  | 4, 4 => 0x4929fd248fffc124a7f4923fff04929fd248fffc124a7f4923fff04929fd248fffc124a7f4923fff04929fd248fffc124a764803feb0
  | 4, 5 => 0x4b7bfd2dbfffc12deed036eabf06dadfd248fffe5b6b640002aab96dadfd248fffe5b6b7f4923fff94929fd248fffc124a7f6db3fff6
  | 4, 6 => 0xd96b9c71dbbbcb65ae41046aab0d863fd75d7774b64a7f5d33fff25d3fff64bfffc574fffd92ffff15d3fdb603afac4707ffd92d7d71
  | 4, 7 => 0x6dad92000aaae49213fe9a3754d6ba9fdae8ffff1a6a7f69a3fffcdb7bfd7dffffcb65aff7df7fff6d96bfd75dfffcb65aff5967fff0
  | 4, 8 => 0x279c92082888a40843feba955446fadffae8ffff5b6b7fe9a3fffd6dadffa68ffff5b6b7fe9a3fffd6dadff248fffe5b6b74e083babd
  | 4, 9 => 0x4b39ffaeafffd12ce7fcb2bfff06f9cffaeaffdb5ba53febabfd4d67bcffaeafdfb49e73febab776d279cff2caddda49e73ce38b332d
  | 4, 10 => 0x6fbdfbae2ffef5bef76ea8bfebd6fbdf78eafeff5bef6da3abebfd6fbdf38e2eeef5bef64820aaab96fbdffaeaffff5bef7fcb2bfff9
  | 4, 11 => 0x6fbdffbeeffffdbef7febabfffd6fbdffaeaffff5bef7febabfffd6fbdffaeaffff5bef7febabfffd6fbdffaeaffff5bef7fcb2bfff9
  | 4, 12 => 0xe3e0fdbfcf5f3b8f82d27f3c3ce8240fdbfc5551a0902d27f14146e9a9fdb6cffffba6a7f6db3fffec929fdb6cfffd9bffffebeffffd
  | 4, 13 => 0xebe9fdbfcffffbafa7f4b63fff8ebe9fdbfcffffbafa6d27f3ebfeebe990090aaae32da7f6ff3fff6cb69fd2d8fffc32da6d27f3ebf6
  | 4, 14 => 0xb58cfff6cdddbed6336fc93762f9000fff6c5551bbff7feffbffffeffdb69fefafffbff7feffbffffeffdb69fefaffe9f73feffb776f
  | 4, 15 => 0xfdad92400aaae7f6b7ffdb3fffffdadff648fffe7f6b76fc93febfd929fff6cfffdb64a7fd923fff0fc84fff6cff53ff2136fc93fc0f
  | 5, 0 => 0xffbdfffeeffffffef7fffbbffffb79cfffeedddbff6b7ffdb3fffffdadff648fffe7f6b7ffdb3fffffdaddbf24ffafff6b6db5b3ebff
  | 5, 1 => 0x9252b6dff5051a494bcf3cd110492529e79f1110a494b6da4c140092529249300002494a4924c0000ffedffffcfffffffb6db7f3ebff
  | 5, 2 => 0x9252fffff5551a494bffffd55469252fffff5551a494bffffd55469252ff6db55502494bffffd55469252fffff5551a494b6fedd5406
  | 5, 3 => 0x9e5ffffff5f5de797f6da4c3c31937bfffff55fda4deed936c03f0b6d6fffff5553edb5a4b6dc000fb6d6fffff5553e494bffffd5546
  | 5, 4 => 0xdb7bfffff77fdb69cfffffdddd6da73fffff7775b69cfffffdddd6da73b6dff7275b69ce79e7cccd2da739249322243694bffffddd46
  | 5, 5 => 0xb6d6fffffdd53edb5bfffff754fb6d6ff6dbdd526db5b6fedf740fb6d6b6dffd853edb5b4f2cf300db6d69249388026cf4bfffff574e
  | 5, 6 => 0xb7de9e79f999aedf7b6da4e3629b7de92493888a6df7bfffff776fb7defffffdddbe4d6bfffff7766935afffffddd9adf5bfffff774f
  | 5, 7 => 0xb7deffefbdddb6df7bfdb6f7769b7defbff7ddcbedf7b6fedf762fb7def7dffdcdbedf7adb7ff636fb7deb6dffd8dbedf7bcf3cf332d
  | 5, 8 => 0xf2d2ffffff553adffffffff77ffb7defffffdddbedf7bfffff776fb7defffffdddbedf7bfffff776fb7defffffdddbedf7bfffff776f
  | 5, 9 => 0xf7feb6dfff8fbfdffbffffff7eff3f2ffffff5f3bcfcbfffffd7cef3f2b6dfff0f3bcfca4924e8288d372ffffff5f1b4dcbfffffd7c6
  | 5, 10 => 0xfed6dbfb7ff03ffb5adb7ffe94ffed692493aa027fb5bffffffd4ffed6fffffff53f694bffffffd46da52fffffff51bdffbffffff7ef
  | 5, 11 => 0xdb7bb6dfffafdb6dee4924eaab0fff6ffffffff3fffdadb7ffebcfffdefffffffdbfff7bfffffff6ffed6fffffff53ffb5bffffffd4f
  | 5, 12 => 0xffffffefbffff7fffffdb6ffff9ffff92493aaae76defffffffff6db7bffffffffdb6defffffffff6db7bffffffffdb6deffdb6ffff0
  | 5, 13 => 0xffffffffffffffffffffbeffffdffffff6dbfffe7fffedb7ffebfffffff3cf3eeef7fffe4924eaab9fffffffffffffffffffffffffff
  | 5, 14 => 0xffffdbfb7ffafffffe4924eaab9ffffb6dfffafffefefffffffffefbfbb6dfffaffbffffffffffffffffffffffffffffffffffffffff
  | 5, 15 => 0xffffdb693afae7ffff6da4ebeb9ffffdb693afae7fffed936eabf9ffff92db7aaafffffe4924eaab9ffff92493aaae7fffffffffffff
  | 6, 0 => 0xfffff3cf3eeef7ffffcf3cfbbbdfffff34d3eeee7ffff4f2cfbabdffffb2cf3eaef7fffe79e7eeefbffff9e79fbbbeffffe79e7eeefb
  | 6, 1 => 0xffffb6dfffaffffffedb7ffebffffffb6dfffaffffffedb7ffebffffffb64dbfafe7fffed936febf9ffff92db7faafffffe4b6dfeabf
  | 6, 2 => 0xffffdbfb7ffaffffff6da4ffeb9ffffdb693ffae7ffffdf7fffbffffffb6dfffaffffffedb7ffebffffffb6dfffaffffffedb7ffebff
  | 6, 3 => 0xffffffefbffff7fffffdb6ffff9ffffff6dbfffe7fffffffffffffffffffffffffffffffeffdfffbfffffdbfb7ffaffffff6fedffebf
  | 6, 4 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 807 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_0 : ∀ i, 0 ≤ i → i < 24 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_24 : ∀ i, 24 ≤ i → i < 48 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_48 : ∀ i, 48 ≤ i → i < 72 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_72 : ∀ i, 72 ≤ i → i < 96 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_96 : ∀ i, 96 ≤ i → i < 120 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_120 : ∀ i, 120 ≤ i → i < 144 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_144 : ∀ i, 144 ≤ i → i < 168 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_168 : ∀ i, 168 ≤ i → i < 192 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_192 : ∀ i, 192 ≤ i → i < 216 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_216 : ∀ i, 216 ≤ i → i < 240 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_240 : ∀ i, 240 ≤ i → i < 264 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_264 : ∀ i, 264 ≤ i → i < 288 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_288 : ∀ i, 288 ≤ i → i < 312 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_312 : ∀ i, 312 ≤ i → i < 336 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_336 : ∀ i, 336 ≤ i → i < 360 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_360 : ∀ i, 360 ≤ i → i < 384 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_384 : ∀ i, 384 ≤ i → i < 408 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_408 : ∀ i, 408 ≤ i → i < 432 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_432 : ∀ i, 432 ≤ i → i < 456 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_456 : ∀ i, 456 ≤ i → i < 480 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_480 : ∀ i, 480 ≤ i → i < 504 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_504 : ∀ i, 504 ≤ i → i < 528 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_528 : ∀ i, 528 ≤ i → i < 552 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_552 : ∀ i, 552 ≤ i → i < 576 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 600 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_600 : ∀ i, 600 ≤ i → i < 624 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 648 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_648 : ∀ i, 648 ≤ i → i < 672 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_672 : ∀ i, 672 ≤ i → i < 696 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_696 : ∀ i, 696 ≤ i → i < 720 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_720 : ∀ i, 720 ≤ i → i < 744 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_744 : ∀ i, 744 ≤ i → i < 768 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_768 : ∀ i, 768 ≤ i → i < 792 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 24 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wcheck_792 : ∀ i, 792 ≤ i → i < 807 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 15 792 = true)
private theorem wjoin_0_48 : ∀ i, 0 ≤ i → i < 48 → wireDOK i = true := range_split wcheck_0 wcheck_24
private theorem wjoin_48_96 : ∀ i, 48 ≤ i → i < 96 → wireDOK i = true := range_split wcheck_48 wcheck_72
private theorem wjoin_96_144 : ∀ i, 96 ≤ i → i < 144 → wireDOK i = true := range_split wcheck_96 wcheck_120
private theorem wjoin_144_192 : ∀ i, 144 ≤ i → i < 192 → wireDOK i = true := range_split wcheck_144 wcheck_168
private theorem wjoin_192_240 : ∀ i, 192 ≤ i → i < 240 → wireDOK i = true := range_split wcheck_192 wcheck_216
private theorem wjoin_240_288 : ∀ i, 240 ≤ i → i < 288 → wireDOK i = true := range_split wcheck_240 wcheck_264
private theorem wjoin_288_336 : ∀ i, 288 ≤ i → i < 336 → wireDOK i = true := range_split wcheck_288 wcheck_312
private theorem wjoin_336_384 : ∀ i, 336 ≤ i → i < 384 → wireDOK i = true := range_split wcheck_336 wcheck_360
private theorem wjoin_384_432 : ∀ i, 384 ≤ i → i < 432 → wireDOK i = true := range_split wcheck_384 wcheck_408
private theorem wjoin_432_480 : ∀ i, 432 ≤ i → i < 480 → wireDOK i = true := range_split wcheck_432 wcheck_456
private theorem wjoin_480_528 : ∀ i, 480 ≤ i → i < 528 → wireDOK i = true := range_split wcheck_480 wcheck_504
private theorem wjoin_528_576 : ∀ i, 528 ≤ i → i < 576 → wireDOK i = true := range_split wcheck_528 wcheck_552
private theorem wjoin_576_624 : ∀ i, 576 ≤ i → i < 624 → wireDOK i = true := range_split wcheck_576 wcheck_600
private theorem wjoin_624_672 : ∀ i, 624 ≤ i → i < 672 → wireDOK i = true := range_split wcheck_624 wcheck_648
private theorem wjoin_672_720 : ∀ i, 672 ≤ i → i < 720 → wireDOK i = true := range_split wcheck_672 wcheck_696
private theorem wjoin_720_768 : ∀ i, 720 ≤ i → i < 768 → wireDOK i = true := range_split wcheck_720 wcheck_744
private theorem wjoin_768_807 : ∀ i, 768 ≤ i → i < 807 → wireDOK i = true := range_split wcheck_768 wcheck_792
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_576_672 : ∀ i, 576 ≤ i → i < 672 → wireDOK i = true := range_split wjoin_576_624 wjoin_624_672
private theorem wjoin_672_768 : ∀ i, 672 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_672_720 wjoin_720_768
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_576_768 : ∀ i, 576 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_576_672 wjoin_672_768
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_768 : ∀ i, 384 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_768
private theorem wjoin_0_768 : ∀ i, 0 ≤ i → i < 768 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_768
private theorem wjoin_0_807 : ∀ i, 0 ≤ i → i < 807 → wireDOK i = true := range_split wjoin_0_768 wjoin_768_807
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 807 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_807 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 807 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 1 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 12 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := z4_b0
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
private theorem z5_c13 : span (Z 5) 4 416 = true := by decide +kernel
private theorem z5_b13 : ∀ i, 416 ≤ i → i < 420 → Z 5 i = true := span_ok z5_c13
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m0_6 : ∀ i, 384 ≤ i → i < 420 → Z 5 i = true := range_split z5_b12 z5_b13
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m2_1 : ∀ i, 256 ≤ i → i < 420 → Z 5 i = true := range_split z5_m1_2 z5_m0_6
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 420 → Z 5 i = true := range_split z5_m2_0 z5_m2_1
private theorem z5 : ∀ i, 0 ≤ i → i < 420 → Z 5 i = true := z5_m3_0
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
private theorem z6_c26 : span (Z 6) 32 832 = true := by decide +kernel
private theorem z6_b26 : ∀ i, 832 ≤ i → i < 864 → Z 6 i = true := span_ok z6_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c27 : span (Z 6) 32 864 = true := by decide +kernel
private theorem z6_b27 : ∀ i, 864 ≤ i → i < 896 → Z 6 i = true := span_ok z6_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c28 : span (Z 6) 32 896 = true := by decide +kernel
private theorem z6_b28 : ∀ i, 896 ≤ i → i < 928 → Z 6 i = true := span_ok z6_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c29 : span (Z 6) 32 928 = true := by decide +kernel
private theorem z6_b29 : ∀ i, 928 ≤ i → i < 960 → Z 6 i = true := span_ok z6_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c30 : span (Z 6) 32 960 = true := by decide +kernel
private theorem z6_b30 : ∀ i, 960 ≤ i → i < 992 → Z 6 i = true := span_ok z6_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c31 : span (Z 6) 32 992 = true := by decide +kernel
private theorem z6_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 6 i = true := span_ok z6_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c32 : span (Z 6) 32 1024 = true := by decide +kernel
private theorem z6_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 6 i = true := span_ok z6_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c33 : span (Z 6) 32 1056 = true := by decide +kernel
private theorem z6_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 6 i = true := span_ok z6_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c34 : span (Z 6) 32 1088 = true := by decide +kernel
private theorem z6_b34 : ∀ i, 1088 ≤ i → i < 1120 → Z 6 i = true := span_ok z6_c34
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c35 : span (Z 6) 32 1120 = true := by decide +kernel
private theorem z6_b35 : ∀ i, 1120 ≤ i → i < 1152 → Z 6 i = true := span_ok z6_c35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c36 : span (Z 6) 32 1152 = true := by decide +kernel
private theorem z6_b36 : ∀ i, 1152 ≤ i → i < 1184 → Z 6 i = true := span_ok z6_c36
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c37 : span (Z 6) 32 1184 = true := by decide +kernel
private theorem z6_b37 : ∀ i, 1184 ≤ i → i < 1216 → Z 6 i = true := span_ok z6_c37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c38 : span (Z 6) 32 1216 = true := by decide +kernel
private theorem z6_b38 : ∀ i, 1216 ≤ i → i < 1248 → Z 6 i = true := span_ok z6_c38
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c39 : span (Z 6) 32 1248 = true := by decide +kernel
private theorem z6_b39 : ∀ i, 1248 ≤ i → i < 1280 → Z 6 i = true := span_ok z6_c39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c40 : span (Z 6) 32 1280 = true := by decide +kernel
private theorem z6_b40 : ∀ i, 1280 ≤ i → i < 1312 → Z 6 i = true := span_ok z6_c40
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c41 : span (Z 6) 32 1312 = true := by decide +kernel
private theorem z6_b41 : ∀ i, 1312 ≤ i → i < 1344 → Z 6 i = true := span_ok z6_c41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c42 : span (Z 6) 32 1344 = true := by decide +kernel
private theorem z6_b42 : ∀ i, 1344 ≤ i → i < 1376 → Z 6 i = true := span_ok z6_c42
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c43 : span (Z 6) 32 1376 = true := by decide +kernel
private theorem z6_b43 : ∀ i, 1376 ≤ i → i < 1408 → Z 6 i = true := span_ok z6_c43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c44 : span (Z 6) 32 1408 = true := by decide +kernel
private theorem z6_b44 : ∀ i, 1408 ≤ i → i < 1440 → Z 6 i = true := span_ok z6_c44
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c45 : span (Z 6) 32 1440 = true := by decide +kernel
private theorem z6_b45 : ∀ i, 1440 ≤ i → i < 1472 → Z 6 i = true := span_ok z6_c45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c46 : span (Z 6) 32 1472 = true := by decide +kernel
private theorem z6_b46 : ∀ i, 1472 ≤ i → i < 1504 → Z 6 i = true := span_ok z6_c46
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c47 : span (Z 6) 32 1504 = true := by decide +kernel
private theorem z6_b47 : ∀ i, 1504 ≤ i → i < 1536 → Z 6 i = true := span_ok z6_c47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c48 : span (Z 6) 32 1536 = true := by decide +kernel
private theorem z6_b48 : ∀ i, 1536 ≤ i → i < 1568 → Z 6 i = true := span_ok z6_c48
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c49 : span (Z 6) 32 1568 = true := by decide +kernel
private theorem z6_b49 : ∀ i, 1568 ≤ i → i < 1600 → Z 6 i = true := span_ok z6_c49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c50 : span (Z 6) 32 1600 = true := by decide +kernel
private theorem z6_b50 : ∀ i, 1600 ≤ i → i < 1632 → Z 6 i = true := span_ok z6_c50
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c51 : span (Z 6) 32 1632 = true := by decide +kernel
private theorem z6_b51 : ∀ i, 1632 ≤ i → i < 1664 → Z 6 i = true := span_ok z6_c51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c52 : span (Z 6) 32 1664 = true := by decide +kernel
private theorem z6_b52 : ∀ i, 1664 ≤ i → i < 1696 → Z 6 i = true := span_ok z6_c52
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c53 : span (Z 6) 32 1696 = true := by decide +kernel
private theorem z6_b53 : ∀ i, 1696 ≤ i → i < 1728 → Z 6 i = true := span_ok z6_c53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c54 : span (Z 6) 32 1728 = true := by decide +kernel
private theorem z6_b54 : ∀ i, 1728 ≤ i → i < 1760 → Z 6 i = true := span_ok z6_c54
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c55 : span (Z 6) 32 1760 = true := by decide +kernel
private theorem z6_b55 : ∀ i, 1760 ≤ i → i < 1792 → Z 6 i = true := span_ok z6_c55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c56 : span (Z 6) 32 1792 = true := by decide +kernel
private theorem z6_b56 : ∀ i, 1792 ≤ i → i < 1824 → Z 6 i = true := span_ok z6_c56
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c57 : span (Z 6) 32 1824 = true := by decide +kernel
private theorem z6_b57 : ∀ i, 1824 ≤ i → i < 1856 → Z 6 i = true := span_ok z6_c57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c58 : span (Z 6) 32 1856 = true := by decide +kernel
private theorem z6_b58 : ∀ i, 1856 ≤ i → i < 1888 → Z 6 i = true := span_ok z6_c58
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c59 : span (Z 6) 32 1888 = true := by decide +kernel
private theorem z6_b59 : ∀ i, 1888 ≤ i → i < 1920 → Z 6 i = true := span_ok z6_c59
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c60 : span (Z 6) 32 1920 = true := by decide +kernel
private theorem z6_b60 : ∀ i, 1920 ≤ i → i < 1952 → Z 6 i = true := span_ok z6_c60
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c61 : span (Z 6) 32 1952 = true := by decide +kernel
private theorem z6_b61 : ∀ i, 1952 ≤ i → i < 1984 → Z 6 i = true := span_ok z6_c61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c62 : span (Z 6) 32 1984 = true := by decide +kernel
private theorem z6_b62 : ∀ i, 1984 ≤ i → i < 2016 → Z 6 i = true := span_ok z6_c62
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c63 : span (Z 6) 32 2016 = true := by decide +kernel
private theorem z6_b63 : ∀ i, 2016 ≤ i → i < 2048 → Z 6 i = true := span_ok z6_c63
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c64 : span (Z 6) 32 2048 = true := by decide +kernel
private theorem z6_b64 : ∀ i, 2048 ≤ i → i < 2080 → Z 6 i = true := span_ok z6_c64
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c65 : span (Z 6) 32 2080 = true := by decide +kernel
private theorem z6_b65 : ∀ i, 2080 ≤ i → i < 2112 → Z 6 i = true := span_ok z6_c65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c66 : span (Z 6) 32 2112 = true := by decide +kernel
private theorem z6_b66 : ∀ i, 2112 ≤ i → i < 2144 → Z 6 i = true := span_ok z6_c66
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_c67 : span (Z 6) 18 2144 = true := by decide +kernel
private theorem z6_b67 : ∀ i, 2144 ≤ i → i < 2162 → Z 6 i = true := span_ok z6_c67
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
private theorem z6_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 6 i = true := range_split z6_b26 z6_b27
private theorem z6_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 6 i = true := range_split z6_b28 z6_b29
private theorem z6_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 6 i = true := range_split z6_b30 z6_b31
private theorem z6_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 6 i = true := range_split z6_b32 z6_b33
private theorem z6_m0_17 : ∀ i, 1088 ≤ i → i < 1152 → Z 6 i = true := range_split z6_b34 z6_b35
private theorem z6_m0_18 : ∀ i, 1152 ≤ i → i < 1216 → Z 6 i = true := range_split z6_b36 z6_b37
private theorem z6_m0_19 : ∀ i, 1216 ≤ i → i < 1280 → Z 6 i = true := range_split z6_b38 z6_b39
private theorem z6_m0_20 : ∀ i, 1280 ≤ i → i < 1344 → Z 6 i = true := range_split z6_b40 z6_b41
private theorem z6_m0_21 : ∀ i, 1344 ≤ i → i < 1408 → Z 6 i = true := range_split z6_b42 z6_b43
private theorem z6_m0_22 : ∀ i, 1408 ≤ i → i < 1472 → Z 6 i = true := range_split z6_b44 z6_b45
private theorem z6_m0_23 : ∀ i, 1472 ≤ i → i < 1536 → Z 6 i = true := range_split z6_b46 z6_b47
private theorem z6_m0_24 : ∀ i, 1536 ≤ i → i < 1600 → Z 6 i = true := range_split z6_b48 z6_b49
private theorem z6_m0_25 : ∀ i, 1600 ≤ i → i < 1664 → Z 6 i = true := range_split z6_b50 z6_b51
private theorem z6_m0_26 : ∀ i, 1664 ≤ i → i < 1728 → Z 6 i = true := range_split z6_b52 z6_b53
private theorem z6_m0_27 : ∀ i, 1728 ≤ i → i < 1792 → Z 6 i = true := range_split z6_b54 z6_b55
private theorem z6_m0_28 : ∀ i, 1792 ≤ i → i < 1856 → Z 6 i = true := range_split z6_b56 z6_b57
private theorem z6_m0_29 : ∀ i, 1856 ≤ i → i < 1920 → Z 6 i = true := range_split z6_b58 z6_b59
private theorem z6_m0_30 : ∀ i, 1920 ≤ i → i < 1984 → Z 6 i = true := range_split z6_b60 z6_b61
private theorem z6_m0_31 : ∀ i, 1984 ≤ i → i < 2048 → Z 6 i = true := range_split z6_b62 z6_b63
private theorem z6_m0_32 : ∀ i, 2048 ≤ i → i < 2112 → Z 6 i = true := range_split z6_b64 z6_b65
private theorem z6_m0_33 : ∀ i, 2112 ≤ i → i < 2162 → Z 6 i = true := range_split z6_b66 z6_b67
private theorem z6_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := range_split z6_m0_0 z6_m0_1
private theorem z6_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 6 i = true := range_split z6_m0_2 z6_m0_3
private theorem z6_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 6 i = true := range_split z6_m0_4 z6_m0_5
private theorem z6_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 6 i = true := range_split z6_m0_6 z6_m0_7
private theorem z6_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 6 i = true := range_split z6_m0_8 z6_m0_9
private theorem z6_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 6 i = true := range_split z6_m0_10 z6_m0_11
private theorem z6_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 6 i = true := range_split z6_m0_12 z6_m0_13
private theorem z6_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m0_14 z6_m0_15
private theorem z6_m1_8 : ∀ i, 1024 ≤ i → i < 1152 → Z 6 i = true := range_split z6_m0_16 z6_m0_17
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m0_18 z6_m0_19
private theorem z6_m1_10 : ∀ i, 1280 ≤ i → i < 1408 → Z 6 i = true := range_split z6_m0_20 z6_m0_21
private theorem z6_m1_11 : ∀ i, 1408 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m0_22 z6_m0_23
private theorem z6_m1_12 : ∀ i, 1536 ≤ i → i < 1664 → Z 6 i = true := range_split z6_m0_24 z6_m0_25
private theorem z6_m1_13 : ∀ i, 1664 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m0_26 z6_m0_27
private theorem z6_m1_14 : ∀ i, 1792 ≤ i → i < 1920 → Z 6 i = true := range_split z6_m0_28 z6_m0_29
private theorem z6_m1_15 : ∀ i, 1920 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m0_30 z6_m0_31
private theorem z6_m1_16 : ∀ i, 2048 ≤ i → i < 2162 → Z 6 i = true := range_split z6_m0_32 z6_m0_33
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m2_6 : ∀ i, 1536 ≤ i → i < 1792 → Z 6 i = true := range_split z6_m1_12 z6_m1_13
private theorem z6_m2_7 : ∀ i, 1792 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m1_14 z6_m1_15
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m3_3 : ∀ i, 1536 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m2_6 z6_m2_7
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m3_2 z6_m3_3
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 2048 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6_m6_0 : ∀ i, 0 ≤ i → i < 2162 → Z 6 i = true := range_split z6_m5_0 z6_m1_16
private theorem z6 : ∀ i, 0 ≤ i → i < 2162 → Z 6 i = true := z6_m6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c0 : span (Z 7) 32 0 = true := by decide +kernel
private theorem z7_b0 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := span_ok z7_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c1 : span (Z 7) 32 32 = true := by decide +kernel
private theorem z7_b1 : ∀ i, 32 ≤ i → i < 64 → Z 7 i = true := span_ok z7_c1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c2 : span (Z 7) 32 64 = true := by decide +kernel
private theorem z7_b2 : ∀ i, 64 ≤ i → i < 96 → Z 7 i = true := span_ok z7_c2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c3 : span (Z 7) 32 96 = true := by decide +kernel
private theorem z7_b3 : ∀ i, 96 ≤ i → i < 128 → Z 7 i = true := span_ok z7_c3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c4 : span (Z 7) 32 128 = true := by decide +kernel
private theorem z7_b4 : ∀ i, 128 ≤ i → i < 160 → Z 7 i = true := span_ok z7_c4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c5 : span (Z 7) 32 160 = true := by decide +kernel
private theorem z7_b5 : ∀ i, 160 ≤ i → i < 192 → Z 7 i = true := span_ok z7_c5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c6 : span (Z 7) 32 192 = true := by decide +kernel
private theorem z7_b6 : ∀ i, 192 ≤ i → i < 224 → Z 7 i = true := span_ok z7_c6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c7 : span (Z 7) 32 224 = true := by decide +kernel
private theorem z7_b7 : ∀ i, 224 ≤ i → i < 256 → Z 7 i = true := span_ok z7_c7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c8 : span (Z 7) 32 256 = true := by decide +kernel
private theorem z7_b8 : ∀ i, 256 ≤ i → i < 288 → Z 7 i = true := span_ok z7_c8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c9 : span (Z 7) 32 288 = true := by decide +kernel
private theorem z7_b9 : ∀ i, 288 ≤ i → i < 320 → Z 7 i = true := span_ok z7_c9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c10 : span (Z 7) 32 320 = true := by decide +kernel
private theorem z7_b10 : ∀ i, 320 ≤ i → i < 352 → Z 7 i = true := span_ok z7_c10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c11 : span (Z 7) 32 352 = true := by decide +kernel
private theorem z7_b11 : ∀ i, 352 ≤ i → i < 384 → Z 7 i = true := span_ok z7_c11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c12 : span (Z 7) 32 384 = true := by decide +kernel
private theorem z7_b12 : ∀ i, 384 ≤ i → i < 416 → Z 7 i = true := span_ok z7_c12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c13 : span (Z 7) 32 416 = true := by decide +kernel
private theorem z7_b13 : ∀ i, 416 ≤ i → i < 448 → Z 7 i = true := span_ok z7_c13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c14 : span (Z 7) 32 448 = true := by decide +kernel
private theorem z7_b14 : ∀ i, 448 ≤ i → i < 480 → Z 7 i = true := span_ok z7_c14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c15 : span (Z 7) 32 480 = true := by decide +kernel
private theorem z7_b15 : ∀ i, 480 ≤ i → i < 512 → Z 7 i = true := span_ok z7_c15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c16 : span (Z 7) 32 512 = true := by decide +kernel
private theorem z7_b16 : ∀ i, 512 ≤ i → i < 544 → Z 7 i = true := span_ok z7_c16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c17 : span (Z 7) 32 544 = true := by decide +kernel
private theorem z7_b17 : ∀ i, 544 ≤ i → i < 576 → Z 7 i = true := span_ok z7_c17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c18 : span (Z 7) 32 576 = true := by decide +kernel
private theorem z7_b18 : ∀ i, 576 ≤ i → i < 608 → Z 7 i = true := span_ok z7_c18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c19 : span (Z 7) 32 608 = true := by decide +kernel
private theorem z7_b19 : ∀ i, 608 ≤ i → i < 640 → Z 7 i = true := span_ok z7_c19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c20 : span (Z 7) 32 640 = true := by decide +kernel
private theorem z7_b20 : ∀ i, 640 ≤ i → i < 672 → Z 7 i = true := span_ok z7_c20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c21 : span (Z 7) 32 672 = true := by decide +kernel
private theorem z7_b21 : ∀ i, 672 ≤ i → i < 704 → Z 7 i = true := span_ok z7_c21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c22 : span (Z 7) 32 704 = true := by decide +kernel
private theorem z7_b22 : ∀ i, 704 ≤ i → i < 736 → Z 7 i = true := span_ok z7_c22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c23 : span (Z 7) 32 736 = true := by decide +kernel
private theorem z7_b23 : ∀ i, 736 ≤ i → i < 768 → Z 7 i = true := span_ok z7_c23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c24 : span (Z 7) 32 768 = true := by decide +kernel
private theorem z7_b24 : ∀ i, 768 ≤ i → i < 800 → Z 7 i = true := span_ok z7_c24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c25 : span (Z 7) 32 800 = true := by decide +kernel
private theorem z7_b25 : ∀ i, 800 ≤ i → i < 832 → Z 7 i = true := span_ok z7_c25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c26 : span (Z 7) 32 832 = true := by decide +kernel
private theorem z7_b26 : ∀ i, 832 ≤ i → i < 864 → Z 7 i = true := span_ok z7_c26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c27 : span (Z 7) 32 864 = true := by decide +kernel
private theorem z7_b27 : ∀ i, 864 ≤ i → i < 896 → Z 7 i = true := span_ok z7_c27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c28 : span (Z 7) 32 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 928 → Z 7 i = true := span_ok z7_c28
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c29 : span (Z 7) 32 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 960 → Z 7 i = true := span_ok z7_c29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c30 : span (Z 7) 32 960 = true := by decide +kernel
private theorem z7_b30 : ∀ i, 960 ≤ i → i < 992 → Z 7 i = true := span_ok z7_c30
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c31 : span (Z 7) 32 992 = true := by decide +kernel
private theorem z7_b31 : ∀ i, 992 ≤ i → i < 1024 → Z 7 i = true := span_ok z7_c31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c32 : span (Z 7) 32 1024 = true := by decide +kernel
private theorem z7_b32 : ∀ i, 1024 ≤ i → i < 1056 → Z 7 i = true := span_ok z7_c32
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c33 : span (Z 7) 32 1056 = true := by decide +kernel
private theorem z7_b33 : ∀ i, 1056 ≤ i → i < 1088 → Z 7 i = true := span_ok z7_c33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_c34 : span (Z 7) 18 1088 = true := by decide +kernel
private theorem z7_b34 : ∀ i, 1088 ≤ i → i < 1106 → Z 7 i = true := span_ok z7_c34
private theorem z7_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := range_split z7_b0 z7_b1
private theorem z7_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := range_split z7_b2 z7_b3
private theorem z7_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := range_split z7_b4 z7_b5
private theorem z7_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 7 i = true := range_split z7_b6 z7_b7
private theorem z7_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 7 i = true := range_split z7_b8 z7_b9
private theorem z7_m0_5 : ∀ i, 320 ≤ i → i < 384 → Z 7 i = true := range_split z7_b10 z7_b11
private theorem z7_m0_6 : ∀ i, 384 ≤ i → i < 448 → Z 7 i = true := range_split z7_b12 z7_b13
private theorem z7_m0_7 : ∀ i, 448 ≤ i → i < 512 → Z 7 i = true := range_split z7_b14 z7_b15
private theorem z7_m0_8 : ∀ i, 512 ≤ i → i < 576 → Z 7 i = true := range_split z7_b16 z7_b17
private theorem z7_m0_9 : ∀ i, 576 ≤ i → i < 640 → Z 7 i = true := range_split z7_b18 z7_b19
private theorem z7_m0_10 : ∀ i, 640 ≤ i → i < 704 → Z 7 i = true := range_split z7_b20 z7_b21
private theorem z7_m0_11 : ∀ i, 704 ≤ i → i < 768 → Z 7 i = true := range_split z7_b22 z7_b23
private theorem z7_m0_12 : ∀ i, 768 ≤ i → i < 832 → Z 7 i = true := range_split z7_b24 z7_b25
private theorem z7_m0_13 : ∀ i, 832 ≤ i → i < 896 → Z 7 i = true := range_split z7_b26 z7_b27
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 960 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m0_15 : ∀ i, 960 ≤ i → i < 1024 → Z 7 i = true := range_split z7_b30 z7_b31
private theorem z7_m0_16 : ∀ i, 1024 ≤ i → i < 1088 → Z 7 i = true := range_split z7_b32 z7_b33
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m1_7 : ∀ i, 896 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m0_14 z7_m0_15
private theorem z7_m1_8 : ∀ i, 1024 ≤ i → i < 1106 → Z 7 i = true := range_split z7_m0_16 z7_b34
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m1_6 z7_m1_7
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7_m5_0 : ∀ i, 0 ≤ i → i < 1106 → Z 7 i = true := range_split z7_m4_0 z7_m1_8
private theorem z7 : ∀ i, 0 ≤ i → i < 1106 → Z 7 i = true := z7_m5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 17 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 49 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 49 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 49 → Z 8 i = true := z8_m0_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_c0 : span (Z 9) 1 0 = true := by decide +kernel
private theorem z9_b0 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok z9_c0
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := z9_b0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  !coversP pairsG s xsM || (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  have hcover : coversP pairsG s xsM = true := coversP_ok (T := goal_63) (by decide +kernel) pairsG (by decide +kernel) h
  rw [hcover] at hr
  change (scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)) = true at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_full : Lower dom_63 roots_63 goal_63 10 := S_full.noCircuit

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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446743665633132544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665633132544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446743665633132544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112819__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (22 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (22 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112819__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446743665633132544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446743665633132544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112819__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112819__k11

theorem PEqualNP.Outside.V_meta_112819__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112819__k11.Seven.upper, PEqualNP.Outside.V_meta_112819__k11.Seven.lower⟩
