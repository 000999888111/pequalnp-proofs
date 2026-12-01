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

namespace PEqualNP.Outside.V_meta_110371__k11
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
def goal_63 : Nat := 0xffffeeeefff0e800ffffeeeefff0e800ffffeeeefff0e800ffffeeeefff0e800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 11), (3, 35), (4, 20), (5, 13), (5, 21), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (10, 26), (10, 42), (12, 13), (12, 14), (12, 28), (16, 20), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 33), (32, 34), (32, 48), (36, 37), (36, 38), (36, 52), (40, 41), (40, 42), (40, 56), (44, 45), (44, 46), (44, 60)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 9, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 36, 36, 36, 40, 40, 40, 44, 44, 44]
def r2sG : List Nat := [33, 34, 11, 35, 20, 13, 21, 37, 14, 22, 38, 15, 23, 39, 24, 11, 13, 25, 41, 11, 14, 26, 42, 13, 14, 28, 20, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 33, 34, 48, 37, 38, 52, 41, 42, 56, 45, 46, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [10084751903501, 9977327326232, 21079851213090, 11076839410456, 21079818243608, 48460285349396, 7739850560526, 7885729958689, 20920938269972, 9925989766157, 11034511414283, 9939294689291, 48460267719956, 48460269164592, 11076839416088, 7740271496459, 7739851153934, 11184247415074, 11033889344779, 48460267850530, 9926409855243, 48460268577044, 48460234298392]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 11
  | 5 => 379
  | 6 => 1573
  | 7 => 958
  | 8 => 47
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa5380f574feb63e7
  | 4, 0 => 0xefcf2e009d5cbe558517ad7373c610a77135395d6509a0885099a57a451bd97041dd355b38510ab21b988d6d
  | 5, 0 => 0x2b2d623c2ad994f129e2dae5295e078a2864083527f19c1b27d74021267806a825bb779d257edb3a24fb778c23f9c27622d30a8822c03b032172b569210111c120bff13220073d9d1fcacef91f44884e1f139f521f1153e21e5510d31cfb19101cf79b591b1d1efc1a894daf19c795251936d265185bdf5817f7be9917e9598a17ab3b50174996ee155c86da14e0a65b14b7de3e13a9dac01357a2b6131631be12e45e6012b6d5f2118c5d4b1119037610b46410104785720fab875a0f2bc10b0ef666ae0e7a21fd0dda5f610d8308b30bce9ed508a00c1b07d6273f0524cb0404ed6aa10492824b0300865902664e290208b0e30172e465015c69a400da57b7
  | 5, 1 => 0x55c4658655b88eda547d130b5479e74853d3306152ddbb3c52654a63515079bc50c16c7350a02a7750534e354fba2a0c4f29cdb14ebaa7d84d260d7b4c8a72b74c0a7d2548f3a75e48ea7d82489d43b54828d31f45eca630455fb3194456dfc443ecf551426237834251db9041fb627540e1b964402eebcc3f8443ea3f7dd1b93e400e993db24be93d9878993c12a4203ab60fd03a76021b38ba38d037cec5ec373d6a1c372a964d36e73f6a36df6b0a367b6c9135d603ee35ca096d35b3ead5356c98eb34e1035c33e9b4b033b8acb03365aa7633234fe9326c67d431aea3bd3106ca8e2ff0682a2f392a9e2f32e4232f28bb7c2e4964322c52d8332b4df9d2
  | 5, 2 => 0x7bf143987bda0d087a33080579b6c66677d028f8774f933977231dba7659f05b76305c49760a266975a63760759099ad757002177565eff6751c34cc73750b637139ceda7105efd0707853ae7033085770101ca8700d18096fe3d8696f23aa4e6ce43ff16c58c2796bfa59f96b31e2db6a9ce47f6a96724e68def24f6880fbd96624cf27658ea2b06585125d6553df7a64de84216466d1c5642fbcf36379724062531cc8623a5e7461ef5f47610f78b0608ab4bc5feba9fe5fd9e9c25f92974d5e56b7345ddeba6d5d93dcec5d8508695ce5b6ce5b4d110d5a8a254d5a4832ac596204c7590937c35865190b57bccbeb5791d49a564602d1563a558355fd3b79
  | 5, 3 => 0xab7f11dbab732be0ab6221a3ab3f1031a905a175a8f25a33a84ab352a8215a48a7ed7bd2a7d8ed6da52a9523a48ad287a41d5243a3dbf447a3d09d60a34232a3a2f43c2fa1b38a50a16051cba088a2aca07e908ba07cf55e9d5f73329bfd86389afc78fe9ac4444c9924e7c798bd04da96b886dd9622170992b94ea0923aec959113d53a907bc9548ff724b68fb65fc08de3a0ef8ad778fc8ad68c4788d8f99888b177b888279bbd87d90bee87a49dad86f37a5686d368a686a5dd6d869a8cae8647283385c5ef068560d34182c82b9f8292c9a581c977088181147c8138e66481220ae580a282987fba8d6d7f1313787da24f537d7ff7867c53ff687bfbaa8c
  | 5, 4 => 0xd5781a79d51a18d7d4778cbdd4725457d33a81b4d31a1743d2c9e12bd21538e2d1a68b31cfa3731ccf958594cee8026fce37ece3ce0bd574cdb65e9fcd629f71cc0c16e3cb31a5bcca753e63ca4b6b96ca1c8733c981dbcbc97e2ac2c8e4a5bcc7e4ef2ec7b73db4c7873042c6b395cdc530f8abc50eb80fc4fc3b80c49c9de7c45106bcc3f828f4c32799e2c3158424c30648eec278ee73c21e230ec1e66708c1cdf19bc1131754bfaac3d9bf8e30a7bf7e1587be72e73fbcebf885bb7c5740ba1ee1c6b909b6e6b8fc4184b87ba00ab83b4468b3ca184db2f1ac83b2d9d33eb24baf4cb20c1aebb0b85f35b0b68054af500badaf126b05ae725cceac123fa0
  | 5, 5 => 0xff235919fe87b141fd905deffd2dd977fcbe428afb307976fa90fa10f8468404f65e4c22f606f777f5a671b1f3d9fafbf3d8d1aef3817d57f32328c5f2f2f485f2f2dc26f2cfde49f27c9ef6f2301badf1377f62ef6b680bef5ad7f9eeecc743eed72b0dee5ff21eee081a31edfd627fed433ec3ece17079ecaf5cf0ecae46f8ec67f67cec2bb7e9eb9a2cbbeaa6d13ce9c461c9e8ef20b0e865d733e7cbbdcbe727e803e7181062e4a9bc12e4444115e33b25ebe3350fe6e32a4a0fe2d72f06e1528627df4f4ad7df1b67afdd914d75dcc4cd0cd7996a11d769ce4bd74dad94d725962cd5f9d794d5902c28
  | 6, 0 => 0x99efa93095cae8a0954f881094735c209447f5109308a8508d010fd08c24c0a0892d6c10885999c087600ac0864c5f20854beec0846951a07ad4529076544d30742397b073d06f206fc084b06ac1f160659897306598729062de73b060fc5cf05d132ca05726cc90568dc76052908da04e74cd204c24e3a04b39543045dd3cc045a31c5041fddb2041ed5b40413870c03c9396e03baf0aa03b9e4ca038203d603521989032c26c102e750dd029909dc028e06ff0276de4e025e508401f6967501d1a7a201cfc98501b369de015e878b01339fc101050fb400f342c900d3b8d000d2cec2009da5a00083fc0b0081e951006e7ed500668cc10044de7a003333de
  | 6, 1 => 0x15edf08215ca650815c7d8c515a70e4f15a1b864158a01791589fe21156585c3152f5ae514b67c2e147ca2171478c2a51456a98c1452c279144353ac14265e1c139bfebd1357029e133c75d6128d22c3128c73671257206612529928124660d81182121311647fb010e9b9e910b44504108d6dfb107ccc2b1065cf8310583fa8103642c10ff7d9990f3e842d0f25e6780f1d4f220edc82a20ec97f570eb2e30e0e7a64700e7a21fd0e62efad0e38b01a0e1cca480dff27980dd920b80d9dc8b90d8980780d6eb1d20d5989820d3b0df90d024bcf0ce0e7820cc80a0a0cb26ec30c41fd140c2638f20bed97cd0bde24120b3908650b15acf40a857b820a72acfc
  | 6, 2 => 0x20232cb22012dee12003e0222001fb171fee675a1fec95d41f92d0461f84781b1f64287e1f10eff11f01a0ae1eac8e6b1e85cffa1e5510d31e2da6641d63c19f1d5b138f1d5867f21d285a801d25ea6d1cf79b591c7200081c6c83e91c616cc91c54c00b1c37c9811c378d041c1b380d1b83dfc61ad222e91ab036231a7543dd1a41d5db1a3bbaf11a0490961980755219801457197777e0195fc4ba18f7901a18cdf4fa18c8c42018a7732c18a57000184038d517febdff17e9598a17dad31517bf4d4c17b91ff317b577ad17b3f31117a4fc3a178dd1661787914617335d52173201d6172c9edc16c82cb916b44192169a44a51617aed816142662160dc9d8
  | 6, 3 => 0x2b2d316e2b0586a02ae09e972abb43152a5e4fbe2a14711329faa0ef29e98c4a2988b0dc293ab3902938c7a729136dc028de943428bcc3b128b2c6c82875243727966615278867c62747b56f273d8d5f26fbb9d42689a786264d853d263971db262c23dc25826ef3257ca73a25691d8d25449d5a24892cad247d35e9243361de242390d3241f31c0241148c523d91721239a67e323844d182366896d235f7753233463e3232a4e3122d30a8822a8c3ab227d76022260cf322251ff68224712a02226ea7e221d328f2206f83721f09a2a21d9f9f721ad41212164de95213cb14c211cb07d20fe064220ee334f209e212c2087576820864cb12050636b20422997
  | 6, 4 => 0x38570d993842c449381b167137866f113751054e37334e0e372947ae370d76eb36c3ffbe36a75b37369c50f635c9ccf035bd609135adae6f3553c003353ea5f834c87da2344a042034477e94343038db33b1403633a554dc3334e2be333277b333292e07331d4d4f331a168c329c6b2f32931cd8326710843265f74a3214d910321213ce31fe0d0531f93b9e31edca9031e189b7315627e83144511730f79f5330cf848730cbe07c3093d183306914e63058c0652fe1f9f12fdaeecf2fc79ae92f3f17542f085c782e672da42e5ce8c32e30d4252e1e3c662df5eb342da6a7942d80fbe62d7c113b2d15b2c82c6fcbe02c1706cb2bc607db2ba593ef2b59299e
  | 6, 5 => 0x438c6530431ad28742f869cc42decf6042dd0bfc42afd54342a671fb429088b34251db904250872e4243662041f0d46641cce2274199c4db4158260c411f391140e4399240e243d540bba6ab409a3cfc40998d924047fb7a3f9e5a6a3f8552203f6dc2573f658c073f4d2ac13ecf576d3e885a8a3e5889e93e2197f13e1787fc3dd6bb7c3d5f016d3d433d4b3d36f8e03d192f863d0964093d07449d3ce31c9c3cd2fbdf3cc863823c9b23ae3c998df33c8c24ef3c56390a3b4da7f03ae911df3ae7d0a73ad0183e3aa80e653a590e3d3a3ec4f93a3e870d39efcfc439e6f77e39e56b53396315143908b1e038dc502938b6694e38a0cef33899336d3882791f
  | 6, 6 => 0x4d8e467d4d6d785c4d6cac304d572fd84d5425494d4ed8184d093abf4ce105324cc1e3d64c2bc0bf4bff76604bc75c214bb2f3174b86fea84b6b3cc54b6a24814b62dbf44b3cfb964aef72714ae52d904a9d18b04a3793cc49d4a19249aa6efd497b2539497971f7490a157348dc2ce348d7016f48d6244c48b916214871088748554a584827a5e447e41fba47d145eb4768e364476695b3472f1f1d46c276fb469df156466710ac45e570f145c0774645846c29457286134566d901455665ca454a8f0c452a235e451d312b45178d90450e5f3c450c924944fc023744d3bb3144bc1bd7448df1814478554b444ca6ac44011c5c43ce69ec43a9446f439e8cbd
  | 6, 7 => 0x56b8adc2569dbf215672e7af55d024dc55b48776557ba2615545d1d35521783a551d74d4550abdec54d31b0054c4835754a151715485cacc546e32485451683c5448f617543736905415a57f53da739953d9e84553d94a1b539b2a715346aa805331882d530e651e52f0d9d752e5fe1d52d83cd952c6bb2f52c2bfe952bd9d575295d8ff5290449e5280ec5e51fe055951e7ed3f51dc04d051d9883e51c85018518c985250f3d63550f19bae50d2440450d1a3b450bd7cb6509ce30e509c294e4fba2a0c4fa8ae874fa780704fa25b594f845e224f6cd6a04f6ba8b54f4d4ca74ef6351e4eebbbf74e7817e84e4a13ce4e42eec64e11a42f4de7ae424d8f0461
  | 6, 8 => 0x625cb88c621bec0c6216db626201ed2761ca31216196a409616fc913615ffae861313ef86063640d6023d3335ff46bb55fce5da45fc9a70c5fbd69ea5fb4ab965f83559f5f71fac05f634dc05f61dfa05f3efd5b5e9562545e8554fb5e4136595e32b7215e1deb845dc0b3195da95a355d06d9565c6ec87d5c22b63d5be77e025b8cab0a5b6021595b4d110d5b419de15b25dbfe5b0f21b05b0b15e75abdb0d15a9fccc95a7fbe6f5a57b7e95a4832ac5a33ac8959ddaddf598f40cb5979cd845948ee2a592bda1e591381dd590c52185909452158ed80ff581235c857e06894579e8b145782090f577015745722f9d856e1c07356d28a0656d0823d56bf0661
  | 6, 9 => 0x6aafcc266a937e0a6a81d09969e439ed699eb8cf692d3cc668f336c768ee094768e433f768d60ea468c86fd568bc4c5e684f997568169b106814245667e171ee67e10417679b07cd6786be7d673a73c0672d878966c6b028668ea019667a2cdf6632b3ca662d86e86624cf2765e581fb65d63a9a65c3b99765acf12965a6801c6581a1616564cbee65489c2465342028652973c36518378f6514c2c464e0059964db10e764d0f8ff64cf1649649790ec648dba396486675a64806800646c6487646784596466d1c5643b9bd8641b4c3b6403955063a95cdc636fae2e6354f8426344cb6662de265e62d7517862ab791062787cae6274a7746269df1162697a54
  | 6, 10 => 0x75dda1ad75b1bfe57573f64175633516755be492750a9f4875033b5d74b27e20749da263745b56d673f63b11737be1037362fa85734368da729c434e7298c597729813e2722597be7207a96e7206a3bd71d8cc6171d8ab0471b691eb71acee28718a554a715b5fcd71571922714a734f70be493a7094df4c70778bd6705b80cb704b9525701b844b6ffbabf06fde726c6fc9baf06fbb97076f8047b06eb8a8d26ea524106e9bb4586e75901b6e6c5dd66e67fb316e3fd4996df5ac916defeb646def9f8d6dc875d86db828076da929486d622dac6d4c658e6c6352d66c5fd26a6bdd55766bda00cd6b8e682c6b748c796b324e146afdb1186aefb9616aed1725
  | 6, 11 => 0x7f86d2dd7f8405237f33bddd7eff31c87ec0d3d37ebf89e37e8958137e7129a27e5c28fa7e42c1317e26fd0f7e14bd517dfe098b7deddafc7de4a6ad7dce46727d92c6597d57f2b07d36d36a7d2293997cef36237ce4607a7ca897257c696c817c1be95c7c19c1247c0c76ca7c0231e97beb928d7bb4f0b37ba42f887ae098ff7abafbee7a9cfeb77a2ddffc7a0d9b967a0a3ac479fd4a7279dcfad579c8215079baccb27995a453791436eb78eaae9c78c8c11178a8a880788e6d497875334a7848c61c77d13a4977c9e2ae7785fd28775fc391773177ad7730f7cf7713dfa776dffcb6769216397683dd5a76611b7076305c4976178598760d33a87601fb9d
  | 6, 12 => 0x87b7621e87b2772887a82b518799548b878245b787613c02875c9fc48759805b8756ab2f87516d7e8747ac7087409c61871a62ca87085e3a86ee53f2863e7c9385f987dc85e951c685d58be585add12885a6dfa285a0a7a9859c4fc985972e5d8587a68e8560d341853821a185266f5f851dd44f84f622e584da54dc84bd147584a4658f84941dc184878b1884761aa28474fd3c8473b7e4846abfbb8427d92284234c9a83e6059783cd53da83b2c971833ea17782f9092982e5648582baf91f82b5cbb582b1dc9881f8d22381e036f7818f83b581831c85817f873f8115ff0681029ce380bf5fb2808bda1d8082700e807e0af68050d530802683fb7fd69ac6
  | 6, 13 => 0x91d02bb991b3ce5e9193c3f3918b802a9187ca979171fda3913376dd90f4a3c290dff35d905f544090573a0e90571a8c9022608290057e1c8f5b1dec8f3ea2128f2c0d788f2031308f1b5b5b8f124cd18ef934e88ef4e0b88eee96fb8ebfe1518e03bf888debe44a8db529bc8d827fa68d6ff02a8ce0feb48cc53a928c9327098c9211118c8869a88c66b7398c22ca0a8bcca44d8bbcd1228b7c04a28b772e2c8b6b33ab8b5515138b1eb0628b0dc3298af03ffe8a90f3578a8a9b558a71e7b58a579df08a3578b789e2b31789b7e9ab898adeee8959d6ee89536cfc8921a23c88d2eac988a54dd5888d19cd8884cad28865dea088659a438847cad287be8812
  | 6, 14 => 0x9d0188169ccb56669c978c519c3e1d799b718e509b6083609b5960639b47ae3f9b349b979b0878569af2fc579aafbc649a74c4299a6f9d909a5de2da9a494d309a2c86ee9a11fa26996f2f4d9941429c993d5a91992e5bd298feafcf98594b849838bfd6982a4e1d980facca97eb23e5979c8cb3978fe3ee974fb823974135d9973574c89728d2d0969ade589682e3a2967d50c89642163b9629fe6695eac19095aaf9f295a0b5119569885d956870619547e34b9545b3bd9526b55495256e2894e8850394e29013949861fc945f04c8945ed843944c28d9938889679387f313936636a19339a2d792e3794a92cfdff092c2a48992b3a862923b4d4391f0d73d
  | 6, 15 => 0xa6f02346a6d91a4fa6d8fdfaa6c7076da6a66fd7a68794fea66c5af9a659fc6ba64154b5a6402e78a60e9a5ba5dc3431a5a348c3a55b544aa52d92a2a52a9523a4d755d0a49d2f4ca48ad287a4764c64a46cdf88a40b7e37a3d3b762a3a2a797a34e9104a34c049aa2eb1af9a24a1842a22b9cf5a2090fe4a156ae7ea14033bda138dcc6a137312ea116c3ada109bfc6a0ebf3a6a0c0e1c5a05598a79fdcffbb9fc6456d9fac97f89f90bdbe9f5d440c9f550afc9f4c8d889f15bd259f0723329eccec0a9eb5cfe19eaceaa39ea34cdd9e94d19c9e7a808a9e6b7b5a9e687bc49e1faa109de4668c9d7d37fe9d7428089d704a089d6fc8f59d5ddd8e9d204a03
  | 6, 16 => 0xb0957fe3b07b80feb075012cb0651da6b050c236b04949e8b043c4f8b02b4f8bb01037e0b00776ebafe7dc87af8f5173af3bed2faef5f4e9aee7049faeaa6201ae7e3bb3ae5dec16ae208999ae064349ade5756fadd15b64ad66d2ccad5e3b4dad0ef62bad0896e6acf202e9acaad9c6ac5b59deac522b8aac44923cac3dd80eabb268eeaba6a522ab658fc4ab6263abab31f666ab2d3a89ab0c0567aaf28731aabbbd70aa9e0b5faa5c37d4aa4d5ccaaa1b1186a9f65c2ca9f38682a9c271cda9a1f8a8a8860ce2a863a2a5a84515efa812846aa7b9f158a7af5e17a7a02311a791a954a7876473a76714d6a7402b2ea73a148fa7264856a719dc19a71550b8
  | 6, 17 => 0xbc0d4457bc094b10bb9e01f2bb7f30e1bb678bc3bb3aff1fbb1d02e4baf6df54bae1668cbadc3664ba5e10acba07fc03b9f80dc2b9e5d7d3b9829e9cb9740067b92ad77cb91a9c7eb8d98466b8b6a6f7b8749894b80183a2b7ed4b8fb7eb4abdb7e9bb8ab7db88b2b7d870d8b7cd23a3b7588626b74203acb701372cb6149ba4b6043ba0b5a3c1b2b58cd43cb587f407b54050f3b532593cb5058be7b4f3c0b6b4b6ef26b4a5707ab47a33c7b4568036b4124c57b3d2d00eb38e569bb33b6ccfb2f9fbd7b2e55436b2d771ebb286e10cb2709512b2295eb9b1c3af1db1acf4cfb18b9d34b184f7d2b1702764b13bb3ffb1072594b0ee3b4bb0ea5dc2b0b3f24b
  | 6, 18 => 0xc8307ad7c7f0881dc7b73db4c7a76919c7838ac0c750d131c71c2625c709aed7c6afe9e5c6a71a0ec65c60ffc606effbc5de68a4c5d92ea2c5cbebe2c5938cacc58502a7c576836fc53a2607c51487c6c4cb4fdac4bce472c4573584c444b9b7c3dd8c8fc3dcc8edc3d57869c396b020c2e24138c2d4eaadc290f99bc2856a2fc19b8437c183ea12c1212a29c107291bc0d30d19c0bf7f6dc0a3bb4bc075be13c059f9f1c03e0ebdc009e08fc003e921bffae932bfd040cabf61896dbf17dff2bec5d55dbe934fb4be801c8dbe4b8b82be4b7f02be38daecbdd1b4cbbd9f050dbd83bb92bd747010bd1e8435bd15482fbcbad3a3bcb92f7fbc5ac6ffbc16e74e
  | 6, 19 => 0xd0ea94a7d069b8bfd046bf35d01d21abd0169b68cfeff665cfd43243cfb5886bcfa3731ccf9b9ebccf85801dcf57f0a4cf257720cf1cf4b7cf16ae3cceded41bceca8acbceb1a386cea0ddaece9abd74ce7d85b8ce2d2e4bcdfd96b0cdbf8c0bcd98333acd715336cd380d04cd03c5cbccd6a789cc77ec76cc5fb16fcc3a7a0ecc36a24ccc0eaa63cbf93cb1cbd6fda2cbd18687cbc2271acb6d6a53cb521ba7cb47619ecb31c3ebcb222afccb112c55cae630e3cabd5f0aca93750bca6ad76fca4b97b1c9ef455ec9ed3531c9dda500c9d7e03fc9c6a4fec9b252a3c99bd175c9973af8c90bced1c8f46d55c8d6c0e0c8ce6585c861adecc857506ec83637e1
  | 6, 20 => 0xd8f6c28dd8d34dc0d8af0c8ed8997d34d88dc970d84718c9d833f3e3d801cf71d7ecf578d7b29005d7b1e63cd7a547b1d7806947d775e161d75d32d1d7223ebad6e9fd1fd6e942bbd6cb0983d6c33523d694bbb3d66ee31ed65f36aad62dfe99d6265c0cd61aff2cd60b27c6d5c70b38d5c14047d5b9ce07d5add386d5abc77fd597b4eed5620d4dd46c1991d4556870d3cd7ec9d3ca4879d3988779d3976826d36e291dd32121c4d308298fd301a9bdd3011eefd2ed4bbbd2b9bc7bd2a19f05d29ce071d28779c3d27b0670d2534c70d229e40ed1d895e8d1d6cf94d1a36cc6d19883dbd1926dd6d17c0583d1729d00d1348cf6d123383dd0fec72ed0ef8261
  | 6, 21 => 0xe642d8d4e632b7aee613638ae6035631e5d07049e5c296c6e59f5a16e598f35be58a4e1ae56b5a3fe546899ce507d126e4c5bc9de367f5e0e33301d0e328c856e3120e08e29091b2e25fbd7fe257233ae2524ca5e235a5a9e21c3aa4e2044deee1f565bfe1e09a37e1df2c8ee1933521e12d3c39e11ef245e1091038e0c5837de077b685e0015e6edfe354ecdfb2d70adf580298df0a453fddee4a8cddc8c5fbddb835e9dd7a362cdd2e1100dcf20502dcde9eaedc94a494dc8c2deedc711ea0dc68c8a8dc4707abdc404a56dc331ca6dbf66e39dbd5f4c0db0cbae0db0ba4e8dafe01e9dac11fb9da59cc34da45ffc3d9984439d957c808d95670aed9392a2e
  | 6, 22 => 0xf0c74a18f09da33cf07894a5f037184ef02f1c02efeea7d8efeca372efe91a23efd04255efcc3f19efbc91e9efb9b847ef9e407fef9df425ef924ed6ee9e71f1ee5e2f18ee2db70dee086729edfae1cdedaed38ded1ce0b4ecf0a546ece57c22ece3ed54ecbb064becb21760ec993de7ec6e3cd0ec1fc9b0ebedbbdfebc34147eb763bedeb735b7feb6d7619eb44d4bdeb418217eb2e5504eb1ba3d8eb15121beb112028eaead4afea715d8cea58f01aea08e548e9eff5dce945fffbe9240345e908ee1ce8ee5800e8e2d05ee8d77177e8ac5fd4e8665065e8643945e7dc16d3e7d1d014e7aa6fc9e6dc491ce6d02c2ee6a3e1f4e689cb6ce669717ee65b3ebb
  | 6, 23 => 0xfa9b003afa407ab6fa2bfcc5f9f774b0f9e45b5af97d1e85f971c79ef945d08bf945cee0f9207843f8e35ce1f8ce71c0f895666df84de8d8f848e324f7e8d76ff794ffadf786a4aaf777e805f7759eb3f761b142f74188adf719df12f6f17fddf6d32e34f6561caff633852ff629cceaf62410b7f61e1f9cf5deb57bf5a82f9ff582fd0ff55a79e4f542b245f5392904f5170febf50128d5f4d767a7f4ba99def48d1ed8f45db161f3ff4591f3f93766f3b6fa7af38dfe05f38566fef32330cff3009d70f2ef1263f2ecd598f2cfde49f2a9ca3cf22f4635f208b645f1b56b7af16f0b5cf123be55f118a607f109a748f0fbb5f9f0e90fb2f0e30667f0defd91
  | 6, 24 => 0xffef6679ffe9bb3bffbed04cff6cf4caff63f199ff62afe9ff549f7cff34939efee8feb7febdea76fe94fe9dfe3526a8fe29f2fdfe1b79eefe08e54afdc28486fdb58106fd996371fd77a705fd47ac96fd12f81efcf7cf8afce9afccfcd77fedfccb5bb4fcc980e7fc24eccafc194883fbe3193ffb7326b3fb3bb51ffb30db26fb0411dcfaff73f6facbbf61fab43f51fab00132
  | 7, 0 => 0x107d60a21073d4a3106456270f1d4f220f13f97e0ee46b7e0eaedc2b0e9c72eb0e7f7e710e6bec110e239eb20df434990cfc97570cb26ec30c6db15d0c5108db0c1f0e000bbdcae60b8506bb0b657f9e0ad3837a0ac395b80ab417a50a4423ee0a376628092efea2090f95ba089f33cb086460ee084bb7c307fa652907ca88f7072cc772071e3dd906fc084b06edc88306ac1f16068b880006726a3205fd5b9805c16e280580a2f704d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503ce0a4503b9e4ca032f5274027df79d024753ff01ffb62501fc841c0143c50100fce9f100d2cec200bf5a2e00ab104000a9b6ee009da5a000472e2600276699
  | 7, 1 => 0x21bd913e216e0155216351582151742e20c46e742061d50f2050636b20426ff6203d2ca4203c839220349f492012dee12003e0221fe5ed231fd30aa21face0891e268b4a1dd1a5151dc4750a1d96888e1d5867f21d2c03951ca116c71c4d369a1babc2941b75ba961abf489a1ab8ea191a8c5d501a3bbaf118fbccf418723762184038d516be2ba416a993be1660a9ab1614266215ca65081502b3ab14d5f4d614ba503714b33fef148099ea145da40e13b45aae137a88fd1318f67213159a4e127bddfb12718a3412518a1a11fbf13d11f189ee11cf33d111bc967a1162bb26112e3d68110e5d161109cf3b10ba07d310a735d61095f667108d6dfb107e9cd9
  | 7, 2 => 0x30ad9865305e65283058c065302f7f7030062a9b2ff722cb2f7ab1342f3f17542e7477fe2e672da42e5ce8c32da2f9af2d15b2c82cec9af42c7a8afd2c100d5c2b832bec2b60b1d12b5fcebb2b5a38e42b3059cf2b2bdc5c2addca162ada44522ac462452aac4f872a9081922a7002102a0b016e29c0cf4729a703d029999734293ab39028f9ea3a28de943428d748e828b66c2d28a752cd2844556e27f476ae27bd9fd72783a8672777f9d2272b768926e9630d269d98d625f1c52f25449d5a2527789824fc49b024de8959246bb5092458c7552452cdc4243361de2427675d241d4e53241544ca241148c5233e2fb222e70b582284770822641004224712a0
  | 7, 3 => 0x41b38e97416bc30e40cf7f4240cad1fc405b27603fcbe0843faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dd6bb7c3d96b8da3d4cb3413ce5522f3c87552c3c7b566a3be403123bca0a203bb48dc83b4b41b53b2b78583b0c847d3ae7d0a73aca590b3a90ed8d3a2c9a1338ed93633899336d3882791f3800e7bd37f376e33751054e3728610b3726a6e3369da75035ee7aef35a0434c35847f2a3553c0033542839334ee3c5033cfe40333c0338b33ab47e9337bd49d33645858331a168c32f0feb8328c7aad3237c45431fb38f831e189b731d4a15631b123d5317830773155c7bc30da0ebd30cbe07c
  | 7, 4 => 0x5153fc53513ad29950ce331750ce27db50c8629350b4682e507949fc505828d05040efe9503c2a785004196a4fed32064eaf84f14e81372a4e0075444dbd02604d02db804cf333df4ce293504c7f67984c2c42b44c06b8254b4314be4a7891e54a3abaf44a1f669f49f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f330194871088748509f2348476cbe4844a42a47cd49bb47b89e9c4783ed2a4769b008470a126f46e268c946aad186468a39f04650251245dd3277455ae285453eb0fa45315ed0453133a9450e5f3c44fe51e3443626984421c37643839dd5437ad2c4435117054318d0d442d74538425fb333423d6f4541d1bbf6
  | 7, 5 => 0x6196a40961959945613ba4616104fc9760f571d2608d6d446059882c6058469f603a407f6013d73a600317915fa7d13f5f634dc05f4553865ee98ae25ea5d7675e32b7215e23e5ff5e099f4d5df407db5d583a295d1606c25cf912485c9d32895c64ad2c5c5f41475c5e339a5c49674a5c3e91185bfab1675b419de15acdc93c5ac0007d5aa1e07d5a9fccc95a57b7e95a2630c3598f40cb596a63ac595c1ae858f343c758c48c98584e7c465795b1c456e5014556b6aa0b56a42bcf566162e9565c8c9456447cf15637f07a55e5e1475597d1b05547b9d854ebfe0954d31b005404d90853d9c15753cb1d3b53c9293d52d4c1bf5283cb5c51f3fa1b51940cc7
  | 7, 6 => 0x765bb5537652ad3775a50a60758f9198753e177d75147bab75033b5d73f63b1173c9d6b4734110bf7333f1ae72e8feaf7298c5977220167d720dae277202970771c04099717442d67147ddb0709395f4704d82d86fe300196fde726c6f5bd5f76f2c12466f1dcb1d6e69b79a6e67fb316d7bfd536d2c97716c72d7106c1b06786bdd55766bd916aa6b528ff76b51130e6a7a24be6a108697698ccbd569312ed567e78b16679b07cd672bcafc6645b3a5662d86e866077b5565fdd91265ea6b2765cf800f65b1cc9d65440bea651431fe64de2bae648dba396424cfef6403955063f86b9f63e804d862ec02f962c48a1a62ab79106222d9da61e3275261ae9954
  | 7, 7 => 0x86304c0485a4aeb38583242f856bdd25854f24588533794e851cbea0850f19b084b43a9184a986b684941f5883cd53da83b40fc9831d3b79831a15d582859975823479d081e036f781c9af7b81752d298115ff0680a0c4e6804e352d800c08e37f29db1a7f1d799d7ed86a567ec4ae837e584d187df19bd27d9c6bf17d7db69f7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c30160c7c12c6ab7bbdec157ba446cd7b885a3e7b3afd9f7b301d977ae1cc027a3f5b7a7a3e34e079a3ccf5793b92217925775678ed8fab78e5caf778d5a2f578b717d978247a4177d13a4977c869c377a8227577a4d5ec7778a69a7733446677161f9976cdc738769f3080
  | 7, 8 => 0x99a208f7997ef51b9949cbf999330d2b98c0fff498bbfcc5983672d69831b2f19791fea4978f8c2397457b5b973aef199716e5d696d76d9f96a2744c95fd810195267c5e94f982ed94f7acee94f5682494f0857b94c9b8e994bb31c0945f04c893dd017f93d864889387f3139306df0193002bab92b3a8629274261d922d4f2d9224dfdb91201bea904ea41b900c538b8ffa387b8fcdd41e8f8d75078f8d1c798f8821bc8dc45a808d69d10f8ca504ad8c2ce74c8c2983ba8bbdd7668bbcd1228b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be88a54dd58865dea0884a1a7e88083ac287d0b47b871cce66871a62ca868fea9e8654e000
  | 7, 9 => 0xaa5c6920aa427bafa98c50e3a9578f43a94dc2fda9399454a9219e7ba8af8f5ca835d4b7a7e72ad3a77d2f0ea659fc6ba611b154a5bbe715a55b544aa547fd17a52eefeda52a9523a50cd2f3a4ce7f55a49b422ba45ad57fa3eb3e0ca3ad0387a39ebac3a33d1ad6a33b3f73a30dd66ea2f85a16a2daddbea2c412e4a291472fa264a4c8a2421a9da228bd1ea1e0e7dda1537116a13c7f5ea08bd44aa05598a79fa82ea49f58456f9f47bbb29f15bd259e7a808a9e5a405f9e0dbd169e0905099e0448249dcdfd5f9dc9e95c9d6fc8f59cd679fa9cc9eb919cb62c479c172ec79b13b0519afd85b69acb4d9c9ab8b7ce9a7eca539a2c86ee99eeea2499cf20bc
  | 7, 10 => 0xbc434c84bc2fca57bc2d8309bc1b571dbbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba72233dba259ff4ba07fc03b9fe2550b9cdc7a0b9586fefb8bf053ab8b91c13b8b0067bb7f033fdb7cd23a3b7760c77b756617ab74b3e38b74203acb6d677fbb6c4d658b665dce9b645ef01b6149ba4b511a1d5b4f3c0b6b43a8cbdb4368c92b38e569bb34a8473b32ec8b4b151fdb6b0d55eebb07b80feb01eb719b01037e0afa94676aec04cbbae9f33ceae9abaf8ae7dab5fae5dec16adeb8e97adbee75dad8192d2ad78ba00ad4d1a65ad0ef62bacfc9db3acfa5fb3ac522b8aac25c72dabd1ce00abadfb45ab083cc7aaca9169aabe9f12aab824efaaa2ac27
  | 7, 11 => 0xcdf37e53cd974070cd5739facd44cd80cc576b08cbd18687cbc63ce5cba5222acb54035dcb222afccb045f54cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572c927175ac9202378c85a12cdc8393e20c8261d77c74e1866c74069bcc730abb0c71353fdc6eb9d8dc5dfd410c5c1d921c54ce7a6c54bd80dc5475b0fc4cc410ec4421c25c40e18f6c3f5a761c3e0fed7c3dcc8edc3c4d2fec34a5386c32c5e84c3210f03c2605d6dc216fef1c200fca8c1eac250c1d46443c18aba8dc11f18b5c0913df2c0804dacc003e921bf8b44f0bf569422bf1e0518be855e35be713df6be38daecbdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bcdb9dfebca54e74
  | 7, 12 => 0xdd53a166dce8d6aedcccb1b4dcc7593ddcb6c5f8dcad4c27dcaa4c93dc657821dc2d1153dc07c560dbacb6aadbab524fdb44c7a0db399693db0cbae0dab80af6da86b7b4da3cd856da1fed82da1744e0d9a4faf1d9a2ad71d9984439d95670aed93dbef1d9042f2cd8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed89a3367d70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5c14047d5bfeeb8d5917888d541c232d5067746d4a036c4d3c8b82fd3976826d37a265ed3460116d2d8c274d2cbfd42d29d4c98d29ce071d24ada9dd1fce127d1f178f1d1729d00d14559c6d04b8feecfcea77fcfab6502cf14380ccec24d60ce5e7691ce1679b9cdffe65c
  | 7, 13 => 0xefe7f471efb9b847efa6e514ef9df425ef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedf56e48ed80b709ed66da21eced04d8ec993de7ec8750edebfb57f7ebedbbdfeb734685eb112028eae4bbcbeaddbe6fe9bd5441e909a3aee8f85e2ae8e3d4aae8b9b88ae8937318e792017be758e99fe6cbbc2ce6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e556502ce4bbaa12e4716d0fe3b8f07de334c597e2fe9ca0e2dc33e5e27d7739e26f020fe26bf825e235a5a9e1933521e17d8ef4e16a1d4de15485dbe1470e65e12d3c39e1077c27e0015e6edf033558deee27ecde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078
  | 7, 14 => 0xffe9bb3bffbd0a64ff9b4bc7ff7b92f2ff63f199fdb58106fd53b015fcf7cf8afcd77fedfc3620f5fc0d8537fbdf5e92fbb216adfb75c936fb643083fb579f69fb30db26facbbf61fa9f5b04fa42ca62fa2bfcc5fa0265aef9bc3353f978b0ddf9771726f91bc0fbf8f01c31f8e49492f8d00aecf85d6e15f7d55f41f78bea83f76d0a1af6e14eaef6dedd7af6a2d07af672b767f65560c0f62e76c6f5ef3d0af54dc236f5013eedf50128d5f48b452bf2f22f37f2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f2764df7f238b68ff226975ef2184e9af1ca359af101ad9ef0e60ae7f0cdc61bf050fcfcf03126f1f002dfd9efea776e
  | 8, 0 => 0xfacbbf61fa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597e12d3c39ddba8595d3c8b82fc730abb0c4cc410eb6149ba4b01037e0adbee75dabd1ce00aab824efa93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285450e5f3c437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e74108d6dfb106456270cb26ec3089f33cb
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000000fff0fff000000000f0fffff000000000f0f0fff000000000f0f0f0f0000000000ffffff0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff000000ff00000000ffffffff00000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa0000000055555555
  | 0, 2 => 0x55550000ffff00005555000055550000333333333333000033330000ffff000033330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff
  | 0, 3 => 0xff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa0000555555555555
  | 0, 4 => 0xf000f0f0f0f0f000f000f00ff00ff000f000f000f000f0000ffffffffffff0000ffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00
  | 0, 5 => 0x555555005555550055005500ff00ff005500550055005500333333003333330033003300ff00ff0033003300330033000f0f0f000f0f0f000f00ff000f00ff
  | 0, 6 => 0xff000000ff000000f0f0f000f0f0f000f000f0f0f0f0f000f000f000f000f000cccccc00cccccc00cc00cc00cc00cc00aaaaaa00aaaaaa00aa00aa00aa00aa
  | 0, 7 => 0x30303030303030300ffffff00ffffff00ffffff0000000000ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00ff00ff00000000
  | 0, 8 => 0xc0c0c0c0c0c0c0c0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0505555505055555050505050f0f0f0f05050505050505050303333303033333030303030f0f0f0f
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f000f0f0f000f0f00000f0f00000f00ff000f00ff000f000f00ff00ff000f000f000f000f000c0ccccc0c0ccccc
  | 0, 10 => 0xfff0fff000000000ff00ff00ff00ff00f0fffff0f0fffff0f0fffff000000000f0ff0f00f0ff0f00f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0ff0f0f0f0
  | 0, 11 => 0x15151515151515151313131313131313111155551111555511113333111133331111111155555555111111113333333311111111111111110fff0fff0fff0fff
  | 0, 12 => 0x33003300ff00ff00330033003300330030303030f0f0f0f030303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa22222222aaaaaaaa2222222222222222
  | 0, 13 => 0x33333333cccccccc3333333333ff33ff333333333333333333333333330033003333333330303030333333330000000033330000ffff00003333000033330000
  | 0, 14 => 0x44444444444444443f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc3333ffff3333ffff3333cccc3333cccc33333333ffffffff
  | 0, 15 => 0x555500005555000055005500ff00ff00550055005500550050505050f0f0f0f050505050505050504c4c4c4c4c4c4c4c4444cccc4444cccc44444444cccccccc
  | 1, 0 => 0x55555555ffffffff55555555aaaaaaaa5555555555ff55ff555555555555555555555555550055005555555550505050555555550000000055550000ffff0000
  | 1, 1 => 0x777777777777777766666666666666665f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ff55ff55ff55ff55aa55aa55aa55aa5555ffff5555ffff5555aaaa5555aaaa
  | 1, 2 => 0x99999999999999998888cccc8888cccc8888aaaa8888aaaa88888888888888888888888800000000888800008888000088008800880088008080808080808080
  | 1, 3 => 0xa8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0aaaaa0a0aaaaa0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a000
  | 1, 4 => 0xaa88aa88aa88aa88aa55aa55aa55aa55aa22aa22aa22aa22aa00aaaaaa00aaaaaa00aa00ff00ff00aa00aa00aa00aa00aa00aa0000000000aa000000aa000000
  | 1, 5 => 0xaaaaaaaa00000000aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa5555aaaa5555aaaa0000aaaa0000aaaa000000000000aaa0aaa0aaa0aaa0
  | 1, 6 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaa8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555aaaaaaaa0000aaaa
  | 1, 7 => 0xaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaa0000
  | 1, 8 => 0xb3b3b3b3b3b3b3b3afafafafafafafafafafafaf0f0f0f0fafafaaaaafafaaaaaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaffaaaaaaeeaaeeaaeeaaee
  | 1, 9 => 0xc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbaaaabbbbaaaabbbb3333bbbb3333
  | 1, 10 => 0xcc00cc00ff00ff00cc00cc00cc00cc00cc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0c0ccccc0c0ccccc0c0c0c0f0f0f0f0
  | 1, 11 => 0xcccc3333cccc3333cccc0000cccc0000cccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc33cc33cc33cc33cc00cccccc00cccc
  | 1, 12 => 0xccccccccc0c0c0c0cccccccc88888888cccccccc33333333cccccccc0000cccccccccccc00000000cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888
  | 1, 13 => 0xccccccccccffccffcccccccccccccccccccccccccccccc00cccccccccccc0000ccccccccccc0ccc0cccccccccc88cc88cccccccccc00cc00ccccccccc8c8c8c8
  | 1, 14 => 0xccffccffccffccffccffccff00ff00ffccffccccccffcccccceecceecceecceeccccffffccccffffccccffff0000ffffccccccccffffffffccccccccffffcccc
  | 1, 15 => 0xdddddddddddddddddddddddd55555555ddddccccddddccccdddd5555dddd5555d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcccccfcfcccc
  | 2, 0 => 0xececececccccccccececccccececcccceccceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaaaaaeaeaaaaaeaaaeaaaeaaaeaaae0e0e0e0e0e0e0e0
  | 2, 1 => 0xeecceecceecceecceecceecccccccccceecccccceecccccceeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaeeaaaaaaeeaaaaaaee00ee00ee00ee00ecececececececec
  | 2, 2 => 0xeeeeeeee00000000eeeeececeeeeececeeeeeaeaeeeeeaeaeeeecccceeeecccceeeecccccccccccceeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000
  | 2, 3 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeececececeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaa
  | 2, 4 => 0xf0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000fffffffff000f000ff00ff00f000f000f0f0f0f0f000f000f000f000f000f00000000000
  | 2, 5 => 0xf0f0e0e0f0f0e0e0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000fffffffff0f00000f0f0f0f0f0f00000f0f00000f0f0000000000000
  | 2, 6 => 0xf0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f0a0f0f0f0a0f0f0f000f0f0f000
  | 2, 7 => 0xf0ff00fff0ff00fff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f00000
  | 2, 8 => 0xf5f5f5f5f0f0f0f0f5f55555f5f55555f3f3f3f3f3f3f3f3f3f3f3f3f0f0f0f0f3f33333f3f33333f0fff0fff0fff0fff0fff0fff0f0f0f0f0fff0ff00ff00ff
  | 2, 9 => 0xfaf0f0f0faf0f0f0faaafaaafaaafaaafaaaaaaafaaaaaaafa00fa00fa00fa00f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5
  | 2, 10 => 0xfafaf0f0fafaf0f0fafaf0f0f0f0f0f0fafaeaeafafaeaeafafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000faf0faf0faf0faf0faf0faf0f0f0f0f0
  | 2, 11 => 0xfcf0f0f0fcf0f0f0fcccfcccfcccfcccfcccccccfcccccccfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaaaaaaaaafafafafa00000000
  | 2, 12 => 0xfcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcececfcfcececfcfcccccfcfcccccfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f0f0f0f0
  | 2, 13 => 0xfefefefefefefefefefefefef0f0f0f0fefeccccfefeccccfefeaaaafefeaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000
  | 2, 14 => 0xff00cc00ff00cc00ff00aa00ff00aa00ff008800ff008800ff0000ffff0000ffff000000ffffffffff000000ff00ff00ff000000ff000000ff00000000000000
  | 2, 15 => 0xff00ff00cc00cc00ff00ff00aa00aa00ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00fa00ff00fa00ff00f000ff00f000ff00ee00ff00ee00
  | 3, 0 => 0xff0f0f0fff0f0f0fff00ffffff00ffffff00ffffff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff000000ff00ff00f000f000
  | 3, 1 => 0xff55ff55ff00ff00ff555555ff555555ff33ff33ff33ff33ff33ff33ff00ff00ff333333ff333333ff0fff0fff0fff0fff0fff0fff00ff00ff0fff0f0f0f0f0f
  | 3, 2 => 0xffaaaaaaaaaaaaaaffaa0000ffaa0000ffa0ffa0ffa0ffa0ffa0ffa0ff00ff00ffa0ff00ffa0ff00ff88ff88ff88ff88ff88ff88ff00ff00ff55ff55ff55ff55
  | 3, 3 => 0xffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00ffaaaaaaffaaaaaa
  | 3, 4 => 0xffccffcc00000000ffccff00ffccff00ffccff00ff00ff00ffccccccffccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00
  | 3, 5 => 0xfff00000fff00000ffeeffeeffeeffeeffeeffeeff00ff00ffeeccccffeeccccffeeaaaaffeeaaaaffccffccffccffccffccffccff00ff00ffccffcccccccccc
  | 3, 6 => 0xfff0fff0ff00ff00fff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f8f0fff0f8f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0
  | 3, 7 => 0xfffcccccfffcccccfffafffafffafffafffafffaff00ff00fffafffaf0f0f0f0fffaaaaafffaaaaafff0fff0fff0fff0fff0fff0fff0ff00fff0fff0fff0f0f0
  | 3, 8 => 0xffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff00000000ffffffff000000000000fffcfffcfffcfffcfffcfffcff00ff00fffcfffcf0f0f0f0
  | 3, 9 => 0xffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ffffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ff000000
  | 3, 10 => 0xffffa000ffffa000ffff8888ffff8888ffff8888ffff0000ffff8800ffff8800ffff5555ffff5555ffff555555555555ffff3333ffff3333ffff333333333333
  | 3, 11 => 0xffffaaaafafaaaaaffffaaaaeeeeaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00ffffaa00ffff0000ffffa0a0ffffa0a0ffffa0a0ffff0000
  | 3, 12 => 0xffffc0c0ffffc0c0ffffc0c0ffff0000ffffc000ffffc000ffffaaaaffffaaaaffffaaaaffffaa00ffffaaaaffff0000ffffaaaaffaaaaaaffffaaaaff00aa00
  | 3, 13 => 0xffffccccffccccccffffccccff00cc00ffffccccfcfcccccffffcccceeeeccccffffccccccccccccffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 3, 14 => 0xffffeeeeccccccccffffeeeeaaaaaaaaffffeeee00000000ffffececffffececffffeaeaffffeaeaffffccccffffccccffffccccffffcc00ffffccccffff0000
  | 3, 15 => 0xfffff0f0ff00f000fffff0f0f0f0f0f0fffff0f000000000fffff000fffff000ffffeeeeffffeeeeffffeeeeffffccccffffeeeeffffaaaaffffeeeeffff0000
  | 4, 0 => 0xfffffcfcfffffcfcfffffcfcf0f0f0f0fffffafafffffafafffffafaf0f0f0f0fffff0f0fffff0f0fffff0f0fffff000fffff0f0ffff0000fffff0f0fff0f0f0
  | 4, 1 => 0xffffffaaff00ff00ffffff00ffffff00ffffff00fffff000ffffff00ffff0000ffffff00fff0ff00ffffff00ff00ff00ffffff00f0f0f000ffffff0000000000
  | 4, 2 => 0xffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff0ff00ff00fffffff0f0f0f0f0ffffffccffffffccffffffccff00ff00ffffffaaffffffaa
  | 4, 3 => 0xffffffff88888888ffffffff88008800ffffffff55555555ffffffff50505050ffffffff33333333ffffffff30303030ffffffff0f0f0f0fffffffff00ff00ff
  | 4, 4 => 0xffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffffaa00aa00ffffffffaa000000ffffffffa0a0a0a0ffffffffa0a00000ffffffffa000a000
  | 4, 5 => 0xfffffffff0000000ffffffffeeeeeeeeffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffcc000000ffffffffc0c0c0c0ffffffffc0c00000
  | 4, 6 => 0xfffffffffcfcfcfcfffffffffafafafafffffffff5f5f5f5fffffffff3f3f3f3fffffffff0f0f0f0fffffffff0f0f000fffffffff0f00000fffffffff000f000
  | 4, 7 => 0xfffffffffff0f0f0fffffffffff00000ffffffffffccffccffffffffffaaffaaffffffffff00ff00ffffffffff00f000ffffffffff008800ffffffffff000000
  | 4, 8 => 0xffffffffffffff00fffffffffffff0f0fffffffffffff000ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0fffffffffff0ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8cdf1780e337b9e33
  | 4, 0, 0 => 0x859ee78d3a4859ca6c9834794008ee337c9e34002337b9ca2d50008ee337c5e4400233781ca3a5000909ee4e8b54002167c5e04e9000909e04e8e94002327c9e460d239729834e91e5
  | 5, 0, 0 => 0x23b729b63b88450023b8cdca3a4ba5002428ede44e8e9500233728ee2ec015002428ee33790ee591a3b791ca4e8ee60023b8cdee728ba500216729833b89e500216781ca4e8e958ee33728ee2e864600216729833b88c5002428cdf22e8395001ca5f53a3b8ba50023b8cdca2e86e500233729ad3b8ba500238839984e8ee5
  | 5, 0, 1 => 0x23b8c9ca3b8ba5002427913a3b80150023b8cdf2791ca50023b825ca3b8ba58ee307293a3b8b56002167b9ca4e8b5500233729b72e86d500233729833a4b55002167f1f26e8ba500242829dd4e8ee50023b8cdca3b81650023b859f17913a500232729833b884591633729833b8ba60023b8cdca3b4ba58ee337293a3a4b56
  | 5, 0, 2 => 0x23b8cdca2106d58ee3378dca4e8ee600216729834e88e500216729253b8ba500216729834e89758ee348cdca3b8ba60023b8ccee2e82250023b4f4ee2e82250023b728ee2e80350023b899ca4e91950023b729b63b8b550021680db4550ee5002428cd832e81350023e7c9834e8ba58ce32729833b8ba600233728ee2e8015
  | 5, 0, 3 => 0x233791833b800500233899e260cee50023b8ccee088195002428eddd4e8ee5002418c1ca3b8ba50023b87dca4e91e5002167293a2e873500232729ba3b8ba500224729834e919500216839b1660ee50023b859f278d3a50023b8cdca3bcba500230729ba3b8ba5002428ede04e8ee50023b7296e3b8ba50021660d3a3b8ab5
  | 5, 0, 4 => 0x23b729b62e86d50022b7c1834e8ba50023b8cdca450ba591a3b7c9ca4e8ba60023180d83550ee5002427b9834e8ba50021680de46d0ee58ea33729833b8ba60023b8cde4728e95002428cdf260c8458ee33729483b8ba68ee33729393b8ba68ee338c1ca3a4ba600233805e460cee50023b8cdca2d46d5002428cde460c6d5
  | 5, 0, 5 => 0x21660d3a3b8885902327293a3b8ba60023f8edca3b8ba58ee33729453b8ba60023b8cdca46cba500233791ca3b8015002267299d4e91950023b8cdca3b8b758ee337c5ca4e8ba600232729832e86d5002428ee337c8ba58ce30791ca60cee68ee3378dca3b8b560023b8cdd3728ee58ee33729b13b8ba60023b8cdf03b8ba5
  | 5, 0, 6 => 0x23180de460cee50023b8cdca2e81b500216728ee2e856500230728ee2e825500242811e460cee50023b8cde0728ee500230791ca6e8ee590232729303b8ba68fe3b801ca3b8ba6002427c93a2e801500233729b73b8ba50023b8cde43b8aa50023b8cde43b82250023a729ba3b8ba50023b791ca3b8035002427f9e460cee5
  | 5, 0, 7 => 0x8ee33729793b8ba6002428cddf60cee500232839713b8ba58ee33728ee2e87b68ee337c9ca2e8b56002428ede14e8ee58ee337b9ca4e8ba6002165d13a3b8ba500238839e44e8ee58ee1c7293a3b8ba600233729c13b8ba50023b8cdca3b88450021660d3a2e871500233614ee2e822500242845f24e8ba50023b8cddd728ee5
  | 5, 0, 8 => 0x1834e8ee2e823500233895e460cee58ee337fdca3b8ba60021680df26d0ba58ee33791ca484ee60023b8cdca3b8b559163b7293a3b8ba6002428cde460cee500233805f260cba50023b8cded728ba50023b8cdc93b8ba5002164e8ee2e83c500233728ee2e8265002337c9832e8005002337e1833b8ba50022d7c1835a8ba5
  | 5, 0, 9 => 0x232729833b8ba5002337c9ca2e80158ee33791ca4dcee68e5ca60d3a3b8ba600233791ca6dcee50023b729b63b8ba5002338b5f060cba5002428ed3a2e81350021660d2c3b8ba58ee327293a3b8ba60022678983568ee50023b8cdca3b8b6500233729b93b8ba58ee337c9e47293a6001ca60d3a2e86f5002167c5e460d3a5
  | 5, 0, 10 => 0x242781834e8ee50023b8cdca460ee5002307c9ca6e8ba50022b729834e91850022d7c1a94e8ba5002427f9eb60cba591a3b8cde4728ee6001ca60cee2e80450023b8cdca590ba5002167c9e460d3050023b8cdf22e82250023b8cdca464ba50023b7c9ca2e8035002427f9f260cba58ee32729303b8ba600233729bd3b8ba5
  | 5, 0, 11 => 0x8ee3a7293a3b8ba600238839f24e8ba5002428edf24e88450023b8cdca3a0ba50023b8cdca660ee50023b8cdca2e86c50023180df260cba5001ca60d3a3b88650023b8cdca2e86d50023b8cde1728ee50023b8cdca478945002428ede44e86d50023b7913a3b800500216839e46c4ee50023b899e24e8ee5002167c9e360d3a5
  | 5, 0, 12 => 0x23b728e92e8035002428edf24e8b55002428cdf260cba591632729833b8ba60023b84dca3b8ba5002338b1f260cba50023b8cdca410ee500233728e92e80158ee30791ca4e8ee6002408cdca3b8ba500224789834e8ee500216729835251e58ce30729833a4ba60023b8cdca448ee500233851ca3b8ba58ee338c1ca3b8b56
  | 5, 0, 13 => 0x2333b8ba0880158ee33781ca4e8ee6002337c9ca6dcba5001ca3b8ba00c01500242829e44e8ee5002428cdeb60cba50023b729c03b8ba5002478cdc83b8ba500232791ca60cee58fe3b7293a3b8ba60023b831e44e8ee50023b8cce92e82250023b791ca6d8ee58ca30729833b8ba60023b8cdca2e813500238839a44e8ba5
  | 5, 0, 14 => 0x8ee337253a3b8ba68ee32729393b8ba6859ca60d754e91e60023b7c93a2e800500216839f26c4ba50023b7e13a3b8ba50023b8cdf2728845002306e8ee2e822591a3b8cdf2728ba60023b8cdca3b8bb50023b8cdca3b88350023b8cde47286d500233728ef2e80150023b3b8ba088035002267899d4e8ee5002468edc73b8ba5
  | 5, 0, 15 => 0x8ee33801ca3b8ba6001c460d3a3b8ba50022d729a94e918500216839b1690ba5002167293a364ba50023b8cdf2728b550021672983348ba50023b895e44e8ee5002428cdf2791835001ca6e8ee2e80650023b8cdca3b8ba5002428ede44e8ee5002428cd833b81650023b729bc3b8ba50023b7293d3b8ba50023b728ee2e8275
  | 5, 1, 0 => 0x1ca6dcee2e80350023b8cdca3a484500242829f24e8ba58ee33728ee2e86b60021e729834e91e5002327c9ca60cba50023b831f24e8ba50023b8cdca3b8855002428ede34e8ee50023b7c9ca6d8ba50023b8cdca3b8195001ca4e8ee2e83a5001ca60d3a394ba50023b8cdca550ee50023b8b5f04e8ba50023b8cdca468ee5
  | 5, 1, 1 => 0x2427f9dd60cee500242819f260cba50023b8cddf728ee5001ca60d3a3b8b158ee1a7293a3b8ba600233728ee2100150023b8ccba0881b50023b8cdca3acba59163b8cdca3b8ba6002428ede43b84f5002428edef4e8ba58ee3380de4728ee68ce247c9ca60cba600242829eb4e8ba50023b729b83b8ba5002336dcee2e8225
  | 5, 1, 2 => 0x23b8b1f24e8ba5902337293a3b8ba68ce30729833b8b568ee33729823b8ba68fe3a729833b8ba6002428edf14e8ba58ee338c9ca3b8ba60023b8ccee2102258ee307293a3a4ba60023b8cde4728ee50023b728ee2100358ee33825ca3b8ba60023b8cde23b8ba500216729832e87550023c8cdca3b8b550023b8cdca3a4b55
  | 5, 1, 3 => 0x23b8cde3728ee5002428edeb4e8ba50023b8ccee2d422500216751834e91e500232729b43b8ba50023b728ee2d4035002167c9e46d13a500242791833b80350023b8cdf2378ba5002428edf24e8ba500230729b43b8ba58ee33791ca600ee68fe3b729b13b8ba600233728ee2d40150023b729b63a4ba500230729ba3b8845
  | 5, 1, 4 => 0x23b8cdca3b8b458ee33728ee2e88268ee3a8cdca3b8ba600232728ee2e83950023b8cdef728ba5002167293a3b8a650023260cee2e8225002428cddd60cee50023b6d8ee2e82250023b8cdca420ba50021680db4590ba50021660cee2e8535002428cde43b8395001ca6d8ee2e80150023b8cdca3b8b9500233729853b8ba5
  | 5, 1, 5 => 0x23b728ba1b40350023e791834e8ee500233729b73b88450023b8cdd1728ba50023b8cdf1728ba5002317c9e460d3a5002428edf22e84f5002428cded60cba58ee3380df2728ba60023b8b5ca4e918500233728ba1b40158ee338c1e4728ee6002167f1e46e8ee50021660d3a37cba5859ca6c9833b8ba6002428edee4e8ba5
  | 5, 1, 6 => 0x23b8ddca39cba500230729ba2e86d58ee337c9ca4e8b56002408c9ca3b8ba5001ca60cee2e8505002167293a3b88a50023b8cdf2728ba590a337c9e460d3a6002428edf27913a50023180d83590ba58fe3b8cdca3b8ba60023b8ccba1b42258ee33835ca3b8ba60023b8d9ca3b8b35002428ed3a3b81658ee33728ee2e8076
  | 5, 1, 7 => 0x8ee337f1ca3b8ba68ee33809ca3b8ba60023b8cdca690ba5002427c9832e8035001ca60d343b8ba58ee358cdca3b8ba60023b8cdca3a8ba50023b8cdeb728ba58ee33729303b8ba60023d8cdca3a4ba50024283de44e8ee5
  | 6, 0, 0 => 0x226729834e8af1b5800859aa4e8d62e822600233859ca60d1a3b9800859e460d3a2a86d6002167c9e260d3a2e9800859ca6755a3b8ba60023b859ca4e8ee2d98008ee16801ca3b8ba6001ca4e8ee2e839039800859ca6d13a3b8ba60021660d3a360ba089800859ca60cee2e89c600216729b94e8ee2e9800859ca60d3a460d6600216791834e86d089800859ca4e9233b8ba6
  | 6, 0, 1 => 0x216729aa5dd3a2e9800859e47293a1b439600216729834e9192118008b6167c1834e8ba60023b8cdca3b8ba26d8009063b8cdca3b8ba6002167c9e4729834e9800859ca60cee314ba60023b831ca4e8ee2e9800859eb729832e84f60021672983568ba1b58008e1f2729834e8ba6002167f9e4729833b9800859ca60d6b4b8ba6002337f5ca60cee2e9800879ca60d3a3b8ba6
  | 6, 0, 2 => 0x216729b44c0ee2e9800859ca60d3a454ee60023b7297c4e8ee2e9800859ca6a53a3b8ba600233859ca60cee0658008edca4e8ba1b40e60023b8cdca3b8ba2d5800865ca60cee2e80e600216729835913a211800859f27293a2e80168ee16791ca4e9373b9c0090a33791833b8ba6002167c9834e884089800859e4729b74e8ee600233859ca60d543b98008b5ca60d3a460e36
  | 6, 0, 3 => 0x2167293a2e86d03180090a0a7293a3b8ba68ce1682dca4e8ee2e9c0090a0a70d3a3b8ba60021680daf60cee2e9800859eb791ca60d3a600216729834e8ee305800859f27293a21039600216831f260d3a2e980060d3a3b8220640e600216729a460cba13d800859ca6f53a3b8ba600216729834e9162e9800859ca60d3a328ba6002167c9ca6d9832e9800859ca60d3a3b8c06
  | 6, 0, 4 => 0x21660d5b3b89b089a34859ca60d3a3b8ba700238729a460d3a2e9800859ca6753a3b88460021672983488ee2e9800859ca60d3a444ee60023b859ca5913a2e9800859834e8ee2e82260023b8cdca3b8ba13d8008ee16728ee2104f600216775ca60d3a1b58008ee167c93a2e822600216811e4729833b98008ee167293a464ba600216729b45513a3b98008ee33728ee2e8b36
  | 6, 0, 5 => 0x216845f27293a2e9800859f276d834e8ba600216839c84e8ee2e9800859e4729835a8ee600216729834e8841b58008ee33729832e86d600216729784e8ee2e9a16729834e91e25059700216791ca691834e98000023b8cdca3a4ba500216729b060cee2e980085a0e4e8ee2e83e68ce16729833b8ba1adc00859ca60d3a3b85f6002167293a3b8c30c18008cde4729833b80e6
  | 6, 0, 6 => 0x216729834e91d2e9800859834c0ee2e82260021660d3a344ba089800859ca6e1833b8ba6001ca60d3a450ba039800859ca60d3a3bcba60021674d834e8ee1fd8008ee33791ca4e8ee6001f2729832e80e02d800859ca56cee26c3960023b859ca4e9183b9800859ca60d3a408ee6002167293a3b8ba0e5800859ca6e9803b8ba6002167298351cee2118007299e4e8ee2880e6
  | 6, 0, 7 => 0x23b859e17293a3b980086616729833b8ba600242775c360d3a3b980085a0e7c9e460d3a60023b8ce16728e92e98008ee167293a478946002427c9834e8ba039800859ca60d3a3e0ba68ce1680de4729833b9c00859cf60cee2e84c600216729834e8ee11980074dca60d3a3b80e6001f060d3a3b8ba0398008ce30729833b8ba600221729834e8ee2e9a30729834e8ee2e84f7
  | 6, 0, 8 => 0x233859832e82206d8008ee16728ee2d44f600216729834e8ee2758008ee16729984e8ee6002166e9213b8ba08980085a03791834a4ee600233859ca60ceb2e98008ee167293a2e86c600216729303b8ba0e5800859ca60d3a3b895600216769834e8ee2e980090a16791833b84f60021660d544e8ee0898008ca0e729833b8ba60023b859ca4e8ba1b580090616729803b8ba6
  | 6, 0, 9 => 0x23b8cdca5c4ee2e98008c5ca60d3a3b8ba6001f5791ca60d3a3b9800859e460d3a3b8b86001833b8ba13c22039800859e9791834e8ee600216729833a4ba13d800909c360d3a3b8846002167299d4e8ee2d58008ce1677dca60cee686a16729834e8ee2e9c00875ca60d3a3b88160021660d3a3b822065800859ca60d6b400ba6000008cdca3b8ba0056428ee037293a3b8ba7
  | 6, 0, 10 => 0x1ca3b8ba13c390398008ce16791ca60cee600216729833b88400d800859ca6d0ee2e84f6000008edca3b8ba00d400859ca60cee13c1660023b8b1ca4e8ee2e98008ee187293a3b8ba68ce16825ca60cee2e9c0085a147293a3b8ba6002388cdca60cee2e9800859ca4e8ee0e4196002167d1ca60d3a2e98008ce16789833b8ba600216729834e8b51b5800859ca5513a3b8396
  | 6, 0, 11 => 0x216729834bcee2e9800859ca6793a3b8a26002428edca4e8ee2e9800859d860d3a3b8ba6002428edc34e8ee2e9a33859ca60d823b8ba700216729834e88404d800791834e8ee0880e600216791ca60d3a3a58008ce16728ee2e801600216799834e8ee2e9800829ca4e8ee2e80e600233859833b8840898000023b8ccee2e822500216751834e8ee2e98008ee167293a448ee6
  | 6, 0, 12 => 0x1ca60d5a3b8ba0398008cdca60cee2e82160023b8cdca3b8de2e98008cde4729834ccee600216849ca5dd3a2e98008b2167c9834e8ba60023b859ca4e9043b9800859f2729832e80b6002167293a3a4ba005a3b8cdca4e8ee2e86d700216729834e90d2e9800791834e8ee2a80e6002167293a3b8ba129800902167293a3b8ba690a33729834e8ee2e9c00859f2791ca60c4f6
  | 6, 0, 13 => 0x231729835513a3b98008ee16728ee2e8036002167c1834e8ee2e9a3f859ca6c5833b8ba70023b895ca4e8ee2e98008edca5f0ee2e84f6002428cdf2729832e9800791ca4e8ee0e40e600216729a93b8ba13d800859e4729b44e8ee6000008c1ca6e8ee2e9400859ca504ee2e83960021672983540ee2e98008ce16728ee21039600216729833b8ba0d5800859ca60d3a450ba6
  | 6, 0, 14 => 0x1ca60d3a2e81b0398008ee164e8e92e822600233859f260cde2e9800859f2729b160cba600218859f27293a2e98008ee167293a2e8136001ca60d3a3b8bd0258008c1834e8ee2e822600216729834e8ee2dd800859ca60d3a3b8b060023b8ce163b8ba0898008cdca3b8ba0e438600242859f260d3a2e9a33859e472983600ee700216729834e8ee325800859d3729834e8ee6
  | 6, 0, 15 => 0x1dd729834e8ee039800859ca60d6c4e8ee600216729834e8ee31180090a167ad834e8ba600216779ca60d3a3b98008c1ca4e8ee2e839600230859ca6e8ee2e9800729834ecee2e80b60023b791ca5f13a3b9800859833b8ba13c22600216791ca6a53a3b9800859ca60d3a46cba6001ca4e8ee2e80e03180091e167213a3b8ba6002167299d4e9192e9800859ca60d3a32c606
  | 6, 1, 0 => 0x216791834e8ee0898008edca6d53a3b8ba600216829ca4e8ee2e9800729834e8ee2100e6002167297a4e8ee2e98008e1834e8ee2e822600228729834e8ee2e9800859fe7c9ca60cba6002164e8ba0e42206d8008edca6d97c3b8ba600216728ee2e84f0e580085a0e5c53a3b884600216729834e8ee16d800859ca67d3a3b8ba600216729832106d13da167c9ca60d3a478a27
  | 6, 1, 1 => 0x2167298d4e8ba199800859ca6c5a460cba6002387293a3b8ba0e5800859ca60cf82e84f60021672983568ee2e9800859e4729784e8ee600216729835ace72e98008593a3b8ba088016002167298353cee2e9800899ca60d3a3b8af6002167893a3b8ba0e5800859ca60d3a4606d600216791834e8ee2a980090a3b7c93a3b8ba6002167c9ca6dd3a2e98008cdca60d173b8ba6
  | 6, 1, 2 => 0x21660cee13c22065800859e0729834e8ee6002164e8ee21039089800859e4659834e8ee6002167299d4e8ba1b5800859ca60d3a2e85e600216729aa4e8d6211800859b660cee2e822600216729944e8ee2e9800859fe7adca60cba600216791ca4e8ee0e58008ee16728ba1b44f600216729834e91e2458008ee33728ee2e8af600233859ca60d082e9800729834e8ee2e8066
  | 6, 1, 3 => 0x219859e4729833b9800865ca60cee2e803600216729423b8ba0d180085a0371d833b8ba600216729834e8ba06d800859ca661834e86d6001cb60d3a3b8ba035800859ca6d8ee2e839600231729833b8ba13d800859ca60d3a44cba6002167293a3bcba005800729833b8d02e80e60023b7293a3b8ba0eda3b8ce03729833b8ba70023b7293a3b8ba039800859ce729833b8ba6
  | 6, 1, 4 => 0x216775ca60d3a3b980090ddc729834e8ee60023b859ca4e8ee2ed8008ee33729213b8ba600216729834e8ee189800859f2729835a8ba6001ca60d3a3b8b50398008ee33729c73b8ba600233859ca60cee2d180085a06729833b8ba60023b859ca4e8ee20da33859ca60cee2e8827002337c9ca60cba0398008ee16791ca4e86d6002167293a3b8ba0318008b5ca60d3a38cba6
  | 6, 1, 5 => 0x23b8cdca60cee2e98008ee337c9ca4e8ba60023b859f27293a21180090a3b791834e8ee6002167293a3b8ba19d800859f24e8de2e8396001833b8ba0880e02d800859ca60d3a4486d60023b8cdca56cee2e98008c5e4729834e8ee6002167299e3b8a213d800859ca60d3a4788f6002428edca3b8ba13d800859e260d3a3b8a26002167e5ca60d3a3b9800859ca65d834e8ee6
  | 6, 1, 6 => 0x216729834e9041b5800728ee2e8390380b60021674dca60cee13d8008ce18859ca3b8ba6002167c1833b8ba13da3385a037c9ca60cba7859fb7c9ca60d3a289c008edcb7293a3b8ba60024270d834e8ba1b58008b616729834e9186001c360d3a3b8ba001800859ca60d142e84f68ee33729834e8ee2d5c00859ca60d3a2e848600216729834e8ba055800859ca60d3a3b8846
  | 6, 1, 7 => 0x8ee167293a484e92e9c008ee33729c33b8ba60023b8cdca4dcee2e9800859ca60d3a06c19690a33791ca60d3a3b9c00859e4729834bcee60021680df260d292e980090a3b791ca4e8ee6000008cdca6dcee2e94008ce16745ca60cba6001ca5c93a3b8ba039a3b8cdca4e9293b8ba700242859f260cba13d8008ee337299e3b8ba600216729914e8ee2e9800729834e8e32e8076
  | 6, 1, 8 => 0x220729834e8ee2e9a3b8cdca4e8ee2e8847001f57c9ca60d3a2e98008edca6013a3b8ba60023b859ca4e8ee2e9a3f8ce16729833b8ba700233859832e86d089800859e4729834e914600216729834c0ee211a3385a0d729833b8ba700236859ca60cee2cd800859834e9082e822600242859834e8ee059800859ca60cf93b8ba68ce16729833b8ba01dc00859ca60cba1b4036
  | 6, 1, 9 => 0x2427c9ea60d3a2e9800859ca4e9082e839600216729894e8ee2e980090a167c9e460d3a600216729833b8c413d800859ed729834e8ba6002167c9834e8ba06d800859c960d3a3b8ba6002167c1e460d3a3b98008cdca60d683b8ba60023b859ca56cee26d800859ca60d3a31cba600216729833b8d02e98008ee337296b3b8ba6001ca3b8ba13c0e031800859ca60d3a438ba6
  | 6, 1, 10 => 0x8ee16801ca4e8ee2e9c00859ca6d1213b8ba600216829ca3b8ba13d800729833b88413c0e6001f260d3a2e822039800859ca60cee2e8436001ca60d3a464ba039800859ca60d3a3b8b5600237859ca60ce72e98008ce16729b73b8ba600216729ba484ee211800859834e8f32e81b600233859ca2e86d0e58008ee167c9ca4e8b568ee33729ba4e8ee2e9c008ce167c9ca60cba6
  | 6, 1, 11 => 0x242729833b8ba00d800859ca6793a3b8b560023b8cdca3b8e72e980091a3b8cdca3b8ba600226729833b8af13d800859ca60d3a250596002337c9ca60d332e9800859e460cee2a84f60021660cee2e82202da3b859ca4e9373a4ba78ce16729834c0ee2e9c00859e460cee13c2260023b859ca4c0ee2e9800729835913a2e80e6001e47293a3b80e031800859834e8ee2e8696
  | 6, 1, 12 => 0x8ee33728ee211400729834e9183b80e60021660d3a3b8ba051800859e4728ee13c396001e460d3a3b80e035800859ca60d3a3b8b66002428ede44e8ee2e980085a00729833b8ba60023b859ca5513a3b980090a3360cee2e8226001f27293a2e839039a418ee337293a3b8ba7002167c9ca6d13a2e98008cdca6dd333b8ba600233859eb729832e9800859f2729834e8166
  | 6, 1, 13 => 0x216729834e8ba0cd800859ca60d3a414ba6002188593a3b8ba089800859ca5c93a3b8ba60021678983568ee2e98008edca3b8ba13c0e60021660d6b33cba089800859f2689834e8ba600216729834e8ee18d80085a0a791ca4e8ee600216729aa4e8e92e9800899e260d3a3b8af68d633859ca60cee2e9c00859e47297a4e8ee600216728ee2e83902d8008ee167293a3b8196
  | 6, 1, 14 => 0x1ca60d3a47894039800859d160d3a2e82260022d729834e8ba1c180085a07729834b8ba60021660d3a378ba04d800859ca60cba13c1b600216791d360d3a3b9800859ca60d323b8ba600233859ca691832e98008ee337c9ca3b8ba6001ca6753a3b8ba03980085a0e5c53a2e86d60022f729834e8ee2e980090a33728ee2e8396002166c5833b8ba0898008ee167293a3b8856
  | 6, 1, 15 => 0x2167298350d3a2e9800859ca6c4ee2e8396001ca661834e8ee039800859ca60d3a2e82c6002167296b33cba0e5800859ca60d3a3b831600216729835553a3b9800859ca3b8ba13c0c60023b8ce0e728ee2e98008b5ca60ce32e84f6001ca60d3a2e86d039a33859fc729833b8ba70023b7c9ca5f13a2e980085a0e661714e8ee600216791ca60d5a3b9800859f2729a94e8ba6
  | 6, 2, 0 => 0x223729834e8ee2e9800859fe60cee2e82260022a729834e8ee2e98008f23b8cdca3b8ba60023b8cdca4e8e92e98008ee167293a3a484600216745ca4e8ba0e58008ede47293a3b80e600230729834e8ee21180085a0b7293a3b8ba600216775ca60cee13d800859fc60d293b8ba60023b8ce16728ee211800859ca60d3a470ee6859ca60d3a4789423dc008cdca60d583b8ba6
  | 6, 2, 1 => 0x216729834e91e399800859b74e8ee2e8226000008ee33728ee2d5400859ca60d644e8ba600216791ca4e8ee0318008b5e4729834e8e360021660d3a2102206d8008593a2e86d0e422600216729833b88413d800859ca6e9303b8ba6002167c9834e8ba089800002428cde460cee58ce16729833b8ba191c00859e4729834e81b600216729834e9192e9800729834e8ee2e8026
  | 6, 2, 2 => 0x238729834e8ee211a3b85a03791ca4e8ee700216729834e9183b9a24859f2729834e8ba700216791834e8ee0358008ee307293a3b8ba68ee338c1ca60cee2e9e46859e4729834e8ee7002167c9ca4e8ba0e5800859e260d3a3b884600216729835353a3b98008ee378cdca3b8ba6002167f9ca3b8ba0e5800859f2729784e8ba6001ca60d3a448ee039800729834e8ee2e8056
  | 6, 2, 3 => 0x2167293a3b8840058008ee33728ee2e80160021680db44a4ee2e98008ee164e8ba0881b60023b859ca4e8eb2e98008ee16728ee2e84f6002428ce16791833b98008cdca60cee2e851600216791834e8ee2258008ee33791ca60cee6001ca60d3a410ee039800859ca60d6b2e8766002167ad834e8ba089800859ca60d3a3b844600216729a95a8ee2e9800859ca6a93a2e8746
  | 6, 2, 4 => 0x216785ca60d3a3b98000023b729b63b8ba50023360cee2e8220398008ce16729833a4ba600216729834e91e251800859eb7293a2e839600219859f2729832e9800859ca60d3a3f0ee6002167f1ca6e8ee2e9800729833b8ba03803600216729833e8ba11d800859ca6753a3b8ba6002337293a3b8ba0058008ee33859ca3b8b5600216791834e9103b9800859f7729834e8ba6
  | 6, 2, 5 => 0x21660d293b8ba045800859ca60d5b26c6d6001ca60d3a2e813039800909c760d3a3b8ba60021672983591544e9800859a460d3a2e82260023b859e24e8ee2e98008f2167293a3b8b560023172983484ee2e9a3b8cdca5c53a3b8ba7001ca60d3a3b8af021800859ca6d9833b884600216729834e8ba1b580085a05729834b4ee60023b859ca4e8e92d5800859ca624ee2e84f6
  | 6, 2, 6 => 0x2317c9ca60d3a2e98008ee16791ca4e8ee60023b7293a3b8ba00d8008ee33899ca3b8ba600233859ca60cee059a388cdca60d3a3b8ba70023b8cdca478ee2e98008ee387293a3b8ba600216729833b8b513d800859ca661834e8ee6000008c9ca60cee2e9400859f260d3a088196002167298351cee2e9800859835a8ee2e822600216729834e8ba1b180089dca60d3a3b8ba6
  | 6, 2, 7 => 0x859ca60d5b520ee2e9c00859f260d3a37884600216825ca60cee2e9800859ca4e8ee2e82b6002167296a3b8ba0e5800859ca60d3a3d4ba600216729a44e8ba0e5800728ee2e80e0300b60023b8cd3a3b8ba089800859ca6653a3b8ba60023b8593a3b8840898008f9ca60d3a3b8ba6002428edf260d3a2e98008cdca3b8ba0e40e600216729834e8e82e98008ce16729b43b8ba6
  | 6, 2, 8 => 0x2167293a3b8b5005800859f2729834bcba6002167c9ca6793a28980090a3b7c9ca4e8ba600230729ba4e8ee2e98008ca16729833b8ba600216749ca60d3a3b98008edca4e8ee2e821600216729834e9123b98008ce2b729833b8ba60023b859ca6d8ee2e9800859ca60cee2e84d600216729834c0ba1b58008ce167c9e472983690a3372983484ee2e9c00859ca60cee2e8406
  | 6, 2, 9 => 0x23b7297c4e8e92e9800859ca60d3a1b419600216729a94e8e92e9800859ca60d3a410ee6002167298f4e8ee211800859ca60d3a2946d600216729ba484ba1b58008ee33728ee3a4ba600216729ab60d3a3b980091e3b8cdca3b8ba600216729835513a1b5800729833b8840380b60024270d834e8ee2e98008ee337297c3b8ba690a337c9ca60d3a2e9c008ce16729a93b8ba6
  | 6, 2, 10 => 0x23b8cde4728ee2e9800839714e8ee2e80e6002167f1e460d3a3b980085a034a4ee2e839600233891ca60cee2e9800859f274dca60d3a6002167c9f060d3a2e98008ee1f7293a3b8ba60023b859f24e8de2e9800729832e86d13c0e600216729835b53a2e98008ee33728ee38cba600226859ca60d3a465800899dc729834e8ee60022b729834e8e32e9800859ca60d3a3f4846
  | 6, 2, 11 => 0x23b859ca4e8ee2e5800859ca60d3a42084600216729854e8ee2e98008edca3b8ba0380b60023b859e37293a3b9800859d560d3a3b8ba600216729834e8ba04da348ce16729833b8ba70021660d3a3b8a40898008ee164e8ee2d422600233859833b8ba089800859f6729834e8ee600216729834e91e2b180085a0e6bd3a3b8ba60021660d3d3b8ba089800859ca60cee2e8036
  | 6, 2, 12 => 0x2167edca60d3a2518008ce16728ee2e83960021672983590ba13d8007293a3b8ba28c0e6001e4729834e86d03980090a167913a3b8396001ca60d333b8ba00d800859ca60d6e3b8ba6002167c9832e84f089800859ca60d3a2e8966001f27293a2e80e0318008ce16729832106d6000008ee33728ba1b5400859ca60d192e84f600216729834e8ba105800859834e8e92e8226
  | 6, 2, 13 => 0x2167c9ca2e84f0e58007c9834e8ba0380d60021660d3a3b8aa059800859834e8ee2e81760023b7293a45cee2e98004e8ee2e8390880e6002167293a3a4ba0e5800859b44e8ee2e8226001ca5f13a3b8ba005800859e260d3a464ba60021660d3a3b822059800729aa4e8d62e80e600216729bb60d3a3b9800859ca3b8ba0300b60023360d333b8ba089800859ca60cee2e8656
  | 6, 2, 14 => 0x21f859ca60d3a4798008ee33859ca2e86d6002167c9834e8ba1c9800859f060d6a3b8ba6002167293a3b839059800859f2791834e82260023b859ca4e9082e98008cdca4ccee2e839600216791ca60d3a465a33859f2729832e8a2700216829f27293a2e98007c9ca60d3a2100e60021672983460ee13d8008c60360d293b8ba60023b7293a3b8ba03180085a0a7f9ca3b8ba6
  | 6, 2, 15 => 0x2167c9ca60d5a2e98008ce1660cee088196002167299d3b8ba13d80090a16775834e8ee600216745834e8ba04da468edca60d3a3b8ba700216791af60d3a3b9800899f2729834e8af600216729834e8e42e98008cdca60cee2e80b600216729833b88402d8008c1ca60d3a2e86d6002167c9e460d3a2a9a4690a33729833b8ba700216729834e8ee0bd800859e4729835913a6
  | 6, 3, 0 => 0x2167299860cee13d800859e26753a3b8ba600216729834e90a3b980085a0e5c53a3b8ba600216729834e8f42e980085a0a7adca4e8ba6002338c5ca60cee2e9800859ca60cba1b44f60021660d3a3b8bf065800859f2791ca4e839600216729834789413d800859ca62d834e8ba6002337298460cee2e980090a33729833b88460023b5f13a3b8ba089800859a94e8ee2e8226
  | 6, 3, 1 => 0x1ca60d5b3b89b039800859e260d3a2e86d60023b859ca4e4ee2e9a3b8cdca71d3a3b8ba700233729834e0ee2e980090a3b7213a3b8ba6002167293a3b8c00e5800859ca6c5833b88460023b859e4728ee13d800862167293a3b8846001ca60d3a3b8ba039800859ca60d3a2e87a600216729835accf2118008edf27293a2e80e600219729833b8ba1398008ee167bdca4e8ba6
  | 6, 3, 2 => 0x238729834e8ba1b5a167edca60d774e8ba7002167293a3b8c10e5800729834e8ee2f00e6002167298354d3a3b9800729835cd3a3b8ba600216745ca60d3a211800859ca60d3a42cee6002167298358d3a2e9800002428cdf260cba500216791ca6753a3b9800859ca60d3a2e87960023b859ca3b8ba02d800859f7791ca60d3a68ce1672983520ee2e9c00909834e8ee2e8246
  | 6, 3, 3 => 0x216729404e8ee2e98008edca6053a3b8ba6002167edca60d3a2b18008e1ca661834e8ee600216729834e8ee20d800859fe775ca60cee6002167298333cba0fd800859ca60d3a360ba600233859ca678ee2898008c5ca6d13a3b8ba6002428ee33728ee2e9800859ca4e8ee2e8a3600216791ca60d3a1b580085a067c9ca60cba6002187293a3b8ba0e1800859f27293a2e80c6
  | 6, 3, 4 => 0x2167c9834e8ba0358008ee167296b33cba600216729a04e8ee2e98008593a3b8ba0e422600233859ca60d142e9a46859f2729834e8ba7002428edca4e8e92e9800859ca60d3a3b8bb6002167293a2e86d005800859ca6a93a358ba6002167c9dd729834e980085a0e5c5303b8ba68ee33729834e8ee2e9c00859ca60d123b84f60021660d3a2106d089800729834e9243b8ba6
  | 6, 3, 5 => 0x23b859f17293a2e980090a33859f260cba60021672983410ee13d800859ca4e8841b4396002167c9c660d3a2e9800859f2729834e88460023b8cdf2729832e98008ce1674dca60cee68ce16729b160cee2e9c008ce167c1833b8ba60023b859ca6c4ee2e9800859ca6d9832e86d60024270d833b8ba13d800859fe729833b88468ee1680df27293a2e9c00729834c0ee2e80e6
  | 6, 3, 6 => 0x90a30729834e8ee2e9c00861ca4e8ee2e8016001ca60d3a3b8ba15d800729834e8f02e80e600216729834e91e2c98008661660cee2e8226001ca60d3a4acee2e9800729ba484ee2e80e6002167addd729834e9a3b859ca4e8ee2e8077001ca60d544e8ee039800859f260d3a440ba600233859ca60cee2dd8008cdca6dd3a3b8ba600216729b74e8ee2118008ee16745ca4e8ba6
  | 6, 3, 7 => 0x2167293a3b8ba081a33859ca60d453b8ba70022d729835a8e32e9800859ca60cba13c1360023b859fe728ee2e98008cdca60d373b8ba6002167adca60d3a211800909e470d834e8ee60021660d3a3b89d089a3b859ca4e9213b8b5700233859ca60d1b2e9800859834e8ee25422600233728ee2e80e031800859ca4e8ee2e82e6001ca60d3a3b8190398008ee164e8ba1b4226
  | 6, 3, 8 => 0x216729834e8da211800729832e86d0380b600216729a360d3a2e9800859ca60d5b3b89b60021680d833b8ba155800859ca60d464e8ee600216729ba3b8ba161800859ca60d3a3b8ba60023160d3a3b8ba0898008fe16729833b8ba6002167298a3b8ba12580086616728ee2e8396002427293a3b8ba0058008ee167c9ca4e8ba6002167298356cee2358008ee33729aa3b8ba6
  | 6, 3, 9 => 0x2167c1a94e8ee2e9800859ca60d6a3b88460022d7a9ca60d3a2e98008ce16791833b822600216729a460d3a211a3b859ca4e9303b8ba70021683dca4e8ee2e98008f6167293a3a4ba60023385a0a728ee2e98008cdca60cee2100e6002167299e4e8ee22d800859ca60d3a3b8bc6859ca60d3a478941b5c008593a3b839088196001ca60d3a3b8ba151800859e4729833b8036
  | 6, 3, 10 => 0x216729834c0ee2e9800859ca60d3a344ba600216729834e9062e9800859e4715834e8ee6002166793a3b8a208980090a3b4e8ee2e82268ee167293a4dcee2d5c00859f260d3a448de600216729833b8ba0498008ee167adca4e8ba600233899ca60cee2bd800859ca679764e8ee600233859e460cee2a9800859e4729834e8136002167c9ca60d3a2d58008c5ca4e8ee2e8396
  | 6, 3, 11 => 0x23b8ce03728ee2e9800859ca60d3a2e85a60023b8cdca3b8ba039800859d160d3a2e86860021660d3a450ba0898008edca4ed3a3b8ba600216729ac60d3a2e98008cd833b8ba088216002167e9ca60d3a2e9800859ca60d5b3b8b36002167298c4e8ba1b5800859ca6fd834e8ba60023b859ca4e8ea2e9800859ca60d3a468ee600233859e4728ee0e58008ee337293a3b8846
  | 6, 3, 12 => 0x216729834e8f02e9800859ca60d3a3b8a560021660d3a3b8b00898008edca4e8e92e80e600233859ca60cba06d800859ca6e9213b8ba68ee16809ca4e8ee2e9c0085a0e5c4ee2e84f60023b859ca5a8ee2e9800859f3729834e8ee600242771834e8ee2e98008ee16729a44e8ba60021674d834e8ee059800859ca60d544e8ee60021674d834e8ee089800859fc7c9834e8ba6
  | 6, 3, 13 => 0x21674dca4e8ee0e5800859ca60d3a3b8856002167c13a3b8ba0e5800859ca60d3a2e85c6002167c9ca60d322e980060d3a2e82206c0e6001ca60cee2e84f0398008ce16728ee2e80c6002338b5ca60ce32e9a3b8ce0e7293a3b8ba70021680d834a4ee211800859ca6953a3b8ba60021660d3a3b8be2e9800859ca4e9142e839600216729834e8ee065a3b859fc7293a3b8ba7
  | 6, 3, 14 => 0x2428cde460d3a3b9800859ca60cba1b40b60000090a3b7913a3b963b859ca4e8ee2e864700216839e45c53a3b980090616729213b8ba6001e260d3a3b8ba039800859e4729831b44f600216729834e8fb3b98008e20e5c53a3b8ba6002167c9ca60d554e980090a167c93a2e839600233859dd729833b98004e8ee2e8220380c60023b859ca4e8ba1b9800859ca6b53a3b8ba6
  | 6, 3, 15 => 0x2167298860cee2e9800859ca60d3a40cee6859ca60d3a3b8ba1adc0090a33729832e86d600233729833b8ba0018008ee1680d293b8ba60023b8cdca3b8d62e9800791ca60d3a3b80e687216729834e8ee2e9c00858ee2e84f0e422600216729834e8ee1758008ee337293a3b8b560021672983504ee2e98008ce16729833b884600216729aa358ba13d8000023b8cdca3b8ba5
  | 6, 4, 0 => 0x2167c9af60d3a2e98008b5ca60d3a45cba600233729833b8ba0e1800859f2729832104f6001ca4e8ee2e80e0058008ee167b9ca4e8ba600216729a94e8d62e98008ee33729c83b8ba6002168293a3b8ba08980060d3a3b8840880e600216729834e8e9211800859ca60d663b8ba6002408c5ca4e8ee2e98008ee33729833a4ba600216729ba4dcee2e9800859ca5ed3a3b8ba6
  | 6, 4, 1 => 0x2428ee167913a3b98008b5ca6a53a38cba68ce16729835e4ee2e9c007293a3b8840e40e600216791ca6a93a359800859ca6d13a3b88460021660d5a3b8ba089a3b8cde4729834e8ee7002167293a358ba0a9800859ca6c5832e86d600218859ca4e8ba1b5800729b660cee2e80e68ce16729833b8ba1edc00899834e8ee2bc22600233729834ccee2118008ce01729833b8ba6
  | 6, 4, 2 => 0x23b4e8ee2e8220398008ee167293a3a4ba600217859e460d3a3b98008ce16725833b8ba60021680dca6d0ee2e9800899ca4e8ee2bc396002167293a3b8bb005800859e44e8ee2a839600230729834e8ee2e9800859f2729834e918600216729904e8ee1f580090616729373b8ba60023b8cdca600ee2e98008ee33859ca3b8ba6002167913a3b839089800859ca6c59860cee6
  | 6, 4, 3 => 0x233729833b8ba005800859834e8ba0881b600216729834c4ee2e9800859ca4e8ee308ba6002167c9ca6753a2e98007c9834e8de2e80e600216729834e8eb2e9a45859ca60d3a3b8ba700216729833b8ba13d800859ca4e8ee2e84b600216729835ad3a4118008ee167293a3b4ba60023b859f2728ba13d8008edca6d93a3b8ba6002167295a3b8ba0e58008ce167b5ca60cba6
  | 6, 4, 4 => 0x216729834e8e92d580085d834e8ee2e82160021672983528ee2e9a33859e472983484ee78ce16729b44e8ee2e9c008edca4e8ee2e84e6002164e8ee2e8220318008b5834e8e32e82260023b7297c4e8ee211800859df729834e8ee60023b859ca4e8ee059800859ca6a53a3b8846002167f9ca60cba1b58008ce16729833b8b560023b8cdca4ccee2e98008c9ca60d3a3b8ba6
  | 6, 4, 5 => 0x2167298e60d3a3b98008edca60cee2e80368ce167c9e4729834e9c008b5ca4e8e32e83960023b859f2791ca4e9a428edca4e9213b8ba700216729835ad0433d8008e1ca60d3a3b8ba600230729834a4ee2e98008fe38729833b8ba600216729834f0ee2e9800859ca4e8ba0e41b600216775834e8ee089800859f27299860d3a600216789834e8ee2e9800859ca6dd3a2e86d6
  | 6, 4, 6 => 0x91e3b8cdca4e8ee2e9c0090a1660d3a2e813600216729834e8ba07180085a0f791ca4e8ee600216729835a9183b98008c1ca6e9213b8ba600216775ca4e8ee0e5800859f2791834e9296002167298356d3a421a32859ca60d3a3b8ba700216731ca4e8ee2e9800859ca4e8ee2e801600232729834c0ee2e9800859834e8ee2102260023b8cd833b8ba089800859e4729834e8ee6
  | 6, 4, 7 => 0x2427c9c360d3a2e9800859834e82206c19600216729833b84f0658008c1ca6e9833b8ba6001ca60d3a420ba039800859fa789834e8ba6002167293a3b8840e5800909fe729833b8ba6002427f9c360cee2e98008ee33728ee2e8396002447a9ca60d3a2e9800859ca6d9833b8ba60021672983550ee13d800859ca6e9793b8ba6002167c9ca60d3a449a16729834e91e250847
  | 6, 4, 8 => 0x23385a0b728ee2e9800859ca6919860d3a68ca16729834c0ee2e9c00859ca4e8ee2e87e6001ca6113a3b8ba0318008ee164e8ee2e822690a3b7293a4dcee2e9c00859ca60d6a2e86d6002167c9ca60d3a4118008ee33728ee2e8aa60023b7297c4e8ee2d580091e33729833b8ba60021680d83591292e9800859e4729834c0ee60023b8cdca3b8ba0898008cdca60cba1b40e6
  | 6, 4, 9 => 0x233859f260cba089800909eb70d834e8ba6002167d9f2729834e9800859e4729ba484ee600233859ca60d192e98008ee337293a2e86d60023b859ca4e8841b58008ce19729833b8ba600219859ca60cee211800859f2729832e803600242791dc60d3a3b9800859f260d3a378ba6001ca4e8ee35cba039800859ca60d3a2e87860023b8cdca3b8ba251800859e460d3a450aa6
  | 6, 4, 10 => 0x91a33859e4729833b9c008ce167c9ca2e8396002167298f4e8ee2e9800859f060d3a358ba600231729834e8ee211800859ca60d5b400ee600216729834e8ee2e5800859ca484ee2e82560023b859ca4e8ef2e9800729833b8ba0380b60021678dca60d3a3b9800859ca4e8f63b8ba6001e4729833b84f039800859834e8ee2d422600216845ca4e8ee2e98008ce1672983590ba6
  | 6, 4, 11 => 0x91a428edca4e8ee2e9c0085a0e6c5713b8ba6000008ee33791ca3b9400859d6729834e91e60023180dca60cee2e98008ee19859ca3b8ba600216729835753a2e9800859e560d3a3b8ba6002167293a3b8b50e58008ce1672983460ee68ee167c9ca4e8ba289c0085a0360d292e86d600216729833b8ba1498008ee338c1ca3b8ba600216729834e8fd2e9800859ca60d3a3b81a6
  | 6, 4, 12 => 0x21672983510ba1b58008ce167299d3b8ba6002167298c4e8ee2e9800729b160cee2e80e60021660d3a3c8ee2e98008ee164e8ee08819691630729834e8ee2e9c00861ca4e8ee2e80e600230729833b8ba13d8008b5f060d3a38cba6001ca60d6b33cba039800859ca60d3a41cba60021672983524ee2e9800859ca4e8f72e832600216729b45913a2e9800859ca60d3a4789f6
  | 6, 4, 13 => 0x23b859ca4e8b51b5a338c5ca60d3a3b8ba7002167298356d0826d800859f97c1834e8ee600233859ca60cba1b58008ee317293a3b8ba60021660d3e3b8ba075800745ca60d3a2e80e600233859ca60d1e25180090a16791834e86d600216729834e9082e9800859e460d3a3b80060023b859ca3a4ba13d80089a16789834e8ee6002428edca4e8ee2118008e9ca60d3a3b8ba6
  | 6, 4, 14 => 0x23b8cdca3b8ba00d8008edca3b8ba13c4e6002167c1834e8ee211800859ec729834e8ba600216791834e8ee06580085a01791834e8ee6001834e8ba1b422039800859ca61d833b8ba690a3380dca60cee2e9c008ce167299860cee600216841ca5d93a3b9800859832e84f0881b600216729834e91421180090a3371d833b8ba600216729833b8c61158008e20e7293a3b8ba6
  | 6, 4, 15 => 0x23b859e47293a3a58008cdca60d332e86d6001fe729833b8ba039800859ca60d654e8ba600216789833b8ba13d80090a337c9834e8ba600242859f260d3a211800859ca4e8ee35cba60000090a3b7c93a2e94008c1e4729834e8ee600216839f25c53a2e98008ce16729833a0ba60022672983568ee2bda3b859ca5213a3b8ba78ee167293a4e4ee2e9c008ee33859e4728ee6
  | 6, 5, 0 => 0x216791ca60cee13d800859ca6a53a460ee6001ca6dd3a3b8ba0398008ee087293a3b8ba6002338b1ca60cee2e98007293a2e86d0e40e690a3b8cdca4e8ee2e9c00859ca6d13a2e86d6859ca60d3a3b8ba209e3a859ca60d3a3b8ba700238729833b8ba13d8007c9ca60d3a2e80e6002167bdca60d3a2e9800859ca4e8ee2882d6002167298357cee2e9800859ca60d3a1b4166
  | 6, 5, 1 => 0x23b859f04e8ee2e9800859ca60d563b8ba60021660d644e8ba089800859ca3b8ba13c0160023b859ca4e9142e9800859833b88413c2260021672983580ee2e9800859ca60cee2e80b6001ca4e8ee2100e0318008ce1672983448ee600216791834e82206d800859e4729834c4ee600216729834e4ee2e9800909c860d3a3b8ba60021660d3a464ba089800859ca60d3a3b8b46
  | 6, 5, 2 => 0x23d8ee33728ee2e98007adca60d3a2e80e6002428ee167c93a2e9a30859e4729834e8ee7002167293a464ba0e58008ee33728ee2e86d68ee1678dca4e8ee2d5c00859ca60d3a3b8616002428edca4e8ee2d5800859e4789834e8ee68ee337c9ca60d3a2e9c0085a0a775ca4e8ee6002428cdca60cee2e98008ee1674dca4e8ee68ee16729b14e8ee2e9c0090a3370d833b8ba6
  | 6, 5, 3 => 0x216829ca4e8ee2118008ee33728ee2e8a2600216729835accf2e9800859f260d624e8ba60021660d3a460ee089800859ca5913a2e83960021684dca60cee2e98008edca5f13a2e86d6002166193a3b8ba07d8008ee167293a3b8b7600216729a94e8ba1b5800859ca3b88413c39600238791ca60d3a3b9800859ca60d483b87b6002167c93a2e8390898008ce1672983410ee6
  | 6, 5, 4 => 0x2167293a460ee0e58008ce16729832e813600216729833b8ba0a5800729a460d3a2e80e68ee16729454e8ee2e9c008599d4e8ee2e822600216745ca60d3a2e9800859f1729834e8ba600233729b760cee2e98008ee163b8ba13c22600216791ca4e8ee00580085a0e691714e8ba600216729b160cee2e98008ce25729833b8ba600218859ca4e8ee2e980085e167c9834e8ba6
  | 6, 5, 5 => 0x216729c060cee2e9800859fe729833b8ba60023b7293a3b884039800899ca60d3a45cee600216661834e8ee089800859ca60d452e86460021675d834e8ee2e9a3f859ca60d3a3b8ba70021660d3a2e86d08980085a0c791834e8ee60021660d3a47894089a428cdca60d803b8ba7001ca60d6a3b8ba039800859e4729b660cee6002167c983378ba13d800859ca60d5a3b8846
  | 6, 5, 6 => 0x22d729834e8e3211800859f2791834e8de60023b729a74e8ee2e9800859ca60d3a464a260023b899ca4e8ee2bd800859ca6dd3a3b8ba600216729833b89b109800859f27298356c9b600231729835913a2e9800859ca60d3a2101b60023b859e44e8ee2a9800859ca4e8ba1b4396002167c9ca60d3a2e9800859ca60d3a478d36002167293a478940e58008ee167913a3b8226
  | 6, 5, 7 => 0x23b8da33728ee2e9800859ca4e8f52e8396002468edca4e8ee2e9a468ee33729833b8ba70023b859e07293a3b9800859e460d524e8ee6002428cdf260cee2e9800729834e8f12e80a60023b4e8ee2e8220858008ee338b5ca3b8ba60020360d293b8ba039800859834e9123b822600233729b560cee2e98008ee167295a3b8ba600216729984e8ee0e5800859ca4e8ee2100c6
  | 6, 5, 8 => 0x21660d3a410ee089800859ca60d3a3a8ba6002167293a448ee0e58008ee167293a2e81b600216811ca60cee2e98008ee33729833b88460023b889ca4e8ee2e980091a1671d833b8ba6002167c9ca60d302e9800859ca60d082e84f600216729934e8ee2e980086616729832e86d6002167adca60d3a2e9800859ca60d3a3b8186001e4729833b80e02d800859ca60d3a320ba6
  | 6, 5, 9 => 0x23b7293a3b8b5039800859ca6753a3b8a260024270d3a3b8ba0e5800729834a8ee2e80e600231729834e8ba1b58008ee297293a3b8ba6859ca60d754e8ee2e9c00859f2729835513a600233729833b8ba039800859f2745834e8ba600242791834e8ee039800859ca60d3a368ba60023b8b5ca4e8e32e9800859ca60d3a478e060021660d3a1b4220658008ce16839713b8ba6
  | 6, 5, 10 => 0x233859e4729831b5800859834e8ba08813600226729834e8ee21d8007c9ca60cba13c0e600216791ca60d3a421800729834e8e92e80e600224729834e8ee2bd800859834e8ee2e8806002167293a410ee0e5800859f2729834e819690a24729834e8ee2e9c00859ca60d6a3b8ba60023b859dd7293a3b9800859f2729ba484ba600216729a460d3a2e9800859833b8ba088036
  | 6, 5, 11 => 0x1ca60cee2e89c039a468ce167c9ca60cba7001ca4e9233b8ba039800859ca7053a3b8ba6001ca60d3a3b816039800859ca60d3a3fc776002167c1834e9183b98008ce16729aa358ba600216729834e8ba1b9800859ca60cee2e87c60021660d3a2e8960898008ee337293a3b8ba600216728ee2e83900d8008ee167293a3b884600216729834e9013b9800859854e8ee2e8226
  | 6, 5, 12 => 0x233859f272983211800859ca6cd3a3b8ba6002167298356d2d3b98000023b8cdf2728ba500216791ca60d654e9a3b8cdca7213a3b8ba7002167293a2e83904da3b8cdca60d3a3a4ba700216729834e8fe3b9800859ca4e8ee2e8286002167299e4e8a21b580090a3b7293a2e86d600233858ee2e8390898008edca4e8ee2e8006001ca6d13a3b8ba03980085a0e729b13b8ba6
  | 6, 5, 13 => 0x216729834e8c91b5800859e860d3a3b8ba60023372dca60cee2e9800859d3729834e86d6002167c1834e8ba1b580085a0360d293b8ba60023b8cdca3b8cf2e9800859f27297b4e8ba6002167353a3b8ba0dda3b859ca4e8ee2e87b7001f2791ca60d3a0398008ee33729833b8b568ee167c9ca4e8ba2d5c00729834e8ee2e83d60023b7299b4e8ee2e9800859f260d3a3b0ba6
  | 6, 5, 14 => 0x216745ca60cba13d800859834e8e42e8226001f5729834e8ee2e9800859ca4e8ee2e82660023b8cdca4a4ee2e9a3b8c1ca60d3a3b8ba700216741ca60d3a2e9800729a94e8ee2e80e600226729834e9192bd800859ca60cee2e81e6002167b9ca60d3a2e9800859f260d3a2e800600216791ca60cee02d800859f860d3a3b8ba600218859ca3b8ba13da3b859ca5e53a3b8ba7
  | 6, 5, 15 => 0x23b8cdca3b8ba211800859832e86d13c22600242859e460d3a3b98008ee33859f2728ba6001ca4e8ba1b40e031800859ca6f1833b8ba600216729834f4ee2e9800859ca60d443b8ba600216805f260d3a2e9a167c9ca5dd3a2e8a2700216729833b8ba09d80086dca60d3a2e86a68ce16725834e8ee2e9c0090a33791ca60cee60023b859c94e8ee2e9800859ca60d5a464ba6
  | 6, 6, 0 => 0x1834e8ee2e822039800859ca4fd3a3b8ba600216729834e8e92e9800859ca60cee2e83668ee16791ca4e9213b9c00859e4729b160cee6002165c53a3b8ba03d80086216791ca4e8ee600216729834e8ee291800859e4729835accf60023b859ca4e8ee2d58008e1ca6c5833b8ba600216729834a8ee2e98008ce16729833b8ba6002307c9ca60d3a2e9800909ea60d3a3b8ba6
  | 6, 6, 1 => 0x1ca60d3a2106d039800859ca60d4b4e91e68fe38729834e8ee2e9c0085a0360d544a4ee600216729b73b8ba13d800859ca4e8f42e8396002167edca60d3a3818008ee33729ba3b8ba600216728ba1b44f0e5800859ca60d3a3b4ba600225859e460d3a3b9800859f2729832e84f600216791d1729834e9a3b859ff7293a3b8ba7001ca60d223b8ba0398008edca6d9833b8ba6
  | 6, 6, 2 => 0x899ca6753a3b8af600216729834e8ee059800859ca4e8ee2e810600216829ca4e8ba1b58008cdca60d333b8ba6
  | 7, 0, 0 => 0x216839ca6e93a3b8ba700000859f2791ca60d3a6859ca60d3a3b8ba25084800216729c360d3a2e86d700216729834a4ee2e84f70023b859ca4e8ee2e801700233859ca60d803b8ba700216729834e8ee2e8517002167299e60d3a2e86d7000007293a3b8ba0e40e600216729834e9263b8ba700216729834e8e3358ba7001ca60d3a3b8de2e80e700000859ca6d13a3b8ba60023b859e4729834e8ee700226859ca60d3a3b8847
  | 7, 0, 1 => 0x216729835f13a3b88470023b89a167293a3b8ba7000008edca5f13a3b8ba600216729834e8ff3b884700000859ca6a53a3b8ba600233859ca60d333b8ba70023b859ca4e91e3b8ba700216729834e8ee2e860700216791ca60d3a3b8cf700216729833b8ba2104f700216729835ad3a2e86d700216729834e8ee21081700216729b660d3a3b8ba70021680d834e8ee2e82270021660d3a3b8ba0880e70021d859ca60d3a3b8ba7
  | 7, 0, 2 => 0x216729834e8ee2e84c70022b859ca60d3a3b8ba700216791ca60d3a3b8847002167c9ea729834e8ba790a16729834e9213b8ba8002167c9ca60d3a2e8ac700216729833b8c62e84f700216729834e9183b8ba700216729834e8ee38c847002167293a3b8ba0e430700216729ba60cee2e84f700216729835c53a3b8ba70021680dca4e8ee2e839700216791ca60d3a4a4ee7002167293a3b8ba0e40e700216729834e8ee2e84e7
  | 7, 0, 3 => 0x233859ca60cee2e839700216729834e9353b8ba700216729834e8ee378ba700000859ca60d3a2106d600216791ca6e9834e8ee700216729834e91e2e894700216729833b8ba26c4f70023b859ca4e8ee3a4ba7002478ee167293a3b8ba7001ca60d3a3b8ba0380b70023b859ca5f13a3b8ba70021660d3a3b8d62e822700216729834e92e3b8ba700000859834e8ee2e822600242729c360d3a3b8ba700216745ca60d3a2e86d7
  | 7, 0, 4 => 0x23b859e47293a3b8ba7002167c9ca60d3a2e86d700216729834e8ee2e825700233859ca60cee2e822700216729834e8ee2e89f7002167293a3b8d62e839700224859ca60d3a3b8ba700216759ca60d3a3b8ba70023b859ca4e8ee38cba7002167299860d3a3b8ba7001ca60d3a3b8ba2bc0e70021660d3a3b8ba0881b7001ca611834e8ee2e80e7859ca60d5b4e8ee2e842800000859ca4e8ee2e839600216729835dd3a3b8ba7
  | 7, 0, 5 => 0x859834e8ee08819600216729834e9123b8ba700216729834e8ee374ba700233859ca60d3a2e86d7000008ee167293a2e86d60000086616729833b8ba600233859ca60cee2e8947002167c9ca60d3a2e8a2700216729c560d3a3b8ba700216791ca60d3a3b89b700216839ca60d3a2e86d700216729833b8ba13c47700216729834e90c3b8ba700216729834e8ee2fcba700216729834e8ee2e898700233859ca60cee2e8aa7
  | 7, 0, 6 => 0x216729834e8ee2e80b791a42859ca60d3a3b8ba800216729834e8ee2e858700216729835213a3b8ba7000008ce16791ca60cee600216791ca60d3a3b84f7859ca60d3a3b8ba288848002167293a4ccee2e839700216729834e8ee2e8ae7001ca60d5b4e8ee2e80e700216729834e9043b8ba700216729835c13a3b8ba700216839835c53a3b8ba7000008c5ca60d3a3b8ba6001ca60d3a484ee2e80e70021660d3a4ccee2e8227
  | 7, 0, 7 => 0x1ca70d834e8ee2e80e70022d859f2729834e8ba700231859ca60d3a3b8ba700216729aa60d3a358ba700216729834e8ee2e8af7002167298460d3a3b8ba7002428cdca60d3a3b8ba7002167c9834e8ee378ba700216729834e8ee2e8a17001ca679834e8ee2e80e700242859ca60d3a3b884700000859ca6793a3b8a260000090a3b7293a3b8ba600216839ca5c53a3b8ba700243859ca60d3a3b8ba700216729834e8ee2e87f7
  | 7, 0, 8 => 0x216729835c4ee2e84f70021660d3a3b8ba2a8227002167298660d3a3b8ba700233859ca60cee2e803700216729834e9383b8ba700216729833b8ba13c4e700000859d3729834e8ee600216729b160d3a3b8ba7002167299a60d3a3b8ba7001ca60d6b4e8ee2e80e700000859f060d3a3b8ba600216729835ad3a33cba7002167c9ca60d3a2e813700216729834e9003b8ba70021660d3a3b8ba0e422700000859ca60d3a450ba6
  | 7, 0, 9 => 0x859833b8ba13c22600216729835893a3b8ba7000007293a3b8ba0380c6002167293a3b8ba2a839700216729834e9213b8ba700216729833b8ba13c4c700216729c760d3a3b8ba700216821ca60d3a3b8ba7002167293a3b8ba0e422700216855ca60d3a3b8ba790a33859ca60d3a3b8ba8002428ee167293a3b8ba70021660d3a3b8ba25022700226859ca60d3a2e86d700216729834e91e2e86d70000090a167c9834e8ba6
  | 7, 0, 10 => 0x216729834e9183b8e3700216729834e9083b8ba70023b859f2729834e8ba700216729834e8ee2e8927002167298356d3a3b8ba700216791ca60d714e8ee700216729aa60d3a3b884700216729834e8ee34cba7002167293a3b8ba250397002167298d60d3a3b8ba7002167f9ca60d3a3b8ba700216729835153a3b8ba700238729835c53a3b8ba700216729834e9082e89b7002167299560d3a3b8ba700217859ca60d3a3b8ba7
  | 7, 0, 11 => 0x216729834e8e32e86d700216729834a5213b8ba700000859e460d3a3b8aa600216729834e8ee36cba7002167293a3b8ba0380c7002167299e60d3a3b8ba700216729835a53a3b8ba700000859e460d3a3b822600233859ca60cee2e8a270000085a0a7293a3b8ba600000729834e8ee2100e600216729835f13a2e86d700000859ca3b8ba13c39600216729833b8de2e84f700216729835bd3a3b8ba700233859ca60cee2e86d7
  | 7, 0, 12 => 0x20e729834e8ee2e80e700216729834e8ee380ba7002167298a60d3a3b8ba7002167c9ca60d3a4a4ba700000859e47293a3b839600216791ca60d3a3b8de700216729a160d3a3b8ba700216729834e8ee2e877700216791ca60d3a2e86d700000859ca60d5a3b8ba60023b859ca6a93a3b8ba7001f2729834e8ee2e80e700216729c360d3a3b8ba700216729834e9373b8ba7002167c9ca60d3a33cba700000899ca60d3a3b8af6
  | 7, 0, 13 => 0x216729835acee33cba700000859ca4e8ee2e80c6000008b5ca60d3a38cba600216729a760d3a3b8ba700226859ca60d3a3b8af700000859ca60d3a2e81b600216729835a93a3b8ba700216729ba60d213b8ba7002167c9ca60d3a2e88470021680dca60d3a3b884700233729834e8ee2e80e700216729834e8ee2100e7000008edca4e8ee2e80e600216729834e9093b8ba70022d859ca60d3a478ba700216729835ad3a3b8ba7
  | 7, 0, 14 => 0x8ee33729833b8ba6002167293a3b8ba0e434700216729833b8ba2bc4f70023b85a037293a3b8ba700216729834e8ee2e88b70023b859ca4e8ee2e80e7002368ce16729833b8ba700216729834e8ee39cba700246859ca60d3a3b8ba700216745ca60d3a3b8ba70021660d3a3b8ba088217002338b616729833b8ba700000859dd729834e8ee600216729834e8ee354ba700216729834e9142e8aa7002167c9ca6e9834e8ba7
  | 7, 0, 15 => 0x2167298356d3a478ee7002167c9ca60d3a3b8ba700229859ca60d3a3b8ba700216789834e8ee2e8af70021660d3a3b8ba288227002167c9ca60d3a2e89b70022d859ca60d3a38cba70021680d834e9293b8ba700216729834e8ee358847002167298356cee2e89b700216729835d93a3b8ba700216729834e8ee2e85970021b859ca60d3a2e86d700000859ca60d3a3b884600222859ca60d3a3b8ba70021660d3a3b8ba1b4227
  | 7, 1, 0 => 0x233859ca60d3a3b8ba70021672983484ee2e84f7001ca60d3a478ee2e80e700244859f2729834e8ba7000008ee167293a3b8ba60023b8ce16729833b8ba7002167293a3b8ba28839700216729835e53a3b8ba700216729834e8ee3b0ba700216839ca60d3a3b8ba700216791ca60d3a3b8af700216729834e8f33b8ba700216729834e8ee2e87b700243859e4729834e8ee700230729834e9213b8ba7002167293a3b8ba1b4397
  | 7, 1, 1 => 0x2167298352d3a3b8ba700216729ae60d3a3b8ba7000008ce167c9ca60cba600216729835513a3b8ba700216729834e8ee2e8387002167c9ca60d3a2e84f700216729834e8ee2e8247002167298356cee2e84f70023b859ca7213a3b8ba70023c859ca60d3a3b8ba70023b859ca60d3a3a4ba7002167adca60d3a3b8ba700242859ca60d3a2e86d700216729834e8ee2e80070023b859ca4e8ee358ba700226729834e8ee2e80e7
  | 7, 1, 2 => 0x233859ca60d293b8ba70022d859834e8ee2e8227001ca60d7c4e8ee2e80e7002167299e60cee2e84f700216729a460d3a3b8ba700237859ca60d3a3b8ba700216791ca60d3a484ee700233859ca60cee33cba700216729834e8ee2e890700216839ca60d303b8ba700216729834e8ee2e819700233729834e9333b8ba700216729834e9333b884700000859ca60d3a3b8b5600216805ca60d3a3b8ba7002167299b60d3a3b8ba7
  | 7, 1, 3 => 0x216729aa60d3a2e86d7001e4729834e8ee2e80e70022d859ca4e8ee2e83970023b859ca4e9333b8ba7002167299c60d3a3b8ba700216729834e92d3b8ba700216729834e8ee2e801700216729835acee2e84f700216729a860d3a3b8ba700233859ca60cee2e8847002167298a60cee2e84f7001ca60d3a3b8e32e80e700216729b160d713b8ba700216729834e8ba0881b700216729c360cee2e84f700216791ca60d5b4e8ee7
  | 7, 1, 4 => 0x216791ca60d6b4e8ee7002167c9ca60d714e8ba700216791ca60d3a3b8e07002167293a3b8ba0e437700226859ca60d3a3b8ba700216729834e8ee21022700216729834e91e3b8ba700000729834e8ba1b40e600216791ca70d834e8ee700216729834e8ee2e89a700233859ca6e9833b8ba700216729834e8ee21039700216729b44e9293b8ba700216791ca679834e8ee7001ca60d3a3b8ba0380a700216789ca60d3a3b8ba7
  | 7, 1, 5 => 0x23b859ca4e8ee2e8397002167c9ca60d3a4b8ba700000859ca60cee2104f600000859f260d3a2e822600216729834e8ee2e881700000859ca60d3a464ba600233859ca60cee2e89b7002418ce16729833b8ba700216831ca60d3a3b8ba700216729834e8ee30cba700216729834e8ee25084700216729834e8ba1b46a70023b859834e8ee2e822700216729834e8ee388ba700216729834e8ee2e81d700216729834e8ee2a8847
  | 7, 1, 6 => 0x859f27293a2e8396002167c9ca60d774e8ba7002167c9ca60d3a378ba7002167c9ca60cee2e84f70023b859ca4e8ee2e8aa700216729834e8ee3a4ba700247859ca60d3a3b8ba700216729835f13a3b8ba70021680dca60d3a2e86d70021660d3a3b8cf2e822700216729834e8ff3b8ba70021679dca60d3a3b8ba70023b859ca4e8ee2e822700216729834e8ba1b40e700000859ca60d644e8ba600216729835853a3b8ba7
  | 7, 1, 7 => 0x8ee16728ee2e84f600216791ca60d764e8ee700216729835493a3b8ba700216729a460d714e8ba700216791ca60d3a3b8ba700216771ca60d3a3b8ba700219859ca60d3a3b8ba70021676dca60d3a3b8ba7002167293a3b8cf2e839700233859ca60cee2e8b3700216839ca60cee2e84f700216729834e8ee38cba700000859ca60d3a460ee60023b859ca4e8ee2e89470021660d3a4a4ee2e822700216729834e8ee2e8327
  | 7, 1, 8 => 0x216729834e8d62e86d7002166e9834e8ee2e822700216841ca60d3a3b8ba7859ca60d6b4e8ee2e86d800216729834e8ba1b466700000859ca60d3a2e86d600216729834e9273b8ba700000859ca60d3a478946002167c9e4729834e8ee7002167299060d3a3b884700216735ca4e8ee2e8397002167293a4a4ee2e839700000859ca6753a3b8ba60021660d3a3b8ba21022700233859ca60cee2e84f700216729834e8ee2e80a7
  | 7, 1, 9 => 0x859ca60d3a448ee600216729834e8ee2e874700216729424e8ee2e83970021660d3a3b8ba26c22700216729834e8ee2e87670021660d3e4e8ee2e822700216729ba4e8ee2e8397002167edca60d3a3b8ba700233859e4729834e8ee7000008ee16791ca4e8ee600216729834e8ee2e845700216765ca60d3a3b8ba700000859ca661834e8ee600216839e4729834e8ee7002167293a3b8ba21039700242729834e8ee2e80e7
  | 7, 1, 10 => 0x216729834e8ee2888470021672983478ee2e84f700216729834e8ee2e8937001ca6a9834e8ee2e80e700216729834e9332e86d700233859ca60d713b8ba700000859ca60d3a410ee600216729834e8ee2106d7002167293a3b8ba26c397001ca60d3a3c4ee2e80e7002167c9ca60d3a2e8af700000909c360d3a3b8ba690a1680dca60d3a3b8ba80021b859ca60d3a3b8ba700231729834e9293b8ba700226859ca60d3a478ee7
  | 7, 1, 11 => 0x2167c9ca60d3a484ba70023b859ca4e8ee2e86d700242859ca60d3a3b8ba700242859c360d3a3b8ba700216729834e8ee2107d7859f2729834e8ee2e8a2800000859ca60d3a2e8136000008ce1660cee2e82260021660d3a3b8ba13c22700216791ca60d3a4b4ee7002167293a3dcee2e83978ee16729834e9213b8ba800000859ca60cee2e803600226859ca60cee2e84f70022c859ca60d3a3b8ba700218859ca60d3a3b8ba7
  | 7, 1, 12 => 0x225859ca60d3a3b8ba700216729835f0ee2e84f700216729834e8ee2e84270022e859ca60d3a3b8ba7002167c9ca60d5b4e8ba70023b859ca4e8ee2e8a2700226859e4729834e8ee7000008ce16728ee2e839600216729834e8ee350ba700233859ca60cee378ba7002167293a3b8ba13c39700216791ca60d3a478ee700216729834e90f3b8ba700216729834e8ee330ba70023d8ee167293a3b8ba78ce16729834e8ee2e86d8
  | 7, 1, 13 => 0x216729834e8ee2e81f700219859ca60cee2e84f700216729834e8ba2a86d700216729835693a3b8ba700216729834e8ee2e891700216729833b8e32e84f700216729834e8ee2e8a9700216729834e8ba1b422700203729834e8ee2e80e78ee16729834e9373b8ba800216729834e8ee2e870700216729834e8ee2e8a7700216729b760d3a3b8ba700216729834e8ba1b439700216729835793a3b8ba70021674dca60d3a3b8847
  | 7, 1, 14 => 0x216791ca60d3a3b8e370000085a0e5c53a3b8ba60021660d714e8ee2e8227002167c9ca60d6b4e8ba700000859ca60cba1b44f6859ca60d5b4e8ee2e884800216729aa60d3a3b8ba700216729834e8ee2e899700216791ca60d7c4e8ee7002167c9ca70d834e8ba700216729834e8f13b8ba700216729834e8ba2506d70022d859ca60d3a3b8847002167f9ca70d833b8ba7002167c9ca679834e8ba700216791ca60cee2e84f7
  | 7, 1, 15 => 0x859ca60d3a478ee2e86d800216729714e8ee2e839700242859f260d3a3b8ba7001cb729834e8ee2e80e70023b8b6167293a3b8ba70021681dca60d3a3b8ba700216729834e8ee2e8557001ca60d3a3b8d62e80e70021673dca60d3a3b8ba700216729b560d3a3b8ba7002167adca70d834e8ba700000729834e8ee2e80e600216729833b8ba13c45700216729b660d7c3b8ba700216791dc729834e8ee700216729834e9143b8ba7
  | 7, 2, 0 => 0x21680dca60d3a3b8ba700216729834e8ee2e83b700216729834e8ee2e80e7000008593a3b8ba0e422600216729834e8ee2e80870021660d3a3b8de2e822700216729a660d3a3b8ba700000859ca6a93a358ba60023b8cdca60d3a3b8ba70023b859ca60d3a3b884700233859ca60cee2e8af700216841e4729834e8ee7001ca60d3a3b8ba03809700000859e4729834e86d600216729834e8ee2e86a700216729834e8ee2e88f7
  | 7, 2, 1 => 0x216729834e8cb2e86d700216839f2729834e8ba700216729834e9293b884700216729834e9283b8ba700233859ca60d213b8ba7859ca60d3a484ee2e84f88ee33859ca60d3a3b8ba8001ca60d3a4ccee2e80e700233859ca71d833b8ba700216729834e8ee33c847002167293a3b8de2e83970021660d3a3b8bf2e822700216729834e9203b8ba700216729834e8ee2e8307002167ede4729834e8ee700000859f2729834e8846
  | 7, 2, 2 => 0x21672dca60d3a3b8ba700216729834e8ee2e8b8700216729834e8ee2e83e700216729835ad3a478ba7002167a5ca60d3a3b8ba700216729834e8ee358ba70023b859ca4e8ee33cba700000859ca60d5b3b89b60023b859ca60d3a3b8b5700216729834e8ee2e866700000859ca60d3a3b8ba60021680dca60d293b8ba700233859f2729834e8ba7000008ee167c9ca4e8ba600233859ca60d5b3b8ba700242859ca60cee2e84f7
  | 7, 2, 3 => 0x216729835fd3a3b8ba7001ca60d3a3b8ba0e40e700216729b460d3a3b8ba700216729834e8ee338ba70022d729834e8ee38cba700233859ca70d833b8ba700216729834e8ba2886d700242859e4729834e8ee78ce16729834e9293b8ba800216729834e8ee2e81b70023b859ca4e9293b8ba700233859ca679833b8ba700216729ba60d3a3b884700216729834e8ee2e809700216729c260d3a3b8ba700216729c860d3a3b8ba7
  | 7, 2, 4 => 0x1ca60d3a3b8ba2500e700216849ca60d3a3b8ba7002167293a3b8ba2bc39700000859ca60d544e8ee600216729aa60cee2e84f700216815ca60d3a3b8ba700216729834e8ee26c847001ca60d3a3b8ba2a80e700233859ca60d6b3b8ba7001ca60d3a3b8ba0880e78ce16729834e8ee2e884800216729836013a3b8ba70023b859ca4e8ee2e884700000859ca60d303b8ba60021660d3a3b8ba2bc2270021680dca6e9833b8ba7
  | 7, 2, 5 => 0x216729834e8ee2e82a7002167f5ca60d3a3b8ba700216729a260d3a3b8ba70021660d3a484ee2e822700216729834e8ee370ba70021673dca60cee2e84f7859ca60d3a3b8ba2508f800000729833b8ba13c0e60023b729835f13a3b8ba700216729a960d3a3b8ba700216729834e9333b8ba700000859ca60d3a3b819600000859ca6e9213b8ba68ce16729ba60d3a3b8ba80023b859ca6e93a3b8ba700216619834e8ee2e8227
  | 7, 2, 6 => 0x216729834e8ee2104f7000000023b8cdca3b8ba500242859e460d3a3b8ba70022d859ca60d3a2e86d700216729835393a3b8ba70021660d5b4e8ee2e822790633859ca60d3a3b8ba80023b859ca4e8ee2e89b7002418ee167293a3b8ba700226859f2729834e8ba700216729835713a3b8ba700233859ca60cee39cba7002468ce16729833b8ba700216791ca6a9834e8ee700217859834e8ee2e8227002167c9ca60d3a478ba7
  | 7, 2, 7 => 0x859ca60d3a478ee2e8848002167c9ca60d7c4e8ba700216729834e8ee2bca2700216729834e8fa3b8ba790a16729834e8ee2e8a2800216729834e8ee2e839700216679834e8ee2e822700233859f2729833b8ba7002167295b4e8ee2e83970021680dca60cee2e84f700216729833b8ba13c0e700000791ca60d3a3b80e60023b859ca4e8ee2e8b57002167293a484ee2e8397000008ce16729833b884600216729834e8ee398ba7
  | 7, 2, 8 => 0x216729834e8ee2e894700216791ca60d3a3b80e700216729835913a4a4ba7002167c9ca60d3a38cba7000008c1ca60d3a3b8ba6002167299e4e8ee2e83970021660d6b4e8ee2e8227000008ee33859ca3b8ba60023b859ca4e8ee2e84f700216729834e8ee2e8aa700216729be60d3a3b8ba789a16729834e8ee2e884800216729834e8ee2e81670023385a0e729833b8ba700216729834e8ee2e82270021670d834e8ee2e8227
  | 7, 2, 9 => 0x230859ca60d3a3b8ba700000859e260d3a3b8ba6002378ce16729833b8ba700216729835c53a3b884700216729833b8d62e84f7002167296b4e8ee2e839700000859834e8ba0881b600216729834e8ee2e8a8700000859ca60cee2e84f6002167299660d3a3b8ba70023b859ca60d3a2e86d70021d859ca60d3a3b8847002167c9e4729834e8ba700216729c34e8ee2e8397000008ee167293a3a4ba60021680de4729834e8ee7
  | 7, 2, 10 => 0x216729835a8ee38cba7002428edca60d3a3b8ba700216729834e91f3b8ba700000859ca4e8ee2e8016001ca60d3a3b8ba2880e700216791ca60d3a3b8d67002167298355d3a3b8ba700000859834e8ee210226002167edf2729834e8ba700216729834e9292e86d7859e4729834e8ee2e884800216729834e8ee08819700000859e4729834e8ee6001ca60d3a3b8ba1b40e7000008e1ca60d3a3b8ba600216729834e8cf2e86d7
  | 7, 2, 11 => 0x21660d3a3ccee2e822700233859ca60d1e3b8ba700216729834e8ee2e8a0700238859ca60d3a3b8ba700216729834ccee2e84f700216729835913a3b8ba700000859ca4e8ee21039600216729834e8ee378847002167c9834e8ee2e82278ce16729835c53a3b8ba80023b859ca5c53a3b8ba700000859ca6d9833b8ba600216729834e8ba2106d700216729834e9193b8ba7002167299060d3a3b8ba7002167299e60d3a3b8a27
  | 7, 2, 12 => 0x216729834e8ee2e834700216839ca4e8ee2e839700000859f260d3a378ba600216729834e9043b8cf700216815e4729834e8ee70021672983568ee2e8af700233859834e8ee2e8227002167c9ca4e8ee2e8397000008ee164e8ee2e8226002167a9ca60d3a3b8ba700216729834e8ee2e80f700216729ba60d3a2e86d700216729834e8ee2e803700216729834e8ee2e8ac70023389a16729833b8ba700216839834e8ee2e8227
  | 7, 2, 13 => 0x216729834e91e3b89470022d729834e8ee2e80e700216729834e8ba1b464700233859ca60d7c3b8ba700000729833b8ba0380b600216729834e8ba1b468700242859f2729834e8ba700216729834e8ba26c6d70021660d3a3b8ba08819700233859ca4e8ee2e8397002167c1ca60d3a3b8ba700216729834e8ee2e82170023b859ca4e8ee378ba700216791ca60d3a4ccee7001ca60d3a3b8ba0380c700216729834e8ee32cba7
  | 7, 2, 14 => 0x216729835313a3b8ba700216729835f93a3b8ba700216729833b8ba2a84f700233859e4729833b8ba700216729835213a3b88470021f859ca60d3a3b8ba700216729833b8ba13c22700216729834e8ee2e8a2700216829ca60d3a3b8ba700233859ca60cee38cba700216729833e8ee2e84f700216729833b8ba13c397002167293a3b8ba0e4387001ca60d3a3b8bd2e80e70023d859ca60d3a3b8ba700216729834e8ee2e86d7
  | 7, 2, 15 => 0x2167c9ca6a9834e8ba700216729834e8ee2e872700216791ca60d3a3b816700216791ca60d3a3b822700216829ca70d3a3b8ba7000008ce16729832e86d600216791ca60d3a3b839700216729834e8ba1b44f700216729834e8ee2bc84700000859ca60d3a420ba600216729833b8ba0380b7001ca60d3a3b8ba0380d7002167299e4e8ee2e8a2700216729834e8ee2e87d700216729833b8ba2504f700216729834e8ee2107f7
  | 7, 3, 0 => 0x216729a94e8ee38cba700226859ca4e8ee2e839700000859e4729833b84f60023b859ca4e8ee2e8af700216729835653a3b8ba7002167293a478ee2e8397000007c9ca60d3a2e80e600216729834e8ee2e80c700216791ca60d3a3b89470021660d3a3b8ba0881d700216729834e9173b8ba70021674dca60d3a3b8ba700226859834e8ee2e822700216791ca60d3a3b8aa70021660d3a478ee2e82270023b729834e8ee2e80e7
  | 7, 3, 1 => 0x216729834e8ba1b460700216729834e8ee2e8497001ca60d3a4a4ee2e80e7002167293a3b8c32e83970021660d7c4e8ee2e82270000090a33729833b8ba6002167298356d3a3b88478ee1680dca60d3a3b8ba800216729834e8ee2e813700216729834e8ee2f4ba700236859ca60d3a3b8ba70022d859ca60d3a3b8ba700000859ca60cee2e80b6001ca60d3a3b8cf2e80e700216729834e9213b88470021681df2729834e8ba7
  | 7, 3, 2 => 0x2167299e60d3a3b88470023b859ca4e9213b8ba700216791834e8ee2e82278ce16729c760d3a3b8ba800216729835c53a2e86d7002167297c4e8ee2e839700000859ca6c5833b8ba600000862167293a3b8ba6001ca60d3a3b8ba2100e70021680df2729834e8ba700216729834e8ee2e837700216775ca70d834e8ee70021660d3a3b8e32e822700216729834e8ee2e8b2700000859ca60d6b33cba6002167c9ca60d3a2e80e7
  | 7, 3, 3 => 0x216729836053a3b8ba7002428ce16729833b8ba7001ca6e9834e8ee2e80e700216729834e8ee2107770023b859ca56d3a3b8ba7002167293a3b8e32e839700216729834e8ee2e889700216729834e8ee2e807700216729c660d3a3b8ba700216729c360d3a3b884700226729834e8ee2e8af7002167293a3b8ba0e4327002167299860d714e8ee700216791834e8ee2e8aa700000859d1729834e8ba600216729834e8ee2e80d7
  | 7, 3, 4 => 0x23b859ca6793a3b8ba700216729834e8de2e86d700216729833b8ba1b44f7001ca60d3b4e8ee2e80e700000859f2729834e8ba600216729834e8ee2e82d700000859fe729833b8ba6859ca60d3a3b8ba2506d8002167298356d3a3b89b700216729835ad3a3b884700216729834e8ee2e887700216791ca4e8ee2e839700216729834e9103b8ba70023b859ca60d3a3b8ba700000859834e8ba1b422600216729834e91e3b8a27
  | 7, 3, 5 => 0x216729835a13a3b8ba700216735ca60d3a3b8ba700216775ca60d3a3b8ba700216729834e9293b8ba70023b859ca5ad3a3b8ba700216729834e9303b8ba7002167298359d3a3b8ba700216729833b8ba2884f700216729834e8ee33cba70023b859ca70d3a3b8ba70023b859ca4e9373b8ba700216729834e8ee2e83f7002167c9ca60d3a358ba7001ca60d3a3b8ba26c0e700000859ca6dd3a3b8ba600000859ca4e8ba1b4396
  | 7, 3, 6 => 0x2167c9ca60d3a3b884700000859ca691834e8ba600216849f2729834e8ba7000008cdca60cee2e80e6001ca60d3a3b8ba13c0e700216729834e9363b8ba700216791ca60d3a3b8a2700216729ba4e9213b8ba700216729834e8ee2e884700216729aa4e8ee358ba700216729834e9123b8de700216729834e8ee334ba700233859ca6a9833b8ba700216791ca60d3a3b86d700216729834e9192e8af700000859eb729834e8ba6
  | 7, 3, 7 => 0x2167299d4e8ee2e8af7000008ee337293a3b8ba600216729835513a4a4ee7000008ee167293a3b884600216729834e8ee384ba700218859ca4e8ee2e839700242859834e8ee2e822700216729835093a3b8ba700216729834e8ee318ba700216839ca60d3a3b884700216729b74e9333b8ba7002167f1ca60d3a3b8ba700216729834e8ee2107b7002167c9ca60d3a4ccba700000859ca60d6a3b8ba600216729ba60d3a3b8ba7
  | 7, 3, 8 => 0x216729834e8ee2e868700216729833b8ba13c49700242859ca4e8ee2e83970023385a03729833b8ba785a03729834e8ee2e84f800233859ca60cee2e80e700216729834e8ee2e89b700241859ca60d3a3b8ba700216729834e8ba2bc6d700216729834ed3a3b8ba700216729834f93a3b8ba700216729834e8ee2e8ad70022d859ca60cee2e84f7002167c1834e8ee38cba700216729834e8ee2e88d700233859ca60d3a3b8847
  | 7, 3, 9 => 0x216729834e8ee2e847700244859ca60d3a3b8ba7002167299260d3a3b8ba70023b8ce167293a3b8ba7002167c9ca60d3a2e839700216729835613a3b8ba70021660d3a3b8ba0881f70022d859e4729834e8ee700216729834e8f73b8ba700216729834e91e358ba78ce16839ca60d3a3b8ba80023b85a0e7293a3b8ba70000085a0360d293b8ba600216729834e8ee2e8b570023b859f27293a3b8ba700216729834e8ee2e8647
  | 7, 3, 10 => 0x2167c9ca60d3a2e8947002167299d60d3a3b8ba7000008ee167293a3b8b56000008ce16729833b8ba600216729834e8ee2e84f70023b859ca60cee2e84f70000090a16791834e8ee600216729af60d3a3b8ba700216729834e9212e86d7002166a9834e8ee2e8227002167c9ca60d3a2e8aa700216729835453a3b8ba70023c8ee167293a3b8ba7001ca60d714e8ee2e80e700216729834e8ee2e8b37002167c9ca60d3a2e8227
  | 7, 3, 11 => 0x859ca60d3a3b816600216729833b8cf2e84f7859ca60d3a478ee2e859800216729834e91e3b8847000008cdca60d333b8ba600000859f2729832e84f600216729aa4e8ee2e83970000060d3a3b8ba0880e600000859ca60d3a3a4ba6002167298356d3a2e86d700233859ca60cee358ba700216729834e8ee2e8117002167298d60d3a2e86d700216729835153a2e86d7
  | 8, 0, 0 => 0x859ca60d3a478ee2e9e33859ca60d3a3b8ba70023b859ca4e8ee2e9a16839ca60d3a3b8ba7859f2729834e8ee2e9c00859ca60d3a3b8846859ca60d6b4e8ee2e9e16729c360d3a3b8ba7859ca679834e8ee2e9e167298356d3a3b8ba7859ca60d3a484ee2e9e16729834e8ee2e8af7002167293a3b8ba0e5a16729834e8ee378ba70021660d3a3b8ba089a16729835c53a3b8ba7
  | 8, 0, 1 => 0x859ca60d3a3b8ba2a9e16729834e8ee2e8227859ca60d3a3b8ba0e5e16729834e9333b8ba7859ca60d3a3b8d62e9c00859ca60d3a3b8ba685a03729834e8ee2e9e16729834e8ee2e80e7001ca60d3a3b8ba039a16729aa60d3a3b8ba790a16729834e8ee2e9c00859ca60d3a2e86d6859e4729834e8ee2e9e16729834e8ee38cba7859ca60d7c4e8ee2e9e26859ca60d3a3b8ba7
  | 8, 0, 2 => 0x8ce16729833b8ba6859ca60d3a3b8ba13de16729834e8ee2e89b7859ca6e9834e8ee2e9e16729834e8ee2e8847859ca60d3a4a4ee2e9e16729834e8ee33cba7002167c9ca60d3a2e9a3b859ca60d3a3b8ba78b616729834e8ee2e9e16729834e8ee2e8a27859ca60d3a3b8ba1b5c00859e4729834e8ee600216729833b8ba13da16729834e8ee2e8947
  | 9, 0, 0 => 0x859ca60d3a3b8ba6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 54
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
  | 0, 0 => 0x3fe1f03c4003ffc7fffff000fffffffffc003ffc7fffff000fff1ff003c003fffffffff000fff000fffc000003ffffff
  | 0, 1 => 0x3f000000fffc003fffffffff000fff0000000000003ffc000000000e00ffc0003f00783f0e000e3801ee3b400071ff84712
  | 0, 2 => 0xfff000fffffffffc003f84712fff03fe1f03c7ffc003fffffffff000e1f03c471fffc7fc00f1c70001ff003c0ffffc003fff
  | 0, 3 => 0xfc0000fff00038e0003803ff0e38000e00ffc0003f00783f0e0000001e0fc380038e007b8ed00000001ee3b7ffc71ff84712
  | 0, 4 => 0x7fff1ff003c01fffc003fff007fff000003fffffffffffffffffff0000003ffc003fffffffff0000000003f00003ffc000
  | 0, 5 => 0xfff1c7fe11c480ffffc003fff03f1c70001c4bffc0ff87c0f103ffff000fffc0fc0fc0000f11c7fff1ff003c0ffffc003fff
  | 0, 6 => 0xfff00000038e0003803ff0038000e00ffc00e0000003ff0000fc01e0fc38003f00003f0e000e3801ee3b40038e00038ed
  | 0, 7 => 0x1c703f01f0007fffffffffffffff0000000003f03fffffc00003ffffffffffc0fc003ffc00003ffff000fffc0fc000000000
  | 0, 8 => 0xfc01e000380038e007b8ed000e3801e0037ffc71ff847121c7fff1ff003c71c71c784002fff03fe1f03c471fffc7fc00f
  | 0, 9 => 0x1c7fff1ff003c71c0000000001c0fff1ff0000003ffc000000fc0000fff0000700003ffc0001c00001ff0000003f00783f0e
  | 0, 10 => 0x1ff00000000007e00007ffff0fffffffffffffffc000000000e38fffe00ffc07ffffc7fffff1c7fffffffffc71c003803ff0
  | 0, 11 => 0xfff1c7fe1004bffc0ff87c011fff007fe11c4bffc01f87c0f1fff1c7fe11c4bffc0ff87c0f1fff007e0100407ffffc7fffff
  | 0, 12 => 0xfc0000fff0003f0000387c000e38000e00ffc38e00038000f0000e3801e03b40000e007b8ed000e3801ee3b40000e00780e1
  | 0, 13 => 0xffffc01e0fc3bffffff87fffffff03fe1f03c7ffc00387c000fff000e0003c3ffc000000000000fff00000000000fc000000
  | 0, 14 => 0x1c01e01c0bffffffffc0ffe38fc0fe003fbffffff87fffffc0fc0e1ffc3bffc0ffffffff00003f1e0fc3bffffffffffff
  | 0, 15 => 0x1c70000003f00003ffc000fc0000fe100038e0003803ff0e38000e001c40003f0078070e0001c01e0fc38003f00783f0e
  | 1, 0 => 0xffffffffffffffff8e007b8edfffffffe1ffffffc71ff84712fff000fe10003ffc003800710fff0000000000003ffc000000
  | 1, 1 => 0xfff1fffff1fcc0007e07f87e3fffffffff1c7f8e38e387871dfffffffe1fffff038e3f878edfff1c7ffffffc00071c07b8ed
  | 1, 2 => 0xfffe07e01e070003800783f0e000e0001ee3b400380000380c00000000000000038000000000000000000000000000003800
  | 1, 3 => 0xe00000e3b071c71c7878e200000001ee3b4000003803ff0000000000e3800000000000000000000000000000000000000
  | 1, 4 => 0xe0001ee0300fc71c07871200003801e038400000007b8ed000000fff00000000000780000000000000000000000000000
  | 1, 5 => 0x38e0078000000e38000e3800038e000380cfffe38fe11c480038e0000000000000000000000000007b8e0
  | 1, 6 => 0x1ee38000380007b80c00000001e00000038000038ec000000000e38000380000380c0001c7fe11c4800000007b8ed
  | 1, 7 => 0xfffe38fffffffffc003ffffff000fffffffffc003ffc07b8ed000fff01efffc0038e007b8ed000e3801e00000038e0000000
  | 1, 8 => 0xfff03fe1fe3c471fffc7ff8ef1c7fff1ff003c003ffc07b8ed03ffff01efffc0ffffc003fff000fff01ee3b4003fe007bfef
  | 1, 9 => 0xfc000000000000000000000000000000000000000fffe3fe1fe3f7ffc0ff87c0f1000e3f01ee3b7fff8ff87c0f1
  | 1, 10 => 0xfff00000000007800000000000000000000000000000000e00000fc3071c0fc07ff010000001e0fc38000003803ff0
  | 1, 11 => 0xffffc0e1f03c4003f000000000000000000000000000783f00000e001e0e03000070078070203f03f1e003c4000000783f0e
  | 1, 12 => 0xfc0000380000380c00003fe1f03c4000000783f0e0000000000000003f00780000000fc0000fc00003f0000380c
  | 1, 13 => 0xfff1e0fffc003f00783f0e000fc01e00000003f000000000000001e0fc0000380078380c0000001e00000003800003f0c
  | 1, 14 => 0x3ffff1e0fffc0ffffc003fff000fff1e0fc38003fe0783fefffffc0fffffffffc003ffffff000fffffffffc003ffc783f0e
  | 1, 15 => 0xffffc7fe1fc7bffc71ff84712000fc71e0fc3bffff1ff84712fff1c7fe1fc4871fffc7fff0f1c7fff1ff003c003ffc783f0e
  | 2, 0 => 0xfc01e0fc38003f00783f0e000fc01e0fc380038e007bfed000e3801ee3b40038e007b8ed000e3801ee3b4000000003fe0
  | 2, 1 => 0xfc01fefc38003f00783f0e000fc01e0fc380038e07fb8ed000e3801ee3b40038e007b8ed0000001fe0000003f00783fee
  | 2, 2 => 0x3fe0783fee000ff801effb4003fe0783f0e000fc01e0fc38003fe007b8ed000e3801ee3b4003fe0000000
  | 2, 3 => 0x3fe07fbfef000ff81e0fc38003fe007b8ed000fc01e0ffb80038e007bfed000fc01e0fc380038e007b8ed
  | 2, 4 => 0xe00000e00fc038000038038e0e07fffe00003f803fffffffffe00000fff0003800003803ff0e00000e000003800000000000
  | 2, 5 => 0xff80000000003f00000000000e38071c0007fc00f000fffffffffc000003803ff00000000000000000000000000
  | 2, 6 => 0xe38000e0000038e0000003f00e38000000e3838e3ffc7fc00fe380000000003800003803f00e00000e00e383800003800000
  | 2, 7 => 0x3ffff000ffffffc003fffffffff000e00ffc38fc003803fffe38ffffffffff8e0003803ff0e38000e0000038e0000000000
  | 2, 8 => 0xfff000e00ffc3ffc71ff84712fff03fe1fffc7ffc003803ff0fff03fe1f03c78fffff803fffe3f000e00ffc38ffffc003fff
  | 2, 9 => 0xe38000e00ffc38038e387b8ed000e3801ee3b7800003878000e38e00e00fff38e0003803ff0e38000e00ffc3ffc71ff87ff2
  | 2, 10 => 0xe38e38e00ffc38e0003803ff0000e3801effb40038e007b8ed000e3801ee3b40038e0000000e38000e1effc38e0003803ff0
  | 2, 11 => 0xe38000e00ffc3803f03f83f0e000fc01e0fc3b800003f80000e38e38e1efff78e0003803ff0e38e3801ee3b78e0000000000
  | 2, 12 => 0xe38fc0e00ffc38e0003803ff0000fc01e0ffb8003f00783f0e000fc01e0fc38003f00000000e38000fe0ffc38e0003803ff0
  | 2, 13 => 0xe38ff8ffeffff8e0003803ff0000ff81e0fc38003fe007b8ede38fc0fe0fffb8e0003803ff0e38fc01e0fc3b8e0000000000
  | 2, 14 => 0x1e0000000000007800000000000000000fc000003fff000fffffffffc000003ffc0000000000000000000000000000
  | 2, 15 => 0xfc00001e00003f00000078000fc0fff000fffff00000000000e00000fe00003800003878000e00000e0000000000007f8000
  | 3, 0 => 0x1c7fff1ff003fffc003fffffffff000fff0003f03ffffffffffc0000fff0003f00003800000fc00000000003f00003800000
  | 3, 1 => 0xfff000fff0003ffc71ff84712fff03ffff03c7ffc003ffc000fff03fe1f03c7f1ffffffc00ffc7000fff0003f1fffc7fc00f
  | 3, 2 => 0xe3801ee3b40038e0000000fc0000fffe383f00003ffc000fc0000fff0003f03803fff80cfc0000fff0003ffc71fffc712
  | 3, 3 => 0xfc0000fff0003f038e3fff8edfc0000fff0003f038e007b8edfc00000000003f038e3ffc000fc0000fff00000038e007b8ed
  | 3, 4 => 0xfc00000000003f03f03ffc000fc0000fff0000003f00783f0e000fc01e0fc38003f00000000fc0000ffffc03f00003ffc000
  | 3, 5 => 0x3f03fe3ffffeffc0000fff0000003fe0783f0e000ff801ee3b7f03f03ffff0efc0000fff0003f03f00783f0e
  | 3, 6 => 0xff8000fff0003fe0003803ff0ff80000000003f00003ffc000fc0000fff00038e0003803ff0e38000e00ffc38e0003803ff0
  | 3, 7 => 0xfc01e0fc3bfe38e3fffffdff8000fff0003fe0003803ff0000e3801ee3b7fe0003fffff0ff8000fff0003fe0003803ff0
  | 3, 8 => 0x3f00000000000e380000000000003ffffff0000000000003fe3f03fffffeff8000fff0003fe0003803ff0
  | 3, 9 => 0x1c7fff1ff003c71fffc7fc00f03ffff000fffc0ffffc003fff000fffffffffc003ffc0000000000000000000000000000000
  | 3, 10 => 0xfff0000000003ffc00380c000fff0000000003ffc000000fffffffe11c4bffc71ff84712ffffffe1f03c7ffc0ff87c0f1
  | 3, 11 => 0xe3801ee3b4003fe007b8ed000e3801ee3b4000000000000000fff01e0000003ffc000000000fff000e380003ffc000000
  | 3, 12 => 0xfff000fc00003ffc000000000fff0000000003ffc07b8ed000fff01e0000003ffc000000000e3801ee3b4000000078000
  | 3, 13 => 0xfc01e0fc38000000780000000fc01e0fc38003fe0783f0e000fc01e0fc38000000000000000fff1e00000003ffc000000
  | 3, 14 => 0xfc01e0fc380038e007b8ed0000000000000003ffc783fee000fff01effb4003ffc783f0e000fff1e00000003ffc000000
  | 3, 15 => 0xe38000e0000038e0003803ff0e380000000003803fff800000000fff1feffbc003ffc783f0e000fff01ee3b4003ffc000000
  | 4, 0 => 0xe38ffffe0fffb8e0003803ff0e38fffe1efff78e0003803ff0e38fffe00ffc38e3fff800000e38fff00000038e0003803ff0
  | 4, 1 => 0xfc0000fff0003f03fffffc000fc0fffe000003f03ffc000000fc0000fff0003f00003ffc000fc0000e000003f00000000000
  | 4, 2 => 0xfff000fffffffffc000000000ff8ffffffffc3fe0003ffc000ff8000e00ffc3f03fffffff0efc0000fff0003f03ffffff8ed
  | 4, 3 => 0xfffe00000e033ffc000000000fff1c7fe11c4bffc003800710fff03fe1f03c7ffc0038000f0ffffff1ff003ffffffc003fff
  | 4, 4 => 0xfff0000000003fff8e007b8edfffe380000003ffc000078000fff0000000003ffc0000038e0fff0000000003ffc000000000
  | 4, 5 => 0xfff0000000003ffffe07fbfefffffc01e0fc3bffff00000000fff0001e00003ffc000000000fff000000fc03ffc000000000
  | 4, 6 => 0xffffc0fe0fffbfff8e387bffdfff1c7fe1ffcbffc0ff87fff1fff000e00ffc3ffc003800000fff0000000003ffc003800000
  | 4, 7 => 0xfff000e00ffc3ffc000000000ffffc0ffffc3bfff8e3fff8edfff000fff0003ffc003800000fff0000000003ffc000000000
  | 4, 8 => 0xfffffffff0003ffffff803ff0ffffffe000003fffffc783f0effffff01ee3b7fffffc000000fff000fffffc3ffc003ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ba0d01c0001b6c2ad2540004926ef24900012482ac0040004920ab0010000925999b740002490004940000001998924
  | 0, 1 => 0x1b000000922c001b6fbbdb740006db889494000124bbbc924000249e446dc0001b01389b0400061822e619000030f304310
  | 0, 2 => 0x492000766349924800150050224901ba1d03c49240019d89a5249000214028430d2486ec00f0c3000132003c06c9240036db
  | 0, 3 => 0x6c00007762491860927913ff0618000644b681249b0178bf0e492000562b4389258608fb8ed249000236a2b524830f704712
  | 0, 4 => 0x7db60ab003c01edb400125b007924000002db6db6fffffff6db6db999db6db6c001ddadaf6db000110922db0124bffc924
  | 0, 5 => 0x4b61455401c480d8d3400165203614500018489b40b48500f102d26d0004b440b40b40000d10c7924132003c07e49000248b
  | 0, 6 => 0x24b6d00049418e0925913ff0038249e44ffc00e09240036d0492b40562fc3804ad0000360a249a28236e3b40268a00030c9
  | 0, 7 => 0x1450360190005bfedb5ddbfff6ff924110922db92db5dd9b7403ffffeeffffc0ff6dbbbedaf03fb6d000db6c0fe49000248b
  | 0, 8 => 0x82d801a200389270c08fa8ad041c3003a00356586197045021865961ab001861861860400234d03621d02845152d82ec005
  | 0, 9 => 0x1c7db61bb003c71e49044000b1c4db61bb00104136d82240007c04927ff249070124bffc9241c04921bb001124b60178ad0e
  | 0, 10 => 0x1ff924110922c7e1b6c6ef6d47dfdb67ffb6bdf7e49044248b71cdb66cdb68077f6d86ee48f1c7ffffff6dfc71edb7d51b7b
  | 0, 11 => 0x9a6187981004a5940de064011db6007d41144adb401e8540b19240c7cc10c4249007e83407092400780100407ffffc6ef6df
  | 0, 12 => 0xb40492eff2492d0004a874020a28249e446fc28a00268100f0249c3823e03b49240e08fa8ed24963823e63949240e08700e1
  | 0, 13 => 0xb6d6e44f26e16db49fe8752f1b6d03fa1d03c6db40da8740a1b6d02da1403c6db40900400819246ff88949424900fe024050
  | 0, 14 => 0x4921c05c01c0afbf6feefc0ffaaad89ba603fadfedfe8776fbb52b52a1dd8abffc0ffdfedffdb603fd6bb57adb5bffbfdbf5
  | 0, 15 => 0x9241c7881084360124bfbc924d80082dc104030c0927911f70c30041c401c4124b70178870e4921c05e2bc39249f01789f06
  | 1, 0 => 0xdb67dffef7ddb6d9c70cb9c66db63cfdc15d4b6d871f704712db6186dc1140b6d8517500712db6104100100a491f7e225250
  | 1, 1 => 0xfff1fffdd1fcdb6c7e1f707e3df7df7dfb1c7f1c71c71e871ddbfbefdc1df6f626aab7071c9fff1c7ff7befedb471eadeabd
  | 1, 2 => 0x924e07823e07124b80158bd0e249e00236e2b400380008b80c00080000080200038000010000004000222010000800003800
  | 1, 3 => 0x208e08226e3b0e38e38e178e2249208236e3b4820927913bf0208208204e3808200000020800002080004100800000810820
  | 1, 4 => 0x240e1023ee0b09d95548f8e3624943823e23949250408fa8ad240492eff24909010408f88242400000100000001040020000
  | 1, 5 => 0x24982001082249038e08f9864208e3820ce3800038e00ab84c492e3854855080038e002104000082000000009218608fb8e4
  | 1, 6 => 0x249e3823ee3b49278c08fb8ad249c3023ea2b49278a08db8ed249a28214e3a49278800cb88d2498e3cd18e649260808da8ad
  | 1, 7 => 0x6dbe3877ef7bdb6e081ddadaf249efbeffeff4927beeaffafd249e7923eebf49278e08fb8ed249e3823ee3b49278e00630c9
  | 1, 8 => 0xb6d23fa1de3c4f3fef8eff8ef3cfdb61bb823cd37ef8aff8ed27ff7d23efbfc9fedb40436db26df7d23eebf496fde08fbeef
  | 1, 9 => 0x410240440fc010400000024000002400004801000001100900b6de3fa3fe3f6db60fe8760f9b6de3fa3fe3f6db78fe8750f1
  | 1, 10 => 0x480492fef24912012017889044800001000000001200200000410e40462fc315549d9167f01492240562fc39040927913f70
  | 1, 11 => 0x249fc02944a84003f002012000009000000001241b0178bf04480e805e2e431249701788f064ad4ad5e2275524920178ad0e
  | 1, 12 => 0x492b40540fc2924bc0048bc0e49291bb0d91e924a40158ad0e4929001009029203f01789b04410fc04c0fc00003f0028ba0c
  | 1, 13 => 0x492fc95e2fd7924bf0178bf0e492fc05e2fc3924bf0060360a492fc05e2fc3924be0178bd0e492d805e2b43924bd0158bf0e
  | 1, 14 => 0x4bffed5e2ff7d2fedb44036db4b6fed5e2fd7926ffa178bfcf6dbfc07f6febdb6e401ddadaf492fdbfeffdf924bf6f7aff5e
  | 1, 15 => 0xdb6fc7de3fc7b6da71f70671adb6fc7de3fc7b6dbf1f705712db63c7dc1fc4975ffd97eff0f5d7db61bb903d65bfd97aff0e
  | 2, 0 => 0x69afc05e2fe3924bf2178bf4e692fc07e6fcb99679e19fbfed659e3823ef3b49279e08fbaed649e3867ee7b5860921913fe0
  | 2, 1 => 0x6d2fd07fefcb9b4bf017cbf0e492fd05eafc39b27ae1ffb9ed6c9e3833ee3b4927ae0afb8ed6c04907fe2491a6bf21f9bfee
  | 2, 2 => 0x6db920110922da6bfe1fbbfee659ff86feffb524bfe17abf4e492fe05e2fc38927fe0afbaed249f3823ee3b4003fe0221240
  | 2, 3 => 0x8000008000001b6ffe1ffbfef6dbff85faff3db6ffe0efbeef6dbfe87f6ffbdb6fde1dfbfef6dbfe05f2fe3db6fce0cfbcef
  | 2, 4 => 0xe10240e44fc838208239139e0e07924e4424af801b6fbbdb74e00492eef2493800927911b70e00000e442483800000000000
  | 2, 5 => 0xe38249e44ffc30c0927103f50a28249a04ebc238c9264c925f8206dbeef6dd2080927911b708202498004942080000000000
  | 2, 6 => 0xe38000e44b6838e0901103f80e38208204f3838e12482ae484e3800000092038c0927913f70e28249e44efc3880927911b70
  | 2, 7 => 0x83fb6d800db6fbec927ddbfffefb249f54ffef8ec927913ffbe386dbeefffd38e0927913ff0e38249e44ffc38e09260036d0
  | 2, 8 => 0xfbe34df44ffcb6d8f3f705752f7d27fe5dffc7df49b7953ff1b6d27fa1d4bc78fedb7913ffbe3fb6de44ffef8fedb40036db
  | 2, 9 => 0xe38659e4cffc39278e39fb9eda49e38a3ee3b79010439f8924e38e49e66fff38e2927913ff8e38649e66ffd3ef8f3ff17ff2
  | 2, 10 => 0xe38e79e4cffc38e29a7913ff0e79e79e7efff69a79e68fbafda69e3823ee3b60839e6021250e78659e7effd39e0927953ff0
  | 2, 11 => 0xe386c9ec4ffc3a4bf03f9bf2ec92fc0de2fc3ba01203f98924e79e79e7efff79e69a7953ff9e79e3823ef3b79e6080042489
  | 2, 12 => 0xe38fc9ec4ffc38e2d27913ff0ebafc9fe6fffb2cbf2778bf5ecb2fc05e2fc3a083f26201250eb86c9fe6ffd3ae0927d13ff0
  | 2, 13 => 0xefbff9ffeffffbeeda7d53ffbcb2ff9deafd7a9a7fe6afbafdebafc9fe6fffbaead27d13ffaebafc05e2fe3baea40040248a
  | 2, 14 => 0xd80492deb2412d0124aafc8249004928ab201246d24a22648b9006dbeef6dd240124bbbc9249004928890002400000000000
  | 2, 15 => 0xfc04805f22413f01040cf8824fc02491104943f00000440000f80492fef2493d0124bbfc924f00492ecd2483f0124bffc924
  | 3, 0 => 0x9c7db69bb003ff6d24bffedaffdb492fffb6bff01b6fffdb74fc0492fff2493f0124bf74920fc04929990003f00003d50920
  | 3, 1 => 0xff6596fff349b6d975f724712fed4bffff27d7fb52dbffc9a5b6d4bfa9d03c7f1f6dbffc92ffc7db6fff24bff1f6d86ec00f
  | 3, 2 => 0xb49e3823ee3b6403aea225040fc869afffe793f2124bffe9a4fc069afff6593f03a4bfff92cfc0c92fffa4b3fd975fffcf36
  | 3, 3 => 0xfc06d2fff6c93f27aebfff9edfc9cb2fffa6b7f278e0cfb8edfc98201108227f03aebffd964fc0cb2fff2492d27aeaaff8ed
  | 3, 4 => 0xfd2900110902bf03f4bffdb24fc0d92fff249364bf4b7aff0ed92fc05e2fc3a403f4a225200fd06d2ffffc93f4124bffed24
  | 3, 5 => 0x9206db8894943f6ffebffffeffdbdb2fffb6bf64bfeb7aff4eb49ffaabfebb7f4bf4bffff2efd2d92fffb4bbf4bf017cbf0e
  | 3, 6 => 0xff8492fffb693fe0927d53ff0ff80001109203f81b6fffdb74fe0492fff2493ce1b6fbbfff4f386dbecdffc3ce0927913ff0
  | 3, 7 => 0xdb2fdbdebfd7bfe7beffffffdff9cb2fffb6b7fe69a7d53ff9b69efbabfebf7fe1b6ffffff4ff86dbfffffd3fe1b6ff77ff0
  | 3, 8 => 0x924b6d8004942493f90201200924f3c00841024924919989249249240000003febf6ffffffeffad92fffb6bbfead27d53ffa
  | 3, 9 => 0x9e7fff9bb497e79f6d86ec00f93ffff889db6e4fedb40036db924fffeef6dd2493ffe225250924fff88949424936da224000
  | 3, 10 => 0xb24fffa8d69c2493ffe2afa5c924fff889c962493ffe2ada54db6fffdc95d4b6da79f704712b6dfffa9d4bc6db64fe8740f1
  | 3, 11 => 0xb6df7da3eebf6db7ff0afbaedb6df3c23ee3b6db6490042089b64fffabf69d2d93ffe265250b2cfffa8debc2cb3ffe2272d0
  | 3, 12 => 0xd34fffcc9fd434d3ffe227650d24fffcc96d42db7ffeaffafdb6dfffabfebf6db7ffe2672d9b6dfbeabfe3b6db76daafe8ad
  | 3, 13 => 0xdb6ff6debfc3b6db6db7aed0edb6fedde2fd7b6dbff17abf4edb6fe45e2fc3b6da49040240ada4fffdeb6d53693ffe625250
  | 3, 14 => 0xffffe45f2fe3ffffcf0cfbceffff924110922fefbffffbfffef7dfffefffff76dbfff7aff5edb6fffdebfd7b6dbffe62765a
  | 3, 15 => 0xf3cdb6ecdb683cf2db7913ff0f3c9240009203c93fffb35b70fffffffffffffffffff7effdfffffffbbffbfffffffe6676db
  | 4, 0 => 0xfbeffffeffffbefadb7d13ffaf7dfffefffff7df6db7953ff9f3cfffecdffc3cf3fffb37ff0f3cfff889db43cf3fffb37ff0
  | 4, 1 => 0xfeddb6fffa6b7f93fffffdb74fe4ffffdd6dc3f93ffe665250fe4ffffff6dd3f936dbffc924fe4b6df546dc3f92490440000
  | 4, 2 => 0xfff924776b6bfffe49044248bffcffffffffd3ff36dbffeda4ffcb6df54ffc3fdbfffffff7eff6db6fffb4bbfb7ffffffbfd
  | 4, 3 => 0xffff24132f23ffff4904cac8ffff9e7dd19e6fffe59754279bfff93fb1d93efffe4b6c524fbfffdb61bb923fffedb44436db
  | 4, 4 => 0xfff924550b62ffffcf0cfbcefffff3c118d32ffff4d0cfacaffffd34118922fffecb0c53cebfffb2c110d32fffe490c52cab
  | 4, 5 => 0xfff924910922ffffff1ffbfefffffe45f2fe3fffff9064368bfffda45f2b63ffff69064248bfffb64550fe2fffed9044368b
  | 4, 6 => 0xffffedff6fffffffdf7dfbffffffbeffd5ffefffedffd77ffbfffb6df54ffefffedb7d53ffbfffb6d910db6fffe493d52dab
  | 4, 7 => 0xfffffffddffeffffffe6676dbfffff6ffffebffffefbfffdeffffdb6fffb6bffff6dbf76dabfffdb69bbb23ffff6da66648b
  | 4, 8 => 0xffffffffffffffffffff77ffbfffffffddffefffffff7effdfffffffbbffbfffffffe6676dbfffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 584 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_576 : ∀ i, 576 ≤ i → i < 584 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 8 576 = true)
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
private theorem wjoin_0_96 : ∀ i, 0 ≤ i → i < 96 → wireDOK i = true := range_split wjoin_0_48 wjoin_48_96
private theorem wjoin_96_192 : ∀ i, 96 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_96_144 wjoin_144_192
private theorem wjoin_192_288 : ∀ i, 192 ≤ i → i < 288 → wireDOK i = true := range_split wjoin_192_240 wjoin_240_288
private theorem wjoin_288_384 : ∀ i, 288 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_288_336 wjoin_336_384
private theorem wjoin_384_480 : ∀ i, 384 ≤ i → i < 480 → wireDOK i = true := range_split wjoin_384_432 wjoin_432_480
private theorem wjoin_480_576 : ∀ i, 480 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_480_528 wjoin_528_576
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_584 : ∀ i, 384 ≤ i → i < 584 → wireDOK i = true := range_split wjoin_384_576 wcheck_576
private theorem wjoin_0_584 : ∀ i, 0 ≤ i → i < 584 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_584
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 584 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_584 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 584 then wireAt i else 0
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_c0 : span (Z 3) 2 0 = true := by decide +kernel
private theorem z3_b0 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok z3_c0
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := z3_b0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_c0 : span (Z 4) 11 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := z4_b0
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
private theorem z5_c11 : span (Z 5) 27 352 = true := by decide +kernel
private theorem z5_b11 : ∀ i, 352 ≤ i → i < 379 → Z 5 i = true := span_ok z5_c11
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 192 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m0_3 : ∀ i, 192 ≤ i → i < 256 → Z 5 i = true := range_split z5_b6 z5_b7
private theorem z5_m0_4 : ∀ i, 256 ≤ i → i < 320 → Z 5 i = true := range_split z5_b8 z5_b9
private theorem z5_m0_5 : ∀ i, 320 ≤ i → i < 379 → Z 5 i = true := range_split z5_b10 z5_b11
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 5 i = true := range_split z5_m0_2 z5_m0_3
private theorem z5_m1_2 : ∀ i, 256 ≤ i → i < 379 → Z 5 i = true := range_split z5_m0_4 z5_m0_5
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 5 i = true := range_split z5_m1_0 z5_m1_1
private theorem z5_m3_0 : ∀ i, 0 ≤ i → i < 379 → Z 5 i = true := range_split z5_m2_0 z5_m1_2
private theorem z5 : ∀ i, 0 ≤ i → i < 379 → Z 5 i = true := z5_m3_0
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
private theorem z6_c49 : span (Z 6) 5 1568 = true := by decide +kernel
private theorem z6_b49 : ∀ i, 1568 ≤ i → i < 1573 → Z 6 i = true := span_ok z6_c49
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
private theorem z6_m0_24 : ∀ i, 1536 ≤ i → i < 1573 → Z 6 i = true := range_split z6_b48 z6_b49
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
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1280 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m2_5 : ∀ i, 1280 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m1_10 z6_m1_11
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m3_2 : ∀ i, 1024 ≤ i → i < 1536 → Z 6 i = true := range_split z6_m2_4 z6_m2_5
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m4_1 : ∀ i, 1024 ≤ i → i < 1573 → Z 6 i = true := range_split z6_m3_2 z6_m0_24
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1573 → Z 6 i = true := range_split z6_m4_0 z6_m4_1
private theorem z6 : ∀ i, 0 ≤ i → i < 1573 → Z 6 i = true := z6_m5_0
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
private theorem z7_c29 : span (Z 7) 30 928 = true := by decide +kernel
private theorem z7_b29 : ∀ i, 928 ≤ i → i < 958 → Z 7 i = true := span_ok z7_c29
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
private theorem z7_m0_14 : ∀ i, 896 ≤ i → i < 958 → Z 7 i = true := range_split z7_b28 z7_b29
private theorem z7_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := range_split z7_m0_0 z7_m0_1
private theorem z7_m1_1 : ∀ i, 128 ≤ i → i < 256 → Z 7 i = true := range_split z7_m0_2 z7_m0_3
private theorem z7_m1_2 : ∀ i, 256 ≤ i → i < 384 → Z 7 i = true := range_split z7_m0_4 z7_m0_5
private theorem z7_m1_3 : ∀ i, 384 ≤ i → i < 512 → Z 7 i = true := range_split z7_m0_6 z7_m0_7
private theorem z7_m1_4 : ∀ i, 512 ≤ i → i < 640 → Z 7 i = true := range_split z7_m0_8 z7_m0_9
private theorem z7_m1_5 : ∀ i, 640 ≤ i → i < 768 → Z 7 i = true := range_split z7_m0_10 z7_m0_11
private theorem z7_m1_6 : ∀ i, 768 ≤ i → i < 896 → Z 7 i = true := range_split z7_m0_12 z7_m0_13
private theorem z7_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 7 i = true := range_split z7_m1_0 z7_m1_1
private theorem z7_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 7 i = true := range_split z7_m1_2 z7_m1_3
private theorem z7_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 7 i = true := range_split z7_m1_4 z7_m1_5
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 958 → Z 7 i = true := range_split z7_m1_6 z7_m0_14
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 958 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 958 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 958 → Z 7 i = true := z7_m4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c0 : span (Z 8) 32 0 = true := by decide +kernel
private theorem z8_b0 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := span_ok z8_c0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_c1 : span (Z 8) 15 32 = true := by decide +kernel
private theorem z8_b1 : ∀ i, 32 ≤ i → i < 47 → Z 8 i = true := span_ok z8_c1
private theorem z8_m0_0 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := range_split z8_b0 z8_b1
private theorem z8 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := z8_m0_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446725308996446208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308996446208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446725308996446208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282366920938463463374588667055106048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_110371__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282366920938463463374588667055106048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y false) ≠ renamed (Fin.snoc y' false) :=
    ⟨fun i => (11 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_110371__k11.GateElim.gate_elim 6 renamed false u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y false)) = (fun x : Fin 6 → Bool => (18446725308996446208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z false) = (fun x : Fin 6 → Bool => (18446725308996446208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_110371__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_110371__k11

theorem PEqualNP.Outside.V_meta_110371__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374588667055106048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110371__k11.Seven.upper, PEqualNP.Outside.V_meta_110371__k11.Seven.lower⟩
